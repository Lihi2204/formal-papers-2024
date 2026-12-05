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

public import Papers.arxiv_2411_09674.CollarAndFourier
public import Papers.arxiv_2411_09674.GSAutomorphisms
public import PaperLib.AlgebraicTopology.CharacteristicClass.LensBockstein
public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair

import PaperLib.AlgebraicTopology.Cohomology.RelativeCoefficient
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Half-Space Gauging, Bockstein Discrete Torsion, and $S_3$-ality Fusion Laws

Formalization of Section 3.2.2–3.4 and Appendix A (`arXiv:2411.09674v1`): half-space gauging
duality/triality interfaces and defects ($\mathcal{D}_5$, $\mathcal{T}_5$,
$\overline{\mathcal{T}}_5$), loop defects, relative Mayer–Vietoris collar splitting, mod-2
singular Bockstein $\beta$ with $\beta \circ \beta = 0$, Bockstein discrete torsion
$q_{\mathrm{Bock}}(b_2) = \int_{M_5} b_2 \cup \beta(b_2)$ and its collar bridge, condensation
defects $\mathcal{C}_5^{(0)}, \mathcal{C}_5^{(1)}$, half-space and 5d Dijkgraaf–Witten factors,
and all 12 fusion laws `(3.44)–(3.52)` / `(A.1)–(A.24)`.

## Formalization Notes

* **Footnote 5** (`main.tex` lines 813–818) equates $N_{(M_6^{\ge \epsilon}, M_{5|\epsilon};
  \mathbb{Z}_2)}^2 |H^3(M_6^{\ge \epsilon}, M_{5|\epsilon}; \mathbb{Z}_2)|$ with
  $\chi_{(M_6^{\ge \epsilon}, \mathbb{Z}_2)}^{-1}$. On `TauCeti.diskBoundaryPair 6`, the
  exact Lefschetz identity `relGaugingNorm6_sq_mul_mid` yields $1 \neq 1/2$
  (`footnote5_counterexample_disk6`).
* **Condensation normalization vs. eq. (3.43)** (`main.tex` lines 846, 1088, 1099, 2180, 2189):
  evaluated literally over $H^2(M_5; \mathbb{Z}_2)$ on $M_5 = S^5$ (`TopCat.sphere 5`), the
  1-field condensation formula `(3.41)` gives $\mathcal{C}_5^{(0)}(S^5) = 2\chi^{-1}$ whereas
  the 2-field DW formula `(3.43)` = `(A.21)` gives $(\mathcal{Z}_2)_0^{(I)}(S^5) = 4\chi^{-1}$
  (`condensationDefect0_ne_z2DW5_sphere5`), differing by $N_{S^5} |H^2(S^5; \mathbb{Z}_2)| = 2$.
  Consequently, the 2-field half-space presentation `(A.20)` gives `(3.52a)` and `(3.52c)`
  exactly, while `(3.52b)` gives $\mathcal{X}_5 \otimes \mathcal{C}_5^{(\ell)} =
  \mathcal{C}_5^{(\delta_{(\mathcal{X}, \mathcal{T})})} \cdot \mathcal{X}_5$ (`(3.41)–(3.42)`),
  equaling $(\mathcal{Z}_2)_{2\delta_{(\mathcal{X}, \mathcal{T})}}^{(I)} \cdot \mathcal{X}_5$
  up to the factor $N_{(M_5, \mathbb{Z}_2)} |H^2(M_5; \mathbb{Z}_2)|$.
-/

public section

noncomputable section

open CategoryTheory Limits Topology AlgebraicTopology MonoidalCategory

namespace Papers.arxiv_2411_09674

local notation "Z2Mod" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "IntMod" => ModuleCat.of ℤ ℤ
local notation "IntZ2Mod" => ModuleCat.of ℤ (ZMod 2)

/-! ## 1. Mod-2 Singular Bockstein, $\beta^2 = 0$, $q_{\mathrm{Bock}}$, and Collar Bridge -/

section BocksteinAndTorsion

/-- Inclusion $\mathbb{Z}_2 \xrightarrow{\cdot 2} \mathbb{Z}_4$ as an `AddMonoidHom`. -/
@[expose] def zmod2ToZMod4Hom : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_zero' := rfl
  map_add' x y := by fin_cases x <;> fin_cases y <;> rfl

/-- Projection $\mathbb{Z}_4 \xrightarrow{\bmod 2} \mathbb{Z}_2$ as an `AddMonoidHom`. -/
@[expose] def zmod4ToZMod2Hom : ZMod 4 →+ ZMod 2 :=
  ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)

/-- The short exact sequence $0 \to \mathbb{Z}_2 \xrightarrow{\cdot 2} \mathbb{Z}_4
\xrightarrow{\bmod 2} \mathbb{Z}_2 \to 0$ in `ModuleCat ℤ` (Footnote 11). -/
@[expose, reducible] def shortComplexZMod242 : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom zmod2ToZMod4Hom.toIntLinearMap)
    (ModuleCat.ofHom zmod4ToZMod2Hom.toIntLinearMap) (by ext (x : ZMod 2); fin_cases x <;> rfl)

/-- Definitional characterization of `shortComplexZMod242` morphisms. -/
theorem shortComplexZMod242_def :
    shortComplexZMod242 = ShortComplex.mk (ModuleCat.ofHom zmod2ToZMod4Hom.toIntLinearMap)
      (ModuleCat.ofHom zmod4ToZMod2Hom.toIntLinearMap) shortComplexZMod242.zero := by rfl

/-- Exactness of $0 \to \mathbb{Z}_2 \to \mathbb{Z}_4 \to \mathbb{Z}_2 \to 0$. -/
theorem shortExact_shortComplexZMod242 : shortComplexZMod242.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]; intro (x₂ : ZMod 4) hx₂
    change zmod4ToZMod2Hom x₂ = 0 at hx₂
    fin_cases x₂ <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact absurd hx₂ (by decide)
  · rw [ModuleCat.mono_iff_injective]; intro (a : ZMod 2) (b : ZMod 2) hab
    fin_cases a <;> fin_cases b <;> first | rfl | cases hab
  · rw [ModuleCat.epi_iff_surjective]; intro (y : ZMod 2)
    fin_cases y <;> [exact ⟨(0 : ZMod 4), rfl⟩; exact ⟨(1 : ZMod 4), rfl⟩]

/-- The integral short exact sequence $0 \to \mathbb{Z} \xrightarrow{\cdot 2} \mathbb{Z}
\xrightarrow{\bmod 2} \mathbb{Z}_2 \to 0$ in `ModuleCat ℤ`. -/
@[expose, reducible] def shortComplexIntMod2 : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (AddMonoidHom.mulLeft (2 : ℤ)).toIntLinearMap)
    (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap) (by ext; decide)

/-- Definitional characterization of `shortComplexIntMod2` morphisms. -/
theorem shortComplexIntMod2_def :
    shortComplexIntMod2 = ShortComplex.mk
      (ModuleCat.ofHom (AddMonoidHom.mulLeft (2 : ℤ)).toIntLinearMap)
      (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap) shortComplexIntMod2.zero := by
  rfl

/-- Exactness of $0 \to \mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}_2 \to 0$. -/
theorem shortExact_shortComplexIntMod2 : shortComplexIntMod2.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]; intro (n : ℤ) hn
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp hn; exact ⟨k, rfl⟩
  · rw [ModuleCat.mono_iff_injective]; exact fun a b h ↦ Int.eq_of_mul_eq_mul_left (by decide) h
  · rw [ModuleCat.epi_iff_surjective]
    exact fun (y : ZMod 2) ↦ ⟨(y.val : ℤ), by fin_cases y <;> rfl⟩

/-- Natural quotient morphism from $0 \to \mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}_2 \to 0$
to $0 \to \mathbb{Z}_2 \to \mathbb{Z}_4 \to \mathbb{Z}_2 \to 0$. -/
def shortComplexIntMod2HomZMod242 : shortComplexIntMod2 ⟶ shortComplexZMod242 where
  τ₁ := ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap
  τ₂ := ModuleCat.ofHom (Int.castAddHom (ZMod 4)).toIntLinearMap
  τ₃ := 𝟙 IntZ2Mod
  comm₁₂ := by
    ext; change (((2 * (1 : ℤ) : ℤ) : ZMod 4)) = zmod2ToZMod4Hom ((1 : ℤ) : ZMod 2); decide
  comm₂₃ := by ext; change zmod4ToZMod2Hom ((1 : ℤ) : ZMod 4) = ((1 : ℤ) : ZMod 2); decide

/-- Singular Bockstein $\beta_n : H^n(X; \mathbb{Z}_2) \to H^{n+1}(X; \mathbb{Z}_2)$ for
$0 \to \mathbb{Z}_2 \to \mathbb{Z}_4 \to \mathbb{Z}_2 \to 0$. -/
def topCatBocksteinZMod242 (X : TopCat.{0}) (n : ℕ) :
    X.singularCohomology IntMod ℤ IntZ2Mod n ⟶ X.singularCohomology IntMod ℤ IntZ2Mod (n + 1) :=
  X.singularCohomologyBockstein IntMod ℤ shortExact_shortComplexZMod242 n (n + 1) rfl

/-- Definitional equation for `topCatBocksteinZMod242`. -/
theorem topCatBocksteinZMod242_def (X : TopCat.{0}) (n : ℕ) :
    topCatBocksteinZMod242 X n = X.singularCohomologyBockstein IntMod ℤ
      shortExact_shortComplexZMod242 n (n + 1) rfl := by rfl

/-- The Bockstein of $0 \to \mathbb{Z}_2 \to \mathbb{Z}_4 \to \mathbb{Z}_2 \to 0$ equals the
reduced singular Bockstein $g_* \circ \delta_n$ of $0 \to \mathbb{Z} \xrightarrow{\cdot 2}
\mathbb{Z} \to \mathbb{Z}_2 \to 0$. -/
theorem topCatBocksteinZMod242_eq_reduced (X : TopCat.{0}) (n : ℕ) :
    topCatBocksteinZMod242 X n =
      X.singularCohomologyReducedBockstein IntMod ℤ shortExact_shortComplexIntMod2 n := by
  have hnat := X.singularCohomologyBockstein_naturality_coefficients IntMod ℤ
    shortExact_shortComplexIntMod2 shortExact_shortComplexZMod242
    shortComplexIntMod2HomZMod242 n (n + 1) rfl
  have hid : HomologicalComplex.homologyMap (((TopCat.toSSet.obj X).chainComplex
      IntMod).linearYonedaObjMap ℤ shortComplexIntMod2HomZMod242.τ₃) n = 𝟙 _ := by
    dsimp [shortComplexIntMod2HomZMod242]; simp
  rw [hid, Category.id_comp] at hnat
  rw [topCatBocksteinZMod242_def, ← hnat, TopCat.singularCohomologyReducedBockstein_def]; rfl

/-- Successive mod-2 Bockstein homomorphisms compose to zero: $\beta_{n+1} \circ \beta_n = 0$. -/
@[simp] theorem topCatBocksteinZMod242_comp (X : TopCat.{0}) (n : ℕ) :
    topCatBocksteinZMod242 X n ≫ topCatBocksteinZMod242 X (n + 1) = 0 := by
  rw [topCatBocksteinZMod242_eq_reduced, topCatBocksteinZMod242_eq_reduced]
  exact X.singularCohomologyReducedBockstein_comp IntMod ℤ shortExact_shortComplexIntMod2 n

/-- Relative singular Bockstein $\beta_n : H^n(P; \mathbb{Z}_2) \to H^{n+1}(P; \mathbb{Z}_2)$
associated to $0 \to \mathbb{Z}_2 \to \mathbb{Z}_4 \to \mathbb{Z}_2 \to 0$. -/
def topPairBocksteinZMod242 (P : TopPair.{0}) (n : ℕ) :
    P.singularCohomology IntMod ℤ IntZ2Mod n ⟶ P.singularCohomology IntMod ℤ IntZ2Mod (n + 1) :=
  P.singularCohomologyBockstein IntMod ℤ shortExact_shortComplexZMod242 n (n + 1) rfl

/-- Definitional equation for `topPairBocksteinZMod242`. -/
theorem topPairBocksteinZMod242_def (P : TopPair.{0}) (n : ℕ) :
    topPairBocksteinZMod242 P n = P.singularCohomologyBockstein IntMod ℤ
      shortExact_shortComplexZMod242 n (n + 1) rfl := by rfl

/-- Relative Bockstein of $0 \to \mathbb{Z}_2 \to \mathbb{Z}_4 \to \mathbb{Z}_2 \to 0$ factors
through $0 \to \mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}_2 \to 0$. -/
theorem topPairBocksteinZMod242_eq_reduced (P : TopPair.{0}) (n : ℕ) :
    topPairBocksteinZMod242 P n = P.singularCohomologyBockstein IntMod ℤ
        shortExact_shortComplexIntMod2 n (n + 1) rfl ≫
      HomologicalComplex.homologyMap ((P.singularChainComplex IntMod).linearYonedaObjMap ℤ
        shortComplexIntMod2.g) (n + 1) := by
  have hnat := P.singularCohomologyBockstein_naturality_coefficients IntMod ℤ
    shortExact_shortComplexIntMod2 shortExact_shortComplexZMod242
    shortComplexIntMod2HomZMod242 n (n + 1) rfl
  have hid : HomologicalComplex.homologyMap ((P.singularChainComplex IntMod).linearYonedaObjMap ℤ
      shortComplexIntMod2HomZMod242.τ₃) n = 𝟙 _ := by dsimp [shortComplexIntMod2HomZMod242]; simp
  rw [hid, Category.id_comp] at hnat; exact hnat.symm

/-- Successive relative mod-2 Bockstein homomorphisms compose to zero: $\beta_{n+1} \circ \beta_n
= 0$. -/
@[simp] theorem topPairBocksteinZMod242_comp (P : TopPair.{0}) (n : ℕ) :
    topPairBocksteinZMod242 P n ≫ topPairBocksteinZMod242 P (n + 1) = 0 := by
  rw [topPairBocksteinZMod242_eq_reduced, topPairBocksteinZMod242_eq_reduced, Category.assoc,
    ← Category.assoc _ (P.singularCohomologyBockstein _ _ _ _ _ _),
    P.comp_singularCohomologyBockstein IntMod ℤ shortExact_shortComplexIntMod2 (n + 1)
      (n + 2) rfl, zero_comp, comp_zero]

private def cochainZMod2ToIntIso (X : TopCat.{0}) :
    ((forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (X.singularCochainComplex Z2Mod (ZMod 2) Z2Mod) ≅
      ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (X.singularCochainComplex Z2Mod ℤ Z2Mod) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ rfl)

/-- Canonical additive equivalence identifying `Hⁿ(X; ZMod 2, ZMod 2)` with the
integral-chain cohomology `Hⁿ(X; ℤ, ZMod 2)`. -/
def modTwoCohomologyIntAddEquiv (X : TopCat.{0}) (n : ℕ) :
    X.singularCohomology Z2Mod (ZMod 2) Z2Mod n ≃+ X.singularCohomology IntMod ℤ IntZ2Mod n :=
  let F₂ := forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat
  let Fℤ := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat
  ((F₂.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) n).symm.app _ ≪≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n).mapIso
      (cochainZMod2ToIntIso X) ≪≫
    (Fℤ.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) n).app _ ≪≫
    Fℤ.mapIso (TauCeti.singularCohomologyIntegralIso
      (ZMod 2) Z2Mod X n)).addCommGroupIsoToAddEquiv

/-- The mod-2 singular Bockstein $\beta : H^n(X; \mathbb{Z}_2) \to H^{n+1}(X; \mathbb{Z}_2)$
transported to `ZMod 2`-module cohomology. -/
def modTwoBockstein (X : TopCat.{0}) (n : ℕ) :
    X.singularCohomology Z2Mod (ZMod 2) Z2Mod n →ₗ[ZMod 2]
      X.singularCohomology Z2Mod (ZMod 2) Z2Mod (n + 1) :=
  ((modTwoCohomologyIntAddEquiv X (n + 1)).symm.toAddMonoidHom.comp
    ((topCatBocksteinZMod242 X n).hom.toAddMonoidHom.comp
      (modTwoCohomologyIntAddEquiv X n).toAddMonoidHom)).toZModLinearMap 2

/-- Definitional expansion of `modTwoBockstein`. -/
theorem modTwoBockstein_apply (X : TopCat.{0}) (n : ℕ)
    (α : X.singularCohomology Z2Mod (ZMod 2) Z2Mod n) :
    modTwoBockstein X n α = (modTwoCohomologyIntAddEquiv X (n + 1)).symm
      (topCatBocksteinZMod242 X n (modTwoCohomologyIntAddEquiv X n α)) := by rfl

/-- $\beta \circ \beta = 0$ for `modTwoBockstein`. -/
@[simp] theorem modTwoBockstein_comp (X : TopCat.{0}) (n : ℕ) :
    (modTwoBockstein X (n + 1)).comp (modTwoBockstein X n) = 0 := by
  ext α
  have h := ConcreteCategory.congr_hom (topCatBocksteinZMod242_comp X n)
    (modTwoCohomologyIntAddEquiv X n α)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h; simp [modTwoBockstein_apply, h]

/-- Degree-3 odd cup self-antisymmetry: $2 \, (c_3 \smile c_3) = 0$ over any commutative ring `R`
(eq. (3.16)). -/
theorem two_smul_singularCup_self_eq_zero (X : TopCat) (R : Type*) [CommRing R]
    (c₃ : X.singularCohomology (𝟙_ (ModuleCat R)) R (𝟙_ (ModuleCat R)) 3) :
    (2 : ℤ) • X.singularCup R (λ_ _).inv (λ_ _).hom 3 3 6 rfl c₃ c₃ = 0 := by
  have hcomm := X.singularCup_gradedComm_tensorUnit R (μ := (λ_ (𝟙_ (ModuleCat R))).hom)
    (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
      Category.comp_id]) (p := 3) (q := 3) (n := 6) rfl c₃ c₃
  have hneg : ((-1 : ℤ) ^ (3 * 3)) • X.singularCup R (λ_ _).inv (λ_ _).hom 3 3 6 rfl c₃ c₃ =
      -(X.singularCup R (λ_ _).inv (λ_ _).hom 3 3 6 rfl c₃ c₃) := by norm_num
  rw [hneg] at hcomm; rw [two_zsmul]; nth_rw 2 [hcomm]; exact add_neg_cancel _

/-- Mod-2 singular intersection pairing $\mathcal{I}_{[M_5]}(b_2, c_3) = \int_{M_5} b_2 \cup c_3$
on a 5d Poincaré duality space $M_5$. -/
def intersectionPairing5 (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅] :
    (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2 →ₗ[ZMod 2]
      (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3 →ₗ[ZMod 2] ZMod 2 :=
  (TopCat.of M₅).singularIntersectionPairing (ZMod 2) 2 3 5 (by decide)
    (TopologicalSpace.fundamentalClass (ZMod 2) 5 M₅)

/-- Definitional equation for `intersectionPairing5`. -/
theorem intersectionPairing5_def (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅] :
    intersectionPairing5 M₅ = (TopCat.of M₅).singularIntersectionPairing (ZMod 2) 2 3 5
      (by decide) (TopologicalSpace.fundamentalClass (ZMod 2) 5 M₅) := by rfl

/-- Poincaré duality equates cup intersection $\int_{M_5} b_2 \cup C_3$ with homology pairing
$\int_{\mathrm{PD}(b_2)} C_3$. -/
theorem singularKronecker_poincare_cup (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅]
    (b₂ : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)
    (C₃ : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :
    intersectionPairing5 M₅ b₂ C₃ = ((TopCat.of M₅).singularKronecker (ZMod 2) 3 C₃)
      (TopologicalSpace.poincareCapSubEquiv (ZMod 2) 5 M₅ (by decide : 2 ≤ 5) b₂) := by
  rw [intersectionPairing5_def,
    TopCat.singularIntersectionPairing_eq_singularKronecker_singularCapWith,
    TopologicalSpace.poincareCapSubEquiv_apply]

/-- The Bockstein intersection bilinear form $(b_2, \tilde{b}_2) \mapsto \int_{M_5} b_2 \cup
\beta(\tilde{b}_2)$ on $H^2(M_5; \mathbb{Z}_2)$. -/
def bocksteinTorsionBilin (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅] :
    LinearMap.BilinForm (ZMod 2) ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2) :=
  (intersectionPairing5 M₅).compl₂ (modTwoBockstein (TopCat.of M₅) 2)

/-- Evaluation of `bocksteinTorsionBilin`. -/
@[simp] theorem bocksteinTorsionBilin_apply (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅]
    (x y : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2) :
    bocksteinTorsionBilin M₅ x y =
      intersectionPairing5 M₅ x (modTwoBockstein (TopCat.of M₅) 2 y) := by rfl

/-- The 5d Bockstein discrete torsion quadratic form $q_{\mathrm{Bock}}(b_2) = \int_{M_5}
b_2 \cup \beta(b_2)$ on $H^2(M_5; \mathbb{Z}_2)$ (eq. (3.42), line 1946). -/
def bocksteinDiscreteTorsion (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅] :
    QuadraticForm (ZMod 2) ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2) :=
  (bocksteinTorsionBilin M₅).toQuadraticMap

/-- Evaluation of `bocksteinDiscreteTorsion`. -/
@[simp] theorem bocksteinDiscreteTorsion_apply (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅]
    (b₂ : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2) :
    bocksteinDiscreteTorsion M₅ b₂ =
      intersectionPairing5 M₅ b₂ (modTwoBockstein (TopCat.of M₅) 2 b₂) := by rfl

/-- The homological discrete torsion $Q(M_5, M_3) = \int_{M_5} \mathrm{PD}(M_3) \cup
\beta(\mathrm{PD}(M_3))$ on $H_3(M_5; \mathbb{Z}_2)$ (eq. (3.42), (A.15)). -/
def homologyDiscreteTorsion (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅]
    (M₃ : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj Z2Mod).obj
      (TopCat.of M₅)) : ZMod 2 :=
  bocksteinDiscreteTorsion M₅
    ((TopologicalSpace.poincareCapSubEquiv (ZMod 2) 5 M₅ (by decide : 2 ≤ 5)).symm M₃)

/-- Definitional equation for `homologyDiscreteTorsion`. -/
theorem homologyDiscreteTorsion_def (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅]
    (M₃ : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj Z2Mod).obj
      (TopCat.of M₅)) :
    homologyDiscreteTorsion M₅ M₃ = bocksteinDiscreteTorsion M₅
      ((TopologicalSpace.poincareCapSubEquiv (ZMod 2) 5 M₅ (by decide : 2 ≤ 5)).symm M₃) := by
  rfl

/-- Under Poincaré duality $M_3 = \mathrm{PD}(b_2)$, `homologyDiscreteTorsion M₅ M₃` equals
`bocksteinDiscreteTorsion M₅ b₂`. -/
theorem homologyDiscreteTorsion_poincare (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅]
    (b₂ : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2) :
    homologyDiscreteTorsion M₅
        (TopologicalSpace.poincareCapSubEquiv (ZMod 2) 5 M₅ (by decide : 2 ≤ 5) b₂) =
      bocksteinDiscreteTorsion M₅ b₂ := by simp [homologyDiscreteTorsion_def]

/-- Collar quadratic refinement $\bar{q}_{\mathrm{collar}}$ on $H^3([0,1] \times M_5, \{0,1\}
\times M_5; \mathbb{Z}_2)$ induced via `collarSuspensionCohomologyEquiv` (line 1946). -/
def collarBocksteinRefinement (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅] :
    QuadraticForm (ZMod 2) ((collarPair M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :=
  (bocksteinDiscreteTorsion M₅).comp (collarSuspensionCohomologyEquiv (ZMod 2) M₅ 2).toLinearMap

/-- Collar bridge identity: $\int_{M_6^{[0,\epsilon]}} \bar{q}(c_3) = \int_{M_5} b_2 \cup
\beta(b_2)$ under $c_3 \mapsto b_2$ (eq. (A.14), line 1946). -/
@[simp] theorem collarBocksteinRefinement_apply (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅]
    (c₃ : (collarPair M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :
    collarBocksteinRefinement M₅ c₃ =
      bocksteinDiscreteTorsion M₅ (collarSuspensionCohomologyEquiv (ZMod 2) M₅ 2 c₃) := by rfl

end BocksteinAndTorsion

/-! ## 2. Relative Mayer–Vietoris Splitting, Disk/Sphere Cardinalities, and Footnote 5 -/

section HalfSpaceSplitting

private def interPairIsoUniv {X : TopCat} {A B C D : Set X}
    (hCA : C ⊆ A) (hDB : D ⊆ B) (hAB : A ∩ B ⊆ C ∩ D) :
    TopPair.ofInclusion (Set.inter_subset_inter hCA hDB) ≅
      TopPair.ofSubset (Set.univ : Set (TopCat.of ↥(A ∩ B))) where
  hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom
    ⟨fun x ↦ ⟨⟨x.1, Set.inter_subset_inter hCA hDB x.2⟩, Set.mem_univ _⟩, by fun_prop⟩)
    (by ext x; rfl)
  inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨x.1.1, hAB x.1.2⟩, by fun_prop⟩)
    (by ext x; rfl)
  hom_inv_id := MorphismProperty.Arrow.Hom.ext (by ext x; rfl) (by ext x; rfl)
  inv_hom_id := MorphismProperty.Arrow.Hom.ext (by ext x; rfl) (by ext x; rfl)

private lemma isZero_inter_singularCohomology_of_inter_subset
    {C_cat : Type*} [Category* C_cat] [HasCoproducts.{0} C_cat] [Abelian C_cat]
    (R : C_cat) (k : Type*) [Ring k] [Linear k C_cat] (M : C_cat) {X : TopCat}
    {A B C D : Set X} (hCA : C ⊆ A) (hDB : D ⊆ B) (hAB : A ∩ B ⊆ C ∩ D) (n : ℕ) :
    IsZero ((TopPair.ofInclusion (Set.inter_subset_inter hCA hDB)).singularCohomology
      R k M n) :=
  (TopPair.isZero_singularCohomology_ofSubset_univ (TopCat.of ↥(A ∩ B)) R k M n).of_iso
    ((TopPair.singularCohomologyFunctor R k M n).mapIso (interPairIsoUniv hCA hDB hAB).symm.op)

/-- **Relative Mayer–Vietoris splitting along a collar overlap**: when $A, B \subseteq A \cup B$
are open and $C \subseteq A$, $D \subseteq B$ satisfy $A \cap B \subseteq C \cap D$, the
relative cohomology of $(A \cap B, C \cap D)$ vanishes and restriction $H^n(A \cup B, C \cup D)
\to H^n(A, C) \oplus H^n(B, D)$ is an isomorphism (eqs. (3.19)–(3.21), (A.10)). -/
theorem isIso_singularCohomologyPairMayerVietorisToBiprod_of_inter_subset
    {C_cat : Type*} [Category* C_cat] [HasCoproducts.{0} C_cat] [Abelian C_cat]
    (R : C_cat) (k : Type*) [Ring k] [Linear k C_cat] (M : C_cat) {X : TopCat}
    {A B C D : Set X} (hCA : C ⊆ A) (hDB : D ⊆ B)
    (hA : IsOpen ((↑) ⁻¹' A : Set ↥(A ∪ B))) (hB : IsOpen ((↑) ⁻¹' B : Set ↥(A ∪ B)))
    (hC : IsOpen ((↑) ⁻¹' C : Set ↥(C ∪ D))) (hD : IsOpen ((↑) ⁻¹' D : Set ↥(C ∪ D)))
    (hAB : A ∩ B ⊆ C ∩ D) (n : ℕ) :
    IsIso (TopCat.singularCohomologyPairMayerVietorisToBiprod R k M hCA hDB n) := by
  have hz := isZero_inter_singularCohomology_of_inter_subset R k M hCA hDB hAB
  have : Epi (TopCat.singularCohomologyPairMayerVietorisToBiprod R k M hCA hDB n) :=
    (TopCat.singularCohomologyPairMayerVietoris_exact₂ R k M hCA hDB hA hB hC hD n).epi_f_iff.mpr
      ((hz n).eq_of_tgt _ _)
  have : Mono (TopCat.singularCohomologyPairMayerVietorisToBiprod R k M hCA hDB n) := by
    rcases n with _ | m
    · exact TopCat.mono_singularCohomologyPairMayerVietorisToBiprod_zero R k M hCA hDB hA hB hC hD
    · exact (TopCat.singularCohomologyPairMayerVietoris_exact₁ R k M hCA hDB hA hB hC hD m (m + 1)
        rfl).mono_g_iff.mpr ((hz m).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

private def collarSndHomotopy (M₅ : Type) [TopologicalSpace M₅] :
    ContinuousMap.HomotopyEquiv (TopCat.of (unitInterval × M₅)) (TopCat.of M₅) where
  toFun := ⟨Prod.snd, continuous_snd⟩
  invFun := ⟨fun m ↦ (0, m), Continuous.prodMk continuous_const continuous_id⟩
  left_inv := ⟨⟨⟨fun p ↦ ((⟨(p.1 : ℝ) * (p.2.1 : ℝ), mul_nonneg p.1.2.1 p.2.1.2.1,
      (mul_le_mul p.1.2.2 p.2.1.2.2 p.2.1.2.1 zero_le_one).trans_eq (one_mul 1)⟩ :
        unitInterval), p.2.2),
    Continuous.prodMk (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))) _)
      (continuous_snd.comp continuous_snd)⟩,
    fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

/-- On the collar $[0,1] \times M_5$ of a 5d Poincaré duality space $M_5$, $H^6([0,1] \times M_5;
\mathbb{Z}_2) = 0$, so any pullback 6-form density vanishes in cohomology (eq. (A.1)). -/
theorem isZero_collarAmbient_singularCohomology_six (M₅ : Type) [TopologicalSpace M₅]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅] :
    IsZero ((TopCat.of (unitInterval × M₅)).singularCohomology Z2Mod (ZMod 2) Z2Mod 6) := by
  have hz5 : IsZero ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 6) :=
    TopologicalSpace.IsPoincareDualitySpace.isZero_singularCohomology_of_gt (ZMod 2) 5 M₅
      (by decide)
  let _ := (collarSndHomotopy M₅).isIso_singularCohomologyMap Z2Mod (ZMod 2) Z2Mod 6
  exact hz5.of_iso (asIso (TopCat.singularCohomologyMap (R := Z2Mod) (k := ZMod 2) (M := Z2Mod)
    (TopCat.ofHom (collarSndHomotopy M₅).toFun) 6)).symm

private lemma relGaugingNorm6_eq (P : TopPair) : relGaugingNorm6 P =
    (modTwoRelCohCard P 1 : ℚ) / ((modTwoRelCohCard P 2 : ℚ) * (modTwoRelCohCard P 0 : ℚ)) :=
  rfl

private lemma eulerCounterterm6_eq (X : TopCat) : eulerCounterterm6 X =
    ((modTwoCohCard X 0 : ℚ) * (modTwoCohCard X 2 : ℚ) * (modTwoCohCard X 4 : ℚ) *
      (modTwoCohCard X 6 : ℚ)) /
    ((modTwoCohCard X 1 : ℚ) * (modTwoCohCard X 3 : ℚ) * (modTwoCohCard X 5 : ℚ)) := rfl

private lemma gaugingNorm5_eq (X : TopCat) :
    gaugingNorm5 X = (modTwoCohCard X 0 : ℚ) / (modTwoCohCard X 1 : ℚ) := rfl

/-- Exact relative Euler-type factor $\chi_{M_6^{\ge 0}}^{-1} := N_{(P; \mathbb{Z}_2)}^2
|H^3(P; \mathbb{Z}_2)|$ on $P = (M_6^{\ge 0}, M_{5|0})$ (Footnote 5, (3.41)–(3.43), (A.21)). -/
def relChiInv (P : TopPair) : ℂ :=
  (relGaugingNorm6 P : ℂ) ^ 2 * (modTwoRelCohCard P 3 : ℂ)

/-- Definitional equation for `relChiInv`. -/
theorem relChiInv_def (P : TopPair) :
    relChiInv P = (relGaugingNorm6 P : ℂ) ^ 2 * (modTwoRelCohCard P 3 : ℂ) := by rfl

/-- Cardinality `modTwoRelCohCard P k` is strictly positive whenever `H^k(P; \mathbb{Z}_2)` is
finite. -/
theorem modTwoRelCohCard_pos_of_finite (P : TopPair) (k : ℕ)
    (h : Finite (P.singularCohomology Z2Mod (ZMod 2) Z2Mod k)) : 0 < modTwoRelCohCard P k := by
  let _ := h; rw [modTwoRelCohCard_eq_natCard]; exact Nat.card_pos

/-- Whenever $H^k(P; \mathbb{Z}_2)$ is finite for $k \le 3$, `relChiInv P ≠ 0`. -/
theorem relChiInv_ne_zero (P : TopPair)
    (hfin : ∀ k ≤ 3, Finite (P.singularCohomology Z2Mod (ZMod 2) Z2Mod k)) :
    relChiInv P ≠ 0 := by
  have hpos : ∀ k ≤ 3, (modTwoRelCohCard P k : ℂ) ≠ 0 := fun k hk ↦
    Nat.cast_ne_zero.mpr (modTwoRelCohCard_pos_of_finite P k (hfin k hk)).ne'
  rw [relChiInv_def, relGaugingNorm6_eq]; push_cast
  exact mul_ne_zero (pow_ne_zero 2 (div_ne_zero (hpos 1 (by decide))
    (mul_ne_zero (hpos 2 (by decide)) (hpos 0 (by decide))))) (hpos 3 (by decide))

/-- Exact boundary-corrected Footnote 5 identity on a compact Lefschetz duality 6-pair `P`:
$\mathrm{relChiInv}(P) = \chi_{(P.\mathrm{fst}; \mathbb{Z}_2)}^{-1}
(N_{(P; \mathbb{Z}_2)} / N_{(P.\mathrm{fst}; \mathbb{Z}_2)})$. -/
theorem relChiInv_eq_inv_eulerCounterterm6_mul_ratio (P : TopPair)
    (hP : TopPair.IsLefschetzDualityPair (ZMod 2) 6 P)
    (hfin : ∀ k ≤ 6, Finite (P.fst.singularCohomology Z2Mod (ZMod 2) Z2Mod k)) :
    relChiInv P = (eulerCounterterm6 P.fst : ℂ)⁻¹ *
      ((relGaugingNorm6 P : ℂ) / (gaugingNorm6 P.fst : ℂ)) := by
  rw [relChiInv_def]; exact_mod_cast relGaugingNorm6_sq_mul_mid P hP hfin

private def pathConnectedCohZeroEquivZMod2 (X : TopCat.{0}) [PathConnectedSpace X] :
    X.singularCohomology Z2Mod (ZMod 2) Z2Mod 0 ≃ₗ[ZMod 2] ZMod 2 :=
  (LinearEquiv.ofBijective (X.singularKronecker (R := Z2Mod) (M := Z2Mod) (ZMod 2) 0)
    (X.singularKronecker_bijective_zero (ZMod 2))).trans
    ((CategoryTheory.Linear.homCongr (ZMod 2) (asIso (X.singularHomology₀ε Z2Mod))
      (Iso.refl Z2Mod)).trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf (ZMod 2) (ZMod 2) (ZMod 2))))

private def diskBoundaryPairTopEquivZMod2 (n : ℕ) :
    (TauCeti.diskBoundaryPair.{0} n).singularCohomology
      Z2Mod (ZMod 2) Z2Mod n ≃ₗ[ZMod 2] ZMod 2 :=
  ((TauCeti.diskBoundaryPair.{0} n).singularKroneckerEquivOfProjectiveHomology
      Z2Mod Z2Mod n).trans
    ((CategoryTheory.Linear.homCongr (ZMod 2)
      (TauCeti.singularHomologyDiskBoundaryPairIso Z2Mod n) (Iso.refl Z2Mod)).trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf (ZMod 2) (ZMod 2) (ZMod 2))))

/-- On any path-connected space $X$, $|H^0(X; \mathbb{Z}_2)| = 2$. -/
theorem modTwoCohCard_zero_of_pathConnected (X : TopCat.{0}) [PathConnectedSpace X] :
    modTwoCohCard X 0 = 2 := by
  rw [modTwoCohCard_eq_natCard, Nat.card_congr (pathConnectedCohZeroEquivZMod2 X).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

/-- On any contractible space $X$, $|H^{n+1}(X; \mathbb{Z}_2)| = 1$ for every $n$. -/
theorem modTwoCohCard_contractible_succ (X : TopCat.{0}) [ContractibleSpace X] (n : ℕ) :
    modTwoCohCard X (n + 1) = 1 := by
  let _ := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_of_contractibleSpace Z2Mod (ZMod 2) Z2Mod X
      (Nat.succ_ne_zero n))
  rw [modTwoCohCard_eq_natCard]; exact Nat.card_unique

/-- Cohomology of $S^{d+1}$ is `Finite` over $\mathbb{Z}_2$ in every degree $k$. -/
theorem finite_singularCohomology_sphere_succ (d k : ℕ) :
    Finite ((TopCat.sphere.{0} (d + 1)).singularCohomology Z2Mod (ZMod 2) Z2Mod k) := by
  rcases k with _ | q
  · exact Finite.of_equiv (ZMod 2)
      (pathConnectedCohZeroEquivZMod2 (TopCat.sphere.{0} (d + 1))).symm.toEquiv
  · by_cases hqd : q + 1 = d + 1
    · obtain rfl : q = d := by omega
      exact Finite.of_equiv (ZMod 2) (TauCeti.singularCohomologyTopCatSphereEquiv (ZMod 2)
        Z2Mod q).symm.toEquiv
    · let _ := ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_topCatSphere_of_ne (ZMod 2) Z2Mod (d + 1) q hqd)
      infer_instance

/-- $|H^k(S^{d+1}; \mathbb{Z}_2)| = 2$ if $k = 0$ or $k = d + 1$, and `1` otherwise. -/
theorem modTwoCohCard_sphere_succ (d k : ℕ) :
    modTwoCohCard (TopCat.sphere.{0} (d + 1)) k = if k = 0 ∨ k = d + 1 then 2 else 1 := by
  rcases k with _ | q
  · simp [modTwoCohCard_zero_of_pathConnected]
  · by_cases hqd : q + 1 = d + 1
    · obtain rfl : q = d := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h, modTwoCohCard_eq_natCard,
        Nat.card_congr (TauCeti.singularCohomologyTopCatSphereEquiv (ZMod 2) Z2Mod q).toEquiv,
        Nat.card_eq_fintype_card, ZMod.card]
    · have hne : ¬ (q + 1 = 0 ∨ q + 1 = d + 1) := by omega
      let _ := ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_topCatSphere_of_ne (ZMod 2) Z2Mod (d + 1) q hqd)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, modTwoCohCard_eq_natCard]
      exact Nat.card_unique

/-- Relative cohomology of `(D^{n+1}, S^n)` is `Finite` over $\mathbb{Z}_2$ in every degree. -/
theorem finite_singularCohomology_diskBoundaryPair (n k : ℕ) :
    Finite ((TauCeti.diskBoundaryPair.{0} (n + 1)).singularCohomology
      Z2Mod (ZMod 2) Z2Mod k) := by
  by_cases hkn : k = n + 1
  · subst hkn; exact Finite.of_equiv (ZMod 2) (diskBoundaryPairTopEquivZMod2 (n + 1)).symm.toEquiv
  · let _ := ModuleCat.subsingleton_of_isZero
      (TopPair.isZero_singularCohomology_diskBoundaryPair_of_ne Z2Mod Z2Mod hkn)
    infer_instance

/-- $|H^k(D^{n+1}, S^n; \mathbb{Z}_2)| = 2$ if $k = n + 1$, and `1` otherwise. -/
theorem modTwoRelCohCard_diskBoundaryPair (n k : ℕ) :
    modTwoRelCohCard (TauCeti.diskBoundaryPair.{0} (n + 1)) k = if k = n + 1 then 2 else 1 := by
  by_cases hkn : k = n + 1
  · subst hkn
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, modTwoRelCohCard_eq_natCard,
      Nat.card_congr (diskBoundaryPairTopEquivZMod2 (n + 1)).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  · let _ := ModuleCat.subsingleton_of_isZero
      (TopPair.isZero_singularCohomology_diskBoundaryPair_of_ne Z2Mod Z2Mod hkn)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn, modTwoRelCohCard_eq_natCard]
    exact Nat.card_unique

/-- **Footnote 5 counterexample on `(D^6, S^5)`**: on `TauCeti.diskBoundaryPair 6`,
`relChiInv P = 1` whereas `(eulerCounterterm6 P.fst : ℂ)⁻¹ = 1 / 2`, refuting the literal
identification $N_{(M_6^{\ge \epsilon}, M_{5|\epsilon})}^2 |H^3(M_6^{\ge \epsilon},
M_{5|\epsilon})| = \chi_{M_6^{\ge \epsilon}}^{-1}$ in `main.tex` lines 813–818 while matching
`relChiInv_eq_inv_eulerCounterterm6_mul_ratio` (`1 = (1/2) * (1 / (1/2))`). -/
theorem footnote5_counterexample_disk6 :
    let P := TauCeti.diskBoundaryPair.{0} 6
    relChiInv P = 1 ∧ (eulerCounterterm6 P.fst : ℂ)⁻¹ = 1 / 2 ∧
      relChiInv P ≠ (eulerCounterterm6 P.fst : ℂ)⁻¹ := by
  intro P; let _ : ContractibleSpace P.fst := TauCeti.TopCat.contractibleSpace_disk 6
  have haS := modTwoCohCard_contractible_succ P.fst
  have hchi : relChiInv P = 1 := by
    simp [P, relChiInv_def, relGaugingNorm6_eq, modTwoRelCohCard_diskBoundaryPair]
  have heuler : (eulerCounterterm6 P.fst : ℂ)⁻¹ = 1 / 2 := by
    simp [eulerCounterterm6_eq, modTwoCohCard_zero_of_pathConnected P.fst, haS]
  exact ⟨hchi, heuler, by rw [hchi, heuler]; norm_num⟩

end HalfSpaceSplitting

/-! ## 3. Half-Space Interfaces, Defects, Loop Defects, Condensation & TQFT Factors -/

section HalfSpaceDefects

/-- Half-space gauging interface $\sigma(M_5) : (L_J, \overline{L}_I) \mapsto
(L_I, \overline{L}_J)$ (eq. (3.14)). -/
def sigmaInterface (p : PolarizationPair) : PolarizationPair := sigmaOp p
/-- Definitional characterization of `sigmaInterface`. -/
theorem sigmaInterface_def (p : PolarizationPair) : sigmaInterface p = sigmaOp p := by rfl

/-- Non-invertible duality defect $\mathcal{D}_5(M_5) = D_5^{(K)}(M_5) \otimes \sigma(M_5)$ on
polarization pairs (eqs. (3.16)–(3.18)). -/
def defectDualityD5 (p : PolarizationPair) : PolarizationPair :=
  gs2Perm (thirdLabel p.electric p.magnetic) • sigmaInterface p
/-- $\mathcal{D}_5(M_5)$ maps every absolute theory `(L_J, \overline{L}_I)` back to itself. -/
@[simp] theorem defectDualityD5_eq_self (p : PolarizationPair) : defectDualityD5 p = p := by
  rw [defectDualityD5, sigmaInterface_def]; exact duality_defect_closure p

/-- Half-space twisted gauging interface $\tau\sigma(M_5) : (L_J, \overline{L}_I) \mapsto
(L_K, \overline{L}_J)$ (eq. (3.21), (3.33)). -/
def tauSigmaInterface (p : PolarizationPair) : PolarizationPair := sigmaOp (tauOp p)
/-- Definitional characterization of `tauSigmaInterface`. -/
theorem tauSigmaInterface_def (p : PolarizationPair) :
    tauSigmaInterface p = sigmaOp (tauOp p) := by rfl

/-- Half-space gauge-then-stack interface $\sigma\tau(M_5) : (L_J, \overline{L}_I) \mapsto
(L_I, \overline{L}_K)$ (eq. (3.23), (3.37)). -/
def sigmaTauInterface (p : PolarizationPair) : PolarizationPair := tauOp (sigmaOp p)
/-- Definitional characterization of `sigmaTauInterface`. -/
theorem sigmaTauInterface_def (p : PolarizationPair) :
    sigmaTauInterface p = tauOp (sigmaOp p) := by rfl

/-- $\tau\sigma$ and $\sigma\tau$ are mutual inverses on polarization pairs (eq. (3.24)). -/
@[simp] theorem tauSigmaInterface_sigmaTauInterface (p : PolarizationPair) :
    tauSigmaInterface (sigmaTauInterface p) = p := by
  rw [tauSigmaInterface_def, sigmaTauInterface_def, tauOp_tauOp, sigmaOp_sigmaOp]
/-- $\sigma\tau$ and $\tau\sigma$ are mutual inverses on polarization pairs (eq. (3.24)). -/
@[simp] theorem sigmaTauInterface_tauSigmaInterface (p : PolarizationPair) :
    sigmaTauInterface (tauSigmaInterface p) = p := by
  rw [sigmaTauInterface_def, tauSigmaInterface_def, sigmaOp_sigmaOp, tauOp_tauOp]

private lemma gs3Perm_mul_gs3BarPerm : gs3Perm * gs3BarPerm = 1 := by ext x; cases x <;> simp
private lemma gs3BarPerm_mul_gs3Perm : gs3BarPerm * gs3Perm = 1 := by ext x; cases x <;> simp
private lemma gs3Perm_inv : gs3Perm⁻¹ = gs3BarPerm :=
  inv_eq_of_mul_eq_one_right gs3Perm_mul_gs3BarPerm
private lemma gs3BarPerm_inv : gs3BarPerm⁻¹ = gs3Perm :=
  inv_eq_of_mul_eq_one_right gs3BarPerm_mul_gs3Perm

private lemma triality_perm_dichotomy (p : PolarizationPair) :
    (gs3Perm • p = tauOp (sigmaOp p) ∧ gs3BarPerm • p = sigmaOp (tauOp p)) ∨
      (gs3BarPerm • p = tauOp (sigmaOp p) ∧ gs3Perm • p = sigmaOp (tauOp p)) := by
  rcases triality_defect_closure p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by nth_rw 1 [← h2]; rw [← mul_smul, gs3Perm_mul_gs3BarPerm, one_smul],
      by nth_rw 1 [← h1]; rw [← mul_smul, gs3BarPerm_mul_gs3Perm, one_smul]⟩
  · exact Or.inr ⟨by nth_rw 1 [← h2]; rw [← mul_smul, gs3BarPerm_mul_gs3Perm, one_smul],
      by nth_rw 1 [← h1]; rw [← mul_smul, gs3Perm_mul_gs3BarPerm, one_smul]⟩

/-- Order-3 GS permutation sending $p = (L_J, \overline{L}_I) \mapsto (L_I, \overline{L}_K)$
for the construction of $\mathcal{T}_5$ (eq. (3.34)). -/
def antiCyclicPerm (p : PolarizationPair) : Equiv.Perm TrialityLabel :=
  if gs3Perm • p = tauOp (sigmaOp p) then gs3Perm else gs3BarPerm
/-- Inverse order-3 GS permutation sending $p = (L_J, \overline{L}_I) \mapsto
(L_K, \overline{L}_J)$ for $\overline{\mathcal{T}}_5$ (eq. (3.38)). -/
def cyclicPerm (p : PolarizationPair) : Equiv.Perm TrialityLabel := (antiCyclicPerm p)⁻¹
/-- `antiCyclicPerm p` is either `gs3Perm` or `gs3BarPerm`. -/
theorem antiCyclicPerm_mem (p : PolarizationPair) :
    antiCyclicPerm p = gs3Perm ∨ antiCyclicPerm p = gs3BarPerm := by
  dsimp [antiCyclicPerm]; split_ifs <;> simp
/-- `cyclicPerm p` is either `gs3Perm` or `gs3BarPerm`. -/
theorem cyclicPerm_mem (p : PolarizationPair) :
    cyclicPerm p = gs3Perm ∨ cyclicPerm p = gs3BarPerm := by
  rcases antiCyclicPerm_mem p with h | h <;> simp [cyclicPerm, h, gs3Perm_inv, gs3BarPerm_inv]
/-- `antiCyclicPerm p` maps `p` to `tauOp (sigmaOp p) = (L_I, \overline{L}_K)`. -/
@[simp] theorem antiCyclicPerm_smul (p : PolarizationPair) :
    antiCyclicPerm p • p = tauOp (sigmaOp p) := by
  dsimp [antiCyclicPerm]; split_ifs with h
  · exact h
  · exact (triality_perm_dichotomy p).elim (fun ⟨h1, _⟩ ↦ absurd h1 h) (·.1)
/-- `cyclicPerm p` maps `p` to `sigmaOp (tauOp p) = (L_K, \overline{L}_J)`. -/
@[simp] theorem cyclicPerm_smul (p : PolarizationPair) :
    cyclicPerm p • p = sigmaOp (tauOp p) := by
  rcases triality_perm_dichotomy p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp [cyclicPerm, antiCyclicPerm]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, gs3Perm_inv, h2]
  · have hne : gs3Perm • p ≠ tauOp (sigmaOp p) := fun h ↦ by
      have he := congrArg PolarizationPair.electric (h.trans h1.symm)
      cases hJ : p.electric <;> simp [hJ] at he
    dsimp [cyclicPerm, antiCyclicPerm]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, gs3BarPerm_inv, h2]

/-- Non-invertible triality defect $\mathcal{T}_5(M_5) = T_5(M_5) \otimes \tau\sigma(M_5)$ on
polarization pairs (eqs. (3.34)–(3.35)). -/
def defectTrialityT5 (p : PolarizationPair) : PolarizationPair :=
  tauSigmaInterface (antiCyclicPerm p • p)
/-- $\mathcal{T}_5(M_5)$ maps every absolute theory `(L_J, \overline{L}_I)` back to itself. -/
@[simp] theorem defectTrialityT5_eq_self (p : PolarizationPair) : defectTrialityT5 p = p := by
  rw [defectTrialityT5, tauSigmaInterface_def, antiCyclicPerm_smul, tauOp_tauOp, sigmaOp_sigmaOp]

/-- Non-invertible triality defect $\overline{\mathcal{T}}_5(M_5) = \overline{T}_5(M_5) \otimes
\sigma\tau(M_5)$ on polarization pairs (eqs. (3.38)–(3.39)). -/
def defectTrialityT5Bar (p : PolarizationPair) : PolarizationPair :=
  sigmaTauInterface (cyclicPerm p • p)
/-- $\overline{\mathcal{T}}_5(M_5)$ maps every absolute theory `(L_J, \overline{L}_I)` back
to itself. -/
@[simp] theorem defectTrialityT5Bar_eq_self (p : PolarizationPair) :
    defectTrialityT5Bar p = p := by
  rw [defectTrialityT5Bar, sigmaTauInterface_def, cyclicPerm_smul, sigmaOp_sigmaOp, tauOp_tauOp]

/-- Invertible loop defect $D_5^{(J)} \tau$ from Section 3.4 (line 1080). -/
def loopDefectTau (p : PolarizationPair) : PolarizationPair := gs2Perm p.electric • tauOp p
/-- `loopDefectTau` maps every absolute theory back to itself (line 1080). -/
@[simp] theorem loopDefectTau_eq_self (p : PolarizationPair) : loopDefectTau p = p := by
  obtain ⟨J, I, hne⟩ := p; rw [loopDefectTau, tauOp_def]
  cases J <;> cases I <;> try exact absurd rfl hne
  all_goals
    simp only [PolarizationPair.ext_iff, perm_smul_polarizationPair_electric,
      perm_smul_polarizationPair_magnetic, gs2Perm_apply]
    constructor <;> trivial

/-- Non-invertible loop defect $D_5^{(I)} \tau \sigma \tau$ from Section 3.4 (line 1080, eqs.
(A.18)–(A.19)). -/
def loopDefectTauSigmaTau (p : PolarizationPair) : PolarizationPair :=
  gs2Perm p.magnetic • tauOp (sigmaOp (tauOp p))
/-- `loopDefectTauSigmaTau` maps every absolute theory back to itself (line 1080). -/
@[simp] theorem loopDefectTauSigmaTau_eq_self (p : PolarizationPair) :
    loopDefectTauSigmaTau p = p := by
  obtain ⟨J, I, hne⟩ := p; rw [loopDefectTauSigmaTau, tauOp_def, sigmaOp_def, tauOp_def]
  cases J <;> cases I <;> try exact absurd rfl hne
  all_goals
    simp only [PolarizationPair.ext_iff, perm_smul_polarizationPair_electric,
      perm_smul_polarizationPair_magnetic, gs2Perm_apply]
    constructor <;> trivial

/-- The three simple 5d $S_3$-ality defects $\{\mathcal{D}_5, \mathcal{T}_5,
\overline{\mathcal{T}}_5\}$ (Section 3.4, eq. (A.22)). -/
inductive DefectKind : Type
  /-- Duality defect $\mathcal{D}_5$. -/ | D5
  /-- Triality defect $\mathcal{T}_5$. -/ | T5
  /-- Opposite triality defect $\overline{\mathcal{T}}_5$. -/ | T5Bar
  deriving DecidableEq

/-- Indicator $\delta_{(\mathcal{X}, \mathcal{T})} \in \mathbb{Z}_2$ on the dynamical bulk
field in eq. (A.22). -/
def defectTwistIndex : DefectKind → ZMod 2
  | .T5 => 1
  | _ => 0
/-- `defectTwistIndex` on `.D5` is `0`. -/
@[simp] theorem defectTwistIndex_D5 : defectTwistIndex .D5 = 0 := by rfl
/-- `defectTwistIndex` on `.T5` is `1`. -/
@[simp] theorem defectTwistIndex_T5 : defectTwistIndex .T5 = 1 := by rfl
/-- `defectTwistIndex` on `.T5Bar` is `0`. -/
@[simp] theorem defectTwistIndex_T5Bar : defectTwistIndex .T5Bar = 0 := by rfl

/-- Indicator $\delta_{(\mathcal{X}, \overline{\mathcal{T}})} \in \mathbb{Z}_2$ on the
classical background field in eq. (A.22). -/
def defectAntiTwistIndex : DefectKind → ZMod 2
  | .T5Bar => 1
  | _ => 0
/-- `defectAntiTwistIndex` on `.D5` is `0`. -/
@[simp] theorem defectAntiTwistIndex_D5 : defectAntiTwistIndex .D5 = 0 := by rfl
/-- `defectAntiTwistIndex` on `.T5` is `0`. -/
@[simp] theorem defectAntiTwistIndex_T5 : defectAntiTwistIndex .T5 = 0 := by rfl
/-- `defectAntiTwistIndex` on `.T5Bar` is `1`. -/
@[simp] theorem defectAntiTwistIndex_T5Bar : defectAntiTwistIndex .T5Bar = 1 := by rfl

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
private lemma stackSptOp_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) :
    stackSptOp q Z = fun C ↦ Z C * modTwoSign (q C) := rfl

section BulkOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

private lemma gaugeOp_eq (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) (Z : V → ℂ) :
    gaugeOp B N Z = fun C ↦ N * ∑ c : V, Z c * modTwoSign (B c C) := rfl
private lemma twistedGaugeOp_eq (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) :
    twistedGaugeOp B N q Z = fun C ↦ N * ∑ c : V, Z c * modTwoSign (q c + B c C) := rfl
private lemma gaugeStackOp_eq (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) :
    gaugeStackOp B N q Z = fun C ↦ N * ∑ c : V, Z c * modTwoSign (B c C + q C) := rfl
private lemma arfKervairePartition_eq (N : ℂ) (q : QuadraticForm (ZMod 2) V) :
    arfKervairePartition N q = N * ∑ c : V, modTwoSign (q c) := rfl

/-- Half-space duality defect operator $\mathcal{D}_5$ on
$H^3(M_6^{\ge 0}, M_{5|0}; \mathbb{Z}_2)$ (eq. (3.18)). -/
def halfSpaceDualityOp (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ) (Z : V → ℂ) (C₃ : V) : ℂ :=
  gaugeOp B N₆ Z C₃
/-- Definitional equation for `halfSpaceDualityOp`. -/
theorem halfSpaceDualityOp_def (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ) (Z : V → ℂ)
    (C₃ : V) : halfSpaceDualityOp B N₆ Z C₃ = gaugeOp B N₆ Z C₃ := by rfl

/-- Half-space triality defect operator $\mathcal{T}_5$ on $H^3(M_6^{\ge 0}, M_{5|0};
\mathbb{Z}_2)$ (eq. (3.35)). -/
def halfSpaceTrialityOp (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C₃ : V) : ℂ := twistedGaugeOp B N₆ q Z C₃
/-- Definitional equation for `halfSpaceTrialityOp`. -/
theorem halfSpaceTrialityOp_def (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C₃ : V) :
    halfSpaceTrialityOp B N₆ q Z C₃ = twistedGaugeOp B N₆ q Z C₃ := by rfl

/-- Half-space opposite triality defect operator $\overline{\mathcal{T}}_5$ on
$H^3(M_6^{\ge 0}, M_{5|0}; \mathbb{Z}_2)$ (eq. (3.39)). -/
def halfSpaceTrialityBarOp (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C₃ : V) : ℂ := gaugeStackOp B N₆ q Z C₃
/-- Definitional equation for `halfSpaceTrialityBarOp`. -/
theorem halfSpaceTrialityBarOp_def (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C₃ : V) :
    halfSpaceTrialityBarOp B N₆ q Z C₃ = gaugeStackOp B N₆ q Z C₃ := by rfl

/-- Unified half-space defect operator $\mathcal{X}_5 \in \{\mathcal{D}_5, \mathcal{T}_5,
\overline{\mathcal{T}}_5\}$ (eq. (A.22)). -/
def halfSpaceDefectOp (X : DefectKind) (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C₃ : V) : ℂ :=
  match X with
  | .D5 => halfSpaceDualityOp B N₆ Z C₃
  | .T5 => halfSpaceTrialityOp B N₆ q Z C₃
  | .T5Bar => halfSpaceTrialityBarOp B N₆ q Z C₃
/-- Evaluation of `halfSpaceDefectOp` on `.D5`. -/
@[simp] theorem halfSpaceDefectOp_D5 (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C₃ : V) :
    halfSpaceDefectOp .D5 B N₆ q Z C₃ = halfSpaceDualityOp B N₆ Z C₃ := by rfl
/-- Evaluation of `halfSpaceDefectOp` on `.T5`. -/
@[simp] theorem halfSpaceDefectOp_T5 (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C₃ : V) :
    halfSpaceDefectOp .T5 B N₆ q Z C₃ = halfSpaceTrialityOp B N₆ q Z C₃ := by rfl
/-- Evaluation of `halfSpaceDefectOp` on `.T5Bar`. -/
@[simp] theorem halfSpaceDefectOp_T5Bar (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C₃ : V) :
    halfSpaceDefectOp .T5Bar B N₆ q Z C₃ = halfSpaceTrialityBarOp B N₆ q Z C₃ := by rfl

/-- Unified indicator formula (eq. (A.22)): $\mathcal{X}_5 Z(C_3) = N_6 \sum_{c_3} Z(c_3)
(-1)^{\delta_{(\mathcal{X}, \mathcal{T})} q(c_3) + B(c_3, C_3) +
\delta_{(\mathcal{X}, \overline{\mathcal{T}})} q(C_3)}$. -/
theorem halfSpaceDefectOp_eq (X : DefectKind) (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C₃ : V) :
    halfSpaceDefectOp X B N₆ q Z C₃ = N₆ * ∑ c₃ : V, Z c₃ * modTwoSign
      (defectTwistIndex X • q c₃ + B c₃ C₃ + defectAntiTwistIndex X • q C₃) := by
  cases X <;> simp only [halfSpaceDefectOp, halfSpaceDualityOp, halfSpaceTrialityOp,
    halfSpaceTrialityBarOp, gaugeOp_eq, twistedGaugeOp_eq, gaugeStackOp_eq,
    defectTwistIndex, defectAntiTwistIndex, zero_smul, one_smul, zero_add, add_zero]

/-- Half-space two-field presentation of the condensation defect $\mathcal{C}_5^{(\ell)}(M_5)$
with $\ell \in \mathbb{Z}_2$ (eq. (A.20), line 2162). -/
def halfSpaceCondensationOp (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (ℓ : ZMod 2) (Z : V → ℂ) (C₃ : V) : ℂ :=
  N₆ ^ 2 * ∑ c₁ : V, ∑ c₂ : V, Z c₁ * modTwoSign (ℓ • q c₁ + B c₁ c₂ + B c₂ C₃ + ℓ • q C₃)
/-- Definitional equation for `halfSpaceCondensationOp`. -/
theorem halfSpaceCondensationOp_def (B : LinearMap.BilinForm (ZMod 2) V) (N₆ : ℂ)
    (q : QuadraticForm (ZMod 2) V) (ℓ : ZMod 2) (Z : V → ℂ) (C₃ : V) :
    halfSpaceCondensationOp B N₆ q ℓ Z C₃ = N₆ ^ 2 * ∑ c₁ : V, ∑ c₂ : V,
      Z c₁ * modTwoSign (ℓ • q c₁ + B c₁ c₂ + B c₂ C₃ + ℓ • q C₃) := by rfl

/-- Integrating out $c_2$ in `halfSpaceCondensationOp` enforces $c_1 = C_3$, canceling
$\ell q(c_1) + \ell q(C_3) \equiv 0 \pmod 2$ and producing $N_6^2 |V| \cdot Z(C_3)$ (lines 2182,
2187). -/
theorem halfSpaceCondensationOp_eq {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (N₆ : ℂ) (q : QuadraticForm (ZMod 2) V)
    (ℓ : ZMod 2) (Z : V → ℂ) (C₃ : V) :
    halfSpaceCondensationOp B N₆ q ℓ Z C₃ = (N₆ ^ 2 * (Fintype.card V : ℂ)) * Z C₃ := by
  classical
  have hsum : ∀ c₁ : V, ∑ c₂ : V, modTwoSign (B (c₁ + C₃) c₂) =
      if c₁ = C₃ then (Fintype.card V : ℂ) else 0 := fun c₁ ↦ by
    rw [sum_modTwoSign_bilin_eq_ite hB (c₁ + C₃), show c₁ + C₃ = 0 ↔ c₁ = C₃ from ⟨fun h ↦ by
      simpa [add_assoc, zmod2_add_self] using congrArg (· + C₃) h,
      fun h ↦ h ▸ zmod2_add_self _⟩]
  have hfact : ∀ c₁ : V,
      ∑ c₂ : V, Z c₁ * modTwoSign (ℓ • q c₁ + B c₁ c₂ + B c₂ C₃ + ℓ • q C₃) =
        Z c₁ * modTwoSign (ℓ • q c₁ + ℓ • q C₃) * ∑ c₂ : V, modTwoSign (B (c₁ + C₃) c₂) :=
    fun c₁ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      rw [show ℓ • q c₁ + B c₁ c₂ + B c₂ C₃ + ℓ • q C₃ = (ℓ • q c₁ + ℓ • q C₃) + B (c₁ + C₃) c₂
        from (by rw [map_add, LinearMap.add_apply, hBsymm.eq C₃ c₂]; ring),
        modTwoSign_add, mul_assoc]
  rw [halfSpaceCondensationOp_def]; simp_rw [hfact, hsum, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, zmod2_add_self, modTwoSign_zero, mul_one]; ring

end BulkOperators

section CollarAndTQFT

variable (M₅ : Type) [TopologicalSpace M₅]
  [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅]

/-- Cup coupling on the collar $[0,1] \times M_5$ with a boundary 3-cocycle $C_{3,\mathrm{bdry}}
\in H^3(M_5; \mathbb{Z}_2)$, transported across `collarSuspensionCohomologyEquiv` (eq. (3.19)).
-/
def collarCoupling (c₃ : (collarPair M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3)
    (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) : ZMod 2 :=
  intersectionPairing5 M₅ (collarSuspensionCohomologyEquiv (ZMod 2) M₅ 2 c₃) C₃_bdry
/-- Definitional characterization of `collarCoupling`. -/
theorem collarCoupling_def (c₃ : (collarPair M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3)
    (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :
    collarCoupling M₅ c₃ C₃_bdry =
      intersectionPairing5 M₅ (collarSuspensionCohomologyEquiv (ZMod 2) M₅ 2 c₃) C₃_bdry := by rfl

@[instance_reducible] private def collarCoh3Fintype
    [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)] :
    Fintype ((collarPair M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :=
  let _ := Fintype.ofFinite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)
  Fintype.ofEquiv _ (collarSuspensionCohomologyEquiv (ZMod 2) M₅ 2).symm.toEquiv

/-- One-field collar integral factor on $([0,1] \times M_5, \{0,1\} \times M_5)$ with Bockstein
twist $\ell \in \mathbb{Z}_2$ (eqs. (3.22)–(3.24), (3.41)–(3.42), (A.14)). -/
def collarIntegralFactor [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (ℓ : ZMod 2) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) : ℂ :=
  let _ := collarCoh3Fintype M₅
  (relGaugingNorm6 (collarPair M₅) : ℂ) *
    ∑ c₃, modTwoSign (ℓ • collarBocksteinRefinement M₅ c₃ + collarCoupling M₅ c₃ C₃_bdry)

/-- Rewriting `collarIntegralFactor` over $H^2(M_5; \mathbb{Z}_2)$ (eq. (3.22), (A.14)). -/
theorem collarIntegralFactor_eq_cohomology
    [Fintype ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (ℓ : ZMod 2) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :
    collarIntegralFactor M₅ ℓ C₃_bdry = (gaugingNorm5 (TopCat.of M₅) : ℂ) *
      ∑ b₂, modTwoSign (ℓ • bocksteinDiscreteTorsion M₅ b₂ +
        intersectionPairing5 M₅ b₂ C₃_bdry) := by
  let _ := collarCoh3Fintype M₅; dsimp [collarIntegralFactor]; rw [relGaugingNorm6_collarPair]
  congr 1; exact Fintype.sum_equiv (collarSuspensionCohomologyEquiv (ZMod 2) M₅ 2).toEquiv _ _
    fun c₃ ↦ by
      simp only [LinearEquiv.coe_toEquiv, collarBocksteinRefinement_apply, collarCoupling_def]

/-- Rewriting `collarIntegralFactor` over $H_3(M_5; \mathbb{Z}_2)$ via Poincaré duality
(eqs. (3.41)–(3.42), (A.15)). -/
theorem collarIntegralFactor_eq_homology
    [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (ℓ : ZMod 2) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3)
    [Fintype (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj Z2Mod).obj
      (TopCat.of M₅))] :
    collarIntegralFactor M₅ ℓ C₃_bdry = (gaugingNorm5 (TopCat.of M₅) : ℂ) *
      ∑ M₃, modTwoSign (ℓ • homologyDiscreteTorsion M₅ M₃ +
        ((TopCat.of M₅).singularKronecker (ZMod 2) 3 C₃_bdry) M₃) := by
  let _ := Fintype.ofFinite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)
  rw [collarIntegralFactor_eq_cohomology]; congr 1
  exact Fintype.sum_equiv (TopologicalSpace.poincareCapSubEquiv (ZMod 2) 5 M₅
    (by decide : 2 ≤ 5)).toEquiv _ _ fun b₂ ↦ by
    dsimp; rw [homologyDiscreteTorsion_poincare, singularKronecker_poincare_cup]

/-- Two-field collar integral factor on $([0,1] \times M_5, \{0,1\} \times M_5)$ arising in
fusions starting with $\mathcal{C}_5^{(\ell)}(M_5)$ (eq. (3.43), (A.21)). -/
def collarTwoFieldFactor [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (ℓ : ZMod 2) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) : ℂ :=
  let _ := collarCoh3Fintype M₅
  (relGaugingNorm6 (collarPair M₅) : ℂ) ^ 2 *
    ∑ c₁, ∑ c₂, modTwoSign (ℓ • collarBocksteinRefinement M₅ c₁ + collarCoupling M₅ c₂ C₃_bdry)

/-- Rewriting `collarTwoFieldFactor` over $H^2(M_5; \mathbb{Z}_2) \times H^2(M_5; \mathbb{Z}_2)$
via `collarSuspensionCohomologyEquiv` (eq. (A.21)). -/
theorem collarTwoFieldFactor_eq_cohomology
    [Fintype ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (ℓ : ZMod 2) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :
    collarTwoFieldFactor M₅ ℓ C₃_bdry = (gaugingNorm5 (TopCat.of M₅) : ℂ) ^ 2 *
      ∑ b₂I, ∑ b₂J, modTwoSign (ℓ • bocksteinDiscreteTorsion M₅ b₂I +
        intersectionPairing5 M₅ b₂J C₃_bdry) := by
  let _ := collarCoh3Fintype M₅; dsimp [collarTwoFieldFactor]; rw [relGaugingNorm6_collarPair]
  congr 1
  refine Fintype.sum_equiv (collarSuspensionCohomologyEquiv (ZMod 2) M₅ 2).toEquiv _ _ fun c₁ ↦ ?_
  exact Fintype.sum_equiv (collarSuspensionCohomologyEquiv (ZMod 2) M₅ 2).toEquiv _ _ fun c₂ ↦ by
    simp only [LinearEquiv.coe_toEquiv, collarBocksteinRefinement_apply, collarCoupling_def]

/-- Condensation defect $\mathcal{C}_5^{(\ell)}(M_5)$ with discrete torsion
$\ell \in \mathbb{Z}_2$ (eqs. (3.41)–(3.42), (A.15)). -/
def condensationDefect [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (ℓ : ZMod 2)
    (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) : ℂ :=
  relChiInv P * collarIntegralFactor M₅ ℓ C₃_bdry
/-- Condensation defect without discrete torsion $\mathcal{C}_5^{(0)}(M_5)$ (eq. (3.41)). -/
def condensationDefect0 [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) : ℂ :=
  condensationDefect M₅ P 0 C₃_bdry
/-- Definitional relation `condensationDefect0 = condensationDefect ... 0`. -/
theorem condensationDefect0_def
    [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :
    condensationDefect0 M₅ P C₃_bdry = condensationDefect M₅ P 0 C₃_bdry := by rfl
/-- Condensation defect with Bockstein discrete torsion $\mathcal{C}_5^{(1)}(M_5)$
(eq. (3.42)). -/
def condensationDefect1 [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) : ℂ :=
  condensationDefect M₅ P 1 C₃_bdry
/-- Definitional relation `condensationDefect1 = condensationDefect ... 1`. -/
theorem condensationDefect1_def
    [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :
    condensationDefect1 M₅ P C₃_bdry = condensationDefect M₅ P 1 C₃_bdry := by rfl

/-- Homological formula for $\mathcal{C}_5^{(0)}(M_5)$ (eq. (3.41)): $\chi_{M_6^{\ge 0}}^{-1}
N_{(M_5, \mathbb{Z}_2)} \sum_{M_3 \in H_3(M_5; \mathbb{Z}_2)} (-1)^{\int_{M_3} C_3^{(I)}}$. -/
theorem condensationDefect0_eq_homology_sum
    [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3)
    [Fintype (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj Z2Mod).obj
      (TopCat.of M₅))] :
    condensationDefect0 M₅ P C₃_bdry = relChiInv P * (gaugingNorm5 (TopCat.of M₅) : ℂ) *
      ∑ M₃, modTwoSign (((TopCat.of M₅).singularKronecker (ZMod 2) 3 C₃_bdry) M₃) := by
  rw [condensationDefect0_def, condensationDefect, collarIntegralFactor_eq_homology]
  simp [mul_assoc]

/-- Homological formula for $\mathcal{C}_5^{(1)}(M_5)$ (eq. (3.42), (A.15)):
$\chi_{M_6^{\ge 0}}^{-1} N_{(M_5, \mathbb{Z}_2)} \sum_{M_3 \in H_3(M_5; \mathbb{Z}_2)}
(-1)^{Q(M_5, M_3) + \int_{M_3} C_3^{(I)}}$. -/
theorem condensationDefect1_eq_homology_sum
    [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3)
    [Fintype (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj Z2Mod).obj
      (TopCat.of M₅))] :
    condensationDefect1 M₅ P C₃_bdry = relChiInv P * (gaugingNorm5 (TopCat.of M₅) : ℂ) *
      ∑ M₃, modTwoSign (homologyDiscreteTorsion M₅ M₃ +
        ((TopCat.of M₅).singularKronecker (ZMod 2) 3 C₃_bdry) M₃) := by
  rw [condensationDefect1_def, condensationDefect, collarIntegralFactor_eq_homology]
  simp [mul_assoc]

/-- Five-dimensional Dijkgraaf–Witten partition function $(\mathcal{Z}_2)_{2\ell}^{(I)}(M_5)$
evaluated over $H^2(M_5; \mathbb{Z}_2)$ (eqs. (3.43), (A.21)). -/
def z2DW5 [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (ℓ : ZMod 2)
    (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) : ℂ :=
  let _ := Fintype.ofFinite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)
  relChiInv P * (gaugingNorm5 (TopCat.of M₅) : ℂ) ^ 2 *
    ∑ b₂I, ∑ b₂J, modTwoSign (ℓ • bocksteinDiscreteTorsion M₅ b₂I +
      intersectionPairing5 M₅ b₂J C₃_bdry)
/-- Definitional equation for `z2DW5`. -/
theorem z2DW5_def [Fintype ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (ℓ : ZMod 2)
    (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :
    z2DW5 M₅ P ℓ C₃_bdry = relChiInv P * (gaugingNorm5 (TopCat.of M₅) : ℂ) ^ 2 *
      ∑ b₂I, ∑ b₂J, modTwoSign (ℓ • bocksteinDiscreteTorsion M₅ b₂I +
        intersectionPairing5 M₅ b₂J C₃_bdry) := by dsimp [z2DW5]; convert rfl

/-- Exact bridge `relChiInv P * collarTwoFieldFactor M₅ ℓ C₃_bdry = z2DW5 M₅ P ℓ C₃_bdry`. -/
theorem relChiInv_mul_collarTwoFieldFactor
    [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (ℓ : ZMod 2)
    (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :
    relChiInv P * collarTwoFieldFactor M₅ ℓ C₃_bdry = z2DW5 M₅ P ℓ C₃_bdry := by
  let _ := Fintype.ofFinite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)
  rw [collarTwoFieldFactor_eq_cohomology, z2DW5_def, mul_assoc]

/-- Exact relation between $(\mathcal{Z}_2)_{2\ell}^{(I)}(M_5)$ and
$\mathcal{C}_5^{(\ell)}(M_5)$ at $C_{3,\mathrm{bdry}} = 0$: they differ by
$N_{(M_5, \mathbb{Z}_2)} |H^2(M_5; \mathbb{Z}_2)|$. -/
theorem z2DW5_zero_eq_factor_mul_condensationDefect
    [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
    (P : TopPair) (ℓ : ZMod 2) :
    z2DW5 M₅ P ℓ 0 =
      ((gaugingNorm5 (TopCat.of M₅) : ℂ) * (modTwoCohCard (TopCat.of M₅) 2 : ℂ)) *
        condensationDefect M₅ P ℓ 0 := by
  let _ := Fintype.ofFinite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)
  rw [z2DW5_def, condensationDefect, collarIntegralFactor_eq_cohomology]
  simp_rw [map_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← modTwoCohCard_eq_natCard, ← Finset.mul_sum]; ring

end CollarAndTQFT

/-- Half-space Arf–Kervaire TQFT coefficient $\mathcal{Z}_{Y, M_6^{\ge 0}} =
\chi_{M_6^{\ge 0}} \, N_{(M_6^{\ge 0}, M_{5|0}; \mathbb{Z}_2)} \sum_{c_3} (-1)^{\bar{q}(c_3)}$
(eqs. (3.43), (A.17)). -/
def zYHalfSpace {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (P : TopPair) (q : QuadraticForm (ZMod 2) V) : ℂ :=
  (relChiInv P)⁻¹ * arfKervairePartition (relGaugingNorm6 P : ℂ) q
/-- Definitional equation for `zYHalfSpace`. -/
theorem zYHalfSpace_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (P : TopPair) (q : QuadraticForm (ZMod 2) V) :
    zYHalfSpace P q = (relChiInv P)⁻¹ * arfKervairePartition (relGaugingNorm6 P : ℂ) q := by rfl

end HalfSpaceDefects

/-! ## 4. Half-Space Fusion Compositions and All 12 $S_3$-ality Fusion Laws -/

section FusionLaws

section Definitions

variable (M₅ : Type) [TopologicalSpace M₅]
  [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅]
  [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)]
  (P : TopPair) {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C₃ : V)
  (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3)

/-- Half-space $\epsilon \to 0$ partition function for $\mathcal{D}_5 \otimes \mathcal{D}_5$
(eq. (3.44), (A.2)–(A.8)). -/
def fuseHalfSpaceDD : ℂ := collarIntegralFactor M₅ 0 C₃_bdry *
  gaugeOp B (relGaugingNorm6 P : ℂ) (gaugeOp B (relGaugingNorm6 P : ℂ) Z) C₃

/-- Half-space $\epsilon \to 0$ partition function for $\overline{\mathcal{T}}_5 \otimes
\mathcal{T}_5$ (eq. (3.45), (A.4)–(A.9)). -/
def fuseHalfSpaceTBarT : ℂ := collarIntegralFactor M₅ 0 C₃_bdry *
  twistedGaugeOp B (relGaugingNorm6 P : ℂ) q (gaugeStackOp B (relGaugingNorm6 P : ℂ) q Z) C₃

/-- Half-space $\epsilon \to 0$ partition function for $\mathcal{T}_5 \otimes
\overline{\mathcal{T}}_5$ (eq. (3.46), (A.11)–(A.15)). -/
def fuseHalfSpaceTTBar : ℂ := collarIntegralFactor M₅ 1 C₃_bdry *
  gaugeStackOp B (relGaugingNorm6 P : ℂ) q (twistedGaugeOp B (relGaugingNorm6 P : ℂ) q Z) C₃

/-- Half-space $\epsilon \to 0$ partition function for $\mathcal{T}_5 \otimes \mathcal{T}_5$
(eq. (3.47), (A.16)–(A.17)). -/
def fuseHalfSpaceTT : ℂ := collarIntegralFactor M₅ 1 C₃_bdry *
  twistedGaugeOp B (relGaugingNorm6 P : ℂ) q (twistedGaugeOp B (relGaugingNorm6 P : ℂ) q Z) C₃

/-- Half-space $\epsilon \to 0$ partition function for $\overline{\mathcal{T}}_5 \otimes
\overline{\mathcal{T}}_5$ (eq. (3.48)). -/
def fuseHalfSpaceTBarTBar : ℂ := collarIntegralFactor M₅ 0 C₃_bdry *
  gaugeStackOp B (relGaugingNorm6 P : ℂ) q (gaugeStackOp B (relGaugingNorm6 P : ℂ) q Z) C₃

/-- Half-space $\epsilon \to 0$ partition function for $\mathcal{D}_5 \otimes
\overline{\mathcal{T}}_5$ (eq. (3.49)). -/
def fuseHalfSpaceDTBar : ℂ := collarIntegralFactor M₅ 0 C₃_bdry *
  stackSptOp q (gaugeOp B (relGaugingNorm6 P : ℂ) (gaugeOp B (relGaugingNorm6 P : ℂ) Z)) C₃

/-- Half-space $\epsilon \to 0$ partition function for $\mathcal{T}_5 \otimes \mathcal{D}_5$
(eq. (3.50)). -/
def fuseHalfSpaceTD : ℂ := collarIntegralFactor M₅ 1 C₃_bdry *
  gaugeOp B (relGaugingNorm6 P : ℂ) (twistedGaugeOp B (relGaugingNorm6 P : ℂ) q Z) C₃

/-- Half-space $\epsilon \to 0$ partition function for $\mathcal{D}_5 \otimes \mathcal{T}_5$
(eq. (3.51), (A.18)). -/
def fuseHalfSpaceDT : ℂ := collarIntegralFactor M₅ 0 C₃_bdry *
  twistedGaugeOp B (relGaugingNorm6 P : ℂ) q (gaugeOp B (relGaugingNorm6 P : ℂ) Z) C₃

/-- Half-space $\epsilon \to 0$ partition function for $\overline{\mathcal{T}}_5 \otimes
\mathcal{D}_5$ (eq. (3.51), (A.19)). -/
def fuseHalfSpaceTBarD : ℂ := collarIntegralFactor M₅ 0 C₃_bdry *
  ((relGaugingNorm6 P : ℂ) ^ 2 *
    ∑ c₂ : V, ∑ c₁ : V, Z c₁ * modTwoSign (B c₁ c₂ + q c₂ + B c₂ C₃))

/-- Half-space $\epsilon \to 0$ partition function for $\mathcal{C}_5^{(\ell)} \otimes
\mathcal{X}_5$ (eq. (3.52a), (A.20)–(A.23)). -/
def fuseHalfSpaceCX (ℓ : ZMod 2) (X : DefectKind) : ℂ := collarTwoFieldFactor M₅ ℓ C₃_bdry *
  halfSpaceCondensationOp B (relGaugingNorm6 P : ℂ) q ℓ
    (halfSpaceDefectOp X B (relGaugingNorm6 P : ℂ) q Z) C₃

/-- Half-space $\epsilon \to 0$ partition function for $\mathcal{X}_5 \otimes
\mathcal{C}_5^{(\ell)}$ (eq. (3.52b), (A.24)). -/
def fuseHalfSpaceXC (X : DefectKind) (ℓ : ZMod 2) : ℂ :=
  collarIntegralFactor M₅ (defectTwistIndex X) C₃_bdry *
    halfSpaceCondensationOp B (relGaugingNorm6 P : ℂ) q ℓ
      (halfSpaceDefectOp X B (relGaugingNorm6 P : ℂ) q Z) C₃

/-- Half-space $\epsilon \to 0$ partition function for $\mathcal{C}_5^{(\ell)} \otimes
\mathcal{C}_5^{(\ell')}$ (eq. (3.52c)). -/
def fuseHalfSpaceCC (ℓ ℓ' : ZMod 2) : ℂ := collarTwoFieldFactor M₅ ℓ C₃_bdry *
  halfSpaceCondensationOp B (relGaugingNorm6 P : ℂ) q ℓ
    (halfSpaceCondensationOp B (relGaugingNorm6 P : ℂ) q ℓ' Z) C₃

end Definitions

private lemma norm_sq_card_eq_relChiInv (P : TopPair)
    [Fintype (P.singularCohomology Z2Mod (ZMod 2) Z2Mod 3)] :
    (relGaugingNorm6 P : ℂ) ^ 2 *
        (Fintype.card (P.singularCohomology Z2Mod (ZMod 2) Z2Mod 3) : ℂ) = relChiInv P := by
  rw [relChiInv_def, ← Nat.card_eq_fintype_card, ← modTwoRelCohCard_eq_natCard]
private lemma finite_coh3_of_le_two (P : TopPair)
    [Finite (P.singularCohomology Z2Mod (ZMod 2) Z2Mod 3)]
    (hfin : ∀ k ≤ 2, Finite (P.singularCohomology Z2Mod (ZMod 2) Z2Mod k)) :
    ∀ k ≤ 3, Finite (P.singularCohomology Z2Mod (ZMod 2) Z2Mod k) := fun k hk ↦
  (Nat.eq_or_lt_of_le hk).elim (fun h ↦ h ▸ ‹_›) fun h ↦ hfin k (Nat.lt_succ_iff.mp h)

section Proofs

variable (M₅ : Type) [TopologicalSpace M₅]
  [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 M₅]
  [Finite ((TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)] {P : TopPair}
  [Fintype (P.singularCohomology Z2Mod (ZMod 2) Z2Mod 3)]
  {B : LinearMap.BilinForm (ZMod 2) (P.singularCohomology Z2Mod (ZMod 2) Z2Mod 3)}
  {q : QuadraticForm (ZMod 2) (P.singularCohomology Z2Mod (ZMod 2) Z2Mod 3)}
  (Z : P.singularCohomology Z2Mod (ZMod 2) Z2Mod 3 → ℂ)
  (C₃ : P.singularCohomology Z2Mod (ZMod 2) Z2Mod 3)
  (C₃_bdry : (TopCat.of M₅).singularCohomology Z2Mod (ZMod 2) Z2Mod 3)

/-- **Fusion law (3.44)**: $\mathcal{D}_5(M_5) \otimes \mathcal{D}_5(M_5) =
\mathcal{C}_5^{(0)}(M_5)$. -/
theorem fusion_D5_D5 (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    fuseHalfSpaceDD M₅ P B Z C₃ C₃_bdry = condensationDefect0 M₅ P C₃_bdry * Z C₃ := by
  rw [fuseHalfSpaceDD, gaugeOp_comp_gaugeOp hB hBsymm, Pi.smul_apply, smul_eq_mul,
    norm_sq_card_eq_relChiInv, condensationDefect0_def, condensationDefect]; ring

/-- **Fusion law (3.45)**: $\overline{\mathcal{T}}_5(M_5) \otimes \mathcal{T}_5(M_5) =
\mathcal{C}_5^{(0)}(M_5)$. -/
theorem fusion_T5Bar_T5 (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    fuseHalfSpaceTBarT M₅ P B q Z C₃ C₃_bdry = condensationDefect0 M₅ P C₃_bdry * Z C₃ := by
  rw [fuseHalfSpaceTBarT, twistedGaugeOp_comp_gaugeStackOp hB hBsymm, Pi.smul_apply, smul_eq_mul,
    norm_sq_card_eq_relChiInv, condensationDefect0_def, condensationDefect]; ring

/-- **Fusion law (3.46)**: $\mathcal{T}_5(M_5) \otimes \overline{\mathcal{T}}_5(M_5) =
\mathcal{C}_5^{(1)}(M_5)$. -/
theorem fusion_T5_T5Bar (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    fuseHalfSpaceTTBar M₅ P B q Z C₃ C₃_bdry = condensationDefect1 M₅ P C₃_bdry * Z C₃ := by
  rw [fuseHalfSpaceTTBar, gaugeStackOp_comp_twistedGaugeOp hB hBsymm, Pi.smul_apply, smul_eq_mul,
    norm_sq_card_eq_relChiInv, condensationDefect1_def, condensationDefect]; ring

/-- **Fusion law (3.47)**: $\mathcal{T}_5(M_5) \otimes \mathcal{T}_5(M_5) =
\mathcal{Z}_{Y, M_6^{\ge 0}} \, \mathcal{C}_5^{(1)}(M_5) \otimes \overline{\mathcal{T}}_5(M_5)$
(eqs. (3.47), (A.16)–(A.17)). -/
theorem fusion_T5_T5 (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (hfin : ∀ k ≤ 2, Finite (P.singularCohomology Z2Mod (ZMod 2) Z2Mod k)) :
    fuseHalfSpaceTT M₅ P B q Z C₃ C₃_bdry =
      zYHalfSpace P q * (condensationDefect1 M₅ P C₃_bdry *
        halfSpaceTrialityBarOp B (relGaugingNorm6 P : ℂ) q Z C₃) := by
  have hne : relChiInv P ≠ 0 := relChiInv_ne_zero P (finite_coh3_of_le_two P hfin)
  rw [fuseHalfSpaceTT, twistedGaugeOp_comp_twistedGaugeOp hq, Pi.smul_apply, smul_eq_mul,
    zYHalfSpace_def, condensationDefect1_def, condensationDefect, halfSpaceTrialityBarOp_def]
  field_simp

/-- **Fusion law (3.48)**: $\overline{\mathcal{T}}_5(M_5) \otimes \overline{\mathcal{T}}_5(M_5)
= \mathcal{Z}_{Y, M_6^{\ge 0}} \, \mathcal{C}_5^{(0)}(M_5) \otimes \mathcal{T}_5(M_5)$ (eqs.
(3.48), (A.17)). -/
theorem fusion_T5Bar_T5Bar (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (hfin : ∀ k ≤ 2, Finite (P.singularCohomology Z2Mod (ZMod 2) Z2Mod k)) :
    fuseHalfSpaceTBarTBar M₅ P B q Z C₃ C₃_bdry =
      zYHalfSpace P q * (condensationDefect0 M₅ P C₃_bdry *
        halfSpaceTrialityOp B (relGaugingNorm6 P : ℂ) q Z C₃) := by
  have hne : relChiInv P ≠ 0 := relChiInv_ne_zero P (finite_coh3_of_le_two P hfin)
  rw [fuseHalfSpaceTBarTBar, gaugeStackOp_comp_gaugeStackOp hq, Pi.smul_apply, smul_eq_mul,
    zYHalfSpace_def, condensationDefect0_def, condensationDefect, halfSpaceTrialityOp_def]
  field_simp

/-- **Fusion law (3.49)**: $\mathcal{D}_5(M_5) \otimes \overline{\mathcal{T}}_5(M_5) =
\mathcal{C}_5^{(0)}(M_5) \, e^{i\pi \int_{M_6^{\ge 0}} \bar{q}(C_3^{(I)})}$. -/
theorem fusion_D5_T5Bar (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    fuseHalfSpaceDTBar M₅ P B q Z C₃ C₃_bdry =
      condensationDefect0 M₅ P C₃_bdry * modTwoSign (q C₃) * Z C₃ := by
  rw [fuseHalfSpaceDTBar, gaugeOp_comp_gaugeOp hB hBsymm, stackSptOp_eq]; dsimp only
  rw [Pi.smul_apply, smul_eq_mul, norm_sq_card_eq_relChiInv, condensationDefect0_def,
    condensationDefect]; ring

/-- **Fusion law (3.50)**: $\mathcal{T}_5(M_5) \otimes \mathcal{D}_5(M_5) =
\mathcal{C}_5^{(1)}(M_5) \, e^{i\pi \int_{M_6^{\ge 0}} \bar{q}(C_3^{(I)})}$. -/
theorem fusion_T5_D5 (hB : B.Nondegenerate) (hBsymm : B.IsSymm) :
    fuseHalfSpaceTD M₅ P B q Z C₃ C₃_bdry =
      condensationDefect1 M₅ P C₃_bdry * modTwoSign (q C₃) * Z C₃ := by
  rw [fuseHalfSpaceTD, twistedGaugeOp_eq_gaugeOp_stackSptOp, gaugeOp_comp_gaugeOp hB hBsymm,
    Pi.smul_apply, smul_eq_mul, stackSptOp_eq]; dsimp only
  rw [norm_sq_card_eq_relChiInv, condensationDefect1_def, condensationDefect]; ring

/-- **Fusion law (3.51)**: $\mathcal{D}_5(M_5) \otimes \mathcal{T}_5(M_5) =
\overline{\mathcal{T}}_5(M_5) \otimes \mathcal{D}_5(M_5)$ (eq. (3.51), (A.18)–(A.19)). -/
theorem fusion_D5_T5_eq_T5Bar_D5 :
    fuseHalfSpaceDT M₅ P B q Z C₃ C₃_bdry = fuseHalfSpaceTBarD M₅ P B q Z C₃ C₃_bdry := by
  dsimp only [fuseHalfSpaceDT, fuseHalfSpaceTBarD]
  simp only [twistedGaugeOp_eq, gaugeOp_eq]; congr 1
  simp_rw [mul_assoc (relGaugingNorm6 P : ℂ), ← Finset.mul_sum]; rw [← mul_assoc, ← sq]
  congr 1; refine Finset.sum_congr rfl fun c₂ _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [add_assoc (B c₁ c₂), modTwoSign_add (B c₁ c₂), mul_assoc]

/-- Exact evaluation of both sides of `(3.51)` in terms of the non-invertible loop defect
$D_5^{(I)} \tau \sigma \tau$ (line 1080, eqs. (A.18)–(A.19)). -/
theorem fusion_D5_T5_eq_loopDefectTauSigmaTau
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (hfin : ∀ k ≤ 2, Finite (P.singularCohomology Z2Mod (ZMod 2) Z2Mod k)) :
    fuseHalfSpaceDT M₅ P B q Z C₃ C₃_bdry =
      condensationDefect0 M₅ P C₃_bdry * zYHalfSpace P q *
        stackSptOp q (twistedGaugeOp B (relGaugingNorm6 P : ℂ) q Z) C₃ := by
  have hne : relChiInv P ≠ 0 := relChiInv_ne_zero P (finite_coh3_of_le_two P hfin)
  have hquad : ∀ c₁ c₂, B c₁ c₂ + q c₂ + B c₂ C₃ =
      q (c₁ + c₂ + C₃) + (q c₁ + B c₁ C₃) + q C₃ := fun c₁ c₂ ↦ by
    have hpol := QuadraticMap.map_add q (c₁ + c₂) C₃
    rw [hq _ C₃, QuadraticMap.map_add q c₁ c₂, hq c₁ c₂, B.map_add, LinearMap.add_apply] at hpol
    rw [hpol, show B c₁ c₂ + q c₂ + B c₂ C₃ = B c₁ c₂ + q c₂ + B c₂ C₃ + (q c₁ + q c₁) +
      (q C₃ + q C₃) + (B c₁ C₃ + B c₁ C₃) by simp only [zmod2_add_self, add_zero]]; ring
  have hshift : ∀ c₁, (∑ c₂, modTwoSign (q (c₁ + c₂ + C₃))) = ∑ c, modTwoSign (q c) := fun c₁ ↦
    Fintype.sum_equiv (Equiv.addLeft (c₁ + C₃)) _ _ (by intro; dsimp; rw [add_right_comm])
  have hinner : ∀ c₁, ∑ c₂, Z c₁ * modTwoSign (B c₁ c₂ + q c₂ + B c₂ C₃) =
      (Z c₁ * modTwoSign (q c₁ + B c₁ C₃) * modTwoSign (q C₃)) * ∑ c, modTwoSign (q c) :=
    fun c₁ ↦ by
      rw [← hshift c₁, Finset.mul_sum]; refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      rw [hquad c₁ c₂, modTwoSign_add, modTwoSign_add]; ring
  rw [fusion_D5_T5_eq_T5Bar_D5, fuseHalfSpaceTBarD, condensationDefect0_def, condensationDefect,
    zYHalfSpace_def, arfKervairePartition_eq, stackSptOp_eq, twistedGaugeOp_eq]; dsimp only
  rw [Finset.sum_comm]; simp_rw [hinner, ← Finset.sum_mul]; field_simp

/-- Loop-defect evaluation for $\overline{\mathcal{T}}_5(M_5) \otimes \mathcal{D}_5(M_5)$
(eq. (A.19)). -/
theorem fusion_T5Bar_D5_eq_loopDefectTauSigmaTau
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (hfin : ∀ k ≤ 2, Finite (P.singularCohomology Z2Mod (ZMod 2) Z2Mod k)) :
    fuseHalfSpaceTBarD M₅ P B q Z C₃ C₃_bdry =
      condensationDefect0 M₅ P C₃_bdry * zYHalfSpace P q *
        stackSptOp q (twistedGaugeOp B (relGaugingNorm6 P : ℂ) q Z) C₃ :=
  (fusion_D5_T5_eq_T5Bar_D5 M₅ Z C₃ C₃_bdry).symm.trans
    (fusion_D5_T5_eq_loopDefectTauSigmaTau M₅ Z C₃ C₃_bdry hq hfin)

/-- **Fusion law (3.52a)**: $\mathcal{C}_5^{(\ell)}(M_5) \otimes \mathcal{X}_5(M_5) =
(\mathcal{Z}_2)_{2\ell}^{(I)}(M_5) \cdot \mathcal{X}_5(M_5)$ for every $\mathcal{X}_5 \in
\{\mathcal{D}_5, \mathcal{T}_5, \overline{\mathcal{T}}_5\}$ (eq. (3.52), (A.23)). -/
theorem fusion_condensation_defect (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (ℓ : ZMod 2) (X : DefectKind) :
    fuseHalfSpaceCX M₅ P B q Z C₃ C₃_bdry ℓ X =
      z2DW5 M₅ P ℓ C₃_bdry * halfSpaceDefectOp X B (relGaugingNorm6 P : ℂ) q Z C₃ := by
  rw [fuseHalfSpaceCX, halfSpaceCondensationOp_eq hB hBsymm, norm_sq_card_eq_relChiInv,
    ← mul_assoc, mul_comm (collarTwoFieldFactor M₅ ℓ C₃_bdry) (relChiInv P),
    relChiInv_mul_collarTwoFieldFactor]

/-- **Fusion law (3.52a) specializations** for $\mathcal{D}_5$, $\mathcal{T}_5$, and
$\overline{\mathcal{T}}_5$. -/
theorem fusion_condensation_defect_specializations (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (ℓ : ZMod 2) :
    fuseHalfSpaceCX M₅ P B q Z C₃ C₃_bdry ℓ .D5 =
        z2DW5 M₅ P ℓ C₃_bdry * halfSpaceDualityOp B (relGaugingNorm6 P : ℂ) Z C₃ ∧
      fuseHalfSpaceCX M₅ P B q Z C₃ C₃_bdry ℓ .T5 =
        z2DW5 M₅ P ℓ C₃_bdry * halfSpaceTrialityOp B (relGaugingNorm6 P : ℂ) q Z C₃ ∧
      fuseHalfSpaceCX M₅ P B q Z C₃ C₃_bdry ℓ .T5Bar =
        z2DW5 M₅ P ℓ C₃_bdry * halfSpaceTrialityBarOp B (relGaugingNorm6 P : ℂ) q Z C₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> exact fusion_condensation_defect M₅ Z C₃ C₃_bdry hB hBsymm ℓ _

/-- **Fusion law (3.52b)** (`main.tex` line 2189, first equality):
$\mathcal{X}_5(M_5) \otimes \mathcal{C}_5^{(\ell)}(M_5) =
\mathcal{C}_5^{(\delta_{(\mathcal{X}, \mathcal{T})})}(M_5) \cdot \mathcal{X}_5(M_5)$
for every $\mathcal{X}_5 \in \{\mathcal{D}_5, \mathcal{T}_5, \overline{\mathcal{T}}_5\}$. -/
theorem fusion_defect_condensation (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (X : DefectKind) (ℓ : ZMod 2) :
    fuseHalfSpaceXC M₅ P B q Z C₃ C₃_bdry X ℓ =
      condensationDefect M₅ P (defectTwistIndex X) C₃_bdry *
        halfSpaceDefectOp X B (relGaugingNorm6 P : ℂ) q Z C₃ := by
  rw [fuseHalfSpaceXC, halfSpaceCondensationOp_eq hB hBsymm, norm_sq_card_eq_relChiInv,
    condensationDefect]; ring

/-- **Fusion law (3.52b) specializations** for $\mathcal{D}_5$, $\mathcal{T}_5$, and
$\overline{\mathcal{T}}_5$. -/
theorem fusion_defect_condensation_specializations (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (ℓ : ZMod 2) :
    fuseHalfSpaceXC M₅ P B q Z C₃ C₃_bdry .D5 ℓ =
        condensationDefect0 M₅ P C₃_bdry * halfSpaceDualityOp B (relGaugingNorm6 P : ℂ) Z C₃ ∧
      fuseHalfSpaceXC M₅ P B q Z C₃ C₃_bdry .T5 ℓ =
        condensationDefect1 M₅ P C₃_bdry * halfSpaceTrialityOp B (relGaugingNorm6 P : ℂ) q Z C₃ ∧
      fuseHalfSpaceXC M₅ P B q Z C₃ C₃_bdry .T5Bar ℓ =
        condensationDefect0 M₅ P C₃_bdry *
          halfSpaceTrialityBarOp B (relGaugingNorm6 P : ℂ) q Z C₃ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [condensationDefect0_def, condensationDefect1_def] <;>
    exact fusion_defect_condensation M₅ Z C₃ C₃_bdry hB hBsymm _ ℓ

/-- Normalized $(\mathcal{Z}_2)_{2\delta_{(\mathcal{X}, \mathcal{T})}}^{(I)}(M_5)$ relation at
$C_{3,\mathrm{bdry}} = 0$ for (3.52b): inserting $N_{(M_5, \mathbb{Z}_2)}
|H^2(M_5; \mathbb{Z}_2)|$ matches the 2-field DW factor `z2DW5`. -/
theorem fusion_defect_condensation_zero_eq_z2DW5 (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (X : DefectKind) (ℓ : ZMod 2) :
    ((gaugingNorm5 (TopCat.of M₅) : ℂ) * (modTwoCohCard (TopCat.of M₅) 2 : ℂ)) *
        fuseHalfSpaceXC M₅ P B q Z C₃ 0 X ℓ =
      z2DW5 M₅ P (defectTwistIndex X) 0 *
        halfSpaceDefectOp X B (relGaugingNorm6 P : ℂ) q Z C₃ := by
  rw [fusion_defect_condensation M₅ Z C₃ 0 hB hBsymm X ℓ, ← mul_assoc,
    ← z2DW5_zero_eq_factor_mul_condensationDefect M₅ P (defectTwistIndex X)]

/-- **Fusion law (3.52c)**: $\mathcal{C}_5^{(\ell)}(M_5) \otimes \mathcal{C}_5^{(\ell')}(M_5) =
(\mathcal{Z}_2)_{2\ell}^{(I)}(M_5) \cdot \mathcal{C}_5^{(\ell')}(M_5)$ (eq. (3.52)). -/
theorem fusion_condensation_condensation (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (ℓ ℓ' : ZMod 2) :
    fuseHalfSpaceCC M₅ P B q Z C₃ C₃_bdry ℓ ℓ' =
      z2DW5 M₅ P ℓ C₃_bdry *
        halfSpaceCondensationOp B (relGaugingNorm6 P : ℂ) q ℓ' Z C₃ := by
  rw [fuseHalfSpaceCC, halfSpaceCondensationOp_eq hB hBsymm, norm_sq_card_eq_relChiInv,
    ← mul_assoc, mul_comm (collarTwoFieldFactor M₅ ℓ C₃_bdry) (relChiInv P),
    relChiInv_mul_collarTwoFieldFactor]

end Proofs

section CounterexampleAndWitness

namespace HalfSpaceWitness

/-- Scoped `Finite` instance for $H^2(S^5; \mathbb{Z}_2)$ used in witness theorems. -/
scoped instance instFiniteCohSphere5Deg2 :
    Finite ((TopCat.of (TopCat.sphere.{0} 5)).singularCohomology Z2Mod (ZMod 2) Z2Mod 2) :=
  finite_singularCohomology_sphere_succ 4 2

/-- Scoped `Fintype` instance for $H^3(D^6, S^5; \mathbb{Z}_2)$ used in witness theorems. -/
scoped instance instFintypeRelCohDisk6Deg3 :
    Fintype ((TauCeti.diskBoundaryPair.{0} 6).singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :=
  let _ := finite_singularCohomology_diskBoundaryPair 5 3
  Fintype.ofFinite _

end HalfSpaceWitness

open scoped HalfSpaceWitness

/-- **Normalization discrepancy on $S^5$** (`main.tex` lines 846, 1088, 1099, 2180, 2189):
on $M_5 = S^5$ (`TopCat.sphere 5`) and $P = (D^6, S^5)$ (`TauCeti.diskBoundaryPair 6`) at
$C_{3,\mathrm{bdry}} = 0$, the 1-field condensation formula (3.41) evaluates to `2` whereas the
literal 2-field DW formula (3.43) = (A.21) over $H^2(S^5; \mathbb{Z}_2)$ evaluates to `4`,
differing by $N_{(S^5; \mathbb{Z}_2)} |H^2(S^5; \mathbb{Z}_2)| = 2$. -/
theorem condensationDefect0_ne_z2DW5_sphere5 :
    let P := TauCeti.diskBoundaryPair.{0} 6
    condensationDefect0 (TopCat.sphere.{0} 5) P 0 = 2 ∧
      z2DW5 (TopCat.sphere.{0} 5) P 0 0 = 4 ∧
      condensationDefect0 (TopCat.sphere.{0} 5) P 0 ≠ z2DW5 (TopCat.sphere.{0} 5) P 0 0 := by
  intro P
  let _ := Fintype.ofFinite
    ((TopCat.of (TopCat.sphere.{0} 5)).singularCohomology Z2Mod (ZMod 2) Z2Mod 2)
  have hs2 := modTwoCohCard_sphere_succ 4 2
  have hnorm5 : (gaugingNorm5 (TopCat.of (TopCat.sphere.{0} 5)) : ℂ) = 2 := by
    simp [gaugingNorm5_eq, modTwoCohCard_sphere_succ 4 0, modTwoCohCard_sphere_succ 4 1]
  have hcard2 : (Fintype.card ((TopCat.of (TopCat.sphere.{0} 5)).singularCohomology
      Z2Mod (ZMod 2) Z2Mod 2) : ℂ) = 1 := by
    rw [← Nat.card_eq_fintype_card, ← modTwoCohCard_eq_natCard, hs2]; norm_num
  have hc0 : condensationDefect0 (TopCat.sphere.{0} 5) P 0 = 2 := by
    rw [condensationDefect0_def, condensationDefect, collarIntegralFactor_eq_cohomology,
      footnote5_counterexample_disk6.1]
    simp only [zero_smul, zero_add, map_zero, modTwoSign_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hnorm5, hcard2]; norm_num
  have hdw : z2DW5 (TopCat.sphere.{0} 5) P 0 0 = 4 := by
    rw [z2DW5_zero_eq_factor_mul_condensationDefect, hnorm5, hs2, ← condensationDefect0_def, hc0]
    norm_num
  exact ⟨hc0, hdw, by rw [hc0, hdw]; norm_num⟩

/-- **Non-vacuity witness**: on $M_5 = S^5$ (`TopCat.sphere 5`) and $P = (D^6, S^5)$
(`TauCeti.diskBoundaryPair 6`), all standing topological, finiteness, Lefschetz duality, Poincaré
duality, nondegeneracy, and quadratic-polarization hypotheses of all 12 fusion laws are jointly
inhabited with nontrivial evaluations. -/
theorem nonvacuity_halfSpaceGauging_sphere :
    TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 5 (TopCat.sphere.{0} 5) ∧
      TopPair.IsLefschetzDualityPair (ZMod 2) 6 (TauCeti.diskBoundaryPair.{0} 6) ∧
      (∀ k ≤ 3, Finite ((TauCeti.diskBoundaryPair.{0} 6).singularCohomology
        Z2Mod (ZMod 2) Z2Mod k)) ∧
      let V := (TauCeti.diskBoundaryPair.{0} 6).singularCohomology Z2Mod (ZMod 2) Z2Mod 3
      ∃ (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V),
        B.Nondegenerate ∧ B.IsSymm ∧ (∀ x y, QuadraticMap.polar q x y = B x y) ∧
          fuseHalfSpaceDD (TopCat.sphere.{0} 5) (TauCeti.diskBoundaryPair.{0} 6)
            B (fun _ ↦ 1) 0 0 = 2 ∧
          fuseHalfSpaceCX (TopCat.sphere.{0} 5) (TauCeti.diskBoundaryPair.{0} 6)
            B q (fun _ ↦ 1) 0 0 0 .D5 = 4 := by
  refine ⟨inferInstance, TauCeti.isLefschetzDualityPair_diskBoundaryPair (ZMod 2) 5,
    fun k _ ↦ finite_singularCohomology_diskBoundaryPair 5 k, ?_⟩
  have hsub : Subsingleton ((TauCeti.diskBoundaryPair.{0} 6).singularCohomology
      Z2Mod (ZMod 2) Z2Mod 3) := ModuleCat.subsingleton_of_isZero
    (TopPair.isZero_singularCohomology_diskBoundaryPair_of_ne Z2Mod Z2Mod (by decide))
  have hB0 : LinearMap.BilinForm.Nondegenerate (0 : LinearMap.BilinForm (ZMod 2) _) :=
    ⟨fun x _ ↦ hsub.elim x 0, fun x _ ↦ hsub.elim x 0⟩
  refine ⟨0, 0, hB0, ⟨fun _ _ ↦ rfl⟩, fun _ _ ↦ by simp [QuadraticMap.polar], ?_, ?_⟩
  · rw [fusion_D5_D5 (TopCat.sphere.{0} 5) (B := 0) (fun _ ↦ 1) 0 0 hB0 ⟨fun _ _ ↦ rfl⟩,
      condensationDefect0_ne_z2DW5_sphere5.1, mul_one]
  · have hnorm : (relGaugingNorm6 (TauCeti.diskBoundaryPair.{0} 6) : ℂ) = 1 := by
      simp [relGaugingNorm6_eq, modTwoRelCohCard_diskBoundaryPair]
    rw [fusion_condensation_defect (TopCat.sphere.{0} 5) (B := 0) (q := 0) (fun _ ↦ 1) 0 0 hB0
      ⟨fun _ _ ↦ rfl⟩ 0 .D5,
      condensationDefect0_ne_z2DW5_sphere5.2.1, halfSpaceDefectOp_D5, halfSpaceDualityOp_def,
      gaugeOp_eq]
    simp [hnorm, Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ hsub.elim x 0⟩]

/-- **Nontrivial bulk-operator witness**: on $V = \mathbb{Z}_2 \times \mathbb{Z}_2$ with the
nondegenerate symplectic form $B((x_1, x_2), (y_1, y_2)) = x_1 y_2 + x_2 y_1$ and quadratic
refinement $q(x_1, x_2) = x_1 x_2$, both $B \neq 0$ and $q \neq 0$ are realized nontrivially,
with `halfSpaceCondensationOp` acting as `(4 * N₆^2) • Z`. -/
theorem nonvacuity_nontrivial_zmod2_sq :
    let V := ZMod 2 × ZMod 2
    ∃ (B : LinearMap.BilinForm (ZMod 2) V) (q : QuadraticForm (ZMod 2) V),
      B.Nondegenerate ∧ B.IsSymm ∧ (∀ x y, QuadraticMap.polar q x y = B x y) ∧
        B (1, 0) (0, 1) = 1 ∧ q (1, 1) = 1 ∧
        (∀ (Z : V → ℂ) (C₃ : V) (N₆ : ℂ) (ℓ : ZMod 2),
          halfSpaceCondensationOp B N₆ q ℓ Z C₃ = (4 * N₆ ^ 2) * Z C₃) := by
  let B : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2) := LinearMap.mk₂ (ZMod 2)
    (fun x y ↦ x.1 * y.2 + x.2 * y.1) (by intros; dsimp; ring)
    (by intros; dsimp; ring) (by intros; dsimp; ring) (by intros; dsimp; ring)
  let q : QuadraticForm (ZMod 2) (ZMod 2 × ZMod 2) :=
    { toFun := fun x ↦ x.1 * x.2
      toFun_smul := fun _ _ ↦ by dsimp; ring
      exists_companion' := ⟨B, fun x y ↦ by
        change (x.1 + y.1) * (x.2 + y.2) = x.1 * x.2 + y.1 * y.2 + (x.1 * y.2 + x.2 * y.1)
        ring⟩ }
  have hB : B.Nondegenerate :=
    ⟨fun ⟨_, _⟩ hx ↦ Prod.ext (by simpa [B] using hx (0, 1)) (by simpa [B] using hx (1, 0)),
     fun ⟨_, _⟩ hx ↦ Prod.ext (by simpa [B] using hx (0, 1)) (by simpa [B] using hx (1, 0))⟩
  have hBsymm : B.IsSymm := ⟨fun x y ↦ by
    change x.1 * y.2 + x.2 * y.1 = y.1 * x.2 + y.2 * x.1; ring⟩
  have hq : ∀ x y, QuadraticMap.polar q x y = B x y := fun ⟨x1, x2⟩ ⟨y1, y2⟩ ↦ by
    fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;> rfl
  refine ⟨B, q, hB, hBsymm, hq, rfl, rfl, fun Z C₃ N₆ ℓ ↦ ?_⟩
  rw [halfSpaceCondensationOp_eq hB hBsymm, show (Fintype.card (ZMod 2 × ZMod 2) : ℂ) = 4 by
    norm_num [ZMod.card]]; ring

end CounterexampleAndWitness

end FusionLaws

end Papers.arxiv_2411_09674
