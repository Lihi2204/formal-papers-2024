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

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Conorm
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
public import TauCeti.InformationTheory.Coding.InformationSet

import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal

/-!
# Algebraic Geometry Codes over Constant Field Extensions and Information Sets

This module establishes the foundational evaluation machinery for algebraic geometry codes over
constant field extensions `K_l = K · F` of an algebraic function field `K / B` with exact
constant field `B`. Every `B`-rational place `P` of `K` lifts uniquely to an `F`-rational place
`liftRationalPlace hK hcc hP` of `K_l` whose evaluation map agrees with `P.evalAtRational hP`
on functions from `K`.

## Main declarations

- `Papers.«arxiv-2404.07201».liftRationalPlace`: the unique place of a constant field extension
  `K_l = K · F` lying over a rational place `P` of `K / B`, together with its restriction,
  degree-`1`, conorm-coefficient, and evaluation compatibility API.
- `Papers.«arxiv-2404.07201».extensionAGCode`: the constant-extension functional algebraic
  geometry code `C_l(G, D)` defined via `TauCeti.Divisor.goppaEvalCode` along lifted rational
  places and the conorm divisor `Divisor.conorm F K_l G`, with dimension and minimum-distance
  bounds.
- `Papers.«arxiv-2404.07201».isInformationSet_extensionAGCode_iff`: invariance of information sets
  under separable constant field extensions.
- `Papers.«arxiv-2404.07201».exists_isInformationSet_subset_of_not_principal`: any finite set `S`
  of rational evaluation points disjoint from `G` with `G.degree ≤ S.card` such that
  `(∑ j ∈ S, P j) - G` is not principal yields injective evaluation and contains an information set
  for `C(G, D)` and `C_l(G, D)`.

## Source correspondence

- `FDONTC.tex` (`arXiv:2404.07201v1`):
  - Section 1 (`\label{s:intro}`) & Section 2.1 (`\label{s:notation}`): evaluation map
    `extensionAGCode`, designed distance bound `sub_degree_le_hammingMinDist_extensionAGCode`.
  - Section 2.2 (`\label{S:constant_ext}`): constant-extension Riemann–Roch spaces and
    information-set invariance `isInformationSet_extensionAGCode_iff`, plus the non-principality
    information-set extraction lemma `exists_isInformationSet_subset_of_not_principal` used in
    `\label{C:recover2}`.
-/

public section

namespace Papers.arxiv_2404_07201

open scoped IntermediateField
open TauCeti TauCeti.AlgebraicGeometry

section RationalPlaceLift

variable {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsAlgebraic B F]
  [Algebra.IsIntegral K K_l]

/-- The unique place of a constant field extension `K_l = K · F` lying over a rational place `P`
of `K / B`. -/
@[expose] noncomputable def liftRationalPlace (hK : IsFunctionField B K)
    (hcc : constantCompositum K F K_l = ⊤) {P : Place B K} (hP : P.degree = 1) :
    Place F K_l :=
  Classical.choose (Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
    hK hcc hP).exists

/-- Definitional formula for `liftRationalPlace`. -/
theorem liftRationalPlace_def (hK : IsFunctionField B K)
    (hcc : constantCompositum K F K_l = ⊤) {P : Place B K} (hP : P.degree = 1) :
    liftRationalPlace hK hcc hP =
      Classical.choose (Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
        hK hcc hP).exists :=
  rfl

/-- Restricting `liftRationalPlace hK hcc hP` back to `K / B` recovers `P`. -/
@[simp, grind =]
theorem liftRationalPlace_restrict (hK : IsFunctionField B K)
    (hcc : constantCompositum K F K_l = ⊤) {P : Place B K} (hP : P.degree = 1) :
    (liftRationalPlace hK hcc hP).restrict B K = P :=
  Classical.choose_spec
    (Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
      hK hcc hP).exists

/-- `liftRationalPlace hK hcc hP` is the unique place of `K_l / F` restricting to `P`. -/
theorem liftRationalPlace_unique (hK : IsFunctionField B K)
    (hcc : constantCompositum K F K_l = ⊤) {P : Place B K} (hP : P.degree = 1)
    {Q : Place F K_l} (hQ : Q.restrict B K = P) :
    Q = liftRationalPlace hK hcc hP :=
  (Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
    hK hcc hP).unique hQ (liftRationalPlace_restrict hK hcc hP)

/-- Lifting an injective family of rational places along a constant field extension preserves
injectivity. -/
theorem liftRationalPlace_injective {ι : Type*} (hK : IsFunctionField B K)
    (hcc : constantCompositum K F K_l = ⊤) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    (hPinj : Function.Injective P) :
    Function.Injective (fun j ↦ liftRationalPlace hK hcc (hP j)) := by
  intro i j hij
  dsimp only at hij
  apply hPinj
  calc
    P i = (liftRationalPlace hK hcc (hP i)).restrict B K :=
      (liftRationalPlace_restrict hK hcc (hP i)).symm
    _ = (liftRationalPlace hK hcc (hP j)).restrict B K := by rw [hij]
    _ = P j := liftRationalPlace_restrict hK hcc (hP j)

/-- A rational place of `K / B` lifts to a degree-`1` place of `K_l = K · F`. -/
@[simp, grind =]
theorem degree_liftRationalPlace [Algebra.IsSeparable B F] (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {P : Place B K} (hP : P.degree = 1) :
    (liftRationalPlace hK hcc hP).degree = 1 := by
  classical
  have hfin := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK hcc P
  have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top
    hK hexK hcc P
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hP] at hsum
  have hcard1 : hfin.toFinset = {liftRationalPlace hK hcc hP} := by
    ext Q
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    exact ⟨fun hQ ↦ liftRationalPlace_unique hK hcc hP hQ,
      fun hQ ↦ hQ ▸ liftRationalPlace_restrict hK hcc hP⟩
  rw [hcard1, Finset.sum_singleton] at hsum
  exact hsum

/-- An element of `K` regular at `P` maps into the valuation ring of `liftRationalPlace`. -/
theorem algebraMap_mem_integers_liftRationalPlace (hK : IsFunctionField B K)
    (hcc : constantCompositum K F K_l = ⊤) {P : Place B K} (hP : P.degree = 1)
    {g : K} (hg : g ∈ P.integers) :
    algebraMap K K_l g ∈ (liftRationalPlace hK hcc hP).integers :=
  (Place.mem_integers_restrict_iff B K (liftRationalPlace hK hcc hP) g).mp
    (by simpa [liftRationalPlace_restrict hK hcc hP] using hg)

/-- Evaluating an element of `K` at `liftRationalPlace` agrees with its `B`-rational evaluation at
`P` mapped into `F`. -/
@[simp, grind =]
theorem evalAtRational_liftRationalPlace_algebraMap [Algebra.IsSeparable B F]
    (hK : IsFunctionField B K) (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) {P : Place B K} (hP : P.degree = 1)
    (g : P.integers) :
    (liftRationalPlace hK hcc hP).evalAtRational
        (degree_liftRationalPlace hK hexK hcc hP)
        ⟨algebraMap K K_l g.1, algebraMap_mem_integers_liftRationalPlace hK hcc hP g.2⟩ =
      algebraMap B F (P.evalAtRational hP g) := by
  set P' := liftRationalPlace hK hcc hP
  rw [Place.evalAtRational_eq_iff_valuation_sub_lt_one]
  set c : B := P.evalAtRational hP g
  have hdiff_coe : (algebraMap K K_l g.1 : K_l) - algebraMap F K_l (algebraMap B F c) =
      algebraMap K K_l (g.1 - algebraMap B K c) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply B F K_l,
      ← IsScalarTower.algebraMap_apply B K K_l]
  rw [hdiff_coe, Place.valuation_algebraMap_restrict B K P',
    liftRationalPlace_restrict hK hcc hP]
  exact pow_lt_one₀ zero_le (P.valuation_sub_evalAtRational_lt_one hP g)
    (Place.ramificationIdx_pos K P').ne'

/-- Evaluating `c • algebraMap K K_l g` at `liftRationalPlace` multiplies the constant `c : F` by
the image of `P.evalAtRational hP g`. -/
theorem evalAtRational_liftRationalPlace_smul [Algebra.IsSeparable B F]
    (hK : IsFunctionField B K) (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) {P : Place B K} (hP : P.degree = 1)
    (c : F) (g : P.integers) :
    (liftRationalPlace hK hcc hP).evalAtRational
        (degree_liftRationalPlace hK hexK hcc hP)
        (c • ⟨algebraMap K K_l g.1,
          algebraMap_mem_integers_liftRationalPlace hK hcc hP g.2⟩) =
      c * algebraMap B F (P.evalAtRational hP g) := by
  rw [AlgHom.map_smul_of_tower, smul_eq_mul,
    evalAtRational_liftRationalPlace_algebraMap hK hexK hcc hP g]

/-- Evaluating a finite sum `∑ i, a i • algebraMap K K_l (g i)` at `liftRationalPlace`. -/
theorem evalAtRational_liftRationalPlace_sum [Algebra.IsSeparable B F]
    (hK : IsFunctionField B K) (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) {P : Place B K} (hP : P.degree = 1)
    {ι : Type*} (s : Finset ι) (a : ι → F) (g : ι → P.integers) :
    (liftRationalPlace hK hcc hP).evalAtRational
        (degree_liftRationalPlace hK hexK hcc hP)
        (∑ i ∈ s, a i • ⟨algebraMap K K_l (g i).1,
          algebraMap_mem_integers_liftRationalPlace hK hcc hP (g i).2⟩) =
      ∑ i ∈ s, a i * algebraMap B F (P.evalAtRational hP (g i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact evalAtRational_liftRationalPlace_smul hK hexK hcc hP (a i) (g i)

/-- The conorm of a divisor `G` avoiding `P` vanishes at `liftRationalPlace`. -/
theorem coeff_conorm_liftRationalPlace
    [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]
    (hK : IsFunctionField B K) (hcc : constantCompositum K F K_l = ⊤)
    {P : Place B K} (hP : P.degree = 1) {G : Divisor B K} (hG : G.coeff P = 0) :
    (Divisor.conorm F K_l G).coeff (liftRationalPlace hK hcc hP) = 0 := by
  rw [Divisor.coeff_conorm, liftRationalPlace_restrict, hG, mul_zero]

end RationalPlaceLift

section LinearHelpers

private theorem exists_linearMap_one (B F : Type*) [Field B] [Field F] [Algebra B F] :
    ∃ φ : F →ₗ[B] B, φ 1 = 1 := by
  let f : B →ₗ[B] F := LinearMap.toSpanSingleton B F (1 : F)
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    apply (algebraMap B F).injective
    simpa [f, Algebra.smul_def] using hab
  obtain ⟨φ, hφ⟩ := f.exists_leftInverse_of_injective hker
  refine ⟨φ, ?_⟩
  have h1 : φ (f 1) = 1 := DFunLike.congr_fun hφ 1
  simpa [f] using h1

private theorem finite_of_finiteDimensional_fun (B s : Type*) [Field B]
    [FiniteDimensional B (s → B)] : Finite s := by
  classical
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let f : ℕ ↪ s := Infinite.natEmbedding s
  let n := Module.finrank B (s → B) + 1
  have hli : LinearIndependent B (fun k : Fin n ↦ (Pi.single (f k) (1 : B) : s → B)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hk := congrFun hg (f k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    rw [Finset.sum_eq_single k] at hk
    · simpa using hk
    · intro j _ hjk
      have hne : f j ≠ f k := fun h ↦ hjk (Fin.ext (f.injective h))
      simp [hne]
    · intro hkmem
      exact absurd (Finset.mem_univ k) hkmem
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private theorem finiteDimensional_goppaEvalCode {B K ι : Type*} [Field B] [Field K] [Algebra B K]
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) :
    FiniteDimensional B (Divisor.goppaEvalCode hP hG) := by
  have _ : FiniteDimensional B (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
  let φ : riemannRochSpace G →ₗ[B] Divisor.goppaEvalCode hP hG :=
    { toFun := fun f ↦
        ⟨Divisor.goppaEvalLinearMap hP hG f, Divisor.mem_goppaEvalCode_iff.mpr ⟨f, rfl⟩⟩
      map_add' := fun f g ↦ Subtype.ext ((Divisor.goppaEvalLinearMap hP hG).map_add f g)
      map_smul' := fun r f ↦ Subtype.ext (by
        change Divisor.goppaEvalLinearMap hP hG (r • f) =
          r • Divisor.goppaEvalLinearMap hP hG f
        exact (Divisor.goppaEvalLinearMap hP hG).map_smul r f) }
  exact Module.Finite.of_surjective φ fun c ↦ by
    obtain ⟨f, hf⟩ := Divisor.mem_goppaEvalCode_iff.mp c.2
    exact ⟨f, Subtype.ext hf⟩

end LinearHelpers

section ExtensionAGCodes

variable {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsIntegral K K_l]
  [Algebra.IsSeparable B F]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- The `q^l`-ary algebraic geometry evaluation code `C_l(G, D)` defined over `F` by evaluating
sections of the conorm Riemann–Roch space `L_l(G) = L(Con G)` at the lifted `F`-rational
places `liftRationalPlace hK hcc (hP j)`. -/
@[expose] noncomputable def extensionAGCode {ι : Type*} (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) : LinearCode F ι :=
  Divisor.goppaEvalCode
    (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
    (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j))

/-- Definitional formula for `extensionAGCode`. -/
theorem extensionAGCode_def {ι : Type*} (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) :
    extensionAGCode hK hexK hcc hP hG =
      Divisor.goppaEvalCode
        (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
        (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) :=
  rfl

/-- Designed minimum Hamming distance bound for `extensionAGCode`: whenever `C_l(G, D) ≠ ⊥`, its
minimum Hamming distance is at least `|ι| - deg G`. -/
theorem sub_degree_le_hammingMinDist_extensionAGCode {ι : Type*} [Fintype ι] [DecidableEq F]
    (hK : IsFunctionField B K) (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤)
    {P : ι → Place B K} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    (hne : extensionAGCode hK hexK hcc hP hG ≠ ⊥) :
    (Fintype.card ι : ℤ) - Divisor.degree G ≤
      (Set.hammingMinDist (extensionAGCode hK hexK hcc hP hG : Set (ι → F)) : ℤ) := by
  have hKl := hK.of_constantCompositum_eq_top hcc
  have hdeg : Divisor.degree (Divisor.conorm F K_l G) = Divisor.degree G :=
    Divisor.degree_conorm_of_constantCompositum_eq_top hK hexK hcc G
  rw [← hdeg, extensionAGCode_def]
  exact Divisor.sub_degree_le_hammingMinDist_goppaEvalCode hKl
    (liftRationalPlace_injective hK hcc hP hPinj)
    (fun j ↦ degree_liftRationalPlace hK hexK hcc (hP j))
    (fun j ↦ coeff_conorm_liftRationalPlace hK hcc (hP j) (hG j)) hne

/-- Embedding `L(G) →ₗ[B] L_l(G)` sending a function in `K` to its image in `K_l`. -/
@[expose] noncomputable def liftRiemannRochSection (hK : IsFunctionField B K)
    (hcc : constantCompositum K F K_l = ⊤) (G : Divisor B K) :
    riemannRochSpace G →ₗ[B] riemannRochSpace (Divisor.conorm F K_l G) where
  toFun f :=
    ⟨algebraMap K K_l f.1,
      (mem_riemannRochSpace_conorm_iff (hK.of_constantCompositum_eq_top hcc) G f.1).2 f.2⟩
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' c f := Subtype.ext (by
    change algebraMap K K_l (c • f.1) = c • algebraMap K K_l f.1
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply B K K_l])

@[simp]
theorem coe_liftRiemannRochSection (hK : IsFunctionField B K)
    (hcc : constantCompositum K F K_l = ⊤) (G : Divisor B K) (f : riemannRochSpace G) :
    ((liftRiemannRochSection hK hcc G f : riemannRochSpace (Divisor.conorm F K_l G)) : K_l) =
      algebraMap K K_l f.1 :=
  rfl

/-- Evaluating `liftRiemannRochSection hK hcc G f` at the lifted places agrees with mapping the
`B`-rational evaluation of `f` along `algebraMap B F`. -/
theorem goppaEvalLinearMap_liftRiemannRochSection (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    (f : riemannRochSpace G) (j : ι) :
    Divisor.goppaEvalLinearMap
        (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
        (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
        (liftRiemannRochSection hK hcc G f) j =
      algebraMap B F (Divisor.goppaEvalLinearMap hP hG f j) := by
  rw [Divisor.goppaEvalLinearMap_apply, Divisor.goppaEvalLinearMap_apply]
  exact evalAtRational_liftRationalPlace_algebraMap hK hexK hcc (hP j)
    ⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace (hG j) f.2⟩

/-- A codeword `c ∈ C(G, D)` lifts coordinatewise along `algebraMap B F` to `C_l(G, D)`. -/
theorem comp_algebraMap_mem_extensionAGCode (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {c : ι → B} (hc : c ∈ Divisor.goppaEvalCode hP hG) :
    (fun j ↦ algebraMap B F (c j)) ∈ extensionAGCode hK hexK hcc hP hG := by
  obtain ⟨f, rfl⟩ := Divisor.mem_goppaEvalCode_iff.mp hc
  rw [extensionAGCode_def, Divisor.mem_goppaEvalCode_iff]
  refine ⟨liftRiemannRochSection hK hcc G f, funext fun j ↦ ?_⟩
  exact goppaEvalLinearMap_liftRiemannRochSection hK hexK hcc hP hG f j

/-- Every `B`-basis of `C(G, D)` lifts coordinatewise along `algebraMap B F` to an `F`-basis of
`C_l(G, D)`. -/
@[expose] noncomputable def extensionAGCodeBasis (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {κ : Type*} (bC : Module.Basis κ B (Divisor.goppaEvalCode hP hG)) :
    Module.Basis κ F (extensionAGCode hK hexK hcc hP hG) :=
  Module.Basis.mk
    (v := fun k ↦ ⟨fun j ↦ algebraMap B F ((bC k : ι → B) j),
      comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG (bC k).2⟩)
    (by
      classical
      have hvB : LinearIndependent B (fun k j ↦ (bC k : ι → B) j) :=
        bC.linearIndependent.map' (Divisor.goppaEvalCode hP hG).subtype (Submodule.ker_subtype _)
      have hli0 : LinearIndependent F (fun k j ↦ algebraMap B F ((bC k : ι → B) j)) := by
        rw [linearIndependent_iff'] at hvB ⊢
        intro s c hc i his
        let bF := Module.Basis.ofVectorSpace B F
        refine bF.ext_elem fun m ↦ ?_
        rw [map_zero]
        refine hvB s (fun k ↦ bF.coord m (c k)) ?_ i his
        ext j
        have hj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        have hcoord : bF.coord m (∑ k ∈ s, c k * algebraMap B F ((bC k : ι → B) j)) = 0 := by
          rw [hj, map_zero]
        rw [map_sum] at hcoord
        refine Eq.trans ?_ hcoord
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm (c k), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      exact hli0.of_comp (extensionAGCode hK hexK hcc hP hG).subtype)
    (by
      classical
      intro w _
      have hw' : (w : ι → F) ∈ Divisor.goppaEvalCode
          (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
          (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i)) := by
        simpa [extensionAGCode_def] using w.2
      obtain ⟨f', hf'eq⟩ := Divisor.mem_goppaEvalCode_iff.mp hw'
      let bG := Module.Basis.ofVectorSpace B (riemannRochSpace G)
      let bGl := riemannRochSpaceConormBasis hexK hcc hK G bG
      have hmem_base : ∀ u : Divisor.goppaEvalCode hP hG,
          (⟨fun j ↦ algebraMap B F ((u : ι → B) j),
            comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG u.2⟩ :
            extensionAGCode hK hexK hcc hP hG) ∈
            Submodule.span F (Set.range fun k ↦
              (⟨fun j ↦ algebraMap B F ((bC k : ι → B) j),
                comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG (bC k).2⟩ :
                extensionAGCode hK hexK hcc hP hG)) := by
        intro u
        have hu : u ∈ Submodule.span B (Set.range bC) := by
          rw [bC.span_eq]
          exact Submodule.mem_top
        induction hu using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨k, rfl⟩ := hz
          exact Submodule.subset_span ⟨k, rfl⟩
        | zero =>
          have h0 : (⟨fun j ↦ algebraMap B F (((0 : Divisor.goppaEvalCode hP hG) : ι → B) j),
              comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG
                (0 : Divisor.goppaEvalCode hP hG).2⟩ :
              extensionAGCode hK hexK hcc hP hG) = 0 :=
            Subtype.ext (funext fun _ ↦ map_zero _)
          rw [h0]
          exact zero_mem _
        | add u₁ u₂ _ _ ih₁ ih₂ =>
          have hadd : (⟨fun j ↦ algebraMap B F (((u₁ + u₂ : Divisor.goppaEvalCode hP hG) :
              ι → B) j), comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG (u₁ + u₂).2⟩ :
              extensionAGCode hK hexK hcc hP hG) =
              ⟨fun j ↦ algebraMap B F ((u₁ : ι → B) j),
                comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG u₁.2⟩ +
              ⟨fun j ↦ algebraMap B F ((u₂ : ι → B) j),
                comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG u₂.2⟩ :=
            Subtype.ext (funext fun _ ↦ map_add _ _ _)
          rw [hadd]
          exact add_mem ih₁ ih₂
        | smul r u₁ _ ih =>
          have hsmul : (⟨fun j ↦ algebraMap B F (((r • u₁ : Divisor.goppaEvalCode hP hG) :
              ι → B) j), comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG (r • u₁).2⟩ :
              extensionAGCode hK hexK hcc hP hG) =
              algebraMap B F r • ⟨fun j ↦ algebraMap B F ((u₁ : ι → B) j),
                comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG u₁.2⟩ :=
            Subtype.ext (funext fun _ ↦ map_mul _ _ _)
          rw [hsmul]
          exact Submodule.smul_mem _ _ ih
      have hmem_ext : ∀ g' : riemannRochSpace (Divisor.conorm F K_l G),
          (⟨Divisor.goppaEvalLinearMap
            (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
            (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
            g', Divisor.mem_goppaEvalCode_iff.mpr ⟨g', rfl⟩⟩ :
            extensionAGCode hK hexK hcc hP hG) ∈
            Submodule.span F (Set.range fun k ↦
              (⟨fun j ↦ algebraMap B F ((bC k : ι → B) j),
                comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG (bC k).2⟩ :
                extensionAGCode hK hexK hcc hP hG)) := by
        intro g'
        have hg' : g' ∈ Submodule.span F (Set.range bGl) := by
          rw [bGl.span_eq]
          exact Submodule.mem_top
        induction hg' using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨m, rfl⟩ := hz
          have hbm : (bGl m : K_l) = algebraMap K K_l (bG m).1 :=
            riemannRochSpaceConormBasis_apply hexK hcc hK G bG m
          have hsec : bGl m = liftRiemannRochSection hK hcc G (bG m) := Subtype.ext hbm
          let u : Divisor.goppaEvalCode hP hG :=
            ⟨Divisor.goppaEvalLinearMap hP hG (bG m), Divisor.mem_goppaEvalCode_iff.mpr ⟨bG m, rfl⟩⟩
          have heq : (⟨Divisor.goppaEvalLinearMap
              (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
              (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
              (bGl m), Divisor.mem_goppaEvalCode_iff.mpr ⟨bGl m, rfl⟩⟩ :
              extensionAGCode hK hexK hcc hP hG) =
              ⟨fun j ↦ algebraMap B F ((u : ι → B) j),
                comp_algebraMap_mem_extensionAGCode hK hexK hcc hP hG u.2⟩ := by
            refine Subtype.ext (funext fun j ↦ ?_)
            change Divisor.goppaEvalLinearMap
                (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
                (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
                (bGl m) j = algebraMap B F ((u : ι → B) j)
            rw [hsec, goppaEvalLinearMap_liftRiemannRochSection hK hexK hcc hP hG]
          rw [heq]
          exact hmem_base u
        | zero =>
          have h0 : (⟨Divisor.goppaEvalLinearMap
              (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
              (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
              0, Divisor.mem_goppaEvalCode_iff.mpr ⟨0, rfl⟩⟩ :
              extensionAGCode hK hexK hcc hP hG) = 0 := Subtype.ext (map_zero _)
          rw [h0]
          exact zero_mem _
        | add x y _ _ ihx ihy =>
          have hadd : (⟨Divisor.goppaEvalLinearMap
              (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
              (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
              (x + y), Divisor.mem_goppaEvalCode_iff.mpr ⟨x + y, rfl⟩⟩ :
              extensionAGCode hK hexK hcc hP hG) =
              ⟨Divisor.goppaEvalLinearMap
                (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
                (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
                x, Divisor.mem_goppaEvalCode_iff.mpr ⟨x, rfl⟩⟩ +
              ⟨Divisor.goppaEvalLinearMap
                (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
                (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
                y, Divisor.mem_goppaEvalCode_iff.mpr ⟨y, rfl⟩⟩ := Subtype.ext (map_add _ _ _)
          rw [hadd]
          exact add_mem ihx ihy
        | smul c x _ ihx =>
          have hsmul : (⟨Divisor.goppaEvalLinearMap
              (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
              (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
              (c • x), Divisor.mem_goppaEvalCode_iff.mpr ⟨c • x, rfl⟩⟩ :
              extensionAGCode hK hexK hcc hP hG) =
              c • ⟨Divisor.goppaEvalLinearMap
                (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
                (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
                x, Divisor.mem_goppaEvalCode_iff.mpr ⟨x, rfl⟩⟩ :=
            Subtype.ext (by simp)
          rw [hsmul]
          exact Submodule.smul_mem _ _ ihx
      have hw_eq : w = ⟨Divisor.goppaEvalLinearMap
          (fun i ↦ degree_liftRationalPlace hK hexK hcc (hP i))
          (fun i ↦ coeff_conorm_liftRationalPlace hK hcc (hP i) (hG i))
          f', Divisor.mem_goppaEvalCode_iff.mpr ⟨f', rfl⟩⟩ := Subtype.ext hf'eq.symm
      exact hw_eq ▸ hmem_ext f')

@[simp]
theorem extensionAGCodeBasis_apply (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {κ : Type*} (bC : Module.Basis κ B (Divisor.goppaEvalCode hP hG)) (k : κ) (j : ι) :
    (extensionAGCodeBasis hK hexK hcc hP hG bC k : ι → F) j =
      algebraMap B F ((bC k : ι → B) j) := by
  rw [extensionAGCodeBasis, Module.Basis.mk_apply]

/-- The dimension over `F` of `C_l(G, D)` equals the dimension over `B` of `C(G, D)`. -/
theorem finrank_extensionAGCode (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) :
    Module.finrank F (extensionAGCode hK hexK hcc hP hG) =
      Module.finrank B (Divisor.goppaEvalCode hP hG) := by
  classical
  have _ : FiniteDimensional B (Divisor.goppaEvalCode hP hG) :=
    finiteDimensional_goppaEvalCode hK hP hG
  let bC := Module.Basis.ofVectorSpace B (Divisor.goppaEvalCode hP hG)
  let bCl := extensionAGCodeBasis hK hexK hcc hP hG bC
  have _ : Finite _ := Module.Finite.finite_basis bC
  let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex B (Divisor.goppaEvalCode hP hG))
  have _ : FiniteDimensional F (extensionAGCode hK hexK hcc hP hG) :=
    Module.Finite.of_basis bCl
  rw [Module.finrank_eq_card_basis bCl, Module.finrank_eq_card_basis bC]

/-- When `deg G < |ι|`, the dimension over `F` of `C_l(G, D)` equals `ℓ(G)`. -/
theorem finrank_extensionAGCode_of_degree_lt {ι : Type*} [Fintype ι]
    (hK : IsFunctionField B K) (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤)
    {P : ι → Place B K} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) (hdeg : Divisor.degree G < Fintype.card ι) :
    Module.finrank F (extensionAGCode hK hexK hcc hP hG) = Divisor.dim G := by
  rw [finrank_extensionAGCode hK hexK hcc hP hG]
  exact Divisor.finrank_goppaEvalCode_of_degree_lt hK hPinj hP hG hdeg

/-- A subset `s` of evaluation coordinates is an information set for `C_l(G, D)` if and only if
it is an information set for the base-field code `C(G, D)`. -/
theorem isInformationSet_extensionAGCode_iff (hK : IsFunctionField B K)
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) (s : Set ι) :
    IsInformationSet (extensionAGCode hK hexK hcc hP hG) s ↔
      IsInformationSet (Divisor.goppaEvalCode hP hG) s := by
  classical
  let C := Divisor.goppaEvalCode hP hG
  let C_l := extensionAGCode hK hexK hcc hP hG
  have _ : FiniteDimensional B C := finiteDimensional_goppaEvalCode hK hP hG
  let bC := Module.Basis.ofVectorSpace B C
  have _ : Finite _ := Module.Finite.finite_basis bC
  let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex B C)
  let bCl := extensionAGCodeBasis hK hexK hcc hP hG bC
  let resB : C →ₗ[B] (s → B) := (LinearMap.funLeft B B (Subtype.val : s → ι)).domRestrict C
  let resF : C_l →ₗ[F] (s → F) := (LinearMap.funLeft F F (Subtype.val : s → ι)).domRestrict C_l
  have hbC_sum : ∀ x : C, x = ∑ k, bC.repr x k • bC k := fun x ↦ by
    conv_lhs => rw [← bC.linearCombination_repr x, Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul _ _)
  have hbCl_sum : ∀ y : C_l, y = ∑ k, bCl.repr y k • bCl k := fun y ↦ by
    conv_lhs => rw [← bCl.linearCombination_repr y, Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul _ _)
  have hinj_iff : Function.Injective resF ↔ Function.Injective resB := by
    rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot]
    constructor
    · intro hkerF
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_bot]
      refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
      let y : C_l := ∑ k, algebraMap B F (bC.repr x k) • bCl k
      have hy : resF y = 0 := by
        ext j
        have hxj : resB x j = 0 := congrFun hx j
        simp only [resF, resB, LinearMap.domRestrict_apply, LinearMap.funLeft_apply,
          Pi.zero_apply] at hxj ⊢
        simp only [y, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, bCl, extensionAGCodeBasis_apply]
        simp_rw [← map_mul, ← map_sum]
        have hsum : (∑ k, bC.repr x k * (bC k : ι → B) j) = (x : ι → B) j := by
          conv_rhs => rw [hbC_sum x]
          simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul]
        rw [hsum, hxj, map_zero]
      have hy0 : y = 0 := by
        rw [← LinearMap.mem_ker, hkerF, Submodule.mem_bot] at hy
        exact hy
      rw [hbC_sum x]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := congrArg (fun z ↦ bCl.repr z k) hy0
      simp only [y, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_boole, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, map_zero] at hk
      have hk0 : bC.repr x k = 0 := (algebraMap B F).injective (hk.trans (map_zero _).symm)
      rw [hk0, zero_smul]
    · intro hkerB
      have hliB : LinearIndependent B (fun k (j : s) ↦ (bC k : ι → B) j) := by
        have hcomp : (fun k (j : s) ↦ (bC k : ι → B) j) = fun k ↦ resB (bC k) := rfl
        rw [hcomp]
        exact bC.linearIndependent.map' resB hkerB
      have hliF : LinearIndependent F (fun k (j : s) ↦ algebraMap B F ((bC k : ι → B) j)) := by
        rw [linearIndependent_iff'] at hliB ⊢
        intro u c hc i hiu
        let bF := Module.Basis.ofVectorSpace B F
        refine bF.ext_elem fun m ↦ ?_
        rw [map_zero]
        refine hliB u (fun k ↦ bF.coord m (c k)) ?_ i hiu
        ext j
        have hj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        have hcoord : bF.coord m (∑ k ∈ u, c k * algebraMap B F ((bC k : ι → B) j)) = 0 := by
          rw [hj, map_zero]
        rw [map_sum] at hcoord
        refine Eq.trans ?_ hcoord
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm (c k), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      rw [Submodule.eq_bot_iff]
      intro y hy
      rw [LinearMap.mem_ker] at hy
      have hzero : (∑ k, bCl.repr y k • (fun j : s ↦ algebraMap B F ((bC k : ι → B) j))) = 0 := by
        ext j
        have hyj := congrFun hy j
        simp only [resF, LinearMap.domRestrict_apply, LinearMap.funLeft_apply,
          Pi.zero_apply] at hyj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hsum : (∑ k, bCl.repr y k * algebraMap B F ((bC k : ι → B) j)) = (y : ι → F) j := by
          conv_rhs => rw [hbCl_sum y]
          simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, bCl, extensionAGCodeBasis_apply]
        rw [hsum, hyj]
      rw [Fintype.linearIndependent_iff] at hliF
      have hcoeff := hliF (bCl.repr y) hzero
      rw [hbCl_sum y]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hcoeff k, zero_smul]
  rw [isInformationSet_def, isInformationSet_def]
  change Function.Bijective resF ↔ Function.Bijective resB
  constructor
  · rintro ⟨hinjF, hsurjF⟩
    refine ⟨hinj_iff.mp hinjF, fun g ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := exists_linearMap_one B F
    obtain ⟨y, hy⟩ := hsurjF (fun j ↦ algebraMap B F (g j))
    let x : C := ∑ k, φ (bCl.repr y k) • bC k
    refine ⟨x, funext fun j ↦ ?_⟩
    have hyj := congrFun hy j
    simp only [resF, resB, LinearMap.domRestrict_apply, LinearMap.funLeft_apply] at hyj ⊢
    have hx_sum : (x : ι → B) j = ∑ k, φ (bCl.repr y k) * (bC k : ι → B) j := by
      simp [x, Finset.sum_apply, smul_eq_mul]
    have hy_sum : (y : ι → F) j =
        ∑ k, bCl.repr y k * algebraMap B F ((bC k : ι → B) j) := by
      conv_lhs => rw [hbCl_sum y]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, bCl, extensionAGCodeBasis_apply]
    rw [hx_sum]
    calc
      ∑ k, φ (bCl.repr y k) * (bC k : ι → B) j
          = ∑ k, φ (bCl.repr y k * algebraMap B F ((bC k : ι → B) j)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_comm (bCl.repr y k), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      _ = φ (∑ k, bCl.repr y k * algebraMap B F ((bC k : ι → B) j)) := (map_sum _ _ _).symm
      _ = φ (algebraMap B F (g j)) := by rw [← hy_sum, hyj]
      _ = g j := by
            rw [← mul_one (algebraMap B F (g j)), ← Algebra.smul_def, map_smul, hφ,
              smul_eq_mul, mul_one]
  · rintro ⟨hinjB, hsurjB⟩
    refine ⟨hinj_iff.mpr hinjB, fun z ↦ ?_⟩
    let eB : C ≃ₗ[B] (s → B) := LinearEquiv.ofBijective resB ⟨hinjB, hsurjB⟩
    have _ : FiniteDimensional B (s → B) := eB.finiteDimensional
    have _ : Finite s := finite_of_finiteDimensional_fun B s
    let _ := Fintype.ofFinite s
    choose x hx using fun i : s ↦ hsurjB (Pi.single i (1 : B))
    let y : s → C_l := fun i ↦ ∑ k, algebraMap B F (bC.repr (x i) k) • bCl k
    refine ⟨∑ i : s, z i • y i, funext fun j ↦ ?_⟩
    simp only [resF, LinearMap.domRestrict_apply, LinearMap.funLeft_apply, Submodule.coe_sum,
      Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hy_eval : ∀ i : s, (y i : ι → F) j = algebraMap B F ((x i : ι → B) j) := by
      intro i
      simp only [y, bCl, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, extensionAGCodeBasis_apply]
      simp_rw [← map_mul, ← map_sum]
      congr 1
      conv_rhs => rw [hbC_sum (x i)]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    simp_rw [hy_eval]
    have hx_eval : ∀ i : s, (x i : ι → B) j = if j = i then 1 else 0 := by
      intro i
      have hij := congrFun (hx i) j
      simpa [resB, Pi.single_apply] using hij
    simp_rw [hx_eval]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hjmem
      exact absurd (Finset.mem_univ j) hjmem

end ExtensionAGCodes

section NonPrincipalInfoSet

variable {B K : Type*} [Field B] [Field K] [Algebra B K]

private theorem eq_zero_of_nonneg_of_degree_le_zero (hK : IsFunctionField B K)
    {D : Divisor B K} (hD : 0 ≤ D) (hdeg : Divisor.degree D ≤ 0) : D = 0 := by
  classical
  by_contra hne
  have hsupp : D.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (WeilDivisor.ext fun P ↦ by
      by_contra hP0
      exact Finset.notMem_empty P (hemp ▸ WeilDivisor.mem_support_iff.mpr hP0))
  obtain ⟨Q, hQ⟩ := hsupp
  have hcoeff : 1 ≤ D.coeff Q := by
    have hpos : D.coeff Q ≠ 0 := WeilDivisor.mem_support_iff.mp hQ
    have hnn : 0 ≤ D.coeff Q := WeilDivisor.coeff_nonneg hD Q
    omega
  have hQdeg : 1 ≤ Q.degree := Q.one_le_degree_of_isFunctionField hK
  have hterm : (1 : ℤ) ≤ D.coeff Q * Q.degree := by nlinarith
  have hsum : D.coeff Q * Q.degree ≤ Divisor.degree D := by
    rw [Divisor.degree_apply]
    exact Finset.single_le_sum
      (fun P _ ↦ mul_nonneg (WeilDivisor.coeff_nonneg hD P) (Nat.cast_nonneg _)) hQ
  omega

/-- If `S` is a finite set of rational evaluation points disjoint from `G` with `deg G ≤ |S|`
and `∑_{j ∈ S} P_j - G` not principal, then `L(G - ∑_{j ∈ S} P_j) = ⊥` and restricting
`C(G, D)` to `S` is injective. -/
theorem riemannRochSpace_sub_sum_eq_bot_of_not_principal (hK : IsFunctionField B K)
    {ι : Type*} {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1) {G : Divisor B K}
    (S : Finset ι) (hdeg : Divisor.degree G ≤ S.card)
    (hnp : ¬ (Place.orderSystem hK).LinearlyEquivalent
      (∑ j ∈ S, WeilDivisor.ofPoint (P j)) G) :
    riemannRochSpace (G - ∑ j ∈ S, WeilDivisor.ofPoint (P j)) = ⊥ := by
  by_contra hne
  obtain ⟨D', hD', hequiv⟩ := (riemannRochSpace_ne_bot_iff hK).mp hne
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hK).mp hequiv
  have hdegD' : Divisor.degree D' ≤ 0 := by
    have hprinc : Divisor.degree (Divisor.principal hK z) = 0 := Divisor.degree_principal hK z
    rw [hz] at hprinc
    have hDS : Divisor.degree (∑ j ∈ S, WeilDivisor.ofPoint (P j)) = S.card := by
      rw [map_sum]
      simp [hP]
    rw [Divisor.degree_sub, Divisor.degree_sub, hDS] at hprinc
    omega
  have hD'0 : D' = 0 := eq_zero_of_nonneg_of_degree_le_zero hK hD' hdegD'
  rw [hD'0, sub_zero] at hz
  apply hnp
  refine (Divisor.linearlyEquivalent_iff hK).mpr ⟨z⁻¹, ?_⟩
  rw [Divisor.principal_inv, hz]
  abel

/-- Any finite set `S` of rational evaluation points disjoint from `G` with `deg G ≤ |S|` such
that `∑_{j ∈ S} P_j - G` is not principal contains an information set `I ⊆ S` of `C(G, D)`. -/
theorem exists_isInformationSet_subset_of_not_principal (hK : IsFunctionField B K)
    {ι : Type*} {P : ι → Place B K} (hPinj : Function.Injective P)
    (hP : ∀ j, (P j).degree = 1) {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    (S : Finset ι) (hdeg : Divisor.degree G ≤ S.card)
    (hnp : ¬ (Place.orderSystem hK).LinearlyEquivalent
      (∑ j ∈ S, WeilDivisor.ofPoint (P j)) G) :
    ∃ I ⊆ S, IsInformationSet (Divisor.goppaEvalCode hP hG) (I : Set ι) := by
  classical
  let C := Divisor.goppaEvalCode hP hG
  let v : ι → Module.Dual B C := fun i ↦ (LinearMap.proj i).comp C.subtype
  have hinjS : ∀ x : C, (∀ i ∈ (S : Set ι), v i x = 0) → x = 0 := by
    intro x hx
    obtain ⟨f, hf⟩ := Divisor.mem_goppaEvalCode_iff.mp x.2
    have hfDS : f.1 ∈ riemannRochSpace (G - ∑ j ∈ S, WeilDivisor.ofPoint (P j)) := by
      rw [mem_riemannRochSpace_iff]
      intro Q
      by_cases hQ : ∃ j ∈ S, P j = Q
      · obtain ⟨j, hjS, rfl⟩ := hQ
        have hxj : Divisor.goppaEvalLinearMap hP hG f j = 0 := by
          have := hx j hjS
          simp only [v, LinearMap.coe_comp, LinearMap.proj_apply, Function.comp_apply,
            Submodule.coe_subtype, ← hf] at this
          exact this
        have hval : (P j).valuation f.1 ≤ WithZero.exp (-1 : ℤ) := by
          rcases eq_or_ne f.1 0 with hf0 | hf0
          · simp [hf0]
          · have hlt := ((P j).evalAtRational_eq_zero_iff_valuation_lt_one (hP j) _).mp
              (by simpa [Divisor.goppaEvalLinearMap_apply] using hxj)
            have hpos := ((P j).valuation_lt_one_iff_ord_pos hf0).mp hlt
            rw [(P j).valuation_eq_exp_neg_ord hf0, WithZero.exp_le_exp]
            omega
        have hcoeffS : (∑ i ∈ S, WeilDivisor.ofPoint (P i)).coeff (P j) = 1 := by
          rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
          · exact WeilDivisor.coeff_ofPoint_self (P j)
          · intro i _ hij
            exact WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hij.symm)
          · intro hjmem
            exact absurd hjS hjmem
        rwa [WeilDivisor.coeff_sub, hG j, hcoeffS, zero_sub]
      · push Not at hQ
        have hcoeffS : (∑ i ∈ S, WeilDivisor.ofPoint (P i)).coeff Q = 0 := by
          rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun i hi ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ i hi).symm
        rw [WeilDivisor.coeff_sub, hcoeffS, sub_zero]
        exact mem_riemannRochSpace_iff.mp f.2 Q
    rw [riemannRochSpace_sub_sum_eq_bot_of_not_principal hK hP S hdeg hnp,
      Submodule.mem_bot] at hfDS
    have hf0 : f = 0 := Subtype.ext hfDS
    rw [hf0, map_zero] at hf
    exact Subtype.ext hf.symm
  have _ : FiniteDimensional B C := finiteDimensional_goppaEvalCode hK hP hG
  have hv : Submodule.span B (v '' (S : Set ι)) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra hzero
    push Not at hzero
    exact hx (hinjS x fun i hi ↦ hzero (v i) ⟨i, hi, rfl⟩)
  obtain ⟨s, hsS, _, hspan, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty B v) (Set.empty_subset (S : Set ι))
  have hs : Submodule.span B (Set.range fun i : s ↦ v i) = ⊤ := by
    rw [← Set.image_eq_range]
    apply top_unique
    rw [← hv]
    exact Submodule.span_le.mpr (by simpa using hspan)
  let b : Module.Basis s B (Module.Dual B C) := Module.Basis.mk hli hs.ge
  have _ : Finite s := Module.Finite.finite_basis b
  let e : C ≃ₗ[B] (s → B) := (Module.evalEquiv B C).trans b.dualBasis.equivFun
  have he : ∀ x : C, e x = fun i : s ↦ (x : ι → B) i := by
    intro x
    funext i
    simp only [e, LinearEquiv.trans_apply, Module.Basis.dualBasis_equivFun,
      Module.evalEquiv_apply, Module.Dual.eval_apply]
    exact congrArg (fun f : Module.Dual B C ↦ f x) (Module.Basis.mk_apply hli hs.ge i)
  let _ := Fintype.ofFinite s
  refine ⟨s.toFinset, fun i hi ↦ hsS (Set.mem_toFinset.mp hi), ?_⟩
  rw [isInformationSet_def]
  have hcomp : (fun x : C ↦ fun i : ↥(s.toFinset : Set ι) ↦ (x : ι → B) i) =
      (fun g : s → B ↦ fun i : ↥(s.toFinset : Set ι) ↦ g ⟨i.1, Set.mem_toFinset.mp i.2⟩) ∘ e := by
    ext x i
    rw [Function.comp_apply, he x]
  rw [hcomp]
  refine Function.Bijective.comp ?_ e.bijective
  refine ⟨fun g₁ g₂ hg ↦ funext fun i ↦ congrFun hg ⟨i.1, Set.mem_toFinset.mpr i.2⟩,
    fun h ↦ ⟨fun i ↦ h ⟨i.1, Set.mem_toFinset.mpr i.2⟩, rfl⟩⟩

end NonPrincipalInfoSet

/-- Any finite set `S` of rational evaluation points disjoint from `G` with `deg G ≤ |S|` such
that `∑_{j ∈ S} P_j - G` is not principal contains an information set `I ⊆ S` of
`C_l(G, D)`. -/
theorem exists_isInformationSet_extension_subset_of_not_principal
    {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
    [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
    [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsIntegral K K_l]
    [Algebra.IsSeparable B F]
    [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]
    (hK : IsFunctionField B K) (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) {ι : Type*} {P : ι → Place B K}
    (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    (S : Finset ι) (hdeg : Divisor.degree G ≤ S.card)
    (hnp : ¬ (Place.orderSystem hK).LinearlyEquivalent
      (∑ j ∈ S, WeilDivisor.ofPoint (P j)) G) :
    ∃ I ⊆ S, IsInformationSet (extensionAGCode hK hexK hcc hP hG) (I : Set ι) := by
  obtain ⟨I, hIS, hinfo⟩ :=
    exists_isInformationSet_subset_of_not_principal hK hPinj hP hG S hdeg hnp
  exact ⟨I, hIS, (isInformationSet_extensionAGCode_iff hK hexK hcc hP hG I).mpr hinfo⟩

end Papers.arxiv_2404_07201
