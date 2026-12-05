module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssociative.RotaBaxter.PostLie
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Solvable

/-!
# Biderivations, Commuting Maps, and Post-Lie Structures on Lie and Non-Associative Algebras

General definitions and structural lemmas for biderivations of Lie algebras and non-associative
algebras, linear commuting maps, and commutative post-Lie algebra structures over a commutative
ring `R`.

## Main declarations

- `Papers.arxiv_2405_07014.IsLieBiderivation`,
  `Papers.arxiv_2405_07014.IsInnerLieBiderivation`,
  `Papers.arxiv_2405_07014.biderivationSubmodule`: Lie biderivations, inner biderivations, and the
  `R`-submodule of biderivations of a Lie algebra.
- `Papers.arxiv_2405_07014.IsLieBiderivation.apply_center_right`,
  `Papers.arxiv_2405_07014.IsLieBiderivation.apply_center_left`,
  `Papers.arxiv_2405_07014.biderivationQuotientMap`,
  `Papers.arxiv_2405_07014.biderivationQuotientMap_injective`,
  `Papers.arxiv_2405_07014.biderivationQuotientMap_bijective_iff`: vanishing on the center and the
  induced quotient map on biderivations of a perfect Lie algebra.
- `Papers.arxiv_2405_07014.IsLieCommutingMap`,
  `Papers.arxiv_2405_07014.IsLieCommutingMap.isLieBiderivation`: linear commuting maps on a Lie
  algebra and their associated skew-symmetric biderivations.
- `Papers.arxiv_2405_07014.IsCommutativePostLie`,
  `Papers.arxiv_2405_07014.IsTrivialPostLie`,
  `Papers.arxiv_2405_07014.IsCommutativePostLie.isLieBiderivation`: commutative post-Lie algebra
  structures and their associated symmetric biderivations.
- `Papers.arxiv_2405_07014.IsAlgBiderivation`,
  `Papers.arxiv_2405_07014.IsAlgBiderivation.isLieBiderivation_commBracket`: biderivations of
  non-associative algebras and their transfer to sub-adjacent Lie algebras.

## Source correspondence

`arXiv:2405.07014` (`main.tex`):

- Section 1, Definition 1: `IsLieBiderivation`, `IsInnerLieBiderivation`, `biderivationSubmodule`.
- Section 1, Lemma 2: `IsLieBiderivation.apply_center_right`,
  `IsLieBiderivation.apply_center_left`.
- Section 1, Lemma 3: `biderivationQuotientMap`, `biderivationQuotientMap_injective`,
  `biderivationQuotientMap_bijective_iff`.
- Section 1.2, Definition 7: `IsLieCommutingMap`, `IsLieCommutingMap.bracket_eq`,
  `IsLieCommutingMap.isLieBiderivation`.
- Section 1.2, Definition 9: `IsCommutativePostLie`, `IsTrivialPostLie`,
  `IsCommutativePostLie.isLieBiderivation`.
- Section 2.2, Lemma 19: `IsAlgBiderivation`,
  `IsAlgBiderivation.isLieBiderivation_commBracket`.
-/

@[expose] public section

namespace Papers.arxiv_2405_07014

section LieBiderivation

/-- A bilinear map `f : L →ₗ[R] L →ₗ[R] L` on a Lie `R`-algebra `L` is a *biderivation* if it is
a Lie derivation in each argument separately. -/
def IsLieBiderivation (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (f : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y z : L, f ⁅x, y⁆ z = ⁅f x z, y⁆ + ⁅x, f y z⁆) ∧
  (∀ x y z : L, f x ⁅y, z⁆ = ⁅f x y, z⁆ + ⁅y, f x z⁆)

/-- A Lie biderivation `f` is *inner* if `f x y = λ • ⁅x, y⁆` for some scalar `λ : R`. -/
def IsInnerLieBiderivation (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (f : L →ₗ[R] L →ₗ[R] L) : Prop :=
  ∃ c : R, ∀ x y : L, f x y = c • ⁅x, y⁆

/-- The `R`-submodule `B(L)` of all Lie biderivations on `L`. -/
def biderivationSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    Submodule R (L →ₗ[R] L →ₗ[R] L) where
  carrier := {f | IsLieBiderivation R L f}
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  add_mem' {f g} hf hg := ⟨fun x y z ↦ by
    simp only [LinearMap.add_apply, hf.1, hg.1, lie_add, add_lie]; abel,
    fun x y z ↦ by
    simp only [LinearMap.add_apply, hf.2, hg.2, lie_add, add_lie]; abel⟩
  smul_mem' c {f} hf := ⟨fun x y z ↦ by
    simp only [LinearMap.smul_apply, hf.1, lie_smul, smul_lie, smul_add],
    fun x y z ↦ by
    simp only [LinearMap.smul_apply, hf.2, lie_smul, smul_lie, smul_add]⟩

section LieBiderivationProps

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Definitional unfolding of `IsLieBiderivation`. -/
theorem isLieBiderivation_def (f : L →ₗ[R] L →ₗ[R] L) :
    IsLieBiderivation R L f ↔
      (∀ x y z : L, f ⁅x, y⁆ z = ⁅f x z, y⁆ + ⁅x, f y z⁆) ∧
      (∀ x y z : L, f x ⁅y, z⁆ = ⁅f x y, z⁆ + ⁅y, f x z⁆) :=
  Iff.rfl

/-- Right-slot Leibniz identity of a Lie biderivation. -/
theorem IsLieBiderivation.right_leibniz {f : L →ₗ[R] L →ₗ[R] L}
    (hf : IsLieBiderivation R L f) (x y z : L) :
    f x ⁅y, z⁆ = ⁅f x y, z⁆ + ⁅y, f x z⁆ :=
  hf.2 x y z

/-- Left-slot Leibniz identity of a Lie biderivation. -/
theorem IsLieBiderivation.left_leibniz {f : L →ₗ[R] L →ₗ[R] L}
    (hf : IsLieBiderivation R L f) (x y z : L) :
    f ⁅x, y⁆ z = ⁅f x z, y⁆ + ⁅x, f y z⁆ :=
  hf.1 x y z

/-- Fixing the first argument of a Lie biderivation yields a Mathlib `LieDerivation R L L`. -/
def IsLieBiderivation.rightLieDerivation {f : L →ₗ[R] L →ₗ[R] L}
    (hf : IsLieBiderivation R L f) (x : L) : LieDerivation R L L where
  toLinearMap := f x
  leibniz' y z := by
    rw [hf.right_leibniz x y z, ← lie_skew (f x y) z, add_comm, sub_eq_add_neg]

/-- Fixing the second argument of a Lie biderivation yields a Mathlib `LieDerivation R L L`. -/
def IsLieBiderivation.leftLieDerivation {f : L →ₗ[R] L →ₗ[R] L}
    (hf : IsLieBiderivation R L f) (z : L) : LieDerivation R L L where
  toLinearMap := f.flip z
  leibniz' x y := by
    simp only [LinearMap.flip_apply, hf.left_leibniz x y z, ← lie_skew (f x z) y,
      add_comm, sub_eq_add_neg]

/-- Every inner Lie biderivation is a Lie biderivation. -/
theorem IsInnerLieBiderivation.isLieBiderivation {f : L →ₗ[R] L →ₗ[R] L}
    (hf : IsInnerLieBiderivation R L f) : IsLieBiderivation R L f := by
  rcases hf with ⟨c, hc⟩
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [hc, lie_smul, smul_lie, ← smul_add]
    congr 1
    rw [← lie_skew ⁅x, y⁆ z, leibniz_lie z x y, ← lie_skew x z, ← lie_skew y z]
    simp only [lie_neg, neg_lie]; abel
  · simp only [hc, lie_smul, smul_lie, ← smul_add]
    congr 1
    exact leibniz_lie x y z

@[simp]
theorem mem_biderivationSubmodule_iff {f : L →ₗ[R] L →ₗ[R] L} :
    f ∈ biderivationSubmodule R L ↔ IsLieBiderivation R L f :=
  Iff.rfl

private lemma center_bracket_right {a : L} (ha : a ∈ LieAlgebra.center R L) (x : L) :
    ⁅x, a⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule R L L a).mp ha x

private lemma center_bracket_left {a : L} (ha : a ∈ LieAlgebra.center R L) (x : L) :
    ⁅a, x⁆ = 0 := by
  rw [← lie_skew a x, center_bracket_right ha x, neg_zero]

/-- If `L` is a perfect Lie algebra and `a ∈ Z(L)`, then `f x a = 0` for every biderivation `f`
and every `x : L`. -/
theorem IsLieBiderivation.apply_center_right {f : L →ₗ[R] L →ₗ[R] L}
    (hf : IsLieBiderivation R L f) (hL : LieAlgebra.derivedSeries R L 1 = ⊤)
    {a : L} (ha : a ∈ LieAlgebra.center R L) (x : L) :
    f x a = 0 := by
  have hcomm : ∀ y z : L, ⁅z, f y a⁆ = 0 := by
    intro y z
    have h1 := hf.right_leibniz y z a
    rw [center_bracket_right ha z, map_zero, center_bracket_right ha (f y z), zero_add] at h1
    exact h1.symm
  have hx : x ∈ Submodule.span R {⁅u, v⁆ | (u : L) (v : L)} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq, hL]; simp
  induction hx using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨u, v, rfl⟩
    rw [hf.left_leibniz u v a, ← lie_skew (f u a) v, hcomm u v, neg_zero, zero_add, hcomm v u]
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul r u _ hu => simp [hu]

/-- If `L` is a perfect Lie algebra and `a ∈ Z(L)`, then `f a x = 0` for every biderivation `f`
and every `x : L`. -/
theorem IsLieBiderivation.apply_center_left {f : L →ₗ[R] L →ₗ[R] L}
    (hf : IsLieBiderivation R L f) (hL : LieAlgebra.derivedSeries R L 1 = ⊤)
    {a : L} (ha : a ∈ LieAlgebra.center R L) (x : L) :
    f a x = 0 := by
  have hcomm : ∀ y z : L, ⁅y, f a z⁆ = 0 := by
    intro y z
    have h1 := hf.left_leibniz y a z
    rw [center_bracket_right ha y, map_zero, LinearMap.zero_apply, center_bracket_right ha (f y z),
      zero_add] at h1
    exact h1.symm
  have hx : x ∈ Submodule.span R {⁅u, v⁆ | (u : L) (v : L)} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq, hL]; simp
  induction hx using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨u, v, rfl⟩
    rw [hf.right_leibniz a u v, ← lie_skew (f a u) v, hcomm v u, neg_zero, zero_add, hcomm u v]
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul r u _ hu => simp [hu]

/-- Quotient representative function underlying `quotientBilin`. -/
def quotientBilinFn (hL : LieAlgebra.derivedSeries R L 1 = ⊤)
    (Z' : LieIdeal R L) (hZ' : Z' ≤ LieAlgebra.center R L)
    (f : biderivationSubmodule R L) (x y : L ⧸ Z') : L ⧸ Z' :=
  Quotient.liftOn₂' x y (fun a b ↦ LieSubmodule.Quotient.mk (f.1 a b)) fun a₁ b₁ a₂ b₂ ha hb ↦ by
    apply (Submodule.Quotient.eq Z'.toSubmodule).2
    rw [Submodule.quotientRel_def] at ha hb
    have hdiff : f.1 a₁ b₁ - f.1 a₂ b₂ = f.1 (a₁ - a₂) b₁ + f.1 a₂ (b₁ - b₂) := by
      rw [map_sub, LinearMap.sub_apply, map_sub]; abel
    rw [hdiff, f.2.apply_center_left hL (hZ' ha) b₁, f.2.apply_center_right hL (hZ' hb) a₂,
      add_zero]
    exact Z'.zero_mem

/-- Induced bilinear map on `L ⧸ Z'` for a central ideal `Z' ≤ Z(L)` of a perfect Lie
algebra `L`. -/
def quotientBilin (hL : LieAlgebra.derivedSeries R L 1 = ⊤)
    (Z' : LieIdeal R L) (hZ' : Z' ≤ LieAlgebra.center R L)
    (f : biderivationSubmodule R L) : (L ⧸ Z') →ₗ[R] (L ⧸ Z') →ₗ[R] (L ⧸ Z') :=
  LinearMap.mk₂ R (quotientBilinFn hL Z' hZ' f)
    (fun x₁ x₂ y ↦ by
      induction x₁, x₂, y using Quotient.inductionOn₃' with
      | _ a₁ a₂ b =>
        change LieSubmodule.Quotient.mk (f.1 (a₁ + a₂) b) =
          LieSubmodule.Quotient.mk (f.1 a₁ b) + LieSubmodule.Quotient.mk (f.1 a₂ b)
        rw [map_add, LinearMap.add_apply]; rfl)
    (fun r x y ↦ by
      induction x, y using Quotient.inductionOn₂' with
      | _ a b =>
        change LieSubmodule.Quotient.mk (f.1 (r • a) b) = r • LieSubmodule.Quotient.mk (f.1 a b)
        rw [map_smul, LinearMap.smul_apply]; rfl)
    (fun x y₁ y₂ ↦ by
      induction x, y₁, y₂ using Quotient.inductionOn₃' with
      | _ a b₁ b₂ =>
        change LieSubmodule.Quotient.mk (f.1 a (b₁ + b₂)) =
          LieSubmodule.Quotient.mk (f.1 a b₁) + LieSubmodule.Quotient.mk (f.1 a b₂)
        rw [map_add]; rfl)
    (fun r x y ↦ by
      induction x, y using Quotient.inductionOn₂' with
      | _ a b =>
        change LieSubmodule.Quotient.mk (f.1 a (r • b)) = r • LieSubmodule.Quotient.mk (f.1 a b)
        rw [map_smul]; rfl)

/-- Evaluation of `quotientBilin` on quotient representatives. -/
theorem quotientBilin_apply (hL : LieAlgebra.derivedSeries R L 1 = ⊤)
    (Z' : LieIdeal R L) (hZ' : Z' ≤ LieAlgebra.center R L)
    (f : biderivationSubmodule R L) (x y : L) :
    quotientBilin hL Z' hZ' f (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) =
      LieSubmodule.Quotient.mk (f.1 x y) :=
  (rfl)

/-- Canonical linear map `π : B(L) →ₗ[R] B(L ⧸ Z')` induced by a central ideal
`Z' ≤ Z(L)` of a perfect Lie algebra `L`. -/
def biderivationQuotientMap (hL : LieAlgebra.derivedSeries R L 1 = ⊤)
    (Z' : LieIdeal R L) (hZ' : Z' ≤ LieAlgebra.center R L) :
    biderivationSubmodule R L →ₗ[R] biderivationSubmodule R (L ⧸ Z') where
  toFun f :=
    ⟨quotientBilin hL Z' hZ' f,
      ⟨fun x y z ↦ by
        induction x, y, z using Quotient.inductionOn₃' with
        | _ x y z =>
          change quotientBilin hL Z' hZ' f (LieSubmodule.Quotient.mk ⁅x, y⁆)
            (LieSubmodule.Quotient.mk z) =
            ⁅quotientBilin hL Z' hZ' f (LieSubmodule.Quotient.mk x)
              (LieSubmodule.Quotient.mk z), LieSubmodule.Quotient.mk y⁆ +
            ⁅LieSubmodule.Quotient.mk x, quotientBilin hL Z' hZ' f
              (LieSubmodule.Quotient.mk y) (LieSubmodule.Quotient.mk z)⁆
          rw [quotientBilin_apply, quotientBilin_apply, quotientBilin_apply,
            f.2.left_leibniz x y z]
          rfl,
       fun x y z ↦ by
        induction x, y, z using Quotient.inductionOn₃' with
        | _ x y z =>
          change quotientBilin hL Z' hZ' f (LieSubmodule.Quotient.mk x)
            (LieSubmodule.Quotient.mk ⁅y, z⁆) =
            ⁅quotientBilin hL Z' hZ' f (LieSubmodule.Quotient.mk x)
              (LieSubmodule.Quotient.mk y), LieSubmodule.Quotient.mk z⁆ +
            ⁅LieSubmodule.Quotient.mk y, quotientBilin hL Z' hZ' f
              (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk z)⁆
          rw [quotientBilin_apply, quotientBilin_apply, quotientBilin_apply,
            f.2.right_leibniz x y z]
          rfl⟩⟩
  map_add' f g := by
    ext x y
    induction x, y using Quotient.inductionOn₂' with
    | _ x y =>
      change quotientBilin hL Z' hZ' (f + g) (LieSubmodule.Quotient.mk x)
        (LieSubmodule.Quotient.mk y) =
        quotientBilin hL Z' hZ' f (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) +
        quotientBilin hL Z' hZ' g (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y)
      rw [quotientBilin_apply, quotientBilin_apply, quotientBilin_apply]
      rfl
  map_smul' c f := by
    ext x y
    induction x, y using Quotient.inductionOn₂' with
    | _ x y =>
      change quotientBilin hL Z' hZ' (c • f) (LieSubmodule.Quotient.mk x)
        (LieSubmodule.Quotient.mk y) =
        c • quotientBilin hL Z' hZ' f (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y)
      rw [quotientBilin_apply, quotientBilin_apply]
      rfl

@[simp]
theorem biderivationQuotientMap_apply (hL : LieAlgebra.derivedSeries R L 1 = ⊤)
    (Z' : LieIdeal R L) (hZ' : Z' ≤ LieAlgebra.center R L)
    (f : biderivationSubmodule R L) (x y : L) :
    (biderivationQuotientMap hL Z' hZ' f).1
      (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) =
      LieSubmodule.Quotient.mk (f.1 x y) :=
  (rfl)

/-- For a perfect Lie algebra `L` and central ideal `Z' ≤ Z(L)`, the quotient map
`biderivationQuotientMap` is injective. -/
theorem biderivationQuotientMap_injective (hL : LieAlgebra.derivedSeries R L 1 = ⊤)
    (Z' : LieIdeal R L) (hZ' : Z' ≤ LieAlgebra.center R L) :
    Function.Injective (biderivationQuotientMap hL Z' hZ') := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hmem : ∀ x y : L, f.1 x y ∈ LieAlgebra.center R L := by
    intro x y
    have h0 : (biderivationQuotientMap hL Z' hZ' f).1
        (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) = 0 := by
      rw [hf]; rfl
    rw [biderivationQuotientMap_apply, LieSubmodule.Quotient.mk_eq_zero'] at h0
    exact hZ' h0
  ext x y
  have hx : x ∈ Submodule.span R {⁅u, v⁆ | (u : L) (v : L)} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq, hL]; simp
  induction hx using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨u, v, rfl⟩
    rw [f.2.left_leibniz u v y, center_bracket_left (hmem u y) v,
      center_bracket_right (hmem v y) u, add_zero]
    rfl
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul r u _ hu => simp [hu]

/-- The quotient map `biderivationQuotientMap` is bijective if and only if every biderivation of
`L ⧸ Z'` extends to a biderivation of `L`. -/
theorem biderivationQuotientMap_bijective_iff (hL : LieAlgebra.derivedSeries R L 1 = ⊤)
    (Z' : LieIdeal R L) (hZ' : Z' ≤ LieAlgebra.center R L) :
    Function.Bijective (biderivationQuotientMap hL Z' hZ') ↔
      ∀ g : biderivationSubmodule R (L ⧸ Z'),
        ∃ f : biderivationSubmodule R L, biderivationQuotientMap hL Z' hZ' f = g :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨biderivationQuotientMap_injective hL Z' hZ', h⟩⟩

end LieBiderivationProps

/-- A linear map `φ : L →ₗ[R] L` on a Lie algebra `L` is *commuting* if `⁅φ x, x⁆ = 0` for all
`x : L`. -/
def IsLieCommutingMap (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (φ : L →ₗ[R] L) : Prop :=
  ∀ x : L, ⁅φ x, x⁆ = 0

section LieCommutingMapProps

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A commuting linear map satisfies `⁅φ x, y⁆ = ⁅x, φ y⁆`. -/
theorem IsLieCommutingMap.bracket_eq {φ : L →ₗ[R] L} (hφ : IsLieCommutingMap R L φ) (x y : L) :
    ⁅φ x, y⁆ = ⁅x, φ y⁆ := by
  have h := hφ (x + y)
  simp only [map_add, add_lie, lie_add, hφ x, hφ y, zero_add, add_zero] at h
  have hskew : ⁅φ y, x⁆ = -⁅x, φ y⁆ := (lie_skew (φ y) x).symm
  rw [hskew, add_comm] at h
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)

/-- Every commuting linear map `φ` induces a biderivation `(x, y) ↦ ⁅φ x, y⁆`. -/
theorem IsLieCommutingMap.isLieBiderivation {φ : L →ₗ[R] L} (hφ : IsLieCommutingMap R L φ) :
    IsLieBiderivation R L ((LieAlgebra.lieBracket R L).comp φ) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LieAlgebra.lieBracket_apply]
    rw [hφ.bracket_eq ⁅x, y⁆ z, hφ.bracket_eq x z, hφ.bracket_eq y z]
    rw [← lie_skew ⁅x, y⁆ (φ z), leibniz_lie (φ z) x y, ← lie_skew x (φ z), ← lie_skew y (φ z)]
    simp only [lie_neg, neg_lie]; abel
  · simp only [LinearMap.comp_apply, LieAlgebra.lieBracket_apply]
    exact leibniz_lie (φ x) y z

end LieCommutingMapProps

end LieBiderivation

section PostLieBiderivation

/-- A post-Lie ring `L` is *commutative* if its post-Lie product `x ▷ y` is symmetric. -/
def IsCommutativePostLie (L : Type*) [PostLieRing L] : Prop :=
  ∀ x y : L, PostLieRing.tri x y = PostLieRing.tri y x

/-- A post-Lie ring `L` is *trivial* if its post-Lie product `x ▷ y` vanishes identically. -/
def IsTrivialPostLie (L : Type*) [PostLieRing L] : Prop :=
  ∀ x y : L, PostLieRing.tri x y = 0

/-- Bilinear post-Lie multiplication map `L →ₗ[R] L →ₗ[R] L`. -/
def postLieBilin (R L : Type*) [CommRing R] [PostLieRing L] [PostLieAlgebra R L] :
    L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R PostLieRing.tri PostLieRing.add_tri PostLieAlgebra.smul_tri
    PostLieRing.tri_add PostLieAlgebra.tri_smul

section PostLieBiderivationProps

variable {R L : Type*} [CommRing R] [PostLieRing L] [PostLieAlgebra R L]

@[simp]
theorem postLieBilin_apply (x y : L) : postLieBilin R L x y = PostLieRing.tri x y :=
  rfl

/-- Every commutative post-Lie algebra product defines a Lie biderivation `postLieBilin R L`. -/
theorem IsCommutativePostLie.isLieBiderivation (hcomm : IsCommutativePostLie L) :
    IsLieBiderivation R L (postLieBilin R L) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [postLieBilin_apply]
    rw [hcomm ⁅x, y⁆ z, PostLieRing.tri_lie z x y, hcomm z x, hcomm z y]
  · simp only [postLieBilin_apply]
    exact PostLieRing.tri_lie x y z

end PostLieBiderivationProps

/-- A bilinear product `mul : L →ₗ[R] L →ₗ[R] L` on a fixed Lie `R`-algebra `L` is a *commutative
post-Lie algebra structure* on `L` if it is symmetric, satisfies `[x, y] · z = x · (y · z) -
y · (x · z)`, and acts by Lie derivations in the second slot. -/
def IsCommutativePostLieOn (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y : L, mul x y = mul y x) ∧
  (∀ x y z : L, mul ⁅x, y⁆ z = mul x (mul y z) - mul y (mul x z)) ∧
  (∀ x y z : L, mul x ⁅y, z⁆ = ⁅mul x y, z⁆ + ⁅y, mul x z⁆)

/-- Every commutative post-Lie algebra product `mul` on a fixed Lie algebra `L` is a Lie
biderivation. -/
theorem IsCommutativePostLieOn.isLieBiderivation {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {mul : L →ₗ[R] L →ₗ[R] L} (hcomm : IsCommutativePostLieOn R L mul) :
    IsLieBiderivation R L mul := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ hcomm.2.2 x y z⟩
  rw [hcomm.1 ⁅x, y⁆ z, hcomm.2.2 z x y, hcomm.1 z x, hcomm.1 z y]

end PostLieBiderivation

section NonAssocBiderivation

/-- A bilinear map `f : A →ₗ[R] A →ₗ[R] A` on an `R`-module equipped with an `R`-bilinear
multiplication `mul` is an *algebra biderivation* if it satisfies the Leibniz rule in both slots. -/
def IsAlgBiderivation (R : Type*) {A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (mul : A →ₗ[R] A →ₗ[R] A) (f : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ x y z : A, f (mul x y) z = mul (f x z) y + mul x (f y z)) ∧
  (∀ x y z : A, f x (mul y z) = mul (f x y) z + mul y (f x z))

section NonAssocBiderivationProps

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Transported bilinear map on `LinearMap.BilinLie (LinearMap.commBracket mul)`. -/
def toBilinLieMap {mul : A →ₗ[R] A →ₗ[R] A} (f : A →ₗ[R] A →ₗ[R] A) :
    LinearMap.BilinLie (LinearMap.commBracket mul) →ₗ[R]
      LinearMap.BilinLie (LinearMap.commBracket mul) →ₗ[R]
        LinearMap.BilinLie (LinearMap.commBracket mul) :=
  LinearMap.mk₂ R (fun x y ↦ ⟨f x.val y.val⟩)
    (fun x₁ x₂ y ↦ by ext; simp)
    (fun r x y ↦ by ext; simp)
    (fun x y₁ y₂ ↦ by ext; simp)
    (fun r x y ↦ by ext; simp)

@[simp]
theorem toBilinLieMap_apply_val {mul : A →ₗ[R] A →ₗ[R] A} (f : A →ₗ[R] A →ₗ[R] A)
    (x y : LinearMap.BilinLie (LinearMap.commBracket mul)) :
    (toBilinLieMap f x y).val = f x.val y.val :=
  rfl

/-- Every algebra biderivation of a Lie-admissible `R`-bilinear product `mul` is a Lie
biderivation of the sub-adjacent Lie algebra `LinearMap.BilinLie (LinearMap.commBracket mul)`. -/
theorem IsAlgBiderivation.isLieBiderivation_commBracket {mul : A →ₗ[R] A →ₗ[R] A}
    (hadm : LinearMap.IsLieAdmissible mul) {f : A →ₗ[R] A →ₗ[R] A}
    (hf : IsAlgBiderivation R mul f) :
    let : LieRing (LinearMap.BilinLie (LinearMap.commBracket mul)) :=
      LinearMap.BilinLie.lieRing (LinearMap.commBracket_self mul) hadm
    let : LieAlgebra R (LinearMap.BilinLie (LinearMap.commBracket mul)) :=
      LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self mul) hadm
    IsLieBiderivation R (LinearMap.BilinLie (LinearMap.commBracket mul)) (toBilinLieMap f) := by
  let : LieRing (LinearMap.BilinLie (LinearMap.commBracket mul)) :=
    LinearMap.BilinLie.lieRing (LinearMap.commBracket_self mul) hadm
  let : LieAlgebra R (LinearMap.BilinLie (LinearMap.commBracket mul)) :=
    LinearMap.BilinLie.lieAlgebra (LinearMap.commBracket_self mul) hadm
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · ext
    change f (mul x.val y.val - mul y.val x.val) z.val =
      (mul (f x.val z.val) y.val - mul y.val (f x.val z.val)) +
      (mul x.val (f y.val z.val) - mul (f y.val z.val) x.val)
    rw [map_sub, LinearMap.sub_apply, hf.1 x.val y.val z.val, hf.1 y.val x.val z.val]
    abel
  · ext
    change f x.val (mul y.val z.val - mul z.val y.val) =
      (mul (f x.val y.val) z.val - mul z.val (f x.val y.val)) +
      (mul y.val (f x.val z.val) - mul (f x.val z.val) y.val)
    rw [map_sub, hf.2 x.val y.val z.val, hf.2 x.val z.val y.val]
    abel

end NonAssocBiderivationProps

end NonAssocBiderivation

end Papers.arxiv_2405_07014
