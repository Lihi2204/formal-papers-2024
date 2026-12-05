module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Inductive description
   of quadratic Hom-Lie algebras with twist maps in the centroid", arXiv:2409.04546,
   https://arxiv.org/abs/2409.04546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.HomLie
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quadratic Hom-Lie Algebras with Centroid Twist Maps

Substructures (ideals, orthogonal ideals, quotients, center, derived submodule),
decomposability, derivations, bilinear skew-symmetric maps `o(B)`, isometric Hom-Lie
equivalences, and the induced Lie algebra bracket `[x, y]_Lie = T([x, y])` for quadratic
Hom-Lie algebras with twist map in the centroid, built on `HomLie.Algebra`,
`HomLie.QuadraticAlgebra`, and `HomLie.IsCentroidTwist`.

## Main declarations

- `Papers.arxiv_2409_04546.Ideal`: Hom-Lie ideals of `HomLie.Algebra`, complete lattice,
  induced algebra, orthogonal ideal `Ideal.orthogonal`, and quotient `Ideal.quotient`.
- `Papers.arxiv_2409_04546.IsLieJacobi`: predicate asserting the untwisted Jacobi identity
  and `toLieAlgebra` conversion.
- `Papers.arxiv_2409_04546.centerSubmodule`, `Papers.arxiv_2409_04546.derivedSubmodule`,
  `Papers.arxiv_2409_04546.orthogonal_derived_eq_center`: center, derived ideal, and duality.
- `Papers.arxiv_2409_04546.IsDecomposable`, `Papers.arxiv_2409_04546.IsIndecomposable`:
  metric-orthogonal decomposability and maximal-ideal isotropy.
- `Papers.arxiv_2409_04546.derSubmodule`, `Papers.arxiv_2409_04546.skewEndSubmodule`,
  `Papers.arxiv_2409_04546.IsometricEquiv`, `Papers.arxiv_2409_04546.centroidLieAlgebra`:
  derivations `Der(g)`, `o(B)`, isometric Hom-Lie equivalences, and `[x, y]_Lie = T([x, y])`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04546`):
- Introduction and §1 (`main.tex:166-184`, `222-282`): definitions of ideals, `Der(g)`,
  `o(B)`, Lie-Jacobi identity, decomposability, and the quadratic Lie algebra
  `(g, [·, ·]_Lie, B)` and derivations `D_i` of [Central, Props. 1.1, 1.3].

## Formalization Notes

None in this foundational module.
-/

public section

namespace Papers.arxiv_2409_04546

open scoped LinearMap

/-! ### 1. Hom-Lie Ideals, Orthogonal Ideals, and Quotients -/

/-- A *Hom-Lie ideal* of `H : HomLie.Algebra R L` is an `R`-submodule closed under `H.twist`
and ambient brackets `[x, y]`. -/
structure Ideal {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (H : HomLie.Algebra R L) extends Submodule R L where
  /-- Closure under the twist endomorphism `H.twist`. -/
  twist_mem' : ∀ {x : L}, x ∈ carrier → H.twist x ∈ carrier
  /-- Closure under brackets with arbitrary elements of `L`. -/
  bracket_mem_left' : ∀ {x y : L}, x ∈ carrier → H.bracket x y ∈ carrier

namespace Ideal

section Basic

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {H : HomLie.Algebra R L}

instance instSetLike : SetLike (Ideal H) L where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨⟨⟩⟩; rcases I₂ with ⟨⟨⟩⟩
    congr
    exact SetLike.coe_injective h

instance (priority := mid) instCoeOutSubmodule : CoeOut (Ideal H) (Submodule R L) :=
  ⟨Ideal.toSubmodule⟩

instance instPartialOrder : PartialOrder (Ideal H) :=
  .ofSetLike (Ideal H)

instance instAddSubgroupClass : AddSubgroupClass (Ideal H) L where
  add_mem := Submodule.add_mem _
  zero_mem I := I.zero_mem'
  neg_mem {I} _ hx := show -_ ∈ I.toSubmodule from neg_mem hx

instance instSMulMemClass : SMulMemClass (Ideal H) R L where
  smul_mem {I} := SMulMemClass.smul_mem (s := I.toSubmodule)

@[simp]
theorem mem_toSubmodule (I : Ideal H) {x : L} : x ∈ I.toSubmodule ↔ x ∈ I :=
  Iff.rfl

@[simp]
theorem mem_mk_iff (p : Submodule R L) (ht hb) {x : L} :
    x ∈ (⟨p, ht, hb⟩ : Ideal H) ↔ x ∈ p :=
  Iff.rfl

@[simp]
theorem toSubmodule_mk (p : Submodule R L) (ht hb) :
    (⟨p, ht, hb⟩ : Ideal H).toSubmodule = p :=
  rfl

@[ext]
theorem ext {I₁ I₂ : Ideal H} (h : ∀ x : L, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

theorem toSubmodule_injective :
    Function.Injective (toSubmodule : Ideal H → Submodule R L) :=
  fun _ _ h ↦ by ext x; rw [← mem_toSubmodule, ← mem_toSubmodule, h]

@[simp]
theorem toSubmodule_inj {I₁ I₂ : Ideal H} : I₁.toSubmodule = I₂.toSubmodule ↔ I₁ = I₂ :=
  toSubmodule_injective.eq_iff

@[simp]
theorem toSubmodule_le_toSubmodule {I₁ I₂ : Ideal H} :
    I₁.toSubmodule ≤ I₂.toSubmodule ↔ I₁ ≤ I₂ :=
  Iff.rfl

/-- An ideal `I` is closed under `H.twist`. -/
theorem twist_mem (I : Ideal H) {x : L} (hx : x ∈ I) : H.twist x ∈ I :=
  I.twist_mem' hx

/-- Left bracket closure: if `x ∈ I`, then `H.bracket x y ∈ I`. -/
theorem bracket_mem_left (I : Ideal H) {x y : L} (hx : x ∈ I) : H.bracket x y ∈ I :=
  I.bracket_mem_left' hx

/-- Right bracket closure: if `y ∈ I`, then `H.bracket x y ∈ I`. -/
theorem bracket_mem_right (I : Ideal H) {x y : L} (hy : y ∈ I) : H.bracket x y ∈ I := by
  rw [H.bracket_swap x y]
  exact neg_mem (I.bracket_mem_left hy)

/-- Induced Hom-Lie algebra structure on an ideal `I`. -/
def toHomLieAlgebra (I : Ideal H) : HomLie.Algebra R ↥I where
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨H.bracket x.1 y.1, I.bracket_mem_left x.2⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add (H.bracket x.1) y₁.1 y₂.1)
          map_smul' := fun r y ↦ Subtype.ext (map_smul (H.bracket x.1) r y.1) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦
        Subtype.ext (by simp [LinearMap.add_apply])
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦
        Subtype.ext (by simp [LinearMap.smul_apply]) }
  twist :=
    { toFun := fun x ↦ ⟨H.twist x.1, I.twist_mem x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add H.twist x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul H.twist r x.1) }
  bracket_self' x := Subtype.ext (H.bracket_self x.1)
  hom_jacobi' x y z := Subtype.ext (H.hom_jacobi x.1 y.1 z.1)

@[simp, norm_cast]
theorem coe_toHomLieAlgebra_bracket (I : Ideal H) (x y : I) :
    ((I.toHomLieAlgebra.bracket x y : I) : L) = H.bracket x y := by
  rfl

@[simp, norm_cast]
theorem coe_toHomLieAlgebra_twist (I : Ideal H) (x : I) :
    ((I.toHomLieAlgebra.twist x : I) : L) = H.twist x := by
  rfl

/-- An ideal inherits the centroid-twist property from the ambient algebra. -/
instance instIsCentroidTwist (I : Ideal H) [HomLie.IsCentroidTwist H] :
    HomLie.IsCentroidTwist I.toHomLieAlgebra where
  twist_bracket x y := Subtype.ext (H.twist_bracket_left x.1 y.1)

instance instBot : Bot (Ideal H) where
  bot :=
    { toSubmodule := ⊥
      twist_mem' := fun {x} hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero]
        exact Submodule.zero_mem _
      bracket_mem_left' := fun {x y} hx ↦ by
        rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply]
        exact Submodule.zero_mem _ }

instance instZero : Zero (Ideal H) := ⟨⊥⟩

instance instInhabited : Inhabited (Ideal H) := ⟨⊥⟩

instance instTop : Top (Ideal H) where
  top :=
    { toSubmodule := ⊤
      twist_mem' := fun _ ↦ Set.mem_univ _
      bracket_mem_left' := fun _ ↦ Set.mem_univ _ }

instance instMin : Min (Ideal H) where
  min I J :=
    { toSubmodule := I.toSubmodule ⊓ J.toSubmodule
      twist_mem' := fun hx ↦ ⟨I.twist_mem hx.1, J.twist_mem hx.2⟩
      bracket_mem_left' := fun hx ↦ ⟨I.bracket_mem_left hx.1, J.bracket_mem_left hx.2⟩ }

instance instMax : Max (Ideal H) where
  max I J :=
    { toSubmodule := I.toSubmodule ⊔ J.toSubmodule
      twist_mem' := fun hx ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        rw [map_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.twist_mem ha))
          (Submodule.mem_sup_right (J.twist_mem hb))
      bracket_mem_left' := fun {x y} hx ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        rw [map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.bracket_mem_left ha))
          (Submodule.mem_sup_right (J.bracket_mem_left hb)) }

instance instInfSet : InfSet (Ideal H) where
  sInf S :=
    { toSubmodule := sInf (toSubmodule '' S)
      twist_mem' := fun hx ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx ⊢
        exact fun I hI ↦ I.twist_mem (hx I hI)
      bracket_mem_left' := fun hx ↦ by
        simp only [Submodule.mem_carrier, Submodule.coe_sInf, Set.mem_iInter,
          Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hx ⊢
        exact fun I hI ↦ I.bracket_mem_left (hx I hI) }

private lemma sup_mem_helper {x : L} {S : Set (Ideal H)}
    (hx : x ∈ sSup (toSubmodule '' S)) (f : L → L)
    (hf0 : f 0 = 0) (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hmem : ∀ I ∈ S, ∀ a ∈ I, f a ∈ I) : f x ∈ sSup (toSubmodule '' S) := by
  obtain ⟨s, hs, hxs⟩ := Submodule.mem_sSup_iff_exists_finset.mp hx
  have hsub : ∀ t : Finset (Submodule R L), ↑t ⊆ toSubmodule '' S →
      ∀ y ∈ ⨆ q ∈ t, q, f y ∈ sSup (toSubmodule '' S) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ y hy
      have hy0 : y = 0 := by simpa using hy
      rw [hy0, hf0]
      exact Submodule.zero_mem _
    | insert q t _ ih =>
      intro ht y hy
      rw [Finset.iSup_insert] at hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
      rw [hfadd]
      refine Submodule.add_mem _ ?_ (ih (fun p hp ↦ ht (Finset.mem_insert_of_mem hp)) b hb)
      obtain ⟨I, hI, rfl⟩ : ∃ I ∈ S, I.toSubmodule = q := ht (Finset.mem_insert_self q t)
      exact (le_sSup (Set.mem_image_of_mem toSubmodule hI) : I.toSubmodule ≤ _)
        (hmem I hI a ha)
  exact hsub s hs x hxs

instance instSupSet : SupSet (Ideal H) where
  sSup S :=
    { toSubmodule := sSup (toSubmodule '' S)
      twist_mem' := fun hx ↦ by
        exact sup_mem_helper hx H.twist (map_zero H.twist) (map_add H.twist) fun I _ _ ha ↦
          I.twist_mem ha
      bracket_mem_left' := fun {_ y} hx ↦ by
        exact sup_mem_helper hx (fun a ↦ H.bracket a y) (by simp)
          (fun a b ↦ by simp [LinearMap.add_apply]) fun I _ _ ha ↦ I.bracket_mem_left ha }

@[simp]
theorem bot_toSubmodule : (⊥ : Ideal H).toSubmodule = ⊥ := by
  rfl

@[simp]
theorem mem_bot {x : L} : x ∈ (⊥ : Ideal H) ↔ x = 0 :=
  Submodule.mem_bot R

@[simp]
theorem top_toSubmodule : (⊤ : Ideal H).toSubmodule = ⊤ := by
  rfl

@[simp]
theorem mem_top (x : L) : x ∈ (⊤ : Ideal H) :=
  trivial

@[simp]
theorem inf_toSubmodule (I J : Ideal H) : (I ⊓ J).toSubmodule = I.toSubmodule ⊓ J.toSubmodule := by
  rfl

@[simp]
theorem mem_inf {I J : Ideal H} {x : L} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J :=
  Iff.rfl

@[simp]
theorem sup_toSubmodule (I J : Ideal H) : (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := by
  rfl

theorem mem_sup {I J : Ideal H} {x : L} :
    x ∈ I ⊔ J ↔ ∃ y ∈ I, ∃ z ∈ J, y + z = x :=
  Submodule.mem_sup

@[simp]
theorem sInf_toSubmodule (S : Set (Ideal H)) :
    (sInf S).toSubmodule = sInf (toSubmodule '' S) := by
  rfl

@[simp]
theorem sSup_toSubmodule (S : Set (Ideal H)) :
    (sSup S).toSubmodule = sSup (toSubmodule '' S) := by
  rfl

instance instCompleteLattice : CompleteLattice (Ideal H) :=
  toSubmodule_injective.completeLattice toSubmodule .rfl .rfl sup_toSubmodule inf_toSubmodule
    (fun S ↦ by rw [sSup_toSubmodule, sSup_image])
    (fun S ↦ by rw [sInf_toSubmodule, sInf_image]) rfl rfl

end Basic

section Orthogonal

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- In a quadratic Hom-Lie algebra `Q`, the metric-orthogonal complement `I⊥` of an ideal `I`
is again an ideal of `Q`. -/
def orthogonal (Q : HomLie.QuadraticAlgebra R L) (I : Ideal Q.toAlgebra) :
    Ideal Q.toAlgebra where
  toSubmodule := Q.metric.orthogonal I.toSubmodule
  twist_mem' {x} hx := by
    change x ∈ Q.metric.orthogonal I.toSubmodule at hx
    change Q.twist x ∈ Q.metric.orthogonal I.toSubmodule
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
    intro y hy
    rw [← Q.twist_isSelfAdjoint]
    exact hx (Q.twist y) (I.twist_mem hy)
  bracket_mem_left' {x y} hx := by
    change x ∈ Q.metric.orthogonal I.toSubmodule at hx
    change Q.bracket x y ∈ Q.metric.orthogonal I.toSubmodule
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
    intro z hz
    rw [Q.bracket_swap x y, map_neg, neg_eq_zero, ← Q.metric_invariant]
    exact hx (Q.bracket z y) (I.bracket_mem_left hz)

@[simp]
theorem orthogonal_toSubmodule (Q : HomLie.QuadraticAlgebra R L) (I : Ideal Q.toAlgebra) :
    (orthogonal Q I).toSubmodule = Q.metric.orthogonal I.toSubmodule := by
  rfl

@[simp]
theorem mem_orthogonal {Q : HomLie.QuadraticAlgebra R L} {I : Ideal Q.toAlgebra} {x : L} :
    x ∈ orthogonal Q I ↔ ∀ y ∈ I, Q.metric y x = 0 := by
  rw [← mem_toSubmodule, orthogonal_toSubmodule, LinearMap.BilinForm.mem_orthogonal_iff]
  exact Iff.rfl

theorem orthogonal_antimono {Q : HomLie.QuadraticAlgebra R L} {I J : Ideal Q.toAlgebra}
    (h : I ≤ J) : orthogonal Q J ≤ orthogonal Q I :=
  LinearMap.BilinForm.orthogonal_le h

theorem orthogonal_bot (Q : HomLie.QuadraticAlgebra R L) : orthogonal Q ⊥ = ⊤ :=
  toSubmodule_injective (by simp [LinearMap.BilinForm.orthogonal_bot])

theorem orthogonal_top (Q : HomLie.QuadraticAlgebra R L) : orthogonal Q ⊤ = ⊥ :=
  toSubmodule_injective (by simp [LinearMap.BilinForm.orthogonal_top_eq_bot Q.metric_nondegenerate])

theorem le_orthogonal_orthogonal (Q : HomLie.QuadraticAlgebra R L) (I : Ideal Q.toAlgebra) :
    I ≤ orthogonal Q (orthogonal Q I) :=
  LinearMap.BilinForm.le_orthogonal_orthogonal Q.metric_isRefl

/-- The induced quadratic Hom-Lie structure on an ideal `I` whose complement is `I⊥`. -/
def toQuadraticAlgebraOfIsCompl (Q : HomLie.QuadraticAlgebra R L) (I : Ideal Q.toAlgebra)
    (hcomp : IsCompl I.toSubmodule (Q.metric.orthogonal I.toSubmodule)) :
    HomLie.QuadraticAlgebra R ↥I where
  __ := I.toHomLieAlgebra
  metric := Q.metric.restrict I.toSubmodule
  metric_isSymm' := ⟨fun x y ↦ Q.metric_symm x.1 y.1⟩
  metric_nondegenerate' := by
    have hsep : (Q.metric.restrict I.toSubmodule).SeparatingLeft := by
      intro x hx
      apply Subtype.ext
      apply Q.metric_nondegenerate.1
      intro z
      have hz : z ∈ I.toSubmodule ⊔ Q.metric.orthogonal I.toSubmodule := by
        rw [hcomp.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      have hxb : Q.metric x.1 b = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hb) x.1 x.2
      have hxa : Q.metric x.1 a = 0 := hx ⟨a, ha⟩
      rw [map_add, hxa, hxb, add_zero]
    refine ⟨hsep, fun y hy ↦ hsep y fun x ↦ ?_⟩
    change Q.metric y.1 x.1 = 0
    rw [Q.metric_symm]
    exact hy x
  metric_invariant' x y z := Q.metric_invariant x.1 y.1 z.1
  twist_isSelfAdjoint' x y := Q.twist_isSelfAdjoint x.1 y.1

end Orthogonal

section Quotient

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {H : HomLie.Algebra R L} (I : Ideal H)

/-- The quotient Hom-Lie algebra structure on `L ⧸ I.toSubmodule`. -/
def quotient : HomLie.Algebra R (L ⧸ I.toSubmodule) :=
  let bL : L → (L ⧸ I.toSubmodule) →ₗ[R] (L ⧸ I.toSubmodule) := fun x ↦
    I.toSubmodule.liftQ (I.toSubmodule.mkQ.comp (H.bracket x)) fun y hy ↦ by
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact I.bracket_mem_right hy
  { bracket :=
      I.toSubmodule.liftQ
        { toFun := bL
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
            induction q using Submodule.Quotient.induction_on with
            | _ y =>
              simp only [bL, LinearMap.add_apply, Submodule.liftQ_apply, LinearMap.coe_comp,
                Function.comp_apply, Submodule.mkQ_apply, map_add, ← Submodule.Quotient.mk_add]
          map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
            induction q using Submodule.Quotient.induction_on with
            | _ y =>
              simp only [bL, LinearMap.smul_apply, RingHom.id_apply, Submodule.liftQ_apply,
                LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, map_smul,
                ← Submodule.Quotient.mk_smul] }
        fun x hx ↦ by
          simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
          refine LinearMap.ext fun q ↦ ?_
          induction q using Submodule.Quotient.induction_on with
          | _ y =>
            simp only [bL, Submodule.liftQ_apply, LinearMap.coe_comp, Function.comp_apply,
              Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
            exact I.bracket_mem_left hx
    twist :=
      I.toSubmodule.liftQ (I.toSubmodule.mkQ.comp H.twist) fun x hx ↦ by
        simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact I.twist_mem hx
    bracket_self' q := by
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        change Submodule.Quotient.mk (H.bracket x x) = 0
        rw [H.bracket_self, Submodule.Quotient.mk_zero]
    hom_jacobi' q₁ q₂ q₃ := by
      induction q₁ using Submodule.Quotient.induction_on with
      | _ x =>
        induction q₂ using Submodule.Quotient.induction_on with
        | _ y =>
          induction q₃ using Submodule.Quotient.induction_on with
          | _ z =>
            change Submodule.Quotient.mk
              (H.bracket (H.twist x) (H.bracket y z) +
                H.bracket (H.twist y) (H.bracket z x) +
                H.bracket (H.twist z) (H.bracket x y)) = 0
            rw [H.hom_jacobi x y z, Submodule.Quotient.mk_zero] }

@[simp, grind =]
theorem quotient_twist_mk (x : L) :
    (quotient I).twist (Submodule.Quotient.mk x) = Submodule.Quotient.mk (H.twist x) := by
  rfl

@[simp, grind =]
theorem quotient_bracket_mk (x y : L) :
    (quotient I).bracket (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (H.bracket x y) := by
  rfl

instance quotient_isCentroidTwist [HomLie.IsCentroidTwist H] :
    HomLie.IsCentroidTwist (quotient I) where
  twist_bracket q₁ q₂ := by
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y =>
        simp only [quotient_bracket_mk, quotient_twist_mk, H.twist_bracket_left]

/-- Canonical quotient morphism `L → L ⧸ I`. -/
def mkQ : HomLie.Hom H (quotient I) where
  toLinearMap := I.toSubmodule.mkQ
  map_bracket' _ _ := rfl
  map_twist' _ := rfl

@[simp, grind =]
theorem mkQ_apply (x : L) : I.mkQ x = Submodule.Quotient.mk x := by
  rfl

theorem mkQ_surjective : Function.Surjective I.mkQ :=
  Submodule.mkQ_surjective I.toSubmodule

/-- Preimage of an ideal of `quotient I` along `I.mkQ`. -/
def comapMkQ (J : Ideal (quotient I)) : Ideal H where
  toSubmodule := J.toSubmodule.comap I.toSubmodule.mkQ
  twist_mem' {x} hx := by
    change Submodule.Quotient.mk (H.twist x) ∈ J
    rw [← quotient_twist_mk I x]
    exact J.twist_mem hx
  bracket_mem_left' {x y} hx := by
    change Submodule.Quotient.mk (H.bracket x y) ∈ J
    rw [← quotient_bracket_mk I x y]
    exact J.bracket_mem_left hx

@[simp]
theorem mem_comapMkQ {J : Ideal (quotient I)} {x : L} :
    x ∈ comapMkQ I J ↔ Submodule.Quotient.mk x ∈ J := by
  rfl

theorem le_comapMkQ (J : Ideal (quotient I)) : I ≤ comapMkQ I J := by
  intro x hx
  rw [mem_comapMkQ, (Submodule.Quotient.mk_eq_zero _).mpr hx]
  exact zero_mem J

theorem comapMkQ_eq_top_iff (J : Ideal (quotient I)) : comapMkQ I J = ⊤ ↔ J = ⊤ := by
  constructor
  · intro h
    ext q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      have hx : x ∈ comapMkQ I J := by rw [h]; trivial
      simpa [mem_comapMkQ] using hx
  · intro h
    ext x
    simp [mem_comapMkQ, h]

theorem comapMkQ_eq_self_iff (J : Ideal (quotient I)) : comapMkQ I J = I ↔ J = ⊥ := by
  constructor
  · intro h
    ext q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      have hx : x ∈ comapMkQ I J ↔ x ∈ I := by rw [h]
      simpa [mem_comapMkQ, Submodule.Quotient.mk_eq_zero] using hx
  · intro h
    ext x
    simp [mem_comapMkQ, h, Submodule.Quotient.mk_eq_zero]

end Quotient

end Ideal

/-! ### 2. Untwisted Jacobi Identity, Lie Structures, Center, and Derived Submodule -/

section JacobiCenterDerived

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Predicate asserting that the bracket of `H : HomLie.Algebra R L` satisfies the classical
untwisted Jacobi identity. -/
def IsLieJacobi (H : HomLie.Algebra R L) : Prop :=
  ∀ x y z : L,
    H.bracket x (H.bracket y z) + H.bracket y (H.bracket z x) +
      H.bracket z (H.bracket x y) = 0

theorem isLieJacobi_def (H : HomLie.Algebra R L) :
    IsLieJacobi H =
      (∀ x y z : L,
        H.bracket x (H.bracket y z) + H.bracket y (H.bracket z x) +
          H.bracket z (H.bracket x y) = 0) := by
  rfl

@[simp, grind =]
theorem isLieJacobi_iff {H : HomLie.Algebra R L} :
    IsLieJacobi H ↔
      ∀ x y z : L,
        H.bracket x (H.bracket y z) + H.bracket y (H.bracket z x) +
          H.bracket z (H.bracket x y) = 0 := by
  rfl

/-- Promote a Hom-Lie algebra satisfying `IsLieJacobi` to a `LieRing` structure. -/
@[expose, instance_reducible]
def toLieRing (H : HomLie.Algebra R L) (hJ : IsLieJacobi H) : LieRing L where
  bracket := fun x y ↦ H.bracket x y
  add_lie x y z := by simp [LinearMap.add_apply]
  lie_add x y z := map_add (H.bracket x) y z
  lie_self := H.bracket_self
  leibniz_lie x y z := by
    have hj := hJ x y z
    have hs1 : H.bracket z (H.bracket x y) = -H.bracket (H.bracket x y) z :=
      H.bracket_swap z (H.bracket x y)
    have hs2 : H.bracket y (H.bracket z x) = -H.bracket y (H.bracket x z) := by
      rw [H.bracket_swap z x, map_neg]
    rw [hs1, hs2] at hj
    exact eq_of_sub_eq_zero (by rw [← hj]; abel)

/-- Promote a Hom-Lie algebra satisfying `IsLieJacobi` to a `LieAlgebra R L`. -/
@[expose, instance_reducible]
def toLieAlgebra (H : HomLie.Algebra R L) (hJ : IsLieJacobi H) :
    @LieAlgebra R L _ (toLieRing H hJ) :=
  @LieAlgebra.mk R L _ (toLieRing H hJ) _ fun c x y ↦ map_smul (H.bracket x) c y

/-- Type wrapper equipping a Hom-Lie algebra `(H, hJ)` satisfying the untwisted Jacobi identity
with canonical `LieRing` and `LieAlgebra` instances without typeclass diamonds. -/
@[ext]
structure LieOfJacobi (H : HomLie.Algebra R L) (hJ : IsLieJacobi H) where
  /-- Underlying vector. -/
  val : L

namespace LieOfJacobi

section Instances

variable {H : HomLie.Algebra R L} {hJ : IsLieJacobi H}

instance instAddCommGroup : AddCommGroup (LieOfJacobi H hJ) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  neg a := ⟨-a.val⟩
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _

instance instModule : Module R (LieOfJacobi H hJ) where
  smul r a := ⟨r • a.val⟩
  one_smul a := by ext; exact one_smul _ _
  mul_smul r s a := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r a b := by ext; exact smul_add _ _ _
  add_smul r s a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

@[simp] theorem val_zero : (0 : LieOfJacobi H hJ).val = 0 := rfl
@[simp] theorem val_add (a b : LieOfJacobi H hJ) : (a + b).val = a.val + b.val := rfl
@[simp] theorem val_neg (a : LieOfJacobi H hJ) : (-a).val = -a.val := rfl
@[simp] theorem val_sub (a b : LieOfJacobi H hJ) : (a - b).val = a.val - b.val := by
  rw [sub_eq_add_neg, val_add, val_neg, sub_eq_add_neg]
@[simp] theorem val_smul (r : R) (a : LieOfJacobi H hJ) : (r • a).val = r • a.val := rfl

instance instBracket : Bracket (LieOfJacobi H hJ) (LieOfJacobi H hJ) :=
  ⟨fun a b ↦ ⟨H.bracket a.val b.val⟩⟩

@[simp]
theorem val_lie (a b : LieOfJacobi H hJ) :
    (⁅a, b⁆ : LieOfJacobi H hJ).val = H.bracket a.val b.val :=
  rfl

instance instLieRing : LieRing (LieOfJacobi H hJ) where
  add_lie a b c := by ext; simp [LinearMap.add_apply]
  lie_add a b c := by ext; simp [map_add]
  lie_self a := by ext; simp
  leibniz_lie a b c := by
    ext
    simp only [val_lie, val_add]
    have hj := hJ a.val b.val c.val
    have hs1 : H.bracket c.val (H.bracket a.val b.val) =
        -H.bracket (H.bracket a.val b.val) c.val := H.bracket_swap _ _
    have hs2 : H.bracket b.val (H.bracket c.val a.val) =
        -H.bracket b.val (H.bracket a.val c.val) := by
      rw [H.bracket_swap c.val a.val, map_neg]
    rw [hs1, hs2] at hj
    exact eq_of_sub_eq_zero (by rw [← hj]; abel)

instance instLieAlgebra : LieAlgebra R (LieOfJacobi H hJ) where
  lie_smul r a b := by ext; simp

/-- Canonical `R`-linear equivalence `LieOfJacobi H hJ ≃ₗ[R] L`. -/
def linearEquiv : LieOfJacobi H hJ ≃ₗ[R] L where
  toFun := LieOfJacobi.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem linearEquiv_apply (a : LieOfJacobi H hJ) : linearEquiv a = a.val := by
  rfl

@[simp]
theorem linearEquiv_symm_apply (x : L) : (linearEquiv (H := H) (hJ := hJ)).symm x = ⟨x⟩ := by
  rfl

end Instances

end LieOfJacobi

/-- When `H` has a centroid twist map and `ker H.twist ≤ I`, the quotient `L ⧸ I` satisfies
the classical Jacobi identity. -/
theorem Ideal.quotient_isLieJacobi {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H]
    {I : Ideal H} (hker : LinearMap.ker H.twist ≤ I.toSubmodule) :
    IsLieJacobi (Ideal.quotient I) := by
  intro q₁ q₂ q₃
  induction q₁ using Submodule.Quotient.induction_on with
  | _ x =>
    induction q₂ using Submodule.Quotient.induction_on with
    | _ y =>
      induction q₃ using Submodule.Quotient.induction_on with
      | _ z =>
        change Submodule.Quotient.mk
          (H.bracket x (H.bracket y z) + H.bracket y (H.bracket z x) +
            H.bracket z (H.bracket x y)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        apply hker
        rw [LinearMap.mem_ker, map_add, map_add, H.twist_bracket_left, H.twist_bracket_left,
          H.twist_bracket_left]
        exact H.hom_jacobi x y z

/-- The quotient `L ⧸ I` viewed as a Lie algebra via `LieOfJacobi` when `ker H.twist ≤ I`. -/
abbrev Ideal.QuotientLie {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H]
    (I : Ideal H) (hker : LinearMap.ker H.twist ≤ I.toSubmodule) :=
  LieOfJacobi (Ideal.quotient I) (Ideal.quotient_isLieJacobi hker)

/-- Canonical `R`-linear projection `L →ₗ[R] Ideal.QuotientLie I hker`. -/
def Ideal.quotientLieMk {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H]
    (I : Ideal H) (hker : LinearMap.ker H.twist ≤ I.toSubmodule) :
    L →ₗ[R] Ideal.QuotientLie I hker :=
  LieOfJacobi.linearEquiv.symm.toLinearMap.comp I.toSubmodule.mkQ

@[simp]
theorem Ideal.quotientLieMk_apply {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H]
    (I : Ideal H) (hker : LinearMap.ker H.twist ≤ I.toSubmodule) (x : L) :
    Ideal.quotientLieMk I hker x = ⟨Submodule.Quotient.mk x⟩ := by
  rfl

theorem Ideal.quotientLieMk_surjective {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H]
    (I : Ideal H) (hker : LinearMap.ker H.twist ≤ I.toSubmodule) :
    Function.Surjective (Ideal.quotientLieMk I hker) := by
  rintro ⟨q⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule q
  exact ⟨x, rfl⟩

theorem Ideal.quotientLieMk_eq_zero {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H]
    (I : Ideal H) (hker : LinearMap.ker H.twist ≤ I.toSubmodule) {x : L} :
    Ideal.quotientLieMk I hker x = 0 ↔ x ∈ I := by
  rw [Ideal.quotientLieMk_apply, LieOfJacobi.ext_iff, LieOfJacobi.val_zero,
    Submodule.Quotient.mk_eq_zero]
  rfl

theorem Ideal.quotientLieMk_bracket {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H]
    (I : Ideal H) (hker : LinearMap.ker H.twist ≤ I.toSubmodule) (x y : L) :
    ⁅Ideal.quotientLieMk I hker x, Ideal.quotientLieMk I hker y⁆ =
      Ideal.quotientLieMk I hker (H.bracket x y) := by
  ext
  simp

/-- Every `LieIdeal` of `Ideal.QuotientLie I hker` pulls back to a Hom-Lie ideal of `H` when
`range H.twist ≤ I` and `ker H.twist ≤ I`. -/
def Ideal.ofQuotientLieIdeal {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H]
    {I : Ideal H} (hker : LinearMap.ker H.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range H.twist ≤ I.toSubmodule)
    (J : LieIdeal R (Ideal.QuotientLie I hker)) :
    Ideal H where
  toSubmodule := J.toSubmodule.comap (Ideal.quotientLieMk I hker)
  twist_mem' {x} hx := by
    change Ideal.quotientLieMk I hker (H.twist x) ∈ J
    have hz : Ideal.quotientLieMk I hker (H.twist x) = 0 :=
      (Ideal.quotientLieMk_eq_zero I hker).mpr (hrange ⟨x, rfl⟩)
    rw [hz]
    exact J.zero_mem
  bracket_mem_left' {x y} hx := by
    change Ideal.quotientLieMk I hker (H.bracket x y) ∈ J
    rw [← Ideal.quotientLieMk_bracket I hker x y, ← lie_skew]
    exact neg_mem (J.lie_mem hx)

/-- If `I < ⊤` is maximal among Hom-Lie ideals of `H` containing `ker H.twist ⊔ range H.twist`,
then every `LieIdeal` of `Ideal.QuotientLie I hker` is `⊥` or `⊤`. -/
theorem Ideal.quotient_lieIdeal_eq_bot_or_top {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H]
    {I : Ideal H} (hker : LinearMap.ker H.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range H.twist ≤ I.toSubmodule)
    (hI_max : ∀ K : Ideal H, I ≤ K → K = I ∨ K = ⊤)
    (J : LieIdeal R (Ideal.QuotientLie I hker)) :
    J = ⊥ ∨ J = ⊤ := by
  let K : Ideal H := Ideal.ofQuotientLieIdeal hker hrange J
  have hIK : I ≤ K := fun x hx ↦ by
    change Ideal.quotientLieMk I hker x ∈ J
    rw [(Ideal.quotientLieMk_eq_zero I hker).mpr hx]
    exact J.zero_mem
  rcases hI_max K hIK with hKI | hKT
  · left
    ext q
    obtain ⟨x, rfl⟩ := Ideal.quotientLieMk_surjective I hker q
    have hx : x ∈ K ↔ x ∈ I := by rw [hKI]
    change Ideal.quotientLieMk I hker x ∈ J ↔ Ideal.quotientLieMk I hker x = 0
    rw [Ideal.quotientLieMk_eq_zero I hker]
    exact hx
  · right
    ext q
    obtain ⟨x, rfl⟩ := Ideal.quotientLieMk_surjective I hker q
    have hx : x ∈ K := by rw [hKT]; trivial
    exact ⟨fun _ ↦ trivial, fun _ ↦ hx⟩

/-- The center submodule `{x | ∀ y, H.bracket x y = 0}` of a Hom-Lie algebra `H`. -/
def centerSubmodule (H : HomLie.Algebra R L) : Submodule R L where
  carrier := {x : L | ∀ y : L, H.bracket x y = 0}
  zero_mem' y := by simp
  add_mem' hx hy z := by simp [LinearMap.add_apply, hx z, hy z]
  smul_mem' r _ hx z := by simp [LinearMap.smul_apply, hx z]

@[simp, grind =]
theorem mem_centerSubmodule {H : HomLie.Algebra R L} {x : L} :
    x ∈ centerSubmodule H ↔ ∀ y : L, H.bracket x y = 0 :=
  Iff.rfl

/-- When `H.twist` is in the centroid, the center is a Hom-Lie ideal. -/
def centerIdeal (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] : Ideal H where
  toSubmodule := centerSubmodule H
  twist_mem' {x} hx y := by
    change H.bracket (H.twist x) y = 0
    rw [← H.twist_bracket_left, hx y, map_zero]
  bracket_mem_left' {x y} hx z := by
    change H.bracket (H.bracket x y) z = 0
    rw [hx y, map_zero, LinearMap.zero_apply]

@[simp]
theorem centerIdeal_toSubmodule (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] :
    (centerIdeal H).toSubmodule = centerSubmodule H := by
  rfl

@[simp]
theorem mem_centerIdeal {H : HomLie.Algebra R L} [HomLie.IsCentroidTwist H] {x : L} :
    x ∈ centerIdeal H ↔ ∀ y : L, H.bracket x y = 0 := by
  rw [← Ideal.mem_toSubmodule, centerIdeal_toSubmodule, mem_centerSubmodule]

/-- The derived submodule `[H, H]` spanned by all brackets `H.bracket x y`. -/
def derivedSubmodule (H : HomLie.Algebra R L) : Submodule R L :=
  Submodule.span R {w : L | ∃ x y : L, H.bracket x y = w}

theorem derivedSubmodule_def (H : HomLie.Algebra R L) :
    derivedSubmodule H = Submodule.span R {w : L | ∃ x y : L, H.bracket x y = w} := by
  rfl

theorem bracket_mem_derivedSubmodule (H : HomLie.Algebra R L) (x y : L) :
    H.bracket x y ∈ derivedSubmodule H :=
  Submodule.subset_span ⟨x, y, rfl⟩

theorem derivedSubmodule_le_iff {H : HomLie.Algebra R L} {W : Submodule R L} :
    derivedSubmodule H ≤ W ↔ ∀ x y : L, H.bracket x y ∈ W := by
  rw [derivedSubmodule_def, Submodule.span_le]
  exact ⟨fun h x y ↦ h ⟨x, y, rfl⟩, fun h _ ⟨x, y, hw⟩ ↦ hw ▸ h x y⟩

/-- In a quadratic Hom-Lie algebra `Q`,
`(derivedSubmodule Q.toAlgebra)⊥ = centerSubmodule Q.toAlgebra`. -/
theorem orthogonal_derivedSubmodule_eq_center (Q : HomLie.QuadraticAlgebra R L) :
    Q.metric.orthogonal (derivedSubmodule Q.toAlgebra) = centerSubmodule Q.toAlgebra := by
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_centerSubmodule]
  constructor
  · intro hx y
    apply Q.metric_nondegenerate.1
    intro z
    rw [Q.metric_invariant, Q.metric_symm]
    exact hx (Q.bracket y z) (bracket_mem_derivedSubmodule Q.toAlgebra y z)
  · intro hx w hw
    rw [derivedSubmodule_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨y, z, rfl⟩ := h
      rw [Q.metric_invariant, Q.bracket_swap z x, map_neg, hx z, map_zero, neg_zero]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul r _ _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- For a finite-dimensional quadratic Hom-Lie algebra over a field, `[g, g] = g` if and only
if `center g = ⊥`. -/
theorem derivedSubmodule_eq_top_iff_center_eq_bot {K : Type*} [Field K] [Module K L]
    [FiniteDimensional K L] (Q : HomLie.QuadraticAlgebra K L) :
    derivedSubmodule Q.toAlgebra = ⊤ ↔ centerSubmodule Q.toAlgebra = ⊥ := by
  constructor
  · intro h
    rw [← orthogonal_derivedSubmodule_eq_center Q, h,
      LinearMap.BilinForm.orthogonal_top_eq_bot Q.metric_nondegenerate]
  · intro h
    have h1 : Q.metric.orthogonal (centerSubmodule Q.toAlgebra) =
        derivedSubmodule Q.toAlgebra := by
      rw [← orthogonal_derivedSubmodule_eq_center Q,
        LinearMap.BilinForm.orthogonal_orthogonal Q.metric_nondegenerate Q.metric_isRefl]
    rw [← h1, h, LinearMap.BilinForm.orthogonal_bot]

end JacobiCenterDerived

/-! ### 3. Decomposability, Derivations, `o(B)`, Isometric Equivalences, and `[·, ·]_Lie` -/

section DecompAndMaps

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A quadratic Hom-Lie algebra `Q` is *decomposable* if there exists a proper nonzero ideal `I`
such that `g = I ⊕ I⊥`. -/
def IsDecomposable (Q : HomLie.QuadraticAlgebra R L) : Prop :=
  ∃ I : Ideal Q.toAlgebra, I ≠ ⊥ ∧ I ≠ ⊤ ∧
    IsCompl I.toSubmodule (Q.metric.orthogonal I.toSubmodule)

theorem isDecomposable_def (Q : HomLie.QuadraticAlgebra R L) :
    IsDecomposable Q =
      (∃ I : Ideal Q.toAlgebra, I ≠ ⊥ ∧ I ≠ ⊤ ∧
        IsCompl I.toSubmodule (Q.metric.orthogonal I.toSubmodule)) := by
  rfl

/-- A quadratic Hom-Lie algebra `Q` is *indecomposable* if it is not decomposable. -/
def IsIndecomposable (Q : HomLie.QuadraticAlgebra R L) : Prop :=
  ¬ IsDecomposable Q

theorem isIndecomposable_def (Q : HomLie.QuadraticAlgebra R L) :
    IsIndecomposable Q = ¬ IsDecomposable Q := by
  rfl

/-- In a finite-dimensional indecomposable quadratic Hom-Lie algebra over a field, any maximal
proper nonzero ideal `I` satisfies `I⊥ ≤ I`. -/
theorem orthogonal_le_of_maximal_of_isIndecomposable {K : Type*} [Field K] [Module K L]
    [FiniteDimensional K L] {Q : HomLie.QuadraticAlgebra K L} (hIndec : IsIndecomposable Q)
    {I : Ideal Q.toAlgebra} (hI_ne_bot : I ≠ ⊥) (hI_ne_top : I ≠ ⊤)
    (hI_max : ∀ J : Ideal Q.toAlgebra, I ≤ J → J = I ∨ J = ⊤) :
    Ideal.orthogonal Q I ≤ I := by
  have horth_min : ∀ J : Ideal Q.toAlgebra, J ≤ Ideal.orthogonal Q I →
      J = ⊥ ∨ J = Ideal.orthogonal Q I := by
    intro J hJ
    have hle : I ≤ Ideal.orthogonal Q J := by
      calc I ≤ Ideal.orthogonal Q (Ideal.orthogonal Q I) := Ideal.le_orthogonal_orthogonal Q I
        _ ≤ Ideal.orthogonal Q J := Ideal.orthogonal_antimono hJ
    rcases hI_max (Ideal.orthogonal Q J) hle with heq | htop
    · right
      apply Ideal.toSubmodule_injective
      rw [← LinearMap.BilinForm.orthogonal_orthogonal Q.metric_nondegenerate Q.metric_isRefl
        J.toSubmodule, ← Ideal.orthogonal_toSubmodule, heq]
      rfl
    · left
      apply Ideal.toSubmodule_injective
      have hperp : Ideal.orthogonal Q (Ideal.orthogonal Q J) = ⊥ := by
        rw [htop, Ideal.orthogonal_top]
      exact le_antisymm (le_trans (Ideal.le_orthogonal_orthogonal Q J) hperp.le) bot_le
  rcases horth_min (I ⊓ Ideal.orthogonal Q I) inf_le_right with hdisj | hsub
  · exfalso
    apply hIndec
    refine ⟨I, hI_ne_bot, hI_ne_top, ?_⟩
    rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint Q.metric_isRefl, disjoint_iff]
    exact congrArg Ideal.toSubmodule hdisj
  · exact le_trans (by rw [← hsub]; exact inf_le_left) le_rfl

/-- Derivations `Der(H)` of a Hom-Lie algebra `H`, as a submodule of `Module.End R L`. -/
def derSubmodule (H : HomLie.Algebra R L) : Submodule R (Module.End R L) where
  carrier := {D : Module.End R L |
    ∀ x y : L, D (H.bracket x y) = H.bracket (D x) y + H.bracket x (D y)}
  zero_mem' x y := by simp
  add_mem' hD₁ hD₂ x y := by
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply, map_add] at hD₁ hD₂ ⊢
    rw [hD₁ x y, hD₂ x y]
    abel
  smul_mem' r D hD x y := by
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply, map_smul] at hD ⊢
    rw [hD x y, smul_add]

@[simp, grind =]
theorem mem_derSubmodule {H : HomLie.Algebra R L} {D : Module.End R L} :
    D ∈ derSubmodule H ↔
      ∀ x y : L, D (H.bracket x y) = H.bracket (D x) y + H.bracket x (D y) :=
  Iff.rfl

/-- Skew-symmetric endomorphisms `o(B)` with respect to a bilinear form `B`. -/
def skewEndSubmodule (B : LinearMap.BilinForm R L) : Submodule R (Module.End R L) where
  carrier := {f : Module.End R L | ∀ x y : L, B (f x) y = -B x (f y)}
  zero_mem' x y := by simp
  add_mem' hf₁ hf₂ x y := by
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply, map_add] at hf₁ hf₂ ⊢
    rw [hf₁ x y, hf₂ x y]
    ring
  smul_mem' r f hf x y := by
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply, map_smul, smul_eq_mul] at hf ⊢
    rw [hf x y]
    ring

@[simp, grind =]
theorem mem_skewEndSubmodule {B : LinearMap.BilinForm R L} {f : Module.End R L} :
    f ∈ skewEndSubmodule B ↔ ∀ x y : L, B (f x) y = -B x (f y) :=
  Iff.rfl

/-- An isometric equivalence of quadratic Hom-Lie algebras `Q₁ ≃ Q₂`. -/
structure IsometricEquiv {L₁ L₂ : Type*} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂]
    (Q₁ : HomLie.QuadraticAlgebra R L₁) (Q₂ : HomLie.QuadraticAlgebra R L₂)
    extends HomLie.Equiv Q₁.toAlgebra Q₂.toAlgebra where
  /-- Preservation of the invariant metric. -/
  map_metric' : ∀ x y : L₁, Q₂.metric (toEquiv x) (toEquiv y) = Q₁.metric x y

namespace IsometricEquiv

variable {L₁ L₂ L₃ : Type*} [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂] [AddCommGroup L₃] [Module R L₃]
  {Q₁ : HomLie.QuadraticAlgebra R L₁} {Q₂ : HomLie.QuadraticAlgebra R L₂}
  {Q₃ : HomLie.QuadraticAlgebra R L₃}

instance instEquivLike : EquivLike (IsometricEquiv Q₁ Q₂) L₁ L₂ where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.symm_apply_apply
  right_inv e := e.toEquiv.apply_symm_apply
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    congr
    exact DFunLike.coe_injective h

instance instLinearEquivClass : LinearEquivClass (IsometricEquiv Q₁ Q₂) R L₁ L₂ where
  map_add e := e.toEquiv.toLinearEquiv.map_add'
  map_smulₛₗ e := e.toEquiv.toLinearEquiv.map_smul'

@[ext]
theorem ext {e₁ e₂ : IsometricEquiv Q₁ Q₂} (h : ∀ x : L₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem toEquiv_apply (e : IsometricEquiv Q₁ Q₂) (x : L₁) : e.toEquiv x = e x := by
  rfl

@[simp, grind =]
theorem map_bracket (e : IsometricEquiv Q₁ Q₂) (x y : L₁) :
    e (Q₁.bracket x y) = Q₂.bracket (e x) (e y) :=
  e.toEquiv.map_bracket x y

@[simp, grind =]
theorem map_twist (e : IsometricEquiv Q₁ Q₂) (x : L₁) :
    e (Q₁.twist x) = Q₂.twist (e x) :=
  e.toEquiv.map_twist x

@[simp, grind =]
theorem map_metric (e : IsometricEquiv Q₁ Q₂) (x y : L₁) :
    Q₂.metric (e x) (e y) = Q₁.metric x y :=
  e.map_metric' x y

/-- Identity isometric equivalence on `Q`. -/
def refl (Q : HomLie.QuadraticAlgebra R L₁) : IsometricEquiv Q Q where
  toEquiv := HomLie.Equiv.refl Q.toAlgebra
  map_metric' _ _ := by simp

@[simp]
theorem refl_apply (Q : HomLie.QuadraticAlgebra R L₁) (x : L₁) : refl Q x = x := by
  change (HomLie.Equiv.refl Q.toAlgebra) x = x
  simp

/-- Inverse isometric equivalence. -/
def symm (e : IsometricEquiv Q₁ Q₂) : IsometricEquiv Q₂ Q₁ where
  toEquiv := e.toEquiv.symm
  map_metric' x y := by
    change Q₁.metric (e.toEquiv.symm x) (e.toEquiv.symm y) = Q₂.metric x y
    rw [← e.map_metric' (e.toEquiv.symm x) (e.toEquiv.symm y),
      e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]

/-- Composition of isometric equivalences. -/
def trans (e₁ : IsometricEquiv Q₁ Q₂) (e₂ : IsometricEquiv Q₂ Q₃) : IsometricEquiv Q₁ Q₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_metric' x y := by
    rw [HomLie.Equiv.trans_apply, HomLie.Equiv.trans_apply, e₂.map_metric', e₁.map_metric']

/-- View an `IsometricEquiv` as a `BilinForm.IsometryEquiv`. -/
def toIsometryEquiv (e : IsometricEquiv Q₁ Q₂) : Q₁.metric.IsometryEquiv Q₂.metric where
  toLinearEquiv := e.toEquiv.toLinearEquiv
  map_app' x y := e.map_metric x y

end IsometricEquiv

/-- The induced Lie bracket `[x, y]_Lie = T([x, y])` of [Central, Prop. 1.1] for a Hom-Lie
algebra with twist map in the centroid. -/
def centroidLieBracket (H : HomLie.Algebra R L) : L →ₗ[R] L →ₗ[R] L where
  toFun x := H.twist.comp (H.bracket x)
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [LinearMap.add_apply]
  map_smul' r x := LinearMap.ext fun y ↦ by simp [LinearMap.smul_apply]

@[simp, grind =]
theorem centroidLieBracket_apply (H : HomLie.Algebra R L) (x y : L) :
    centroidLieBracket H x y = H.twist (H.bracket x y) := by
  rfl

/-- [Central, Prop. 1.1]: `(L, [·, ·]_Lie)` is a Lie ring when `T` lies in the centroid. -/
@[expose, instance_reducible]
def centroidLieRing (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] : LieRing L where
  bracket := fun x y ↦ H.twist (H.bracket x y)
  add_lie x y z := by simp [LinearMap.add_apply]
  lie_add x y z := by simp [map_add]
  lie_self x := by simp
  leibniz_lie x y z := by
    have hcyc : H.twist (H.bracket x (H.twist (H.bracket y z))) +
        H.twist (H.bracket y (H.twist (H.bracket z x))) +
        H.twist (H.bracket z (H.twist (H.bracket x y))) = 0 := by
      rw [← H.bracket_twist_left_eq_right x (H.bracket y z),
        ← H.bracket_twist_left_eq_right y (H.bracket z x),
        ← H.bracket_twist_left_eq_right z (H.bracket x y),
        ← map_add, ← map_add, H.hom_jacobi x y z, map_zero]
    have hswap₁ : H.twist (H.bracket (H.twist (H.bracket x y)) z) =
        -H.twist (H.bracket z (H.twist (H.bracket x y))) := by
      rw [H.bracket_swap (H.twist (H.bracket x y)) z, map_neg]
    have hswap₂ : H.twist (H.bracket y (H.twist (H.bracket x z))) =
        -H.twist (H.bracket y (H.twist (H.bracket z x))) := by
      rw [H.bracket_swap x z, map_neg, map_neg, map_neg]
    have hadd : H.twist (H.bracket x (H.twist (H.bracket y z))) +
        H.twist (H.bracket y (H.twist (H.bracket z x))) =
        -H.twist (H.bracket z (H.twist (H.bracket x y))) :=
      eq_neg_of_add_eq_zero_left hcyc
    rw [hswap₁, hswap₂, ← hadd]
    abel

/-- [Central, Prop. 1.1]: `(L, [·, ·]_Lie)` is an `R`-Lie algebra when `T` lies in the
centroid. -/
@[expose, instance_reducible]
def centroidLieAlgebra (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H] :
    @LieAlgebra R L _ (centroidLieRing H) :=
  @LieAlgebra.mk R L _ (centroidLieRing H) _ fun c x y ↦ by
    change H.twist (H.bracket x (c • y)) = c • H.twist (H.bracket x y)
    rw [map_smul, map_smul]

/-- [Central, Prop. 1.1]: if `(L, [·, ·], T, B)` is a quadratic Hom-Lie algebra with `T` in the
centroid, then `B` is invariant under `[·, ·]_Lie = T([·, ·])`, making `(L, [·, ·]_Lie, B)` a
quadratic Lie algebra. -/
theorem centroidLie_isQuadraticLie (Q : HomLie.QuadraticAlgebra R L)
    [HomLie.IsCentroidTwist Q.toAlgebra] :
    @LinearMap.BilinForm.IsQuadraticLie R L _ (centroidLieRing Q.toAlgebra)
      (centroidLieAlgebra Q.toAlgebra) Q.metric := by
  let _ := centroidLieRing Q.toAlgebra
  let _ := centroidLieAlgebra Q.toAlgebra
  refine LinearMap.BilinForm.IsQuadraticLie.of_apply_lie_eq Q.metric_isSymm
    Q.metric_nondegenerate fun x y z ↦ ?_
  change Q.metric (Q.twist (Q.bracket x y)) z = Q.metric x (Q.twist (Q.bracket y z))
  rw [Q.twist_isSelfAdjoint, Q.metric_invariant, ← Q.twist_bracket_right]

/-- [Central, Prop. 1.3 (first part)]: for any `a : L`, `x ↦ [a, x]` is a derivation of the
induced Lie algebra `(L, [·, ·]_Lie)`. -/
theorem ad_isDerivation_centroidLie (H : HomLie.Algebra R L) [HomLie.IsCentroidTwist H]
    (a x y : L) :
    H.bracket a (H.twist (H.bracket x y)) =
      H.twist (H.bracket (H.bracket a x) y) + H.twist (H.bracket x (H.bracket a y)) := by
  have h1 : H.bracket a (H.twist (H.bracket x y)) = H.bracket (H.twist a) (H.bracket x y) := by
    rw [← H.bracket_twist_left_eq_right]
  have h2 : H.bracket (H.twist x) (H.bracket y a) = -H.twist (H.bracket x (H.bracket a y)) := by
    rw [H.bracket_swap y a, map_neg, ← H.twist_bracket_left]
  have h3 : H.bracket (H.twist y) (H.bracket a x) = -H.twist (H.bracket (H.bracket a x) y) := by
    rw [H.bracket_swap (H.twist y) (H.bracket a x), ← H.twist_bracket_right]
  have hj := H.hom_jacobi a x y
  rw [h2, h3] at hj
  rw [h1]
  exact eq_of_sub_eq_zero (by rw [← hj]; abel)

end DecompAndMaps

end Papers.arxiv_2409_04546
