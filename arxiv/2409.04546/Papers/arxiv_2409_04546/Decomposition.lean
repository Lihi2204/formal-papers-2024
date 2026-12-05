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

public import Papers.arxiv_2409_04546.Section1

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Section 2 Decomposition Maps, Quotients, and Coadjoint Dualization

Formalizes `HomLieDerivation`, the Section 2 decomposition maps on `L = S ⊕ Hsub ⊕ I⊥`,
the induced quotient Lie algebra structure `SLie` on `S`, and the metric dualization `xiEquiv`
(Lemma 2.1) together with `muXi`, `tauXi`, and `gammaXi` from
`main.tex` (`arXiv:2409.04546`, lines 413–502).

## Main declarations

- `Papers.arxiv_2409_04546.HomLieDerivation`: Lie algebra of derivations of a Hom-Lie algebra.
- `Papers.arxiv_2409_04546.Decomp.sBracket`, `lambdaMap`, `muMap`, `rhoMap`, `tauMap`,
  `sigmaMap`, `hBracket`, `gammaMap`: bracket decomposition maps on `S ⊕ Hsub ⊕ I⊥`.
- `Papers.arxiv_2409_04546.Decomp.SLie`, `sQuotientLieEquiv`: induced Lie algebra on `S`
  isomorphic to `g / I`.
- `Papers.arxiv_2409_04546.Decomp.xiEquiv`, `sigmaLieHom`, `metric_decomp`:
  Lemma 2.1 and the metric decomposition (7).
- `Papers.arxiv_2409_04546.Decomp.muXi_cyclic`, `tauXi_apply`, `gammaXi_apply`:
  equations (8), (9), and (10).

## Source correspondence

- `main.tex:413-502` (§2, equation (6), Lemma 2.1, equations (7), (8), (9), and (10)).
-/

public section

namespace Papers.arxiv_2409_04546

open scoped LinearMap

/-! ### 1. Derivations of a Hom-Lie Algebra -/

/-- A derivation of a Hom-Lie algebra `H` is an `R`-linear endomorphism satisfying
`D([x, y]) = [D(x), y] + [x, D(y)]`. -/
structure HomLieDerivation {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (H : HomLie.Algebra R L) extends L →ₗ[R] L where
  /-- Leibniz identity for `H.bracket`. -/
  leibniz' : ∀ x y : L,
    toLinearMap (H.bracket x y) = H.bracket (toLinearMap x) y + H.bracket x (toLinearMap y)

namespace HomLieDerivation
section Basic
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {H : HomLie.Algebra R L}

instance instFunLike : FunLike (HomLieDerivation H) L L where
  coe D := D.toLinearMap
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr; exact DFunLike.coe_injective h
instance instLinearMapClass : LinearMapClass (HomLieDerivation H) R L L where
  map_add D := D.toLinearMap.map_add'; map_smulₛₗ D := D.toLinearMap.map_smul'
@[ext] theorem ext {D₁ D₂ : HomLieDerivation H} (h : ∀ x : L, D₁ x = D₂ x) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h
@[simp] theorem toLinearMap_apply (D : HomLieDerivation H) (x : L) : D.toLinearMap x = D x := rfl
theorem map_bracket (D : HomLieDerivation H) (x y : L) :
    D (H.bracket x y) = H.bracket (D x) y + H.bracket x (D y) := D.leibniz' x y

instance instAddCommGroup : AddCommGroup (HomLieDerivation H) where
  zero := ⟨0, fun _ _ ↦ by simp⟩
  add D₁ D₂ := ⟨D₁.1 + D₂.1, fun _ _ ↦ by
    simp only [LinearMap.add_apply, map_add, D₁.leibniz', D₂.leibniz']; exact add_add_add_comm ..⟩
  neg D := ⟨-D.1, fun _ _ ↦ by simp only [LinearMap.neg_apply, map_neg, D.leibniz', neg_add]⟩
  sub D₁ D₂ := ⟨D₁.1 - D₂.1, fun _ _ ↦ by
    simp only [LinearMap.sub_apply, map_sub, D₁.leibniz', D₂.leibniz']; rw [sub_add_sub_comm]⟩
  nsmul n D := ⟨n • D.1, fun _ _ ↦ by
    simp only [LinearMap.smul_apply, map_nsmul, D.leibniz', smul_add]⟩
  zsmul n D := ⟨n • D.1, fun _ _ ↦ by
    simp only [LinearMap.smul_apply, map_zsmul, D.leibniz', smul_add]⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _; zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _; nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _; zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n D := ext fun _ ↦ SubNegMonoid.zsmul_succ' n (D _)
  zsmul_neg' n D := ext fun _ ↦ SubNegMonoid.zsmul_neg' n (D _)
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _; add_comm _ _ := ext fun _ ↦ add_comm _ _

instance instModule : Module R (HomLieDerivation H) where
  smul c D := ⟨c • D.1, fun _ _ ↦ by
    simp only [LinearMap.smul_apply, map_smul, D.leibniz', smul_add]⟩
  one_smul _ := ext fun _ ↦ one_smul R _; mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _; smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _; zero_smul _ := ext fun _ ↦ zero_smul R _

@[simp] theorem zero_apply (x : L) : (0 : HomLieDerivation H) x = 0 := rfl
@[simp] theorem add_apply (D₁ D₂ : HomLieDerivation H) (x : L) : (D₁ + D₂) x = D₁ x + D₂ x := rfl
@[simp] theorem neg_apply (D : HomLieDerivation H) (x : L) : (-D) x = -D x := rfl
@[simp] theorem sub_apply (D₁ D₂ : HomLieDerivation H) (x : L) : (D₁ - D₂) x = D₁ x - D₂ x := rfl
@[simp] theorem smul_apply (c : R) (D : HomLieDerivation H) (x : L) : (c • D) x = c • D x := rfl

instance instBracket : Bracket (HomLieDerivation H) (HomLieDerivation H) where
  bracket D₁ D₂ := ⟨D₁.1.comp D₂.1 - D₂.1.comp D₁.1, fun _ _ ↦ by
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply, toLinearMap_apply,
      map_bracket, map_add, map_sub]; abel⟩
@[simp] theorem lie_apply (D₁ D₂ : HomLieDerivation H) (x : L) :
    ⁅D₁, D₂⁆ x = D₁ (D₂ x) - D₂ (D₁ x) := rfl

instance instLieRing : LieRing (HomLieDerivation H) where
  add_lie _ _ _ := by ext; simp only [lie_apply, add_apply, map_add]; abel
  lie_add _ _ _ := by ext; simp only [lie_apply, add_apply, map_add]; abel
  lie_self _ := by ext; simp only [lie_apply, zero_apply, sub_self]
  leibniz_lie _ _ _ := by ext; simp only [lie_apply, add_apply, map_sub]; abel
instance instLieAlgebra : LieAlgebra R (HomLieDerivation H) where
  lie_smul _ _ _ := by ext; simp only [lie_apply, smul_apply, map_smul, smul_sub]

/-- Linear equivalence between `HomLieDerivation H` and `↥(derSubmodule H)`. -/
def equivDerSubmodule : HomLieDerivation H ≃ₗ[R] ↥(derSubmodule H) where
  toFun D := ⟨D.1, mem_derSubmodule.mpr fun x y ↦ D.map_bracket x y⟩
  invFun D := ⟨D.1, fun x y ↦ mem_derSubmodule.mp D.2 x y⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := Subtype.ext rfl; map_smul' _ _ := Subtype.ext rfl
@[simp] theorem equivDerSubmodule_apply (D : HomLieDerivation H) :
    (equivDerSubmodule D : Module.End R L) = D.toLinearMap := by rfl

end Basic
end HomLieDerivation

/-! ### 2. Section 2 Decomposition Maps and Metric Dualizations -/

namespace Decomp
section
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable {Q : HomLie.QuadraticAlgebra K L} {I : Ideal Q.toAlgebra} {Hsub S : Submodule K L}

theorem isCompl_S_I [FiniteDimensional K L]
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (hS_le : S ≤ Q.metric.orthogonal Hsub)
    (hS_disj : Disjoint S (Ideal.orthogonal Q I).toSubmodule)
    (hS_sup : S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub) :
    IsCompl S I.toSubmodule :=
  isCompl_of_orth_compl (le_sup_left.trans hH_sup.le) hH_disj hH_sup hS_le hS_disj hS_sup

/-- Projection `L →ₗ[K] ↥S` along `I`. -/
noncomputable def projS (hS_comp : IsCompl S I.toSubmodule) : L →ₗ[K] ↥S :=
  S.projectionOnto I.toSubmodule hS_comp
/-- Projection `L →ₗ[K] ↥I.toSubmodule` along `S`. -/
noncomputable def projI (hS_comp : IsCompl S I.toSubmodule) : L →ₗ[K] ↥I.toSubmodule :=
  I.toSubmodule.projectionOnto S hS_comp.symm
@[simp] theorem projS_add_projI (hS_comp : IsCompl S I.toSubmodule) (z : L) :
    (projS hS_comp z : L) + (projI hS_comp z : L) = z :=
  Submodule.projection_add_projection_eq_self hS_comp z
@[simp] theorem projS_apply_left (hS_comp : IsCompl S I.toSubmodule) (x : ↥S) :
    projS hS_comp x.1 = x := Submodule.projectionOnto_apply_left hS_comp x
@[simp] theorem projS_apply_right (hS_comp : IsCompl S I.toSubmodule) (u : ↥I.toSubmodule) :
    projS hS_comp u.1 = 0 := Submodule.projectionOnto_apply_right hS_comp u
@[simp] theorem projI_apply_left (hS_comp : IsCompl S I.toSubmodule) (u : ↥I.toSubmodule) :
    projI hS_comp u.1 = u := Submodule.projectionOnto_apply_left hS_comp.symm u
@[simp] theorem projI_apply_right (hS_comp : IsCompl S I.toSubmodule) (x : ↥S) :
    projI hS_comp x.1 = 0 := Submodule.projectionOnto_apply_right hS_comp.symm x

private lemma isCompl_hsubInI_orthInI
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule) :
    IsCompl (Hsub.comap I.toSubmodule.subtype)
      ((Ideal.orthogonal Q I).toSubmodule.comap I.toSubmodule.subtype) := by
  refine ⟨disjoint_iff_inf_le.mpr fun _ ⟨huH, huO⟩ ↦
    Subtype.ext ((Submodule.mem_bot K).mp (hH_disj.le_bot ⟨huH, huO⟩)),
    codisjoint_iff_le_sup.mpr (top_le_iff.mpr (eq_top_iff.mpr fun u _ ↦ ?_))⟩
  obtain ⟨h, hh, z, hz, hhz⟩ := Submodule.mem_sup.mp
    (show u.1 ∈ Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule by rw [hH_sup]; exact u.2)
  exact Submodule.mem_sup.mpr ⟨⟨h, (le_sup_left.trans hH_sup.le) hh⟩, hh,
    ⟨z, (le_sup_right.trans hH_sup.le) hz⟩, hz, Subtype.ext hhz⟩

private noncomputable def projInI {Isub A B : Submodule K L}
    (hAB : IsCompl (A.comap Isub.subtype) (B.comap Isub.subtype)) : ↥Isub →ₗ[K] ↥A :=
  let p := (A.comap Isub.subtype).projectionOnto (B.comap Isub.subtype) hAB
  { toFun := fun u ↦ ⟨(p u).1.1, (p u).2⟩
    map_add' := fun u v ↦ Subtype.ext (congrArg (fun a ↦ (a.1 : L)) (map_add p u v))
    map_smul' := fun c u ↦ Subtype.ext (congrArg (fun a ↦ (a.1 : L)) (map_smul p c u)) }

variable (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
variable (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)

/-- Projection `↥I.toSubmodule →ₗ[K] ↥Hsub` along `I⊥`. -/
noncomputable def projH : ↥I.toSubmodule →ₗ[K] ↥Hsub :=
  projInI (isCompl_hsubInI_orthInI hH_disj hH_sup)
/-- Projection `↥I.toSubmodule →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule` along `Hsub`. -/
noncomputable def projOrth : ↥I.toSubmodule →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule :=
  projInI (isCompl_hsubInI_orthInI hH_disj hH_sup).symm
@[simp] theorem projH_add_projOrth (u : ↥I.toSubmodule) :
    (projH hH_disj hH_sup u : L) + (projOrth hH_disj hH_sup u : L) = u.1 :=
  congrArg Subtype.val
    (Submodule.projection_add_projection_eq_self (isCompl_hsubInI_orthInI hH_disj hH_sup) u)

theorem eq_of_hsub_add_orth (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    {h₁ h₂ : ↥Hsub} {α₁ α₂ : ↥(Ideal.orthogonal Q I).toSubmodule}
    (heq : h₁.1 + α₁.1 = h₂.1 + α₂.1) : h₁ = h₂ ∧ α₁ = α₂ := by
  have hsub : h₁.1 - h₂.1 = α₂.1 - α₁.1 :=
    eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, heq, add_sub_cancel_left])
  have hh : h₁ = h₂ := Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot K).mp
    (hH_disj.le_bot ⟨sub_mem h₁.2 h₂.2, hsub ▸ sub_mem α₂.2 α₁.2⟩)))
  subst hh; exact ⟨rfl, Subtype.ext (add_left_cancel heq)⟩

theorem decomp_unique (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (hS_comp : IsCompl S I.toSubmodule)
    {x₁ x₂ : ↥S} {u₁ u₂ : ↥Hsub} {α₁ α₂ : ↥(Ideal.orthogonal Q I).toSubmodule}
    (heq : x₁.1 + u₁.1 + α₁.1 = x₂.1 + u₂.1 + α₂.1) : x₁ = x₂ ∧ u₁ = u₂ ∧ α₁ = α₂ := by
  have hsub1 : x₁.1 - x₂.1 = (u₂.1 - u₁.1) + (α₂.1 - α₁.1) := sub_eq_iff_eq_add.mpr (by
    rw [show u₂.1 - u₁.1 + (α₂.1 - α₁.1) + x₂.1 =
      x₂.1 + u₂.1 + α₂.1 - (u₁.1 + α₁.1) from by abel, ← heq]; abel)
  have hx : x₁ = x₂ := Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot K).mp
    (hS_comp.disjoint.le_bot ⟨sub_mem x₁.2 x₂.2, hsub1 ▸ add_mem (sub_mem
      ((le_sup_left.trans hH_sup.le) u₂.2) ((le_sup_left.trans hH_sup.le) u₁.2))
      (sub_mem ((le_sup_right.trans hH_sup.le) α₂.2) ((le_sup_right.trans hH_sup.le) α₁.2))⟩)))
  subst hx; rw [add_assoc, add_assoc] at heq
  exact ⟨rfl, eq_of_hsub_add_orth hH_disj (add_left_cancel heq)⟩

theorem projH_eq_and_projOrth_eq
    {u : ↥I.toSubmodule} {h : ↥Hsub} {α : ↥(Ideal.orthogonal Q I).toSubmodule}
    (heq : h.1 + α.1 = u.1) : projH hH_disj hH_sup u = h ∧ projOrth hH_disj hH_sup u = α :=
  eq_of_hsub_add_orth hH_disj ((projH_add_projOrth hH_disj hH_sup u).trans heq.symm)
@[simp] theorem projH_of_mem_H (u : ↥Hsub) :
    projH hH_disj hH_sup ⟨u.1, (le_sup_left.trans hH_sup.le) u.2⟩ = u :=
  (projH_eq_and_projOrth_eq hH_disj hH_sup (α := 0) (add_zero u.1)).1
@[simp] theorem projOrth_of_mem_H (u : ↥Hsub) :
    projOrth hH_disj hH_sup ⟨u.1, (le_sup_left.trans hH_sup.le) u.2⟩ = 0 :=
  (projH_eq_and_projOrth_eq hH_disj hH_sup (α := 0) (add_zero u.1)).2
@[simp] theorem projH_of_mem_orth (α : ↥(Ideal.orthogonal Q I).toSubmodule) :
    projH hH_disj hH_sup ⟨α.1, (le_sup_right.trans hH_sup.le) α.2⟩ = 0 :=
  (projH_eq_and_projOrth_eq hH_disj hH_sup (h := 0) (zero_add α.1)).1
@[simp] theorem projOrth_of_mem_orth (α : ↥(Ideal.orthogonal Q I).toSubmodule) :
    projOrth hH_disj hH_sup ⟨α.1, (le_sup_right.trans hH_sup.le) α.2⟩ = α :=
  (projH_eq_and_projOrth_eq hH_disj hH_sup (h := 0) (zero_add α.1)).2

private def restrict₂ {A B M : Submodule K L} (F : L →ₗ[K] L →ₗ[K] L)
    (hmem : ∀ a : ↥A, ∀ b : ↥B, F a.1 b.1 ∈ M) : ↥A →ₗ[K] ↥B →ₗ[K] ↥M :=
  LinearMap.mk₂ K (fun a b ↦ ⟨F a.1 b.1, hmem a b⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp [LinearMap.add_apply]))
    (fun _ _ _ ↦ Subtype.ext (by simp [LinearMap.smul_apply]))
    (fun _ _ _ ↦ Subtype.ext (map_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (map_smul _ _ _))
private def compS₂ {C : Type*} [AddCommGroup C] [Module K C]
    (Q : HomLie.QuadraticAlgebra K L) (S : Submodule K L) (p : L →ₗ[K] C) :
    ↥S →ₗ[K] ↥S →ₗ[K] C :=
  LinearMap.mk₂ K (fun x y ↦ p (Q.bracket x.1 y.1))
    (fun _ _ _ ↦ by simp [LinearMap.add_apply]) (fun _ _ _ ↦ by simp [LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
private noncomputable def mapBracket₂ {A B C D : Submodule K L} (Q : HomLie.QuadraticAlgebra K L)
    (hmem : ∀ a : ↥A, ∀ b : ↥B, Q.bracket a.1 b.1 ∈ C) (p : ↥C →ₗ[K] ↥D) :
    ↥A →ₗ[K] ↥B →ₗ[K] ↥D :=
  (LinearMap.llcomp K ↥B ↥C ↥D p).comp (restrict₂ Q.bracket hmem)

/-- Quotient Lie bracket `[·, ·]_s : ↥S →ₗ[K] ↥S →ₗ[K] ↥S`. -/
noncomputable def sBracket (hS_comp : IsCompl S I.toSubmodule) : ↥S →ₗ[K] ↥S →ₗ[K] ↥S :=
  compS₂ Q S (projS hS_comp)
@[simp] theorem sBracket_apply (hS_comp : IsCompl S I.toSubmodule) (x y : ↥S) :
    sBracket hS_comp x y = projS hS_comp (Q.bracket x.1 y.1) := by rfl
theorem sBracket_skew (hS_comp : IsCompl S I.toSubmodule) (x y : ↥S) :
    sBracket hS_comp x y = -sBracket hS_comp y x := by
  simp only [sBracket_apply, Q.bracket_swap x.1 y.1, map_neg]
/-- Bilinear map `λ : ↥S →ₗ[K] ↥S →ₗ[K] ↥Hsub`. -/
noncomputable def lambdaMap (hS_comp : IsCompl S I.toSubmodule) : ↥S →ₗ[K] ↥S →ₗ[K] ↥Hsub :=
  compS₂ Q S ((projH hH_disj hH_sup).comp (projI hS_comp))
@[simp] theorem lambdaMap_apply (hS_comp : IsCompl S I.toSubmodule) (x y : ↥S) :
    lambdaMap hH_disj hH_sup hS_comp x y =
      projH hH_disj hH_sup (projI hS_comp (Q.bracket x.1 y.1)) := by rfl
/-- Bilinear map `μ : ↥S →ₗ[K] ↥S →ₗ[K] ↥I⊥`. -/
noncomputable def muMap (hS_comp : IsCompl S I.toSubmodule) :
    ↥S →ₗ[K] ↥S →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule :=
  compS₂ Q S ((projOrth hH_disj hH_sup).comp (projI hS_comp))
@[simp] theorem muMap_apply (hS_comp : IsCompl S I.toSubmodule) (x y : ↥S) :
    muMap hH_disj hH_sup hS_comp x y =
      projOrth hH_disj hH_sup (projI hS_comp (Q.bracket x.1 y.1)) := by rfl
/-- Map `ρ : ↥S →ₗ[K] Module.End K ↥Hsub`. -/
noncomputable def rhoMap : ↥S →ₗ[K] Module.End K ↥Hsub :=
  mapBracket₂ Q (fun _ u ↦ I.bracket_mem_right ((le_sup_left.trans hH_sup.le) u.2))
    (projH hH_disj hH_sup)
@[simp] theorem rhoMap_apply (x : ↥S) (u : ↥Hsub) :
    rhoMap hH_disj hH_sup x u = projH hH_disj hH_sup
      ⟨Q.bracket x.1 u.1, I.bracket_mem_right ((le_sup_left.trans hH_sup.le) u.2)⟩ := by rfl
/-- Map `τ : ↥S →ₗ[K] (↥Hsub →ₗ[K] ↥I⊥)`. -/
noncomputable def tauMap : ↥S →ₗ[K] ↥Hsub →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule :=
  mapBracket₂ Q (fun _ u ↦ I.bracket_mem_right ((le_sup_left.trans hH_sup.le) u.2))
    (projOrth hH_disj hH_sup)
@[simp] theorem tauMap_apply (x : ↥S) (u : ↥Hsub) :
    tauMap hH_disj hH_sup x u = projOrth hH_disj hH_sup
      ⟨Q.bracket x.1 u.1, I.bracket_mem_right ((le_sup_left.trans hH_sup.le) u.2)⟩ := by rfl
/-- Action `σ : ↥S →ₗ[K] Module.End K ↥I⊥` given by `[x, α]`. -/
def sigmaMap (Q : HomLie.QuadraticAlgebra K L) (I : Ideal Q.toAlgebra) (S : Submodule K L) :
    ↥S →ₗ[K] Module.End K ↥(Ideal.orthogonal Q I).toSubmodule :=
  restrict₂ Q.bracket fun _ α ↦ (Ideal.orthogonal Q I).bracket_mem_right α.2
@[simp] theorem sigmaMap_apply (Q : HomLie.QuadraticAlgebra K L) (I : Ideal Q.toAlgebra)
    (S : Submodule K L) (x : ↥S) (α : ↥(Ideal.orthogonal Q I).toSubmodule) :
    (sigmaMap Q I S x α : L) = Q.bracket x.1 α.1 := by rfl
/-- Bracket `[·, ·]_h : ↥Hsub →ₗ[K] ↥Hsub →ₗ[K] ↥Hsub`. -/
noncomputable def hBracket : ↥Hsub →ₗ[K] ↥Hsub →ₗ[K] ↥Hsub :=
  mapBracket₂ Q (fun u _ ↦ I.bracket_mem_left ((le_sup_left.trans hH_sup.le) u.2))
    (projH hH_disj hH_sup)
@[simp] theorem hBracket_apply (u v : ↥Hsub) :
    hBracket hH_disj hH_sup u v = projH hH_disj hH_sup
      ⟨Q.bracket u.1 v.1, I.bracket_mem_left ((le_sup_left.trans hH_sup.le) u.2)⟩ := by rfl
/-- Bilinear map `γ : ↥Hsub →ₗ[K] ↥Hsub →ₗ[K] ↥I⊥`. -/
noncomputable def gammaMap : ↥Hsub →ₗ[K] ↥Hsub →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule :=
  mapBracket₂ Q (fun u _ ↦ I.bracket_mem_left ((le_sup_left.trans hH_sup.le) u.2))
    (projOrth hH_disj hH_sup)
@[simp] theorem gammaMap_apply (u v : ↥Hsub) :
    gammaMap hH_disj hH_sup u v = projOrth hH_disj hH_sup
      ⟨Q.bracket u.1 v.1, I.bracket_mem_left ((le_sup_left.trans hH_sup.le) u.2)⟩ := by rfl

theorem bracket_ss_eq (hS_comp : IsCompl S I.toSubmodule) (x y : ↥S) : Q.bracket x.1 y.1 =
    (sBracket hS_comp x y : L) + (lambdaMap hH_disj hH_sup hS_comp x y : L) +
      (muMap hH_disj hH_sup hS_comp x y : L) := by
  simp only [sBracket_apply, lambdaMap_apply, muMap_apply]
  rw [add_assoc, projH_add_projOrth]; exact (projS_add_projI hS_comp (Q.bracket x.1 y.1)).symm
theorem bracket_sh_eq (x : ↥S) (u : ↥Hsub) :
    Q.bracket x.1 u.1 = (rhoMap hH_disj hH_sup x u : L) + (tauMap hH_disj hH_sup x u : L) := by
  simp only [rhoMap_apply, tauMap_apply]
  exact (projH_add_projOrth hH_disj hH_sup
    ⟨Q.bracket x.1 u.1, I.bracket_mem_right ((le_sup_left.trans hH_sup.le) u.2)⟩).symm
theorem bracket_sI_eq (Q : HomLie.QuadraticAlgebra K L) (I : Ideal Q.toAlgebra)
    (S : Submodule K L) (x : ↥S) (α : ↥(Ideal.orthogonal Q I).toSubmodule) :
    Q.bracket x.1 α.1 = (sigmaMap Q I S x α : L) := by rfl
theorem bracket_hh_eq (u v : ↥Hsub) : Q.bracket u.1 v.1 =
    (hBracket hH_disj hH_sup u v : L) + (gammaMap hH_disj hH_sup u v : L) := by
  simp only [hBracket_apply, gammaMap_apply]
  exact (projH_add_projOrth hH_disj hH_sup
    ⟨Q.bracket u.1 v.1, I.bracket_mem_left ((le_sup_left.trans hH_sup.le) u.2)⟩).symm
private lemma mapBracket₂_skew {A C D : Submodule K L}
    (hmem : ∀ a b : ↥A, Q.bracket a.1 b.1 ∈ C) (p : ↥C →ₗ[K] ↥D) (u v : ↥A) :
    mapBracket₂ Q hmem p u v = -mapBracket₂ Q hmem p v u := by
  change p ⟨Q.bracket u.1 v.1, _⟩ = -p ⟨Q.bracket v.1 u.1, _⟩
  rw [← map_neg]; exact congrArg p (Subtype.ext (Q.bracket_swap u.1 v.1))
theorem hBracket_skew (u v : ↥Hsub) :
    hBracket hH_disj hH_sup u v = -hBracket hH_disj hH_sup v u :=
  mapBracket₂_skew _ _ u v
theorem gammaMap_skew (u v : ↥Hsub) :
    gammaMap hH_disj hH_sup u v = -gammaMap hH_disj hH_sup v u :=
  mapBracket₂_skew _ _ u v

theorem bracket_ideal_orth_eq_zero {u α : L}
    (hu : u ∈ I) (hα : α ∈ Ideal.orthogonal Q I) : Q.bracket u α = 0 := by
  apply Q.metric_nondegenerate.1; intro z
  rw [Q.metric_bracket_skew, Q.metric_symm,
    (Ideal.mem_orthogonal.mp hα) (Q.bracket u z) (I.bracket_mem_left hu), neg_zero]
theorem bracket_II_eq_zero {u α : L} (hu : u ∈ I) (hα : α ∈ Ideal.orthogonal Q I) :
    Q.bracket u α = 0 := bracket_ideal_orth_eq_zero hu hα
theorem bracket_hI_eq_zero (hH_le : Hsub ≤ I.toSubmodule) {u α : L}
    (hu : u ∈ Hsub) (hα : α ∈ Ideal.orthogonal Q I) : Q.bracket u α = 0 :=
  bracket_ideal_orth_eq_zero (hH_le hu) hα
theorem bracket_orth_orth_eq_zero (horth : Ideal.orthogonal Q I ≤ I) {α β : L}
    (hα : α ∈ Ideal.orthogonal Q I) (hβ : β ∈ Ideal.orthogonal Q I) : Q.bracket α β = 0 :=
  bracket_ideal_orth_eq_zero (horth hα) hβ
theorem orth_le_ker_twist (hrange : LinearMap.range Q.twist ≤ I.toSubmodule) :
    (Ideal.orthogonal Q I).toSubmodule ≤ LinearMap.ker Q.twist := by
  rw [Q.ker_twist_eq_orthogonal_range, Ideal.orthogonal_toSubmodule]
  exact LinearMap.BilinForm.orthogonal_le hrange

theorem twist_lambda_eq_zero (hS_comp : IsCompl S I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)
    (hTΛ : ∀ x y : ↥S,
      Q.twist (((S.prodEquivOfIsCompl I.toSubmodule hS_comp).symm (Q.bracket x.1 y.1)).2 : L) = 0)
    (x y : ↥S) : Q.twist (lambdaMap hH_disj hH_sup hS_comp x y : L) = 0 := by
  have hΛ := hTΛ x y; rw [Submodule.prodEquivOfIsCompl_symm_apply] at hΛ
  have hmu : Q.twist (muMap hH_disj hH_sup hS_comp x y : L) = 0 :=
    LinearMap.mem_ker.mp ((orth_le_ker_twist hrange) (muMap hH_disj hH_sup hS_comp x y).2)
  change Q.twist (projI hS_comp (Q.bracket x.1 y.1) : L) = 0 at hΛ
  rw [← projH_add_projOrth hH_disj hH_sup (projI hS_comp (Q.bracket x.1 y.1)), map_add,
    ← lambdaMap_apply, ← muMap_apply, hmu, add_zero] at hΛ; exact hΛ

/-- Linear equivalence `↥S ≃ₗ[K] Ideal.QuotientLie I hker`. -/
noncomputable def sQuotientLinearEquiv [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) :
    ↥S ≃ₗ[K] Ideal.QuotientLie I hker :=
  (I.toSubmodule.quotientEquivOfIsCompl S hS_comp.symm).symm.trans LieOfJacobi.linearEquiv.symm
@[simp] theorem sQuotientLinearEquiv_apply [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) (x : ↥S) :
    sQuotientLinearEquiv hS_comp hker x = Ideal.quotientLieMk I hker x.1 := by
  rw [sQuotientLinearEquiv, LinearEquiv.trans_apply, Submodule.quotientEquivOfIsCompl_symm_apply,
    Ideal.quotientLieMk_apply, LieOfJacobi.linearEquiv_symm_apply]
theorem sQuotientLinearEquiv_bracket [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (x y : ↥S) :
    sQuotientLinearEquiv hS_comp hker (sBracket hS_comp x y) =
      ⁅sQuotientLinearEquiv hS_comp hker x, sQuotientLinearEquiv hS_comp hker y⁆ := by
  rw [sQuotientLinearEquiv_apply, sQuotientLinearEquiv_apply, sQuotientLinearEquiv_apply,
    Ideal.quotientLieMk_bracket, ← sub_eq_zero, ← map_sub, Ideal.quotientLieMk_eq_zero,
    sBracket_apply, show (projS hS_comp (Q.bracket x.1 y.1) : L) - Q.bracket x.1 y.1 =
      -(projI hS_comp (Q.bracket x.1 y.1) : L) from eq_neg_of_add_eq_zero_left (by
        rw [sub_add_eq_add_sub, projS_add_projI, sub_self])]
  exact neg_mem (projI hS_comp (Q.bracket x.1 y.1)).2

/-- Hom-Lie algebra `(↥S, [·, ·]_s, id)`. -/
noncomputable def sHomLie [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) :
    HomLie.Algebra K ↥S where
  bracket := sBracket hS_comp; twist := LinearMap.id
  bracket_self' x := by simp [Q.bracket_self]
  hom_jacobi' x y z := (sQuotientLinearEquiv hS_comp hker).injective (by
    simp only [LinearMap.id_apply, map_add, map_zero, sQuotientLinearEquiv_bracket]
    exact lie_jacobi _ _ _)
@[simp] theorem sHomLie_bracket [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) :
    (sHomLie hS_comp hker).bracket = sBracket hS_comp := by rfl
@[simp] theorem sHomLie_twist [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) :
    (sHomLie hS_comp hker).twist = LinearMap.id := by rfl
theorem s_isLieJacobi [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) :
    IsLieJacobi (sHomLie hS_comp hker) := isLieJacobi_iff.mpr (sHomLie hS_comp hker).hom_jacobi
/-- `LieRing` instance on `↥S` via `[·, ·]_s`. -/
@[expose, instance_reducible]
noncomputable def sLieRing [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) :
    LieRing ↥S := toLieRing (sHomLie hS_comp hker) (s_isLieJacobi hS_comp hker)
/-- `LieAlgebra K` instance on `↥S` via `[·, ·]_s`. -/
@[expose, instance_reducible]
noncomputable def sLieAlgebra [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) :
    @LieAlgebra K ↥S _ (sLieRing hS_comp hker) :=
  toLieAlgebra (sHomLie hS_comp hker) (s_isLieJacobi hS_comp hker)
/-- Lie algebra wrapper `SLie` on `↥S`. -/
noncomputable abbrev SLie [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) :=
  LieOfJacobi (sHomLie hS_comp hker) (s_isLieJacobi hS_comp hker)
/-- Lie algebra isomorphism `SLie ≃ₗ⁅K⁆ Ideal.QuotientLie I hker`. -/
noncomputable def sQuotientLieEquiv [HomLie.IsCentroidTwist Q.toAlgebra]
    (hS_comp : IsCompl S I.toSubmodule) (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) :
    SLie hS_comp hker ≃ₗ⁅K⁆ Ideal.QuotientLie I hker :=
  { LieOfJacobi.linearEquiv.trans (sQuotientLinearEquiv hS_comp hker) with
    map_lie' := fun {x y} ↦ by
      simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LieOfJacobi.linearEquiv_apply, LieOfJacobi.val_lie]
      exact sQuotientLinearEquiv_bracket hS_comp hker x.val y.val }

theorem metric_s_h (hS_le : S ≤ Q.metric.orthogonal Hsub) (x : ↥S) (u : ↥Hsub) :
    Q.metric x.1 u.1 = 0 :=
  Q.metric_symm x.1 u.1 ▸ (LinearMap.BilinForm.mem_orthogonal_iff.mp (hS_le x.2)) u.1 u.2
theorem metric_h_s (hS_le : S ≤ Q.metric.orthogonal Hsub) (u : ↥Hsub) (x : ↥S) :
    Q.metric u.1 x.1 = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp (hS_le x.2)) u.1 u.2
theorem metric_h_orth (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (u : ↥Hsub) (α : ↥(Ideal.orthogonal Q I).toSubmodule) : Q.metric u.1 α.1 = 0 :=
  (Ideal.mem_orthogonal.mp α.2) u.1 ((le_sup_left.trans hH_sup.le) u.2)
theorem metric_orth_h (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (α : ↥(Ideal.orthogonal Q I).toSubmodule) (u : ↥Hsub) : Q.metric α.1 u.1 = 0 :=
  Q.metric_symm α.1 u.1 ▸ metric_h_orth hH_sup u α
theorem metric_orth_orth
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (α β : ↥(Ideal.orthogonal Q I).toSubmodule) : Q.metric α.1 β.1 = 0 :=
  (Ideal.mem_orthogonal.mp β.2) α.1 ((le_sup_right.trans hH_sup.le) α.2)
theorem metric_orth_I (α : ↥(Ideal.orthogonal Q I).toSubmodule) (u : ↥I.toSubmodule) :
    Q.metric α.1 u.1 = 0 := Q.metric_symm α.1 u.1 ▸ (Ideal.mem_orthogonal.mp α.2) u.1 u.2

section CoadjointAndMetric
variable (hS_le : S ≤ Q.metric.orthogonal Hsub)
variable (hS_disj : Disjoint S (Ideal.orthogonal Q I).toSubmodule)
variable (hS_sup : S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub)

/-- Lemma 2.1: linear isomorphism `ξ : ↥I⊥ ≃ₗ[K] Dual K ↥S`,
`ξ(α)(x) = B(α, x)`. -/
noncomputable def xiEquiv [FiniteDimensional K L] :
    ↥(Ideal.orthogonal Q I).toSubmodule ≃ₗ[K] Module.Dual K ↥S :=
  orthIdealPairingEquivDual (le_sup_left.trans hH_sup.le) hH_disj hH_sup hS_le hS_disj hS_sup
@[simp] theorem xiEquiv_apply [FiniteDimensional K L]
    (α : ↥(Ideal.orthogonal Q I).toSubmodule) (x : ↥S) :
    xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup α x = Q.metric α.1 x.1 := by
  rw [xiEquiv, orthIdealPairingEquivDual_apply, Q.metric_symm]
theorem xiEquiv_sigma_apply [FiniteDimensional K L]
    (x y : ↥S) (α : ↥(Ideal.orthogonal Q I).toSubmodule) :
    let hS_comp := isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup
    xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup (sigmaMap Q I S x α) y =
      -(xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup α) (sBracket hS_comp x y) := by
  intro hS_comp
  rw [xiEquiv_apply, xiEquiv_apply, ← bracket_sI_eq, Q.metric_bracket_skew, neg_inj,
    ← projS_add_projI hS_comp (Q.bracket x.1 y.1), map_add,
    metric_orth_I α (projI hS_comp (Q.bracket x.1 y.1)), add_zero, sBracket_apply]
theorem xiEquiv_sigma_eq [FiniteDimensional K L]
    (x : ↥S) (α : ↥(Ideal.orthogonal Q I).toSubmodule) :
    let hS_comp := isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup
    xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup (sigmaMap Q I S x α) =
      -(sBracket hS_comp x).dualMap (xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup α) := by
  ext y; exact xiEquiv_sigma_apply hH_disj hH_sup hS_le hS_disj hS_sup x y α
theorem sigmaMap_bracket [FiniteDimensional K L] [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) (x y : ↥S) :
    let hS_comp := isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup
    sigmaMap Q I S (sBracket hS_comp x y) =
      sigmaMap Q I S x ∘ₗ sigmaMap Q I S y - sigmaMap Q I S y ∘ₗ sigmaMap Q I S x := by
  intro hS_comp; refine LinearMap.ext fun α ↦
    (xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup).injective (LinearMap.ext fun z ↦ ?_)
  simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply, map_sub,
    xiEquiv_sigma_apply, neg_neg]
  have hjac := (sHomLie hS_comp hker).hom_jacobi x y z
  simp only [sHomLie, LinearMap.id_apply, sBracket_skew hS_comp z x, map_neg] at hjac
  rw [sBracket_skew hS_comp (sBracket hS_comp x y) z, map_neg, neg_neg,
    show sBracket hS_comp z (sBracket hS_comp x y) = sBracket hS_comp y (sBracket hS_comp x z) -
      sBracket hS_comp x (sBracket hS_comp y z) from sub_eq_zero.mp (by rw [← hjac]; abel),
    map_sub]

section SigmaLieHom
attribute [local instance 100] LieRing.ofAssociativeRing
/-- Lie algebra representation `σ : SLie →ₗ⁅K⁆ Module.End K ↥I⊥`. -/
noncomputable def sigmaLieHom [FiniteDimensional K L] [HomLie.IsCentroidTwist Q.toAlgebra]
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule) :
    SLie (isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup) hker →ₗ⁅K⁆
      Module.End K ↥(Ideal.orthogonal Q I).toSubmodule :=
  { (sigmaMap Q I S).comp LieOfJacobi.linearEquiv.toLinearMap with
    map_lie' := fun {x y} ↦ by
      simp only [LinearMap.toFun_eq_coe, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LieOfJacobi.linearEquiv_apply, LieOfJacobi.val_lie]
      exact sigmaMap_bracket hH_disj hH_sup hS_le hS_disj hS_sup hker x.val y.val }
end SigmaLieHom

/-- Restricted bilinear form `B_h = B|_{Hsub × Hsub}`. -/
def hMetric (Q : HomLie.QuadraticAlgebra K L) (Hsub : Submodule K L) :
    LinearMap.BilinForm K ↥Hsub := Q.metric.restrict Hsub
@[simp] theorem hMetric_apply (Q : HomLie.QuadraticAlgebra K L) (Hsub : Submodule K L)
    (u v : ↥Hsub) : hMetric Q Hsub u v = Q.metric u.1 v.1 := by rfl
/-- Metric decomposition (7) on `L = S ⊕ Hsub ⊕ I⊥`. -/
theorem metric_decomp [FiniteDimensional K L] (hS_iso : ∀ x ∈ S, ∀ y ∈ S, Q.metric x y = 0)
    (x y : ↥S) (u v : ↥Hsub) (α β : ↥(Ideal.orthogonal Q I).toSubmodule) :
    Q.metric (x.1 + u.1 + α.1) (y.1 + v.1 + β.1) =
      xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup α y +
        xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup β x + hMetric Q Hsub u v := by
  simp only [map_add, LinearMap.add_apply, hS_iso x.1 x.2 y.1 y.2, metric_s_h hS_le x v,
    metric_h_s hS_le u y, metric_h_orth hH_sup u β, metric_orth_h hH_sup α v,
    metric_orth_orth hH_sup α β, Q.metric_symm x.1 β.1, xiEquiv_apply, hMetric_apply]; ring

private noncomputable def compXi [FiniteDimensional K L] {A B : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] B →ₗ[K] ↥(Ideal.orthogonal Q I).toSubmodule) :
    A →ₗ[K] B →ₗ[K] Module.Dual K ↥S :=
  (LinearMap.llcomp K B ↥(Ideal.orthogonal Q I).toSubmodule (Module.Dual K ↥S)
    (xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup).toLinearMap).comp f
/-- Dualized map `μ_ξ = ξ ∘ μ : ↥S →ₗ[K] ↥S →ₗ[K] Dual K ↥S`. -/
noncomputable def muXi [FiniteDimensional K L] : ↥S →ₗ[K] ↥S →ₗ[K] Module.Dual K ↥S :=
  compXi hH_disj hH_sup hS_le hS_disj hS_sup
    (muMap hH_disj hH_sup (isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup))
@[simp] theorem muXi_apply [FiniteDimensional K L] (x y : ↥S) :
    muXi hH_disj hH_sup hS_le hS_disj hS_sup x y = xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup
      (muMap hH_disj hH_sup (isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup) x y) := by rfl
/-- Dualized map `τ_ξ = ξ ∘ τ : ↥S →ₗ[K] ↥Hsub →ₗ[K] Dual K ↥S`. -/
noncomputable def tauXi [FiniteDimensional K L] : ↥S →ₗ[K] ↥Hsub →ₗ[K] Module.Dual K ↥S :=
  compXi hH_disj hH_sup hS_le hS_disj hS_sup (tauMap hH_disj hH_sup)
@[simp] theorem tauXi_apply_eq [FiniteDimensional K L] (x : ↥S) (u : ↥Hsub) :
    tauXi hH_disj hH_sup hS_le hS_disj hS_sup x u =
      xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup (tauMap hH_disj hH_sup x u) := by rfl
/-- Dualized map `γ_ξ = ξ ∘ γ : ↥Hsub →ₗ[K] ↥Hsub →ₗ[K] Dual K ↥S`. -/
noncomputable def gammaXi [FiniteDimensional K L] : ↥Hsub →ₗ[K] ↥Hsub →ₗ[K] Module.Dual K ↥S :=
  compXi hH_disj hH_sup hS_le hS_disj hS_sup (gammaMap hH_disj hH_sup)
@[simp] theorem gammaXi_apply_eq [FiniteDimensional K L] (u v : ↥Hsub) :
    gammaXi hH_disj hH_sup hS_le hS_disj hS_sup u v =
      xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup (gammaMap hH_disj hH_sup u v) := by rfl

/-- Cyclicity (8): `μ_ξ(x, y)(z) = μ_ξ(y, z)(x)`. -/
theorem muXi_cyclic [FiniteDimensional K L]
    (hS_iso : ∀ x ∈ S, ∀ y ∈ S, Q.metric x y = 0) (x y z : ↥S) :
    muXi hH_disj hH_sup hS_le hS_disj hS_sup x y z =
      muXi hH_disj hH_sup hS_le hS_disj hS_sup y z x := by
  let hS_comp := isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup
  have heval (a b c : ↥S) :
      muXi hH_disj hH_sup hS_le hS_disj hS_sup a b c = Q.metric (Q.bracket a.1 b.1) c.1 := by
    rw [muXi_apply, xiEquiv_apply, bracket_ss_eq hH_disj hH_sup hS_comp a b, map_add,
      LinearMap.add_apply, map_add, LinearMap.add_apply,
      hS_iso _ (sBracket hS_comp a b).2 c.1 c.2, metric_h_s hS_le, zero_add, zero_add]
  rw [heval x y z, heval y z x, Q.metric_invariant, Q.metric_symm]

/-- Duality (9): `τ_ξ(x)(u)(y) = -B_h(λ(x, y), u)`. -/
theorem tauXi_apply [FiniteDimensional K L] (x y : ↥S) (u : ↥Hsub) :
    let hS_comp := isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup
    tauXi hH_disj hH_sup hS_le hS_disj hS_sup x u y =
      -hMetric Q Hsub (lambdaMap hH_disj hH_sup hS_comp x y) u := by
  intro hS_comp; rw [tauXi_apply_eq, xiEquiv_apply, hMetric_apply]
  have h1 : Q.metric (tauMap hH_disj hH_sup x u : L) y.1 = Q.metric (Q.bracket x.1 u.1) y.1 := by
    rw [bracket_sh_eq hH_disj hH_sup, map_add, LinearMap.add_apply, metric_h_s hS_le, zero_add]
  have h2 : Q.metric (lambdaMap hH_disj hH_sup hS_comp x y : L) u.1 =
      Q.metric (Q.bracket x.1 y.1) u.1 := by
    rw [bracket_ss_eq hH_disj hH_sup hS_comp, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, metric_s_h hS_le, metric_orth_h hH_sup, zero_add, add_zero]
  rw [h1, h2, Q.metric_bracket_skew, Q.metric_symm]

/-- Duality (10): `B_h(ρ(x)(u), v) = γ_ξ(u, v)(x)`. -/
theorem gammaXi_apply [FiniteDimensional K L] (u v : ↥Hsub) (x : ↥S) :
    hMetric Q Hsub (rhoMap hH_disj hH_sup x u) v =
      gammaXi hH_disj hH_sup hS_le hS_disj hS_sup u v x := by
  rw [gammaXi_apply_eq, xiEquiv_apply, hMetric_apply]
  have h1 : Q.metric (rhoMap hH_disj hH_sup x u : L) v.1 =
      Q.metric (Q.bracket x.1 u.1) v.1 := by
    rw [bracket_sh_eq hH_disj hH_sup, map_add, LinearMap.add_apply, metric_orth_h hH_sup,
      add_zero]
  have h2 : Q.metric (gammaMap hH_disj hH_sup u v : L) x.1 =
      Q.metric (Q.bracket u.1 v.1) x.1 := by
    rw [bracket_hh_eq hH_disj hH_sup, map_add, LinearMap.add_apply, metric_h_s hS_le, zero_add]
  rw [h1, h2, Q.metric_invariant, Q.metric_symm]

end CoadjointAndMetric
end
end Decomp
end Papers.arxiv_2409_04546
