module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2411_16379.GreenLiftingCorAux

import PaperLib.RepresentationTheory.Induction.RelativeProjectivity
import PaperLib.RepresentationTheory.Modular.GreenCorrespondence
import PaperLib.RepresentationTheory.Modular.GreenSource
import PaperLib.RepresentationTheory.Modular.GreenVertex
import PaperLib.RepresentationTheory.Modular.WittProjectiveLift
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Orzech
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.OfModule

/-!
# Green Correspondence Lifting Criterion (Corollary 2.6)

Formalization of `Corollary \label{CorGreen}` from Section 2 of Parker--van Beek
(`LiftingRepresentations.tex`, lines 276--278): if $S \in \mathrm{Syl}_p(G)$ is a trivial
intersection Sylow $p$-subgroup of a finite group $G$ and $H := N_G(S)$, then an
$\mathbb{F}_p G$-module $V$ lifts to a $\mathbb{Z}_p G$-module if and only if $V|_H$ lifts to a
$\mathbb{Z}_p H$-module. Also provides the Sylow-projective lifting criterion.

## Main declarations

- `Papers.arxiv_2411_16379.liftsToPadicInt_iff_res_normalizer_of_ti_sylow`: Green correspondence
  lifting equivalence.
- `Papers.arxiv_2411_16379.liftsToPadic_of_res_normalizer_liftsToPadicInt` and
  `Papers.arxiv_2411_16379.liftsModPow_of_res_normalizer_liftsToPadicInt`: corollaries over
  $\mathbb{Q}_p$ and $\mathbb{Z}/p^s\mathbb{Z}$.
- `Papers.arxiv_2411_16379.projective_of_res_sylow_projective` and
  `Papers.arxiv_2411_16379.liftsToPadicInt_of_res_sylow_projective`: projectivity and lifting
  from Sylow restriction.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 2, lines 276--278.
-/

public section

namespace Papers.arxiv_2411_16379

open CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra Pointwise

section GreenCorHelpers

private noncomputable def quotientMkAddHom (p : ℕ) [Fact p.Prime] (X : Type)
    [AddCommGroup X] [Module ℤ_[p] X] : X →+ QuotientModP p ℤ_[p] X where
  toFun := QuotientModP.mk p
  map_zero' := QuotientModP.mk_zero p
  map_add' := QuotientModP.mk_add p

private lemma quotientMkAddHom_smul {p : ℕ} [Fact p.Prime] {X : Type}
    [AddCommGroup X] [Module ℤ_[p] X] (r : ℤ_[p]) (x : X) :
    quotientMkAddHom p X (r • x) = (PadicInt.toZMod r) • quotientMkAddHom p X x := by
  change QuotientModP.mk p (r • x) = (PadicInt.toZMod r) • QuotientModP.mk p x
  rw [QuotientModP.mk_smul, QuotientModP.mk_eq_mk_iff]
  have h := toZMod_val_sub_mem_pTimesSubmodule r x
  rwa [← neg_mem_iff, neg_sub] at h

private noncomputable def dualQuotientRedMap {p : ℕ} [Fact p.Prime] {G X : Type}
    [Group G] [AddCommGroup X] [Module ℤ_[p] X] (ρX : Representation ℤ_[p] G X) :
    let _ : Module ℤ_[p][G] (quotientPrimeRep p ρX).dual.asModule :=
      Module.compHom _ (MonoidAlgebra.mapRingHom G PadicInt.toZMod)
    ρX.dual.asModule →ₗ[ℤ_[p][G]] (quotientPrimeRep p ρX).dual.asModule :=
  asModuleCompHomLinearMap ρX.dual (quotientPrimeRep p ρX).dual
    { toFun := fun φ ↦ QuotientModP.liftAddHom p
        { toFun := fun x ↦ PadicInt.toZMod (φ x)
          map_zero' := by simp
          map_add' := fun x y ↦ by simp }
      map_zero' := by ext1 x; rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩; simp
      map_add' := fun φ₁ φ₂ ↦ by
        ext1 x; rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩; simp }
    (fun r φ ↦ by
      ext1 x; rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩; simp [map_mul])
    (fun g φ ↦ by
      ext1 x; rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
      simp [Representation.dual_apply, Module.Dual.transpose_apply])

private lemma dualQuotientRedMap_apply {p : ℕ} [Fact p.Prime] {G X : Type}
    [Group G] [AddCommGroup X] [Module ℤ_[p] X] (ρX : Representation ℤ_[p] G X)
    (φ : ρX.dual.asModule) (w : X) :
    ((quotientPrimeRep p ρX).dual.asModuleEquiv (dualQuotientRedMap ρX φ)) (QuotientModP.mk p w) =
      PadicInt.toZMod ((ρX.dual.asModuleEquiv φ) w) := by
  dsimp only [dualQuotientRedMap]
  rw [asModuleCompHomLinearMap_apply]
  change QuotientModP.liftAddHom p _ (QuotientModP.mk p (R := ℤ_[p]) w) = _
  rw [QuotientModP.liftAddHom_mk]
  rfl

private lemma dualQuotientRedMap_surjective {p : ℕ} [Fact p.Prime] {G X : Type}
    [Group G] [AddCommGroup X] [Module ℤ_[p] X] [Module.Free ℤ_[p] X] [Module.Finite ℤ_[p] X]
    (ρX : Representation ℤ_[p] G X) :
    Function.Surjective (dualQuotientRedMap ρX) := by
  intro ψ
  let bX := Module.finBasis ℤ_[p] X
  let liftCoeff (k : Fin (Module.finrank ℤ_[p] X)) : ℤ_[p] :=
    Classical.choose (ZMod.ringHom_surjective PadicInt.toZMod
      ((quotientPrimeRep p ρX).dual.asModuleEquiv ψ (QuotientModP.mk p (bX k))))
  let φ : Module.Dual ℤ_[p] X := bX.constr ℤ_[p] liftCoeff
  refine ⟨ρX.dual.asModuleEquiv.symm φ, ?_⟩
  apply (quotientPrimeRep p ρX).dual.asModuleEquiv.injective
  apply LinearMap.ext; intro q
  rcases QuotientModP.mk_surjective p q with ⟨w, rfl⟩
  rw [dualQuotientRedMap_apply, ρX.dual.asModuleEquiv.apply_symm_apply]
  have hw : w = ∑ k, bX.repr w k • bX k := (bX.sum_repr w).symm
  have hmk : QuotientModP.mk p (R := ℤ_[p]) w =
      ∑ k, PadicInt.toZMod (bX.repr w k) • QuotientModP.mk p (R := ℤ_[p]) (bX k) := by
    change quotientMkAddHom p X w = _
    conv_lhs => rw [hw, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change QuotientModP.mk p (R := ℤ_[p]) (bX.repr w k • bX k) = _
    rw [QuotientModP.mk_smul, QuotientModP.mk_eq_mk_iff]
    have h := toZMod_val_sub_mem_pTimesSubmodule (bX.repr w k) (bX k)
    rwa [← neg_mem_iff, neg_sub] at h
  rw [hmk]
  conv_lhs => rw [hw]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hLHS : PadicInt.toZMod (φ (bX.repr w k • bX k)) =
      PadicInt.toZMod (bX.repr w k) * PadicInt.toZMod (φ (bX k)) := by
    rw [φ.map_smul, smul_eq_mul, map_mul]
  rw [hLHS, LinearMap.map_smul, smul_eq_mul]
  congr 1
  dsimp only [φ]; rw [bX.constr_basis]
  exact Classical.choose_spec (ZMod.ringHom_surjective PadicInt.toZMod _)

private noncomputable def dualEquivariantRetract {p : ℕ} [Fact p.Prime] {G L P' : Type}
    [Group G] [AddCommGroup L] [Module ℤ_[p] L] [AddCommGroup P'] [Module ℤ_[p] P']
    [Module.Free ℤ_[p] P'] [Module.Finite ℤ_[p] P']
    (ρL : Representation ℤ_[p] G L) (ρP' : Representation ℤ_[p] G P')
    (sDual : ρP'.dual.asModule →ₗ[ℤ_[p][G]] ρL.dual.asModule) :
    { r₀ : ρL.asModule →ₗ[ℤ_[p][G]] ρP'.asModule //
      ∀ (ψ : Module.Dual ℤ_[p] P') (x : L),
        ψ (ρP'.asModuleEquiv (r₀ (ρL.asModuleEquiv.symm x))) =
          (ρL.dual.asModuleEquiv (sDual (ρP'.dual.asModuleEquiv.symm ψ))) x } := by
  let r₀_lin : L →ₗ[ℤ_[p]] P' :=
    { toFun := fun x ↦ (Module.evalEquiv ℤ_[p] P').symm
        { toFun := fun ψ ↦ (ρL.dual.asModuleEquiv (sDual (ρP'.dual.asModuleEquiv.symm ψ))) x
          map_add' := fun ψ₁ ψ₂ ↦ by
            rw [map_add, map_add, map_add, LinearMap.add_apply]
          map_smul' := fun r ψ ↦ by
            rw [map_smul, LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply,
              smul_eq_mul]; rfl }
      map_add' := fun x₁ x₂ ↦ by
        apply (Module.evalEquiv ℤ_[p] P').injective
        rw [map_add, (Module.evalEquiv ℤ_[p] P').apply_symm_apply,
          (Module.evalEquiv ℤ_[p] P').apply_symm_apply,
          (Module.evalEquiv ℤ_[p] P').apply_symm_apply]
        apply LinearMap.ext; intro ψ
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        exact (ρL.dual.asModuleEquiv (sDual (ρP'.dual.asModuleEquiv.symm ψ))).map_add x₁ x₂
      map_smul' := fun r x ↦ by
        apply (Module.evalEquiv ℤ_[p] P').injective
        rw [map_smul, (Module.evalEquiv ℤ_[p] P').apply_symm_apply,
          (Module.evalEquiv ℤ_[p] P').apply_symm_apply]
        apply LinearMap.ext; intro ψ
        dsimp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [(ρL.dual.asModuleEquiv (sDual (ρP'.dual.asModuleEquiv.symm ψ))).map_smul r x,
          smul_eq_mul] }
  have hr₀_eval : ∀ (ψ : Module.Dual ℤ_[p] P') (x : L),
      ψ (r₀_lin x) = (ρL.dual.asModuleEquiv (sDual (ρP'.dual.asModuleEquiv.symm ψ))) x := by
    intro ψ x
    have h := congrArg (fun f : Module.Dual ℤ_[p] (Module.Dual ℤ_[p] P') ↦ f ψ)
      ((Module.evalEquiv ℤ_[p] P').apply_symm_apply
        { toFun := fun ψ ↦ (ρL.dual.asModuleEquiv (sDual (ρP'.dual.asModuleEquiv.symm ψ))) x
          map_add' := fun ψ₁ ψ₂ ↦ by
            rw [map_add, map_add, map_add, LinearMap.add_apply]
          map_smul' := fun r ψ ↦ by
            rw [map_smul, LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply,
              smul_eq_mul]; rfl })
    rw [Module.evalEquiv_apply, Module.Dual.eval_apply] at h
    exact h
  let r₀Int : ρL.IntertwiningMap ρP' :=
    { toLinearMap := r₀_lin
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
        apply (Module.evalEquiv ℤ_[p] P').injective
        apply LinearMap.ext; intro ψ
        dsimp only [LinearMap.comp_apply]
        rw [Module.evalEquiv_apply, Module.Dual.eval_apply, Module.evalEquiv_apply,
          Module.Dual.eval_apply, hr₀_eval]
        have h1 : (ρL.dual.asModuleEquiv (sDual (ρP'.dual.asModuleEquiv.symm ψ))) (ρL g x) =
            (ρL.dual g⁻¹ (ρL.dual.asModuleEquiv (sDual (ρP'.dual.asModuleEquiv.symm ψ)))) x := by
          rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, inv_inv]
        have hof : (MonoidAlgebra.of ℤ_[p] G g⁻¹) • sDual (ρP'.dual.asModuleEquiv.symm ψ) =
            sDual ((MonoidAlgebra.of ℤ_[p] G g⁻¹) • ρP'.dual.asModuleEquiv.symm ψ) :=
          (sDual.map_smul _ _).symm
        have h_actL : ρL.dual g⁻¹ (ρL.dual.asModuleEquiv (sDual (ρP'.dual.asModuleEquiv.symm ψ))) =
            ρL.dual.asModuleEquiv
              ((MonoidAlgebra.of ℤ_[p] G g⁻¹) • sDual (ρP'.dual.asModuleEquiv.symm ψ)) := by
          apply ρL.dual.asModuleEquiv.symm.injective
          rw [Representation.asModuleEquiv_symm_map_rho, ρL.dual.asModuleEquiv.symm_apply_apply,
            ρL.dual.asModuleEquiv.symm_apply_apply]
        have h_actP : ρP'.dual.asModuleEquiv.symm (ρP'.dual g⁻¹ ψ) =
            (MonoidAlgebra.of ℤ_[p] G g⁻¹) • ρP'.dual.asModuleEquiv.symm ψ := by
          rw [Representation.asModuleEquiv_symm_map_rho]
        have h_rhs : ψ (ρP' g (r₀_lin x)) = (ρP'.dual g⁻¹ ψ) (r₀_lin x) := by
          rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, inv_inv]
        rw [h_rhs, hr₀_eval, h_actP, ← hof, ← h_actL, ← h1] }
  refine ⟨Representation.IntertwiningMap.equivLinearMapAsModule ρL ρP' r₀Int, fun ψ x ↦ ?_⟩
  change ψ (r₀_lin (ρL.asModuleEquiv (ρL.asModuleEquiv.symm x))) = _
  rw [ρL.asModuleEquiv.apply_symm_apply, hr₀_eval]

private noncomputable def quotientModPBiprodIso {p : ℕ} [Fact p.Prime] {G K P' : Type}
    [Group G] [AddCommGroup K] [Module ℤ_[p] K] [AddCommGroup P'] [Module ℤ_[p] P']
    (ρK : Representation ℤ_[p] G K) (ρP' : Representation ℤ_[p] G P') :
    let _ := Abelian.hasFiniteBiproducts (C := Rep.{0} (ZMod p) G)
    let _ := hasBinaryBiproducts_of_finite_biproducts (C := Rep.{0} (ZMod p) G)
    Rep.of (quotientPrimeRep p (ρK.prod ρP')) ≅
      Rep.of (quotientPrimeRep p ρK) ⊞ Rep.of (quotientPrimeRep p ρP') := by
  let _ := Abelian.hasFiniteBiproducts (C := Rep.{0} (ZMod p) G)
  let _ := hasBinaryBiproducts_of_finite_biproducts (C := Rep.{0} (ZMod p) G)
  let f : QuotientModP p ℤ_[p] (K × P') →ₗ[ZMod p]
      QuotientModP p ℤ_[p] K × QuotientModP p ℤ_[p] P' :=
    QuotientModP.liftAddHom p
      { toFun := fun xy ↦ (QuotientModP.mk p xy.1, QuotientModP.mk p xy.2)
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp }
  let g : (QuotientModP p ℤ_[p] K × QuotientModP p ℤ_[p] P') →ₗ[ZMod p]
      QuotientModP p ℤ_[p] (K × P') :=
    let g1 : QuotientModP p ℤ_[p] K →ₗ[ZMod p] QuotientModP p ℤ_[p] (K × P') :=
      QuotientModP.liftAddHom p
        { toFun := fun x ↦ QuotientModP.mk p (x, (0 : P'))
          map_zero' := QuotientModP.mk_zero p
          map_add' := fun x₁ x₂ ↦ by rw [← QuotientModP.mk_add, Prod.mk_add_mk, add_zero] }
    let g2 : QuotientModP p ℤ_[p] P' →ₗ[ZMod p] QuotientModP p ℤ_[p] (K × P') :=
      QuotientModP.liftAddHom p
        { toFun := fun y ↦ QuotientModP.mk p ((0 : K), y)
          map_zero' := QuotientModP.mk_zero p
          map_add' := fun y₁ y₂ ↦ by rw [← QuotientModP.mk_add, Prod.mk_add_mk, zero_add] }
    g1.coprod g2
  let eBool : QuotientModP p ℤ_[p] (K × P') ≃ₗ[ZMod p]
      (QuotientModP p ℤ_[p] K × QuotientModP p ℤ_[p] P') :=
    LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun ⟨a, b⟩ ↦ by
      rcases QuotientModP.mk_surjective p a with ⟨k, rfl⟩
      rcases QuotientModP.mk_surjective p b with ⟨y, rfl⟩
      dsimp only [f, g, LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.id_apply]
      rw [QuotientModP.liftAddHom_mk, QuotientModP.liftAddHom_mk]
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← QuotientModP.mk_add, Prod.mk_add_mk,
        add_zero, zero_add, QuotientModP.liftAddHom_mk])
    (LinearMap.ext fun q ↦ by
      rcases QuotientModP.mk_surjective p q with ⟨⟨k, y⟩, rfl⟩
      dsimp only [f, g, LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.id_apply]
      rw [QuotientModP.liftAddHom_mk]
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientModP.liftAddHom_mk,
        ← QuotientModP.mk_add, Prod.mk_add_mk, add_zero, zero_add])
  let eRep : (quotientPrimeRep p (ρK.prod ρP')).Equiv
      ((quotientPrimeRep p ρK).prod (quotientPrimeRep p ρP')) :=
    Representation.Equiv.mk eBool fun grp ↦ LinearMap.ext fun q ↦ by
      rcases QuotientModP.mk_surjective p q with ⟨⟨k, y⟩, rfl⟩
      change eBool (quotientPrimeRep p (ρK.prod ρP') grp (QuotientModP.mk p (k, y))) =
        ((quotientPrimeRep p ρK).prod (quotientPrimeRep p ρP')) grp
          (eBool (QuotientModP.mk p (k, y)))
      rw [quotientPrimeRep_apply_mk]
      have he1 : ∀ a b, eBool (QuotientModP.mk p (a, b)) =
          (QuotientModP.mk p a, QuotientModP.mk p b) := fun a b ↦ by
        dsimp only [eBool, LinearEquiv.coe_ofLinearMap]; rw [QuotientModP.liftAddHom_mk]; rfl
      rw [he1, he1]
      change (QuotientModP.mk p (ρK grp k), QuotientModP.mk p (ρP' grp y)) =
        (quotientPrimeRep p ρK grp (QuotientModP.mk p k),
          quotientPrimeRep p ρP' grp (QuotientModP.mk p y))
      rw [quotientPrimeRep_apply_mk, quotientPrimeRep_apply_mk]
  let eProdBip : Rep.of ((quotientPrimeRep p ρK).prod (quotientPrimeRep p ρP')) ≅
      Rep.of (quotientPrimeRep p ρK) ⊞ Rep.of (quotientPrimeRep p ρP') := by
    refine ⟨biprod.lift
      (Rep.ofHom ⟨LinearMap.fst _ _ _, fun _ ↦ LinearMap.ext fun _ ↦ by simp⟩)
      (Rep.ofHom ⟨LinearMap.snd _ _ _, fun _ ↦ LinearMap.ext fun _ ↦ by simp⟩),
      biprod.desc
        (Rep.ofHom ⟨LinearMap.inl _ _ _, fun _ ↦ LinearMap.ext fun _ ↦ by simp⟩)
        (Rep.ofHom ⟨LinearMap.inr _ _ _, fun _ ↦ LinearMap.ext fun _ ↦ by simp⟩), ?_, ?_⟩
    · ext1; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; rintro ⟨a, b⟩
      rw [biprod.lift_desc]
      exact Prod.ext (add_zero a) (zero_add b)
    · apply biprod.hom_ext
      · apply biprod.hom_ext' <;> ext1 <;> apply Representation.IntertwiningMap.ext <;>
          apply LinearMap.ext <;> intro x <;> simp
      · apply biprod.hom_ext' <;> ext1 <;> apply Representation.IntertwiningMap.ext <;>
          apply LinearMap.ext <;> intro x <;> simp
  exact Rep.mkIso eRep ≪≫ eProdBip

private lemma exists_lattice_complement_of_quotient_iso_prod {p : ℕ} [Fact p.Prime]
    {G L : Type} [Group G] [Finite G] [AddCommGroup L] [Module ℤ_[p] L]
    [Module.Free ℤ_[p] L] [Module.Finite ℤ_[p] L] (ρL : Representation ℤ_[p] G L)
    (M_np P : Rep.{0} (ZMod p) G) [Module.Finite (ZMod p) P] [Projective P]
    (e : Rep.of (quotientPrimeRep p ρL) ≅ M_np ⊞ P) :
    LiftsToPadicInt p M_np.ρ := by
  classical
  let _ := Fintype.ofFinite G
  let _ : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
  let E := Rep.equivalenceModuleMonoidAlgebra.{0} (k := ZMod p) (G := G)
  have hP_projMod : Projective (E.functor.obj P) :=
    (E.map_projective_iff P).mpr inferInstance
  have hP_finG : Module.Finite (ZMod p)[G] P.ρ.asModule :=
    have : Module.Finite (ZMod p) P.ρ.asModule := Module.Finite.equiv P.ρ.asModuleEquiv.symm
    Module.Finite.of_restrictScalars_finite (ZMod p) _ _
  have hP_projG : Module.Projective (ZMod p)[G] P.ρ.asModule :=
    (IsProjective.iff_projective P.ρ.asModule).mpr hP_projMod
  obtain ⟨P', _, _, _, _, hP'finG, hP'projG, hP'finR, hP'freeR, ⟨eP⟩⟩ :=
    RepresentationTheory.Modular.exists_projective_lift (R := ℤ_[p]) (k := ZMod p) (G := G)
      (ZMod.ringHom_surjective PadicInt.toZMod) PadicInt.ker_toZMod P.ρ.asModule
  let ρP' := Representation.ofModule' (k := ℤ_[p]) (G := G) P'
  let eP' : (quotientPrimeRep p ρP').asModule ≃ₗ[(ZMod p)[G]] P.ρ.asModule :=
    (quotientModPEquivBaseChangeAsModule ρP').trans eP
  let _ : PreservesBinaryBiproducts E.functor :=
    preservesBinaryBiproducts_of_preservesBiproducts E.functor
  let eL_bip := E.functor.mapIso e ≪≫ E.functor.mapBiprod M_np P ≪≫ ModuleCat.biprodIsoProd _ _
  let i_bar : (quotientPrimeRep p ρP').asModule →ₗ[(ZMod p)[G]] (quotientPrimeRep p ρL).asModule :=
    eL_bip.inv.hom ∘ₗ LinearMap.inr (ZMod p)[G] M_np.ρ.asModule P.ρ.asModule ∘ₗ eP'.toLinearMap
  let r_bar : (quotientPrimeRep p ρL).asModule →ₗ[(ZMod p)[G]] (quotientPrimeRep p ρP').asModule :=
    eP'.symm.toLinearMap ∘ₗ
      LinearMap.snd (ZMod p)[G] M_np.ρ.asModule P.ρ.asModule ∘ₗ eL_bip.hom.hom
  have hr_bar_i_bar : r_bar.comp i_bar = LinearMap.id := LinearMap.ext fun y ↦ by
    dsimp only [r_bar, i_bar, LinearMap.comp_apply, LinearMap.id_apply]
    change eP'.symm
      ((LinearMap.snd (ZMod p)[G] M_np.ρ.asModule P.ρ.asModule)
        (eL_bip.hom.hom (eL_bip.inv.hom (0, eP' y)))) = y
    have hid : eL_bip.hom.hom (eL_bip.inv.hom (0, eP' y)) = (0, eP' y) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eL_bip.inv_hom_id) (0, eP' y)
    rw [hid]; simp
  let πG := MonoidAlgebra.mapRingHom G (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  let _ : Module ℤ_[p][G] (quotientPrimeRep p ρL).asModule := Module.compHom _ πG
  let _ : Module ℤ_[p][G] (quotientPrimeRep p ρP').asModule := Module.compHom _ πG
  have hqL_grp : ∀ g x, quotientMkAddHom p L (ρL g x) =
      quotientPrimeRep p ρL g (quotientMkAddHom p L x) := fun g x ↦ by
    change QuotientModP.mk p (R := ℤ_[p]) (ρL g x) =
      quotientPrimeRep p ρL g (QuotientModP.mk p (R := ℤ_[p]) x)
    rw [quotientPrimeRep_apply_mk]
  let qL : ρL.asModule →ₗ[ℤ_[p][G]] (quotientPrimeRep p ρL).asModule :=
    asModuleCompHomLinearMap ρL (quotientPrimeRep p ρL) (quotientMkAddHom p L)
      quotientMkAddHom_smul hqL_grp
  have hqL_surj : Function.Surjective qL := fun y ↦ by
    rcases QuotientModP.mk_surjective p ((quotientPrimeRep p ρL).asModuleEquiv y) with ⟨x, hx⟩
    refine ⟨ρL.asModuleEquiv.symm x, ?_⟩
    apply (quotientPrimeRep p ρL).asModuleEquiv.injective
    dsimp only [qL]
    rw [asModuleCompHomLinearMap_apply]
    change QuotientModP.mk p (ρL.asModuleEquiv (ρL.asModuleEquiv.symm x)) = _
    rw [ρL.asModuleEquiv.apply_symm_apply, hx]
  have hqP'_grp : ∀ g x, quotientMkAddHom p P' (ρP' g x) =
      quotientPrimeRep p ρP' g (quotientMkAddHom p P' x) := fun g x ↦ by
    change QuotientModP.mk p (R := ℤ_[p]) (ρP' g x) =
      quotientPrimeRep p ρP' g (QuotientModP.mk p (R := ℤ_[p]) x)
    rw [quotientPrimeRep_apply_mk]
  let qP' : P' →ₗ[ℤ_[p][G]] (quotientPrimeRep p ρP').asModule :=
    (asModuleCompHomLinearMap ρP' (quotientPrimeRep p ρP') (quotientMkAddHom p P')
      quotientMkAddHom_smul hqP'_grp).comp
      (TauCeti.Representation.ofModule'AsModuleEquiv (k := ℤ_[p]) (G := G) P').symm.toLinearMap
  let i_bar_R : (quotientPrimeRep p ρP').asModule →ₗ[ℤ_[p][G]] (quotientPrimeRep p ρL).asModule :=
    { toFun := i_bar
      map_add' := i_bar.map_add
      map_smul' := fun a x ↦ i_bar.map_smul (πG a) x }
  obtain ⟨iL, hiL⟩ := Module.projective_lifting_property qL (i_bar_R.comp qP') hqL_surj
  let _ : Module ℤ_[p][G] (quotientPrimeRep p ρL).dual.asModule := Module.compHom _ πG
  let _ : Module ℤ_[p][G] (quotientPrimeRep p ρP').dual.asModule := Module.compHom _ πG
  let redDualL := dualQuotientRedMap ρL
  let redDualP' := dualQuotientRedMap ρP'
  let r_bar_int := (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm r_bar
  let r_bar_dual_int : (quotientPrimeRep p ρP').dual.IntertwiningMap (quotientPrimeRep p ρL).dual :=
    { toFun := fun ψ ↦ ψ.comp r_bar_int.toLinearMap
      map_add' := fun _ _ ↦ by ext1; simp
      map_smul' := fun _ _ ↦ by ext1; simp
      isIntertwining' := fun g ↦ LinearMap.ext fun ψ ↦ LinearMap.ext fun q ↦ by
        simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; exact (LinearMap.congr_fun (r_bar_int.isIntertwining' g⁻¹) q).symm }
  let r_bar_dual_Z := Representation.IntertwiningMap.equivLinearMapAsModule _ _ r_bar_dual_int
  let r_bar_dual_R : (quotientPrimeRep p ρP').dual.asModule →ₗ[ℤ_[p][G]]
      (quotientPrimeRep p ρL).dual.asModule :=
    { toFun := r_bar_dual_Z
      map_add' := r_bar_dual_Z.map_add
      map_smul' := fun a x ↦ r_bar_dual_Z.map_smul (πG a) x }
  have : Module.Projective ℤ_[p][G] ρP'.dual.asModule :=
    projective_dual_of_projective_of_finite P'
  obtain ⟨sDual, hsDual⟩ :=
    Module.projective_lifting_property redDualL (r_bar_dual_R.comp redDualP')
      (dualQuotientRedMap_surjective ρL)
  obtain ⟨r₀_rep, hr₀_eval⟩ := dualEquivariantRetract ρL ρP' sDual
  let r₀ : ρL.asModule →ₗ[ℤ_[p][G]] P' :=
    (TauCeti.Representation.ofModule'AsModuleEquiv P').toLinearMap.comp r₀_rep
  let u : P' →ₗ[ℤ_[p][G]] P' := r₀.comp iL
  have hu_mod : ∀ y : P', y - u y ∈ IsLocalRing.maximalIdeal ℤ_[p] • (⊤ : Submodule ℤ_[p] P') := by
    intro y
    have hdiff : ∀ ψ : Module.Dual ℤ_[p] P',
        PadicInt.toZMod (ψ (u y - y)) = 0 := fun ψ ↦ by
      rw [LinearMap.map_sub, map_sub, sub_eq_zero]
      have hlhs := LinearMap.congr_fun hsDual (ρP'.dual.asModuleEquiv.symm ψ)
      have hpt := LinearMap.congr_fun ((quotientPrimeRep p ρL).dual.asModuleEquiv.congr_arg hlhs)
        (QuotientModP.mk p (ρL.asModuleEquiv (iL y)))
      dsimp only [LinearMap.comp_apply] at hpt
      have hu_eq : u y =
          ρP'.asModuleEquiv (r₀_rep (ρL.asModuleEquiv.symm (ρL.asModuleEquiv (iL y)))) := by
        rw [ρL.asModuleEquiv.symm_apply_apply]
        change (TauCeti.Representation.ofModule'AsModuleEquiv P') (r₀_rep (iL y)) =
          ρP'.asModuleEquiv (r₀_rep (iL y))
        rw [TauCeti.Representation.ofModule'AsModuleEquiv_apply]
        rfl
      have hLHS_eq : ((quotientPrimeRep p ρL).dual.asModuleEquiv
            (redDualL (sDual (ρP'.dual.asModuleEquiv.symm ψ))))
          (QuotientModP.mk p (ρL.asModuleEquiv (iL y))) = PadicInt.toZMod (ψ (u y)) := by
        dsimp only [redDualL]
        rw [dualQuotientRedMap_apply, ← hr₀_eval, ← hu_eq]
      have hRHS_eq : ((quotientPrimeRep p ρL).dual.asModuleEquiv
            (r_bar_dual_R (redDualP' (ρP'.dual.asModuleEquiv.symm ψ))))
          (QuotientModP.mk p (ρL.asModuleEquiv (iL y))) = PadicInt.toZMod (ψ y) := by
        change ((quotientPrimeRep p ρP').dual.asModuleEquiv
            (redDualP' (ρP'.dual.asModuleEquiv.symm ψ)))
            (r_bar_int (QuotientModP.mk p (ρL.asModuleEquiv (iL y)))) = _
        have hiq : (quotientPrimeRep p ρL).asModuleEquiv (qL (iL y)) =
            QuotientModP.mk p (ρL.asModuleEquiv (iL y)) := by
          dsimp only [qL]
          rw [asModuleCompHomLinearMap_apply]
          rfl
        have hiL' : qL (iL y) = i_bar (qP' y) := LinearMap.congr_fun hiL y
        have hqp : (quotientPrimeRep p ρP').asModuleEquiv (qP' y) = QuotientModP.mk p y := by
          dsimp only [qP', LinearMap.comp_apply]
          rw [asModuleCompHomLinearMap_apply]
          have heq_y : ρP'.asModuleEquiv
              ((TauCeti.Representation.ofModule'AsModuleEquiv P').symm y) = y :=
            (TauCeti.Representation.ofModule'AsModuleEquiv_apply P' _).symm.trans
              ((TauCeti.Representation.ofModule'AsModuleEquiv P').apply_symm_apply y)
          change QuotientModP.mk p (R := ℤ_[p])
            (ρP'.asModuleEquiv ((TauCeti.Representation.ofModule'AsModuleEquiv P').symm y)) = _
          rw [heq_y]
        have hr_eq : r_bar_int (QuotientModP.mk p (ρL.asModuleEquiv (iL y))) =
            QuotientModP.mk p y := by
          rw [← hiq, hiL']
          have hri := LinearMap.congr_fun hr_bar_i_bar (qP' y)
          change (quotientPrimeRep p ρP').asModuleEquiv ((r_bar.comp i_bar) (qP' y)) = _
          rw [hri, LinearMap.id_apply, hqp]
        rw [hr_eq]; dsimp only [redDualP']
        rw [dualQuotientRedMap_apply, ρP'.dual.asModuleEquiv.apply_symm_apply]
      rw [← hLHS_eq, hpt, hRHS_eq]
    let bP := Module.finBasis ℤ_[p] P'
    have hex : ∀ k : Fin (Module.finrank ℤ_[p] P'),
        ∃ c : ℤ_[p], (p : ℤ_[p]) * c = bP.repr (u y - y) k := fun k ↦ by
      have h0 := hdiff (bP.coord k)
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton, dvd_def] at h0
      obtain ⟨c, hc⟩ := h0; exact ⟨c, hc.symm⟩
    choose c hc using hex
    have hcomb : (p : ℤ_[p]) • (∑ k, c k • bP k) = u y - y := by
      rw [Finset.smul_sum]
      calc ∑ k, (p : ℤ_[p]) • (c k • bP k)
          = ∑ k, ((p : ℤ_[p]) * c k) • bP k := Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
        _ = ∑ k, bP.repr (u y - y) k • bP k := Finset.sum_congr rfl fun k _ ↦ by rw [hc k]
        _ = u y - y := bP.sum_repr (u y - y)
    rw [PadicInt.maximalIdeal_eq_span_p, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨-(∑ k, c k • bP k), trivial, ?_⟩
    rw [smul_neg, hcomb, neg_sub]
  have : Module.Finite ℤ_[p] ℤ_[p][G] := .of_basis (MonoidAlgebra.basis G ℤ_[p])
  have : IsNoetherian ℤ_[p][G] P' := isNoetherian_of_tower ℤ_[p] inferInstance
  let uEquiv := LinearEquiv.ofBijective u <|
    IsNoetherian.bijective_of_surjective_endomorphism u fun x ↦
      Submodule.le_of_le_smul_of_le_jacobson (N := LinearMap.range (u.restrictScalars ℤ_[p]))
        Module.Finite.fg_top (IsLocalRing.ringJacobson_eq_maximalIdeal ℤ_[p]).ge
        (fun y _ ↦ by
          rw [← add_sub_cancel (u y) y]; exact Submodule.add_mem_sup ⟨y, rfl⟩ (hu_mod y))
        (Submodule.mem_top : x ∈ ⊤)
  let r : ρL.asModule →ₗ[ℤ_[p][G]] P' := uEquiv.symm.toLinearMap.comp r₀
  have hri : r.comp iL = LinearMap.id := LinearMap.ext fun y ↦ by
    change uEquiv.symm (u y) = y; exact uEquiv.symm_apply_apply y
  let K := LinearMap.ker r
  let _ : Module ℤ_[p] K := inferInstance
  let _ : IsScalarTower ℤ_[p] ℤ_[p][G] K := inferInstance
  have hK_fin : Module.Finite ℤ_[p] K := by
    have : Module.Finite ℤ_[p] ρL.asModule := Module.Finite.equiv ρL.asModuleEquiv.symm
    have hNoeth : IsNoetherian ℤ_[p] ρL.asModule :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ_[p] ρL.asModule
    have hfg : (K.restrictScalars ℤ_[p]).FG := IsNoetherian.noetherian (K.restrictScalars ℤ_[p])
    exact Module.Finite.iff_fg.mpr hfg
  have hK_free : Module.Free ℤ_[p] K :=
    have : Module.Free ℤ_[p] ρL.asModule := Module.Free.of_equiv ρL.asModuleEquiv.symm
    have : Module.IsTorsionFree ℤ_[p] ρL.asModule := inferInstance
    have : Module.IsTorsionFree ℤ_[p] K := inferInstance
    Module.free_of_finite_type_torsion_free'
  let eSplit : ρL.asModule ≃ₗ[ℤ_[p][G]] K × P' :=
    LinearEquiv.ofLinearMap
      { toFun := fun x ↦ (⟨x - iL (r x), by
          change r (x - iL (r x)) = 0
          rw [map_sub, show r (iL (r x)) = r x from LinearMap.congr_fun hri (r x), sub_self]⟩, r x)
        map_add' := fun x y ↦ by ext <;> simp [map_add]; abel
        map_smul' := fun a x ↦ by
          ext
          · change a • x - iL (r (a • x)) = a • (x - iL (r x))
            simp [map_smul, smul_sub]
          · simp [map_smul] }
      { toFun := fun p ↦ p.1.1 + iL p.2
        map_add' := fun _ _ ↦ by simp [map_add]; abel
        map_smul' := fun _ _ ↦ by simp [smul_add, map_smul] }
      (LinearMap.ext fun p ↦ by
        rcases p with ⟨⟨k, hk⟩, y⟩
        have hrk : r k = 0 := hk
        have hry : r (k + iL y) = y := by
          rw [map_add, hrk, zero_add]; exact LinearMap.congr_fun hri y
        ext
        · change k + iL y - iL (r (k + iL y)) = k
          rw [hry, add_sub_cancel_right]
        · exact hry)
      (LinearMap.ext fun x ↦ by simp)
  let ρK := Representation.ofModule' (k := ℤ_[p]) (G := G) K
  let ρKP := ρK.prod ρP'
  let eL_KP : ρL.Equiv ρKP :=
    TauCeti.Representation.equivOfAsModuleLinearEquiv
      (eSplit.trans ((TauCeti.Representation.ofModule'AsModuleEquiv K).symm.prodCongr
        (TauCeti.Representation.ofModule'AsModuleEquiv P').symm) |>.trans
        (ρK.prodAsModuleEquiv ρP').symm)
  let eQuot_KP := quotientPrimeRepEquivOfEquiv' (p := p) eL_KP
  have eQuot_split : Rep.of (quotientPrimeRep p ρKP) ≅
      Rep.of (quotientPrimeRep p ρK) ⊞ Rep.of (quotientPrimeRep p ρP') :=
    quotientModPBiprodIso ρK ρP'
  have hP'_iso : Rep.of (quotientPrimeRep p ρP') ≅ P :=
    Rep.mkIso (TauCeti.Representation.equivOfAsModuleLinearEquiv eP')
  have hCancel : P ⊞ Rep.of (quotientPrimeRep p ρK) ≅ P ⊞ M_np :=
    biprod.mapIso hP'_iso.symm (Iso.refl _) ≪≫
      biprod.braiding (Rep.of (quotientPrimeRep p ρP')) (Rep.of (quotientPrimeRep p ρK)) ≪≫
      eQuot_split.symm ≪≫ (Rep.mkIso eQuot_KP).symm ≪≫ e ≪≫ biprod.braiding M_np P
  obtain ⟨eK_Mnp⟩ := Rep.nonempty_iso_right_of_biprod_iso hCancel
  rw [liftsToPadicInt_def]
  exact ⟨K, inferInstance, inferInstance, hK_free, hK_fin, ρK,
    (isoRep_iff_repIso _ _).mpr ⟨eK_Mnp⟩⟩

private lemma repIndQuotientIso {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (N : Subgroup G) (W_N : Type) [AddCommGroup W_N] [Module ℤ_[p] W_N]
    [Module.Free ℤ_[p] W_N] [Module.Finite ℤ_[p] W_N] (ρWN : Representation ℤ_[p] N W_N) :
    let L := (Rep.ind N.subtype (Rep.of ρWN)).V
    Module.Free ℤ_[p] L ∧ Module.Finite ℤ_[p] L ∧
      Nonempty (Rep.of (quotientPrimeRep p (Rep.ind N.subtype (Rep.of ρWN)).ρ) ≅
        Rep.ind N.subtype (Rep.of (quotientPrimeRep p ρWN))) := by
  classical
  let _ : N.FiniteIndex := inferInstance
  let LRep := Rep.ind N.subtype (Rep.of ρWN)
  let Q := Quotient (QuotientGroup.rightRel N)
  let eL_pi : LRep.V ≃ₗ[ℤ_[p]] (Q → W_N) := TauCeti.Rep.indSubtypeEquivPi (Rep.of ρWN)
  have hFree : Module.Free ℤ_[p] LRep.V := Module.Free.of_equiv eL_pi.symm
  have hFin : Module.Finite ℤ_[p] LRep.V := Module.Finite.equiv eL_pi.symm
  refine ⟨hFree, hFin, ⟨?_⟩⟩
  let QRep := Rep.ind N.subtype (Rep.of (quotientPrimeRep p ρWN))
  let eQ_pi : QRep.V ≃ₗ[ZMod p] (Q → QuotientModP p ℤ_[p] W_N) :=
    TauCeti.Rep.indSubtypeEquivPi (Rep.of (quotientPrimeRep p ρWN))
  let ρtrivL : Representation ℤ_[p] Unit LRep.V := Representation.trivial ℤ_[p] Unit LRep.V
  let ρtrivPi : Representation ℤ_[p] Unit (Q → W_N) := Representation.trivial ℤ_[p] Unit _
  let eRepL : ρtrivL.Equiv ρtrivPi :=
    Representation.Equiv.mk eL_pi fun _ ↦ LinearMap.ext fun _ ↦ rfl
  let eQuotPi : QuotientModP p ℤ_[p] LRep.V ≃ₗ[ZMod p] (Q → QuotientModP p ℤ_[p] W_N) :=
    (quotientPrimeRepEquivOfEquiv' (p := p) eRepL).toLinearEquiv.trans
      (quotientModPPiEquiv (p := p) (R := ℤ_[p]) (fun _ : Q ↦ W_N))
  let eFinal : QuotientModP p ℤ_[p] LRep.V ≃ₗ[ZMod p] QRep.V := eQuotPi.trans eQ_pi.symm
  have heFinal_mk : ∀ x q, eQ_pi (eFinal (QuotientModP.mk p x)) q =
      QuotientModP.mk p (eL_pi x q) := fun x q ↦ by
    dsimp only [eFinal, LinearEquiv.trans_apply]
    rw [eQ_pi.apply_symm_apply]
    dsimp only [eQuotPi, LinearEquiv.trans_apply]
    rw [← quotientModPPiEquiv_mk (fun _ : Q ↦ W_N) (eL_pi x) q]
    exact congrArg
      (fun t ↦ quotientModPPiEquiv (p := p) (R := ℤ_[p]) (fun _ : Q ↦ W_N) t q)
      (quotientPrimeRepEquivOfEquiv'_mk (p := p) (R := ℤ_[p]) eRepL x)
  refine Rep.mkIso (Representation.Equiv.mk eFinal fun g ↦ LinearMap.ext fun y ↦ ?_)
  rcases QuotientModP.mk_surjective p y with ⟨x, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, quotientPrimeRep_apply_mk]
  apply eQ_pi.injective; ext1 q
  change eQ_pi (eFinal (QuotientModP.mk p (LRep.ρ g x))) q =
    eQ_pi (QRep.ρ g (eFinal (QuotientModP.mk p x))) q
  rw [heFinal_mk, TauCeti.Rep.indSubtypeEquivPi_ρ_apply, TauCeti.Rep.indSubtypeEquivPi_ρ_apply,
    heFinal_mk, quotientPrimeRep_apply_mk]

private lemma sylow_ti_normalizer_props {p : ℕ} {G : Type} [Group G]
    (S : Sylow p G)
    (hTI : ∀ T : Sylow p G, (T : Subgroup G) ≠ S → (S : Subgroup G) ⊓ (T : Subgroup G) = ⊥) :
    let N := Subgroup.normalizer (S : Set G)
    (∀ g ∉ N, (S : Subgroup G) ⊓ MulAut.conj g • (S : Subgroup G) = ⊥) ∧
    (∀ P ≤ (S : Subgroup G), P ≠ ⊥ →
      Subgroup.normalizer (P : Set G) ≤ N ∧
      (∀ g ∉ N, N ⊓ MulAut.conj g • P = ⊥)) := by
  intro N
  have hS_conj : ∀ g ∉ N, (S : Subgroup G) ⊓ MulAut.conj g • (S : Subgroup G) = ⊥ := by
    intro g hg
    have hne : ((g • S : Sylow p G) : Subgroup G) ≠ S := fun heq ↦ hg <| by
      rw [← Sylow.smul_eq_iff_mem_normalizer]; exact Sylow.ext heq
    simpa [Sylow.coe_subgroup_smul] using hTI (g • S) hne
  refine ⟨hS_conj, fun P hPS hPne ↦ ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩⟩
  · by_contra hgN
    have heq : MulAut.conj g • P = P := by
      ext x; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      have hx : g⁻¹ * x * g ∈ P ↔ g * (g⁻¹ * x * g) * g⁻¹ ∈ P := by
        simpa [mul_assoc] using Subgroup.mem_normalizer_iff.mp hg (g⁻¹ * x * g)
      have hconj : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
      rw [hconj] at hx
      simpa [MulAut.conj_apply] using hx
    have hbot : P = ⊥ := by
      apply le_bot_iff.mp
      calc P = P ⊓ MulAut.conj g • P := by rw [heq, inf_idem]
        _ ≤ (S : Subgroup G) ⊓ MulAut.conj g • (S : Subgroup G) := by
          rintro x ⟨hx₁, hx₂⟩
          refine ⟨hPS hx₁, ?_⟩
          change x ∈ MulAut.conj g • P at hx₂
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx₂
          change x ∈ MulAut.conj g • (S : Subgroup G)
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
          exact hPS hx₂
        _ = ⊥ := hS_conj g hgN
    exact hPne hbot
  · rw [eq_bot_iff]; intro x ⟨hxN, hxgP⟩
    have hxS : x ∈ MulAut.conj g • (S : Subgroup G) := by
      change x ∈ MulAut.conj g • P at hxgP
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hxgP
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      exact hPS hxgP
    have hp : IsPGroup p (Subgroup.zpowers x) :=
      ((S.isPGroup.map (MulAut.conj g).toMonoidHom).to_le
        (Subgroup.zpowers_le.mpr hxS))
    have hinf : Subgroup.zpowers x ⊓ N = Subgroup.zpowers x ⊓ S := hp.inf_normalizer_sylow S
    have hxS' : x ∈ S := by
      have : x ∈ Subgroup.zpowers x ⊓ N := ⟨Subgroup.mem_zpowers x, hxN⟩
      rw [hinf] at this; exact this.2
    have hbot : x ∈ (S : Subgroup G) ⊓ MulAut.conj g • (S : Subgroup G) := ⟨hxS', hxS⟩
    rw [hS_conj g hg] at hbot; exact hbot

private noncomputable def repBiprodEquivProd {k G : Type} [CommRing k] [Group G]
    (A B : Rep.{0} k G) [HasBinaryBiproduct A B] :
    ↑(A ⊞ B) ≃ₗ[k] (A × B) where
  toFun z := ((biprod.fst : A ⊞ B ⟶ A).hom z, (biprod.snd : A ⊞ B ⟶ B).hom z)
  map_add' _ _ := by ext1 <;> simp
  map_smul' _ _ := by ext1 <;> simp
  invFun p := (biprod.inl : A ⟶ A ⊞ B).hom p.1 + (biprod.inr : B ⟶ A ⊞ B).hom p.2
  left_inv z := by
    have h := congrArg (fun f : A ⊞ B ⟶ A ⊞ B ↦ f.hom z)
      (biprod.total : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (A ⊞ B))
    exact h
  right_inv p := by
    rcases p with ⟨a, b⟩
    have h1 := congrArg (fun f : A ⟶ A ↦ f.hom a)
      (biprod.inl_fst : (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.fst = 𝟙 A)
    have h2 := congrArg (fun f : B ⟶ A ↦ f.hom b)
      (biprod.inr_fst : (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.fst = 0)
    have h3 := congrArg (fun f : A ⟶ B ↦ f.hom a)
      (biprod.inl_snd : (biprod.inl : A ⟶ A ⊞ B) ≫ biprod.snd = 0)
    have h4 := congrArg (fun f : B ⟶ B ↦ f.hom b)
      (biprod.inr_snd : (biprod.inr : B ⟶ A ⊞ B) ≫ biprod.snd = 𝟙 B)
    ext1
    · change (biprod.fst : A ⊞ B ⟶ A).hom
        ((biprod.inl : A ⟶ A ⊞ B).hom a + (biprod.inr : B ⟶ A ⊞ B).hom b) = a
      rw [map_add]
      exact congrArg₂ (· + ·) h1 h2 |>.trans (add_zero a)
    · change (biprod.snd : A ⊞ B ⟶ B).hom
        ((biprod.inl : A ⟶ A ⊞ B).hom a + (biprod.inr : B ⟶ A ⊞ B).hom b) = b
      rw [map_add]
      exact congrArg₂ (· + ·) h3 h4 |>.trans (zero_add b)

private lemma liftsToPadicInt_of_ti_sylow_type0 {p : ℕ} [Fact p.Prime] {G V : Type} [Group G]
    [Finite G] (S : Sylow p G)
    (hTI : ∀ T : Sylow p G, (T : Subgroup G) ≠ S → (S : Subgroup G) ⊓ (T : Subgroup G) = ⊥)
    [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V)
    (hN : LiftsToPadicInt p (ρ.comp (Subgroup.normalizer (S : Set G)).subtype)) :
    LiftsToPadicInt p ρ := by
  classical
  let _ := Abelian.hasFiniteBiproducts (C := Rep.{0} (ZMod p) G)
  let _ := hasBinaryBiproducts_of_finite_biproducts (C := Rep.{0} (ZMod p) G)
  let _ := Abelian.hasFiniteBiproducts (C := Rep.{0} (ZMod p) (Subgroup.normalizer (S : Set G)))
  let _ := hasBinaryBiproducts_of_finite_biproducts
    (C := Rep.{0} (ZMod p) (Subgroup.normalizer (S : Set G)))
  let N := Subgroup.normalizer (S : Set G)
  rw [liftsToPadicInt_def] at hN
  obtain ⟨W_N, _, _, _, _, ρWN, hIsoWN⟩ := hN
  let M : Rep.{0} (ZMod p) G := Rep.of ρ
  obtain ⟨m, B, hB_ind, hB_fin, _, ⟨eM⟩⟩ := Rep.exists_indecomposable_iso_biproduct_of_field M
  have hN_props := sylow_ti_normalizer_props S hTI
  let Z0 : Rep.{0} (ZMod p) G := Rep.of (Representation.trivial (ZMod p) G PUnit)
  have hZ0_proj : Projective Z0 := by
    refine ⟨fun {A B'} f e _ ↦ ⟨0, ?_⟩⟩
    ext1; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x
    rw [show x = 0 from Subsingleton.elim x 0]; simp
  have hZ0_lifts : LiftsToPadicInt p Z0.ρ := by
    rw [liftsToPadicInt_def]
    have hsub : Subsingleton (QuotientModP p ℤ_[p] PUnit) := ⟨fun a b ↦ by
      rcases QuotientModP.mk_surjective p a with ⟨_, rfl⟩
      rcases QuotientModP.mk_surjective p b with ⟨_, rfl⟩; rfl⟩
    let e0 : QuotientModP p ℤ_[p] PUnit ≃ₗ[ZMod p] Z0 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ hsub.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
      Representation.trivial ℤ_[p] G PUnit, (isoRep_iff _ _).mpr ⟨e0, fun _ _ ↦
        Subsingleton.elim _ _⟩⟩
  let B_np (i : Fin m) : Rep.{0} (ZMod p) G := if Projective (B i) then Z0 else B i
  let B_proj (i : Fin m) : Rep.{0} (ZMod p) G := if Projective (B i) then B i else Z0
  have hB_proj_lifts : ∀ i, LiftsToPadicInt p (B_proj i).ρ := fun i ↦ by
    by_cases hp : Projective (B i)
    · have e_i : B_proj i ≅ B i := eqToIso (by simp [B_proj, hp])
      let _ : Module.Finite (ZMod p) (B i) := hB_fin i
      let E := Rep.equivalenceModuleMonoidAlgebra.{0} (k := ZMod p) (G := G)
      have : Module.Projective (ZMod p)[G] (B i).ρ.asModule :=
        (IsProjective.iff_projective _).mpr ((E.map_projective_iff (B i)).mpr hp)
      exact (LiftsToPadicInt.congr ((isoRep_iff_repIso _ _).mpr ⟨e_i⟩)).mpr
        (liftsToPadicInt_of_projective (B i).ρ)
    · have e_i : B_proj i ≅ Z0 := eqToIso (by simp [B_proj, hp])
      exact (LiftsToPadicInt.congr ((isoRep_iff_repIso _ _).mpr ⟨e_i⟩)).mpr hZ0_lifts
  have hComp : ∀ i : Fin m, ∃ P_i : Rep.{0} (ZMod p) G,
      Module.Finite (ZMod p) P_i ∧ Projective P_i ∧
      Nonempty (Rep.ind N.subtype (Rep.res N.subtype (B i)) ≅ B_np i ⊞ P_i) := fun i ↦ by
    by_cases hp : Projective (B i)
    · have e_np : B_np i ≅ Z0 := eqToIso (by simp [B_np, hp])
      let _ : Module.Finite (ZMod p) (B i) := hB_fin i
      have hresP : Projective (Rep.res N.subtype (B i)) :=
        (Rep.resCoindAdjunction (ZMod p) N.subtype).map_projective (B i) hp
      have hindP : Projective (Rep.ind N.subtype (Rep.res N.subtype (B i))) :=
        projective_ind N (Rep.res N.subtype (B i))
      have : Module.Finite (ZMod p) (Rep.ind N.subtype (Rep.res N.subtype (B i))) :=
        TauCeti.Rep.finiteDimensional_ind (Rep.res N.subtype (B i))
      have eSplit0 : Rep.ind N.subtype (Rep.res N.subtype (B i)) ≅
          Z0 ⊞ Rep.ind N.subtype (Rep.res N.subtype (B i)) :=
        ⟨biprod.inr, biprod.snd, biprod.inr_snd, by
          apply biprod.hom_ext'
          · ext1; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x
            rw [show x = 0 from Subsingleton.elim x 0]; simp
          · simp⟩
      exact ⟨Rep.ind N.subtype (Rep.res N.subtype (B i)), inferInstance, hindP,
        ⟨eSplit0 ≪≫ biprod.mapIso e_np.symm (Iso.refl _)⟩⟩
    · have e_np : B_np i ≅ B i := eqToIso (by simp [B_np, hp])
      let _ : Module.Finite (ZMod p) (B i) := hB_fin i
      obtain ⟨Q, hQ⟩ := Rep.exists_isGreenVertex (hB_ind i)
      have hQp : IsPGroup p Q := hQ.isPGroup p
      obtain ⟨T, hQT⟩ := hQp.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G T S
      let P_i : Subgroup G := MulAut.conj g • Q
      have hP_le : P_i ≤ S := by
        calc P_i = MulAut.conj g • Q := rfl
          _ ≤ MulAut.conj g • (T : Subgroup G) := by
            intro x hx
            rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx ⊢
            exact hQT hx
          _ = ((g • T : Sylow p G) : Subgroup G) := (Sylow.coe_subgroup_smul).symm
          _ = S := by rw [hg]
      have hP_vtx : (B i).IsGreenVertex P_i :=
        (hQ.iff_isConjugate_of_field).mpr ⟨g, rfl⟩
      have hP_ne : P_i ≠ ⊥ := fun hbot ↦ hp
        ((Rep.isGreenVertex_bot_iff_projective_of_field (hB_ind i)).mp (hbot ▸ hP_vtx))
      obtain ⟨hPN, hN_ti⟩ := hN_props.2 P_i hP_le hP_ne
      obtain ⟨W_i, Y_i, hW_fin, hY_fin, ⟨eRes⟩, hCorr, _, _, hY_proj⟩ :=
        Rep.exists_greenCorrespondent_res_projective_of_ti hPN hP_ne hN_ti hP_vtx
      have hP_ti : ∀ x ∉ N, P_i ⊓ MulAut.conj x • P_i = ⊥ := fun x hx ↦
        le_bot_iff.mp ((inf_le_inf hP_le (fun z hz ↦ by
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hz ⊢
          exact hP_le hz)).trans (hN_props.1 x hx).le)
      obtain ⟨U'_i, X_i, hU'_fin, hX_fin, ⟨eInd⟩, hCorr', _, hX_proj⟩ :=
        Rep.exists_greenCorrespondent_ind_projective_of_ti hPN hP_ne hP_ti hCorr.isGreenVertex_right
      obtain ⟨eU'⟩ := hCorr'.nonempty_iso_left hPN hCorr
      have hind_Y : Projective (Rep.ind N.subtype Y_i) := @projective_ind _ _ _ _ N Y_i hY_proj
      have hfin_ind_Y : Module.Finite (ZMod p) (Rep.ind N.subtype Y_i) :=
        TauCeti.Rep.finiteDimensional_ind Y_i
      let S_i : Rep.{0} (ZMod p) G := X_i ⊞ Rep.ind N.subtype Y_i
      have hfin_S_i : Module.Finite (ZMod p) S_i :=
        Module.Finite.equiv (repBiprodEquivProd X_i (Rep.ind N.subtype Y_i)).symm
      have : PreservesBinaryBiproducts (Rep.indFunctor (ZMod p) N.subtype) :=
        preservesBinaryBiproducts_of_preservesBiproducts _
      have hIso_full : Rep.ind N.subtype (Rep.res N.subtype (B i)) ≅
          B i ⊞ S_i :=
        (Rep.indFunctor (ZMod p) N.subtype).mapIso eRes ≪≫
          (Rep.indFunctor (ZMod p) N.subtype).mapBiprod W_i Y_i ≪≫
          biprod.mapIso (eInd ≪≫ biprod.mapIso eU' (Iso.refl X_i)) (Iso.refl _) ≪≫
          biprod.associator (B i) X_i (Rep.ind N.subtype Y_i)
      exact ⟨S_i, hfin_S_i, inferInstance,
        ⟨hIso_full ≪≫ biprod.mapIso e_np.symm (Iso.refl _)⟩⟩
  choose P_np hPnp_fin hPnp_proj hComp_iso using hComp
  let eComp (i : Fin m) := (hComp_iso i).some
  have hBip_split : ∀ i : Fin m, B i ≅ B_np i ⊞ B_proj i := fun i ↦ by
    by_cases hp : Projective (B i)
    · have e_np : B_np i ≅ Z0 := eqToIso (by simp [B_np, hp])
      have e_pr : B_proj i ≅ B i := eqToIso (by simp [B_proj, hp])
      have e0 : B i ≅ Z0 ⊞ B i := ⟨biprod.inr, biprod.snd, biprod.inr_snd, by
        apply biprod.hom_ext'
        · ext1; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x
          rw [show x = 0 from Subsingleton.elim x 0]; simp
        · simp⟩
      exact e0 ≪≫ biprod.mapIso e_np.symm e_pr.symm
    · have e_np : B_np i ≅ B i := eqToIso (by simp [B_np, hp])
      have e_pr : B_proj i ≅ Z0 := eqToIso (by simp [B_proj, hp])
      have e0 : B i ≅ B i ⊞ Z0 := ⟨biprod.inl, biprod.fst, biprod.inl_fst, by
        apply biprod.hom_ext'
        · simp
        · ext1; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x
          rw [show x = 0 from Subsingleton.elim x 0]; simp⟩
      exact e0 ≪≫ biprod.mapIso e_np.symm e_pr.symm
  have eM_split : M ≅ biproduct B_np ⊞ biproduct B_proj := by
    have eB_prod : biproduct B ≅ biproduct B_np ⊞ biproduct B_proj := by
      let iso1 : biproduct B ≅ biproduct (fun i ↦ B_np i ⊞ B_proj i) :=
        biproduct.mapIso hBip_split
      let iso2 : biproduct (fun i ↦ B_np i ⊞ B_proj i) ≅ biproduct B_np ⊞ biproduct B_proj :=
        ⟨biprod.lift (biproduct.map fun i ↦ biprod.fst) (biproduct.map fun i ↦ biprod.snd),
         biprod.desc (biproduct.map fun i ↦ biprod.inl) (biproduct.map fun i ↦ biprod.inr),
         by
           refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
           by_cases hij : i = j
           · subst hij; simp [biprod.total]
           · simp [hij],
         by
           apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
             refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_ <;>
             by_cases hij : i = j
           · subst hij; simp
           · simp [hij]
           · simp
           · simp
           · simp
           · simp
           · subst hij; simp
           · simp [hij]⟩
      exact iso1 ≪≫ iso2
    exact eM ≪≫ eB_prod
  have hBproj_lifts : LiftsToPadicInt p (biproduct B_proj).ρ :=
    liftsToPadicInt_of_forall_biproduct m B_proj (biproduct B_proj) (Iso.refl _) hB_proj_lifts
  have hBnp_lifts : LiftsToPadicInt p (biproduct B_np).ρ := by
    let F := Rep.resFunctor (k := ZMod p) N.subtype ⋙ Rep.indFunctor (ZMod p) N.subtype
    have : F.Additive := inferInstance
    let eF_bip : F.obj (biproduct B) ≅ biproduct (fun i ↦ F.obj (B i)) :=
      ⟨biproduct.lift fun i ↦ F.map (biproduct.π B i),
       biproduct.desc fun i ↦ F.map (biproduct.ι B i),
       by
         rw [biproduct.lift_desc]
         calc ∑ i : Fin m, F.map (biproduct.π B i) ≫ F.map (biproduct.ι B i)
             = ∑ i : Fin m, F.map (biproduct.π B i ≫ biproduct.ι B i) :=
                 Finset.sum_congr rfl fun i _ ↦ (F.map_comp _ _).symm
           _ = F.map (∑ i : Fin m, biproduct.π B i ≫ biproduct.ι B i) :=
                 (F.map_sum (fun i ↦ biproduct.π B i ≫ biproduct.ι B i) Finset.univ).symm
           _ = F.map (𝟙 (biproduct B)) := by rw [biproduct.total]
           _ = 𝟙 (F.obj (biproduct B)) := F.map_id _,
       by
         refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
         simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
           biproduct.ι_π, ← F.map_comp]
         by_cases hij : i = j
         · subst hij; simp [F.map_id]
         · simp [hij, F.map_zero]⟩
    have eF : F.obj M ≅ biproduct (fun i ↦ B_np i ⊞ P_np i) :=
      F.mapIso eM ≪≫ eF_bip ≪≫ biproduct.mapIso eComp
    have eBnpPnp : biproduct (fun i ↦ B_np i ⊞ P_np i) ≅ biproduct B_np ⊞ biproduct P_np :=
      ⟨biprod.lift (biproduct.map fun i ↦ biprod.fst) (biproduct.map fun i ↦ biprod.snd),
       biprod.desc (biproduct.map fun i ↦ biprod.inl) (biproduct.map fun i ↦ biprod.inr),
       by
         refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
         by_cases hij : i = j
         · subst hij; simp [biprod.total]
         · simp [hij],
       by
         apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
           refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_ <;>
           by_cases hij : i = j
         · subst hij; simp
         · simp [hij]
         · simp
         · simp
         · simp
         · simp
         · subst hij; simp
         · simp [hij]⟩
    have hPnp_proj' : Projective (biproduct P_np) := by
      refine ⟨fun {X Y} f e _ ↦ ?_⟩
      refine ⟨biproduct.desc fun i ↦ Projective.factorThru (biproduct.ι P_np i ≫ f) e, ?_⟩
      refine biproduct.hom_ext' _ _ fun i ↦ ?_
      rw [biproduct.ι_desc_assoc, Projective.factorThru_comp]
    have hPnp_fin' : Module.Finite (ZMod p) (biproduct P_np : Rep.{0} (ZMod p) G) := by
      let ePi := biproductIsoPi m P_np
      have : Module.Finite (ZMod p) (∀ i : Fin m, P_np i) := Module.Finite.pi
      let eLin : ↑(biproduct P_np) ≃ₗ[ZMod p] (∀ i : Fin m, P_np i) :=
        { toFun := ePi.hom.hom.toLinearMap
          map_add' := fun _ _ ↦ map_add _ _ _
          map_smul' := fun _ _ ↦ map_smul _ _ _
          invFun := ePi.inv.hom.toLinearMap
          left_inv := fun x ↦ LinearMap.congr_fun
            (congrArg (fun φ : biproduct P_np ⟶ biproduct P_np ↦ (Rep.Hom.hom φ).toLinearMap)
              ePi.hom_inv_id) x
          right_inv := fun x ↦ LinearMap.congr_fun
            (congrArg (fun φ ↦ (Rep.Hom.hom φ).toLinearMap) ePi.inv_hom_id) x }
      exact Module.Finite.equiv eLin.symm
    obtain ⟨hFree, hFin, ⟨eIndQuot⟩⟩ := repIndQuotientIso N W_N ρWN
    let LRep := Rep.ind N.subtype (Rep.of ρWN)
    let eWN_iso : Rep.of (quotientPrimeRep p ρWN) ≅ Rep.res N.subtype M :=
      Rep.mkIso ((isoRep_def _ _).mp hIsoWN).some
    have eQuot_final : Rep.of (quotientPrimeRep p LRep.ρ) ≅ biproduct B_np ⊞ biproduct P_np :=
      eIndQuot ≪≫ (Rep.indFunctor (ZMod p) N.subtype).mapIso eWN_iso ≪≫ eF ≪≫ eBnpPnp
    exact exists_lattice_complement_of_quotient_iso_prod LRep.ρ (biproduct B_np) (biproduct P_np)
      eQuot_final
  have hProd_lifts : LiftsToPadicInt p (biproduct B_np ⊞ biproduct B_proj).ρ :=
    liftsToPadicInt_prod (biproduct B_np) (biproduct B_proj) hBnp_lifts hBproj_lifts
  exact (LiftsToPadicInt.congr ((isoRep_iff_repIso _ _).mpr ⟨eM_split⟩)).mpr hProd_lifts

end GreenCorHelpers

section PublicTheorems

/-- **Green correspondence lifting theorem (`\label{CorGreen}`, `LiftingRepresentations.tex`,
lines 276--278):** Let $G$ be a finite group, $S \in \mathrm{Syl}_p(G)$ a trivial-intersection
Sylow $p$-subgroup ($S \cap T = 1$ for all $T \in \mathrm{Syl}_p(G)$ with $T \ne S$), and
$H := N_G(S)$. An $\mathbb{F}_p G$-module $V$ lifts to a $\mathbb{Z}_p G$-module if and only if
$V|_H$ lifts to a $\mathbb{Z}_p H$-module. -/
theorem liftsToPadicInt_iff_res_normalizer_of_ti_sylow {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (S : Sylow p G)
    (hTI : ∀ T : Sylow p G, (T : Subgroup G) ≠ S → (S : Subgroup G) ⊓ (T : Subgroup G) = ⊥)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) :
    LiftsToPadicInt p ρ ↔ LiftsToPadicInt p (ρ.comp (Subgroup.normalizer (S : Set G)).subtype) := by
  let N := Subgroup.normalizer (S : Set G)
  constructor
  · intro h
    rw [liftsToPadicInt_def] at h ⊢
    obtain ⟨W, _, _, _, _, ρW, hIso⟩ := h
    refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance,
      ρW.comp N.subtype, ?_⟩
    obtain ⟨e⟩ := (isoRep_def _ _).mp hIso
    rw [isoRep_def]
    refine ⟨Representation.Equiv.mk e.toLinearEquiv fun ⟨g, hg⟩ ↦ LinearMap.ext fun x ↦ ?_⟩
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    change e (quotientPrimeRep p (ρW.comp N.subtype) ⟨g, hg⟩ (QuotientModP.mk p w)) =
      (ρ.comp N.subtype) ⟨g, hg⟩ (e (QuotientModP.mk p w))
    rw [quotientPrimeRep_apply_mk, MonoidHom.comp_apply, Subgroup.coe_subtype]
    have he := LinearMap.congr_fun (e.isIntertwining' g) (QuotientModP.mk p w)
    simpa [quotientPrimeRep_apply_mk] using he
  · intro hN
    have hV_fin : Module.Finite (ZMod p) V := by
      rw [liftsToPadicInt_def] at hN
      obtain ⟨W_N, _, _, _, _, ρWN, hIsoWN⟩ := hN
      obtain ⟨e⟩ := (isoRep_def _ _).mp hIsoWN
      have : Module.Finite (ZMod p) (QuotientModP p ℤ_[p] W_N) :=
        moduleFinite_quotientModP_of_free W_N
      exact Module.Finite.equiv e.toLinearEquiv
    obtain ⟨G₀, hG₀, hFin₀, ⟨eG⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
    let d := Module.finrank (ZMod p) V
    let eV : V ≃ₗ[ZMod p] (Fin d → ZMod p) := (Module.finBasis (ZMod p) V).equivFun
    let ρ₀ : Representation (ZMod p) G₀ (Fin d → ZMod p) :=
      { toFun := fun g₀ ↦ eV.toLinearMap ∘ₗ ρ (eG.symm g₀) ∘ₗ eV.symm.toLinearMap
        map_one' := by ext v i; simp
        map_mul' := fun g₁ g₂ ↦ by ext v i; simp [map_mul] }
    let eRep : ρ.Equiv (ρ₀.comp eG.toMonoidHom) :=
      Representation.Equiv.mk eV fun g ↦ by ext v; simp [ρ₀]
    have hIso : IsoRep ρ (ρ₀.comp eG.toMonoidHom) := (isoRep_def _ _).mpr ⟨eRep⟩
    let S₀ : Sylow p G₀ :=
      { toSubgroup := (S : Subgroup G).map eG.toMonoidHom
        maximal_isPGroup := by
          refine ⟨S.isPGroup.map eG.toMonoidHom, fun Q hQ hSQ ↦ ?_⟩
          have hker : eG.toMonoidHom.ker = ⊥ :=
            eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (eG.injective (by simpa using hx))
          have hbot : IsPGroup p (⊥ : Subgroup G) := fun x ↦
            ⟨0, by simp [Subsingleton.elim x 1]⟩
          have hcomap : (Q.comap eG.toMonoidHom : Subgroup G) ≤ S :=
            S.maximal_isPGroup.le_of_ge
              (hQ.comap_of_ker_isPGroup eG.toMonoidHom (by rw [hker]; exact hbot))
              (by rwa [← Subgroup.map_le_iff_le_comap])
          intro x hx
          have hmem : eG.symm x ∈ S := hcomap (by simpa using hx)
          exact ⟨eG.symm x, hmem, by simp⟩ }
    have hTI₀ : ∀ T₀ : Sylow p G₀, (T₀ : Subgroup G₀) ≠ S₀ →
        (S₀ : Subgroup G₀) ⊓ (T₀ : Subgroup G₀) = ⊥ := by
      intro T₀ hne
      let T : Sylow p G :=
        { toSubgroup := (T₀ : Subgroup G₀).comap eG.toMonoidHom
          maximal_isPGroup := by
            have hker : eG.toMonoidHom.ker = ⊥ :=
              eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (eG.injective (by simpa using hx))
            have hbot : IsPGroup p (⊥ : Subgroup G) := fun x ↦
              ⟨0, by simp [Subsingleton.elim x 1]⟩
            refine ⟨T₀.isPGroup.comap_of_ker_isPGroup eG.toMonoidHom
              (by rw [hker]; exact hbot), fun Q hQ hTQ ↦ ?_⟩
            have hmap : (Q.map eG.toMonoidHom : Subgroup G₀) ≤ T₀ :=
              T₀.maximal_isPGroup.le_of_ge (hQ.map eG.toMonoidHom)
                (fun y hy ↦ ⟨eG.symm y, hTQ (by simpa using hy), by simp⟩)
            intro x hx
            exact hmap ⟨x, hx, rfl⟩ }
      have hTne : (T : Subgroup G) ≠ S := fun heq ↦ hne <| by
        ext x; change x ∈ (T₀ : Subgroup G₀) ↔ x ∈ (S : Subgroup G).map eG.toMonoidHom
        rw [← heq]
        exact ⟨fun hx ↦ ⟨eG.symm x,
            by change eG.toMonoidHom (eG.symm x) ∈ (T₀ : Subgroup G₀); simpa using hx,
            by simp⟩,
          fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy⟩
      rw [eq_bot_iff]; intro x ⟨hxS₀, hxT₀⟩
      have hbot : eG.symm x ∈ (S : Subgroup G) ⊓ (T : Subgroup G) :=
        ⟨by obtain ⟨y, hy, rfl⟩ := hxS₀; simpa using hy, by simpa [T] using hxT₀⟩
      rw [hTI T hTne, Subgroup.mem_bot] at hbot
      exact eG.symm.injective (by simpa using hbot)
    let N₀ := Subgroup.normalizer (S₀ : Set G₀)
    have hN₀_eq : N₀ = N.map eG.toMonoidHom := by
      ext g₀; rw [Subgroup.mem_map]
      constructor
      · intro hg₀
        refine ⟨eG.symm g₀, Subgroup.mem_normalizer_iff.mpr fun h ↦ ?_, by simp⟩
        have hh₀ := Subgroup.mem_normalizer_iff.mp hg₀ (eG h)
        constructor
        · intro hh
          have hmem : eG h ∈ S₀ := ⟨h, hh, rfl⟩
          obtain ⟨y, hyS, hy_eq⟩ := hh₀.mp hmem
          have hyeq : y = eG.symm g₀ * h * (eG.symm g₀)⁻¹ := by
            apply eG.injective
            change eG y = _ at hy_eq
            rw [hy_eq, map_mul, map_mul, map_inv, eG.apply_symm_apply]
          exact hyeq ▸ hyS
        · intro hconj
          have hmem : g₀ * eG h * g₀⁻¹ ∈ S₀ :=
            ⟨eG.symm g₀ * h * (eG.symm g₀)⁻¹, hconj, by simp⟩
          obtain ⟨y, hyS, hy_eq⟩ := hh₀.mpr hmem
          exact eG.injective hy_eq ▸ hyS
      · rintro ⟨g, hg, rfl⟩
        refine Subgroup.mem_normalizer_iff.mpr fun h₀ ↦ ?_
        obtain ⟨h, rfl⟩ := eG.surjective h₀
        have hh := Subgroup.mem_normalizer_iff.mp hg h
        simpa [S₀, Subgroup.mem_map, ← map_mul, ← map_inv] using hh
    let eN : N ≃* N₀ := (eG.subgroupMap N).trans (MulEquiv.subgroupCongr hN₀_eq.symm)
    have hN₀ : LiftsToPadicInt p (ρ₀.comp N₀.subtype) := by
      have hres_iso : IsoRep (ρ.comp N.subtype) ((ρ₀.comp N₀.subtype).comp eN.toMonoidHom) := by
        rw [isoRep_iff]
        refine ⟨eV, fun n v ↦ ?_⟩
        have hcomp : eG (n : G) = (eN n : G₀) := rfl
        have hcomp' : eG.symm (eN n : G₀) = (n : G) := eG.symm_apply_eq.mpr hcomp.symm
        simp [ρ₀, hcomp']
      have h1 : LiftsToPadicInt p ((ρ₀.comp N₀.subtype).comp eN.toMonoidHom) :=
        (LiftsToPadicInt.congr hres_iso).mp hN
      exact (liftsToPadicInt_comp_mulEquiv_iff eN (ρ₀.comp N₀.subtype)).mp h1
    have hL₀ : LiftsToPadicInt p ρ₀ := liftsToPadicInt_of_ti_sylow_type0 S₀ hTI₀ ρ₀ hN₀
    have hL₀' : LiftsToPadicInt p (ρ₀.comp eG.toMonoidHom) :=
      (liftsToPadicInt_comp_mulEquiv_iff eG ρ₀).mpr hL₀
    exact (LiftsToPadicInt.congr hIso).mpr hL₀'

/-- **Green correspondence lifting corollary over $\mathbb{Q}_p$**: under the hypotheses of
`liftsToPadicInt_iff_res_normalizer_of_ti_sylow`, if $V|_H$ lifts to $\mathbb{Z}_p H$, then $V$
lifts to $\mathbb{Q}_p G$. -/
theorem liftsToPadic_of_res_normalizer_liftsToPadicInt {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (S : Sylow p G)
    (hTI : ∀ T : Sylow p G, (T : Subgroup G) ≠ S → (S : Subgroup G) ⊓ (T : Subgroup G) = ⊥)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (hN : LiftsToPadicInt p (ρ.comp (Subgroup.normalizer (S : Set G)).subtype)) :
    LiftsToPadic p ρ :=
  liftsToPadic_of_liftsToPadicInt
    ((liftsToPadicInt_iff_res_normalizer_of_ti_sylow S hTI ρ).mpr hN)

/-- **Green correspondence lifting corollary modulo $p^s$**: under the hypotheses of
`liftsToPadicInt_iff_res_normalizer_of_ti_sylow`, if $V|_H$ lifts to $\mathbb{Z}_p H$, then $V$
lifts to $(\mathbb{Z}/p^s\mathbb{Z})G$ for all $s \ge 1$. -/
theorem liftsModPow_of_res_normalizer_liftsToPadicInt {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (S : Sylow p G)
    (hTI : ∀ T : Sylow p G, (T : Subgroup G) ≠ S → (S : Subgroup G) ⊓ (T : Subgroup G) = ⊥)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (ρ : Representation (ZMod p) G V)
    (hN : LiftsToPadicInt p (ρ.comp (Subgroup.normalizer (S : Set G)).subtype))
    (s : ℕ) (hs : 1 ≤ s) :
    LiftsModPow p s ρ :=
  liftsToPadicInt_implies_liftsModPow
    ((liftsToPadicInt_iff_res_normalizer_of_ti_sylow S hTI ρ).mpr hN) s hs

section SylowProjective

universe v w

/-- If the restriction of an $\mathbb{F}_p G$-module $V$ to a Sylow $p$-subgroup
$S \in \mathrm{Syl}_p(G)$ is projective over $\mathbb{F}_p S$, then $V$ is projective over
$\mathbb{F}_p G$. -/
theorem projective_of_res_sylow_projective {p : ℕ} [Fact p.Prime] {G : Type v} [Group G]
    [Finite G] (S : Sylow p G) {V : Type w} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) G V)
    [hS : Module.Projective (ZMod p)[S.toSubgroup]
      (Representation.asModule (ρ.comp S.toSubgroup.subtype))] :
    Module.Projective (ZMod p)[G] ρ.asModule := by
  let eUV : ULift.{v} V ≃ₗ[ZMod p] V := ULift.moduleEquiv
  let ρ' : Representation (ZMod p) G (ULift.{v} V) :=
    { toFun := fun g ↦ eUV.symm.toLinearMap ∘ₗ ρ g ∘ₗ eUV.toLinearMap
      map_one' := by ext u; simp
      map_mul' := fun g₁ g₂ ↦ by ext u; simp [map_mul] }
  let e : ρ'.Equiv ρ := Representation.Equiv.mk eUV fun g ↦ LinearMap.ext fun u ↦ by
    simp [ρ', eUV]
  let eS : Representation.Equiv (ρ'.comp S.toSubgroup.subtype) (ρ.comp S.toSubgroup.subtype) :=
    Representation.Equiv.mk eUV fun g ↦ LinearMap.ext fun u ↦ by simp [ρ', eUV]
  have hS' : Module.Projective (ZMod p)[S.toSubgroup]
      (Representation.asModule (ρ'.comp S.toSubgroup.subtype)) :=
    Module.Projective.of_equiv (TauCeti.Representation.asModuleLinearEquivOfEquiv eS).symm
  let M : Rep.{max v w} (ZMod p) G := Rep.of ρ'
  have hRel : M.IsRelProjective (S : Subgroup G) := Rep.isRelProjective_sylow S M
  rw [Rep.isRelProjective_iff] at hRel
  obtain ⟨σ, hσ⟩ := hRel
  have hS_proj : Projective (Rep.res S.toSubgroup.subtype M) := by
    let E_S := Rep.equivalenceModuleMonoidAlgebra.{max v w} (k := ZMod p) (G := S.toSubgroup)
    exact (E_S.map_projective_iff (Rep.res S.toSubgroup.subtype M)).mp
      ((IsProjective.iff_projective _).mp hS')
  have hInd_proj : Projective (Rep.ind S.toSubgroup.subtype (Rep.res S.toSubgroup.subtype M)) :=
    projective_ind S.toSubgroup (Rep.res S.toSubgroup.subtype M)
  have hM_proj : Projective M := by
    refine ⟨fun {X Y} f π hπ ↦ ?_⟩
    let counit := (Rep.indResAdjunction (ZMod p) S.toSubgroup.subtype).counit.app M
    obtain ⟨g, hg⟩ := hInd_proj.factors (counit ≫ f) π
    exact ⟨σ ≫ g, by rw [Category.assoc, hg, ← Category.assoc, hσ, Category.id_comp]⟩
  let E_G := Rep.equivalenceModuleMonoidAlgebra.{max v w} (k := ZMod p) (G := G)
  have hP' : Module.Projective (ZMod p)[G] ρ'.asModule :=
    (IsProjective.iff_projective ρ'.asModule).mpr ((E_G.map_projective_iff M).mpr hM_proj)
  exact Module.Projective.of_equiv (TauCeti.Representation.asModuleLinearEquivOfEquiv e)

/-- If $V$ is finite-dimensional over $\mathbb{F}_p$ and $V|_S$ is projective over
$\mathbb{F}_p S$ for a Sylow $p$-subgroup $S \in \mathrm{Syl}_p(G)$, then $V$ lifts to
$\mathbb{Z}_p G$. -/
theorem liftsToPadicInt_of_res_sylow_projective {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (S : Sylow p G) {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Module.Finite (ZMod p) V] (ρ : Representation (ZMod p) G V)
    [Module.Projective (ZMod p)[S.toSubgroup]
      (Representation.asModule (ρ.comp S.toSubgroup.subtype))] :
    LiftsToPadicInt p ρ :=
  have : Module.Projective (ZMod p)[G] ρ.asModule := projective_of_res_sylow_projective S ρ
  liftsToPadicInt_of_projective ρ

end SylowProjective

end PublicTheorems

end Papers.arxiv_2411_16379
