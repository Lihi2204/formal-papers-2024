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

public import Papers.arxiv_2409_04546.DecompositionIdentities
public import Papers.arxiv_2409_04546.QuotientAndLambda
public import Papers.arxiv_2409_04546.DoubleExtension

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Inductive Classification of Indecomposable Quadratic Hom-Lie Algebras

Formalizes Corollary `\ref{corolario}` (`main.tex:781-786`) in
both its non-zero-twist form (`corolario_of_twist_ne_zero`, giving a strictly smaller quadratic
Hom-Lie algebra `Qh` on `Hsub` and a simple or 1-dimensional abelian quotient Lie algebra `S'`)
and its general form (`corolario_doubleExt_literal`, handling `Q.twist = 0` via the trivial
`0`-dimensional Lie algebra on `⊥`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_04546.corolario_of_twist_ne_zero`: inductive double-extension
  classification when `Q.twist ≠ 0` is nilpotent and `Q` is indecomposable.
- `Papers.arxiv_2409_04546.corolario_doubleExt_literal`: unconditional double-extension
  realization for any indecomposable quadratic Hom-Lie algebra with nilpotent centroid twist.

## Source correspondence

- Corollary `\ref{corolario}` (`main.tex:781-786`): `corolario_of_twist_ne_zero` and
  `corolario_doubleExt_literal`.
-/

public section

namespace Papers.arxiv_2409_04546

open scoped LinearMap

section Helpers

private lemma lieIdeal_eq_bot_or_top_of_equiv {K S₁ S₂ : Type*} [Field K]
    [LieRing S₁] [LieAlgebra K S₁] [LieRing S₂] [LieAlgebra K S₂]
    (e : S₁ ≃ₗ⁅K⁆ S₂) (hmin : ∀ J : LieIdeal K S₂, J = ⊥ ∨ J = ⊤)
    (J : LieIdeal K S₁) : J = ⊥ ∨ J = ⊤ := by
  let J' : LieIdeal K S₂ :=
    { toSubmodule := J.toSubmodule.map e.toLinearEquiv.toLinearMap
      lie_mem := fun {a y} hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
        refine Submodule.mem_map.mpr ⟨⁅e.symm a, x⁆, J.lie_mem hx, ?_⟩
        simp only [LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie,
          LieEquiv.apply_symm_apply] }
  rcases hmin J' with hbot | htop
  · left
    rw [eq_bot_iff]
    intro x hx
    have hx' : e x ∈ J' := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hbot, LieSubmodule.mem_bot] at hx'
    have h0 : x = 0 := e.injective (hx'.trans (map_zero e).symm)
    rw [h0]
    exact LieSubmodule.zero_mem _
  · right
    rw [eq_top_iff]
    intro x _
    have hx' : e x ∈ J' := by rw [htop]; exact LieSubmodule.mem_top _
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx'
    rwa [← e.injective hyx]

private lemma decompToDoubleExtEquiv {K L : Type*} [Field K] [CharZero K]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    {Q : HomLie.QuadraticAlgebra K L} [HomLie.IsCentroidTwist Q.toAlgebra]
    {I : Ideal Q.toAlgebra}
    (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
    (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)
    {Hsub S : Submodule K L}
    (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
    (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
    (hS_le : S ≤ Q.metric.orthogonal Hsub)
    (hS_disj : Disjoint S (Ideal.orthogonal Q I).toSubmodule)
    (hS_sup : S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub)
    (hS_iso : ∀ x ∈ S, ∀ y ∈ S, Q.metric x y = 0)
    (hTΛ : ∀ x y : ↥S, Q.twist (((S.prodEquivOfIsCompl I.toSubmodule
      (Decomp.isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup)).symm
      (Q.bracket x.1 y.1)).2 : L) = 0) :
    let hS_comp := Decomp.isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup
    let S' := Decomp.SLie hS_comp hker
    let Qh := Decomp.hQuadraticAlgebra hH_disj hH_sup hrange
    have _ : HomLie.IsCentroidTwist Qh.toAlgebra :=
      Decomp.hQuadraticAlgebra_isCentroidTwist hH_disj hH_sup hrange
    ∃ (ϕ : S' →ₗ[K] ↥Hsub)
      (φ : S' →ₗ[K] Module.Dual K S')
      (ρ : S' →ₗ[K] Module.End K ↥Hsub)
      (τ : S' →ₗ[K] ↥Hsub →ₗ[K] Module.Dual K S')
      (μ : S' →ₗ[K] S' →ₗ[K] Module.Dual K S')
      (hρ_skew : ∀ x : S', ρ x ∈ skewEndSubmodule Qh.metric)
      (hμ_alt : ∀ x : S', μ x x = 0)
      (hA : ∀ x y : S', φ x y = φ y x)
      (hB₁ : ∀ x : S', Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
      (hB₂ : ∀ x : S', ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
      (hB₃ : ∀ x : S', Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra)
      (hC : ∀ x y : S', ϕ ⁅x, y⁆ = ρ x (ϕ y))
      (hD : ∀ x y z : S', φ ⁅x, y⁆ z = -φ y ⁅x, z⁆)
      (hE : ∀ (x y : S') (u : ↥Hsub),
        ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)))
      (hF₁ : ∀ (x : S') (u : ↥Hsub), τ x (Qh.twist u) = 0)
      (hF₂ : ∀ (x y : S'), τ x (ϕ y) = 0)
      (hF₃ : ∀ (x : S') (u : ↥Hsub), τ x u x = 0)
      (hG : ∀ x y z : S', μ x y z = μ y z x),
      Nonempty (IsometricEquiv Q (doubleExtAlgebra Qh ϕ φ ρ τ μ
        hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG)) := by
  intro hS_comp S' Qh _
  let eS : S' ≃ₗ[K] ↥S := LieOfJacobi.linearEquiv
  let ϕ : S' →ₗ[K] ↥Hsub := (Decomp.phiMap hH_disj hH_sup hrange).comp eS.toLinearMap
  let φ : S' →ₗ[K] Module.Dual K S' := eS.dualMap.toLinearMap.comp
    ((Decomp.varphiXi hH_disj hH_sup hrange hS_le hS_disj hS_sup).comp eS.toLinearMap)
  let ρ : S' →ₗ[K] Module.End K ↥Hsub := (Decomp.rhoMap hH_disj hH_sup).comp eS.toLinearMap
  let τ : S' →ₗ[K] ↥Hsub →ₗ[K] Module.Dual K S' :=
    (LinearMap.llcomp K ↥Hsub (Module.Dual K ↥S) (Module.Dual K S')
      eS.dualMap.toLinearMap).comp
      ((Decomp.tauXi hH_disj hH_sup hS_le hS_disj hS_sup).comp eS.toLinearMap)
  let xiS : ↥(Ideal.orthogonal Q I).toSubmodule ≃ₗ[K] Module.Dual K S' :=
    (Decomp.xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup).trans eS.dualMap
  let μ : S' →ₗ[K] S' →ₗ[K] Module.Dual K S' :=
    ((LinearMap.llcomp K ↥S (Module.Dual K ↥S) (Module.Dual K S')
      eS.dualMap.toLinearMap).comp
      (Decomp.muXi hH_disj hH_sup hS_le hS_disj hS_sup)).compl₁₂
        eS.toLinearMap eS.toLinearMap
  have hϕ_app (x : S') : ϕ x = Decomp.phiMap hH_disj hH_sup hrange x.val := by
    dsimp only [ϕ, eS]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LieOfJacobi.linearEquiv_apply]
  have hφ_app (x y : S') :
      φ x y = Decomp.varphiXi hH_disj hH_sup hrange hS_le hS_disj hS_sup x.val y.val := by
    dsimp only [φ, eS]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.dualMap_apply, LieOfJacobi.linearEquiv_apply, LieOfJacobi.linearEquiv_apply]
  have hρ_app (x : S') : ρ x = Decomp.rhoMap hH_disj hH_sup x.val := by
    dsimp only [ρ, eS]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LieOfJacobi.linearEquiv_apply]
  have hτ_app (x : S') (u : ↥Hsub) (y : S') :
      τ x u y = Decomp.tauXi hH_disj hH_sup hS_le hS_disj hS_sup x.val u y.val := by
    dsimp only [τ, eS]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, LinearEquiv.dualMap_apply, LieOfJacobi.linearEquiv_apply,
      LieOfJacobi.linearEquiv_apply]
  have hμ_app (x y z : S') :
      μ x y z = Decomp.muXi hH_disj hH_sup hS_le hS_disj hS_sup x.val y.val z.val := by
    dsimp only [μ, eS]
    rw [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, LinearEquiv.dualMap_apply, LieOfJacobi.linearEquiv_apply,
      LieOfJacobi.linearEquiv_apply, LieOfJacobi.linearEquiv_apply]
  have hρ_skew : ∀ x : S', ρ x ∈ skewEndSubmodule Qh.metric := fun x ↦ by
    rw [hρ_app]
    exact Decomp.rhoMap_mem_hQuadratic_skewEndSubmodule hH_disj hH_sup hrange x.val
  have hμ_alt : ∀ x : S', μ x x = 0 := fun x ↦ LinearMap.ext fun z ↦ by
    rw [hμ_app, Decomp.muXi_apply, Decomp.muMap_apply, Q.bracket_self, map_zero, map_zero,
      map_zero]
    simp only [LinearMap.zero_apply]
  have hA : ∀ x y : S', φ x y = φ y x := fun x y ↦ by
    rw [hφ_app, hφ_app]
    exact Decomp.varphiXi_symm hH_disj hH_sup hrange hS_le hS_disj hS_sup x.val y.val
  have hB₁ : ∀ x : S', Qh.twist.comp (ρ x) = Qh.bracket (ϕ x) := fun x ↦ by
    rw [hρ_app, hϕ_app, Decomp.hQuadraticAlgebra_twist, Decomp.hQuadraticAlgebra_bracket]
    exact Decomp.theta_comp_rho_eq_ad hH_disj hH_sup hrange x.val
  have hB₂ : ∀ x : S', ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x) := fun x ↦ LinearMap.ext fun u ↦ by
    rw [LinearMap.comp_apply, hρ_app, hϕ_app, Decomp.hQuadraticAlgebra_twist,
      Decomp.hQuadraticAlgebra_bracket]
    exact Decomp.rho_theta_eq hH_disj hH_sup hrange x.val u
  have hB₃ : ∀ x : S', Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra := fun x ↦ by
    rw [hϕ_app, ← HomLie.Algebra.ad_def Qh.toAlgebra]
    exact Decomp.ad_phi_mem_derSubmodule hH_disj hH_sup hrange x.val
  have hC : ∀ x y : S', ϕ ⁅x, y⁆ = ρ x (ϕ y) := fun x y ↦ by
    rw [hϕ_app, hϕ_app, hρ_app, LieOfJacobi.val_lie, Decomp.sHomLie_bracket]
    exact Decomp.phi_bracket_s hH_disj hH_sup hrange hS_comp hTΛ x.val y.val
  have hD : ∀ x y z : S', φ ⁅x, y⁆ z = -φ y ⁅x, z⁆ := fun x y z ↦ by
    rw [hφ_app, hφ_app, LieOfJacobi.val_lie x y, LieOfJacobi.val_lie x z,
      Decomp.sHomLie_bracket, Decomp.varphiXi_apply, Decomp.varphiXi_apply,
      Decomp.varphi_bracket_s hH_disj hH_sup hrange hS_le hS_disj hS_sup hTΛ x.val y.val,
      Decomp.xiEquiv_sigma_apply]
  have hE : ∀ (x y : S') (u : ↥Hsub),
      ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)) := fun x y u ↦ by
    rw [hρ_app, hρ_app, hρ_app, LieOfJacobi.val_lie, Decomp.sHomLie_bracket,
      Decomp.hQuadraticAlgebra_twist]
    have hcomp := Decomp.rho_bracket_comp_theta hH_disj hH_sup hrange hS_comp hTΛ x.val y.val
    exact LinearMap.congr_fun hcomp u
  have hF₁ : ∀ (x : S') (u : ↥Hsub), τ x (Qh.twist u) = 0 := fun x u ↦ LinearMap.ext fun y ↦ by
    rw [hτ_app, Decomp.hQuadraticAlgebra_twist, Decomp.tauXi_apply_eq,
      Decomp.claim_tau_theta hH_disj hH_sup hrange hS_le hS_disj hS_sup hTΛ x.val u,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  have hF₂ : ∀ (x y : S'), τ x (ϕ y) = 0 := fun x y ↦ LinearMap.ext fun z ↦ by
    rw [hτ_app, hϕ_app, Decomp.tauXi_apply_eq,
      Decomp.claim_tau_phi hH_disj hH_sup hrange hS_le hS_disj hS_sup hTΛ x.val y.val,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  have hF₃ : ∀ (x : S') (u : ↥Hsub), τ x u x = 0 := fun x u ↦ by
    rw [hτ_app]
    exact Decomp.tau_diag_eq_zero hH_disj hH_sup hS_le hS_disj hS_sup x.val u
  have hG : ∀ x y z : S', μ x y z = μ y z x := fun x y z ↦ by
    rw [hμ_app, hμ_app]
    exact Decomp.muXi_cyclic hH_disj hH_sup hS_le hS_disj hS_sup hS_iso x.val y.val z.val
  refine ⟨ϕ, φ, ρ, τ, μ, hρ_skew, hμ_alt, hA, hB₁, hB₂, hB₃, hC, hD, hE, hF₁, hF₂, hF₃, hG, ?_⟩
  let toFun : (S' × ↥Hsub × Module.Dual K S') →ₗ[K] L :=
    { toFun := fun p ↦ p.1.val.1 + p.2.1.1 + (xiS.symm p.2.2).1
      map_add' := fun p q ↦ by
        have hadd : (p.1 + q.1).val = p.1.val + q.1.val := LieOfJacobi.val_add p.1 q.1
        simp only [Prod.fst_add, Prod.snd_add, hadd, AddMemClass.coe_add, map_add]
        abel
      map_smul' := fun c p ↦ by
        have hsm : (c • p.1).val = c • p.1.val := LieOfJacobi.val_smul c p.1
        simp only [Prod.smul_fst, Prod.smul_snd, hsm, SetLike.val_smul, map_smul, smul_add,
          RingHom.id_apply] }
  let invFun : L →ₗ[K] (S' × ↥Hsub × Module.Dual K S') :=
    { toFun := fun z ↦
        (eS.symm (Decomp.projS hS_comp z),
          Decomp.projH hH_disj hH_sup (Decomp.projI hS_comp z),
          xiS (Decomp.projOrth hH_disj hH_sup (Decomp.projI hS_comp z)))
      map_add' := fun z₁ z₂ ↦ by
        simp only [map_add]
        rfl
      map_smul' := fun c z ↦ by
        simp only [map_smul, RingHom.id_apply]
        rfl }
  have heS_val (x : S') : eS x = x.val := LieOfJacobi.linearEquiv_apply x
  have hleft : ∀ p : S' × ↥Hsub × Module.Dual K S', invFun (toFun p) = p := by
    rintro ⟨x, u, α⟩
    have hi_mem : u.1 + (xiS.symm α).1 ∈ I.toSubmodule := add_mem
      ((le_sup_left.trans hH_sup.le) u.2) ((le_sup_right.trans hH_sup.le) (xiS.symm α).2)
    let i : ↥I.toSubmodule := ⟨u.1 + (xiS.symm α).1, hi_mem⟩
    have hsplit : (toFun (x, u, α)) = x.val.1 + i.1 := by
      change x.val.1 + u.1 + (xiS.symm α).1 = x.val.1 + (u.1 + (xiS.symm α).1)
      abel
    have hprojS : Decomp.projS hS_comp (toFun (x, u, α)) = x.val := by
      rw [hsplit, map_add, Decomp.projS_apply_left, Decomp.projS_apply_right, add_zero]
    have hprojI : Decomp.projI hS_comp (toFun (x, u, α)) = i := by
      rw [hsplit, map_add, Decomp.projI_apply_right, Decomp.projI_apply_left, zero_add]
    have hHO := Decomp.projH_eq_and_projOrth_eq hH_disj hH_sup (u := i) (h := u)
      (α := xiS.symm α) rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change eS.symm (Decomp.projS hS_comp (toFun (x, u, α))) = x
      rw [hprojS, ← heS_val x, eS.symm_apply_apply]
    · change Decomp.projH hH_disj hH_sup (Decomp.projI hS_comp (toFun (x, u, α))) = u
      rw [hprojI, hHO.1]
    · change xiS (Decomp.projOrth hH_disj hH_sup (Decomp.projI hS_comp (toFun (x, u, α)))) = α
      rw [hprojI, hHO.2, xiS.apply_symm_apply]
  have hright : ∀ z : L, toFun (invFun z) = z := fun z ↦ by
    change (eS.symm (Decomp.projS hS_comp z)).val.1 +
      (Decomp.projH hH_disj hH_sup (Decomp.projI hS_comp z)).1 +
      (xiS.symm (xiS (Decomp.projOrth hH_disj hH_sup (Decomp.projI hS_comp z)))).1 = z
    rw [xiS.symm_apply_apply, ← heS_val, eS.apply_symm_apply]
    rw [add_assoc, Decomp.projH_add_projOrth, Decomp.projS_add_projI]
  let eLin : (S' × ↥Hsub × Module.Dual K S') ≃ₗ[K] L :=
    LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft)
  have heLin_app (x : S') (u : ↥Hsub) (α : Module.Dual K S') :
      eLin (x, u, α) = x.val.1 + u.1 + (xiS.symm α).1 := rfl
  have hxiS_app (α : ↥(Ideal.orthogonal Q I).toSubmodule) (x : S') :
      xiS α x = Decomp.xiEquiv hH_disj hH_sup hS_le hS_disj hS_sup α x.val := by
    simp only [xiS, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, heS_val]
  have hlam (x y : S') :
      doubleExtLambda Qh τ x y = Decomp.lambdaMap hH_disj hH_sup hS_comp x.val y.val := by
    apply sub_eq_zero.mp
    apply Qh.metric_nondegenerate.1
    intro v
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, metric_doubleExtLambda, hτ_app,
      Decomp.tauXi_apply hH_disj hH_sup hS_le hS_disj hS_sup x.val y.val v, neg_neg,
      Decomp.hQuadraticAlgebra_metric]
  have hphi_symm (x : S') : xiS.symm (φ x) = Decomp.varphiMap hH_disj hH_sup hrange x.val := by
    apply xiS.injective
    rw [xiS.apply_symm_apply]
    ext y
    rw [hxiS_app, ← Decomp.varphiXi_apply, hφ_app]
  have hL_symm (u : ↥Hsub) :
      xiS.symm (doubleExtLMap Qh ϕ u) = Decomp.lMap hH_disj hH_sup hrange u := by
    apply xiS.injective
    rw [xiS.apply_symm_apply]
    ext y
    rw [doubleExtLMap_apply, hϕ_app, Decomp.hQuadraticAlgebra_metric,
      ← Decomp.lXi_apply hH_disj hH_sup hrange hS_le hS_disj hS_sup u y.val,
      Decomp.lXi_apply_eq, hxiS_app]
  have hmu_symm (x y : S') :
      xiS.symm (μ x y) = Decomp.muMap hH_disj hH_sup hS_comp x.val y.val := by
    apply xiS.injective
    rw [xiS.apply_symm_apply]
    ext z
    rw [hxiS_app, ← Decomp.muXi_apply, hμ_app]
  have htau_symm (x : S') (u : ↥Hsub) :
      xiS.symm (τ x u) = Decomp.tauMap hH_disj hH_sup x.val u := by
    apply xiS.injective
    rw [xiS.apply_symm_apply]
    ext y
    rw [hτ_app, Decomp.tauXi_apply_eq, hxiS_app]
  have hcoad_symm (x : S') (α : Module.Dual K S') :
      xiS.symm (coadjoint x α) = Decomp.sigmaMap Q I S x.val (xiS.symm α) := by
    apply xiS.injective
    rw [xiS.apply_symm_apply]
    ext y
    rw [coadjoint_apply, hxiS_app, Decomp.xiEquiv_sigma_apply,
      ← Decomp.sHomLie_bracket hS_comp hker, ← LieOfJacobi.val_lie x y,
      ← hxiS_app (xiS.symm α) ⁅x, y⁆, xiS.apply_symm_apply]
  have hgam_symm (u v : ↥Hsub) :
      xiS.symm (doubleExtGamma Qh ρ u v) = Decomp.gammaMap hH_disj hH_sup u v := by
    apply xiS.injective
    rw [xiS.apply_symm_apply]
    ext y
    rw [doubleExtGamma_apply, hρ_app, Decomp.hQuadraticAlgebra_metric,
      Decomp.gammaXi_apply hH_disj hH_sup hS_le hS_disj hS_sup u v y.val,
      Decomp.gammaXi_apply_eq, hxiS_app]
  let e : IsometricEquiv (doubleExtAlgebra Qh ϕ φ ρ τ μ
      hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG) Q :=
    { toLinearEquiv := eLin
      map_bracket' := fun ⟨x₁, u₁, α₁⟩ ⟨x₂, u₂, α₂⟩ ↦ by
        simp only [doubleExtAlgebra_bracket, doubleExtBracket_apply]
        rw [heLin_app, LieOfJacobi.val_lie, Decomp.sHomLie_bracket, hlam, hρ_app, hρ_app,
          Decomp.hQuadraticAlgebra_bracket]
        have hxi_br : (xiS.symm (μ x₁ x₂ + τ x₁ u₂ - τ x₂ u₁ + coadjoint x₁ α₂ -
            coadjoint x₂ α₁ + doubleExtGamma Qh ρ u₁ u₂)).1 =
            (Decomp.muMap hH_disj hH_sup hS_comp x₁.val x₂.val : L) +
              (Decomp.tauMap hH_disj hH_sup x₁.val u₂ : L) -
              (Decomp.tauMap hH_disj hH_sup x₂.val u₁ : L) +
              (Decomp.sigmaMap Q I S x₁.val (xiS.symm α₂) : L) -
              (Decomp.sigmaMap Q I S x₂.val (xiS.symm α₁) : L) +
              (Decomp.gammaMap hH_disj hH_sup u₁ u₂ : L) := by
          simp only [map_add, map_sub, hmu_symm, htau_symm, hcoad_symm, hgam_symm,
            Submodule.coe_add, Submodule.coe_sub]
        rw [hxi_br, heLin_app, heLin_app]
        set α₁' := xiS.symm α₁
        set α₂' := xiS.symm α₂
        have hH_le : Hsub ≤ I.toSubmodule := le_sup_left.trans hH_sup.le
        have hbr1 := Decomp.bracket_ss_eq hH_disj hH_sup hS_comp x₁.val x₂.val
        have hbr2 := Decomp.bracket_sh_eq hH_disj hH_sup x₁.val u₂
        have hbr3 : Q.bracket u₁.1 x₂.val.1 =
            -(Decomp.rhoMap hH_disj hH_sup x₂.val u₁ : L) -
              (Decomp.tauMap hH_disj hH_sup x₂.val u₁ : L) := by
          rw [Q.bracket_swap, Decomp.bracket_sh_eq hH_disj hH_sup x₂.val u₁]; abel
        have hbr4 := Decomp.bracket_sI_eq Q I S x₁.val α₂'
        have hbr5 : Q.bracket α₁'.1 x₂.val.1 = -(Decomp.sigmaMap Q I S x₂.val α₁' : L) := by
          rw [Q.bracket_swap, Decomp.bracket_sI_eq Q I S x₂.val α₁']
        have hbr6 := Decomp.bracket_hh_eq hH_disj hH_sup u₁ u₂
        have hbr7 : Q.bracket u₁.1 α₂'.1 = 0 := Decomp.bracket_hI_eq_zero hH_le u₁.2 α₂'.2
        have hbr8 : Q.bracket α₁'.1 u₂.1 = 0 := by
          rw [Q.bracket_swap, Decomp.bracket_hI_eq_zero hH_le u₂.2 α₁'.2, neg_zero]
        have hbr9 : Q.bracket α₁'.1 α₂'.1 = 0 :=
          Decomp.bracket_ideal_orth_eq_zero ((le_sup_right.trans hH_sup.le) α₁'.2) α₂'.2
        have hexp : Q.bracket (x₁.val.1 + u₁.1 + α₁'.1) (x₂.val.1 + u₂.1 + α₂'.1) =
            Q.bracket x₁.val.1 x₂.val.1 + Q.bracket x₁.val.1 u₂.1 + Q.bracket x₁.val.1 α₂'.1 +
            (Q.bracket u₁.1 x₂.val.1 + Q.bracket u₁.1 u₂.1 + Q.bracket u₁.1 α₂'.1) +
            (Q.bracket α₁'.1 x₂.val.1 + Q.bracket α₁'.1 u₂.1 + Q.bracket α₁'.1 α₂'.1) := by
          simp only [map_add, LinearMap.add_apply]; abel
        rw [hexp, hbr1, hbr2, hbr3, hbr4, hbr5, hbr6, hbr7, hbr8, hbr9]
        simp only [Submodule.coe_add, Submodule.coe_sub]
        abel
      map_twist' := fun ⟨x, u, α⟩ ↦ by
        simp only [doubleExtAlgebra_twist, doubleExtTwist_apply]
        rw [heLin_app, heLin_app, LieOfJacobi.val_zero, ZeroMemClass.coe_zero, zero_add,
          AddMemClass.coe_add, hϕ_app, Decomp.hQuadraticAlgebra_twist, map_add, hphi_symm,
          hL_symm, AddMemClass.coe_add, map_add, map_add,
          Decomp.twist_orth_eq_zero hrange (xiS.symm α), add_zero,
          Decomp.twist_s_eq hH_disj hH_sup hrange x.val,
          Decomp.twist_h_eq hH_disj hH_sup hrange u]
        abel
      map_metric' := fun ⟨x₁, u₁, α₁⟩ ⟨x₂, u₂, α₂⟩ ↦ by
        change Q.metric (eLin (x₁, u₁, α₁)) (eLin (x₂, u₂, α₂)) =
          (doubleExtAlgebra Qh ϕ φ ρ τ μ
            hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG).metric
            (x₁, u₁, α₁) (x₂, u₂, α₂)
        rw [heLin_app, heLin_app, doubleExtAlgebra_metric, doubleExtMetric_apply,
          Decomp.metric_decomp hH_disj hH_sup hS_le hS_disj hS_sup hS_iso
            x₁.val x₂.val u₁ u₂ (xiS.symm α₁) (xiS.symm α₂),
          ← hxiS_app (xiS.symm α₁) x₂, ← hxiS_app (xiS.symm α₂) x₁,
          xiS.apply_symm_apply, xiS.apply_symm_apply, Decomp.hQuadraticAlgebra_metric] }
  exact ⟨e.symm⟩

private def botHomLie (K L : Type*) [CommRing K] [AddCommGroup L] [Module K L] :
    HomLie.Algebra K ↥(⊥ : Submodule K L) where
  bracket := 0
  twist := 0
  bracket_self' _ := rfl
  hom_jacobi' _ _ _ := by simp

private lemma isLieJacobi_botHomLie (K L : Type*) [CommRing K] [AddCommGroup L] [Module K L] :
    IsLieJacobi (botHomLie K L) := by
  rw [isLieJacobi_iff]; intro _ _ _; simp [botHomLie]

end Helpers

section Classification

universe u

/-- **Corollary `\ref{corolario}` (`Q.twist ≠ 0`)**: every indecomposable finite-dimensional
quadratic Hom-Lie algebra over a characteristic-zero field with nonzero nilpotent centroid twist
is isometrically equivalent to a double extension `doubleExtAlgebra Qh ϕ φ ρ τ μ ...`, where
`S'` is simple or 1-dimensional abelian, `finrank K ↥Hsub < finrank K L`, and `Qh.twist` is
nilpotent. -/
theorem corolario_of_twist_ne_zero
    {K L : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    (Q : HomLie.QuadraticAlgebra K L) [HomLie.IsCentroidTwist Q.toAlgebra]
    (hIndec : IsIndecomposable Q) (hNil : IsNilpotent Q.twist) (hTne : Q.twist ≠ 0) :
    ∃ (I : Ideal Q.toAlgebra)
      (hker : LinearMap.ker Q.twist ≤ I.toSubmodule)
      (hrange : LinearMap.range Q.twist ≤ I.toSubmodule)
      (S Hsub : Submodule K L)
      (hH_disj : Disjoint Hsub (Ideal.orthogonal Q I).toSubmodule)
      (hH_sup : Hsub ⊔ (Ideal.orthogonal Q I).toSubmodule = I.toSubmodule)
      (hS_le : S ≤ Q.metric.orthogonal Hsub)
      (hS_disj : Disjoint S (Ideal.orthogonal Q I).toSubmodule)
      (hS_sup : S ⊔ (Ideal.orthogonal Q I).toSubmodule = Q.metric.orthogonal Hsub),
      let hS_comp := Decomp.isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup
      let S' := Decomp.SLie hS_comp hker
      let Qh := Decomp.hQuadraticAlgebra hH_disj hH_sup hrange
      have _ : HomLie.IsCentroidTwist Qh.toAlgebra :=
        Decomp.hQuadraticAlgebra_isCentroidTwist hH_disj hH_sup hrange
      I < ⊤ ∧
      Ideal.orthogonal Q I ≤ I ∧
      Nontrivial S' ∧
      (LieAlgebra.IsSimple K S' ∨ (IsLieAbelian S' ∧ Module.finrank K S' = 1)) ∧
      Module.finrank K ↥Hsub < Module.finrank K L ∧
      IsNilpotent Qh.twist ∧
      ∃ (ϕ : S' →ₗ[K] ↥Hsub)
        (φ : S' →ₗ[K] Module.Dual K S')
        (ρ : S' →ₗ[K] Module.End K ↥Hsub)
        (τ : S' →ₗ[K] ↥Hsub →ₗ[K] Module.Dual K S')
        (μ : S' →ₗ[K] S' →ₗ[K] Module.Dual K S')
        (hρ_skew : ∀ x : S', ρ x ∈ skewEndSubmodule Qh.metric)
        (hμ_alt : ∀ x : S', μ x x = 0)
        (hA : ∀ x y : S', φ x y = φ y x)
        (hB₁ : ∀ x : S', Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
        (hB₂ : ∀ x : S', ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
        (hB₃ : ∀ x : S', Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra)
        (hC : ∀ x y : S', ϕ ⁅x, y⁆ = ρ x (ϕ y))
        (hD : ∀ x y z : S', φ ⁅x, y⁆ z = -φ y ⁅x, z⁆)
        (hE : ∀ (x y : S') (u : ↥Hsub),
          ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)))
        (hF₁ : ∀ (x : S') (u : ↥Hsub), τ x (Qh.twist u) = 0)
        (hF₂ : ∀ (x y : S'), τ x (ϕ y) = 0)
        (hF₃ : ∀ (x : S') (u : ↥Hsub), τ x u x = 0)
        (hG : ∀ x y z : S', μ x y z = μ y z x),
        Nonempty (IsometricEquiv Q (doubleExtAlgebra Qh ϕ φ ρ τ μ
          hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG)) := by
  obtain ⟨I, hI_lt, hker, hrange, hI_max⟩ :=
    exists_maximal_ideal_ge_ker_sup_range Q.toAlgebra hNil hTne
  have hI_ne_top : I ≠ ⊤ := ne_of_lt hI_lt
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    apply hTne
    ext x
    have hx : Q.twist x ∈ (⊥ : Ideal Q.toAlgebra) := by
      rw [← hbot]
      exact hrange ⟨x, rfl⟩
    exact (Ideal.mem_bot.mp hx)
  have horth : Ideal.orthogonal Q I ≤ I :=
    orthogonal_le_of_maximal_of_isIndecomposable hIndec hI_ne_bot hI_ne_top hI_max
  obtain ⟨S, Hsub, _, hH_le, hH_disj, hH_sup, _, hS_le, hS_disj, hS_sup, hS_iso, hTΛ⟩ :=
    exists_isotropic_compl_twist_lambda_eq_zero Q I hI_lt hker hrange hI_max horth
  refine ⟨I, hker, hrange, S, Hsub, hH_disj, hH_sup, hS_le, hS_disj, hS_sup, ?_⟩
  dsimp only
  let hS_comp := Decomp.isCompl_S_I hH_disj hH_sup hS_le hS_disj hS_sup
  let S' := Decomp.SLie hS_comp hker
  let Qh := Decomp.hQuadraticAlgebra hH_disj hH_sup hrange
  obtain ⟨_, hQ_min⟩ := quotient_ideal_dichotomy hI_lt hker hrange hI_max
  let eQ : S' ≃ₗ⁅K⁆ Ideal.QuotientLie I hker := Decomp.sQuotientLieEquiv hS_comp hker
  have hS_nontriv : Nontrivial S' := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne (Ideal.QuotientLie I hker)
    exact ⟨⟨eQ.symm a, eQ.symm b, fun h ↦ hab (eQ.symm.injective h)⟩⟩
  have hS_min : ∀ J : LieIdeal K S', J = ⊥ ∨ J = ⊤ :=
    lieIdeal_eq_bot_or_top_of_equiv eQ hQ_min
  have hS_dich : LieAlgebra.IsSimple K S' ∨ (IsLieAbelian S' ∧ Module.finrank K S' = 1) :=
    isSimple_or_finrank_eq_one_of_forall_lieIdeal_eq_bot_or_top hS_min
  have hH_lt : Module.finrank K ↥Hsub < Module.finrank K L := by
    have h1 : Module.finrank K ↥Hsub ≤ Module.finrank K ↥I.toSubmodule :=
      Submodule.finrank_mono hH_le
    have hI_sub_lt : I.toSubmodule < (⊤ : Submodule K L) :=
      lt_top_iff_ne_top.mpr fun htop ↦ hI_ne_top (Ideal.toSubmodule_injective htop)
    have h2 : Module.finrank K ↥I.toSubmodule < Module.finrank K (⊤ : Submodule K L) :=
      Submodule.finrank_lt_finrank_of_lt hI_sub_lt
    rw [finrank_top] at h2
    exact lt_of_le_of_lt h1 h2
  have hQh_nil : IsNilpotent Qh.twist :=
    Decomp.hQuadraticAlgebra_twist_isNilpotent hH_disj hH_sup hrange hNil
  obtain ⟨ϕ, φ, ρ, τ, μ, hρ_skew, hμ_alt, hA, hB₁, hB₂, hB₃, hC, hD, hE,
        hF₁, hF₂, hF₃, hG, hIso⟩ :=
    decompToDoubleExtEquiv hker hrange hH_disj hH_sup hS_le hS_disj hS_sup hS_iso hTΛ
  exact ⟨hI_lt, horth, hS_nontriv, hS_dich, hH_lt, hQh_nil,
    ϕ, φ, ρ, τ, μ, hρ_skew, hμ_alt, hA, hB₁, hB₂, hB₃, hC, hD, hE, hF₁, hF₂, hF₃, hG, hIso⟩

/-- **Corollary `\ref{corolario}` (unconditional literal realization)**: any finite-dimensional
indecomposable quadratic Hom-Lie algebra over a characteristic-zero field with nilpotent centroid
twist map is isometrically equivalent to a double extension `doubleExtAlgebra Qh ϕ φ ρ τ μ ...`
with `Qh.twist` nilpotent (taking `S = 0`, `H = L`, `Qh = Q` when `Q.twist = 0`, and strictly
reducing dimension via `corolario_of_twist_ne_zero` when `Q.twist ≠ 0`). -/
theorem corolario_doubleExt_literal
    {K : Type*} {L : Type u} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L]
    (Q : HomLie.QuadraticAlgebra K L) [HomLie.IsCentroidTwist Q.toAlgebra]
    (hIndec : IsIndecomposable Q) (hNil : IsNilpotent Q.twist) :
    ∃ (S : Type u) (_ : LieRing S) (_ : LieAlgebra K S)
      (H : Type u) (_ : AddCommGroup H) (_ : Module K H) (_ : FiniteDimensional K H)
      (Qh : HomLie.QuadraticAlgebra K H) (_ : HomLie.IsCentroidTwist Qh.toAlgebra)
      (ϕ : S →ₗ[K] H) (φ : S →ₗ[K] Module.Dual K S)
      (ρ : S →ₗ[K] Module.End K H) (τ : S →ₗ[K] H →ₗ[K] Module.Dual K S)
      (μ : S →ₗ[K] S →ₗ[K] Module.Dual K S)
      (hρ_skew : ∀ x : S, ρ x ∈ skewEndSubmodule Qh.metric)
      (hμ_alt : ∀ x : S, μ x x = 0)
      (hA : ∀ x y : S, φ x y = φ y x)
      (hB₁ : ∀ x : S, Qh.twist.comp (ρ x) = Qh.bracket (ϕ x))
      (hB₂ : ∀ x : S, ρ x ∘ₗ Qh.twist = Qh.bracket (ϕ x))
      (hB₃ : ∀ x : S, Qh.bracket (ϕ x) ∈ derSubmodule Qh.toAlgebra)
      (hC : ∀ x y : S, ϕ ⁅x, y⁆ = ρ x (ϕ y))
      (hD : ∀ x y z : S, φ ⁅x, y⁆ z = -φ y ⁅x, z⁆)
      (hE : ∀ (x y : S) (u : H),
        ρ ⁅x, y⁆ (Qh.twist u) = ρ x (ρ y (Qh.twist u)) - ρ y (ρ x (Qh.twist u)))
      (hF₁ : ∀ (x : S) (u : H), τ x (Qh.twist u) = 0)
      (hF₂ : ∀ (x y : S), τ x (ϕ y) = 0)
      (hF₃ : ∀ (x : S) (u : H), τ x u x = 0)
      (hG : ∀ x y z : S, μ x y z = μ y z x),
      IsNilpotent Qh.twist ∧
      ((Q.twist = 0 ∧ Subsingleton S ∧ Module.finrank K H = Module.finrank K L) ∨
        (Nontrivial S ∧ (LieAlgebra.IsSimple K S ∨ (IsLieAbelian S ∧ Module.finrank K S = 1)) ∧
          Module.finrank K H < Module.finrank K L)) ∧
      Nonempty (IsometricEquiv Q (doubleExtAlgebra Qh ϕ φ ρ τ μ
        hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG)) := by
  by_cases hT : Q.twist = 0
  · let S₀ := LieOfJacobi (botHomLie K L) (isLieJacobi_botHomLie K L)
    have hS₀_sub : Subsingleton S₀ :=
      ⟨fun x y ↦ LieOfJacobi.ext (Subtype.ext (by
        rw [(Submodule.mem_bot K).mp x.val.2, (Submodule.mem_bot K).mp y.val.2]))⟩
    let ϕ₀ : S₀ →ₗ[K] L := 0
    let φ₀ : S₀ →ₗ[K] Module.Dual K S₀ := 0
    let ρ₀ : S₀ →ₗ[K] Module.End K L := 0
    let τ₀ : S₀ →ₗ[K] L →ₗ[K] Module.Dual K S₀ := 0
    let μ₀ : S₀ →ₗ[K] S₀ →ₗ[K] Module.Dual K S₀ := 0
    have hρ_skew : ∀ x : S₀, ρ₀ x ∈ skewEndSubmodule Q.metric := fun _ ↦ Submodule.zero_mem _
    have hμ_alt : ∀ x : S₀, μ₀ x x = 0 := fun _ ↦ rfl
    have hA : ∀ x y : S₀, φ₀ x y = φ₀ y x := fun _ _ ↦ rfl
    have hB₁ : ∀ x : S₀, Q.twist.comp (ρ₀ x) = Q.bracket (ϕ₀ x) := fun _ ↦ by simp [ρ₀, ϕ₀]
    have hB₂ : ∀ x : S₀, ρ₀ x ∘ₗ Q.twist = Q.bracket (ϕ₀ x) := fun _ ↦ by simp [ρ₀, ϕ₀]
    have hB₃ : ∀ x : S₀, Q.bracket (ϕ₀ x) ∈ derSubmodule Q.toAlgebra := fun _ ↦ by
      simp only [ϕ₀, LinearMap.zero_apply, map_zero, Submodule.zero_mem]
    have hC : ∀ x y : S₀, ϕ₀ ⁅x, y⁆ = ρ₀ x (ϕ₀ y) := fun _ _ ↦ by simp [ϕ₀, ρ₀]
    have hD : ∀ x y z : S₀, φ₀ ⁅x, y⁆ z = -φ₀ y ⁅x, z⁆ := fun _ _ _ ↦ by simp [φ₀]
    have hE : ∀ (x y : S₀) (u : L), ρ₀ ⁅x, y⁆ (Q.twist u) =
        ρ₀ x (ρ₀ y (Q.twist u)) - ρ₀ y (ρ₀ x (Q.twist u)) := fun _ _ _ ↦ by simp [ρ₀]
    have hF₁ : ∀ (x : S₀) (u : L), τ₀ x (Q.twist u) = 0 := fun _ _ ↦ rfl
    have hF₂ : ∀ (x y : S₀), τ₀ x (ϕ₀ y) = 0 := fun _ _ ↦ rfl
    have hF₃ : ∀ (x : S₀) (u : L), τ₀ x u x = 0 := fun _ _ ↦ rfl
    have hG : ∀ x y z : S₀, μ₀ x y z = μ₀ y z x := fun _ _ _ ↦ rfl
    let eLin : L ≃ₗ[K] (S₀ × L × Module.Dual K S₀) :=
      { toFun := fun a ↦ (0, a, 0)
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, a, α⟩ ↦ Prod.ext (hS₀_sub.elim 0 x)
          (Prod.ext rfl (LinearMap.ext fun y ↦ by
            simp only [hS₀_sub.elim y 0, map_zero]))
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    have hIso : Nonempty (IsometricEquiv Q (doubleExtAlgebra Q ϕ₀ φ₀ ρ₀ τ₀ μ₀
        hρ_skew hμ_alt hA hB₁ hB₂ hB₃ hC hD hE hF₁ hF₂ hF₃ hG)) :=
      ⟨{ toLinearEquiv := eLin
         map_bracket' := fun a b ↦ by
           refine Prod.ext (by simp [eLin]) (Prod.ext ?_ ?_)
           · simp only [eLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
               doubleExtAlgebra_bracket, doubleExtBracket_snd_fst,
               doubleExtLambda_self Q τ₀ hF₃ 0, ρ₀, LinearMap.zero_apply, sub_zero, zero_add]
           · ext y
             simp only [eLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
               doubleExtAlgebra_bracket, doubleExtBracket_snd_snd, μ₀, τ₀, ρ₀,
               LinearMap.zero_apply, sub_zero, zero_add, doubleExtGamma_apply, map_zero]
         map_twist' := fun a ↦ by
           simp only [eLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
             doubleExtAlgebra_twist, doubleExtTwist_apply]
           refine Prod.ext rfl (Prod.ext ?_ ?_)
           · simp [ϕ₀]
           · ext y
             simp [φ₀, ϕ₀, doubleExtLMap_apply]
         map_metric' := fun a b ↦ by
           simp [eLin, doubleExtMetric_apply] }⟩
    exact ⟨S₀, inferInstance, inferInstance, L, inferInstance, inferInstance, inferInstance,
      Q, inferInstance, ϕ₀, φ₀, ρ₀, τ₀, μ₀,
      hρ_skew, hμ_alt, hA, hB₁, hB₂, hB₃, hC, hD, hE, hF₁, hF₂, hF₃, hG,
      hNil, Or.inl ⟨hT, hS₀_sub, rfl⟩, hIso⟩
  · obtain ⟨I, hker, hrange, S, Hsub, hH_disj, hH_sup, hS_le, hS_disj, hS_sup,
        _, _, hS_nontriv, hS_dich, hH_lt, hQh_nil,
        ϕ, φ, ρ, τ, μ, hρ_skew, hμ_alt, hA, hB₁, hB₂, hB₃, hC, hD, hE, hF₁, hF₂, hF₃, hG,
        hIso⟩ := corolario_of_twist_ne_zero Q hIndec hNil hT
    exact ⟨_, inferInstance, inferInstance, ↥Hsub, inferInstance, inferInstance, inferInstance,
      _, Decomp.hQuadraticAlgebra_isCentroidTwist hH_disj hH_sup hrange, ϕ, φ, ρ, τ, μ,
      hρ_skew, hμ_alt, hA, hB₁, hB₂, hB₃, hC, hD, hE, hF₁, hF₂, hF₃, hG,
      hQh_nil, Or.inr ⟨hS_nontriv, hS_dich, hH_lt⟩, hIso⟩

end Classification

end Papers.arxiv_2409_04546
