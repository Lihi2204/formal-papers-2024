module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2408_12066.Defs
public import TauCeti.Combinatorics.RibbonGraph.Genus

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.Basic

/-!
# Cellular $\mathbb{Z}_2$ Surface Homology and Mod-2 Intersection Pairing

Formalizes cellular first homology $H_1(\Sigma, \mathbb{Z}_2)$ (`SurfaceHomologyZ2`) and the mod-2
intersection form (`surfaceIntersectionForm`) for Sections II.B, III, and Appendix B.1.1 of Sri
Tata, *Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`), proving
$\dim_{\mathbb{Z}_2} H_1(\Sigma, \mathbb{Z}_2) = 2g$ and nondegeneracy.
-/

public section
namespace Papers.arxiv_2408_12066
open Equiv Equiv.Perm TauCeti
universe u

/-! ### 1. Cellular $\mathbb{Z}_2$ Chain Complex and First Betti Number -/

section ChainComplex
variable (Γ : BipartiteRibbonGraph.{u})

/-- Cellular 1-boundary operator $\partial_1 : C_1(\Gamma; \mathbb{Z}_2) \to C_0$. -/
def chainBoundary1 : (Γ.E → ZMod 2) →ₗ[ZMod 2] (Γ.B → ZMod 2) × (Γ.W → ZMod 2) where
  toFun c := (fun b ↦ ∑ x : IncidentBlack Γ b, c x.1, fun w ↦ ∑ x : IncidentWhite Γ w, c x.1)
  map_add' _ _ := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext <;> simp [Finset.mul_sum]
theorem chainBoundary1_def (c : Γ.E → ZMod 2) : chainBoundary1 Γ c =
    (fun b ↦ ∑ x : IncidentBlack Γ b, c x.1, fun w ↦ ∑ x : IncidentWhite Γ w, c x.1) := by rfl
@[simp] theorem chainBoundary1_fst_apply (c : Γ.E → ZMod 2) (b : Γ.B) :
    (chainBoundary1 Γ c).1 b = ∑ x : IncidentBlack Γ b, c x.1 := by rfl
@[simp] theorem chainBoundary1_snd_apply (c : Γ.E → ZMod 2) (w : Γ.W) :
    (chainBoundary1 Γ c).2 w = ∑ x : IncidentWhite Γ w, c x.1 := by rfl

/-- Finite set of edges of `Γ` belonging to the `Γ.facePerm`-orbit `f`. -/
noncomputable def faceOrbitEdges (f : Γ.Face) : Finset Γ.E := by
  classical exact Finset.univ.filter fun e ↦ (Quotient.mk'' e : Γ.Face) = f
@[simp] theorem mem_faceOrbitEdges_iff (f : Γ.Face) (e : Γ.E) :
    e ∈ faceOrbitEdges Γ f ↔ (Quotient.mk'' e : Γ.Face) = f := by classical simp [faceOrbitEdges]

/-- Combinatorial boundary degree `2k` of a face `f : Γ.Face`. -/
noncomputable def faceDegree (f : Γ.Face) : ℕ := 2 * (faceOrbitEdges Γ f).card
theorem faceDegree_def (f : Γ.Face) : faceDegree Γ f = 2 * (faceOrbitEdges Γ f).card := by rfl

/-- Mod-2 cellular boundary 1-chain of a single face `f : Γ.Face`. -/
noncomputable def faceBoundary (f : Γ.Face) : Γ.E → ZMod 2 := by
  classical exact fun e ↦ (if (Quotient.mk'' e : Γ.Face) = f then 1 else 0) +
    (if (Quotient.mk'' (Γ.rotW e) : Γ.Face) = f then 1 else 0)
theorem faceBoundary_apply (f : Γ.Face) (e : Γ.E) [Decidable ((Quotient.mk'' e : Γ.Face) = f)]
    [Decidable ((Quotient.mk'' (Γ.rotW e) : Γ.Face) = f)] :
    faceBoundary Γ f e = (if (Quotient.mk'' e : Γ.Face) = f then 1 else 0) +
      (if (Quotient.mk'' (Γ.rotW e) : Γ.Face) = f then 1 else 0) := by unfold faceBoundary; congr!

/-- Cellular 2-boundary operator $\partial_2 : C_2(\Gamma; \mathbb{Z}_2) \to C_1$. -/
noncomputable def chainBoundary2 : (Γ.Face → ZMod 2) →ₗ[ZMod 2] (Γ.E → ZMod 2) where
  toFun u e := ∑ f : Γ.Face, u f * faceBoundary Γ f e
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_assoc, Finset.mul_sum]
theorem chainBoundary2_def (u : Γ.Face → ZMod 2) (e : Γ.E) :
    chainBoundary2 Γ u e = ∑ f : Γ.Face, u f * faceBoundary Γ f e := by rfl
@[simp] theorem chainBoundary2_apply (u : Γ.Face → ZMod 2) (e : Γ.E) :
    chainBoundary2 Γ u e = u (Quotient.mk'' e) + u (Quotient.mk'' (Γ.rotW e)) := by
  classical simp [chainBoundary2_def, faceBoundary_apply, mul_add, Finset.sum_add_distrib]

private lemma mk_face_rotW_eq_rotB_inv (e : Γ.E) :
    (Quotient.mk'' (Γ.rotW e) : Γ.Face) = Quotient.mk'' (Γ.rotB⁻¹ e) :=
  Quotient.sound ⟨1, by rw [zpow_one, Γ.facePerm_def, mul_inv_rev, Perm.mul_apply]; simp⟩
@[simp] theorem chainBoundary1_comp_chainBoundary2 :
    (chainBoundary1 Γ).comp (chainBoundary2 Γ) = 0 := by
  ext u v <;> simp only [LinearMap.comp_apply, chainBoundary1_fst_apply, chainBoundary1_snd_apply,
    chainBoundary2_apply, LinearMap.zero_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    Finset.sum_add_distrib]
  · rw [show (∑ x : IncidentBlack Γ v, u (Quotient.mk'' (Γ.rotW x.1))) =
        ∑ x : IncidentBlack Γ v, u (Quotient.mk'' x.1) from
      (Finset.sum_congr rfl fun x _ ↦ by
        rw [mk_face_rotW_eq_rotB_inv Γ x.1, ← coe_rotBInvFiber_apply]).trans
        (Equiv.sum_comp (rotBInvFiber Γ v) fun x ↦ u (Quotient.mk'' x.1)), CharTwo.add_self_eq_zero]
  · rw [show (∑ x : IncidentWhite Γ v, u (Quotient.mk'' (Γ.rotW x.1))) =
        ∑ x : IncidentWhite Γ v, u (Quotient.mk'' x.1) from
      (Finset.sum_congr rfl fun x _ ↦ by rw [← coe_rotWFiber_apply]).trans
        (Equiv.sum_comp (rotWFiber Γ v) fun x ↦ u (Quotient.mk'' x.1)), CharTwo.add_self_eq_zero]
@[simp] theorem chainBoundary1_faceBoundary (f : Γ.Face) :
    chainBoundary1 Γ (faceBoundary Γ f) = 0 := by
  classical rw [show faceBoundary Γ f = chainBoundary2 Γ (Pi.single f 1) from
    funext fun e ↦ by simp [faceBoundary_apply, Pi.single_apply, eq_comm],
    ← LinearMap.comp_apply, chainBoundary1_comp_chainBoundary2, LinearMap.zero_apply]

/-- Submodule $Z_1(\Gamma; \mathbb{Z}_2) = \ker \partial_1$ of mod-2 cellular 1-cycles on `Γ`. -/
def CycleSubmodule : Submodule (ZMod 2) (Γ.E → ZMod 2) := LinearMap.ker (chainBoundary1 Γ)
theorem cycleSubmodule_def : CycleSubmodule Γ = LinearMap.ker (chainBoundary1 Γ) := by rfl
@[simp] theorem mem_cycleSubmodule_iff {z : Γ.E → ZMod 2} :
    z ∈ CycleSubmodule Γ ↔ (∀ b : Γ.B, ∑ x : IncidentBlack Γ b, z x.1 = 0) ∧
      (∀ w : Γ.W, ∑ x : IncidentWhite Γ w, z x.1 = 0) := by
  simp [CycleSubmodule, Prod.ext_iff, funext_iff]

/-- Single-face boundary viewed as an element of `CycleSubmodule Γ`. -/
noncomputable def faceBoundaryCycle (f : Γ.Face) : CycleSubmodule Γ :=
  ⟨faceBoundary Γ f, LinearMap.mem_ker.mpr (chainBoundary1_faceBoundary Γ f)⟩
@[simp] theorem coe_faceBoundaryCycle (f : Γ.Face) :
    (faceBoundaryCycle Γ f).1 = faceBoundary Γ f := by rfl

/-- Submodule $B_1(\Gamma; \mathbb{Z}_2) = \mathrm{im}\,\partial_2$ of mod-2 1-boundaries. -/
noncomputable def BoundarySubmodule : Submodule (ZMod 2) (CycleSubmodule Γ) :=
  (LinearMap.range (chainBoundary2 Γ)).comap (CycleSubmodule Γ).subtype
theorem boundarySubmodule_def : BoundarySubmodule Γ =
    (LinearMap.range (chainBoundary2 Γ)).comap (CycleSubmodule Γ).subtype := by rfl
@[simp] theorem mem_boundarySubmodule_iff {z : CycleSubmodule Γ} :
    z ∈ BoundarySubmodule Γ ↔ z.1 ∈ LinearMap.range (chainBoundary2 Γ) := by rfl
theorem faceBoundaryCycle_mem_boundarySubmodule (f : Γ.Face) :
    faceBoundaryCycle Γ f ∈ BoundarySubmodule Γ := by
  classical exact ⟨Pi.single f 1, funext fun _ ↦ by
    simp [faceBoundary_apply, Pi.single_apply, eq_comm]⟩

/-- Cellular first homology $H_1(\Sigma, \mathbb{Z}_2) = Z_1 / B_1$. -/
@[expose] def SurfaceHomologyZ2 : Type u := CycleSubmodule Γ ⧸ BoundarySubmodule Γ
noncomputable instance instAddCommGroupSurfaceHomologyZ2 : AddCommGroup (SurfaceHomologyZ2 Γ) :=
  inferInstanceAs (AddCommGroup (CycleSubmodule Γ ⧸ BoundarySubmodule Γ))
noncomputable instance instModuleSurfaceHomologyZ2 : Module (ZMod 2) (SurfaceHomologyZ2 Γ) :=
  inferInstanceAs (Module (ZMod 2) (CycleSubmodule Γ ⧸ BoundarySubmodule Γ))
noncomputable instance instFiniteDimensionalSurfaceHomologyZ2 :
    FiniteDimensional (ZMod 2) (SurfaceHomologyZ2 Γ) :=
  inferInstanceAs (FiniteDimensional (ZMod 2) (CycleSubmodule Γ ⧸ BoundarySubmodule Γ))
noncomputable instance instFintypeSurfaceHomologyZ2 : Fintype (SurfaceHomologyZ2 Γ) :=
  let _ : Finite (CycleSubmodule Γ ⧸ BoundarySubmodule Γ) := Quotient.finite _
  Fintype.ofFinite (CycleSubmodule Γ ⧸ BoundarySubmodule Γ)
noncomputable instance instDecidableEqSurfaceHomologyZ2 : DecidableEq (SurfaceHomologyZ2 Γ) :=
  Classical.decEq (SurfaceHomologyZ2 Γ)

/-- Canonical quotient map $Z_1(\Gamma; \mathbb{Z}_2) \to H_1(\Sigma, \mathbb{Z}_2)$. -/
noncomputable def toSurfaceHomology : CycleSubmodule Γ →ₗ[ZMod 2] SurfaceHomologyZ2 Γ :=
  (BoundarySubmodule Γ).mkQ
theorem toSurfaceHomology_def : toSurfaceHomology Γ = (BoundarySubmodule Γ).mkQ := by rfl
theorem toSurfaceHomology_surjective : Function.Surjective (toSurfaceHomology Γ) :=
  Submodule.mkQ_surjective (BoundarySubmodule Γ)
@[simp] theorem ker_toSurfaceHomology :
    LinearMap.ker (toSurfaceHomology Γ) = BoundarySubmodule Γ := Submodule.ker_mkQ _
theorem toSurfaceHomology_eq_zero_iff (z : CycleSubmodule Γ) :
    toSurfaceHomology Γ z = 0 ↔ z ∈ BoundarySubmodule Γ := by
  rw [← LinearMap.mem_ker, ker_toSurfaceHomology]
@[simp] theorem toSurfaceHomology_faceBoundaryCycle (f : Γ.Face) :
    toSurfaceHomology Γ (faceBoundaryCycle Γ f) = 0 :=
  (toSurfaceHomology_eq_zero_iff Γ _).mpr (faceBoundaryCycle_mem_boundarySubmodule Γ f)

private lemma rotationGroup_invariant {α : Type*} {f : Γ.E → α}
    (hB : ∀ e, f (Γ.rotB e) = f e) (hW : ∀ e, f (Γ.rotW e) = f e)
    {g : Perm Γ.E} (hg : g ∈ Γ.rotationGroup) (e : Γ.E) : f (g e) = f e := by
  rw [← Γ.closure_pair_eq_rotationGroup] at hg
  induction hg using Subgroup.closure_induction generalizing e with
  | mem σ hσ => rcases hσ with rfl | rfl; exacts [hB e, hW e]
  | one => rfl
  | mul σ τ _ _ ihσ ihτ => exact (ihσ (τ e)).trans (ihτ e)
  | inv σ _ ihσ => simpa using (ihσ (σ⁻¹ e)).symm
private lemma sum_fiber_eq {V M : Type*} [AddCommMonoid M] [Fintype V] [DecidableEq V]
    (endMap : Γ.E → V) (f : Γ.E → M) :
    (∑ v : V, ∑ x : {e : Γ.E // endMap e = v}, f x.1) = ∑ e : Γ.E, f e :=
  (Fintype.sum_sigma (f := fun p : (v : V) × {e : Γ.E // endMap e = v} ↦ f p.2.1)).symm.trans
    (Equiv.sum_comp (Equiv.sigmaFiberEquiv endMap) f)
private def coboundary0 : ((Γ.B → ZMod 2) × (Γ.W → ZMod 2)) →ₗ[ZMod 2] (Γ.E → ZMod 2) where
  toFun p e := p.1 (Γ.blackEnd e) + p.2 (Γ.whiteEnd e)
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp [mul_add]
private lemma finrank_range_coboundary0 {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) :
    Module.finrank (ZMod 2) (LinearMap.range (coboundary0 Γ)) + 1 =
      Fintype.card Γ.B + Fintype.card Γ.W := by
  obtain ⟨⟨e₀⟩, hpre⟩ := Γ.isConnected_def.mp hΓ
  have hker : LinearMap.ker (coboundary0 Γ) =
      ZMod 2 ∙ ((fun _ : Γ.B ↦ (1 : ZMod 2)), (fun _ : Γ.W ↦ (1 : ZMod 2))) := by
    ext p; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun hp ↦ ⟨p.1 (Γ.blackEnd e₀), ?_⟩,
      fun ⟨c, hc⟩ ↦ by subst hc; ext e; simp [coboundary0, CharTwo.add_self_eq_zero]⟩
    have hbw : ∀ e, p.1 (Γ.blackEnd e) = p.2 (Γ.whiteEnd e) := fun e ↦
      CharTwo.add_eq_zero.mp (congrFun hp e)
    let g e := p.1 (Γ.blackEnd e)
    have hconst : ∀ e, g e = g e₀ := fun e ↦ by
      obtain ⟨σ, rfl⟩ := @MulAction.exists_smul_eq _ _ _ hpre e₀ e
      exact rotationGroup_invariant Γ (f := g) (fun x ↦ by simp [g])
        (fun x ↦ by simp only [g]; rw [hbw, Γ.whiteEnd_rotW, ← hbw]) σ.2 e₀
    ext v
    · obtain ⟨e, rfl⟩ := Γ.blackEnd_surjective v; simp [g, hconst e]
    · obtain ⟨e, rfl⟩ := Γ.whiteEnd_surjective v; simp [g, ← hbw e, hconst e]
  have hrk := LinearMap.finrank_range_add_finrank_ker (coboundary0 Γ)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    hker, finrank_span_singleton (fun h ↦
      one_ne_zero (congrFun (congrArg Prod.fst h) (Γ.blackEnd e₀)))] at hrk; exact hrk
private noncomputable def edgeDot (Γ : BipartiteRibbonGraph.{u}) :
    (Γ.E → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Γ.E → ZMod 2) where
  toFun w := { toFun := fun u ↦ ∑ e : Γ.E, u e * w e
               map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
               map_smul' := fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum] }
  invFun φ e := φ (Pi.single e 1)
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_left_comm, Finset.mul_sum]
  left_inv w := by ext e; simp [Pi.single_apply]
  right_inv φ := by ext e; simp [Pi.single_apply]
private lemma edgeDot_coboundary0 {Γ : BipartiteRibbonGraph.{u}}
    (p : (Γ.B → ZMod 2) × (Γ.W → ZMod 2)) (u : Γ.E → ZMod 2) :
    edgeDot Γ (coboundary0 Γ p) u =
      (∑ b, (chainBoundary1 Γ u).1 b * p.1 b) + ∑ w, (chainBoundary1 Γ u).2 w * p.2 w := by
  change (∑ e, u e * (p.1 (Γ.blackEnd e) + p.2 (Γ.whiteEnd e))) = _
  simp only [mul_add, Finset.sum_add_distrib, chainBoundary1_fst_apply, chainBoundary1_snd_apply,
    Finset.sum_mul]; congr 1
  · rw [← sum_fiber_eq Γ Γ.blackEnd (fun e ↦ u e * p.1 (Γ.blackEnd e))]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [x.2]
  · rw [← sum_fiber_eq Γ Γ.whiteEnd (fun e ↦ u e * p.2 (Γ.whiteEnd e))]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [x.2]
private lemma finrank_cycleSubmodule_add {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) :
    Module.finrank (ZMod 2) (CycleSubmodule Γ) + (Fintype.card Γ.B + Fintype.card Γ.W) =
      Fintype.card Γ.E + 1 := by
  let ψ := (LinearMap.range (coboundary0 Γ)).dualRestrict.comp (edgeDot Γ).toLinearMap
  have hsurj : Function.Surjective ψ :=
    Subspace.dualRestrict_surjective.comp (edgeDot Γ).surjective
  have hker : LinearMap.ker ψ = CycleSubmodule Γ := by
    ext u; rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
      Submodule.dualRestrict_ker_eq_dualAnnihilator, Submodule.mem_dualAnnihilator,
      mem_cycleSubmodule_iff]
    have hsymm : ∀ p, (edgeDot Γ).toLinearMap u (coboundary0 Γ p) =
        edgeDot Γ (coboundary0 Γ p) u := fun p ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    refine ⟨fun h ↦ ⟨fun b ↦ ?_, fun w ↦ ?_⟩, ?_⟩
    · simpa [Pi.single_apply, edgeDot_coboundary0] using
        (hsymm (Pi.single b 1, 0)).symm.trans (h _ ⟨(Pi.single b 1, 0), rfl⟩)
    · simpa [Pi.single_apply, edgeDot_coboundary0] using
        (hsymm (0, Pi.single w 1)).symm.trans (h _ ⟨(0, Pi.single w 1), rfl⟩)
    · rintro ⟨hb, hw⟩ _ ⟨p, rfl⟩; rw [hsymm, edgeDot_coboundary0]; simp [hb, hw]
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    Module.finrank_fintype_fun_eq_card] at hrk
  have hcob := finrank_range_coboundary0 hΓ; omega

/-- For any connected finite bipartite ribbon graph `Γ`, $\dim_{\mathbb{Z}_2} H_1(\Sigma) = 2g$. -/
theorem finrank_surfaceHomologyZ2 {Γ : BipartiteRibbonGraph.{u}} (hΓ : Γ.IsConnected) :
    Module.finrank (ZMod 2) (SurfaceHomologyZ2 Γ) = 2 * Γ.genus := by
  classical obtain ⟨⟨e₀⟩, hpre⟩ := Γ.isConnected_def.mp hΓ
  have hmap : (BoundarySubmodule Γ).map (CycleSubmodule Γ).subtype =
      LinearMap.range (chainBoundary2 Γ) := by
    ext c; simp only [Submodule.mem_map, mem_boundarySubmodule_iff, Submodule.coe_subtype]
    refine ⟨fun ⟨z, hz, hzc⟩ ↦ hzc ▸ hz,
      fun ⟨u, hu⟩ ↦ ⟨⟨c, LinearMap.mem_ker.mpr ?_⟩, ⟨u, hu⟩, rfl⟩⟩
    rw [← hu]; exact LinearMap.congr_fun (chainBoundary1_comp_chainBoundary2 Γ) u
  have hbd : Module.finrank (ZMod 2) (BoundarySubmodule Γ) =
      Module.finrank (ZMod 2) (LinearMap.range (chainBoundary2 Γ)) :=
    (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.trans (by rw [hmap])
  have hker2 : LinearMap.ker (chainBoundary2 Γ) = ZMod 2 ∙ (fun _ : Γ.Face ↦ (1 : ZMod 2)) := by
    ext u; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun hu ↦ ⟨u (Quotient.mk'' e₀), funext fun f ↦ ?_⟩,
      fun ⟨c, hc⟩ ↦ by subst hc; ext e; simp [CharTwo.add_self_eq_zero]⟩
    obtain ⟨e, rfl⟩ := Quotient.exists_rep f; let g x := u (Quotient.mk'' x)
    have hW : ∀ x, g (Γ.rotW x) = g x := fun x ↦
      (CharTwo.add_eq_zero.mp (by simpa [g] using congrFun hu x)).symm
    have hB : ∀ x, g (Γ.rotB x) = g x := fun x ↦ (hW (Γ.rotB x)).symm.trans <| congrArg u <|
      (mk_face_rotW_eq_rotB_inv Γ (Γ.rotB x)).trans
        (congrArg Quotient.mk'' (Γ.rotB.symm_apply_apply x))
    obtain ⟨σ, rfl⟩ := @MulAction.exists_smul_eq _ _ _ hpre e₀ e
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact (rotationGroup_invariant Γ (f := g) hB hW σ.2 e₀).symm
  have hrk2 := LinearMap.finrank_range_add_finrank_ker (chainBoundary2 Γ)
  rw [Module.finrank_fintype_fun_eq_card, ← Γ.faceCount_def, ← hbd, hker2,
    finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h (Quotient.mk'' e₀)))] at hrk2
  have hcyc := finrank_cycleSubmodule_add hΓ
  have hquot := Submodule.finrank_quotient_add_finrank (BoundarySubmodule Γ)
  change Module.finrank (ZMod 2) (SurfaceHomologyZ2 Γ) +
    Module.finrank (ZMod 2) (BoundarySubmodule Γ) = Module.finrank (ZMod 2) (CycleSubmodule Γ)
    at hquot
  have hgen := hΓ.two_sub_two_mul_genus; rw [Γ.eulerChar_def] at hgen; omega

end ChainComplex

/-! ### 2. Cycle and Surface Intersection Form -/

section IntersectionForm

private def projBilin {X : Type*} (S : Submodule (ZMod 2) (X → ZMod 2)) (x y : X) :
    LinearMap.BilinForm (ZMod 2) S where
  toFun u := { toFun := fun v ↦ u.1 x * v.1 y, map_add' := fun _ _ ↦ mul_add _ _ _
               map_smul' := fun _ _ ↦ by simp [mul_left_comm] }
  map_add' _ _ := by ext; exact add_mul _ _ _
  map_smul' _ _ := by ext; simp [mul_assoc]
private def cyclicPairSum {n : ℕ} {α : Type*} (ord : Fin n ≃ α) (u v : α → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, if j < i then u (ord i) * v (ord j) else 0
private lemma finRotate_lt_add {m : ℕ} (i j : Fin (m + 1)) :
    (if j < finRotate (m + 1) i then (1 : ZMod 2) else 0) + (if j < i then 1 else 0) =
      (if j = i then 1 else 0) + (if i = Fin.last m then 1 else 0) := by
  have hi := Fin.coe_finRotate_eq_ite i
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_last, hi]; split_ifs <;> first | omega | decide
private lemma finRotate_prefix_add {d : ℕ} (f : Fin d → ZMod 2) (hf : ∑ j, f j = 0) (k : Fin d) :
    (∑ j : Fin d, if j < finRotate d k then f j else 0) +
      (∑ j : Fin d, if j < k then f j else 0) = f k := by
  rcases d with _ | m; · exact k.elim0
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin (m + 1),
      (if j < finRotate (m + 1) k then f j else 0) + (if j < k then f j else 0) =
      (if j = k then f j else 0) + (if k = Fin.last m then (1 : ZMod 2) else 0) * f j := fun j ↦ by
    simpa only [add_mul, one_mul, zero_mul, ite_mul] using congrArg (· * f j) (finRotate_lt_add k j)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hf, mul_zero, add_zero]; simp
private lemma cyclicPairSum_finRotate_pow {n : ℕ} {α : Type*} [Fintype α] (ord : Fin n ≃ α)
    {u v : α → ZMod 2} (hu : ∑ x : α, u x = 0) (hv : ∑ x : α, v x = 0) (r : ℕ) :
    cyclicPairSum (((finRotate n) ^ r).trans ord) u v = cyclicPairSum ord u v := by
  have hstep : ∀ ord' : Fin n ≃ α,
      cyclicPairSum ((finRotate n).trans ord') u v = cyclicPairSum ord' u v := fun ord' ↦ by
    rcases n with _ | m; · simp [cyclicPairSum]
    let U i := u (ord' (finRotate (m + 1) i)); let V j := v (ord' (finRotate (m + 1) j))
    have hU : ∑ i, U i = 0 :=
      (Equiv.sum_comp (finRotate (m + 1)) (u ∘ ord')).trans ((ord'.sum_comp u).trans hu)
    have hV : ∑ j, V j = 0 :=
      (Equiv.sum_comp (finRotate (m + 1)) (v ∘ ord')).trans ((ord'.sum_comp v).trans hv)
    have hre : cyclicPairSum ord' u v =
        ∑ i, ∑ j, if finRotate (m + 1) j < finRotate (m + 1) i then U i * V j else 0 := by
      unfold cyclicPairSum; rw [← Equiv.sum_comp (finRotate (m + 1))]
      exact Finset.sum_congr rfl fun _ _ ↦ (Equiv.sum_comp (finRotate (m + 1)) _).symm
    have hind : ∀ i j : Fin (m + 1),
        (if finRotate (m + 1) j < finRotate (m + 1) i then U i * V j else 0) =
        (if j < i then U i * V j else 0) + (if i = Fin.last m then U i * V j else 0) +
          (if j = Fin.last m then U i * V j else 0) := fun i j ↦ by
      have hc : (if finRotate (m + 1) j < finRotate (m + 1) i then (1 : ZMod 2) else 0) =
          (if j < i then 1 else 0) + (if i = Fin.last m then 1 else 0) +
            (if j = Fin.last m then 1 else 0) := by
        have hi := Fin.coe_finRotate_eq_ite i; have hj := Fin.coe_finRotate_eq_ite j
        simp only [Fin.lt_def, Fin.ext_iff, Fin.val_last, hj, hi]
        split_ifs <;> first | omega | decide
      simpa only [add_mul, one_mul, zero_mul, ite_mul] using congrArg (· * (U i * V j)) hc
    simp_rw [hre, hind, Finset.sum_add_distrib]
    rw [show (∑ i, ∑ j, if i = Fin.last m then U i * V j else 0) = 0 by simp [← Finset.mul_sum, hV],
      show (∑ i, ∑ j, if j = Fin.last m then U i * V j else 0) = 0 by
        rw [Finset.sum_comm]; simp [← Finset.sum_mul, hU], add_zero, add_zero]; rfl
  induction r with | zero => rfl | succ r ih =>
    rw [show ((finRotate n) ^ (r + 1)).trans ord =
      (finRotate n).trans (((finRotate n) ^ r).trans ord) by ext k; simp [pow_succ], hstep, ih]
private lemma cycleOrder_finRotate {d : ℕ} {α β : Type*} (f : α → β) (σ : Perm β)
    (ord : Fin d ≃ α) (hd : 0 < d) (hord : ∀ k : Fin d, f (ord k) = (σ ^ k.val) (f (ord ⟨0, hd⟩)))
    (hpow : (σ ^ d) (f (ord ⟨0, hd⟩)) = f (ord ⟨0, hd⟩)) (k : Fin d) :
    f (ord (finRotate d k)) = σ (f (ord k)) := by
  rcases d with _ | m; · cases hd
  rw [hord (finRotate (m + 1) k), Fin.coe_finRotate_eq_ite]; split_ifs with hk
  · have hk' : (σ ^ (k.val + 1)) (f (ord ⟨0, hd⟩)) = (σ ^ (m + 1)) (f (ord ⟨0, hd⟩)) := by rw [hk]
    rw [pow_zero, Perm.one_apply, ← hpow, ← hk', pow_succ', Perm.mul_apply, ← hord]
  · rw [pow_succ', Perm.mul_apply, ← hord]
private lemma eq_finRotate_pow_trans {d : ℕ} {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (σ : Perm β) (ord₁ ord₂ : Fin d ≃ α) (hd : 0 < d)
    (h1 : ∀ k : Fin d, f (ord₁ k) = (σ ^ k.val) (f (ord₁ ⟨0, hd⟩)))
    (h2 : ∀ k : Fin d, f (ord₂ k) = (σ ^ k.val) (f (ord₂ ⟨0, hd⟩)))
    (hpow : (σ ^ d) (f (ord₁ ⟨0, hd⟩)) = f (ord₁ ⟨0, hd⟩)) :
    ∃ r : ℕ, ord₂ = ((finRotate d) ^ r).trans ord₁ := by
  rcases d with _ | m; · cases hd
  let r := (ord₁.symm (ord₂ 0)).val; refine ⟨r, ?_⟩
  have hstep1 := cycleOrder_finRotate f σ ord₁ hd h1 hpow
  have hrot_pow : ∀ (n : ℕ) (k : Fin (m + 1)),
      f (ord₁ (((finRotate (m + 1)) ^ n) k)) = (σ ^ n) (f (ord₁ k)) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      intro k; rw [pow_succ', Perm.mul_apply, hstep1, ih, pow_succ', Perm.mul_apply]
  ext k; apply hf
  have hr0 : f (ord₂ 0) = (σ ^ r) (f (ord₁ 0)) := by
    rw [show ord₂ 0 = ord₁ ⟨r, (ord₁.symm (ord₂ 0)).isLt⟩ by simp [r], h1]; rfl
  have hk0 : ((finRotate (m + 1) ^ k.val) 0) = k := by
    obtain ⟨kv, hkv⟩ := k; induction kv with | zero => rfl | succ kv ih =>
      rw [pow_succ', Perm.mul_apply, ih (Nat.lt_of_succ_lt hkv), Fin.ext_iff,
        Fin.coe_finRotate_of_add_one_lt hkv]
  have hcomm : (finRotate (m + 1) ^ k.val) ((finRotate (m + 1) ^ r) 0) =
      (finRotate (m + 1) ^ r) k := by
    rw [← Perm.mul_apply, ← pow_add, add_comm k.val r, pow_add, Perm.mul_apply, hk0]
  rw [h2, show (⟨0, hd⟩ : Fin (m + 1)) = 0 from rfl, hr0, ← hrot_pow r 0, ← hrot_pow k.val, hcomm,
    Equiv.trans_apply]
private lemma cyclicPairSum_symm {n : ℕ} {α : Type*} [Fintype α] (ord : Fin n ≃ α)
    {u v : α → ZMod 2} (hu : ∑ x : α, u x = 0) :
    cyclicPairSum ord u v + cyclicPairSum ord v u = ∑ x : α, u x * v x := by
  refine CharTwo.add_eq_zero.mp ?_; unfold cyclicPairSum
  rw [Finset.sum_comm (f := fun i j ↦ if j < i then v (ord i) * u (ord j) else 0),
    ← ord.sum_comp (fun x ↦ u x * v x), ← Finset.sum_add_distrib]
  have htri : ∀ i j : Fin n, (if j < i then u (ord i) * v (ord j) else 0) +
      (if i < j then v (ord j) * u (ord i) else 0) +
      (if i = j then u (ord i) * v (ord j) else 0) = u (ord i) * v (ord j) := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h <;> simp [*, lt_asymm, ne_of_lt, ne_of_gt, mul_comm]
  simp_rw [show ∀ i : Fin n, u (ord i) * v (ord i) =
      ∑ j : Fin n, if i = j then u (ord i) * v (ord j) else 0 from fun i ↦ by simp,
    ← Finset.sum_add_distrib, htri, ← Finset.mul_sum, ← Finset.sum_mul, (ord.sum_comp u).trans hu,
    zero_mul]
private lemma cyclicPairSum_add_finRotate {n : ℕ} {α : Type*} [Fintype α] (ord : Fin n ≃ α)
    (g : Fin n → ZMod 2) {z : α → ZMod 2} (hz : ∑ x : α, z x = 0) :
    (∑ i : Fin n, ∑ j : Fin n, if j < i then (g i + g (finRotate n i)) * z (ord j) else 0) =
      ∑ i : Fin n, g (finRotate n i) * z (ord i) := by
  simp only [add_mul, ite_add_zero, Finset.sum_add_distrib]
  rw [← Equiv.sum_comp (finRotate n) (fun i ↦ ∑ j : Fin n, if j < i then g i * z (ord j) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [show ∀ (c : ZMod 2) (p : Prop) [Decidable p] (d : ZMod 2),
    (if p then c * d else 0) = c * if p then d else 0 from fun _ _ _ _ ↦ by split_ifs <;> simp,
    ← Finset.mul_sum]
  rw [← mul_add, finRotate_prefix_add (fun j ↦ z (ord j)) ((ord.sum_comp z).trans hz) i]

/-- Arbitrary choice of ciliation on `Γ`. -/
noncomputable def defaultCiliation (Γ : BipartiteRibbonGraph.{u}) : Ciliation Γ where
  firstBlack b := ⟨(Γ.blackEnd_surjective b).choose, (Γ.blackEnd_surjective b).choose_spec⟩
  firstWhite w := ⟨(Γ.whiteEnd_surjective w).choose, (Γ.whiteEnd_surjective w).choose_spec⟩

/-- Raw ciliation-ordered algebraic intersection pairing on 1-chains of `Γ`. -/
noncomputable def rawIntersectionForm {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (u v : Γ.E → ZMod 2) : ZMod 2 :=
  (∑ b : Γ.B, ∑ i : Fin (Γ.blackDegree b), ∑ j : Fin (Γ.blackDegree b),
      if j < i then u (cil.blackOrder b i).1 * v (cil.blackOrder b j).1 else 0) +
    ∑ w : Γ.W, ∑ i : Fin (Γ.whiteDegree w), ∑ j : Fin (Γ.whiteDegree w),
      if j < i then u (cil.whiteOrder w i).1 * v (cil.whiteOrder w j).1 else 0
theorem rawIntersectionForm_def {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (u v : Γ.E → ZMod 2) : rawIntersectionForm cil u v =
      (∑ b : Γ.B, ∑ i : Fin (Γ.blackDegree b), ∑ j : Fin (Γ.blackDegree b),
          if j < i then u (cil.blackOrder b i).1 * v (cil.blackOrder b j).1 else 0) +
        ∑ w : Γ.W, ∑ i : Fin (Γ.whiteDegree w), ∑ j : Fin (Γ.whiteDegree w),
          if j < i then u (cil.whiteOrder w i).1 * v (cil.whiteOrder w j).1 else 0 := by rfl

/-- Fiber-indexed form of `rawIntersectionForm` via `blackPos` and `whitePos`. -/
theorem rawIntersectionForm_eq_pos {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (u v : Γ.E → ZMod 2) : rawIntersectionForm cil u v =
      (∑ b : Γ.B, ∑ x : IncidentBlack Γ b, ∑ y : IncidentBlack Γ b,
          if (cil.blackPos y.1).val < (cil.blackPos x.1).val then u x.1 * v y.1 else 0) +
        ∑ w : Γ.W, ∑ x : IncidentWhite Γ w, ∑ y : IncidentWhite Γ w,
          if (cil.whitePos y.1).val < (cil.whitePos x.1).val then u x.1 * v y.1 else 0 := by
  have hpos : ∀ {d : ℕ} {α : Type u} [Fintype α] (ord : Fin d ≃ α) (pos : α → ℕ)
      (_ : ∀ x, (ord.symm x).val = pos x) (f g : α → ZMod 2),
      (∑ i : Fin d, ∑ j : Fin d, if j < i then f (ord i) * g (ord j) else 0) =
        ∑ x : α, ∑ y : α, if pos y < pos x then f x * g y else 0 := fun ord pos hp f g ↦ by
    rw [← ord.symm.sum_comp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← ord.symm.sum_comp]; exact Finset.sum_congr rfl fun y _ ↦ by simp [Fin.lt_def, hp]
  rw [rawIntersectionForm_def]; congr 1
  · exact Finset.sum_congr rfl fun b _ ↦ hpos (cil.blackOrder b) (fun x ↦ (cil.blackPos x.1).val)
      (fun ⟨e, h⟩ ↦ by subst h; rw [cil.blackPos_def]) (fun x ↦ u x.1) (fun y ↦ v y.1)
  · exact Finset.sum_congr rfl fun w _ ↦ hpos (cil.whiteOrder w) (fun x ↦ (cil.whitePos x.1).val)
      (fun ⟨e, h⟩ ↦ by subst h; rw [cil.whitePos_def]) (fun x ↦ u x.1) (fun y ↦ v y.1)

/-- On 1-cycles `z₁, z₂ ∈ CycleSubmodule Γ`, `rawIntersectionForm` is independent of ciliation. -/
theorem rawIntersectionForm_ciliation_indep {Γ : BipartiteRibbonGraph.{u}}
    (cil₁ cil₂ : Ciliation Γ) (z₁ z₂ : CycleSubmodule Γ) :
    rawIntersectionForm cil₁ z₁.1 z₂.1 = rawIntersectionForm cil₂ z₁.1 z₂.1 := by
  obtain ⟨hz₁B, hz₁W⟩ := (mem_cycleSubmodule_iff Γ).mp z₁.2
  obtain ⟨hz₂B, hz₂W⟩ := (mem_cycleSubmodule_iff Γ).mp z₂.2
  change (∑ b, cyclicPairSum (cil₁.blackOrder b) (fun x ↦ z₁.1 x.1) (fun x ↦ z₂.1 x.1)) +
      (∑ w, cyclicPairSum (cil₁.whiteOrder w) (fun x ↦ z₁.1 x.1) (fun x ↦ z₂.1 x.1)) =
    (∑ b, cyclicPairSum (cil₂.blackOrder b) (fun x ↦ z₁.1 x.1) (fun x ↦ z₂.1 x.1)) +
      (∑ w, cyclicPairSum (cil₂.whiteOrder w) (fun x ↦ z₁.1 x.1) (fun x ↦ z₂.1 x.1))
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    obtain ⟨r, hr⟩ := eq_finRotate_pow_trans Subtype.val_injective Γ.rotB⁻¹ (cil₁.blackOrder b)
      (cil₂.blackOrder b) (Γ.blackDegree_pos b)
      (fun k ↦ by rw [cil₁.blackOrder_apply, cil₁.blackOrder_apply]; simp)
      (fun k ↦ by rw [cil₂.blackOrder_apply, cil₂.blackOrder_apply]; simp)
      (rotBInv_pow_blackDegree Γ b _)
    exact (hr ▸ cyclicPairSum_finRotate_pow (cil₁.blackOrder b) (hz₁B b) (hz₂B b) r).symm
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨r, hr⟩ := eq_finRotate_pow_trans Subtype.val_injective Γ.rotW (cil₁.whiteOrder w)
      (cil₂.whiteOrder w) (Γ.whiteDegree_pos w)
      (fun k ↦ by rw [cil₁.whiteOrder_apply, cil₁.whiteOrder_apply]; simp)
      (fun k ↦ by rw [cil₂.whiteOrder_apply, cil₂.whiteOrder_apply]; simp)
      (rotW_pow_whiteDegree Γ w _)
    exact (hr ▸ cyclicPairSum_finRotate_pow (cil₁.whiteOrder w) (hz₁W w) (hz₂W w) r).symm

/-- Every face boundary pairs to `0` against any 1-cycle under `rawIntersectionForm`. -/
theorem rawIntersectionForm_faceBoundary_left {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (f : Γ.Face) (z : CycleSubmodule Γ) : rawIntersectionForm cil (faceBoundary Γ f) z.1 = 0 := by
  classical
  obtain ⟨hzB, hzW⟩ := (mem_cycleSubmodule_iff Γ).mp z.2; rw [rawIntersectionForm_def]
  let F : Γ.E → ZMod 2 := fun e ↦ (if (Quotient.mk'' (Γ.rotW e) : Γ.Face) = f then 1 else 0) * z.1 e
  have hfib : ∀ {d : ℕ} {α : Type u} [Fintype α] (val : α → Γ.E) (σ : Perm Γ.E) (ord : Fin d ≃ α)
      (hd : 0 < d), (∀ k, val (ord k) = (σ ^ k.val) (val (ord ⟨0, hd⟩))) →
      ((σ ^ d) (val (ord ⟨0, hd⟩)) = val (ord ⟨0, hd⟩)) →
      (∀ e, (Quotient.mk'' (Γ.rotW e) : Γ.Face) = Quotient.mk'' (σ e)) →
      (∑ x : α, z.1 (val x) = 0) →
      (∑ i : Fin d, ∑ j : Fin d, if j < i then faceBoundary Γ f (val (ord i)) * z.1 (val (ord j))
        else 0) = ∑ x : α, F (val x) := fun {d} {_} _ val σ ord hd hord hpow hmk hz ↦ by
    have hstep := cycleOrder_finRotate val σ ord hd hord hpow
    let g i := if (Quotient.mk'' (val (ord i)) : Γ.Face) = f then (1 : ZMod 2) else 0
    simp_rw [show ∀ i, faceBoundary Γ f (val (ord i)) = g i + g (finRotate d i) from fun i ↦ by
      rw [faceBoundary_apply, hmk, ← hstep]]
    rw [cyclicPairSum_add_finRotate ord g hz, ← ord.sum_comp (fun x ↦ F (val x))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [g, F, hstep, hmk]
  rw [Finset.sum_congr rfl fun b _ ↦ hfib Subtype.val Γ.rotB⁻¹ (cil.blackOrder b)
        (Γ.blackDegree_pos b) (fun k ↦ by rw [cil.blackOrder_apply, cil.blackOrder_apply]; simp)
        (rotBInv_pow_blackDegree Γ b _) (mk_face_rotW_eq_rotB_inv Γ) (hzB b),
      Finset.sum_congr rfl fun w _ ↦ hfib Subtype.val Γ.rotW (cil.whiteOrder w)
        (Γ.whiteDegree_pos w) (fun k ↦ by rw [cil.whiteOrder_apply, cil.whiteOrder_apply]; simp)
        (rotW_pow_whiteDegree Γ w _) (fun _ ↦ rfl) (hzW w),
      sum_fiber_eq Γ Γ.blackEnd F, sum_fiber_eq Γ Γ.whiteEnd F, CharTwo.add_self_eq_zero]

/-- Canonical ciliation-independent mod-2 intersection form on `CycleSubmodule Γ`. -/
noncomputable def cycleIntersectionForm (Γ : BipartiteRibbonGraph.{u}) :
    LinearMap.BilinForm (ZMod 2) (CycleSubmodule Γ) :=
  let cil := defaultCiliation Γ
  (∑ b : Γ.B, ∑ i : Fin (Γ.blackDegree b), ∑ j : Fin (Γ.blackDegree b),
      if j < i then projBilin (CycleSubmodule Γ) (cil.blackOrder b i).1 (cil.blackOrder b j).1
      else 0) +
    ∑ w : Γ.W, ∑ i : Fin (Γ.whiteDegree w), ∑ j : Fin (Γ.whiteDegree w),
      if j < i then projBilin (CycleSubmodule Γ) (cil.whiteOrder w i).1 (cil.whiteOrder w j).1
      else 0
theorem cycleIntersectionForm_eq_raw {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (z₁ z₂ : CycleSubmodule Γ) :
    cycleIntersectionForm Γ z₁ z₂ = rawIntersectionForm cil z₁.1 z₂.1 := by
  rw [← rawIntersectionForm_ciliation_indep (defaultCiliation Γ) cil z₁ z₂]
  simp only [cycleIntersectionForm, rawIntersectionForm_def, LinearMap.add_apply,
    LinearMap.sum_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- The cycle intersection form is symmetric over $\mathbb{Z}_2$. -/
theorem cycleIntersectionForm_isSymm (Γ : BipartiteRibbonGraph.{u}) :
    (cycleIntersectionForm Γ).IsSymm := ⟨fun z₁ z₂ ↦ by
  let cil := defaultCiliation Γ; obtain ⟨hz₁B, hz₁W⟩ := (mem_cycleSubmodule_iff Γ).mp z₁.2
  rw [cycleIntersectionForm_eq_raw cil, cycleIntersectionForm_eq_raw cil]
  refine CharTwo.add_eq_zero.mp ?_
  change ((∑ b, cyclicPairSum (cil.blackOrder b) (fun x ↦ z₁.1 x.1) (fun x ↦ z₂.1 x.1)) +
      ∑ w, cyclicPairSum (cil.whiteOrder w) (fun x ↦ z₁.1 x.1) (fun x ↦ z₂.1 x.1)) +
    ((∑ b, cyclicPairSum (cil.blackOrder b) (fun x ↦ z₂.1 x.1) (fun x ↦ z₁.1 x.1)) +
      ∑ w, cyclicPairSum (cil.whiteOrder w) (fun x ↦ z₂.1 x.1) (fun x ↦ z₁.1 x.1)) = 0
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [cyclicPairSum_symm _ (hz₁B _), cyclicPairSum_symm _ (hz₁W _)]
  rw [sum_fiber_eq Γ Γ.blackEnd (fun e ↦ z₁.1 e * z₂.1 e),
    sum_fiber_eq Γ Γ.whiteEnd (fun e ↦ z₁.1 e * z₂.1 e), CharTwo.add_self_eq_zero]⟩
theorem cycleIntersectionForm_comm {Γ : BipartiteRibbonGraph.{u}} (z₁ z₂ : CycleSubmodule Γ) :
    cycleIntersectionForm Γ z₁ z₂ = cycleIntersectionForm Γ z₂ z₁ :=
  (cycleIntersectionForm_isSymm Γ).eq z₁ z₂

private lemma dvd_four_fiber_pair {Γ : BipartiteRibbonGraph.{u}} {V : Type*} [Fintype V]
    [DecidableEq V] (endMap : Γ.E → V) {deg : V → ℕ}
    (ord : ∀ v, Fin (deg v) ≃ {e : Γ.E // endMap e = v}) {z : Γ.E → ZMod 2}
    (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0) :
    4 ∣ (∑ e : Γ.E, (z e).val) + 2 * ∑ v : V, ∑ i : Fin (deg v), ∑ j : Fin (deg v),
      if j < i then (z (ord v i).1).val * (z (ord v j).1).val else 0 := by
  have hZ2 : ∀ c : ZMod 2, c.val * c.val = c.val := by decide
  have hsq : ∀ {n : ℕ} (w : Fin n → ℕ), (∀ i, w i * w i = w i) → (∑ i, w i) * (∑ j, w j) =
      (∑ i, w i) + 2 * ∑ i, ∑ j, if j < i then w i * w j else 0 := fun w hw ↦ by
    have h1 : (∑ i, ∑ j, if i < j then w i * w j else 0) =
        ∑ i, ∑ j, if j < i then w i * w j else 0 :=
      Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        split_ifs <;> ring
    have htwo : 2 * (∑ i, ∑ j, if j < i then w i * w j else 0) =
        (∑ i, ∑ j, if j < i then w i * w j else 0) +
          ∑ i, ∑ j, if i < j then w i * w j else 0 := by rw [two_mul, h1]
    rw [show (∑ i, w i) * (∑ j, w j) = ∑ i, ∑ j, w i * w j from
        (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _),
      show (∑ i, w i) = ∑ i, ∑ j, if i = j then w i * w j else 0 by simp [hw],
      htwo, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rcases lt_trichotomy i j with h | rfl | h <;> simp [*, lt_asymm, ne_of_lt, ne_of_gt]
  have hv : ∀ v : V, 4 ∣ (∑ x : {e // endMap e = v}, (z x.1).val) +
      2 * ∑ i : Fin (deg v), ∑ j : Fin (deg v),
        if j < i then (z (ord v i).1).val * (z (ord v j).1).val else 0 := fun v ↦ by
    obtain ⟨k, hk⟩ := ZMod.natCast_eq_zero_iff_even.mp
      (show (((∑ x : {e // endMap e = v}, (z x.1).val) : ℕ) : ZMod 2) = 0 by
        simpa [Nat.cast_sum, ZMod.natCast_zmod_val] using hz v)
    have hs := hsq (fun i ↦ (z (ord v i).1).val) (fun _ ↦ hZ2 _)
    rw [(ord v).sum_comp (fun x ↦ (z x.1).val)] at hs
    exact ⟨k * k, hs.symm.trans (by rw [hk]; ring)⟩
  simpa [Finset.sum_add_distrib, Finset.mul_sum, sum_fiber_eq Γ endMap (fun e ↦ (z e).val)] using
    Finset.dvd_sum fun v (_ : v ∈ Finset.univ) ↦ hv v

/-- The cycle intersection form is alternating (`B z z = 0` for every 1-cycle `z`). -/
theorem cycleIntersectionForm_isAlt (Γ : BipartiteRibbonGraph.{u}) :
    (cycleIntersectionForm Γ).IsAlt := fun z ↦ by
  classical
  let cil := defaultCiliation Γ; obtain ⟨hzB, hzW⟩ := (mem_cycleSubmodule_iff Γ).mp z.2
  obtain ⟨m₁, hm₁⟩ := dvd_four_fiber_pair Γ.blackEnd cil.blackOrder hzB
  obtain ⟨m₂, hm₂⟩ := dvd_four_fiber_pair Γ.whiteEnd cil.whiteOrder hzW
  obtain ⟨m₃, hm₃⟩ : 2 ∣ ∑ e : Γ.E, (z.1 e).val := by
    rw [← sum_fiber_eq Γ Γ.blackEnd (fun e ↦ (z.1 e).val)]
    refine Finset.dvd_sum fun b _ ↦ (ZMod.natCast_eq_zero_iff_even.mp ?_).two_dvd
    simpa [Nat.cast_sum, ZMod.natCast_zmod_val] using hzB b
  let PB := ∑ b, ∑ i : Fin (Γ.blackDegree b), ∑ j : Fin (Γ.blackDegree b),
    if j < i then (z.1 (cil.blackOrder b i).1).val * (z.1 (cil.blackOrder b j).1).val else 0
  let PW := ∑ w, ∑ i : Fin (Γ.whiteDegree w), ∑ j : Fin (Γ.whiteDegree w),
    if j < i then (z.1 (cil.whiteOrder w i).1).val * (z.1 (cil.whiteOrder w j).1).val else 0
  rw [cycleIntersectionForm_eq_raw cil, rawIntersectionForm_def]
  refine Eq.trans (b := ((PB + PW : ℕ) : ZMod 2)) ?_ (ZMod.natCast_eq_zero_iff_even.mpr
    ⟨m₁ + m₂ - m₃, by dsimp only [PB, PW]; omega⟩)
  dsimp only [PB, PW]; push_cast
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
@[simp] theorem cycleIntersectionForm_self {Γ : BipartiteRibbonGraph.{u}} (z : CycleSubmodule Γ) :
    cycleIntersectionForm Γ z z = 0 := cycleIntersectionForm_isAlt Γ z
@[simp] theorem cycleIntersectionForm_faceBoundary {Γ : BipartiteRibbonGraph.{u}}
    (f : Γ.Face) (z : CycleSubmodule Γ) :
    cycleIntersectionForm Γ (faceBoundaryCycle Γ f) z = 0 := by
  rw [cycleIntersectionForm_eq_raw (defaultCiliation Γ)]
  exact rawIntersectionForm_faceBoundary_left _ f z
@[simp] theorem cycleIntersectionForm_faceBoundary_right {Γ : BipartiteRibbonGraph.{u}}
    (z : CycleSubmodule Γ) (f : Γ.Face) :
    cycleIntersectionForm Γ z (faceBoundaryCycle Γ f) = 0 := by
  rw [cycleIntersectionForm_comm, cycleIntersectionForm_faceBoundary]
private lemma cycleIntersectionForm_boundary_left {Γ : BipartiteRibbonGraph.{u}}
    {b z : CycleSubmodule Γ} (hb : b ∈ BoundarySubmodule Γ) :
    cycleIntersectionForm Γ b z = 0 := by
  obtain ⟨u, hu⟩ := hb; have hu' : chainBoundary2 Γ u = b.1 := hu
  rw [show b = ∑ f : Γ.Face, u f • faceBoundaryCycle Γ f by
    ext e; rw [← hu', chainBoundary2_def]; simp [Finset.sum_apply], map_sum, LinearMap.sum_apply]
  simp [cycleIntersectionForm_faceBoundary]

/-- Canonical mod-2 algebraic intersection form $\mathrm{int}(\xi, \xi')$ on $H_1(\Sigma)$. -/
noncomputable def surfaceIntersectionForm (Γ : BipartiteRibbonGraph.{u}) :
    LinearMap.BilinForm (ZMod 2) (SurfaceHomologyZ2 Γ) :=
  let rightLift : CycleSubmodule Γ →ₗ[ZMod 2]
      (CycleSubmodule Γ ⧸ BoundarySubmodule Γ) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z₁ ↦ (BoundarySubmodule Γ).liftQ (cycleIntersectionForm Γ z₁) fun b hb ↦ by
        rw [LinearMap.mem_ker, cycleIntersectionForm_comm]
        exact cycleIntersectionForm_boundary_left hb
      map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ by simp }
  (BoundarySubmodule Γ).liftQ rightLift fun b hb ↦ LinearMap.mem_ker.mpr <|
    Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦ cycleIntersectionForm_boundary_left hb
@[simp] theorem surfaceIntersectionForm_toSurfaceHomology {Γ : BipartiteRibbonGraph.{u}}
    (z₁ z₂ : CycleSubmodule Γ) :
    surfaceIntersectionForm Γ (toSurfaceHomology Γ z₁) (toSurfaceHomology Γ z₂) =
      cycleIntersectionForm Γ z₁ z₂ := by
  unfold surfaceIntersectionForm toSurfaceHomology; dsimp only; exact Submodule.liftQ_apply _ _ _
theorem surfaceIntersectionForm_apply_raw {Γ : BipartiteRibbonGraph.{u}} (cil : Ciliation Γ)
    (z₁ z₂ : CycleSubmodule Γ) :
    surfaceIntersectionForm Γ (toSurfaceHomology Γ z₁) (toSurfaceHomology Γ z₂) =
      rawIntersectionForm cil z₁.1 z₂.1 := by
  rw [surfaceIntersectionForm_toSurfaceHomology, cycleIntersectionForm_eq_raw cil z₁ z₂]

/-- The surface intersection form on $H_1(\Sigma, \mathbb{Z}_2)$ is alternating. -/
theorem surfaceIntersectionForm_isAlt (Γ : BipartiteRibbonGraph.{u}) :
    (surfaceIntersectionForm Γ).IsAlt := fun ξ ↦ by
  obtain ⟨z, rfl⟩ := toSurfaceHomology_surjective Γ ξ
  rw [surfaceIntersectionForm_toSurfaceHomology]; exact cycleIntersectionForm_isAlt Γ z

/-- The surface intersection form on $H_1(\Sigma, \mathbb{Z}_2)$ is symmetric. -/
theorem surfaceIntersectionForm_isSymm (Γ : BipartiteRibbonGraph.{u}) :
    (surfaceIntersectionForm Γ).IsSymm := ⟨fun ξ₁ ξ₂ ↦ by
  obtain ⟨z₁, rfl⟩ := toSurfaceHomology_surjective Γ ξ₁
  obtain ⟨z₂, rfl⟩ := toSurfaceHomology_surjective Γ ξ₂
  rw [surfaceIntersectionForm_toSurfaceHomology, surfaceIntersectionForm_toSurfaceHomology]
  exact cycleIntersectionForm_comm z₁ z₂⟩
@[simp] theorem surfaceIntersectionForm_self {Γ : BipartiteRibbonGraph.{u}}
    (ξ : SurfaceHomologyZ2 Γ) : surfaceIntersectionForm Γ ξ ξ = 0 :=
  surfaceIntersectionForm_isAlt Γ ξ
theorem surfaceIntersectionForm_comm {Γ : BipartiteRibbonGraph.{u}}
    (ξ₁ ξ₂ : SurfaceHomologyZ2 Γ) :
    surfaceIntersectionForm Γ ξ₁ ξ₂ = surfaceIntersectionForm Γ ξ₂ ξ₁ :=
  (surfaceIntersectionForm_isSymm Γ).eq ξ₁ ξ₂

end IntersectionForm

/-! ### 3. Nondegeneracy of the Surface Intersection Form -/

section Nondegeneracy

private def vertexPrefix {Γ : BipartiteRibbonGraph.{u}} {V : Type u} (endMap : Γ.E → V)
    {deg : V → ℕ} (ord : ∀ v, Fin (deg v) ≃ {e : Γ.E // endMap e = v}) (z : Γ.E → ZMod 2)
    (e : Γ.E) : ZMod 2 :=
  ∑ j : Fin (deg (endMap e)),
    if j < (ord (endMap e)).symm ⟨e, rfl⟩ then z (ord (endMap e) j).1 else 0
private lemma vertexPrefix_eq {Γ : BipartiteRibbonGraph.{u}} {V : Type u} (endMap : Γ.E → V)
    {deg : V → ℕ} (ord : ∀ v, Fin (deg v) ≃ {e : Γ.E // endMap e = v}) (z : Γ.E → ZMod 2)
    {v : V} (x : {e : Γ.E // endMap e = v}) :
    vertexPrefix endMap ord z x.1 =
      ∑ j : Fin (deg v), if j < (ord v).symm x then z (ord v j).1 else 0 := by
  rcases x with ⟨e, rfl⟩; rfl
private lemma vertexPrefix_step {Γ : BipartiteRibbonGraph.{u}} {V : Type u} [DecidableEq V]
    (endMap : Γ.E → V) {deg : V → ℕ} (ord : ∀ v, Fin (deg v) ≃ {e : Γ.E // endMap e = v})
    (σ : Perm Γ.E) (hEnd : ∀ e, endMap (σ e) = endMap e) (hd : ∀ v, 0 < deg v)
    (hord : ∀ v (k : Fin (deg v)), (ord v k).1 = (σ ^ k.val) (ord v ⟨0, hd v⟩).1)
    (hpow : ∀ v, (σ ^ deg v) (ord v ⟨0, hd v⟩).1 = (ord v ⟨0, hd v⟩).1)
    {z : Γ.E → ZMod 2} (hz : ∀ v, ∑ x : {e : Γ.E // endMap e = v}, z x.1 = 0) (e : Γ.E) :
    vertexPrefix endMap ord z (σ e) + vertexPrefix endMap ord z e = z e := by
  let v := endMap e; let x : {e' : Γ.E // endMap e' = v} := ⟨e, rfl⟩
  let x' : {e' : Γ.E // endMap e' = v} := ⟨σ e, hEnd e⟩; let k := (ord v).symm x
  have hx' : (ord v).symm x' = finRotate (deg v) k := (ord v).injective <| by
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext ((cycleOrder_finRotate Subtype.val σ (ord v) (hd v) (hord v) (hpow v) k).trans
      (congrArg (⇑σ) (congrArg Subtype.val ((ord v).apply_symm_apply x)))).symm
  rw [vertexPrefix_eq endMap ord z x', vertexPrefix_eq endMap ord z x, hx']
  exact (finRotate_prefix_add (fun j ↦ z (ord v j).1)
    (((ord v).sum_comp (fun y ↦ z y.1)).trans (hz v)) k).trans
    (congrArg z (congrArg Subtype.val ((ord v).apply_symm_apply x)))
private lemma sum_order_eq_vertexPrefix {Γ : BipartiteRibbonGraph.{u}} {V : Type u} [Fintype V]
    (endMap : Γ.E → V) {deg : V → ℕ} (ord : ∀ v, Fin (deg v) ≃ {e : Γ.E // endMap e = v})
    (u z : Γ.E → ZMod 2) :
    (∑ v : V, ∑ i : Fin (deg v), ∑ j : Fin (deg v),
        if j < i then u (ord v i).1 * z (ord v j).1 else 0) =
      ∑ e : Γ.E, u e * vertexPrefix endMap ord z e := by
  classical
  rw [← sum_fiber_eq Γ endMap (fun e ↦ u e * vertexPrefix endMap ord z e)]
  refine Finset.sum_congr rfl fun v _ ↦ (ord v).symm.sum_comp _ |>.symm.trans <|
    Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Equiv.apply_symm_apply, vertexPrefix_eq endMap ord z x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- On every connected finite bipartite ribbon graph `Γ`, `surfaceIntersectionForm Γ` is
nondegenerate. -/
theorem surfaceIntersectionForm_nondegenerate {Γ : BipartiteRibbonGraph.{u}}
    (hΓ : Γ.IsConnected) : (surfaceIntersectionForm Γ).Nondegenerate := by
  classical
  have hcancel : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := fun a b c ↦ by
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun ξ hξ ↦ ?_
  obtain ⟨z, rfl⟩ := toSurfaceHomology_surjective Γ ξ
  obtain ⟨hzB, hzW⟩ := (mem_cycleSubmodule_iff Γ).mp z.2; let cil := defaultCiliation Γ
  let PB := vertexPrefix Γ.blackEnd cil.blackOrder z.1
  let PW := vertexPrefix Γ.whiteEnd cil.whiteOrder z.1
  have hraw : ∀ u : Γ.E → ZMod 2, rawIntersectionForm cil u z.1 = ∑ e : Γ.E, u e * (PB e + PW e) :=
    fun u ↦ by
      rw [rawIntersectionForm_def, sum_order_eq_vertexPrefix Γ.blackEnd cil.blackOrder u z.1,
        sum_order_eq_vertexPrefix Γ.whiteEnd cil.whiteOrder u z.1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_add _ _ _).symm
  have hann_mem : edgeDot Γ (PB + PW) ∈ (CycleSubmodule Γ).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]; intro u hu; change ∑ e : Γ.E, u e * (PB e + PW e) = 0
    rw [← hraw u, ← cycleIntersectionForm_eq_raw cil ⟨u, hu⟩ z, cycleIntersectionForm_comm,
      ← surfaceIntersectionForm_toSurfaceHomology]
    exact hξ (toSurfaceHomology Γ ⟨u, hu⟩)
  let M := (LinearMap.range (coboundary0 Γ)).map (edgeDot Γ).toLinearMap
  have hM_le : M ≤ (CycleSubmodule Γ).dualAnnihilator := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩; rw [Submodule.mem_dualAnnihilator]; intro u hu
    obtain ⟨huB, huW⟩ := (mem_cycleSubmodule_iff Γ).mp hu
    rw [LinearEquiv.coe_coe, edgeDot_coboundary0]; simp [huB, huW]
  have hM_eq : M = (CycleSubmodule Γ).dualAnnihilator := by
    refine Submodule.eq_of_le_of_finrank_eq hM_le ?_
    have h1 : Module.finrank (ZMod 2) M =
        Module.finrank (ZMod 2) (LinearMap.range (coboundary0 Γ)) :=
      (Submodule.equivMapOfInjective _ (edgeDot Γ).injective _).finrank_eq.symm
    have h2 := Submodule.finrank_quotient_add_finrank (CycleSubmodule Γ)
    rw [Module.finrank_fintype_fun_eq_card, ← Subspace.dual_finrank_eq (K := ZMod 2),
      (CycleSubmodule Γ).dualQuotEquivDualAnnihilator.finrank_eq] at h2
    have h3 := finrank_cycleSubmodule_add hΓ; have h4 := finrank_range_coboundary0 hΓ; omega
  rw [← hM_eq] at hann_mem; obtain ⟨_, ⟨p, rfl⟩, hp_eq⟩ := hann_mem
  have hpw : PB + PW = coboundary0 Γ p := (edgeDot Γ).injective hp_eq.symm
  let ψ : Γ.E → ZMod 2 := fun e ↦ PB e + p.1 (Γ.blackEnd e)
  have hψW : ∀ e, ψ e = PW e + p.2 (Γ.whiteEnd e) := fun e ↦ CharTwo.add_eq_zero.mp <| by
    have he : PB e + PW e = p.1 (Γ.blackEnd e) + p.2 (Γ.whiteEnd e) := congrFun hpw e
    rw [show (PB e + p.1 (Γ.blackEnd e)) + (PW e + p.2 (Γ.whiteEnd e)) =
      (PB e + PW e) + (p.1 (Γ.blackEnd e) + p.2 (Γ.whiteEnd e)) by ring, he,
      CharTwo.add_self_eq_zero]
  have hstepB : ∀ e, ψ (Γ.rotB⁻¹ e) + ψ e = z.1 e := fun e ↦ by
    have hb_inv : ∀ x, Γ.blackEnd (Γ.rotB⁻¹ x) = Γ.blackEnd x := fun x ↦ by
      simpa using (Γ.blackEnd_rotB (Γ.rotB⁻¹ x)).symm
    dsimp only [ψ]; rw [hb_inv e, hcancel]
    exact vertexPrefix_step Γ.blackEnd cil.blackOrder Γ.rotB⁻¹ hb_inv Γ.blackDegree_pos
      (fun b k ↦ by rw [cil.blackOrder_apply, cil.blackOrder_apply]; simp)
      (fun b ↦ rotBInv_pow_blackDegree Γ b _) hzB e
  have hstepW : ∀ e, ψ (Γ.rotW e) + ψ e = z.1 e := fun e ↦ by
    rw [hψW (Γ.rotW e), hψW e, Γ.whiteEnd_rotW e, hcancel]
    exact vertexPrefix_step Γ.whiteEnd cil.whiteOrder Γ.rotW Γ.whiteEnd_rotW Γ.whiteDegree_pos
      (fun w k ↦ by rw [cil.whiteOrder_apply, cil.whiteOrder_apply]; simp)
      (fun w ↦ rotW_pow_whiteDegree Γ w _) hzW e
  have hψ_face : ∀ e, ψ (Γ.facePerm e) = ψ e := fun e ↦ by
    have hWB : ∀ x, ψ (Γ.rotB⁻¹ x) = ψ (Γ.rotW x) := fun x ↦ CharTwo.add_eq_zero.mp <| by
      rw [← hcancel _ _ (ψ x), hstepB x, hstepW x, CharTwo.add_self_eq_zero]
    rw [Γ.facePerm_def, mul_inv_rev, Perm.mul_apply, hWB (Γ.rotW⁻¹ e)]
    exact congrArg ψ (Γ.rotW.apply_symm_apply e)
  let u : Γ.Face → ZMod 2 := Quotient.lift ψ fun a b hab ↦ hab.apply_eq_of_apply_eq hψ_face
  rw [toSurfaceHomology_eq_zero_iff, mem_boundarySubmodule_iff]
  refine ⟨u, funext fun e ↦ ?_⟩
  rw [chainBoundary2_apply]; change ψ e + ψ (Γ.rotW e) = z.1 e; rw [add_comm, hstepW e]

end Nondegeneracy
end Papers.arxiv_2408_12066
