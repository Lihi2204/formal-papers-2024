module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin, Asmaa
   Abdo, Mohammad Alcheikh, "Optimal Convergence Rate for Mirror Descent Methods with special
   Time-Varying Step Sizes Rules", arXiv:2401.04754, https://arxiv.org/abs/2401.04754. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2401_04754.Fundamentals

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Strong

/-!
# Extended-Real Bregman Proximal Maps for Composite Mirror Descent

This module formalizes under standard Lean axioms the finite-dimensional subdifferential,
extended-real Bregman proximity part, Lipschitz subgradient selection, tilted composite convexity,
and extended-real Bregman proximal operator (`mirrorCProx`, Lemma 4.2 of `arXiv:2401.04754`).

## Main declarations

- `intrinsicInterior_effDom_subset_subdiffDom`, `interior_effDom_subset_subdiffDom`,
  `subdiffDom_eq_interior_effDom`, `convex_subdiffDom_of_diff`
- `erealBregmanPart`, `erealBregmanPart_def`, `erealBregmanPart_of_mem`,
  `erealBregmanPart_of_notMem`, `isProperClosedConvex_erealBregmanPart`,
  `mem_normedSubdiff_erealBregmanPart_iff`, `erealBregmanPart_nonneg`
- `norm_le_of_mem_normedSubdiff_lipschitzOn_open`, `chooseErealSubgrad`,
  `chooseErealSubgrad_def`, `chooseErealSubgrad_mem_normedSubdiff`, `norm_chooseErealSubgrad_le`
- `effDom_add_linear_smul_pos`, `isProperClosedConvex_add_linear_smul_pos`,
  `subdiffDom_add_linear_smul_pos`
- `mirrorCProx`, `mirrorCProx_def`, `lemma_mirrorC_of_isMinOn`, `lemma_mirrorC_existsUnique`,
  `lemma_mirrorC`
-/

@[expose] public section

open Filter Finset Set PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2401_04754

section FiniteDimSubdiffAndBregmanProx
section FiniteDimSubdiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space `E`, every point of the intrinsic interior of
`effDom f` for a convex extended-real function `f > ⊥` belongs to `subdiffDom f`. -/
theorem intrinsicInterior_effDom_subset_subdiffDom {f : E → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    intrinsicInterior ℝ (effDom f) ⊆ subdiffDom f := by
  intro x₀ hx₀
  classical
  set D : Set E := effDom f
  have hx₀_D : x₀ ∈ D := intrinsicInterior_subset hx₀
  set V : Submodule ℝ E := (affineSpan ℝ D).direction
  let S : Set V := {v : V | x₀ + (v : E) ∈ D}
  have hS_conv : Convex ℝ S := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change x₀ + ((a • v₁ + b • v₂ : V) : E) ∈ D
    have hD_conv : Convex ℝ D := by
      dsimp only [D]; rw [effDom_eq_setOf_ne_top hf_bot]
      exact TauCeti.convex_setOf_ne_top hf_conv
    have heq : x₀ + ((a • v₁ + b • v₂ : V) : E) = a • (x₀ + (v₁ : E)) + b • (x₀ + (v₂ : E)) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      calc
        x₀ + (a • (v₁ : E) + b • (v₂ : E))
            = (a + b) • x₀ + (a • (v₁ : E) + b • (v₂ : E)) := by rw [hab, one_smul]
        _ = a • (x₀ + (v₁ : E)) + b • (x₀ + (v₂ : E)) := by module
    rw [heq]; exact hD_conv hv₁ hv₂ ha hb hab
  have hS_nhds : S ∈ 𝓝 (0 : V) := TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀
  have h0_int : (0 : V) ∈ interior S := mem_interior_iff_mem_nhds.mpr hS_nhds
  let f₀ : V → ℝ := fun v ↦ (f (x₀ + (v : E))).toReal
  have hf₀_conv : ConvexOn ℝ S f₀ := by
    refine ⟨hS_conv, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
    have htoReal : ConvexOn ℝ D (fun z ↦ (f z).toReal) := by
      dsimp only [D]; rw [effDom_eq_setOf_ne_top hf_bot]
      exact TauCeti.convexOn_toReal hf_conv hf_bot
    have hstep := htoReal.2 hv₁ hv₂ ha hb hab
    have heq : a • (x₀ + (v₁ : E)) + b • (x₀ + (v₂ : E)) =
        x₀ + ((a • v₁ + b • v₂ : V) : E) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      calc
        a • (x₀ + (v₁ : E)) + b • (x₀ + (v₂ : E))
            = (a + b) • x₀ + (a • (v₁ : E) + b • (v₂ : E)) := by module
        _ = x₀ + (a • (v₁ : E) + b • (v₂ : E)) := by rw [hab, one_smul]
    simpa only [f₀, heq, smul_eq_mul] using hstep
  have hf₀_cont : ContinuousAt f₀ (0 : V) :=
    (hf₀_conv.continuousOn_interior).continuousAt (isOpen_interior.mem_nhds h0_int)
  obtain ⟨ℓ₀, hℓ₀⟩ :=
    TauCeti.nonempty_subdifferential_ite (E := V) (S := S) hf₀_conv h0_int hf₀_cont
  rw [TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ V).flip (interior_subset h0_int)] at hℓ₀
  obtain ⟨ℓ, hℓ_ext, -⟩ := exists_extension_norm_eq V ℓ₀
  refine ⟨ℓ, (mem_normedSubdiff_iff_toReal hf_bot hx₀_D.2).mpr fun y hy ↦ ?_⟩
  have hyD : y ∈ D := hy
  have hdir : y - x₀ ∈ V :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ D hyD) (subset_affineSpan ℝ D hx₀_D)
  let v : V := ⟨y - x₀, hdir⟩
  have hvS : v ∈ S := by dsimp only [S, v]; simpa [add_sub_cancel] using hyD
  have hineq := hℓ₀ v hvS
  simp only [LinearMap.flip_apply, topDualPairing_apply, sub_zero, f₀, Submodule.coe_zero,
    add_zero, v, add_sub_cancel] at hineq
  have hval : ℓ (y - x₀) = ℓ₀ v := by
    have hv' := hℓ_ext v
    simpa [v] using hv'
  linarith

/-- On a finite-dimensional real normed space `E`, every interior point of `effDom f` for a
convex extended-real function `f > ⊥` belongs to `subdiffDom f`. -/
theorem interior_effDom_subset_subdiffDom {f : E → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    interior (effDom f) ⊆ subdiffDom f :=
  interior_subset_intrinsicInterior.trans
    (intrinsicInterior_effDom_subset_subdiffDom hf_bot hf_conv)

/-- When every `x ∈ subdiffDom ψ` lies in `interior (effDom ψ)`, `subdiffDom ψ` coincides with
`interior (effDom ψ)` (for any proper closed convex `ψ`). -/
theorem subdiffDom_eq_interior_effDom {ψ : E → EReal} (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x) :
    subdiffDom ψ = interior (effDom ψ) :=
  Subset.antisymm (fun x hx ↦ (hψ_diff x hx).1)
    (interior_effDom_subset_subdiffDom hψ.ne_bot hψ.convex_epigraph)

/-- Under the differentiability assumption `hψ_diff` on `subdiffDom ψ`, `subdiffDom ψ` is convex. -/
theorem convex_subdiffDom_of_diff {ψ : E → EReal} (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x) :
    Convex ℝ (subdiffDom ψ) := by
  rw [subdiffDom_eq_interior_effDom hψ hψ_diff]
  exact hψ.convex_effDom.interior

end FiniteDimSubdiff

section ErealBregmanPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real Bregman divergence function `x ↦ V_ψ(x, b)` taking the real value
`Optimization.erealBregmanDiv ψ x b` on `effDom ψ` and `⊤` outside `effDom ψ`. -/
noncomputable def erealBregmanPart (ψ : E → EReal) (b x : E) : EReal := by
  classical exact if x ∈ effDom ψ then (Optimization.erealBregmanDiv ψ x b : EReal) else ⊤

theorem erealBregmanPart_def (ψ : E → EReal) (b x : E) :
    erealBregmanPart ψ b x =
      (by classical exact if x ∈ effDom ψ then (Optimization.erealBregmanDiv ψ x b : EReal)
        else ⊤) := rfl

@[simp, grind =]
theorem erealBregmanPart_of_mem {ψ : E → EReal} {b x : E} (hx : x ∈ effDom ψ) :
    erealBregmanPart ψ b x = (Optimization.erealBregmanDiv ψ x b : EReal) := by
  classical rw [erealBregmanPart_def, ite_eq_left hx]

@[simp, grind =]
theorem erealBregmanPart_of_notMem {ψ : E → EReal} {b x : E} (hx : x ∉ effDom ψ) :
    erealBregmanPart ψ b x = ⊤ := by
  classical rw [erealBregmanPart_def, ite_eq_right hx]

/-- For `hψ : IsProperClosedConvex ψ`, `erealBregmanPart ψ b x` equals `ψ x`
shifted by the continuous affine function `x ↦ -gb x + (gb b - (ψ b).toReal)` where
`gb = fderiv ℝ (fun z ↦ (ψ z).toReal) b`. -/
theorem erealBregmanPart_eq_add_affine {ψ : E → EReal} (hψ : IsProperClosedConvex ψ)
    (b x : E) :
    let gb : StrongDual ℝ E := fderiv ℝ (fun z ↦ (ψ z).toReal) b
    erealBregmanPart ψ b x =
      ψ x + (((topDualPairing ℝ E).flip x (-gb) + (gb b - (ψ b).toReal) : ℝ) : EReal) := by
  intro gb
  by_cases hx : x ∈ effDom ψ
  · rw [erealBregmanPart_of_mem hx, Optimization.erealBregmanDiv_def, bregmanDivergence_def]
    conv_rhs => rw [← EReal.coe_toReal hx.2 hx.1]
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
    simp only [LinearMap.flip_apply, topDualPairing_apply, neg_apply, map_sub]
    ring
  · have htop : ψ x = ⊤ := by
      by_contra hne
      exact hx ⟨hψ.ne_bot x, hne⟩
    rw [erealBregmanPart_of_notMem hx, htop, EReal.top_add_coe]

/-- `erealBregmanPart ψ b` is proper, closed (lower semicontinuous), and convex whenever
`hψ : IsProperClosedConvex ψ` and `b ∈ effDom ψ`. -/
theorem isProperClosedConvex_erealBregmanPart {ψ : E → EReal} (hψ : IsProperClosedConvex ψ)
    {b : E} (hb : b ∈ effDom ψ) :
    IsProperClosedConvex (erealBregmanPart ψ b) := by
  let gb : StrongDual ℝ E := fderiv ℝ (fun z ↦ (ψ z).toReal) b
  let c : ℝ := gb b - (ψ b).toReal
  have heq : erealBregmanPart ψ b =
      fun x ↦ ψ x + (((topDualPairing ℝ E).flip x (-gb) + c : ℝ) : EReal) :=
    funext (erealBregmanPart_eq_add_affine hψ b)
  rw [heq]
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.mpr ⟨hψ.ne_bot x, EReal.coe_ne_bot _⟩,
    ⟨b, EReal.add_ne_top hb.2 (EReal.coe_ne_top _)⟩, ?_, ?_⟩
  · have hg_cont : LowerSemicontinuous
        (fun x ↦ (((topDualPairing ℝ E).flip x (-gb) + c : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.comp
        (((-gb).continuous).add continuous_const)).lowerSemicontinuous
    exact hψ.lowerSemicontinuous.add' hg_cont fun x ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hψ.ne_bot x))
  · exact (TauCeti.convex_epigraph_add_affine_iff (topDualPairing ℝ E).flip (-gb) c).mpr
      hψ.convex_epigraph

/-- Subdifferential shift identity for `erealBregmanPart ψ b`:
`η ∈ normedSubdiff (erealBregmanPart ψ b) a` if and only if
`η + fderiv ℝ (fun z ↦ (ψ z).toReal) b ∈ normedSubdiff ψ a`. -/
theorem mem_normedSubdiff_erealBregmanPart_iff {ψ : E → EReal} (hψ : IsProperClosedConvex ψ)
    {a : E} (b : E) {η : StrongDual ℝ E} :
    η ∈ normedSubdiff (erealBregmanPart ψ b) a ↔
      η + fderiv ℝ (fun z ↦ (ψ z).toReal) b ∈ normedSubdiff ψ a := by
  let gb : StrongDual ℝ E := fderiv ℝ (fun z ↦ (ψ z).toReal) b
  let c : ℝ := gb b - (ψ b).toReal
  have heq : erealBregmanPart ψ b =
      fun x ↦ ψ x + (((topDualPairing ℝ E).flip x (-gb) + c : ℝ) : EReal) :=
    funext (erealBregmanPart_eq_add_affine hψ b)
  rw [heq, normedSubdiff_def, normedSubdiff_def,
    TauCeti.mem_subdifferential_add_affine_iff (topDualPairing ℝ E).flip (-gb) c, sub_neg_eq_add]

/-- When `b ∈ subdiffDom ψ` and `ψ` is differentiable on `subdiffDom ψ`, `erealBregmanPart ψ b x`
is nonnegative everywhere on `E`. -/
theorem erealBregmanPart_nonneg {ψ : E → EReal} (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x)
    {b : E} (hb : b ∈ subdiffDom ψ) (x : E) :
    (0 : EReal) ≤ erealBregmanPart ψ b x := by
  by_cases hx : x ∈ effDom ψ
  · rw [erealBregmanPart_of_mem hx, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    obtain ⟨hb_int, hdb⟩ := hψ_diff b hb
    have hmem : fderiv ℝ (fun z ↦ (ψ z).toReal) b ∈ normedSubdiff ψ b := by
      have heff : effDom ψ = {z : E | ψ z ≠ ⊤} := effDom_eq_setOf_ne_top hψ.ne_bot
      rw [ereal_subdiff_eq_singleton_fderiv hψ.ne_bot hψ.convex_epigraph (heff ▸ hb_int) hdb]
      exact mem_singleton _
    have hle := toReal_add_le_toReal_of_mem_normedSubdiff hmem hx.2
    rw [Optimization.erealBregmanDiv_def, bregmanDivergence_def]
    linarith
  · rw [erealBregmanPart_of_notMem hx]
    exact le_top

end ErealBregmanPart

section SubgradientSelectionAndLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f : E → EReal` is `M_f`-Lipschitz (`0 ≤ M_f`) on an open set `U ⊆ effDom f`, then every
subgradient `g ∈ normedSubdiff f x` at any `x ∈ U` satisfies `‖g‖ ≤ M_f`. -/
theorem norm_le_of_mem_normedSubdiff_lipschitzOn_open {f : E → EReal} {U : Set E} {M_f : ℝ}
    (hU_open : IsOpen U) (hU_sub : U ⊆ effDom f) (hM : 0 ≤ M_f)
    (hlip : ∀ u ∈ U, ∀ v ∈ U, |(f u).toReal - (f v).toReal| ≤ M_f * ‖u - v‖)
    {x : E} (hx : x ∈ U) {g : StrongDual ℝ E} (hg : g ∈ normedSubdiff f x) :
    ‖g‖ ≤ M_f := by
  refine ContinuousLinearMap.opNorm_le_bound g hM fun v ↦ ?_
  have hv_upper : ∀ w : E, g w ≤ M_f * ‖w‖ := fun w ↦ by
    have hcont : Continuous fun t : ℝ ↦ x + t • w := continuous_const.add (continuous_id.smul
      continuous_const)
    have hnhds : (fun t : ℝ ↦ x + t • w) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      (hU_open.preimage hcont).mem_nhds (by simpa using hx)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    set t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    have hxt : x + t • w ∈ U := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
      exact half_lt_self hδ)
    have hsub := toReal_add_le_toReal_of_mem_normedSubdiff hg (hU_sub hxt).2
    have hlip_t := hlip (x + t • w) hxt x hx
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hsub
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlip_t
    have hle_t : (f (x + t • w)).toReal - (f x).toReal ≤ M_f * (t * ‖w‖) :=
      (le_abs_self _).trans hlip_t
    have hmul : t * g w ≤ t * (M_f * ‖w‖) := by linarith
    exact le_of_mul_le_mul_left hmul ht_pos
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by have h := hv_upper (-v); rw [map_neg, norm_neg] at h; linarith, hv_upper v⟩

/-- Canonical selector choosing a subgradient from `normedSubdiff f x` when nonempty (and `0`
otherwise). -/
noncomputable def chooseErealSubgrad (f : E → EReal) (x : E) : StrongDual ℝ E :=
  @dite (StrongDual ℝ E) (normedSubdiff f x).Nonempty (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem chooseErealSubgrad_def (f : E → EReal) (x : E) :
    chooseErealSubgrad f x =
      @dite (StrongDual ℝ E) (normedSubdiff f x).Nonempty (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Whenever `x ∈ subdiffDom f`, `chooseErealSubgrad f x ∈ normedSubdiff f x`. -/
theorem chooseErealSubgrad_mem_normedSubdiff {f : E → EReal} {x : E} (hx : x ∈ subdiffDom f) :
    chooseErealSubgrad f x ∈ normedSubdiff f x := by
  have hne : (normedSubdiff f x).Nonempty := hx
  rw [chooseErealSubgrad_def, dite_eq_left hne]
  exact Classical.choose_spec hne

/-- If `f` is `M_f`-Lipschitz (`0 ≤ M_f`) on an open set `U ⊆ effDom f` and `x ∈ U ∩ subdiffDom f`,
then `‖chooseErealSubgrad f x‖ ≤ M_f`. -/
theorem norm_chooseErealSubgrad_le {f : E → EReal} {U : Set E} {M_f : ℝ}
    (hU_open : IsOpen U) (hU_sub : U ⊆ effDom f) (hM : 0 ≤ M_f)
    (hlip : ∀ u ∈ U, ∀ v ∈ U, |(f u).toReal - (f v).toReal| ≤ M_f * ‖u - v‖)
    {x : E} (hxU : x ∈ U) (hx_sub : x ∈ subdiffDom f) :
    ‖chooseErealSubgrad f x‖ ≤ M_f :=
  norm_le_of_mem_normedSubdiff_lipschitzOn_open hU_open hU_sub hM hlip hxU
    (chooseErealSubgrad_mem_normedSubdiff hx_sub)

end SubgradientSelectionAndLipschitz

section TiltedCompositeHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Adding a positive real scalar multiple of a `StrongDual` functional to `γ • h` (`0 < γ`)
preserves `effDom`. -/
theorem effDom_add_linear_smul_pos {h : E → EReal} {γ : ℝ} (hγ : 0 < γ) (g : StrongDual ℝ E) :
    effDom (fun x ↦ ((γ * g x : ℝ) : EReal) + (γ : EReal) * h x) = effDom h := by
  ext x
  simp only [mem_effDom_iff]
  induction hx : h x with
  | bot => simp [EReal.coe_mul_bot_of_pos hγ]
  | coe r => simp [← EReal.coe_mul, ← EReal.coe_add]
  | top => rw [EReal.coe_mul_top_of_pos hγ, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- Adding a continuous linear functional and scaling by `0 < γ` preserves `IsProperClosedConvex`.
-/
theorem isProperClosedConvex_add_linear_smul_pos {h : E → EReal} (hh : IsProperClosedConvex h)
    {γ : ℝ} (hγ : 0 < γ) (g : StrongDual ℝ E) :
    IsProperClosedConvex (fun x ↦ ((γ * g x : ℝ) : EReal) + (γ : EReal) * h x) := by
  have hbot : ∀ x, ((γ * g x : ℝ) : EReal) + (γ : EReal) * h x ≠ ⊥ := fun x ↦ by
    refine EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, ?_⟩
    cases hx : h x with
    | bot => exact absurd hx (hh.ne_bot x)
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_mul_top_of_pos hγ]; simp
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  have hex : ∃ x, ((γ * g x : ℝ) : EReal) + (γ : EReal) * h x ≠ ⊤ := by
    refine ⟨x₀, EReal.add_ne_top (EReal.coe_ne_top _) ?_⟩
    rw [← EReal.coe_toReal hx₀ (hh.ne_bot x₀), ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  have hlsc : LowerSemicontinuous (fun x ↦ ((γ * g x : ℝ) : EReal) + (γ : EReal) * h x) := by
    have hg_lsc : LowerSemicontinuous (fun x ↦ ((γ * g x : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.comp (continuous_const.mul g.continuous)).lowerSemicontinuous
    have hγh_lsc : LowerSemicontinuous (fun x ↦ (γ : EReal) * h x) := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro y
      induction y with
      | bot =>
        have hempty : (fun x ↦ (γ : EReal) * h x) ⁻¹' Set.Iic (⊥ : EReal) = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
          intro hle
          have hbot' : (γ : EReal) * h x = ⊥ := le_bot_iff.mp hle
          cases hx : h x with
          | bot => exact hh.ne_bot x hx
          | coe r => rw [hx, ← EReal.coe_mul] at hbot'; exact EReal.coe_ne_bot _ hbot'
          | top => rw [hx, EReal.coe_mul_top_of_pos hγ] at hbot'; simp at hbot'
        rw [hempty]; exact isClosed_empty
      | top =>
        have huniv : (fun x ↦ (γ : EReal) * h x) ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by
          ext x; simp
        rw [huniv]; exact isClosed_univ
      | coe r =>
        have hpre : (fun x ↦ (γ : EReal) * h x) ⁻¹' Set.Iic (r : EReal) =
            h ⁻¹' Set.Iic ((r / γ : ℝ) : EReal) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic]
          cases hx : h x with
          | bot => exact absurd hx (hh.ne_bot x)
          | top => simp [EReal.coe_mul_top_of_pos hγ]
          | coe s =>
            rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_div_iff₀ hγ,
              mul_comm]
        rw [hpre]
        exact (lowerSemicontinuous_iff_isClosed_preimage.mp hh.lowerSemicontinuous) _
    refine hg_lsc.add' hγh_lsc fun x ↦
      EReal.continuousAt_add (.inr ?_) (.inl (EReal.coe_ne_bot _))
    cases hx : h x with
    | bot => exact absurd hx (hh.ne_bot x)
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_mul_top_of_pos hγ]; simp
  have hconv : Convex ℝ {p : E × ℝ | ((γ * g p.1 : ℝ) : EReal) + (γ : EReal) * h p.1 ≤ p.2} := by
    have heq : {p : E × ℝ | ((γ * g p.1 : ℝ) : EReal) + (γ : EReal) * h p.1 ≤ p.2} =
        {p : E × ℝ | (fun z ↦ (γ : EReal) * h z) p.1 +
          (((topDualPairing ℝ E).flip p.1 (γ • g) + (0 : ℝ) : ℝ) : EReal) ≤ p.2} := by
      ext ⟨x, t⟩
      simp only [Set.mem_ofPred_eq, LinearMap.flip_apply, topDualPairing_apply, smul_apply,
        smul_eq_mul, add_zero]
      rw [add_comm]
    rw [heq]
    refine (TauCeti.convex_epigraph_add_affine_iff (topDualPairing ℝ E).flip (γ • g) 0
      (f := fun z ↦ (γ : EReal) * h z)).mpr ?_
    intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hdiv (x : E) (t : ℝ) (hx : (γ : EReal) * h x ≤ (t : EReal)) :
        h x ≤ ((t / γ : ℝ) : EReal) := by
      cases hhx : h x with
      | bot => exact bot_le
      | top =>
        rw [hhx, EReal.coe_mul_top_of_pos hγ] at hx
        exact absurd hx (not_le_of_gt (EReal.coe_lt_top _))
      | coe s =>
        rw [hhx, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hx
        rw [EReal.coe_le_coe_iff, le_div_iff₀ hγ, mul_comm]; exact hx
    have hcomb := hh.convex_epigraph (x := (x₁, t₁ / γ)) (y := (x₂, t₂ / γ))
      (hdiv x₁ t₁ h₁) (hdiv x₂ t₂ h₂) ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have halg : a * (t₁ / γ) + b * (t₂ / γ) = (a * t₁ + b * t₂) / γ := by ring
    rw [halg] at hcomb
    cases hhm : h (a • x₁ + b • x₂) with
    | bot => exact absurd hhm (hh.ne_bot _)
    | top => rw [hhm] at hcomb; exact absurd hcomb (not_le_of_gt (EReal.coe_lt_top _))
    | coe s =>
      rw [hhm, EReal.coe_le_coe_iff, le_div_iff₀ hγ, mul_comm] at hcomb
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; exact hcomb
  exact ⟨hbot, hex, hlsc, hconv⟩

/-- Adding `γ * g ·` and scaling by `0 < γ` preserves `subdiffDom`. -/
theorem subdiffDom_add_linear_smul_pos {h : E → EReal} (hh : IsProperClosedConvex h)
    {γ : ℝ} (hγ : 0 < γ) (g : StrongDual ℝ E) :
    subdiffDom (fun x ↦ ((γ * g x : ℝ) : EReal) + (γ : EReal) * h x) = subdiffDom h := by
  ext x
  simp only [mem_subdiffDom_iff, Set.Nonempty, mem_normedSubdiff_iff]
  constructor
  · rintro ⟨ξ, hbot, htop, hineq⟩
    have hx_eff : x ∈ effDom h := by
      have hx' : x ∈ effDom (fun z ↦ ((γ * g z : ℝ) : EReal) + (γ : EReal) * h z) :=
        ⟨hbot, htop⟩
      rwa [effDom_add_linear_smul_pos hγ g] at hx'
    refine ⟨γ⁻¹ • (ξ - γ • g), hx_eff.1, hx_eff.2, fun y ↦ ?_⟩
    rcases eq_or_ne (h y) ⊤ with hy_top | hy_fin
    · rw [hy_top]; exact le_top
    · have hiy := hineq y
      rw [← EReal.coe_toReal hx_eff.2 hx_eff.1, ← EReal.coe_toReal hy_fin (hh.ne_bot y),
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hiy
      rw [← EReal.coe_toReal hx_eff.2 hx_eff.1, ← EReal.coe_toReal hy_fin (hh.ne_bot y),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [smul_apply, sub_apply, smul_eq_mul, map_sub] at hiy ⊢
      have hne : γ ≠ 0 := hγ.ne'
      have hmul : γ * ((h x).toReal + (γ⁻¹ * (ξ y - γ * g y) - γ⁻¹ * (ξ x - γ * g x))) ≤
          γ * (h y).toReal := by
        have hid : γ * ((h x).toReal + (γ⁻¹ * (ξ y - γ * g y) - γ⁻¹ * (ξ x - γ * g x))) =
            γ * (h x).toReal + (ξ y - ξ x) - (γ * g y - γ * g x) := by field_simp; ring
        rw [hid]; linarith
      exact le_of_mul_le_mul_left hmul hγ
  · rintro ⟨η, hbot, htop, hineq⟩
    refine ⟨γ • (g + η), ?_, ?_, fun y ↦ ?_⟩
    · refine EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, ?_⟩
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    · refine EReal.add_ne_top (EReal.coe_ne_top _) ?_
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_mul]; exact EReal.coe_ne_top _
    · rcases eq_or_ne (h y) ⊤ with hy_top | hy_fin
      · rw [hy_top, EReal.coe_mul_top_of_pos hγ, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
      · have hiy := hineq y
        rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_fin (hh.ne_bot y),
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hiy
        rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_fin (hh.ne_bot y),
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        simp only [smul_apply, add_apply, smul_eq_mul, map_sub] at hiy ⊢
        have hmul : γ * (h x).toReal + γ * (η y - η x) ≤ γ * (h y).toReal := by
          nlinarith [mul_le_mul_of_nonneg_left hiy hγ.le]
        linarith

end TiltedCompositeHelpers

section MirrorCProxDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extended-real Bregman proximal operator returning the unique minimizer of
`x ↦ φ x + erealBregmanPart ψ b x` over `E` (defaulting to `0` when none exists). -/
noncomputable def mirrorCProx (ψ φ : E → EReal) (b : E) : E :=
  @dite E (∃ a : E, a ∈ effDom φ ∩ subdiffDom ψ ∧
      IsMinOn (fun x ↦ φ x + erealBregmanPart ψ b x) Set.univ a)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem mirrorCProx_def (ψ φ : E → EReal) (b : E) :
    mirrorCProx ψ φ b =
      @dite E (∃ a : E, a ∈ effDom φ ∩ subdiffDom ψ ∧
          IsMinOn (fun x ↦ φ x + erealBregmanPart ψ b x) Set.univ a)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

end MirrorCProxDef

section Lemma42

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **First-order variational inequality for any minimizer `a` of `φ + V_ψ(·, b)`**:
if `ψ` is proper closed convex and differentiable on `subdiffDom ψ`, `φ` is proper closed
convex with `subdiffDom φ ⊆ subdiffDom ψ`, `b ∈ subdiffDom ψ`, and `a` minimizes
`x ↦ φ x + erealBregmanPart ψ b x` over `Set.univ`, then `a ∈ effDom φ ∩ subdiffDom ψ` and
`(fderiv ℝ (fun z ↦ (ψ z).toReal) b - fderiv ℝ (fun z ↦ (ψ z).toReal) a) (u - a) ≤
  (φ u).toReal - (φ a).toReal` for all `u ∈ effDom φ`. -/
theorem lemma_mirrorC_of_isMinOn {ψ φ : E → EReal}
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x)
    (hφ : IsProperClosedConvex φ) (hsub : subdiffDom φ ⊆ subdiffDom ψ)
    {b a : E} (hb : b ∈ subdiffDom ψ)
    (ha_min : IsMinOn (fun x ↦ φ x + erealBregmanPart ψ b x) Set.univ a) :
    a ∈ effDom φ ∧ a ∈ subdiffDom ψ ∧
      ∀ u ∈ effDom φ,
        (fderiv ℝ (fun z ↦ (ψ z).toReal) b - fderiv ℝ (fun z ↦ (ψ z).toReal) a) (u - a) ≤
          (φ u).toReal - (φ a).toReal := by
  obtain ⟨hb_int, -⟩ := hψ_diff b hb
  have hb_eff : b ∈ effDom ψ := interior_subset hb_int
  have hG := isProperClosedConvex_erealBregmanPart hψ hb_eff
  obtain ⟨x₁, hx₁⟩ := hφ.exists_ne_top
  obtain ⟨x₀, hx₀_ri⟩ :=
    Set.Nonempty.intrinsicInterior hφ.convex_effDom ⟨x₁, hφ.ne_bot x₁, hx₁⟩
  have hx₀_φ : x₀ ∈ subdiffDom φ :=
    intrinsicInterior_effDom_subset_subdiffDom hφ.ne_bot hφ.convex_epigraph hx₀_ri
  have hx₀_ψ : x₀ ∈ subdiffDom ψ := hsub hx₀_φ
  obtain ⟨hx₀_int, -⟩ := hψ_diff x₀ hx₀_ψ
  have hx₀_eff_φ : x₀ ∈ effDom φ := subdiffDom_subset_effDom φ hx₀_φ
  have hx₀_eff_ψ : x₀ ∈ effDom ψ := interior_subset hx₀_int
  have hGx₀_fin : erealBregmanPart ψ b x₀ ≠ ⊤ := by
    rw [erealBregmanPart_of_mem hx₀_eff_ψ]; exact EReal.coe_ne_top _
  have ha_le : φ a + erealBregmanPart ψ b a ≤ φ x₀ + erealBregmanPart ψ b x₀ :=
    ha_min (Set.mem_univ x₀)
  have ha_top : φ a + erealBregmanPart ψ b a ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hx₀_eff_φ.2 hGx₀_fin) ha_le
  have ha_φ : a ∈ effDom φ := ⟨hφ.ne_bot a, fun htop ↦ by
    rw [htop, EReal.top_add_of_ne_bot (hG.ne_bot a)] at ha_top; exact ha_top rfl⟩
  have h0_sub : (0 : StrongDual ℝ E) ∈ normedSubdiff (φ + erealBregmanPart ψ b) a := by
    rw [mem_normedSubdiff_iff]
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨hφ.ne_bot a, hG.ne_bot a⟩, ha_top, fun y ↦ ?_⟩
    have hy_min : φ a + erealBregmanPart ψ b a ≤ φ y + erealBregmanPart ψ b y :=
      ha_min (Set.mem_univ y)
    change (φ + erealBregmanPart ψ b) a + (((0 : StrongDual ℝ E) (y - a) : ℝ) : EReal) ≤
      (φ + erealBregmanPart ψ b) y
    simpa only [Pi.add_apply, zero_apply, EReal.coe_zero, add_zero] using hy_min
  have hqual : ∃ z₀ : E, φ z₀ ≠ ⊤ ∧ erealBregmanPart ψ b z₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, erealBregmanPart ψ b w ≤ (M : EReal) := by
    refine ⟨x₀, hx₀_eff_φ.2, hGx₀_fin, (Optimization.erealBregmanDiv ψ x₀ b) + 1, ?_⟩
    have hψ_cont : ContinuousAt (fun z ↦ (ψ z).toReal) x₀ :=
      (hψ.convexOn_toReal.continuousOn_interior).continuousAt
        (isOpen_interior.mem_nhds hx₀_int)
    have hG_cont : ContinuousAt (fun z ↦ Optimization.erealBregmanDiv ψ z b) x₀ := by
      simp only [Optimization.erealBregmanDiv_def, bregmanDivergence_def]
      exact (hψ_cont.sub continuousAt_const).sub
        ((fderiv ℝ (fun z ↦ (ψ z).toReal) b).continuous.continuousAt.comp
          (continuousAt_id.sub continuousAt_const))
    have hnhds_ψ : ∀ᶠ w in 𝓝 x₀, w ∈ effDom ψ :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx₀_int) interior_subset
    filter_upwards [hnhds_ψ, hG_cont.eventually (gt_mem_nhds (lt_add_one _))] with w hw hw_lt
    rw [erealBregmanPart_of_mem hw, EReal.coe_le_coe_iff]
    exact hw_lt.le
  rw [normedSubdiff_def, TauCeti.subdifferential_add_eq hφ.convex_epigraph hG.convex_epigraph
    hφ.ne_bot hG.ne_bot hqual a] at h0_sub
  obtain ⟨ξ, hξ, η, hη, hsum0⟩ := h0_sub
  have hη' : η + fderiv ℝ (fun z ↦ (ψ z).toReal) b ∈ normedSubdiff ψ a :=
    (mem_normedSubdiff_erealBregmanPart_iff hψ b).mp hη
  have ha_ψ : a ∈ subdiffDom ψ := ⟨_, hη'⟩
  obtain ⟨ha_int, hda⟩ := hψ_diff a ha_ψ
  have heff : effDom ψ = {z : E | ψ z ≠ ⊤} := effDom_eq_setOf_ne_top hψ.ne_bot
  have hsing := ereal_subdiff_eq_singleton_fderiv hψ.ne_bot hψ.convex_epigraph (heff ▸ ha_int) hda
  have hη_eq : η + fderiv ℝ (fun z ↦ (ψ z).toReal) b = fderiv ℝ (fun z ↦ (ψ z).toReal) a := by
    rw [hsing, Set.mem_singleton_iff] at hη'; exact hη'
  have hξ_eq : ξ = fderiv ℝ (fun z ↦ (ψ z).toReal) b - fderiv ℝ (fun z ↦ (ψ z).toReal) a := by
    have h0' : ξ = -η := eq_neg_of_add_eq_zero_left hsum0
    have hη_sub : η = fderiv ℝ (fun z ↦ (ψ z).toReal) a - fderiv ℝ (fun z ↦ (ψ z).toReal) b :=
      eq_sub_of_add_eq hη_eq
    rw [h0', hη_sub]; abel
  refine ⟨ha_φ, ha_ψ, fun u hu ↦ ?_⟩
  have hle := toReal_add_le_toReal_of_mem_normedSubdiff (hξ_eq ▸ hξ) hu.2
  linarith

/-- **Existence and uniqueness of the composite Bregman proximal minimizer**:
under `hψ`, `hψ_diff`, `hφ`, `hsub : subdiffDom φ ⊆ subdiffDom ψ`, `0 < σ`,
`StrongConvexOn (effDom φ ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal)`, and `b ∈ subdiffDom ψ`, there
exists a unique global minimizer `a` of `x ↦ φ x + erealBregmanPart ψ b x`, and `a` satisfies
`a ∈ effDom φ ∩ subdiffDom ψ` and the composite proximal variational inequality. -/
theorem lemma_mirrorC_existsUnique {ψ φ : E → EReal} {σ : ℝ}
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x)
    (hφ : IsProperClosedConvex φ) (hsub : subdiffDom φ ⊆ subdiffDom ψ)
    (hσ : 0 < σ) (hψ_sc : StrongConvexOn (effDom φ ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal))
    {b : E} (hb : b ∈ subdiffDom ψ) :
    ∃! a : E, a ∈ effDom φ ∩ subdiffDom ψ ∧
      IsMinOn (fun x ↦ φ x + erealBregmanPart ψ b x) univ a ∧
      ∀ u ∈ effDom φ,
        (fderiv ℝ (fun z ↦ (ψ z).toReal) b - fderiv ℝ (fun z ↦ (ψ z).toReal) a) (u - a) ≤
          (φ u).toReal - (φ a).toReal := by
  obtain ⟨hb_int, -⟩ := hψ_diff b hb
  have hb_eff : b ∈ effDom ψ := interior_subset hb_int
  have hG := isProperClosedConvex_erealBregmanPart hψ hb_eff
  set F : E → EReal := fun x ↦ φ x + erealBregmanPart ψ b x
  have hF_lsc : LowerSemicontinuous F := hφ.lowerSemicontinuous.add' hG.lowerSemicontinuous
    fun x ↦ EReal.continuousAt_add (.inr (hG.ne_bot x)) (.inl (hφ.ne_bot x))
  obtain ⟨x₁, hx₁⟩ := hφ.exists_ne_top
  obtain ⟨x₀, hx₀_ri⟩ :=
    Set.Nonempty.intrinsicInterior hφ.convex_effDom ⟨x₁, hφ.ne_bot x₁, hx₁⟩
  have hx₀_φ : x₀ ∈ subdiffDom φ :=
    intrinsicInterior_effDom_subset_subdiffDom hφ.ne_bot hφ.convex_epigraph hx₀_ri
  have hx₀_ψ : x₀ ∈ subdiffDom ψ := hsub hx₀_φ
  obtain ⟨hx₀_int, hdx₀⟩ := hψ_diff x₀ hx₀_ψ
  have hx₀_eff_φ : x₀ ∈ effDom φ := subdiffDom_subset_effDom φ hx₀_φ
  have hx₀_eff_ψ : x₀ ∈ effDom ψ := interior_subset hx₀_int
  have hx₀_inter : x₀ ∈ effDom φ ∩ effDom ψ := ⟨hx₀_eff_φ, hx₀_eff_ψ⟩
  obtain ⟨ξ₀, hξ₀⟩ := hx₀_φ
  set gb : StrongDual ℝ E := fderiv ℝ (fun z ↦ (ψ z).toReal) b
  set ga₀ : StrongDual ℝ E := fderiv ℝ (fun z ↦ (ψ z).toReal) x₀
  set gdiv : E → ℝ := fun z ↦ Optimization.erealBregmanDiv ψ z b
  have hgdiv_sc : StrongConvexOn (effDom φ ∩ effDom ψ) σ gdiv := by
    refine ⟨hψ_sc.1, fun x hx y hy c₁ c₂ hc₁ hc₂ hc12 ↦ ?_⟩
    have h1 := hψ_sc.2 hx hy hc₁ hc₂ hc12
    simp only [gdiv, Optimization.erealBregmanDiv_def, bregmanDivergence_def, smul_eq_mul] at h1 ⊢
    have hlin : gb ((c₁ • x + c₂ • y) - b) = c₁ * gb (x - b) + c₂ * gb (y - b) := by
      have hcomb : (c₁ • x + c₂ • y) - b = c₁ • (x - b) + c₂ • (y - b) := by
        calc
          (c₁ • x + c₂ • y) - b = (c₁ • x + c₂ • y) - (c₁ + c₂) • b := by rw [hc12, one_smul]
          _ = c₁ • (x - b) + c₂ • (y - b) := by module
      rw [hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hlin]
    linarith [show (c₁ + c₂) * (ψ b).toReal = (ψ b).toReal by rw [hc12, one_mul]]
  have hgdiv_deriv : HasFDerivAt gdiv (ga₀ - gb) x₀ := by
    have h1 : HasFDerivAt (fun z ↦ (ψ z).toReal - (ψ b).toReal) ga₀ x₀ :=
      hdx₀.hasFDerivAt.sub_const _
    have h2 : HasFDerivAt (fun z ↦ gb (z - b)) gb x₀ := by
      have hlin : (fun z : E ↦ gb (z - b)) = fun z ↦ gb z - gb b := by
        ext z; rw [map_sub]
      rw [hlin]; exact gb.hasFDerivAt.sub_const _
    exact h1.sub h2
  set C : ℝ := ‖ξ₀‖ + ‖ga₀ - gb‖
  set R : ℝ := 2 * C / σ + 1
  have hR_pos : 0 < R := by positivity
  have hcoercive : ∀ x : E, R < ‖x - x₀‖ → F x₀ < F x := fun x hx_norm ↦ by
    by_cases hx_inter : x ∈ effDom φ ∩ effDom ψ
    · have hφ_lb : (φ x₀).toReal - ‖ξ₀‖ * ‖x - x₀‖ ≤ (φ x).toReal := by
        have hsub_φ := toReal_add_le_toReal_of_mem_normedSubdiff hξ₀ hx_inter.1.2
        have h := (Real.norm_eq_abs (ξ₀ (x - x₀))).symm ▸ ξ₀.le_opNorm (x - x₀)
        linarith [(abs_le.mp h).1]
      have hψ_lb : gdiv x₀ + (ga₀ - gb) (x - x₀) + σ / 2 * ‖x - x₀‖ ^ 2 ≤ gdiv x :=
        hgdiv_sc.add_add_le_of_hasFDerivWithinAt hx₀_inter hx_inter
          hgdiv_deriv.hasFDerivWithinAt
      have hlin_lb : -(‖ga₀ - gb‖ * ‖x - x₀‖) ≤ (ga₀ - gb) (x - x₀) := by
        have h := (Real.norm_eq_abs _).symm ▸ (ga₀ - gb).le_opNorm (x - x₀)
        linarith [(abs_le.mp h).1]
      have hquad_pos : C * ‖x - x₀‖ < σ / 2 * ‖x - x₀‖ ^ 2 := by
        have hx_pos : 0 < ‖x - x₀‖ := hR_pos.trans hx_norm
        have h1 : C < (σ / 2) * ‖x - x₀‖ := by
          have hR_ge : 2 * C / σ < ‖x - x₀‖ := by linarith
          have hmul := mul_lt_mul_of_pos_left hR_ge (half_pos hσ)
          have hσ_ne : σ ≠ 0 := hσ.ne'
          rwa [show σ / 2 * (2 * C / σ) = C by field_simp] at hmul
        nlinarith [mul_lt_mul_of_pos_right h1 hx_pos]
      have hFx₀ : F x₀ = (((φ x₀).toReal + gdiv x₀ : ℝ) : EReal) := by
        dsimp only [F, gdiv]
        rw [erealBregmanPart_of_mem hx₀_eff_ψ, ← EReal.coe_toReal hx₀_eff_φ.2 hx₀_eff_φ.1,
          ← EReal.coe_add]
        simp only [EReal.toReal_coe]
      have hFx : F x = (((φ x).toReal + gdiv x : ℝ) : EReal) := by
        dsimp only [F, gdiv]
        rw [erealBregmanPart_of_mem hx_inter.2, ← EReal.coe_toReal hx_inter.1.2 hx_inter.1.1,
          ← EReal.coe_add]
        simp only [EReal.toReal_coe]
      rw [hFx₀, hFx, EReal.coe_lt_coe_iff]
      linarith
    · have hFx_top : F x = ⊤ := by
        dsimp only [F]
        by_cases hxφ : x ∈ effDom φ
        · have hxψ : x ∉ effDom ψ := fun h ↦ hx_inter ⟨hxφ, h⟩
          rw [erealBregmanPart_of_notMem hxψ, EReal.add_top_of_ne_bot (hφ.ne_bot x)]
        · have hφ_top : φ x = ⊤ := by
            by_contra hne; exact hxφ ⟨hφ.ne_bot x, hne⟩
          rw [hφ_top, EReal.top_add_of_ne_bot (hG.ne_bot x)]
      have hFx₀_top : F x₀ ≠ ⊤ := by
        dsimp only [F]
        exact EReal.add_ne_top hx₀_eff_φ.2
          (by rw [erealBregmanPart_of_mem hx₀_eff_ψ]; exact EReal.coe_ne_top _)
      rw [hFx_top]; exact lt_top_iff_ne_top.mpr hFx₀_top
  obtain ⟨a, ha_ball, ha_ball_min⟩ := (hF_lsc.lowerSemicontinuousOn _).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hR_pos.le⟩ (isCompact_closedBall x₀ R)
  have ha_min : IsMinOn F Set.univ a := fun z _ ↦ by
    by_cases hz : z ∈ Metric.closedBall x₀ R
    · exact ha_ball_min hz
    · have hgt : R < ‖z - x₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      exact (ha_ball_min (Metric.mem_closedBall_self hR_pos.le)).trans (hcoercive z hgt).le
  obtain ⟨ha_φ, ha_ψ, hineq⟩ := lemma_mirrorC_of_isMinOn hψ hψ_diff hφ hsub hb ha_min
  refine ⟨a, ⟨⟨ha_φ, ha_ψ⟩, ha_min, hineq⟩, ?_⟩
  rintro a' ⟨⟨ha'_φ, ha'_ψ⟩, ha'_min, -⟩
  by_contra hne
  have ha_eff : a ∈ effDom φ ∩ effDom ψ := ⟨ha_φ, (hψ_diff a ha_ψ).1 |> interior_subset⟩
  have ha'_eff : a' ∈ effDom φ ∩ effDom ψ := ⟨ha'_φ, (hψ_diff a' ha'_ψ).1 |> interior_subset⟩
  set mid : E := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • a'
  have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid_eff : mid ∈ effDom φ ∩ effDom ψ :=
    hψ_sc.1 ha_eff ha'_eff hhalf_nonneg hhalf_nonneg hhalf_sum
  have hmid_φ := hφ.convexOn_toReal.2 ha'_φ ha_φ hhalf_nonneg hhalf_nonneg hhalf_sum
  have hmid_ψ : gdiv mid < (1 / 2 : ℝ) * gdiv a' + (1 / 2 : ℝ) * gdiv a := by
    have hsc := hgdiv_sc.2 ha'_eff ha_eff hhalf_nonneg hhalf_nonneg hhalf_sum
    have hnorm_pos : 0 < (1 / 2 : ℝ) * (1 / 2) * (σ / 2) * ‖a' - a‖ ^ 2 := by
      have : 0 < ‖a' - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      positivity
    simp only [smul_eq_mul] at hsc ⊢
    have hmid_comm : (1 / 2 : ℝ) • a' + (1 / 2 : ℝ) • a = mid := by
      dsimp only [mid]; rw [add_comm]
    rw [hmid_comm] at hsc; linarith
  have hF_eq_mid : F mid = (((φ mid).toReal + gdiv mid : ℝ) : EReal) := by
    dsimp only [F, gdiv]
    rw [erealBregmanPart_of_mem hmid_eff.2, ← EReal.coe_toReal hmid_eff.1.2 hmid_eff.1.1,
      ← EReal.coe_add]
    simp only [EReal.toReal_coe]
  have hF_eq_a : F a = (((φ a).toReal + gdiv a : ℝ) : EReal) := by
    dsimp only [F, gdiv]
    rw [erealBregmanPart_of_mem ha_eff.2, ← EReal.coe_toReal ha_eff.1.2 ha_eff.1.1, ← EReal.coe_add]
    simp only [EReal.toReal_coe]
  have hF_eq_a' : F a' = (((φ a').toReal + gdiv a' : ℝ) : EReal) := by
    dsimp only [F, gdiv]
    rw [erealBregmanPart_of_mem ha'_eff.2, ← EReal.coe_toReal ha'_eff.1.2 ha'_eff.1.1,
      ← EReal.coe_add]
    simp only [EReal.toReal_coe]
  have hFa_eq : F a' = F a := le_antisymm (ha'_min (Set.mem_univ a)) (ha_min (Set.mem_univ a'))
  rw [hF_eq_a', hF_eq_a, EReal.coe_eq_coe_iff] at hFa_eq
  have hle_mid : F a ≤ F mid := ha_min (Set.mem_univ mid)
  rw [hF_eq_a, hF_eq_mid, EReal.coe_le_coe_iff] at hle_mid
  simp only [smul_eq_mul] at hmid_φ
  have hmid_comm : (1 / 2 : ℝ) • a' + (1 / 2 : ℝ) • a = mid := by
    dsimp only [mid]; rw [add_comm]
  rw [hmid_comm] at hmid_φ
  linarith

/-- Characterization and variational inequality for `mirrorCProx ψ φ b`. -/
theorem lemma_mirrorC {ψ φ : E → EReal} {σ : ℝ}
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x)
    (hφ : IsProperClosedConvex φ) (hsub : subdiffDom φ ⊆ subdiffDom ψ)
    (hσ : 0 < σ) (hψ_sc : StrongConvexOn (effDom φ ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal))
    {b : E} (hb : b ∈ subdiffDom ψ) :
    let a := mirrorCProx ψ φ b
    a ∈ effDom φ ∩ subdiffDom ψ ∧
      IsMinOn (fun x ↦ φ x + erealBregmanPart ψ b x) univ a ∧
      (∀ u ∈ effDom φ,
        (fderiv ℝ (fun z ↦ (ψ z).toReal) b - fderiv ℝ (fun z ↦ (ψ z).toReal) a) (u - a) ≤
          (φ u).toReal - (φ a).toReal) ∧
      (∀ a' : E, IsMinOn (fun x ↦ φ x + erealBregmanPart ψ b x) univ a' → a' = a) := by
  obtain ⟨a₀, ha₀_prop, ha₀_uniq⟩ :=
    lemma_mirrorC_existsUnique hψ hψ_diff hφ hsub hσ hψ_sc hb
  have hex : ∃ a : E, a ∈ effDom φ ∩ subdiffDom ψ ∧
      IsMinOn (fun x ↦ φ x + erealBregmanPart ψ b x) univ a := ⟨a₀, ha₀_prop.1, ha₀_prop.2.1⟩
  have hspec := Classical.choose_spec hex
  have ha_eq : Classical.choose hex = a₀ := ha₀_uniq (Classical.choose hex)
    ⟨hspec.1, hspec.2, (lemma_mirrorC_of_isMinOn hψ hψ_diff hφ hsub hb hspec.2).2.2⟩
  refine ⟨?_, ?_, ?_, fun a' ha'_min ↦ ?_⟩
  · rw [mirrorCProx_def, dite_eq_left hex, ha_eq]; exact ha₀_prop.1
  · rw [mirrorCProx_def, dite_eq_left hex, ha_eq]; exact ha₀_prop.2.1
  · rw [mirrorCProx_def, dite_eq_left hex, ha_eq]; exact ha₀_prop.2.2
  · rw [mirrorCProx_def, dite_eq_left hex, ha_eq]
    obtain ⟨ha'φ, ha'ψ, ha'ineq⟩ := lemma_mirrorC_of_isMinOn hψ hψ_diff hφ hsub hb ha'_min
    exact ha₀_uniq a' ⟨⟨ha'φ, ha'ψ⟩, ha'_min, ha'ineq⟩

end Lemma42

end FiniteDimSubdiffAndBregmanProx


end Papers.arxiv_2401_04754
