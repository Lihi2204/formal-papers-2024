module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Matheus Cavalheiro, Alexandre José
   Santana, Eduardo Celso Viscovini, "An accessibility condition for discrete-time linear
   systems on Lie groups", arXiv:2406.16237, https://arxiv.org/abs/2406.16237. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.ConnectedSubgroup
public import Papers.arxiv_2406_16237.Reachability
public import Papers.arxiv_2406_16237.RightDeriv

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Distribution
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.RegularValue.Section

/-!
# Accessibility Criterion for Discrete-Time Linear Systems

Formalization of Section 3.1 (lines 397–600) of Cavalheiro, Santana, and Viscovini,
*An accessibility condition for discrete-time linear systems on Lie groups* (`arXiv:2406.16237v1`):
* `Proposition \ref{propImgDer}` and equivalence of `h = accessibilitySubalgebra I F ψ U` with `h₂`;
* `Proposition \ref{proposition2}` (`R_k(1) ⊆ H` and necessity of `h = ⊤`);
* maximal-dimension `W_max` subspace construction and its 5 invariance/subalgebra/range lemmas;
* `Theorem \ref{accessibilityCondition}` (`IsAccessible (linearStep F ψ) U ↔ h = ⊤` for open
  connected `U ∋ 0`, without compactness);
* curve-endpoint closure lemma, convex boundary equivalences
  (`image_subset_connectedSubgroup_iff_interior` for merely continuous `F`, and literal
  Corollary 3.16 `subgroupClosure_image_eq_interior` when `F` is `C¹` on `interior U`),
  generated-subgroup identification `subgroupClosure_image_eq_connectedSubgroup`, and
  `Theorem \ref{howToApplyToCompact}`.

## Main declarations

* `Papers.arxiv_2406_16237.image_subset_connectedSubgroup_accessibilitySubalgebra`:
  `Proposition \ref{propImgDer}`.
* `Papers.arxiv_2406_16237.accessibilitySubalgebra_eq_smallestInvariant_of_minimal_subgroup`,
  `Papers.arxiv_2406_16237.accessibilitySubalgebra_eq_smallestInvariant_of_subgroupClosure`:
  characterization via `h₂` (`main.tex` lines 409–411).
* `Papers.arxiv_2406_16237.reachableSetAt_subset_connectedSubgroup_accessibilitySubalgebra`:
  `Proposition \ref{proposition2}`.
* `Papers.arxiv_2406_16237.nonempty_interior_reachableSet_iff_accessibilitySubalgebra_eq_top`,
  `Papers.arxiv_2406_16237.isAccessible_linearStep_iff_accessibilitySubalgebra_eq_top`:
  `Theorem \ref{accessibilityCondition}` (lines 415, 563).
* `Papers.arxiv_2406_16237.curve_endpoint_mem_connectedSubgroup_unit`,
  `Papers.arxiv_2406_16237.image_subset_connectedSubgroup_iff_interior`,
  `Papers.arxiv_2406_16237.subgroupClosure_image_eq_connectedSubgroup`,
  `Papers.arxiv_2406_16237.subgroupClosure_image_eq_interior`,
  `Papers.arxiv_2406_16237.isAccessible_linearStep_iff_of_compact_convex`:
  curve-endpoint lemma, connected-subgroup and literal Corollary 3.16 (`main.tex` line 581),
  generated-subgroup identification, and `Theorem \ref{howToApplyToCompact}` (lines 571–596).

## Source correspondence

Compiled `main.tex` (`arXiv:2406.16237v1`):
* Section 3.1, `\label{propImgDer}` & lines 409–411:
  `image_subset_connectedSubgroup_accessibilitySubalgebra`,
  `accessibilitySubalgebra_eq_smallestInvariant_of_minimal_subgroup`,
  `subgroupClosure_image_eq_connectedSubgroup`,
  `accessibilitySubalgebra_eq_smallestInvariant_of_subgroupClosure`.
* Section 3.1, `\label{proposition2}` & line 437:
  `reachableSetAt_subset_connectedSubgroup_accessibilitySubalgebra`,
  `not_isAccessible_of_accessibilitySubalgebra_ne_top`.
* Section 3.1, lines 439–559 & `\label{accessibilityCondition}`:
  `isAccessible_linearStep_iff_accessibilitySubalgebra_eq_top`.
* Section 3.1, lines 571–586 & `\label{howToApplyToCompact}`:
  `curve_endpoint_mem_connectedSubgroup_unit`, `image_subset_connectedSubgroup_iff_interior`,
  `subgroupClosure_image_eq_interior`, `isAccessible_linearStep_iff_of_compact_convex`.
-/

public section

noncomputable section

open Filter Function Manifold Set TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2406_16237

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section SubgroupAndAccessibility

private lemma image_psi_reachableSetAt_subset {V : Type*} [Zero V] {G : Type*} [Group G]
    (F : V → G) (ψ : G ≃* G) {U : Set V} (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) (k : ℕ) :
    ψ '' reachableSetAt (linearStep F ψ) U k 1 ⊆ reachableSetAt (linearStep F ψ) U (k + 1) 1 := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Nat.add_comm, reachableSetAt_linearStep_add_right]
  refine ⟨1, ?_, ψ y, ⟨y, hy, rfl⟩, one_mul _⟩
  exact ⟨fun _ ↦ 0, fun _ ↦ h0, by simp [linearStep_apply, hF0]⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

private lemma contMDiff_iterate_mulAut (ψ : G ≃* G) (hψ : Continuous ψ) :
    ∀ k : ℕ, ContMDiff I I ∞ (ψ^[k])
  | 0 => contMDiff_id
  | k + 1 => by
    rw [Function.iterate_succ']
    exact (TauCeti.Lie.contMDiff_of_continuous_monoidHom ψ.toMonoidHom hψ).comp
      (contMDiff_iterate_mulAut ψ hψ k)

private lemma addHatDeriv_iterate_mulAut (ψ : G ≃* G) (hψ : Continuous ψ)
    (hψ_inv : Continuous ψ.symm) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : W → G} {u : W} (hf : MDifferentiableAt 𝓘(ℝ, W) I f u) :
    ∀ (k : ℕ) (v : W),
      addHatDeriv I (fun w ↦ (ψ^[k]) (f w)) u v =
        ((infAutOfMulEquiv I ψ hψ hψ_inv).toLinearMap ^ k) (addHatDeriv I f u v)
  | 0, v => by simp
  | k + 1, v => by
    have hfk : MDifferentiableAt 𝓘(ℝ, W) I (fun w ↦ (ψ^[k]) (f w)) u :=
      (((contMDiff_iterate_mulAut I ψ hψ k).mdifferentiable (by simp)) (f u)).comp u hf
    have hc := addHatDeriv_monoidHom I I ψ.toMonoidHom hψ hfk
    have hstep := DFunLike.congr_fun hc v
    rw [ContinuousLinearMap.comp_apply] at hstep
    have hfun : (fun w ↦ (ψ^[k + 1]) (f w)) = (ψ.toMonoidHom ∘ fun w ↦ (ψ^[k]) (f w)) := by
      funext w; rw [Function.iterate_succ_apply']; rfl
    rw [hfun, hstep, addHatDeriv_iterate_mulAut ψ hψ hψ_inv hf k v,
      pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    rfl

/-- **Inclusion of generated subgroups (`main.tex` line 409)**: if `S₁.connectedSubgroup ≤
`S₂.connectedSubgroup`, then `S₁ ≤ S₂`. -/
theorem le_of_connectedSubgroup_le {S₁ S₂ : LieSubalgebra ℝ (GroupLieAlgebra I G)}
    (h : S₁.connectedSubgroup (I := I) ≤ S₂.connectedSubgroup (I := I)) :
    S₁ ≤ S₂ := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  intro X hX
  let γ : ℝ → G := fun t ↦ mulInvariantExp (I := I) (t • X) * (1 : G)
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    (contMDiff_mulInvariantExp_smul (I := I) X).mul contMDiff_const
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t * (1 : G) ∈ S₂.connectedSubgroup (I := I) :=
    Filter.Eventually.of_forall fun t ↦ by
      change (mulInvariantExp (I := I) (t • X) * (1 : G)) * (1 : G) ∈
        S₂.connectedSubgroup (I := I)
      rw [mul_one, mul_one]
      exact h (S₁.mulInvariantExp_smul_mem_connectedSubgroup (I := I) hX t)
  have hder := LieSubalgebra.rightDeriv_mem_of_eventually_mem_connectedSubgroup S₂ isOpen_univ
    ((hγ_smooth.mdifferentiable (by simp)).mdifferentiableOn) (Set.mem_univ (0 : ℝ)) 1 hγ_mem
    (1 : ℝ)
  have hvel : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = rightTranslateEquiv I (1 : G) X :=
    mfderiv_mulInvariantExp_smul_mul_zero I X (1 : G)
  have h1 : γ 0 = 1 := by simp [γ, mulInvariantExp_zero]
  have heval : ∀ (y : G) (_ : γ 0 = y) (v : TangentSpace I (γ 0)) (w : TangentSpace I y),
      HEq v w →
      @Eq (GroupLieAlgebra I G)
        (mfderiv I I (· * (γ 0)⁻¹) (γ 0) v)
        (mfderiv I I (· * y⁻¹) y w) := by
    rintro y rfl v w hvw
    rw [eq_of_heq hvw]
  have hXeq : @Eq (GroupLieAlgebra I G)
      (mfderiv I I (· * (γ 0)⁻¹) (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))) X := by
    rw [heval 1 h1 _ (rightTranslateEquiv I 1 X) (heq_of_eq hvel)]
    change (rightTranslateEquiv I (1 : G)).symm (rightTranslateEquiv I (1 : G) X) = X
    exact (rightTranslateEquiv I 1).symm_apply_apply X
  have hder' : (mfderiv I I (· * (γ 0)⁻¹) (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) :
      GroupLieAlgebra I G) ∈ S₂ := hder
  rwa [hXeq] at hder'

/-- **Proposition (`\ref{propImgDer}`)**: if `U` is open and connected containing `0`, `F` is `C¹`
on `U`, and `F 0 = 1`, then `F '' U` is contained in
`(accessibilitySubalgebra I F ψ U).connectedSubgroup`. -/
theorem image_subset_connectedSubgroup_accessibilitySubalgebra
    (F : V → G) (ψ : G ≃* G) {U : Set V}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : V) ∈ U)
    (hF_diff : MDifferentiableOn 𝓘(ℝ, V) I F U) (hF0 : F 0 = 1) :
    F '' U ⊆ (accessibilitySubalgebra I F ψ U).connectedSubgroup (I := I) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rintro _ ⟨x, hxU, rfl⟩
  refine LieSubalgebra.mapsTo_connectedSubgroup_of_rightHorizontal
    (accessibilitySubalgebra I F ψ U) hUo hUc hF_diff (fun y hyU v ↦ ?_) h0
    (by rw [hF0]; exact Subgroup.one_mem _) x hxU
  let vV : V := NormedSpace.fromTangentSpace (𝕜 := ℝ) y v
  change mfderiv I I (· * (F y)⁻¹) (F y) (mfderiv 𝓘(ℝ, V) I F y vV) ∈
    accessibilitySubalgebra I F ψ U
  rw [← addHatDeriv_apply]
  exact addHatDeriv_mem_accessibilitySubalgebra I F ψ hyU vV

/-- If `F '' U ⊆ S.connectedSubgroup` on an open set `U` where `F` is `C¹`, then `addHatDeriv I F`
maps every point of `U` into `S`. -/
theorem rightDeriv_mem_of_image_subset_connectedSubgroup
    (S : LieSubalgebra ℝ (GroupLieAlgebra I G)) {F : V → G} {U : Set V}
    (hUo : IsOpen U) (hF_diff : MDifferentiableOn 𝓘(ℝ, V) I F U)
    (hsub : F '' U ⊆ S.connectedSubgroup (I := I)) {x : V} (hxU : x ∈ U) (y : V) :
    addHatDeriv I F x y ∈ S := by
  let y' : TangentSpace 𝓘(ℝ, V) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm y
  have hmem : ∀ᶠ w in 𝓝 x, F w * (1 : G) ∈ S.connectedSubgroup (I := I) := by
    filter_upwards [hUo.mem_nhds hxU] with w hw
    rw [mul_one]
    exact hsub ⟨w, hw, rfl⟩
  have hder := LieSubalgebra.rightDeriv_mem_of_eventually_mem_connectedSubgroup S hUo hF_diff
    hxU 1 hmem y'
  change mfderiv I I (· * (F x)⁻¹) (F x) (mfderiv 𝓘(ℝ, V) I F x y) ∈ S at hder
  rwa [← addHatDeriv_apply] at hder

/-- **Equivalence with `h₂` (`main.tex` lines 409–411)**: if `S` is a Lie subalgebra whose connected
subgroup is the smallest connected Lie subgroup containing `F '' U`, then
`accessibilitySubalgebra I F ψ U` coincides with the smallest `bpsi`-invariant Lie subalgebra
containing `S`. -/
theorem accessibilitySubalgebra_eq_smallestInvariant_of_minimal_subgroup
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : V) ∈ U)
    (hF_diff : MDifferentiableOn 𝓘(ℝ, V) I F U) (hF0 : F 0 = 1)
    (S : LieSubalgebra ℝ (GroupLieAlgebra I G))
    (hS_cov : F '' U ⊆ S.connectedSubgroup (I := I))
    (hS_min : ∀ K : LieSubalgebra ℝ (GroupLieAlgebra I G),
      F '' U ⊆ K.connectedSubgroup (I := I) →
      S.connectedSubgroup (I := I) ≤ K.connectedSubgroup (I := I)) :
    accessibilitySubalgebra I F ψ U =
      sInf { K : LieSubalgebra ℝ (GroupLieAlgebra I G) |
        S ≤ K ∧ K.map (infAutOfMulEquiv I ψ hψ hψ_inv).toLieHom ≤ K } := by
  let bpsi := infAutOfMulEquiv I ψ hψ hψ_inv
  apply le_antisymm
  · refine le_sInf fun K ⟨hSK, hKinv⟩ ↦ ?_
    refine accessibilitySubalgebra_le_of_invariant I F ψ hψ hψ_inv U K (fun x hx y ↦ ?_) hKinv
    exact rightDeriv_mem_of_image_subset_connectedSubgroup I K hUo hF_diff
      (hS_cov.trans (LieSubalgebra.connectedSubgroup_mono hSK)) hx y
  · refine sInf_le ⟨?_, ?_⟩
    · exact le_of_connectedSubgroup_le I
        (hS_min _ (image_subset_connectedSubgroup_accessibilitySubalgebra I F ψ hUo hUc h0
          hF_diff hF0))
    · rw [map_accessibilitySubalgebra_eq I F ψ hψ hψ_inv U]

/-- **Proposition (`\ref{proposition2}`)**: for every `k : ℕ`, `R_k(1) ⊆ H`, where
`H = (accessibilitySubalgebra I F ψ U).connectedSubgroup`. -/
theorem reachableSetAt_subset_connectedSubgroup_accessibilitySubalgebra
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : V) ∈ U)
    (hF_diff : MDifferentiableOn 𝓘(ℝ, V) I F U) (hF0 : F 0 = 1) (k : ℕ) :
    reachableSetAt (linearStep F ψ) U k 1 ⊆
      (accessibilitySubalgebra I F ψ U).connectedSubgroup (I := I) := by
  let h := accessibilitySubalgebra I F ψ U
  let Hsub := h.connectedSubgroup (I := I)
  have hF_mem : ∀ x ∈ U, F x ∈ Hsub := fun x hx ↦
    image_subset_connectedSubgroup_accessibilitySubalgebra I F ψ hUo hUc h0 hF_diff hF0
      ⟨x, hx, rfl⟩
  have hψ_mem : ∀ g ∈ Hsub, ψ g ∈ Hsub := by
    have hmap : Hsub.map ψ.toMonoidHom ≤ Hsub := by
      refine LieSubalgebra.map_connectedSubgroup_le_of_monoidHom h h ψ.toMonoidHom hψ ?_
      intro X hX
      have hmap_h := map_accessibilitySubalgebra_eq I F ψ hψ hψ_inv U
      change X ∈ h at hX
      have hmem : (infAutOfMulEquiv I ψ hψ hψ_inv).toLieHom X ∈
          h.map (infAutOfMulEquiv I ψ hψ hψ_inv).toLieHom :=
        ⟨X, hX, rfl⟩
      rwa [hmap_h] at hmem
    intro g hg
    exact hmap ⟨g, hg, rfl⟩
  rintro _ ⟨u, huU, rfl⟩
  induction k with
  | zero => exact Hsub.one_mem
  | succ k ih =>
    rw [forwardTrajectory_succ, linearStep_apply]
    exact Hsub.mul_mem (hF_mem _ (huU _)) (hψ_mem _ ih)

/-- All positively reachable points from the identity stay inside `H`. -/
theorem reachableSet_subset_connectedSubgroup_accessibilitySubalgebra
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : V) ∈ U)
    (hF_diff : MDifferentiableOn 𝓘(ℝ, V) I F U) (hF0 : F 0 = 1) :
    reachableSet (linearStep F ψ) U 1 ⊆
      (accessibilitySubalgebra I F ψ U).connectedSubgroup (I := I) := by
  refine Set.iUnion₂_subset fun k _ ↦ ?_
  exact reachableSetAt_subset_connectedSubgroup_accessibilitySubalgebra I F ψ hψ hψ_inv hUo hUc
    h0 hF_diff hF0 k

/-- **Necessity in `Theorem \ref{accessibilityCondition}` (`main.tex` line 437)**: if `h ≠ ⊤`, then
`R(1)` has empty interior and the system is not forward accessible (hence not accessible). -/
theorem not_isAccessible_of_accessibilitySubalgebra_ne_top
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : V) ∈ U)
    (hF_diff : MDifferentiableOn 𝓘(ℝ, V) I F U) (hF0 : F 0 = 1)
    (hne : accessibilitySubalgebra I F ψ U ≠ ⊤) :
    ¬ IsAccessible (linearStep F ψ) U := by
  intro ⟨hfwd, _⟩
  have hsub := reachableSet_subset_connectedSubgroup_accessibilitySubalgebra I F ψ hψ hψ_inv
    hUo hUc h0 hF_diff hF0
  have hempty := LieSubalgebra.interior_connectedSubgroup_eq_empty (I := I)
    (accessibilitySubalgebra I F ψ U) hne
  obtain ⟨x, hx⟩ := hfwd 1
  have hxH : x ∈ interior ((accessibilitySubalgebra I F ψ U).connectedSubgroup (I := I) : Set G) :=
    interior_mono hsub hx
  rw [hempty] at hxH
  exact hxH

end SubgroupAndAccessibility

section MaximalSubspaceCriterion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

private def appendLE (d₁ d₂ : ℕ) :
    ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ≃ₗ[ℝ] (Fin (d₁ + d₂) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i ↦ z (Fin.castAdd d₂ i), fun j ↦ z (Fin.natAdd d₁ j))
  left_inv p := Prod.ext (funext fun i ↦ Fin.append_left _ _ i)
    (funext fun j ↦ Fin.append_right _ _ j)
  right_inv z := Fin.append_castAdd_natAdd
  map_add' p q := by
    ext i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp

private def appendCLE (d₁ d₂ : ℕ) :
    ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ≃L[ℝ] (Fin (d₁ + d₂) → ℝ) :=
  (appendLE d₁ d₂).toContinuousLinearEquiv

private lemma appendCLE_apply {d₁ d₂ : ℕ} (x : Fin d₁ → ℝ) (y : Fin d₂ → ℝ) :
    appendCLE d₁ d₂ (x, y) = Fin.append x y := rfl

private def fstProj (d₁ d₂ : ℕ) : (Fin (d₁ + d₂) → ℝ) →L[ℝ] (Fin d₁ → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin d₁ → ℝ) (Fin d₂ → ℝ)).comp
    (appendCLE d₁ d₂).symm.toContinuousLinearMap

private def sndProj (d₁ d₂ : ℕ) : (Fin (d₁ + d₂) → ℝ) →L[ℝ] (Fin d₂ → ℝ) :=
  (ContinuousLinearMap.snd ℝ (Fin d₁ → ℝ) (Fin d₂ → ℝ)).comp
    (appendCLE d₁ d₂).symm.toContinuousLinearMap

private lemma fstProj_appendCLE {d₁ d₂ : ℕ} (x : Fin d₁ → ℝ) (y : Fin d₂ → ℝ) :
    fstProj d₁ d₂ (appendCLE d₁ d₂ (x, y)) = x := by
  simp [fstProj]

private lemma sndProj_appendCLE {d₁ d₂ : ℕ} (x : Fin d₁ → ℝ) (y : Fin d₂ → ℝ) :
    sndProj d₁ d₂ (appendCLE d₁ d₂ (x, y)) = y := by
  simp [sndProj]

private lemma toLinearMap_trans {M : Type*} [AddCommGroup M] [Module ℝ M]
    (e₁ e₂ : M ≃ₗ[ℝ] M) :
    (e₁.trans e₂).toLinearMap = e₂.toLinearMap ∘ₗ e₁.toLinearMap := rfl

private def powLinearEquiv {M : Type*} [AddCommGroup M] [Module ℝ M] (e : M ≃ₗ[ℝ] M) :
    ℕ → M ≃ₗ[ℝ] M
  | 0 => LinearEquiv.refl ℝ M
  | n + 1 => (powLinearEquiv e n).trans e

private lemma powLinearEquiv_toLinearMap {M : Type*} [AddCommGroup M] [Module ℝ M]
    (e : M ≃ₗ[ℝ] M) (n : ℕ) :
    (powLinearEquiv e n).toLinearMap = e.toLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powLinearEquiv, toLinearMap_trans, ih, pow_succ', Module.End.mul_eq_comp]

private lemma map_symm_eq_of_map_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    {W : Submodule ℝ M} (T : M ≃ₗ[ℝ] M) (hW : W.map T.toLinearMap = W) :
    W.map T.symm.toLinearMap = W := by
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hW] at hy
    rcases hy with ⟨z, hz, hzy⟩
    simpa [← hzy] using hz
  · intro hx
    refine ⟨T x, ?_, T.symm_apply_apply x⟩
    rw [← hW]
    exact ⟨x, hx, rfl⟩

private lemma addHatDeriv_combine (ψ : G ≃* G) (hψ : Continuous ψ)
    (hψ_inv : Continuous ψ.symm) {d₁ d₂ : ℕ}
    {f₁ : (Fin d₁ → ℝ) → G} {f₂ : (Fin d₂ → ℝ) → G}
    (hf₁ : ContMDiff 𝓘(ℝ, Fin d₁ → ℝ) I 1 f₁) (hf₂ : ContMDiff 𝓘(ℝ, Fin d₂ → ℝ) I 1 f₂)
    (a : G) (m l : ℕ) :
    let comb : (Fin (d₁ + d₂) → ℝ) → G := fun z ↦
      f₁ (fstProj d₁ d₂ z) * (ψ^[m]) (a * (ψ^[l]) (f₂ (sndProj d₁ d₂ z)))
    let bpsi := infAutOfMulEquiv I ψ hψ hψ_inv
    let T : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
      (TauCeti.Lie.tangentAd (I := I) (f₁ 0)).toLinearEquiv.toLinearMap ∘ₗ
        (bpsi.toLinearMap ^ m) ∘ₗ
        (TauCeti.Lie.tangentAd (I := I) a).toLinearEquiv.toLinearMap ∘ₗ
        (bpsi.toLinearMap ^ l)
    ContMDiff 𝓘(ℝ, Fin (d₁ + d₂) → ℝ) I 1 comb ∧
      LinearMap.range (addHatDeriv I comb 0).toLinearMap =
        LinearMap.range (addHatDeriv I f₁ 0).toLinearMap ⊔
          (LinearMap.range (addHatDeriv I f₂ 0).toLinearMap).map T := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  intro comb bpsi T
  let g₁ : (Fin (d₁ + d₂) → ℝ) → G := fun z ↦ f₁ (fstProj d₁ d₂ z)
  let f₂p : (Fin (d₁ + d₂) → ℝ) → G := fun z ↦ f₂ (sndProj d₁ d₂ z)
  let g₂ : (Fin (d₁ + d₂) → ℝ) → G := fun z ↦ (ψ^[m]) (a * (ψ^[l]) (f₂p z))
  have hg₁ : ContMDiff 𝓘(ℝ, Fin (d₁ + d₂) → ℝ) I 1 g₁ :=
    hf₁.comp (fstProj d₁ d₂).contDiff.contMDiff
  have hf₂p : ContMDiff 𝓘(ℝ, Fin (d₁ + d₂) → ℝ) I 1 f₂p :=
    hf₂.comp (sndProj d₁ d₂).contDiff.contMDiff
  have hl_sm : ContMDiff I I ∞ (ψ^[l]) := contMDiff_iterate_mulAut I ψ hψ l
  have hm_sm : ContMDiff I I ∞ (ψ^[m]) := contMDiff_iterate_mulAut I ψ hψ m
  have hmul_a : ContMDiff I I 1 (fun x : G ↦ a * x) :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := a)).of_le (by simp)
  have hg₂ : ContMDiff 𝓘(ℝ, Fin (d₁ + d₂) → ℝ) I 1 g₂ :=
    (hm_sm.of_le (by simp)).comp (hmul_a.comp ((hl_sm.of_le (by simp)).comp hf₂p))
  refine ⟨hg₁.mul hg₂, ?_⟩
  have hval (v : Fin (d₁ + d₂) → ℝ) :
      addHatDeriv I comb 0 v =
        addHatDeriv I f₁ 0 (fstProj d₁ d₂ v) + T (addHatDeriv I f₂ 0 (sndProj d₁ d₂ v)) := by
    have hmul := addHatDeriv_mul I (hg₁.mdifferentiable one_ne_zero 0)
      (hg₂.mdifferentiable one_ne_zero 0) v
    have h1 : addHatDeriv I g₁ 0 v = addHatDeriv I f₁ 0 (fstProj d₁ d₂ v) := by
      change addHatDeriv I (f₁ ∘ fstProj d₁ d₂) 0 v = _
      rw [addHatDeriv_comp_fderiv I (hf₁.mdifferentiable one_ne_zero _)
        (fstProj d₁ d₂).differentiableAt v, (fstProj d₁ d₂).fderiv]
      rfl
    have h2 : addHatDeriv I g₂ 0 v =
        (bpsi.toLinearMap ^ m) ((TauCeti.Lie.tangentAd (I := I) a)
          ((bpsi.toLinearMap ^ l) (addHatDeriv I f₂ 0 (sndProj d₁ d₂ v)))) := by
      have ha_diff : MDifferentiableAt 𝓘(ℝ, Fin (d₁ + d₂) → ℝ) I
          (fun z ↦ a * (ψ^[l]) (f₂p z)) 0 :=
        (hmul_a.mdifferentiable one_ne_zero _).comp 0
          (((hl_sm.of_le (by simp)).mdifferentiable one_ne_zero _).comp 0
            (hf₂p.mdifferentiable one_ne_zero 0))
      change addHatDeriv I (fun z ↦ (ψ^[m]) (a * (ψ^[l]) (f₂p z))) 0 v = _
      rw [addHatDeriv_iterate_mulAut I ψ hψ hψ_inv ha_diff m v]
      have hl_diff : MDifferentiableAt 𝓘(ℝ, Fin (d₁ + d₂) → ℝ) I
          (fun z ↦ (ψ^[l]) (f₂p z)) 0 :=
        ((hl_sm.of_le (by simp)).mdifferentiable one_ne_zero _).comp 0
          (hf₂p.mdifferentiable one_ne_zero 0)
      rw [addHatDeriv_mul_left I hl_diff a v,
        addHatDeriv_iterate_mulAut I ψ hψ hψ_inv (hf₂p.mdifferentiable one_ne_zero 0) l v]
      have hf₂p_der : addHatDeriv I f₂p 0 v = addHatDeriv I f₂ 0 (sndProj d₁ d₂ v) := by
        change addHatDeriv I (f₂ ∘ sndProj d₁ d₂) 0 v = _
        rw [addHatDeriv_comp_fderiv I (hf₂.mdifferentiable one_ne_zero _)
          (sndProj d₁ d₂).differentiableAt v, (sndProj d₁ d₂).fderiv]
        rfl
      rw [hf₂p_der]
    change addHatDeriv I (fun z ↦ g₁ z * g₂ z) 0 v = _
    rw [hmul, h1, h2]
    rfl
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, hval v]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem ⟨_, rfl⟩))
  · refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨appendCLE d₁ d₂ (x, 0), ?_⟩
      change addHatDeriv I comb 0 (appendCLE d₁ d₂ (x, 0)) = _
      rw [hval, fstProj_appendCLE, sndProj_appendCLE, map_zero, map_zero, add_zero]
      rfl
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨appendCLE d₁ d₂ (0, y), ?_⟩
      change addHatDeriv I comb 0 (appendCLE d₁ d₂ (0, y)) = _
      rw [hval, fstProj_appendCLE, sndProj_appendCLE, map_zero, zero_add]
      rfl

private lemma W_max_of_family
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (hUo : IsOpen U) (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F U)
    (InSet : ℕ → Set G)
    (hIn_one : (1 : G) ∈ InSet 0)
    (hIn_psi : ∀ k, ψ '' InSet k ⊆ InSet (k + 1))
    (hIn_mul : ∀ k₁ k₂ x y, x ∈ InSet k₁ → y ∈ InSet k₂ →
      x * (ψ^[k₁]) y ∈ InSet (k₁ + k₂))
    (hIn_F : ∀ x ∈ U, F x ∈ InSet 1) :
    ∃ (k₀ d₀ : ℕ) (f₀ : (Fin d₀ → ℝ) → G),
      ContMDiff 𝓘(ℝ, Fin d₀ → ℝ) I 1 f₀ ∧
      Set.range f₀ ⊆ InSet k₀ ∧
      let W := LinearMap.range (addHatDeriv I f₀ 0).toLinearMap
      W.map (infAutOfMulEquiv I ψ hψ hψ_inv).toLinearMap = W ∧
      W.map (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv.toLinearMap = W ∧
      (∀ (l : ℕ) (g : G), g ∈ InSet l →
        W.map (TauCeti.Lie.tangentAd (I := I) g).toLinearEquiv.toLinearMap = W) ∧
      (∀ X ∈ W, ∀ Y ∈ W, ⁅X, Y⁆ ∈ W) ∧
      (∀ (k d : ℕ) (f : (Fin d → ℝ) → G),
        ContMDiff 𝓘(ℝ, Fin d → ℝ) I 1 f → Set.range f ⊆ InSet k →
        LinearMap.range (addHatDeriv I f 0).toLinearMap ≤ W) ∧
      (∀ x ∈ U, ∀ y : V, addHatDeriv I F x y ∈ W) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let bpsi := infAutOfMulEquiv I ψ hψ hψ_inv
  let InFam (W : Submodule ℝ (GroupLieAlgebra I G)) : Prop :=
    ∃ (k d : ℕ) (f : (Fin d → ℝ) → G),
      ContMDiff 𝓘(ℝ, Fin d → ℝ) I 1 f ∧ Set.range f ⊆ InSet k ∧
      W = LinearMap.range (addHatDeriv I f 0).toLinearMap
  have hbot : InFam ⊥ := by
    refine ⟨0, 0, fun _ ↦ (1 : G), contMDiff_const, ?_, ?_⟩
    · rintro _ ⟨_, rfl⟩; exact hIn_one
    · ext X; simp [addHatDeriv_const]
  let dims : Set ℕ :=
    { r | ∃ W : Submodule ℝ (GroupLieAlgebra I G), InFam W ∧ Module.finrank ℝ W = r }
  have hdims_ne : dims.Nonempty := ⟨0, ⊥, hbot, finrank_bot _ _⟩
  have hdims_bdd : BddAbove dims := by
    refine ⟨Module.finrank ℝ (GroupLieAlgebra I G), ?_⟩
    rintro r ⟨W, _, rfl⟩
    exact Submodule.finrank_le W
  obtain ⟨W, ⟨k₀, d₀, f₀, hf₀_sm, hf₀_range, rfl⟩, hmax⟩ := Nat.sSup_mem hdims_ne hdims_bdd
  have hW_max : ∀ {k d : ℕ} {f : (Fin d → ℝ) → G},
      ContMDiff 𝓘(ℝ, Fin d → ℝ) I 1 f → Set.range f ⊆ InSet k →
      Module.finrank ℝ (LinearMap.range (addHatDeriv I f 0).toLinearMap) ≤
        Module.finrank ℝ (LinearMap.range (addHatDeriv I f₀ 0).toLinearMap) := by
    intro k d f hf_sm hf_range
    rw [hmax]
    exact le_csSup hdims_bdd ⟨_, ⟨k, d, f, hf_sm, hf_range, rfl⟩, rfl⟩
  let W := LinearMap.range (addHatDeriv I f₀ 0).toLinearMap
  refine ⟨k₀, d₀, f₀, hf₀_sm, hf₀_range, ?_⟩
  have hT_fix : ∀ (k₁ k₂ : ℕ) (a : G) (l : ℕ) (m : ℕ),
      (∀ z : Fin (d₀ + d₀) → ℝ,
        f₀ (fstProj d₀ d₀ z) * (ψ^[m]) (a * (ψ^[l]) (f₀ (sndProj d₀ d₀ z))) ∈
          InSet (k₁ + k₂)) →
      let T : GroupLieAlgebra I G ≃ₗ[ℝ] GroupLieAlgebra I G :=
        (powLinearEquiv bpsi.toLinearEquiv l).trans
          ((TauCeti.Lie.tangentAd (I := I) a).toLinearEquiv.trans
            ((powLinearEquiv bpsi.toLinearEquiv m).trans
              (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv))
      W.map T.toLinearMap = W := by
    intro k₁ k₂ a l m hreach T
    obtain ⟨hsm, hrg⟩ := addHatDeriv_combine I ψ hψ hψ_inv hf₀_sm hf₀_sm a m l
    have hfin := hW_max hsm (Set.range_subset_iff.mpr hreach)
    rw [hrg] at hfin
    have hT_eq : T.toLinearMap =
        (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv.toLinearMap ∘ₗ
          (bpsi.toLinearMap ^ m) ∘ₗ
          (TauCeti.Lie.tangentAd (I := I) a).toLinearEquiv.toLinearMap ∘ₗ
          (bpsi.toLinearMap ^ l) := by
      dsimp only [T]
      simp only [toLinearMap_trans, powLinearEquiv_toLinearMap]
      rfl
    rw [← hT_eq] at hfin
    have hsup_eq : W ⊔ W.map T.toLinearMap = W :=
      (Submodule.eq_of_le_of_finrank_le le_sup_left hfin).symm
    have hle : W.map T.toLinearMap ≤ W := le_sup_right.trans hsup_eq.le
    exact Submodule.eq_of_le_of_finrank_eq hle (T.finrank_map_eq W)
  have hA_pow : ∀ m : ℕ,
      (∀ z : Fin (d₀ + d₀) → ℝ,
        f₀ (fstProj d₀ d₀ z) * (ψ^[m]) (f₀ (sndProj d₀ d₀ z)) ∈ InSet (k₀ + m)) →
      W.map ((TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv.toLinearMap ∘ₗ
        (bpsi.toLinearMap ^ m)) = W := fun m hm ↦ by
    have hfix := hT_fix k₀ m 1 0 m fun z ↦ by
      rw [one_mul, Function.iterate_zero_apply]; exact hm z
    dsimp only at hfix
    have hT_eq :
        ((powLinearEquiv bpsi.toLinearEquiv 0).trans
          ((TauCeti.Lie.tangentAd (I := I) (1 : G)).toLinearEquiv.trans
            ((powLinearEquiv bpsi.toLinearEquiv m).trans
              (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv))).toLinearMap =
        (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv.toLinearMap ∘ₗ
          (bpsi.toLinearMap ^ m) := by
      rw [toLinearMap_trans, toLinearMap_trans, toLinearMap_trans, powLinearEquiv_toLinearMap,
        powLinearEquiv_toLinearMap, pow_zero, Module.End.one_eq_id, LinearMap.comp_id,
        TauCeti.Lie.tangentAd_one]
      have hid1 : (LieEquiv.refl :
          GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G).toLinearEquiv.toLinearMap =
            LinearMap.id := rfl
      rw [hid1, LinearMap.comp_id]; rfl
    rwa [hT_eq] at hfix
  have hA0 := hA_pow k₀ fun z ↦ hIn_mul k₀ k₀ _ _ (hf₀_range ⟨_, rfl⟩) (hf₀_range ⟨_, rfl⟩)
  have hA1 := hA_pow (k₀ + 1) fun z ↦ by
    rw [Function.iterate_succ_apply]
    exact hIn_mul k₀ (k₀ + 1) _ _ (hf₀_range ⟨_, rfl⟩) (hIn_psi k₀ ⟨_, hf₀_range ⟨_, rfl⟩, rfl⟩)
  have hbpsi_W : W.map bpsi.toLinearMap = W := by
    let A : GroupLieAlgebra I G ≃ₗ[ℝ] GroupLieAlgebra I G :=
      (powLinearEquiv bpsi.toLinearEquiv k₀).trans
        (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv
    have hA_lm : A.toLinearMap =
        (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv.toLinearMap ∘ₗ
          (bpsi.toLinearMap ^ k₀) := by
      rw [toLinearMap_trans, powLinearEquiv_toLinearMap]; rfl
    have hA_eq : W.map A.toLinearMap = W := by rw [hA_lm]; exact hA0
    have hAb_lm : (bpsi.toLinearEquiv.trans A).toLinearMap =
        (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv.toLinearMap ∘ₗ
          (bpsi.toLinearMap ^ (k₀ + 1)) := by
      have hb_le : bpsi.toLinearEquiv.toLinearMap = bpsi.toLinearMap := rfl
      rw [toLinearMap_trans, hA_lm, hb_le, LinearMap.comp_assoc]; congr 1
    have hAb_eq : W.map (bpsi.toLinearEquiv.trans A).toLinearMap = W := by
      rw [hAb_lm]; exact hA1
    have hcomp : (bpsi.toLinearEquiv.trans A).toLinearMap = A.toLinearMap ∘ₗ bpsi.toLinearMap :=
      rfl
    rw [hcomp, Submodule.map_comp] at hAb_eq
    have hinv_le : W.map bpsi.toLinearMap = W.map A.symm.toLinearMap := by
      ext x
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨A (bpsi y), ?_, A.symm_apply_apply _⟩
        rw [← hAb_eq]
        exact ⟨bpsi y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        rw [← hAb_eq] at hz
        rcases hz with ⟨w, hw, hwz⟩
        simpa [← hwz, A.symm_apply_apply] using hw
    rw [hinv_le, map_symm_eq_of_map_eq A hA_eq]
  have hbpsi_pow : ∀ n : ℕ, W.map (bpsi.toLinearMap ^ n) = W := fun n ↦ by
    induction n with
    | zero => simp [Module.End.one_eq_id]
    | succ n ih => rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp, ih, hbpsi_W]
  have hAd0_W : W.map (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv.toLinearMap = W := by
    rw [Submodule.map_comp, hbpsi_pow k₀] at hA0
    exact hA0
  have hAd_R : ∀ (l : ℕ) (g : G), g ∈ InSet l →
      W.map (TauCeti.Lie.tangentAd (I := I) g).toLinearEquiv.toLinearMap = W := by
    intro l g hg
    have hreach : ∀ z : Fin (d₀ + d₀) → ℝ,
        f₀ (fstProj d₀ d₀ z) * (ψ^[k₀]) (g * (ψ^[l]) (f₀ (sndProj d₀ d₀ z))) ∈
          InSet (k₀ + (l + k₀)) := fun z ↦
      hIn_mul k₀ (l + k₀) _ _ (hf₀_range ⟨_, rfl⟩)
        (hIn_mul l k₀ g _ hg (hf₀_range ⟨_, rfl⟩))
    have hfix := hT_fix k₀ (l + k₀) g l k₀ hreach
    dsimp only at hfix
    let A : GroupLieAlgebra I G ≃ₗ[ℝ] GroupLieAlgebra I G :=
      (powLinearEquiv bpsi.toLinearEquiv k₀).trans
        (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv
    have hA_lm : A.toLinearMap =
        (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv.toLinearMap ∘ₗ
          (bpsi.toLinearMap ^ k₀) := by
      rw [toLinearMap_trans, powLinearEquiv_toLinearMap]; rfl
    have hA_eq : W.map A.toLinearMap = W := by rw [hA_lm]; exact hA0
    have hcomp12 :
        ((powLinearEquiv bpsi.toLinearEquiv l).trans
          ((TauCeti.Lie.tangentAd (I := I) g).toLinearEquiv.trans
            ((powLinearEquiv bpsi.toLinearEquiv k₀).trans
              (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv))).toLinearMap =
        A.toLinearMap ∘ₗ
          ((TauCeti.Lie.tangentAd (I := I) g).toLinearEquiv.toLinearMap ∘ₗ
            (bpsi.toLinearMap ^ l)) := by
      have hb_le : bpsi.toLinearEquiv.toLinearMap = bpsi.toLinearMap := rfl
      rw [hA_lm, toLinearMap_trans, toLinearMap_trans, toLinearMap_trans,
        powLinearEquiv_toLinearMap, powLinearEquiv_toLinearMap, hb_le]
      rfl
    rw [hcomp12, Submodule.map_comp] at hfix
    have hmid : W.map ((TauCeti.Lie.tangentAd (I := I) g).toLinearEquiv.toLinearMap ∘ₗ
        (bpsi.toLinearMap ^ l)) = W := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hmemA : A (((TauCeti.Lie.tangentAd (I := I) g).toLinearEquiv)
            ((bpsi.toLinearMap ^ l) y)) ∈ W := by
          rw [← hfix]
          exact ⟨((TauCeti.Lie.tangentAd (I := I) g).toLinearEquiv)
            ((bpsi.toLinearMap ^ l) y), ⟨y, hy, rfl⟩, rfl⟩
        rw [← hA_eq] at hmemA
        rcases hmemA with ⟨z, hz, hzq⟩
        exact A.injective hzq ▸ hz
      · intro hx
        have hxA : A x ∈ W := by rw [← hA_eq]; exact ⟨x, hx, rfl⟩
        rw [← hfix] at hxA
        rcases hxA with ⟨w, hw, hwx⟩
        rwa [← A.injective hwx]
    rw [Submodule.map_comp, hbpsi_pow l] at hmid
    exact hmid
  have hlie : ∀ X ∈ W, ∀ Y ∈ W, ⁅X, Y⁆ ∈ W := by
    intro X hX Y hY
    rcases hY with ⟨y, hy⟩
    have hy' : addHatDeriv I f₀ 0 y = Y := hy
    have hAd_symm := map_symm_eq_of_map_eq (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv
      hAd0_W
    let Z : GroupLieAlgebra I G := (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).symm X
    have hZ : Z ∈ W := by rw [← hAd_symm]; exact ⟨X, hX, rfl⟩
    let FX : G → E := fun h ↦ show E from TauCeti.Lie.tangentAd (I := I) h Z
    have hFX_cont : ContMDiff I 𝓘(ℝ, E) ∞ FX :=
      TauCeti.Lie.contMDiff_tangentAd_apply_const (I := I) (G := G) Z
    let eG : GroupLieAlgebra I G ≃L[ℝ] E := tangentSpaceCastModel I (1 : G)
    let W_E : Submodule ℝ E := W.map eG.toLinearMap
    have hW_E_closed : IsClosed (W_E : Set E) := W_E.isClosed_of_finiteDimensional
    let c : ℝ → E := fun t ↦ FX (f₀ (t • y))
    have hc_mem : ∀ t : ℝ, c t ∈ W_E := fun t ↦ by
      have htg : TauCeti.Lie.tangentAd (I := I) (f₀ (t • y)) Z ∈ W := by
        rw [← hAd_R k₀ (f₀ (t • y)) (hf₀_range ⟨t • y, rfl⟩)]
        exact ⟨Z, hZ, rfl⟩
      exact ⟨_, htg, rfl⟩
    have hline_diff : DifferentiableAt ℝ (fun t : ℝ ↦ t • y) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const y).differentiableAt
    have hc_diff : DifferentiableAt ℝ c 0 := by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ f₀ (t • y)) 0 :=
        (hf₀_sm.mdifferentiable one_ne_zero _).comp 0 hline_diff.mdifferentiableAt
      exact ((hFX_cont.mdifferentiable (by simp) _).comp 0 h1).differentiableAt
    have hderiv_val : fderiv ℝ c 0 1 = eG ⁅Y, X⁆ := by
      have hline_fderiv : fderiv ℝ (fun t : ℝ ↦ t • y) 0 1 = y := by
        simpa using congrArg (fun L : ℝ →L[ℝ] (Fin d₀ → ℝ) ↦ L 1)
          ((hasDerivAt_id (0 : ℝ)).smul_const y).hasFDerivAt.fderiv
      have hf0_line : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ f₀ (t • y)) 0 :=
        (hf₀_sm.mdifferentiable one_ne_zero _).comp 0 hline_diff.mdifferentiableAt
      have hFX_at : MDifferentiableAt I 𝓘(ℝ, E) FX (f₀ ((0 : ℝ) • y)) := by
        rw [zero_smul]; exact (hFX_cont.mdifferentiable (by simp)) (f₀ 0)
      have hchain := hatDerivToNormed_comp_addHatDeriv I
        (F := fun t : ℝ ↦ f₀ (t • y)) hFX_at hf0_line (1 : ℝ)
      have hadd := addHatDeriv_comp_fderiv I (F := f₀) (φ := fun t : ℝ ↦ t • y)
        (hf₀_sm.mdifferentiable one_ne_zero _) hline_diff (1 : ℝ)
      rw [hline_fderiv, zero_smul, hy'] at hadd
      change addHatDeriv I (fun t ↦ f₀ (t • y)) 0 1 = Y at hadd
      change fderiv ℝ (FX ∘ fun t : ℝ ↦ f₀ (t • y)) 0 1 = _
      rw [← hchain, hadd, zero_smul, hatDerivToNormed_tangentAd]
      have hZX : TauCeti.Lie.tangentAd (I := I) (f₀ 0) Z = X := by simp [Z]
      rw [hZX, LieAlgebra.ad_apply]; rfl
    have hhas : HasDerivAt c (eG ⁅Y, X⁆) 0 := by
      simpa [hderiv_val] using hc_diff.hasFDerivAt.hasDerivAt
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (c t - c 0)) (𝓝[≠] (0 : ℝ)) (𝓝 (eG ⁅Y, X⁆)) := by
      simpa [slope_def_module] using hhas.tendsto_slope_zero
    have hev_W : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (c t - c 0) ∈ (W_E : Set E) :=
      eventually_nhdsWithin_of_forall fun t _ ↦ W_E.smul_mem _ (W_E.sub_mem (hc_mem t) (hc_mem 0))
    have hmem_E : eG ⁅Y, X⁆ ∈ W_E := hW_E_closed.mem_of_tendsto htend hev_W
    rcases hmem_E with ⟨U', hU', hU'eq⟩
    have hYX : ⁅Y, X⁆ ∈ W := (eG.injective hU'eq) ▸ hU'
    have hneg := W.neg_mem hYX
    rwa [lie_skew X Y] at hneg
  have hle_W : ∀ (k d : ℕ) (f : (Fin d → ℝ) → G),
      ContMDiff 𝓘(ℝ, Fin d → ℝ) I 1 f → Set.range f ⊆ InSet k →
      LinearMap.range (addHatDeriv I f 0).toLinearMap ≤ W := by
    intro k d f hf_sm hf_range
    have hreach : ∀ z : Fin (d + d₀) → ℝ,
        f (fstProj d d₀ z) * (ψ^[k]) (1 * (ψ^[0]) (f₀ (sndProj d d₀ z))) ∈
          InSet (k + k₀) := by
      intro z
      rw [one_mul, Function.iterate_zero_apply]
      exact hIn_mul k k₀ _ _ (hf_range ⟨_, rfl⟩) (hf₀_range ⟨_, rfl⟩)
    obtain ⟨hsm, hrg⟩ := addHatDeriv_combine I ψ hψ hψ_inv hf_sm hf₀_sm 1 k 0
    have hfin := hW_max hsm (Set.range_subset_iff.mpr hreach)
    rw [hrg] at hfin
    have hT_W : W.map ((TauCeti.Lie.tangentAd (I := I) (f 0)).toLinearEquiv.toLinearMap ∘ₗ
        (bpsi.toLinearMap ^ k) ∘ₗ
        (TauCeti.Lie.tangentAd (I := I) (1 : G)).toLinearEquiv.toLinearMap ∘ₗ
        (bpsi.toLinearMap ^ 0)) = W := by
      rw [pow_zero, Module.End.one_eq_id, LinearMap.comp_id, TauCeti.Lie.tangentAd_one]
      have hid1 : (LieEquiv.refl :
          GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G).toLinearEquiv.toLinearMap =
            LinearMap.id := rfl
      rw [hid1, LinearMap.comp_id, Submodule.map_comp, hbpsi_pow k]
      exact hAd_R k (f 0) (hf_range ⟨0, rfl⟩)
    rw [hT_W] at hfin
    have hsup : LinearMap.range (addHatDeriv I f 0).toLinearMap ⊔ W = W :=
      (Submodule.eq_of_le_of_finrank_le le_sup_right hfin).symm
    exact le_sup_left.trans hsup.le
  have hF_W : ∀ x ∈ U, ∀ y : V, addHatDeriv I F x y ∈ W := by
    intro x hxU y
    rcases Metric.isOpen_iff.mp hUo x hxU with ⟨ε, hε, hball⟩
    let δ : ℝ := ε / (2 * (1 + ‖y‖))
    have hδ_pos : 0 < δ := by positivity
    let α : ℝ → ℝ := fun t ↦ δ * Real.sin t
    have hα_cont : ContDiff ℝ 1 α := contDiff_const.mul Real.contDiff_sin
    let c : (Fin 1 → ℝ) → G := fun z ↦ F (x + α (z 0) • y)
    have hmaps : ∀ z : Fin 1 → ℝ, x + α (z 0) • y ∈ U := fun z ↦ by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hsin : |Real.sin (z 0)| ≤ 1 := Real.abs_sin_le_one _
      have habs : |α (z 0)| = δ * |Real.sin (z 0)| := by simp [α, abs_mul, abs_of_pos hδ_pos]
      have h1y : 1 + ‖y‖ ≠ 0 := by positivity
      rw [habs]
      calc δ * |Real.sin (z 0)| * ‖y‖ ≤ δ * 1 * ‖y‖ := by gcongr
        _ = (ε / 2) * (‖y‖ / (1 + ‖y‖)) := by dsimp only [δ]; field_simp
        _ < (ε / 2) * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith
        _ < ε := by linarith
    have hc_sm : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) I 1 c := by
      let φ : (Fin 1 → ℝ) → V := fun z ↦ x + α (z 0) • y
      have hφ_cd : ContDiff ℝ 1 φ :=
        contDiff_const.add ((hα_cont.comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff).smul contDiff_const)
      exact contMDiffOn_univ.mp (hF_c1.comp hφ_cd.contDiffOn.contMDiffOn fun z _ ↦ hmaps z)
    have hc_range : Set.range c ⊆ InSet 1 := by
      rintro _ ⟨z, rfl⟩; exact hIn_F _ (hmaps z)
    have hc_mem := hle_W 1 1 c hc_sm hc_range ⟨(1 : Fin 1 → ℝ), rfl⟩
    let φ : (Fin 1 → ℝ) → V := fun z ↦ x + α (z 0) • y
    have hφ_diff : DifferentiableAt ℝ φ 0 :=
      (contDiff_const.add ((hα_cont.comp (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff).smul contDiff_const)).differentiable
        one_ne_zero 0
    have hφ_fderiv : fderiv ℝ φ 0 1 = δ • y := by
      let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
      have hd : HasDerivAt α δ (p₀ 0) := by
        change HasDerivAt (fun t ↦ δ * Real.sin t) δ 0
        simpa [Real.cos_zero] using (Real.hasDerivAt_sin 0).const_mul δ
      have hαl : HasFDerivAt (fun z ↦ α (p₀ z))
          (((1 : ℝ →L[ℝ] ℝ).smulRight δ).comp p₀) 0 :=
        hd.hasFDerivAt.comp (0 : Fin 1 → ℝ) p₀.hasFDerivAt
      have hφ_has : HasFDerivAt φ
          ((((1 : ℝ →L[ℝ] ℝ).smulRight δ).comp p₀).smulRight y) 0 := by
        simpa [φ, p₀] using (hαl.smul_const y).const_add x
      rw [hφ_has.fderiv]; simp [p₀]
    have hF_at : MDifferentiableAt 𝓘(ℝ, V) I F x :=
      (hF_c1.mdifferentiableOn one_ne_zero x hxU).mdifferentiableAt (hUo.mem_nhds hxU)
    have hφ0 : φ 0 = x := by simp [φ, α]
    have hcd := addHatDeriv_comp_fderiv I (by rwa [hφ0]) hφ_diff (1 : Fin 1 → ℝ)
    change addHatDeriv I c 0 1 = _ at hcd
    rw [hφ0, hφ_fderiv, map_smul] at hcd
    change addHatDeriv I c 0 1 ∈ W at hc_mem
    rw [hcd] at hc_mem
    have hfin := W.smul_mem δ⁻¹ hc_mem
    rwa [smul_smul, inv_mul_cancel₀ hδ_pos.ne', one_smul] at hfin
  exact ⟨hbpsi_W, hAd0_W, hAd_R, hlie, hle_W, hF_W⟩

private lemma W_max_properties
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (hUo : IsOpen U) (h0 : (0 : V) ∈ U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F U) (hF0 : F 0 = 1) :
    ∃ (k₀ d₀ : ℕ) (f₀ : (Fin d₀ → ℝ) → G),
      ContMDiff 𝓘(ℝ, Fin d₀ → ℝ) I 1 f₀ ∧
      Set.range f₀ ⊆ reachableSetAt (linearStep F ψ) U k₀ 1 ∧
      let W := LinearMap.range (addHatDeriv I f₀ 0).toLinearMap
      W.map (infAutOfMulEquiv I ψ hψ hψ_inv).toLinearMap = W ∧
      W.map (TauCeti.Lie.tangentAd (I := I) (f₀ 0)).toLinearEquiv.toLinearMap = W ∧
      (∀ (l : ℕ) (g : G), g ∈ reachableSetAt (linearStep F ψ) U l 1 →
        W.map (TauCeti.Lie.tangentAd (I := I) g).toLinearEquiv.toLinearMap = W) ∧
      (∀ X ∈ W, ∀ Y ∈ W, ⁅X, Y⁆ ∈ W) ∧
      (∀ (k d : ℕ) (f : (Fin d → ℝ) → G),
        ContMDiff 𝓘(ℝ, Fin d → ℝ) I 1 f →
        Set.range f ⊆ reachableSetAt (linearStep F ψ) U k 1 →
        LinearMap.range (addHatDeriv I f 0).toLinearMap ≤ W) ∧
      (∀ x ∈ U, ∀ y : V, addHatDeriv I F x y ∈ W) :=
  W_max_of_family I F ψ hψ hψ_inv hUo hF_c1
    (fun k ↦ reachableSetAt (linearStep F ψ) U k 1)
    ⟨fun _ ↦ 0, fun _ ↦ h0, rfl⟩
    (image_psi_reachableSetAt_subset F ψ h0 hF0)
    (fun _ _ x y hx hy ↦ by
      rw [reachableSetAt_linearStep_add_right]
      exact ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩)
    (fun x hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, by simp [linearStep_apply]⟩)

/-- Under `U` open with `0 ∈ U`, `F` `C¹` on `U` with `F 0 = 1`, and continuous `ψ`,
`accessibilitySubalgebra I F ψ U` equals the range of `addHatDeriv I f₀ 0` for the maximal-rank
witness `f₀`, so `accessibilitySubalgebra = ⊤` implies `∃ k ≥ 1, (interior (R_k(1))).Nonempty`. -/
theorem nonempty_interior_reachableSetAt_of_accessibilitySubalgebra_eq_top
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (hUo : IsOpen U) (h0 : (0 : V) ∈ U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F U) (hF0 : F 0 = 1)
    (htop : accessibilitySubalgebra I F ψ U = ⊤) :
    ∃ k ≥ 1, (interior (reachableSetAt (linearStep F ψ) U k 1)).Nonempty := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨k₀, d₀, f₀, hf₀_sm, hf₀_range, hbpsi_W, _, _, hlie, _, hF_W⟩ :=
    W_max_properties I F ψ hψ hψ_inv hUo h0 hF_c1 hF0
  let W : Submodule ℝ (GroupLieAlgebra I G) := LinearMap.range (addHatDeriv I f₀ 0).toLinearMap
  let W_sub : LieSubalgebra ℝ (GroupLieAlgebra I G) :=
    { W with
      lie_mem' := fun hX hY ↦ hlie _ hX _ hY }
  have hW_inv : W_sub.map (infAutOfMulEquiv I ψ hψ hψ_inv).toLieHom ≤ W_sub := by
    rintro _ ⟨X, hX, rfl⟩
    have hmem : (infAutOfMulEquiv I ψ hψ hψ_inv).toLinearMap X ∈
        LinearMap.range (addHatDeriv I f₀ 0).toLinearMap := by
      rw [← hbpsi_W]
      exact ⟨X, hX, rfl⟩
    exact hmem
  have hle_W : accessibilitySubalgebra I F ψ U ≤ W_sub :=
    accessibilitySubalgebra_le_of_invariant I F ψ hψ hψ_inv U W_sub hF_W hW_inv
  rw [htop] at hle_W
  have hW_top : W = ⊤ := eq_top_iff.mpr fun X _ ↦ hle_W (by simp)
  have hsurj_hat : Function.Surjective (addHatDeriv I f₀ 0) :=
    LinearMap.range_eq_top.mp hW_top
  have hsurj_mf : Function.Surjective (mfderiv 𝓘(ℝ, Fin d₀ → ℝ) I f₀ 0) := by
    intro v
    obtain ⟨w, hw⟩ := hsurj_hat ((rightTranslateEquiv I (f₀ 0)).symm v)
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin d₀ → ℝ)).symm w, ?_⟩
    apply (rightTranslateEquiv I (f₀ 0)).symm.injective
    change addHatDeriv I f₀ 0 w = (rightTranslateEquiv I (f₀ 0)).symm v
    exact hw
  let _ : IsManifold I 1 G := IsManifold.of_le (I := I) (n := ∞) (m := 1) (by simp)
  have hreg : TauCeti.IsRegularPoint 𝓘(ℝ, Fin d₀ → ℝ) I f₀ 0 :=
    (TauCeti.isRegularPoint_iff).mpr hsurj_mf
  obtain ⟨t, ht_open, hf0_t, s, _, _, hsect⟩ :=
    hreg.exists_contMDiffOn_section hf₀_sm.contMDiffOn isOpen_univ (Set.mem_univ 0) le_rfl
  let k : ℕ := max k₀ 1
  have ht_sub : t ⊆ reachableSetAt (linearStep F ψ) U k 1 := fun y hy ↦ by
    have h1 : y ∈ Set.range f₀ := ⟨s y, hsect y hy⟩
    exact reachableSetAt_linearStep_mono F ψ h0 hF0 (le_max_left k₀ 1) (hf₀_range h1)
  exact ⟨k, le_max_right k₀ 1, f₀ 0, interior_mono ht_sub (by rwa [ht_open.interior_eq])⟩

/-- **Theorem (`\ref{accessibilityCondition}`, open-neighborhood version)**: for an open connected
neighborhood `U` of `0` with `F` `C¹` on `U`, `F 0 = 1`, and continuous `ψ, ψ⁻¹`,
`int R(1) ≠ ∅ ↔ accessibilitySubalgebra I F ψ U = ⊤`. -/
theorem nonempty_interior_reachableSet_iff_accessibilitySubalgebra_eq_top
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : V) ∈ U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F U) (hF0 : F 0 = 1) :
    (interior (reachableSet (linearStep F ψ) U 1)).Nonempty ↔
      accessibilitySubalgebra I F ψ U = ⊤ := by
  constructor
  · intro hne
    by_contra hne_top
    have hsub := reachableSet_subset_connectedSubgroup_accessibilitySubalgebra I F ψ hψ hψ_inv
      hUo hUc h0 (hF_c1.mdifferentiableOn one_ne_zero) hF0
    have hempty := LieSubalgebra.interior_connectedSubgroup_eq_empty (I := I)
      (accessibilitySubalgebra I F ψ U) hne_top
    obtain ⟨x, hx⟩ := hne
    have hxH := interior_mono hsub hx
    rw [hempty] at hxH
    exact hxH
  · intro htop
    obtain ⟨k, hk, hRk⟩ := nonempty_interior_reachableSetAt_of_accessibilitySubalgebra_eq_top
      I F ψ hψ hψ_inv hUo h0 hF_c1 hF0 htop
    have hsub : reachableSetAt (linearStep F ψ) U k 1 ⊆ reachableSet (linearStep F ψ) U 1 :=
      fun y hy ↦ (mem_reachableSet_iff _ _ _ _).mpr ⟨k, hk, hy⟩
    exact hRk.mono (interior_mono hsub)

/-- **Theorem (`\ref{accessibilityCondition}`, lines 415 and 563)**: for an open connected
neighborhood `U` of `0`, `F` `C¹` on `U` with `F 0 = 1`, and continuous `ψ, ψ⁻¹` (without requiring
compactness of `U`), the discrete-time linear system is accessible (forward and backward from every
`g ∈ G`) if and only if `accessibilitySubalgebra I F ψ U = ⊤`. -/
theorem isAccessible_linearStep_iff_accessibilitySubalgebra_eq_top
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : V) ∈ U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F U) (hF0 : F 0 = 1) :
    IsAccessible (linearStep F ψ) U ↔ accessibilitySubalgebra I F ψ U = ⊤ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  constructor
  · intro hacc
    exact (nonempty_interior_reachableSet_iff_accessibilitySubalgebra_eq_top
      I F ψ hψ hψ_inv hUo hUc h0 hF_c1 hF0).mp (hacc.1 1)
  · intro htop
    obtain ⟨k, hk, hRk⟩ := nonempty_interior_reachableSetAt_of_accessibilitySubalgebra_eq_top
      I F ψ hψ hψ_inv hUo h0 hF_c1 hF0 htop
    have hCk := (nonempty_interior_reachableSetAt_iff_controllableSetAt F ψ hψ hψ_inv U k).mp hRk
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · let eR : G ≃ₜ G :=
        { toFun := (· * ψ^[k] g)
          invFun := (· * (ψ^[k] g)⁻¹)
          left_inv := fun y ↦ by simp
          right_inv := fun y ↦ by simp
          continuous_toFun := continuous_id.mul continuous_const
          continuous_invFun := continuous_id.mul continuous_const }
      have himg : reachableSetAt (linearStep F ψ) U k g =
          eR '' reachableSetAt (linearStep F ψ) U k 1 :=
        reachableSetAt_linearStep_eq_image F ψ U k g
      have hne_g : (interior (reachableSetAt (linearStep F ψ) U k g)).Nonempty := by
        rw [himg, ← eR.image_interior]
        rcases hRk with ⟨z, hz⟩
        exact ⟨eR z, z, hz, rfl⟩
      have hsub : reachableSetAt (linearStep F ψ) U k g ⊆ reachableSet (linearStep F ψ) U g :=
        fun y hy ↦ (mem_reachableSet_iff _ _ _ _).mpr ⟨k, hk, hy⟩
      exact hne_g.mono (interior_mono hsub)
    · let eC : G ≃ₜ G :=
        { toFun := (· * ψ.symm^[k] g⁻¹)
          invFun := (· * (ψ.symm^[k] g⁻¹)⁻¹)
          left_inv := fun y ↦ by simp
          right_inv := fun y ↦ by simp
          continuous_toFun := continuous_id.mul continuous_const
          continuous_invFun := continuous_id.mul continuous_const }
      have hpre : controllableSetAt (linearStep F ψ) U k g =
          eC ⁻¹' controllableSetAt (linearStep F ψ) U k 1 :=
        controllableSetAt_linearStep_eq_preimage F ψ U k g
      have hne_g : (interior (controllableSetAt (linearStep F ψ) U k g)).Nonempty := by
        rw [hpre, ← eC.preimage_interior]
        rcases hCk with ⟨z, hz⟩
        exact ⟨eC.symm z, by simpa using hz⟩
      have hsub : controllableSetAt (linearStep F ψ) U k g ⊆
          controllableSet (linearStep F ψ) U g :=
        fun y hy ↦ (mem_controllableSet_iff _ _ _ _).mpr ⟨k, hk, hy⟩
      exact hne_g.mono (interior_mono hsub)

end MaximalSubspaceCriterion

section CurveEndpointAndCompactConvex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Lemma (`main.tex` line 571)**: a continuous curve `c : [0, 1] → G` remaining in a connected
Lie subgroup `S.connectedSubgroup` on `[0, 1)` cannot leave it at the endpoint `t = 1`. -/
theorem curve_endpoint_mem_connectedSubgroup_unit
    (S : LieSubalgebra ℝ (GroupLieAlgebra I G)) {c : ℝ → G}
    (hc : ContinuousOn c (Icc 0 1))
    (hmem : ∀ t ∈ Ico (0 : ℝ) 1, c t ∈ S.connectedSubgroup (I := I)) :
    c 1 ∈ S.connectedSubgroup (I := I) :=
  LieSubalgebra.curve_endpoint_mem_connectedSubgroup S zero_lt_one hc hmem

/-- **Connected-subgroup boundary equivalence (`main.tex` line 581)**: when `U` is convex with
nonempty interior and `F` is merely continuous on `U`, any connected Lie subgroup
`S.connectedSubgroup` contains `F '' U` if and only if it contains `F '' interior U`. For the
literal generated-subgroup statement (`Corollary 3.16`, `main.tex` line 581) when `F` is also `C¹`
on `interior U`, see `subgroupClosure_image_eq_interior`. -/
theorem image_subset_connectedSubgroup_iff_interior
    (S : LieSubalgebra ℝ (GroupLieAlgebra I G)) {F : V → G} {U : Set V}
    (hU_conv : Convex ℝ U) (hU_int : (interior U).Nonempty) (hF_cont : ContinuousOn F U) :
    F '' U ⊆ S.connectedSubgroup (I := I) ↔
      F '' interior U ⊆ S.connectedSubgroup (I := I) := by
  constructor
  · exact Set.Subset.trans (Set.image_mono interior_subset)
  · rintro hinter _ ⟨x, hxU, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hU_int
    let γ : ℝ → V := fun t ↦ (1 - t) • x₀ + t • x
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_sub : Set.MapsTo γ (Icc 0 1) U := fun t ht ↦
      hU_conv (interior_subset hx₀) hxU (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hc_cont : ContinuousOn (F ∘ γ) (Icc 0 1) :=
      hF_cont.comp hγ_cont.continuousOn hγ_sub
    have hc_mem : ∀ t ∈ Ico (0 : ℝ) 1, (F ∘ γ) t ∈ S.connectedSubgroup (I := I) := fun t ht ↦ by
      refine hinter ⟨γ t, ?_, rfl⟩
      exact hU_conv.combo_interior_self_mem_interior hx₀ hxU (sub_pos.mpr ht.2) ht.1
        (sub_add_cancel 1 t)
    have h1 := curve_endpoint_mem_connectedSubgroup_unit I S hc_cont hc_mem
    simpa [γ] using h1

/-- Reachable points under controls in a convex set `U` remain inside the connected Lie subgroup of
`accessibilitySubalgebra I F ψ (interior U)`. -/
theorem reachableSetAt_subset_connectedSubgroup_interior
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (hU_conv : Convex ℝ U) (h0 : (0 : V) ∈ interior U)
    (hF_cont : ContinuousOn F U) (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U))
    (hF0 : F 0 = 1) (k : ℕ) :
    reachableSetAt (linearStep F ψ) U k 1 ⊆
      (accessibilitySubalgebra I F ψ (interior U)).connectedSubgroup (I := I) := by
  let h := accessibilitySubalgebra I F ψ (interior U)
  let Hsub := h.connectedSubgroup (I := I)
  have hinter : F '' interior U ⊆ Hsub :=
    image_subset_connectedSubgroup_accessibilitySubalgebra I F ψ isOpen_interior
      hU_conv.interior.isPreconnected h0 (hF_c1.mdifferentiableOn one_ne_zero) hF0
  have hF_mem : ∀ x ∈ U, F x ∈ Hsub := fun x hx ↦
    (image_subset_connectedSubgroup_iff_interior I h hU_conv ⟨0, h0⟩ hF_cont).mpr
      hinter ⟨x, hx, rfl⟩
  have hψ_mem : ∀ g ∈ Hsub, ψ g ∈ Hsub := by
    have hmap : Hsub.map ψ.toMonoidHom ≤ Hsub := by
      refine LieSubalgebra.map_connectedSubgroup_le_of_monoidHom h h ψ.toMonoidHom hψ ?_
      intro X hX
      have hmap_h := map_accessibilitySubalgebra_eq I F ψ hψ hψ_inv (interior U)
      change X ∈ h at hX
      have hmem : (infAutOfMulEquiv I ψ hψ hψ_inv).toLieHom X ∈
          h.map (infAutOfMulEquiv I ψ hψ hψ_inv).toLieHom :=
        ⟨X, hX, rfl⟩
      rwa [hmap_h] at hmem
    intro g hg
    exact hmap ⟨g, hg, rfl⟩
  rintro _ ⟨u, huU, rfl⟩
  induction k with
  | zero => exact Hsub.one_mem
  | succ k ih =>
    rw [forwardTrajectory_succ, linearStep_apply]
    exact Hsub.mul_mem (hF_mem _ (huU _)) (hψ_mem _ ih)

/-- **Theorem (`\ref{howToApplyToCompact}`, lines 590–596)**: for a convex set `U` (in particular
compact convex) with `0 ∈ interior U`, `F` continuous on `U` and `C¹` on `interior U` with
`F 0 = 1`, and continuous `ψ, ψ⁻¹`, the system is accessible if and only if
`accessibilitySubalgebra I F ψ (interior U) = ⊤`. -/
theorem isAccessible_linearStep_iff_of_compact_convex
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (hU_conv : Convex ℝ U) (h0 : (0 : V) ∈ interior U)
    (hF_cont : ContinuousOn F U) (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U))
    (hF0 : F 0 = 1) :
    IsAccessible (linearStep F ψ) U ↔ accessibilitySubalgebra I F ψ (interior U) = ⊤ := by
  constructor
  · rintro ⟨hfwd, _⟩
    by_contra hne
    have hsub : reachableSet (linearStep F ψ) U 1 ⊆
        (accessibilitySubalgebra I F ψ (interior U)).connectedSubgroup (I := I) :=
      Set.iUnion₂_subset fun k _ ↦
        reachableSetAt_subset_connectedSubgroup_interior I F ψ hψ hψ_inv hU_conv h0
          hF_cont hF_c1 hF0 k
    have hempty := LieSubalgebra.interior_connectedSubgroup_eq_empty (I := I)
      (accessibilitySubalgebra I F ψ (interior U)) hne
    obtain ⟨x, hx⟩ := hfwd 1
    have hxH := interior_mono hsub hx
    rw [hempty] at hxH
    exact hxH
  · intro htop
    have hacc_int : IsAccessible (linearStep F ψ) (interior U) :=
      (isAccessible_linearStep_iff_accessibilitySubalgebra_eq_top I F ψ hψ hψ_inv
        isOpen_interior hU_conv.interior.isPreconnected h0 hF_c1 hF0).mpr htop
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · have hsub : reachableSet (linearStep F ψ) (interior U) g ⊆
          reachableSet (linearStep F ψ) U g := by
        refine Set.iUnion₂_mono fun k _ ↦ ?_
        rintro y ⟨u, hu, rfl⟩
        exact ⟨u, fun i ↦ interior_subset (hu i), rfl⟩
      exact (hacc_int.1 g).mono (interior_mono hsub)
    · have hsub : controllableSet (linearStep F ψ) (interior U) g ⊆
          controllableSet (linearStep F ψ) U g := by
        refine Set.iUnion₂_mono fun k _ ↦ ?_
        rintro y ⟨u, hu, rfl⟩
        exact ⟨u, fun i ↦ interior_subset (hu i), rfl⟩
      exact (hacc_int.2 g).mono (interior_mono hsub)

end CurveEndpointAndCompactConvex

section SubgroupClosureCharacterization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
private lemma mulInvariantVectorField_neg (w : GroupLieAlgebra I G) (g : G) :
    -mulInvariantVectorField w g = mulInvariantVectorField (-w) g := by
  change -(mfderiv I I (g * ·) 1 w) = mfderiv I I (g * ·) 1 (-w)
  rw [map_neg]

omit [FiniteDimensional ℝ E] in
private lemma mfderiv_inv_right_mul {k : G} (v : TangentSpace I k) :
    mfderiv I I (fun h : G ↦ h⁻¹) k v =
      -mulInvariantVectorField (mfderiv I I (fun h : G ↦ h * k⁻¹) k v) k⁻¹ := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let u : GroupLieAlgebra I G := mfderiv I I (fun h : G ↦ h * k⁻¹) k v
  have hv : v = mfderiv I I (fun x : G ↦ x * k) 1 u := by
    have hcomp := mfderiv_comp (I := I) (I' := I) (I'' := I) k
      ((contMDiff_mul_right (n := 1) (a := k)).mdifferentiable one_ne_zero _)
      ((contMDiff_mul_right (n := 1) (a := k⁻¹)).mdifferentiable one_ne_zero _)
    have hid : ((fun x : G ↦ x * k) ∘ (fun h : G ↦ h * k⁻¹)) = id := by ext h; simp
    rw [mul_inv_cancel k, hid, mfderiv_id] at hcomp
    have hv' := DFunLike.congr_fun hcomp v
    simp only [ContinuousLinearMap.id_apply] at hv'
    exact hv'
  have hfun : (fun h : G ↦ h⁻¹) ∘ (fun x : G ↦ x * k) =
      (fun y : G ↦ k⁻¹ * y) ∘ (fun h : G ↦ h⁻¹) := by ext x; simp [mul_inv_rev]
  have h1 := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I) (1 : G)
    ((contMDiff_inv I 1).mdifferentiable one_ne_zero _)
    ((contMDiff_mul_right (n := 1) (a := k)).mdifferentiable one_ne_zero _) (one_mul k) u
  have h2 := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I) (1 : G)
    ((contMDiff_mul_left (n := 1) (a := k⁻¹)).mdifferentiable one_ne_zero _)
    ((contMDiff_inv I 1).mdifferentiable one_ne_zero _) inv_one u
  rw [hfun] at h1
  have h3 := h1.symm.trans h2
  rw [← hv, GroupLieAlgebra.mfderiv_inv_one_apply, map_neg] at h3
  exact h3

private lemma connectedSubgroup_le_of_max_rank
    (S : LieSubalgebra ℝ (GroupLieAlgebra I G)) (N : Subgroup G)
    (hN_le : N ≤ S.connectedSubgroup (I := I))
    {d₀ : ℕ} {f₀ : (Fin d₀ → ℝ) → G} (hf₀_sm : ContMDiff 𝓘(ℝ, Fin d₀ → ℝ) I 1 f₀)
    (hf₀_range : Set.range f₀ ⊆ (N : Set G))
    (hW_eq : LinearMap.range (addHatDeriv I f₀ 0).toLinearMap = S.toSubmodule) :
    S.connectedSubgroup (I := I) ≤ N := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsManifold I 1 G := IsManifold.of_le (I := I) (n := ∞) (m := 1) (by simp)
  by_cases hS_bot : S = ⊥
  · rw [hS_bot, LieSubalgebra.connectedSubgroup_bot]; exact bot_le
  let f₁ : (Fin d₀ → ℝ) → G := fun z ↦ f₀ z * (f₀ 0)⁻¹
  let g₁ : (Fin d₀ → ℝ) → G := fun z ↦ (f₁ z)⁻¹
  have hf₁_0 : f₁ 0 = 1 := mul_inv_cancel (f₀ 0)
  have hg₁_0 : g₁ 0 = 1 := by simp [g₁, hf₁_0]
  have hf₁_sm : ContMDiff 𝓘(ℝ, Fin d₀ → ℝ) I 1 f₁ := hf₀_sm.mul contMDiff_const
  have hg₁_sm : ContMDiff 𝓘(ℝ, Fin d₀ → ℝ) I 1 g₁ :=
    ((contMDiff_inv I ∞).of_le (by simp)).comp hf₁_sm
  have hg₁_range : Set.range g₁ ⊆ (N : Set G) := by
    rintro _ ⟨z, rfl⟩
    exact N.inv_mem (N.mul_mem (hf₀_range ⟨z, rfl⟩) (N.inv_mem (hf₀_range ⟨0, rfl⟩)))
  have hg₁_horiz : TauCeti.IsHorizontalMap 𝓘(ℝ, Fin d₀ → ℝ)
      (TauCeti.mulInvariantDistribution S.toSubmodule) g₁ := by
    rw [TauCeti.isHorizontalMap_iff]
    intro z v
    have hf₁_sub : f₁ '' Set.univ ⊆ S.connectedSubgroup (I := I) := by
      rintro _ ⟨w, _, rfl⟩
      exact hN_le (N.mul_mem (hf₀_range ⟨w, rfl⟩) (N.inv_mem (hf₀_range ⟨0, rfl⟩)))
    let u : GroupLieAlgebra I G :=
      mfderiv I I (fun h : G ↦ h * (f₁ z)⁻¹) (f₁ z) (mfderiv 𝓘(ℝ, Fin d₀ → ℝ) I f₁ z v)
    have huS : u ∈ S := by
      have hder := rightDeriv_mem_of_image_subset_connectedSubgroup I S isOpen_univ
        (hf₁_sm.mdifferentiable one_ne_zero).mdifferentiableOn hf₁_sub (Set.mem_univ z)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)
      rwa [addHatDeriv_apply] at hder
    change mfderiv 𝓘(ℝ, Fin d₀ → ℝ) I ((fun h : G ↦ h⁻¹) ∘ f₁) z v ∈
      TauCeti.mulInvariantDistribution S.toSubmodule (f₁ z)⁻¹
    rw [mfderiv_comp_apply z ((contMDiff_inv I ∞).mdifferentiable (by simp) _)
      (hf₁_sm.mdifferentiable one_ne_zero z) v, mfderiv_inv_right_mul]
    change -mulInvariantVectorField u (f₁ z)⁻¹ ∈ _
    rw [mulInvariantVectorField_neg]
    exact TauCeti.mulInvariantVectorField_mem_mulInvariantDistribution (S.neg_mem huS) _
  obtain ⟨Φ, W_E, hΦ_open, h1Φ, _, hΦ_sm, hΦ_flat, _⟩ :=
    (TauCeti.isInvolutiveDistribution_mulInvariantDistribution (I := I)
      fun _ hv _ hw ↦ S.lie_mem hv hw).exists_flatChart_extend (m := 1) (n := ∞) le_rfl (by simp)
      (TauCeti.isContMDiffDistribution_mulInvariantDistribution (m := 1) (n := ∞) (by simp))
      (BoundarylessManifold.isInteriorPoint (I := I) (x := (1 : G)))
  obtain ⟨T, hT⟩ := W_E.exists_isCompl
  let p : E →L[ℝ] W_E := (W_E.projectionOnto T hT).toContinuousLinearMap
  have hev_g₁ : ∀ᶠ y in 𝓝 (0 : Fin d₀ → ℝ), g₁ y ∈ Φ.source ∧ Φ (g₁ y) - Φ 1 ∈ W_E := by
    have hsub := hg₁_horiz.eventually_sub_mem
      (hg₁_sm.mdifferentiable one_ne_zero).mdifferentiableOn isOpen_univ
      (hΦ_sm.mdifferentiableOn one_ne_zero) hΦ_open W_E.isClosed_of_finiteDimensional
      (fun z hz ↦ by rw [Submodule.map_mvfderiv_eq_map_mfderiv]; exact (hΦ_flat z hz).le)
      (Set.mem_univ (0 : Fin d₀ → ℝ)) (by rwa [hg₁_0])
    rw [hg₁_0] at hsub
    have hsrc : ∀ᶠ y in 𝓝 (0 : Fin d₀ → ℝ), g₁ y ∈ Φ.source :=
      hg₁_sm.continuous.continuousAt.tendsto (by rw [hg₁_0]; exact hΦ_open.mem_nhds h1Φ)
    exact hsrc.and hsub
  obtain ⟨U₁, hU₁_sub, hU₁_open, h0U₁⟩ := mem_nhds_iff.mp hev_g₁
  let ψ : (Fin d₀ → ℝ) → W_E := fun y ↦ p (Φ (g₁ y) - Φ 1)
  have hψ0 : ψ 0 = 0 := by simp [ψ, hg₁_0]
  have hΦg₁_sm : ContMDiffOn 𝓘(ℝ, Fin d₀ → ℝ) 𝓘(ℝ, E) 1 (Φ ∘ g₁) U₁ :=
    hΦ_sm.comp hg₁_sm.contMDiffOn fun y hy ↦ (hU₁_sub hy).1
  have hψ_sm : ContMDiffOn 𝓘(ℝ, Fin d₀ → ℝ) 𝓘(ℝ, W_E) 1 ψ U₁ :=
    (p.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn hΦg₁_sm
  have hψ_reg : TauCeti.IsRegularPoint 𝓘(ℝ, Fin d₀ → ℝ) 𝓘(ℝ, W_E) ψ 0 := by
    rw [TauCeti.isRegularPoint_iff]
    intro w
    let w' : W_E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (ψ 0) w
    let wE : E := (w' : E)
    have hw_E : wE ∈ W_E := w'.2
    have hflat1 :
        (TauCeti.mulInvariantDistribution S.toSubmodule 1).map
          (mvfderiv I Φ 1).toLinearMap = W_E := by
      rw [Submodule.map_mvfderiv_eq_map_mfderiv]
      exact hΦ_flat 1 h1Φ
    rw [← hflat1, Submodule.mem_map] at hw_E
    obtain ⟨X₁, hX₁S, hΦX⟩ := hw_E
    let X : GroupLieAlgebra I G := X₁
    have hXS : X ∈ S := by
      change X₁ ∈ S.toSubmodule
      simpa [TauCeti.mulInvariantDistribution_one] using hX₁S
    have hnegX : -X ∈ LinearMap.range (addHatDeriv I f₀ 0).toLinearMap := by
      rw [hW_eq]; exact S.neg_mem hXS
    obtain ⟨v, hv⟩ := hnegX
    let v' : TangentSpace 𝓘(ℝ, Fin d₀ → ℝ) (0 : Fin d₀ → ℝ) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin d₀ → ℝ)).symm v
    refine ⟨v', ?_⟩
    have hf₁_der : mfderiv 𝓘(ℝ, Fin d₀ → ℝ) I f₁ 0 v' = -X := by
      have h1 := DFunLike.congr_fun (addHatDeriv_zero_eq_mfderiv I hf₁_0) v
      have h2 := DFunLike.congr_fun
        (addHatDeriv_mul_right I (hf₀_sm.mdifferentiable one_ne_zero 0) (f₀ 0)⁻¹) v
      exact h1.symm.trans (h2.trans hv)
    have hg₁_der : mfderiv 𝓘(ℝ, Fin d₀ → ℝ) I g₁ 0 v' = X := by
      change mfderiv 𝓘(ℝ, Fin d₀ → ℝ) I ((fun h : G ↦ h⁻¹) ∘ f₁) 0 v' = X
      rw [mfderiv_comp_apply_of_eq 0 ((contMDiff_inv I ∞).mdifferentiable (by simp) 1)
        (hf₁_sm.mdifferentiable one_ne_zero 0) hf₁_0 v', hf₁_der,
        GroupLieAlgebra.mfderiv_inv_one_apply, neg_neg]
    have hΦg₁_der : mfderiv 𝓘(ℝ, Fin d₀ → ℝ) 𝓘(ℝ, E) (Φ ∘ g₁) 0 v' = wE := by
      rw [mfderiv_comp_apply_of_eq 0
        ((hΦ_sm.contMDiffAt (hΦ_open.mem_nhds h1Φ)).mdifferentiableAt one_ne_zero)
        (hg₁_sm.mdifferentiable one_ne_zero 0) hg₁_0 v', hg₁_der]
      change (mfderiv I 𝓘(ℝ, E) Φ 1 X₁ : E) = wE
      rw [← mvfderiv_apply_eq_mfderiv_apply]
      exact hΦX
    let L : E → W_E := fun e ↦ p (e - Φ 1)
    have hL_has : HasFDerivAt L p (Φ 1) := by
      have hsub : HasFDerivAt (fun e : E ↦ e - Φ 1) (ContinuousLinearMap.id ℝ E) (Φ 1) :=
        (hasFDerivAt_id (𝕜 := ℝ) (Φ 1)).sub_const (Φ 1)
      simpa [L, Function.comp_def, ContinuousLinearMap.comp_id] using
        p.hasFDerivAt.comp (Φ 1) hsub
    change mfderiv 𝓘(ℝ, Fin d₀ → ℝ) 𝓘(ℝ, W_E) (L ∘ (Φ ∘ g₁)) 0 v' = w
    rw [mfderiv_comp_apply_of_eq 0 hL_has.differentiableAt.mdifferentiableAt
      ((hΦg₁_sm.contMDiffAt (hU₁_open.mem_nhds h0U₁)).mdifferentiableAt one_ne_zero)
      (by simp [hg₁_0]) v', hL_has.hasMFDerivAt.mfderiv, hΦg₁_der]
    exact (Submodule.projectionOnto_apply_left hT w').trans rfl
  obtain ⟨t_W, ht_W_open, h0_tW, s_W, hs_W_0, hs_W_sm, hsect⟩ :=
    hψ_reg.exists_contMDiffOn_section hψ_sm hU₁_open h0U₁ le_rfl
  rw [hψ0] at h0_tW hs_W_0
  let t_W' : Set W_E := t_W ∩ s_W ⁻¹' U₁
  have ht_W'_open : IsOpen t_W' := hs_W_sm.continuousOn.isOpen_inter_preimage ht_W_open hU₁_open
  have h0_tW' : (0 : W_E) ∈ t_W' := ⟨h0_tW, by simpa [hs_W_0] using h0U₁⟩
  rw [LieSubalgebra.connectedSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨X, hXS, rfl⟩
  let γ : ℝ → G := fun t ↦ mulInvariantExp (I := I) (t • X)
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := contMDiff_mulInvariantExp_smul (I := I) X
  have hγ_0 : γ 0 = 1 := by simp [γ, mulInvariantExp_zero]
  have hγ_horiz : TauCeti.IsHorizontalMap 𝓘(ℝ, ℝ)
      (TauCeti.mulInvariantDistribution S.toSubmodule) γ := by
    rw [TauCeti.isHorizontalMap_iff]
    intro t v
    let vR : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) t v
    have hev := DFunLike.congr_fun
      (hasMFDerivAt_mulInvariantExp_smul (I := I) (G := G) X t).mfderiv v
    change mfderiv 𝓘(ℝ, ℝ) I γ t v = vR • mulInvariantVectorField X (γ t) at hev
    rw [hev]
    exact Submodule.smul_mem _ _
      (TauCeti.mulInvariantVectorField_mem_mulInvariantDistribution hXS _)
  have hev_γ : ∀ᶠ t in 𝓝 (0 : ℝ),
      γ t ∈ Φ.source ∧ Φ (γ t) - Φ 1 ∈ W_E ∧ p (Φ (γ t) - Φ 1) ∈ t_W' := by
    have hsub := hγ_horiz.eventually_sub_mem
      (hγ_sm.mdifferentiable (by simp)).mdifferentiableOn isOpen_univ
      (hΦ_sm.mdifferentiableOn one_ne_zero) hΦ_open W_E.isClosed_of_finiteDimensional
      (fun z hz ↦ by rw [Submodule.map_mvfderiv_eq_map_mfderiv]; exact (hΦ_flat z hz).le)
      (Set.mem_univ (0 : ℝ)) (by rwa [hγ_0])
    rw [hγ_0] at hsub
    have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Φ.source :=
      hγ_sm.continuous.continuousAt (by rw [hγ_0]; exact hΦ_open.mem_nhds h1Φ)
    have hΦc : ContinuousAt (Φ ∘ γ) 0 :=
      (hΦ_sm.continuousOn.continuousAt (hΦ_open.mem_nhds (by rwa [hγ_0]))).comp
        hγ_sm.continuous.continuousAt
    have htW : ∀ᶠ t in 𝓝 (0 : ℝ), p (Φ (γ t) - Φ 1) ∈ t_W' :=
      (p.continuous.continuousAt.comp (hΦc.sub continuousAt_const))
        (by simpa [hγ_0] using ht_W'_open.mem_nhds h0_tW')
    exact hsrc.and (hsub.and htW)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev_γ
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 : ℝ) δ⁻¹)
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hm.le)
  have ht_ball : ((m : ℝ)⁻¹ : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    exact inv_lt_of_inv_lt₀ hδ_pos (lt_of_le_of_lt (le_max_right _ _) hm)
  obtain ⟨hm_src, hm_W, hm_tW⟩ := hδ_ball ht_ball
  let t : ℝ := (m : ℝ)⁻¹
  let w : W_E := p (Φ (γ t) - Φ 1)
  let y : Fin d₀ → ℝ := s_W w
  have hp_eq : p (Φ (g₁ y) - Φ 1) = p (Φ (γ t) - Φ 1) := hsect w hm_tW.1
  have hΦ_diff_eq : Φ (g₁ y) - Φ 1 = Φ (γ t) - Φ 1 := by
    have h1 : (p (Φ (g₁ y) - Φ 1) : E) = Φ (g₁ y) - Φ 1 :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_left hT ⟨_, (hU₁_sub hm_tW.2).2⟩)
    have h2 : (p (Φ (γ t) - Φ 1) : E) = Φ (γ t) - Φ 1 :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_left hT ⟨_, hm_W⟩)
    rw [← h1, ← h2, hp_eq]
  have hγt_eq : γ t = g₁ y := Φ.injOn hm_src (hU₁_sub hm_tW.2).1 (sub_left_inj.mp hΦ_diff_eq).symm
  have hpow : mulInvariantExp (I := I) X = (γ t) ^ m := by
    have hns : (m : ℕ) • (t • X) = X := by
      rw [← Nat.cast_smul_eq_nsmul ℝ m (t • X), smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
    calc mulInvariantExp (I := I) X = mulInvariantExp (I := I) ((m : ℕ) • (t • X)) := by rw [hns]
      _ = (γ t) ^ m := mulInvariantExp_nsmul (I := I) (t • X) m
  rw [hpow]
  exact N.pow_mem (hγt_eq ▸ hg₁_range ⟨y, rfl⟩) m

/-- **Minimal-subgroup identification (`main.tex` lines 409–411)**: for an open connected
neighborhood `U` of `0` with `F` `C¹` on `U` and `F 0 = 1`, the subgroup generated by `F '' U`
coincides with the connected Lie subgroup generated by the Lie subalgebra spanned by
`{addHatDeriv I F x y | x ∈ U, y ∈ V}`. -/
theorem subgroupClosure_image_eq_connectedSubgroup
    {F : V → G} {U : Set V}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : V) ∈ U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F U) (hF0 : F 0 = 1) :
    Subgroup.closure (F '' U) =
      (LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G)
        { Z | ∃ x ∈ U, ∃ y : V, addHatDeriv I F x y = Z }).connectedSubgroup (I := I) := by
  let N : Subgroup G := Subgroup.closure (F '' U)
  let S : LieSubalgebra ℝ (GroupLieAlgebra I G) :=
    LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G)
      { Z | ∃ x ∈ U, ∃ y : V, addHatDeriv I F x y = Z }
  have hN_le : N ≤ S.connectedSubgroup (I := I) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, hxU, rfl⟩
    refine LieSubalgebra.mapsTo_connectedSubgroup_of_rightHorizontal S hUo hUc
      (hF_c1.mdifferentiableOn one_ne_zero) (fun z hzU v ↦ ?_) h0
      (by rw [hF0]; exact Subgroup.one_mem _) x hxU
    let vV : V := NormedSpace.fromTangentSpace (𝕜 := ℝ) z v
    change mfderiv I I (· * (F z)⁻¹) (F z) (mfderiv 𝓘(ℝ, V) I F z vV) ∈ S
    rw [← addHatDeriv_apply]
    exact LieSubalgebra.subset_lieSpan ⟨z, hzU, vV, rfl⟩
  obtain ⟨_, d₀, f₀, hf₀_sm, hf₀_range, _, _, _, hlie, _, hF_W⟩ :=
    W_max_of_family I F (MulEquiv.refl G) continuous_id continuous_id hUo hF_c1
      (fun _ ↦ (N : Set G)) N.one_mem
      (fun _ _ ⟨y, hy, hyEq⟩ ↦ by simp only [MulEquiv.refl_apply] at hyEq; subst hyEq; exact hy)
      (fun _ _ _ _ hx hy ↦ by simpa using N.mul_mem hx hy)
      (fun x hx ↦ Subgroup.subset_closure ⟨x, hx, rfl⟩)
  let W : Submodule ℝ (GroupLieAlgebra I G) := LinearMap.range (addHatDeriv I f₀ 0).toLinearMap
  let W_sub : LieSubalgebra ℝ (GroupLieAlgebra I G) :=
    { W with
      lie_mem' := fun hx hy ↦ hlie _ hx _ hy }
  have hS_le_W : S ≤ W_sub := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨x, hxU, y, rfl⟩
    exact hF_W x hxU y
  have hW_le_S : W ≤ S.toSubmodule := by
    rintro _ ⟨v, rfl⟩
    exact rightDeriv_mem_of_image_subset_connectedSubgroup I S isOpen_univ
      (hf₀_sm.mdifferentiable one_ne_zero).mdifferentiableOn
      (fun _ ⟨y, _, hy⟩ ↦ hy ▸ hN_le (hf₀_range ⟨y, rfl⟩)) (Set.mem_univ 0) v
  have hW_eq : W = S.toSubmodule := le_antisymm hW_le_S fun X hX ↦ hS_le_W hX
  exact le_antisymm hN_le (connectedSubgroup_le_of_max_rank I S N hN_le hf₀_sm hf₀_range hW_eq)

/-- **Corollary 3.16 (`main.tex` line 581)**: when `U` is convex with nonempty interior, `F` is
continuous on `U`, and `F` is `C¹` on `interior U`, the subgroup generated by `F '' U` coincides
with the subgroup generated by `F '' interior U`. -/
theorem subgroupClosure_image_eq_interior
    {F : V → G} {U : Set V}
    (hU_conv : Convex ℝ U) (hU_int : (interior U).Nonempty)
    (hF_cont : ContinuousOn F U) (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U)) :
    Subgroup.closure (F '' U) = Subgroup.closure (F '' interior U) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  apply le_antisymm _ (Subgroup.closure_mono (Set.image_mono interior_subset))
  obtain ⟨x₀, hx₀⟩ := hU_int
  let a₀ : G := F x₀
  let U₀ : Set V := (· + x₀) ⁻¹' interior U
  have hU₀_open : IsOpen U₀ := isOpen_interior.preimage (continuous_id.add continuous_const)
  have hU₀_conn : IsPreconnected U₀ :=
    (Homeomorph.addRight x₀).isPreconnected_preimage.mpr hU_conv.interior.isPreconnected
  have h0U₀ : (0 : V) ∈ U₀ := by simpa [U₀] using hx₀
  let F₀ : V → G := fun y ↦ a₀⁻¹ * F (x₀ + y)
  have hF₀_0 : F₀ 0 = 1 := by simp [F₀, a₀]
  have hF₀_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F₀ U₀ := by
    let tr : V → V := fun y ↦ x₀ + y
    have htr_sm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) 1 tr :=
      (contDiff_const.add contDiff_id).contMDiff
    have htr_maps : Set.MapsTo tr U₀ (interior U) := fun y hy ↦ by
      simpa [tr, U₀, add_comm] using hy
    exact contMDiffOn_const.mul (hF_c1.comp htr_sm.contMDiffOn htr_maps)
  let S₀ : LieSubalgebra ℝ (GroupLieAlgebra I G) :=
    LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G)
      { Z | ∃ y ∈ U₀, ∃ w : V, addHatDeriv I F₀ y w = Z }
  have hclos_eq : Subgroup.closure (F₀ '' U₀) = S₀.connectedSubgroup (I := I) :=
    subgroupClosure_image_eq_connectedSubgroup I hU₀_open hU₀_conn h0U₀ hF₀_c1 hF₀_0
  let Hsub : Subgroup G := Subgroup.closure (F '' interior U)
  have ha₀_mem : a₀ ∈ Hsub := Subgroup.subset_closure ⟨x₀, hx₀, rfl⟩
  have hS₀_le : S₀.connectedSubgroup (I := I) ≤ Hsub := by
    rw [← hclos_eq, Subgroup.closure_le]
    rintro _ ⟨y, hyU₀, rfl⟩
    have hy_int : x₀ + y ∈ interior U := by simpa [U₀, add_comm] using hyU₀
    exact Hsub.mul_mem (Hsub.inv_mem ha₀_mem) (Subgroup.subset_closure ⟨x₀ + y, hy_int, rfl⟩)
  rw [Subgroup.closure_le]
  rintro _ ⟨x, hxU, rfl⟩
  let γ : ℝ → V := fun t ↦ (1 - t) • x₀ + t • x
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_sub : Set.MapsTo γ (Icc 0 1) U := fun t ht ↦
    hU_conv (interior_subset hx₀) hxU (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let c : ℝ → G := fun t ↦ a₀⁻¹ * F (γ t)
  have hc_cont : ContinuousOn c (Icc 0 1) :=
    continuousOn_const.mul (hF_cont.comp hγ_cont.continuousOn hγ_sub)
  have hc_mem : ∀ t ∈ Ico (0 : ℝ) 1, c t ∈ S₀.connectedSubgroup (I := I) := fun t ht ↦ by
    have hγt_int : γ t ∈ interior U :=
      hU_conv.combo_interior_self_mem_interior hx₀ hxU (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hsub_mem : γ t - x₀ ∈ U₀ := by simpa [U₀] using hγt_int
    have hct : c t = F₀ (γ t - x₀) := by simp [c, F₀, add_sub_cancel]
    rw [hct, ← hclos_eq]
    exact Subgroup.subset_closure ⟨γ t - x₀, hsub_mem, rfl⟩
  have h1 : c 1 ∈ S₀.connectedSubgroup (I := I) :=
    curve_endpoint_mem_connectedSubgroup_unit I S₀ hc_cont hc_mem
  have h1' : a₀⁻¹ * F x ∈ Hsub := by
    have hc1 : c 1 = a₀⁻¹ * F x := by simp [c, γ]
    exact hS₀_le (hc1 ▸ h1)
  simpa [mul_assoc] using Hsub.mul_mem ha₀_mem h1'

/-- **Equivalence with `h₂` (`main.tex` lines 409–411)**: unconditional identification of
`accessibilitySubalgebra I F ψ U` as the smallest `bpsi`-invariant Lie subalgebra containing the
Lie algebra of the subgroup generated by `F '' U`. -/
theorem accessibilitySubalgebra_eq_smallestInvariant_of_subgroupClosure
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) {U : Set V}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (h0 : (0 : V) ∈ U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F U) (hF0 : F 0 = 1) :
    accessibilitySubalgebra I F ψ U =
      sInf { K : LieSubalgebra ℝ (GroupLieAlgebra I G) |
        LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G)
          { Z | ∃ x ∈ U, ∃ y : V, addHatDeriv I F x y = Z } ≤ K ∧
        K.map (infAutOfMulEquiv I ψ hψ hψ_inv).toLieHom ≤ K } := by
  let S : LieSubalgebra ℝ (GroupLieAlgebra I G) :=
    LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G)
      { Z | ∃ x ∈ U, ∃ y : V, addHatDeriv I F x y = Z }
  have heq := subgroupClosure_image_eq_connectedSubgroup I hUo hUc h0 hF_c1 hF0
  refine accessibilitySubalgebra_eq_smallestInvariant_of_minimal_subgroup I F ψ hψ hψ_inv
    hUo hUc h0 (hF_c1.mdifferentiableOn one_ne_zero) hF0 S
    (heq ▸ Subgroup.subset_closure) (fun K hK ↦ ?_)
  rw [← heq, Subgroup.closure_le]
  exact hK

end SubgroupClosureCharacterization

end Papers.arxiv_2406_16237
