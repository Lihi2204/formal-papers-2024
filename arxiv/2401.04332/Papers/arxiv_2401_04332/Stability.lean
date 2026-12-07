module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxing He, Bingzhe Hou, Tieru Wu, Yue Xin,
   "Mix-GENEO: A Flexible Filtration for Multiparameter Persistent Homology Detects Digital
   Images", arXiv:2401.04332 (v3), https://arxiv.org/abs/2401.04332v3. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.AlgebraicTopology.PersistentHomology.Landscape
public import Papers.arxiv_2401_04332.Defs
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
/-!
# Stability of Multi-GENEO, Multi-DGENEO, and Mix-GENEO Persistence Modules

Stability bounds for multiparameter sublevel persistent homology modules and $\infty$-persistence
landscapes of `MultiGENEO`, `MultiDGENEO`, and `MixGENEO` filtrations from Jiaxing He, Bingzhe
Hou, Tieru Wu, and Yue Xin, *Mix-GENEO: A Flexible Filtration for Multiparameter Persistent
Homology Detects Digital Images* (`arXiv:2401.04332v3`), proved under standard Lean axioms.

## Main declarations
- `MultiGENEO.persistenceModule`, `MultiDGENEO.persistenceModule`, `MixGENEO.persistenceModule`.
- `MultiGENEO.diagInterleavingDist_persistenceModule_act`, `LinearGENEO.eval_sub_act_eq`,
  `MixGENEO.diagInterleavingDist_persistenceModule_le_orbitInfDist`.
- `multiGENEO_stability_chain`, `multiDGENEO_stability_chain`, `mixGENEO_stability_chain`,
  `multiGENEO_real_stability_chain`, `multiDGENEO_real_stability_chain`,
  `mixGENEO_real_stability_chain`, `mixGENEO_tentBump_strict_orbit_improvement`,
  `const_stability_tight`.

## Source correspondence
- `sn-article_Mix.tex` (`arXiv:2401.04332v3`), Section 3.1
  ("Stability for Multi-GENEO", lines 392–470): Theorem 3 (, lines 395–434),
  Lemma 4 (, lines 436–457), and Corollary 5 (, lines 459–469).

## Formalization Notes
None in this module. -/
public section
namespace Papers.arxiv_2401_04332
open scoped NNReal ENNReal
open CategoryTheory PaperLib PaperLib.CategoryTheory
universe u
section PersistenceModules
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.group →* Q.group}
/-- Multiparameter sublevel persistent homology module `V(F(φ))` of a `MultiGENEO` `F` at `φ`. -/
noncomputable def MultiGENEO.persistenceModule (K : Type u) [Ring K] (m : ℕ)
    (F : MultiGENEO n P Q T) (φ : P) : Preorder.Diagram (Fin n → ℝ) (ModuleCat.{u} K) :=
  sublevelPersistenceModule K m (F.eval φ)
lemma MultiGENEO.persistenceModule_def (K : Type u) [Ring K] (m : ℕ) (F : MultiGENEO n P Q T)
    (φ : P) : F.persistenceModule K m φ = sublevelPersistenceModule K m (F.eval φ) := by rfl
/-- Multiparameter sublevel persistent homology module `V(L(φ))` of a `MultiDGENEO` `L` at `φ`. -/
noncomputable def MultiDGENEO.persistenceModule (K : Type u) [Ring K] (m : ℕ)
    (L : MultiDGENEO n P Q T) (φ : P) : Preorder.Diagram (Fin n → ℝ) (ModuleCat.{u} K) :=
  sublevelPersistenceModule K m (L.eval φ)
lemma MultiDGENEO.persistenceModule_def (K : Type u) [Ring K] (m : ℕ) (L : MultiDGENEO n P Q T)
    (φ : P) : L.persistenceModule K m φ = sublevelPersistenceModule K m (L.eval φ) := by rfl
/-- Multiparameter sublevel persistent homology module `V(M(φ))` of a `MixGENEO` `M` at `φ`. -/
noncomputable def MixGENEO.persistenceModule (K : Type u) [Ring K] (m : ℕ)
    (M : MixGENEO n P Q T) (φ : P) : Preorder.Diagram (Fin n → ℝ) (ModuleCat.{u} K) :=
  sublevelPersistenceModule K m (M.eval φ)
lemma MixGENEO.persistenceModule_def (K : Type u) [Ring K] (m : ℕ) (M : MixGENEO n P Q T)
    (φ : P) : M.persistenceModule K m φ = sublevelPersistenceModule K m (M.eval φ) := by rfl
@[simp, grind =] lemma MultiGENEO.toMixGENEO_persistenceModule {K : Type u} [Ring K] {m : ℕ}
    (F : MultiGENEO n P Q T) (φ : P) : F.toMixGENEO.persistenceModule K m φ =
      F.persistenceModule K m φ := by
  rw [MixGENEO.persistenceModule_def, MultiGENEO.persistenceModule_def, toMixGENEO_eval]
@[simp, grind =] lemma MultiDGENEO.toMixGENEO_persistenceModule {K : Type u} [Ring K] {m : ℕ}
    (L : MultiDGENEO n P Q T) (φ : P) : L.toMixGENEO.persistenceModule K m φ =
      L.persistenceModule K m φ := by
  rw [MixGENEO.persistenceModule_def, MultiDGENEO.persistenceModule_def, toMixGENEO_eval]
/-- Equivariance `F(φ ∘ g)(y) = F(φ)(T(g)(y))` of the filtration map of a `MultiGENEO`. -/
theorem MultiGENEO.eval_act (F : MultiGENEO n P Q T) (φ : P) (g : P.group) :
    F.eval (P.act φ g) = fun y ↦ F.eval φ ((T g).1 y) := by ext y i; simp [GENEO.map_act]
/-- Equivariance `L(φ ∘ g)(y) = L(φ)(T(g)(y))` of the filtration map of a `MultiDGENEO`. -/
theorem MultiDGENEO.eval_act (L : MultiDGENEO n P Q T) (φ : P) (g : P.group) :
    L.eval (P.act φ g) = fun y ↦ L.eval φ ((T g).1 y) := by ext y i; simp [GENEO.map_act]
/-- Equivariance `M(φ ∘ g)(y) = M(φ)(T(g)(y))` of the filtration map of a `MixGENEO`. -/
theorem MixGENEO.eval_act (M : MixGENEO n P Q T) (φ : P) (g : P.group) :
    M.eval (P.act φ g) = fun y ↦ M.eval φ ((T g).1 y) := by
  ext y i; simp only [MixGENEO.eval_apply]; cases M i <;> simp [GENEO.map_act]
/-- Linear-GENEO specialization: `F(φ₁)(y)_i - F(φ₂ ∘ g)(y)_i = F_lin^i(φ₁ - φ₂ ∘ g)(y)`. -/
theorem LinearGENEO.eval_sub_act_eq {P : LinearPerceptionPair X} {Q : LinearPerceptionPair Y}
    {T : P.group →* Q.group} (F_lin : Fin n → LinearGENEO P Q T) (φ₁ φ₂ : P.submodule)
    (g : P.group) (y : Y) (i : Fin n) : MultiGENEO.eval (fun j ↦ (F_lin j).toGENEO) φ₁ y i -
      MultiGENEO.eval (fun j ↦ (F_lin j).toGENEO) (P.toPerceptionPair.act φ₂ g) y i =
      ((F_lin i).toLinearMap (φ₁ - P.toPerceptionPair.act φ₂ g) : BoundedFun Y) y := by
  rw [MultiGENEO.eval_apply, MultiGENEO.eval_apply, LinearGENEO.coe_toGENEO_apply,
    LinearGENEO.coe_toGENEO_apply, Subtype.coe_eta, Subtype.coe_eta, map_sub,
    Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply]
/-- Pointwise coordinate non-expansiveness for a `MultiGENEO` against `φ₂ ∘ g`. -/
theorem MultiGENEO.abs_eval_sub_act_le (F : MultiGENEO n P Q T) (φ₁ φ₂ : P) (g : P.group)
    (y : Y) (i : Fin n) : |F.eval φ₁ y i - F.eval (P.act φ₂ g) y i| ≤
      ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖ := by
  simpa [Subtype.dist_eq, dist_eq_norm] using (F i).abs_sub_apply_le φ₁ (P.act φ₂ g) y
private theorem abs_evalBoundedFun_sub_le_add (L : DGENEO P Q T) (φ₁ φ₂ : P) (y : Y) :
    |L.evalBoundedFun φ₁ y - L.evalBoundedFun φ₂ y| ≤
      |(L.fst φ₁ : BoundedFun Y) y - (L.fst φ₂ : BoundedFun Y) y| +
        |(L.snd φ₁ : BoundedFun Y) y - (L.snd φ₂ : BoundedFun Y) y| := by
  simp only [DGENEO.evalBoundedFun_apply]; exact abs_le.mpr ⟨by grind, by grind⟩
/-- Pointwise coordinate `2`-Lipschitz bound for a `MixGENEO` against `φ₂ ∘ g`. -/
theorem MixGENEO.abs_eval_sub_act_le (M : MixGENEO n P Q T) (φ₁ φ₂ : P) (g : P.group) (y : Y)
    (i : Fin n) : |M.eval φ₁ y i - M.eval (P.act φ₂ g) y i| ≤
      2 * ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖ := by
  rw [MixGENEO.eval_apply, MixGENEO.eval_apply, ← dist_eq_norm, ← Subtype.dist_eq]
  rcases M i with F | L <;>
    simp only [MixCoord.evalBoundedFun_geneo, MixCoord.evalBoundedFun_dgeneo]
  · linarith [F.abs_sub_apply_le φ₁ (P.act φ₂ g) y, dist_nonneg (x := φ₁) (y := P.act φ₂ g)]
  · linarith [abs_evalBoundedFun_sub_le_add L φ₁ (P.act φ₂ g) y,
      L.fst.abs_sub_apply_le φ₁ (P.act φ₂ g) y, L.snd.abs_sub_apply_le φ₁ (P.act φ₂ g) y]
/-- Pointwise coordinate `2`-Lipschitz bound for a `MultiDGENEO` against `φ₂ ∘ g`. -/
theorem MultiDGENEO.abs_eval_sub_act_le (L : MultiDGENEO n P Q T) (φ₁ φ₂ : P) (g : P.group)
    (y : Y) (i : Fin n) : |L.eval φ₁ y i - L.eval (P.act φ₂ g) y i| ≤
      2 * ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖ := by
  simpa only [MultiDGENEO.toMixGENEO_eval] using L.toMixGENEO.abs_eval_sub_act_le φ₁ φ₂ g y i

section RingHomology
variable (K : Type u) [Ring K] (m : ℕ)
/-- Orbit-invariance step for `MultiGENEO`: replacing `φ₂` by `φ₂ ∘ g` preserves `d_I`. -/
theorem MultiGENEO.diagInterleavingDist_persistenceModule_act (F : MultiGENEO n P Q T) (φ₁ φ₂ : P)
    (g : P.group) : diagInterleavingDist (F.persistenceModule K m φ₁)
      (F.persistenceModule K m φ₂) = diagInterleavingDist (F.persistenceModule K m φ₁)
        (F.persistenceModule K m (P.act φ₂ g)) := by
  simp only [MultiGENEO.persistenceModule_def, F.eval_act φ₂ g,
    diagInterleavingDist_sublevelPersistenceModule_comp_homeomorph K m (F.eval φ₁) _ (T g).1]
/-- Orbit-invariance step for `MixGENEO`: replacing `φ₂` by `φ₂ ∘ g` preserves `d_I`. -/
theorem MixGENEO.diagInterleavingDist_persistenceModule_act (M : MixGENEO n P Q T) (φ₁ φ₂ : P)
    (g : P.group) : diagInterleavingDist (M.persistenceModule K m φ₁)
      (M.persistenceModule K m φ₂) = diagInterleavingDist (M.persistenceModule K m φ₁)
        (M.persistenceModule K m (P.act φ₂ g)) := by
  simp only [MixGENEO.persistenceModule_def, M.eval_act φ₂ g,
    diagInterleavingDist_sublevelPersistenceModule_comp_homeomorph K m (M.eval φ₁) _ (T g).1]
/-- Orbit-invariance step for `MultiDGENEO`: replacing `φ₂` by `φ₂ ∘ g` preserves `d_I`. -/
theorem MultiDGENEO.diagInterleavingDist_persistenceModule_act (L : MultiDGENEO n P Q T)
    (φ₁ φ₂ : P) (g : P.group) : diagInterleavingDist (L.persistenceModule K m φ₁)
      (L.persistenceModule K m φ₂) = diagInterleavingDist (L.persistenceModule K m φ₁)
        (L.persistenceModule K m (P.act φ₂ g)) := by
  simpa only [L.toMixGENEO_persistenceModule] using
    L.toMixGENEO.diagInterleavingDist_persistenceModule_act K m φ₁ φ₂ g
/-- Single-operator `MultiGENEO` diagonal interleaving bound against `g ∈ G`. -/
theorem MultiGENEO.diagInterleavingDist_persistenceModule_le_act (F : MultiGENEO n P Q T)
    (φ₁ φ₂ : P) (g : P.group) :
    diagInterleavingDist (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂) ≤
      ENNReal.ofReal ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖ := by
  rw [F.diagInterleavingDist_persistenceModule_act K m φ₁ φ₂ g, MultiGENEO.persistenceModule_def,
    MultiGENEO.persistenceModule_def, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  exact AlgebraicTopology.diagInterleavingDist_sublevelPersistentHomology_le _ _ m fun y i ↦ by
    simpa only [coe_nnNorm] using F.abs_eval_sub_act_le φ₁ φ₂ g y i
/-- Single-operator `MultiGENEO` orbit-infimum stability `d_I ≤ orbitInfDist φ₁ φ₂`. -/
theorem MultiGENEO.diagInterleavingDist_persistenceModule_le_orbitInfDist (F : MultiGENEO n P Q T)
    (φ₁ φ₂ : P) : diagInterleavingDist (F.persistenceModule K m φ₁)
      (F.persistenceModule K m φ₂) ≤ P.orbitInfDist φ₁ φ₂ :=
  PerceptionPair.orbitInfDist_def P φ₁ φ₂ ▸
    le_iInf (F.diagInterleavingDist_persistenceModule_le_act K m φ₁ φ₂)
/-- Single-operator `MixGENEO` diagonal interleaving bound against `g ∈ G`. -/
theorem MixGENEO.diagInterleavingDist_persistenceModule_le_act (M : MixGENEO n P Q T) (φ₁ φ₂ : P)
    (g : P.group) :
    diagInterleavingDist (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂) ≤
      2 * ENNReal.ofReal ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖ := by
  rw [M.diagInterleavingDist_persistenceModule_act K m φ₁ φ₂ g, MixGENEO.persistenceModule_def,
    MixGENEO.persistenceModule_def, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal,
    ← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
  exact AlgebraicTopology.diagInterleavingDist_sublevelPersistentHomology_le _ _ m fun y i ↦ by
    simpa [coe_nnNorm] using M.abs_eval_sub_act_le φ₁ φ₂ g y i
/-- Single-operator `MixGENEO` orbit-infimum stability `d_I ≤ 2 * orbitInfDist φ₁ φ₂`. -/
theorem MixGENEO.diagInterleavingDist_persistenceModule_le_orbitInfDist (M : MixGENEO n P Q T)
    (φ₁ φ₂ : P) : diagInterleavingDist (M.persistenceModule K m φ₁)
      (M.persistenceModule K m φ₂) ≤ 2 * P.orbitInfDist φ₁ φ₂ := by
  rw [PerceptionPair.orbitInfDist_def, ENNReal.mul_iInf (a := 2) fun h2 _ ↦ nomatch h2]
  exact le_iInf (M.diagInterleavingDist_persistenceModule_le_act K m φ₁ φ₂)
/-- Single-operator `MultiDGENEO` diagonal interleaving bound against `g ∈ G`. -/
theorem MultiDGENEO.diagInterleavingDist_persistenceModule_le_act (L : MultiDGENEO n P Q T)
    (φ₁ φ₂ : P) (g : P.group) :
    diagInterleavingDist (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂) ≤
      2 * ENNReal.ofReal ‖(φ₁ : BoundedFun X) - (P.act φ₂ g : BoundedFun X)‖ := by
  simpa only [L.toMixGENEO_persistenceModule] using
    L.toMixGENEO.diagInterleavingDist_persistenceModule_le_act K m φ₁ φ₂ g
/-- Single-operator `MultiDGENEO` orbit-infimum stability `d_I ≤ 2 * orbitInfDist φ₁ φ₂`. -/
theorem MultiDGENEO.diagInterleavingDist_persistenceModule_le_orbitInfDist
    (L : MultiDGENEO n P Q T) (φ₁ φ₂ : P) : diagInterleavingDist (L.persistenceModule K m φ₁)
      (L.persistenceModule K m φ₂) ≤ 2 * P.orbitInfDist φ₁ φ₂ := by
  simpa only [L.toMixGENEO_persistenceModule] using
    L.toMixGENEO.diagInterleavingDist_persistenceModule_le_orbitInfDist K m φ₁ φ₂
end RingHomology
/-- Single-operator `MultiGENEO` $\infty$-landscape orbit stability. -/
theorem MultiGENEO.multiparameterLandscapeDist_top_le_orbitInfDist (K : Type u) [DivisionRing K]
    (m : ℕ) (F : MultiGENEO n P Q T) (φ₁ φ₂ : P) : multiparameterLandscapeDist ⊤
      (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂) ≤ P.orbitInfDist φ₁ φ₂ :=
  (multiparameterLandscapeDist_top_le_diagInterleavingDist _ _).trans
    (F.diagInterleavingDist_persistenceModule_le_orbitInfDist K m φ₁ φ₂)
/-- Single-operator `MultiDGENEO` $\infty$-landscape orbit stability. -/
theorem MultiDGENEO.multiparameterLandscapeDist_top_le_orbitInfDist (K : Type u) [DivisionRing K]
    (m : ℕ) (L : MultiDGENEO n P Q T) (φ₁ φ₂ : P) : multiparameterLandscapeDist ⊤
      (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂) ≤ 2 * P.orbitInfDist φ₁ φ₂ :=
  (multiparameterLandscapeDist_top_le_diagInterleavingDist _ _).trans
    (L.diagInterleavingDist_persistenceModule_le_orbitInfDist K m φ₁ φ₂)
/-- Single-operator `MixGENEO` $\infty$-landscape orbit stability. -/
theorem MixGENEO.multiparameterLandscapeDist_top_le_orbitInfDist (K : Type u) [DivisionRing K]
    (m : ℕ) (M : MixGENEO n P Q T) (φ₁ φ₂ : P) : multiparameterLandscapeDist ⊤
      (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂) ≤ 2 * P.orbitInfDist φ₁ φ₂ :=
  (multiparameterLandscapeDist_top_le_diagInterleavingDist _ _).trans
    (M.diagInterleavingDist_persistenceModule_le_orbitInfDist K m φ₁ φ₂)
end PersistenceModules

section StabilityChains
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {P : PerceptionPair X} {Q : PerceptionPair Y}
/-- Endomorphism `MultiGENEO`s on `P` are inhabited by copies of `GENEO.id P`. -/
instance instNonemptyMultiGENEOId (n : ℕ) (P : PerceptionPair X) :
    Nonempty (MultiGENEO n P P (MonoidHom.id P.group)) := ⟨fun _ ↦ GENEO.id P⟩
/-- Endomorphism `MultiDGENEO`s on `P` are inhabited. -/
instance instNonemptyMultiDGENEOId (n : ℕ) (P : PerceptionPair X) :
    Nonempty (MultiDGENEO n P P (MonoidHom.id P.group)) := ⟨fun _ ↦ ⟨GENEO.id P, GENEO.id P⟩⟩
/-- Endomorphism `MixGENEO`s on `P` are inhabited. -/
instance instNonemptyMixGENEOId (n : ℕ) (P : PerceptionPair X) :
    Nonempty (MixGENEO n P P (MonoidHom.id P.group)) := ⟨fun _ ↦ .geneo (GENEO.id P)⟩
/-- Supremum of `diagInterleavingDist` over `MultiDGENEO` is bounded by that over `MixGENEO`. -/
theorem iSup_multiDGENEO_diagInterleavingDist_le_mixGENEO (K : Type u) [Ring K] (m : ℕ)
    (T : P.group →* Q.group) (φ₁ φ₂ : P) : (⨆ L : MultiDGENEO n P Q T, diagInterleavingDist
      (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂)) ≤ ⨆ M : MixGENEO n P Q T,
      diagInterleavingDist (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂) :=
  iSup_le fun L ↦ le_iSup_of_le L.toMixGENEO (by simp)
section DivisionRingChains
variable (K : Type u) [DivisionRing K] (m : ℕ)
/-- Complete 4-term `ℝ≥0∞` stability chain for `MultiGENEO` persistence modules. -/
theorem multiGENEO_stability_chain (T : P.group →* Q.group) (φ₁ φ₂ : P) :
    (⨆ F : MultiGENEO n P Q T, multiparameterLandscapeDist ⊤ (F.persistenceModule K m φ₁)
      (F.persistenceModule K m φ₂)) ≤ (⨆ F : MultiGENEO n P Q T, diagInterleavingDist
      (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)) ∧ (⨆ F : MultiGENEO n P Q T,
      diagInterleavingDist (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)) ≤
      P.orbitInfDist φ₁ φ₂ ∧ P.orbitInfDist φ₁ φ₂ ≤ ENNReal.ofReal (dist φ₁ φ₂) :=
  ⟨iSup_mono fun _ ↦ multiparameterLandscapeDist_top_le_diagInterleavingDist _ _,
    iSup_le fun F ↦ F.diagInterleavingDist_persistenceModule_le_orbitInfDist K m φ₁ φ₂,
    P.orbitInfDist_le_edist φ₁ φ₂⟩
/-- Complete 4-term `ℝ≥0∞` `MultiGENEO` stability chain via `multiparameterLandscapeSupDist`. -/
theorem multiGENEO_supDist_stability_chain (T : P.group →* Q.group) (φ₁ φ₂ : P) :
    (⨆ F : MultiGENEO n P Q T, multiparameterLandscapeSupDist (F.persistenceModule K m φ₁)
      (F.persistenceModule K m φ₂)) ≤ (⨆ F : MultiGENEO n P Q T, diagInterleavingDist
      (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)) ∧ (⨆ F : MultiGENEO n P Q T,
      diagInterleavingDist (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)) ≤
      P.orbitInfDist φ₁ φ₂ ∧ P.orbitInfDist φ₁ φ₂ ≤ ENNReal.ofReal (dist φ₁ φ₂) := by
  simpa only [← multiparameterLandscapeDist_top_eq_supDist] using
    multiGENEO_stability_chain K m T φ₁ φ₂
/-- Complete 4-term `ℝ≥0∞` stability chain for `MixGENEO` persistence modules. -/
theorem mixGENEO_stability_chain (T : P.group →* Q.group) (φ₁ φ₂ : P) :
    (⨆ M : MixGENEO n P Q T, multiparameterLandscapeDist ⊤ (M.persistenceModule K m φ₁)
      (M.persistenceModule K m φ₂)) ≤ (⨆ M : MixGENEO n P Q T, diagInterleavingDist
      (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂)) ∧ (⨆ M : MixGENEO n P Q T,
      diagInterleavingDist (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂)) ≤
      2 * P.orbitInfDist φ₁ φ₂ ∧ 2 * P.orbitInfDist φ₁ φ₂ ≤ 2 * ENNReal.ofReal (dist φ₁ φ₂) :=
  ⟨iSup_mono fun _ ↦ multiparameterLandscapeDist_top_le_diagInterleavingDist _ _,
    iSup_le fun M ↦ M.diagInterleavingDist_persistenceModule_le_orbitInfDist K m φ₁ φ₂,
    mul_le_mul_of_nonneg_left (P.orbitInfDist_le_edist φ₁ φ₂) zero_le⟩
/-- Complete 4-term `ℝ≥0∞` stability chain for `MultiDGENEO` persistence modules. -/
theorem multiDGENEO_stability_chain (T : P.group →* Q.group) (φ₁ φ₂ : P) :
    (⨆ L : MultiDGENEO n P Q T, multiparameterLandscapeDist ⊤ (L.persistenceModule K m φ₁)
      (L.persistenceModule K m φ₂)) ≤ (⨆ L : MultiDGENEO n P Q T, diagInterleavingDist
      (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂)) ∧ (⨆ L : MultiDGENEO n P Q T,
      diagInterleavingDist (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂)) ≤
      2 * P.orbitInfDist φ₁ φ₂ ∧ 2 * P.orbitInfDist φ₁ φ₂ ≤ 2 * ENNReal.ofReal (dist φ₁ φ₂) :=
  ⟨iSup_mono fun _ ↦ multiparameterLandscapeDist_top_le_diagInterleavingDist _ _,
    (iSup_multiDGENEO_diagInterleavingDist_le_mixGENEO K m T φ₁ φ₂).trans
      (mixGENEO_stability_chain (n := n) K m T φ₁ φ₂).2.1,
    mul_le_mul_of_nonneg_left (P.orbitInfDist_le_edist φ₁ φ₂) zero_le⟩
/-- Stability chain in `ℝ≥0∞` over all `T : P.group →* Q.group` and `MultiGENEO`s `F`. -/
theorem multiGENEO_allHom_stability_chain (Q : PerceptionPair Y) (φ₁ φ₂ : P) :
    (⨆ (T : P.group →* Q.group) (F : MultiGENEO n P Q T), multiparameterLandscapeDist ⊤
      (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)) ≤ (⨆ (T : P.group →* Q.group)
      (F : MultiGENEO n P Q T), diagInterleavingDist (F.persistenceModule K m φ₁)
      (F.persistenceModule K m φ₂)) ∧ (⨆ (T : P.group →* Q.group) (F : MultiGENEO n P Q T),
      diagInterleavingDist (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)) ≤
      P.orbitInfDist φ₁ φ₂ ∧ P.orbitInfDist φ₁ φ₂ ≤ ENNReal.ofReal (dist φ₁ φ₂) :=
  ⟨iSup_mono fun T ↦ (multiGENEO_stability_chain (n := n) K m T φ₁ φ₂).1,
    iSup_le fun T ↦ (multiGENEO_stability_chain (n := n) K m T φ₁ φ₂).2.1,
    P.orbitInfDist_le_edist φ₁ φ₂⟩
/-- Stability chain in `ℝ≥0∞` over all `T : P.group →* Q.group` and `MultiDGENEO`s `L`. -/
theorem multiDGENEO_allHom_stability_chain (Q : PerceptionPair Y) (φ₁ φ₂ : P) :
    (⨆ (T : P.group →* Q.group) (L : MultiDGENEO n P Q T), multiparameterLandscapeDist ⊤
      (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂)) ≤ (⨆ (T : P.group →* Q.group)
      (L : MultiDGENEO n P Q T), diagInterleavingDist (L.persistenceModule K m φ₁)
      (L.persistenceModule K m φ₂)) ∧ (⨆ (T : P.group →* Q.group) (L : MultiDGENEO n P Q T),
      diagInterleavingDist (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂)) ≤
      2 * P.orbitInfDist φ₁ φ₂ ∧ 2 * P.orbitInfDist φ₁ φ₂ ≤ 2 * ENNReal.ofReal (dist φ₁ φ₂) :=
  ⟨iSup_mono fun T ↦ (multiDGENEO_stability_chain (n := n) K m T φ₁ φ₂).1,
    iSup_le fun T ↦ (multiDGENEO_stability_chain (n := n) K m T φ₁ φ₂).2.1,
    mul_le_mul_of_nonneg_left (P.orbitInfDist_le_edist φ₁ φ₂) zero_le⟩
/-- Stability chain in `ℝ≥0∞` over all `T : P.group →* Q.group` and `MixGENEO`s `M`. -/
theorem mixGENEO_allHom_stability_chain (Q : PerceptionPair Y) (φ₁ φ₂ : P) :
    (⨆ (T : P.group →* Q.group) (M : MixGENEO n P Q T), multiparameterLandscapeDist ⊤
      (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂)) ≤ (⨆ (T : P.group →* Q.group)
      (M : MixGENEO n P Q T), diagInterleavingDist (M.persistenceModule K m φ₁)
      (M.persistenceModule K m φ₂)) ∧ (⨆ (T : P.group →* Q.group) (M : MixGENEO n P Q T),
      diagInterleavingDist (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂)) ≤
      2 * P.orbitInfDist φ₁ φ₂ ∧ 2 * P.orbitInfDist φ₁ φ₂ ≤ 2 * ENNReal.ofReal (dist φ₁ φ₂) :=
  ⟨iSup_mono fun T ↦ (mixGENEO_stability_chain (n := n) K m T φ₁ φ₂).1,
    iSup_le fun T ↦ (mixGENEO_stability_chain (n := n) K m T φ₁ φ₂).2.1,
    mul_le_mul_of_nonneg_left (P.orbitInfDist_le_edist φ₁ φ₂) zero_le⟩
/-- Endomorphism `ℝ≥0∞` stability chain for `MultiGENEO` on `(P, P, MonoidHom.id P.group)`. -/
theorem multiGENEO_endo_stability_chain (φ₁ φ₂ : P) :
    (⨆ F : MultiGENEO n P P (.id P.group), multiparameterLandscapeDist ⊤
      (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)) ≤ (⨆ F : MultiGENEO n P P
      (.id P.group), diagInterleavingDist (F.persistenceModule K m φ₁)
      (F.persistenceModule K m φ₂)) ∧ (⨆ F : MultiGENEO n P P (.id P.group),
      diagInterleavingDist (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)) ≤
      P.orbitInfDist φ₁ φ₂ ∧ P.orbitInfDist φ₁ φ₂ ≤ ENNReal.ofReal (dist φ₁ φ₂) :=
  multiGENEO_stability_chain K m (.id P.group) φ₁ φ₂
/-- Endomorphism `ℝ≥0∞` stability chain for `MultiDGENEO` on `(P, P, MonoidHom.id P.group)`. -/
theorem multiDGENEO_endo_stability_chain (φ₁ φ₂ : P) :
    (⨆ L : MultiDGENEO n P P (.id P.group), multiparameterLandscapeDist ⊤
      (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂)) ≤ (⨆ L : MultiDGENEO n P P
      (.id P.group), diagInterleavingDist (L.persistenceModule K m φ₁)
      (L.persistenceModule K m φ₂)) ∧ (⨆ L : MultiDGENEO n P P (.id P.group),
      diagInterleavingDist (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂)) ≤
      2 * P.orbitInfDist φ₁ φ₂ ∧ 2 * P.orbitInfDist φ₁ φ₂ ≤ 2 * ENNReal.ofReal (dist φ₁ φ₂) :=
  multiDGENEO_stability_chain K m (.id P.group) φ₁ φ₂
/-- Endomorphism `ℝ≥0∞` stability chain for `MixGENEO` on `(P, P, MonoidHom.id P.group)`. -/
theorem mixGENEO_endo_stability_chain (φ₁ φ₂ : P) :
    (⨆ M : MixGENEO n P P (.id P.group), multiparameterLandscapeDist ⊤
      (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂)) ≤ (⨆ M : MixGENEO n P P
      (.id P.group), diagInterleavingDist (M.persistenceModule K m φ₁)
      (M.persistenceModule K m φ₂)) ∧ (⨆ M : MixGENEO n P P (.id P.group),
      diagInterleavingDist (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂)) ≤
      2 * P.orbitInfDist φ₁ φ₂ ∧ 2 * P.orbitInfDist φ₁ φ₂ ≤ 2 * ENNReal.ofReal (dist φ₁ φ₂) :=
  mixGENEO_stability_chain K m (.id P.group) φ₁ φ₂
private lemma bddAbove_toReal_of_le {ι : Sort*} {V₁ V₂ : ι → Preorder.Diagram (Fin n → ℝ)
    (ModuleCat.{u} K)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, diagInterleavingDist (V₁ i) (V₂ i) ≤ ENNReal.ofReal B) :
    BddAbove (Set.range fun i ↦ (multiparameterLandscapeDist ⊤ (V₁ i) (V₂ i)).toReal) ∧
      BddAbove (Set.range fun i ↦ (diagInterleavingDist (V₁ i) (V₂ i)).toReal) := by
  have hd := fun i ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h i)).trans_eq
    (ENNReal.toReal_ofReal hB)
  exact ⟨⟨B, Set.forall_mem_range.mpr fun i ↦ (ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h i))
    (multiparameterLandscapeDist_top_le_diagInterleavingDist (V₁ i) (V₂ i))).trans (hd i)⟩,
    ⟨B, Set.forall_mem_range.mpr hd⟩⟩
private lemma real_chain_of_le {ι : Sort*} [Nonempty ι] {V₁ V₂ : ι → Preorder.Diagram (Fin n → ℝ)
    (ModuleCat.{u} K)} {B C : ℝ} (hB : 0 ≤ B) (hBC : B ≤ C)
    (h : ∀ i, diagInterleavingDist (V₁ i) (V₂ i) ≤ ENNReal.ofReal B) :
    (⨆ i, (multiparameterLandscapeDist ⊤ (V₁ i) (V₂ i)).toReal) ≤
      (⨆ i, (diagInterleavingDist (V₁ i) (V₂ i)).toReal) ∧
    (⨆ i, (diagInterleavingDist (V₁ i) (V₂ i)).toReal) ≤ B ∧ B ≤ C :=
  ⟨ciSup_mono (bddAbove_toReal_of_le K hB h).2 fun i ↦ ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h i))
    (multiparameterLandscapeDist_top_le_diagInterleavingDist (V₁ i) (V₂ i)),
    ciSup_le fun i ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h i)).trans_eq
      (ENNReal.toReal_ofReal hB), hBC⟩
private lemma mix_le_ofReal {T : P.group →* Q.group} (M : MixGENEO n P Q T) (φ₁ φ₂ : P) :
    diagInterleavingDist (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂) ≤
      ENNReal.ofReal (2 * P.orbitInfDistReal φ₁ φ₂) := by
  simpa [P.orbitInfDist_eq_ofReal φ₁ φ₂, ENNReal.ofReal_mul zero_le_two] using
    M.diagInterleavingDist_persistenceModule_le_orbitInfDist K m φ₁ φ₂
private lemma dgeneo_le_ofReal {T : P.group →* Q.group} (L : MultiDGENEO n P Q T) (φ₁ φ₂ : P) :
    diagInterleavingDist (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂) ≤
      ENNReal.ofReal (2 * P.orbitInfDistReal φ₁ φ₂) := by
  simpa only [L.toMixGENEO_persistenceModule] using mix_le_ofReal K m L.toMixGENEO φ₁ φ₂
/-- Upper-boundedness of `.toReal` landscape and interleaving distances over `MultiGENEO`. -/
theorem bddAbove_toReal_multiGENEO (T : P.group →* Q.group) (φ₁ φ₂ : P) :
    BddAbove (Set.range fun F : MultiGENEO n P Q T ↦ (multiparameterLandscapeDist ⊤
      (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)).toReal) ∧
    BddAbove (Set.range fun F : MultiGENEO n P Q T ↦ (diagInterleavingDist
      (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)).toReal) :=
  bddAbove_toReal_of_le K (P.orbitInfDistReal_nonneg φ₁ φ₂) fun F ↦ P.orbitInfDist_eq_ofReal
    φ₁ φ₂ ▸ F.diagInterleavingDist_persistenceModule_le_orbitInfDist K m φ₁ φ₂
/-- Upper-boundedness of `.toReal` landscape and interleaving distances over `MixGENEO`. -/
theorem bddAbove_toReal_mixGENEO (T : P.group →* Q.group) (φ₁ φ₂ : P) :
    BddAbove (Set.range fun M : MixGENEO n P Q T ↦ (multiparameterLandscapeDist ⊤
      (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂)).toReal) ∧
    BddAbove (Set.range fun M : MixGENEO n P Q T ↦ (diagInterleavingDist
      (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂)).toReal) :=
  bddAbove_toReal_of_le K (mul_nonneg zero_le_two (P.orbitInfDistReal_nonneg φ₁ φ₂))
    fun M ↦ mix_le_ofReal K m M φ₁ φ₂
/-- Upper-boundedness of `.toReal` landscape and interleaving distances over `MultiDGENEO`. -/
theorem bddAbove_toReal_multiDGENEO (T : P.group →* Q.group) (φ₁ φ₂ : P) :
    BddAbove (Set.range fun L : MultiDGENEO n P Q T ↦ (multiparameterLandscapeDist ⊤
      (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂)).toReal) ∧
    BddAbove (Set.range fun L : MultiDGENEO n P Q T ↦ (diagInterleavingDist
      (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂)).toReal) :=
  bddAbove_toReal_of_le K (mul_nonneg zero_le_two (P.orbitInfDistReal_nonneg φ₁ φ₂))
    fun L ↦ dgeneo_le_ofReal K m L φ₁ φ₂
/-- Real-valued 4-term stability chain in `ℝ` for endomorphism `MultiGENEO`s on `P`. -/
theorem multiGENEO_real_stability_chain (φ₁ φ₂ : P) :
    (⨆ F : MultiGENEO n P P (.id P.group), (multiparameterLandscapeDist ⊤
      (F.persistenceModule K m φ₁) (F.persistenceModule K m φ₂)).toReal) ≤ (⨆ F : MultiGENEO n P P
      (.id P.group), (diagInterleavingDist (F.persistenceModule K m φ₁)
      (F.persistenceModule K m φ₂)).toReal) ∧ (⨆ F : MultiGENEO n P P (.id P.group),
      (diagInterleavingDist (F.persistenceModule K m φ₁)
      (F.persistenceModule K m φ₂)).toReal) ≤ P.orbitInfDistReal φ₁ φ₂ ∧
      P.orbitInfDistReal φ₁ φ₂ ≤ dist φ₁ φ₂ :=
  real_chain_of_le K (P.orbitInfDistReal_nonneg φ₁ φ₂) (P.orbitInfDistReal_le_dist φ₁ φ₂)
    fun F ↦ P.orbitInfDist_eq_ofReal φ₁ φ₂ ▸
      F.diagInterleavingDist_persistenceModule_le_orbitInfDist K m φ₁ φ₂
/-- Real-valued 4-term stability chain in `ℝ` for endomorphism `MultiDGENEO`s on `P`. -/
theorem multiDGENEO_real_stability_chain (φ₁ φ₂ : P) :
    (⨆ L : MultiDGENEO n P P (.id P.group), (multiparameterLandscapeDist ⊤
      (L.persistenceModule K m φ₁) (L.persistenceModule K m φ₂)).toReal) ≤
    (⨆ L : MultiDGENEO n P P (.id P.group), (diagInterleavingDist (L.persistenceModule K m φ₁)
      (L.persistenceModule K m φ₂)).toReal) ∧ (⨆ L : MultiDGENEO n P P (.id P.group),
      (diagInterleavingDist (L.persistenceModule K m φ₁)
      (L.persistenceModule K m φ₂)).toReal) ≤ 2 * P.orbitInfDistReal φ₁ φ₂ ∧
      2 * P.orbitInfDistReal φ₁ φ₂ ≤ 2 * dist φ₁ φ₂ :=
  real_chain_of_le K (mul_nonneg zero_le_two (P.orbitInfDistReal_nonneg φ₁ φ₂))
    (mul_le_mul_of_nonneg_left (P.orbitInfDistReal_le_dist φ₁ φ₂) zero_le_two)
    fun L ↦ dgeneo_le_ofReal K m L φ₁ φ₂
/-- Real-valued 4-term stability chain in `ℝ` for endomorphism `MixGENEO`s on `P`. -/
theorem mixGENEO_real_stability_chain (φ₁ φ₂ : P) :
    (⨆ M : MixGENEO n P P (.id P.group), (multiparameterLandscapeDist ⊤
      (M.persistenceModule K m φ₁) (M.persistenceModule K m φ₂)).toReal) ≤ (⨆ M : MixGENEO n P P
      (.id P.group), (diagInterleavingDist (M.persistenceModule K m φ₁)
      (M.persistenceModule K m φ₂)).toReal) ∧ (⨆ M : MixGENEO n P P (.id P.group),
      (diagInterleavingDist (M.persistenceModule K m φ₁)
      (M.persistenceModule K m φ₂)).toReal) ≤ 2 * P.orbitInfDistReal φ₁ φ₂ ∧
      2 * P.orbitInfDistReal φ₁ φ₂ ≤ 2 * dist φ₁ φ₂ :=
  real_chain_of_le K (mul_nonneg zero_le_two (P.orbitInfDistReal_nonneg φ₁ φ₂))
    (mul_le_mul_of_nonneg_left (P.orbitInfDistReal_le_dist φ₁ φ₂) zero_le_two)
    fun M ↦ mix_le_ofReal K m M φ₁ φ₂
end DivisionRingChains
end StabilityChains

section Witnesses
private def realTranslationHom : Multiplicative ℝ →* (ℝ ≃ₜ ℝ) where
  toFun a := Homeomorph.addRight (Multiplicative.toAdd a)
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [toAdd_mul, add_left_comm, add_comm]
/-- Perception pair on `ℝ` of bounded continuous functions `C_b(ℝ, ℝ)` under real translations. -/
noncomputable def bcfRealTranslationPair : PerceptionPair ℝ where
  carrier := Set.range (boundedFunOfBCF ℝ); group := realTranslationHom.range
  group_le_preserving g _ := by
    rw [mem_preservingHomeomorphSubgroup_iff, isPreservingHomeomorph_iff]; rintro _ ⟨f, rfl⟩
    exact ⟨⟨f.compContinuous ⟨g, g.continuous⟩, by ext; simp⟩,
      ⟨f.compContinuous ⟨⇑g⁻¹, g⁻¹.continuous⟩, by ext; simp⟩⟩
private lemma tent_bounds (x : ℝ) : 0 ≤ max (0 : ℝ) (1 - |x|) ∧ max (0 : ℝ) (1 - |x|) ≤ 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (by linarith [abs_nonneg x])⟩
/-- Tent bump function `x ↦ max 0 (1 - |x|)` centered at `0` in `bcfRealTranslationPair`. -/
noncomputable def tentBumpZero : bcfRealTranslationPair :=
  ⟨boundedFunOfBCF ℝ (BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ max 0 (1 - |x|))
    (continuous_const.max (continuous_const.sub continuous_abs)) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (tent_bounds x).1]; exact (tent_bounds x).2), ⟨_, rfl⟩⟩
/-- Translated tent bump function `x ↦ max 0 (1 - |x - 1|)` in `bcfRealTranslationPair`. -/
noncomputable def tentBumpOne : bcfRealTranslationPair :=
  bcfRealTranslationPair.act tentBumpZero ⟨realTranslationHom (.ofAdd (-1)), ⟨.ofAdd (-1), rfl⟩⟩
@[simp] private lemma tentBumpZero_apply (x : ℝ) :
    (tentBumpZero : BoundedFun ℝ) x = max 0 (1 - |x|) := by simp [tentBumpZero]
@[simp] private lemma tentBumpOne_apply (x : ℝ) :
    (tentBumpOne : BoundedFun ℝ) x = max 0 (1 - |x + (-1)|) := by
  simp [tentBumpOne, realTranslationHom]
/-- Strict orbit-improvement witness on `bcfRealTranslationPair`: `dist tentBumpZero tentBumpOne`
equals `1 > 0`, while `orbitInfDist = 0` and all `MixGENEO` persistence distances vanish. -/
theorem mixGENEO_tentBump_strict_orbit_improvement (K : Type) [DivisionRing K] (m n : ℕ)
    {Y : Type} [TopologicalSpace Y] {Q : PerceptionPair Y}
    (T : bcfRealTranslationPair.group →* Q.group) :
    (⨆ M : MixGENEO n bcfRealTranslationPair Q T, multiparameterLandscapeDist ⊤
      (M.persistenceModule K m tentBumpZero) (M.persistenceModule K m tentBumpOne)) = 0 ∧
    (⨆ M : MixGENEO n bcfRealTranslationPair Q T, diagInterleavingDist
      (M.persistenceModule K m tentBumpZero) (M.persistenceModule K m tentBumpOne)) = 0 ∧
    bcfRealTranslationPair.orbitInfDist tentBumpZero tentBumpOne = 0 ∧
    dist tentBumpZero tentBumpOne = 1 ∧
    0 < 2 * ENNReal.ofReal (dist tentBumpZero tentBumpOne) := by
  have horb : bcfRealTranslationPair.orbitInfDist tentBumpZero tentBumpOne = 0 :=
    PerceptionPair.orbitInfDist_def bcfRealTranslationPair _ _ ▸ nonpos_iff_eq_zero.mp
      ((iInf_le _ ⟨realTranslationHom (.ofAdd 1), ⟨.ofAdd 1, rfl⟩⟩).trans (by
        rw [show bcfRealTranslationPair.act tentBumpOne _ = tentBumpZero by
          ext x; simp [realTranslationHom]]; simp))
  have hdiag := nonpos_iff_eq_zero.mp
    ((mixGENEO_stability_chain (n := n) K m T tentBumpZero tentBumpOne).2.1.trans_eq
      (by simp [horb]))
  have hdist : dist tentBumpZero tentBumpOne = 1 := by
    rw [Subtype.dist_eq, dist_eq_norm]; exact le_antisymm
      ((norm_boundedFun_le_iff zero_le_one).mpr fun x ↦ by
        simp only [lp.coeFn_sub, Pi.sub_apply, tentBumpZero_apply, tentBumpOne_apply, abs_le]
        exact ⟨by linarith [(tent_bounds x).1, (tent_bounds (x + (-1))).2],
          by linarith [(tent_bounds x).2, (tent_bounds (x + (-1))).1]⟩)
      (by simpa using abs_apply_le_norm (tentBumpZero.1 - tentBumpOne.1) 0)
  exact ⟨nonpos_iff_eq_zero.mp
    ((mixGENEO_stability_chain (n := n) K m T tentBumpZero tentBumpOne).1.trans_eq hdiag),
    hdiag, horb, hdist, by simp [hdist]⟩
section ConstTightness
/-- Full symmetric perception pair `(ℓ^∞(X, ℝ), Homeo(X))` on a topological space `X`. -/
def fullPerceptionPair (X : Type u) [TopologicalSpace X] : PerceptionPair X where
  carrier := Set.univ; group := ⊤
  group_le_preserving _ _ := by
    rw [mem_preservingHomeomorphSubgroup_iff, isPreservingHomeomorph_iff]
    exact fun _ _ ↦ ⟨trivial, trivial⟩
/-- Negation `φ ↦ -φ` on `fullPerceptionPair X` as an endomorphism `GENEO`. -/
noncomputable def fullNegGENEO (X : Type u) [TopologicalSpace X] :
    GENEO (fullPerceptionPair X) (fullPerceptionPair X) (.id _) where
  toFun φ := ⟨-φ.1, trivial⟩
  equivariant' := by rw [isGroupEquivariant_iff]; intro φ g; ext x; simp
  nonExpansive' φ₁ φ₂ := by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      show (-φ₁.1) - (-φ₂.1) = -(φ₁.1 - φ₂.1) by abel, norm_neg]
/-- Constant function `x ↦ c` in `fullPerceptionPair X`. -/
def constPerceptionFun (X : Type u) [TopologicalSpace X] (c : ℝ) : fullPerceptionPair X :=
  ⟨boundedFunOfBounded (fun _ ↦ c) |c| fun _ ↦ le_rfl, trivial⟩
variable {X : Type u} [TopologicalSpace X]
@[simp, grind =] lemma fullNegGENEO_coe (φ : fullPerceptionPair X) :
    (fullNegGENEO X φ : BoundedFun X) = -(φ : BoundedFun X) := by rfl
@[simp] lemma constPerceptionFun_apply (c : ℝ) (x : X) :
    (constPerceptionFun X c : BoundedFun X) x = c := by simp [constPerceptionFun]
private lemma dist_and_orbitInfDist_const [Nonempty X] (c : ℝ≥0) :
    dist (constPerceptionFun X 0) (constPerceptionFun X c) = (c : ℝ) ∧
      (fullPerceptionPair X).orbitInfDist (constPerceptionFun X 0) (constPerceptionFun X c) =
        (c : ℝ≥0∞) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; have hnorm : ∀ g, ‖(constPerceptionFun X 0 : BoundedFun X) -
      ((fullPerceptionPair X).act (constPerceptionFun X c) g : BoundedFun X)‖ = (c : ℝ) := fun g ↦
    le_antisymm ((norm_boundedFun_le_iff (NNReal.coe_nonneg c)).mpr fun x ↦ by simp)
      (by simpa using abs_apply_le_norm ((constPerceptionFun X 0 : BoundedFun X) -
        ((fullPerceptionPair X).act (constPerceptionFun X c) g : BoundedFun X)) x₀)
  refine ⟨by rw [Subtype.dist_eq, dist_eq_norm]; simpa [PerceptionPair.act_one] using hnorm 1, ?_⟩
  rw [PerceptionPair.orbitInfDist_def]; simp only [hnorm, ENNReal.ofReal_coe_nnreal, iInf_const]
attribute [-instance] CategoryTheory.pi in
private theorem diagInterleavingDist_zero_const (K : Type u) [Ring K] [Nontrivial K] [Nonempty X]
    {n : ℕ} [NeZero n] (c : ℝ≥0) : diagInterleavingDist
      (sublevelPersistenceModule K 0 (fun _ : X ↦ (0 : Fin n → ℝ)))
      (sublevelPersistenceModule K 0 (fun _ : X ↦ Preorder.diagShiftRay _ c)) = (c : ℝ≥0∞) := by
  let γ₀ : X → Fin n → ℝ := fun _ ↦ 0; let γc : X → Fin n → ℝ := fun _ ↦ Preorder.diagShiftRay _ c
  refine le_antisymm (AlgebraicTopology.diagInterleavingDist_sublevelPersistentHomology_le _ _ 0
    fun _ _ ↦ by simp) ?_; rw [diagInterleavingDist_def, interleavingDist_def, le_sInf_iff]
  rintro _ ⟨δ, ⟨I⟩, rfl⟩; rw [ENNReal.coe_le_coe]; by_contra! hlt
  let v : Fin n → ℝ := Preorder.diagShiftRay _ δ
  let H₀ := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K K)
  have hZ : IsEmpty (ZerothHomotopy ((TauCeti.sublevelFunctor γc).obj (0 + v))) :=
    ⟨Quot.ind fun ⟨_, hx⟩ ↦ not_lt_of_ge (by simpa [γc, v] using hx 0) hlt⟩
  have hψ0 : I.ψ (0 + v) = 0 := (cancel_epi (TopCat.singularHomology₀Iso _ _).inv).mp
    ((Limits.Sigma.hom_ext _ _ fun z ↦ (hZ.false z).elim).trans Limits.comp_zero.symm)
  have hv : (0 : Fin n → ℝ) ≤ v := monotone_shift_nonneg (Preorder.monotone_diagShiftRay _) δ
  have h02v := (le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right (a := 0 + v) hv)
  have hmap0 : H₀.map ((TauCeti.sublevelFunctor γ₀).map (homOfLE h02v)) = 0 := by
    change (sublevelPersistenceModule K 0 γ₀).map (homOfLE h02v) = 0
    rw [← I.φ_ψ 0, hψ0, Limits.comp_zero]
  let U₀ : TopCat.{u} := (TauCeti.sublevelFunctor γ₀).obj 0; obtain ⟨x₀⟩ := ‹Nonempty X›
  let ret : (TauCeti.sublevelFunctor γ₀).obj ((0 + v) + v) ⟶ U₀ :=
    TopCat.ofHom ⟨fun x ↦ ⟨x.1, show γ₀ x.1 ≤ 0 from le_rfl⟩, continuous_subtype_val.subtype_mk _⟩
  let ι₀ : ModuleCat.of K K ⟶ H₀.obj U₀ :=
    Limits.Sigma.ι (fun _ : ZerothHomotopy U₀ ↦ ModuleCat.of K K)
      (Quot.mk _ (⟨x₀, show γ₀ x₀ ≤ 0 from le_rfl⟩ : U₀)) ≫ (TopCat.singularHomology₀Iso U₀ _).inv
  have h1 : ι₀ ≫ H₀.map ((TauCeti.sublevelFunctor γ₀).map (homOfLE h02v)) ≫ H₀.map ret ≫
      U₀.singularHomology₀ε _ = 𝟙 (ModuleCat.of K K) := by
    rw [← Functor.map_comp_assoc, show (TauCeti.sublevelFunctor γ₀).map (homOfLE h02v) ≫ ret =
      𝟙 U₀ by ext; rfl, H₀.map_id, Category.id_comp]
    simp [ι₀, ← TopCat.singularHomology₀Iso_sigma_desc_id]
  rw [hmap0, Limits.zero_comp, Limits.comp_zero] at h1
  exact one_ne_zero (congrArg (fun f : ModuleCat.of K K ⟶ _ ↦ f.hom 1) h1.symm)
/-- Tightness of factor `1` for `MultiGENEO` (via `GENEO.id`) and factor `2` for `MultiDGENEO` and
`MixGENEO` (via `(GENEO.id, -GENEO.id)`) in degree `0` on constant functions `0, c` over `X`. -/
theorem const_stability_tight (K : Type u) [DivisionRing K] [Nonempty X] {n : ℕ} [NeZero n]
    (c : ℝ≥0) : let P := fullPerceptionPair X; let φ₁ := constPerceptionFun X 0
    let φ₂ := constPerceptionFun X c; let F₀ : MultiGENEO n P P (.id _) := fun _ ↦ GENEO.id P
    let L₀ : MultiDGENEO n P P (.id _) := fun _ ↦ ⟨GENEO.id P, fullNegGENEO X⟩
    diagInterleavingDist (F₀.persistenceModule K 0 φ₁) (F₀.persistenceModule K 0 φ₂) =
      (c : ℝ≥0∞) ∧ (⨆ F : MultiGENEO n P P (.id P.group), diagInterleavingDist
      (F.persistenceModule K 0 φ₁) (F.persistenceModule K 0 φ₂)) = (c : ℝ≥0∞) ∧
    diagInterleavingDist (L₀.persistenceModule K 0 φ₁) (L₀.persistenceModule K 0 φ₂) =
      2 * (c : ℝ≥0∞) ∧ (⨆ L : MultiDGENEO n P P (.id P.group), diagInterleavingDist
      (L.persistenceModule K 0 φ₁) (L.persistenceModule K 0 φ₂)) = 2 * (c : ℝ≥0∞) ∧
    (⨆ M : MixGENEO n P P (.id P.group), diagInterleavingDist (M.persistenceModule K 0 φ₁)
      (M.persistenceModule K 0 φ₂)) = 2 * (c : ℝ≥0∞) ∧
    P.orbitInfDist φ₁ φ₂ = (c : ℝ≥0∞) ∧ ENNReal.ofReal (dist φ₁ φ₂) = (c : ℝ≥0∞) := by
  intro P φ₁ φ₂ F₀ L₀; obtain ⟨hdist, horb⟩ := dist_and_orbitInfDist_const (X := X) c
  have hdF : diagInterleavingDist (F₀.persistenceModule K 0 φ₁) (F₀.persistenceModule K 0 φ₂) =
      (c : ℝ≥0∞) := by simp only [MultiGENEO.persistenceModule_def,
    show F₀.eval φ₁ = fun _ ↦ (0 : Fin n → ℝ) by ext; simp [F₀, φ₁],
    show F₀.eval φ₂ = fun _ ↦ Preorder.diagShiftRay _ c by ext; simp [F₀, φ₂],
    diagInterleavingDist_zero_const K c]
  have hdL : diagInterleavingDist (L₀.persistenceModule K 0 φ₁) (L₀.persistenceModule K 0 φ₂) =
      2 * (c : ℝ≥0∞) := by simp only [MultiDGENEO.persistenceModule_def,
    show L₀.eval φ₁ = fun _ ↦ (0 : Fin n → ℝ) by ext; simp [P, L₀, φ₁],
    show L₀.eval φ₂ = fun _ ↦ Preorder.diagShiftRay _ (2 * c) by ext; simp [P, L₀, φ₂, two_mul],
    diagInterleavingDist_zero_const K (2 * c), ENNReal.coe_mul, ENNReal.coe_ofNat]
  have hsupM := le_antisymm
    ((mixGENEO_endo_stability_chain (n := n) K 0 φ₁ φ₂).2.1.trans_eq (by rw [horb]))
    (le_iSup_of_le L₀.toMixGENEO (by simpa using hdL.ge))
  exact ⟨hdF, le_antisymm ((multiGENEO_endo_stability_chain (n := n) K 0 φ₁ φ₂).2.1.trans_eq horb)
    (le_iSup_of_le F₀ hdF.ge), hdL, le_antisymm
    ((iSup_multiDGENEO_diagInterleavingDist_le_mixGENEO K 0 _ φ₁ φ₂).trans_eq hsupM)
    (le_iSup_of_le L₀ hdL.ge), hsupM, horb, by rw [hdist, ENNReal.ofReal_coe_nnreal]⟩
end ConstTightness
end Witnesses
end Papers.arxiv_2401_04332
