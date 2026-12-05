module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.ChainRecurrence
public import Papers.arxiv_2403_02843.GeneralizedHyperbolicShadowing

import Mathlib.Analysis.LocallyConvex.BalancedCoreHull

/-!
# Periodic Shadowing, Chain Recurrence, and Devaney Chaos on Topological Vector Spaces

This module formalizes topological vector space chain recurrence, Devaney chaos, and the dynamical
consequences of periodic and strict periodic shadowing on the chain-recurrent and nonwandering
subspaces under standard Lean axioms, following Nilson C. Bernardes, Blas M. Caraballo,
Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris (`arXiv:2403.02843v2`).

The incomplete-normed-space counterexample and the Banach-space equivalence of finite, positive,
and two-sided shadowing live in `Papers.arxiv_2403_02843.ShadowingCompleteness`.

## Main declarations

- **TVS chain recurrence and Devaney chaos**: `IsTVSChainRecurrentPt`,
  `isTVSChainRecurrentPt_iff_isChainRecurrentPt`, `tvsChainRecurrentSet`, `IsTVSChainRecurrent`,
  `periodicPts_subset_tvsChainRecurrentSet`, `IsDevaneyChaotic` (in `Papers.arxiv_2403_02843`).
- **Chain-recurrent subspace, chain concatenation, and mixing**: `isClosed_tvsChainRecurrentSet`,
  `mapsTo_tvsChainRecurrentSet`, `chainRecurrentSubmodule`, `restrictChainRecurrent`,
  `exists_tvsChain_between_of_mem_chainRecurrentSet`,
  `isTopologicallyMixing_of_hasFiniteShadowingTVS_of_isTVSChainRecurrent`.
- **Dynamical consequences of periodic shadowing and generalized hyperbolicity**:
  `HasPeriodicShadowingTVS.closure_periodicPts_eq_tvsChainRecurrentSet`,
  `HasPeriodicShadowingTVS.dense_periodicPts_restrictChainRecurrent`,
  `HasPeriodicShadowingTVS.hasFiniteShadowingTVS_restrictChainRecurrent`,
  `HasPeriodicShadowingTVS.restrictChainRecurrent`,
  `HasStrictPeriodicShadowingTVS.restrictChainRecurrent`,
  `HasPeriodicShadowingTVS.isTopologicallyMixing_restrictChainRecurrent`,
  `HasPeriodicShadowingTVS.isDevaneyChaotic_restrictChainRecurrent`,
  `IsGenHyperbolic.periodicShadowing_consequences`,
  `nonwanderingSet_eq_tvsChainRecurrentSet_of_hasPeriodicShadowingTVS`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 2, lines 471–565):
- Chain recurrence, mixing, and Devaney chaos (lines 471–478): `IsTVSChainRecurrentPt`,
  `tvsChainRecurrentSet`, `IsTVSChainRecurrent`, `IsDevaneyChaotic`.
- Theorem 3 (`\label{PSPEVT}`, lines 482–545) and Bernardes–Peris (`NBerAPerTA`, Props 25–26,
  Thm 7): `chainRecurrentSubmodule`, `restrictChainRecurrent`,
  `exists_tvsChain_between_of_mem_chainRecurrentSet`,
  `isTopologicallyMixing_of_hasFiniteShadowingTVS_of_isTVSChainRecurrent`,
  `HasPeriodicShadowingTVS.periodicShadowing_consequences`,
  `HasStrictPeriodicShadowingTVS.periodicShadowing_consequences`.
- Corollary 4 (`\label{GHFSPCor}`, lines 549–565): `IsGenHyperbolic.periodicShadowing_consequences`,
  `nonwanderingSet_eq_tvsChainRecurrentSet_of_hasPeriodicShadowingTVS`,
  `HasPeriodicShadowingTVS.isTopologicallyMixing_restrictNonwandering`,
  `HasPeriodicShadowingTVS.isDevaneyChaotic_restrictNonwandering`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set
open scoped Topology Uniformity Pointwise

namespace Papers.arxiv_2403_02843

private lemma clm_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T₁ T₂ : X →L[𝕜] X) (x : X) : (T₁ * T₂) x = T₁ (T₂ x) := rfl
private lemma cle_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T₁ T₂ : X ≃L[𝕜] X) (x : X) : (T₁ * T₂) x = T₁ (T₂ x) := rfl
private lemma one_apply_eq_self {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X →L[𝕜] X) x = x := rfl
private lemma cle_one_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x := rfl

/-! ### 1. TVS Chain Recurrence and Devaney Chaos -/

section TVSChainRecurrenceAndDevaney

section Defs

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- A point `x : X` in a topological module is chain recurrent for `T : X →L[𝕜] X` if for every
neighborhood `U ∈ 𝓝 0` there exists a `U`-cycle `(z_j)_{j=0}^k` for `T` starting and ending at
`x`. -/
def IsTVSChainRecurrentPt (T : X →L[𝕜] X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 (0 : X), ∃ (k : ℕ) (z : ℕ → X), IsTVSCycle T U k z ∧ z 0 = x

/-- Propositional equality unfolding `IsTVSChainRecurrentPt`. -/
lemma isTVSChainRecurrentPt_def (T : X →L[𝕜] X) (x : X) :
    IsTVSChainRecurrentPt T x =
      (∀ U ∈ 𝓝 (0 : X), ∃ (k : ℕ) (z : ℕ → X), IsTVSCycle T U k z ∧ z 0 = x) := rfl

/-- Equivalence characterizing `IsTVSChainRecurrentPt`. -/
@[simp, grind =] lemma isTVSChainRecurrentPt_iff {T : X →L[𝕜] X} {x : X} :
    IsTVSChainRecurrentPt T x ↔
      ∀ U ∈ 𝓝 (0 : X), ∃ (k : ℕ) (z : ℕ → X), IsTVSCycle T U k z ∧ z 0 = x := Iff.rfl

/-- The chain-recurrent set `{x : X | IsTVSChainRecurrentPt T x}` of `T : X →L[𝕜] X`. -/
def tvsChainRecurrentSet (T : X →L[𝕜] X) : Set X := {x : X | IsTVSChainRecurrentPt T x}

/-- Definitional equality unfolding `tvsChainRecurrentSet`. -/
lemma tvsChainRecurrentSet_def (T : X →L[𝕜] X) :
    tvsChainRecurrentSet T = {x : X | IsTVSChainRecurrentPt T x} := rfl

/-- Membership characterization for `tvsChainRecurrentSet`. -/
@[simp, grind =] lemma mem_tvsChainRecurrentSet_iff {T : X →L[𝕜] X} {x : X} :
    x ∈ tvsChainRecurrentSet T ↔ IsTVSChainRecurrentPt T x := Iff.rfl

/-- A continuous linear operator `T : X →L[𝕜] X` is chain recurrent if every vector in `X` belongs
to `tvsChainRecurrentSet T`. -/
def IsTVSChainRecurrent (T : X →L[𝕜] X) : Prop := tvsChainRecurrentSet T = Set.univ

/-- Propositional equality unfolding `IsTVSChainRecurrent`. -/
lemma isTVSChainRecurrent_def (T : X →L[𝕜] X) :
    IsTVSChainRecurrent T = (tvsChainRecurrentSet T = Set.univ) := rfl

/-- Equivalence characterizing `IsTVSChainRecurrent`. -/
@[simp, grind =] lemma isTVSChainRecurrent_iff {T : X →L[𝕜] X} :
    IsTVSChainRecurrent T ↔ tvsChainRecurrentSet T = Set.univ := Iff.rfl

/-- Pointwise characterization of `IsTVSChainRecurrent`. -/
lemma isTVSChainRecurrent_iff_forall (T : X →L[𝕜] X) :
    IsTVSChainRecurrent T ↔ ∀ x : X, IsTVSChainRecurrentPt T x := Set.eq_univ_iff_forall

/-- Zero is chain recurrent for every continuous linear endomorphism `T : X →L[𝕜] X`. -/
lemma zero_mem_tvsChainRecurrentSet (T : X →L[𝕜] X) : (0 : X) ∈ tvsChainRecurrentSet T := by
  intro U hU; refine ⟨1, fun _ ↦ 0, ⟨⟨le_rfl, fun _ _ ↦ ?_⟩, rfl⟩, rfl⟩
  dsimp only; rw [map_zero, sub_self]; exact mem_of_mem_nhds hU

/-- Every periodic point of `T : X →L[𝕜] X` belongs to `tvsChainRecurrentSet T`. -/
theorem periodicPts_subset_tvsChainRecurrentSet (T : X →L[𝕜] X) :
    Function.periodicPts ⇑T ⊆ tvsChainRecurrentSet T := by
  rintro x ⟨k, hk, hper⟩ U hU
  refine ⟨k, fun j ↦ (T ^ j) x, ⟨⟨hk, fun j _ ↦ ?_⟩, ?_⟩, rfl⟩
  · dsimp only; rw [pow_succ', clm_mul_apply, sub_self]; exact mem_of_mem_nhds hU
  · change (T ^ k) x = x; rwa [Dynamics.clm_pow_apply_eq_iterate]

/-- Forward invariance of `tvsChainRecurrentSet T` under `T`. -/
theorem mapsTo_tvsChainRecurrentSet (T : X →L[𝕜] X) :
    Set.MapsTo ⇑T (tvsChainRecurrentSet T) (tvsChainRecurrentSet T) := by
  intro x hx U hU
  obtain ⟨k, z, ⟨⟨hk, hch⟩, hzk⟩, hz0⟩ :=
    hx (T ⁻¹' U) (T.continuous.continuousAt (by simpa using hU))
  exact ⟨k, fun j ↦ T (z j), ⟨⟨hk, fun j hj ↦ by dsimp only; rw [← map_sub]; exact hch j hj⟩,
    by dsimp only; rw [hzk]⟩, by dsimp only; rw [hz0]⟩

end Defs

section UniformBridge

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [IsUniformAddGroup X]

/-- On a uniform additive group, `IsTVSChainRecurrentPt T x` coincides with uniform-space chain
recurrence `Dynamics.IsChainRecurrentPt ⇑T x`. -/
theorem isTVSChainRecurrentPt_iff_isChainRecurrentPt (T : X →L[𝕜] X) (x : X) :
    IsTVSChainRecurrentPt T x ↔ Dynamics.IsChainRecurrentPt ⇑T x := by
  have hbasis : (𝓤 X).HasBasis (fun V : Set X ↦ V ∈ 𝓝 (0 : X))
      (fun V ↦ {p : X × X | p.2 - p.1 ∈ V}) := by
    rw [uniformity_eq_comap_nhds_zero]; exact (𝓝 (0 : X)).basis_sets.comap _
  refine ⟨fun hx E hE ↦ ?_, fun hx U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVE⟩ := hbasis.mem_iff.mp hE
    obtain ⟨k, z, ⟨⟨hk, hch⟩, hzk⟩, hz0⟩ :=
      hx (Neg.neg ⁻¹' V) (continuous_neg.continuousAt (by simpa using hV))
    refine ⟨k, hk, fun j ↦ z j.1, hz0, by simp [Fin.val_last, hzk, hz0], fun i ↦ hVE ?_⟩
    simp only [Set.mem_ofPred_eq, Fin.val_succ, Fin.val_castSucc]
    have hmem : -(T (z i.1) - z (i.1 + 1)) ∈ V := hch i.1 i.2
    rwa [neg_sub] at hmem
  · have hnegU : Neg.neg ⁻¹' U ∈ 𝓝 (0 : X) := continuous_neg.continuousAt (by simpa using hU)
    obtain ⟨k, hk, s, hs0, hsk, hsstep⟩ := hx _ (hbasis.mem_of_mem hnegU)
    let z : ℕ → X := fun j ↦ if hj : j ≤ k then s ⟨j, Nat.lt_succ_of_le hj⟩ else x
    have hz0 : z 0 = x := by simp [z, hs0]
    have hzk : z k = x := by simp only [z, le_rfl, ↓reduceDIte]; exact hsk
    refine ⟨k, z, ⟨⟨hk, fun j hj ↦ ?_⟩, hzk.trans hz0.symm⟩, hz0⟩
    simp only [z, le_of_lt hj, show j + 1 ≤ k from hj, ↓reduceDIte]
    have hmem : -(s ⟨j + 1, Nat.lt_succ_of_le hj⟩ -
        T (s ⟨j, Nat.lt_succ_of_le (le_of_lt hj)⟩)) ∈ U := hsstep ⟨j, hj⟩
    rwa [neg_sub] at hmem

/-- On a uniform additive group, `tvsChainRecurrentSet T` equals `Dynamics.chainRecurrentSet ⇑T`. -/
theorem tvsChainRecurrentSet_eq_chainRecurrentSet (T : X →L[𝕜] X) :
    tvsChainRecurrentSet T = Dynamics.chainRecurrentSet ⇑T :=
  Set.ext (isTVSChainRecurrentPt_iff_isChainRecurrentPt T)

end UniformBridge

/-- A self-map `f : Y → Y` on a topological space is Devaney chaotic if `f` is topologically
transitive and its periodic points are dense in `Y`. -/
def IsDevaneyChaotic {Y : Type*} [TopologicalSpace Y] (f : Y → Y) : Prop :=
  Dynamics.IsTopologicallyTransitive f ∧ Dense (Function.periodicPts f)

/-- Propositional equality unfolding `IsDevaneyChaotic`. -/
lemma isDevaneyChaotic_def {Y : Type*} [TopologicalSpace Y] (f : Y → Y) :
    IsDevaneyChaotic f =
      (Dynamics.IsTopologicallyTransitive f ∧ Dense (Function.periodicPts f)) := rfl

/-- Equivalence characterizing `IsDevaneyChaotic`. -/
@[simp, grind =] lemma isDevaneyChaotic_iff {Y : Type*} [TopologicalSpace Y] {f : Y → Y} :
    IsDevaneyChaotic f ↔
      Dynamics.IsTopologicallyTransitive f ∧ Dense (Function.periodicPts f) := Iff.rfl

end TVSChainRecurrenceAndDevaney

/-! ### 2. Subspace Structure, Chain Concatenation, and Topological Mixing -/

section SubspaceAndConcatenation

private lemma cycle_mod_step {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} {U : Set X} {k : ℕ} {z : ℕ → X}
    (hcyc : IsTVSCycle T U k z) (j : ℕ) :
    T (z (j % k)) - z ((j + 1) % k) ∈ U := by
  obtain ⟨⟨hk, hch⟩, hzk⟩ := hcyc
  have hr_lt : j % k < k := Nat.mod_lt j hk
  by_cases hr1 : j % k + 1 < k
  · have hj_eq : j + 1 = (j % k + 1) + k * (j / k) := by have := Nat.mod_add_div j k; omega
    rw [hj_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]; exact hch (j % k) hr_lt
  · have hr_eq : j % k + 1 = k := by omega
    have hmod : (j + 1) % k = 0 := Nat.mod_eq_zero_of_dvd ⟨j / k + 1, by
      have := Nat.mod_add_div j k
      calc j + 1 = (j % k + 1) + k * (j / k) := by omega
        _ = k * (j / k + 1) := by rw [hr_eq]; ring⟩
    have h0_eq : z 0 = z (j % k + 1) := by rw [hr_eq, hzk]
    rw [hmod, h0_eq]; exact hch (j % k) hr_lt

private lemma isTVSChain_append {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} {U : Set X} {k₁ k₂ : ℕ} {x₁ x₂ : ℕ → X}
    (h₁ : IsTVSChain T U k₁ x₁) (h₂ : IsTVSChain T U k₂ x₂) (hjoin : x₁ k₁ = x₂ 0) :
    IsTVSChain T U (k₁ + k₂) (fun j ↦ if j < k₁ then x₁ j else x₂ (j - k₁)) := by
  obtain ⟨hk₁, hch₁⟩ := h₁; obtain ⟨hk₂, hch₂⟩ := h₂
  refine ⟨by omega, fun j hj ↦ ?_⟩
  by_cases hlt : j < k₁
  · by_cases hlt1 : j + 1 < k₁
    · simp only [hlt, hlt1, ↓reduceIte]; exact hch₁ j hlt
    · have hj1 : j + 1 = k₁ := by omega
      have hleft : (if j < k₁ then x₁ j else x₂ (j - k₁)) = x₁ j := ite_eq_left hlt
      have hright : (if j + 1 < k₁ then x₁ (j + 1) else x₂ (j + 1 - k₁)) = x₁ (j + 1) := by
        rw [ite_eq_right hlt1, hj1, Nat.sub_self, ← hjoin]
      dsimp only; rw [hleft, hright]; exact hch₁ j hlt
  · simp only [hlt, show ¬ j + 1 < k₁ by omega, ↓reduceIte,
      show j + 1 - k₁ = (j - k₁) + 1 by omega]
    exact hch₂ (j - k₁) (by omega)

section SubmoduleDefs

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- Closedness of `tvsChainRecurrentSet T` on any topological additive group. -/
theorem isClosed_tvsChainRecurrentSet [IsTopologicalAddGroup X] (T : X →L[𝕜] X) :
    IsClosed (tvsChainRecurrentSet T) := by
  rw [← closure_subset_iff_isClosed]; intro x hx U hU
  obtain ⟨V, hV, hVV⟩ := exists_nhds_zero_half hU
  obtain ⟨W, hW, hWW⟩ := exists_nhds_zero_half hV
  have h0W : (0 : X) ∈ W := mem_of_mem_nhds hW
  have h1 : (fun y : X ↦ y - x) ⁻¹' W ∈ 𝓝 x :=
    (continuous_id.sub continuous_const).continuousAt (by simpa using hW)
  have h2 : (fun y : X ↦ T x - T y) ⁻¹' W ∈ 𝓝 x :=
    (continuous_const.sub T.continuous).continuousAt (by simpa using hW)
  obtain ⟨y, ⟨hyx, hTxy⟩, hyCR⟩ := mem_closure_iff_nhds.mp hx _ (Filter.inter_mem h1 h2)
  obtain ⟨k, z, ⟨⟨hk, hch⟩, hzk⟩, hz0⟩ := hyCR W hW
  let z' : ℕ → X := fun j ↦ if j = 0 ∨ j = k then x else z j
  refine ⟨k, z', ⟨⟨hk, fun j hj ↦ ?_⟩, by simp [z']⟩, by simp [z']⟩
  have hterm1 : T (z' j) - T (z j) ∈ W := by
    by_cases hj0 : j = 0
    · simp only [z', hj0, true_or, ↓reduceIte, hz0]; exact hTxy
    · simp only [z', hj0, Nat.ne_of_lt hj, or_self, ↓reduceIte, sub_self]; exact h0W
  have hterm3 : z (j + 1) - z' (j + 1) ∈ V := by
    have hw : z (j + 1) - z' (j + 1) ∈ W := by
      by_cases hj1k : j + 1 = k
      · simp only [z', hj1k, or_true, ↓reduceIte, hzk, hz0]; exact hyx
      · simp only [z', Nat.succ_ne_zero j, hj1k, or_self, ↓reduceIte, sub_self]; exact h0W
    simpa using hWW _ hw _ h0W
  have hdecomp : T (z' j) - z' (j + 1) =
      ((T (z' j) - T (z j)) + (T (z j) - z (j + 1))) + (z (j + 1) - z' (j + 1)) := by abel
  rw [hdecomp]; exact hVV _ (hWW _ hterm1 _ (hch j hj)) _ hterm3

/-- Every nonwandering point of `T : X →L[𝕜] X` on a topological additive group belongs to
`tvsChainRecurrentSet T`. -/
theorem nonwanderingSet_subset_tvsChainRecurrentSet [IsTopologicalAddGroup X] (T : X →L[𝕜] X) :
    Dynamics.nonwanderingSet ⇑T ⊆ tvsChainRecurrentSet T := by
  let _ : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have _ : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  rw [tvsChainRecurrentSet_eq_chainRecurrentSet]
  exact Dynamics.nonwanderingSet_subset_chainRecurrentSet T.continuous

private lemma add_mem_tvsChainRecurrentSet [ContinuousAdd X] (T : X →L[𝕜] X) {x y : X}
    (hx : x ∈ tvsChainRecurrentSet T) (hy : y ∈ tvsChainRecurrentSet T) :
    x + y ∈ tvsChainRecurrentSet T := by
  intro U hU; obtain ⟨W, hW, hWW⟩ := exists_nhds_zero_half hU
  obtain ⟨k₁, z₁, hcyc₁, hz₁0⟩ := hx W hW; obtain ⟨k₂, z₂, hcyc₂, hz₂0⟩ := hy W hW
  let w : ℕ → X := fun j ↦ z₁ (j % k₁) + z₂ (j % k₂)
  have hw0 : w 0 = x + y := by simp [w, hz₁0, hz₂0]
  have hwk : w (k₁ * k₂) = x + y := by simp [w, Nat.mul_mod_right, Nat.mul_mod_left, hz₁0, hz₂0]
  refine ⟨k₁ * k₂, w, ⟨⟨Nat.mul_pos hcyc₁.1.1 hcyc₂.1.1, fun j _ ↦ ?_⟩, hwk.trans hw0.symm⟩, hw0⟩
  have hdecomp : T (w j) - w (j + 1) =
      (T (z₁ (j % k₁)) - z₁ ((j + 1) % k₁)) + (T (z₂ (j % k₂)) - z₂ ((j + 1) % k₂)) := by
    dsimp [w]; rw [map_add]; abel
  rw [hdecomp]; exact hWW _ (cycle_mod_step hcyc₁ j) _ (cycle_mod_step hcyc₂ j)

private lemma smul_mem_tvsChainRecurrentSet [ContinuousConstSMul 𝕜 X] (T : X →L[𝕜] X) (c : 𝕜)
    {x : X} (hx : x ∈ tvsChainRecurrentSet T) : c • x ∈ tvsChainRecurrentSet T := by
  intro U hU
  obtain ⟨k, z, ⟨⟨hk, hch⟩, hzk⟩, hz0⟩ :=
    hx ((c • ·) ⁻¹' U) ((continuous_const_smul c).continuousAt (by simpa using hU))
  exact ⟨k, fun j ↦ c • z j,
    ⟨⟨hk, fun j hj ↦ by dsimp only; rw [map_smul, ← smul_sub]; exact hch j hj⟩,
      by dsimp only; rw [hzk]⟩, by dsimp only; rw [hz0]⟩

/-- The chain-recurrent submodule `CR(T)` of a continuous linear operator `T : X →L[𝕜] X`. -/
def chainRecurrentSubmodule [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] (T : X →L[𝕜] X) :
    Submodule 𝕜 X where
  carrier := tvsChainRecurrentSet T
  zero_mem' := by exact zero_mem_tvsChainRecurrentSet T
  add_mem' hx hy := by exact add_mem_tvsChainRecurrentSet T hx hy
  smul_mem' c _ hx := by exact smul_mem_tvsChainRecurrentSet T c hx

/-- Carrier equality for `chainRecurrentSubmodule`. -/
lemma chainRecurrentSubmodule_def [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] (T : X →L[𝕜] X) :
    (chainRecurrentSubmodule T : Set X) = tvsChainRecurrentSet T := rfl

/-- Membership characterization for `chainRecurrentSubmodule`. -/
@[simp, grind =] lemma mem_chainRecurrentSubmodule_iff [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    {T : X →L[𝕜] X} {x : X} : x ∈ chainRecurrentSubmodule T ↔ IsTVSChainRecurrentPt T x := Iff.rfl

/-- Restriction `T|_{CR(T)}` of `T : X →L[𝕜] X` to `chainRecurrentSubmodule T`. -/
def restrictChainRecurrent [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] (T : X →L[𝕜] X) :
    chainRecurrentSubmodule T →L[𝕜] chainRecurrentSubmodule T where
  toFun x := ⟨T x.1, by exact mapsTo_tvsChainRecurrentSet T x.2⟩
  map_add' x y := by exact Subtype.ext (map_add T x.1 y.1)
  map_smul' c x := by exact Subtype.ext (map_smul T c x.1)
  cont := by exact (T.continuous.comp continuous_subtype_val).subtype_mk _

/-- Definitional characterization of `restrictChainRecurrent` via coercion to `X`. -/
lemma restrictChainRecurrent_def [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] (T : X →L[𝕜] X)
    (x : chainRecurrentSubmodule T) : (restrictChainRecurrent T x : X) = T (x : X) := rfl

/-- Coercing `restrictChainRecurrent T x` to `X` gives `T (x : X)`. -/
@[simp, grind =] lemma coe_restrictChainRecurrent_apply [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    (T : X →L[𝕜] X) (x : chainRecurrentSubmodule T) :
    (restrictChainRecurrent T x : X) = T (x : X) := rfl

/-- Coercing iterated powers of `restrictChainRecurrent T` to `X` gives `(T ^ n) (x : X)`. -/
@[simp, grind =] lemma coe_restrictChainRecurrent_pow_apply [ContinuousAdd X]
    [ContinuousConstSMul 𝕜 X] (T : X →L[𝕜] X) (n : ℕ) (x : chainRecurrentSubmodule T) :
    ((restrictChainRecurrent T ^ n) x : X) = (T ^ n) (x : X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, coe_restrictChainRecurrent_apply, ih, pow_succ', clm_mul_apply]

/-- A vector `y : chainRecurrentSubmodule T` is periodic for `restrictChainRecurrent T` if and only
if `(y : X)` is periodic for `T`. -/
lemma mem_periodicPts_restrictChainRecurrent_iff [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]
    (T : X →L[𝕜] X) (y : chainRecurrentSubmodule T) :
    y ∈ Function.periodicPts ⇑(restrictChainRecurrent T) ↔ (y : X) ∈ Function.periodicPts ⇑T := by
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  change (⇑(restrictChainRecurrent T))^[k] y = y ↔ (⇑T)^[k] (y : X) = (y : X)
  rw [← Dynamics.clm_pow_apply_eq_iterate, ← Dynamics.clm_pow_apply_eq_iterate,
    Subtype.ext_iff, coe_restrictChainRecurrent_pow_apply]

end SubmoduleDefs

section ChainConcatenationAndMixing

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]

omit [IsTopologicalAddGroup X] in
private lemma exists_nat_inv_smul_mem_nhds_zero (x : X) {W : Set X} (hW : W ∈ 𝓝 (0 : X)) :
    ∃ M : ℕ, 1 ≤ M ∧ ((M : 𝕜)⁻¹) • x ∈ W ∧ (-((M : 𝕜)⁻¹)) • x ∈ W := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_id.smul continuous_const).continuousAt (by simpa using hW) :
      (fun c : 𝕜 ↦ c • x) ⁻¹' W ∈ 𝓝 (0 : 𝕜))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hnorm : ‖(((n + 1 : ℕ) : 𝕜)⁻¹)‖ < δ := by
    rw [norm_inv, RCLike.norm_natCast]; simpa [one_div] using hn
  exact ⟨n + 1, by omega, hball (by simpa [dist_zero_right] using hnorm),
    hball (by simpa [dist_zero_right, norm_neg] using hnorm)⟩

private lemma div_mod_succ_of_lt {k j : ℕ} (hk : 1 ≤ k) (hlt : j % k + 1 < k) :
    (j + 1) / k = j / k ∧ (j + 1) % k = j % k + 1 := by
  have hj1 : j + 1 = (j % k + 1) + k * (j / k) := by have := Nat.mod_add_div j k; omega
  exact ⟨by rw [hj1, Nat.add_mul_div_left _ _ hk, Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add],
    by rw [hj1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]⟩

private lemma div_mod_succ_of_eq {k j : ℕ} (hk : 1 ≤ k) (heq : j % k + 1 = k) :
    (j + 1) / k = j / k + 1 ∧ (j + 1) % k = 0 := by
  have hj1 : j + 1 = k * (j / k + 1) := by
    have := Nat.mod_add_div j k
    calc j + 1 = (j % k + 1) + k * (j / k) := by omega
      _ = k * (j / k + 1) := by rw [heq]; ring
  exact ⟨by rw [hj1, Nat.mul_div_right _ hk], by rw [hj1, Nat.mul_mod_right]⟩

private lemma exists_tvsChain_ramp (down : Bool) (T : X →L[𝕜] X) {x : X}
    (hx : x ∈ tvsChainRecurrentSet T) {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    ∃ (p : ℕ) (u : ℕ → X), IsTVSChain T U p u ∧
      u 0 = (if down then x else 0) ∧ u p = (if down then 0 else x) := by
  obtain ⟨V, hV, hVV⟩ := exists_nhds_zero_half hU
  let W : Set X := balancedCore 𝕜 V
  have hW_nhds : W ∈ 𝓝 (0 : X) := balancedCore_mem_nhds_zero (𝕜 := 𝕜) hV
  have hW_bal : Balanced 𝕜 W := balancedCore.balanced V
  have h0W : (0 : X) ∈ W := mem_of_mem_nhds hW_nhds
  obtain ⟨M, hM, hMx_pos, hMx_neg⟩ := exists_nat_inv_smul_mem_nhds_zero (𝕜 := 𝕜) x hW_nhds
  obtain ⟨k, z, ⟨⟨hk, hch⟩, hzk⟩, hz0⟩ := hx W hW_nhds
  have hM_ne : (M : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let γ : ℕ → 𝕜 := fun r ↦ (if down then ((M - r : ℕ) : 𝕜) else (r : 𝕜)) * (M : 𝕜)⁻¹
  let u : ℕ → X := fun j ↦ γ (j / k) • z (j % k)
  have hγ_norm : ∀ r ≤ M, ‖γ r‖ ≤ 1 := fun r hr ↦ by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hle : ‖if down then ((M - r : ℕ) : 𝕜) else (r : 𝕜)‖ ≤ (M : ℝ) := by
      cases down
      · simpa using hr
      · simp
    rw [norm_mul, norm_inv, RCLike.norm_natCast]
    exact (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hM_pos.le)).trans_eq
      (mul_inv_cancel₀ hM_pos.ne')
  refine ⟨M * k, u, ⟨Nat.mul_pos hM hk, fun j hj ↦ ?_⟩, ?_, ?_⟩
  · have hr_lt : j / k < M := (Nat.div_lt_iff_lt_mul hk).mpr hj
    have hi_lt : j % k < k := Nat.mod_lt j hk
    by_cases hi1 : j % k + 1 < k
    · obtain ⟨hd, hm⟩ := div_mod_succ_of_lt hk hi1
      have hstep : T (u j) - u (j + 1) = (γ (j / k) • (T (z (j % k)) - z (j % k + 1))) + 0 := by
        simp only [u, hd, hm, map_smul, smul_sub, add_zero]
      rw [hstep]
      exact hVV _ (balancedCore_subset V (hW_bal.smul_mem (hγ_norm _ hr_lt.le) (hch _ hi_lt)))
        _ (balancedCore_subset V h0W)
    · have hi_eq : j % k + 1 = k := by omega
      obtain ⟨hd, hm⟩ := div_mod_succ_of_eq hk hi_eq
      have hz_end : z (j % k + 1) = x := by rw [hi_eq, hzk, hz0]
      have hstep : T (u j) - u (j + 1) =
          γ (j / k) • (T (z (j % k)) - z (j % k + 1)) + (γ (j / k) - γ (j / k + 1)) • x := by
        simp only [u, hd, hm, hz0, hz_end, map_smul]; rw [smul_sub, sub_smul]; abel
      have hrem : (γ (j / k) - γ (j / k + 1)) • x ∈ W := by
        cases down
        · have hb : γ (j / k) - γ (j / k + 1) = -((M : 𝕜)⁻¹) := by dsimp [γ]; push_cast; ring
          rwa [hb]
        · have ha : γ (j / k) - γ (j / k + 1) = (M : 𝕜)⁻¹ := by
            have hs : M - j / k = (M - (j / k + 1)) + 1 := by omega
            dsimp [γ]; rw [hs, Nat.cast_add, Nat.cast_one]; ring
          rwa [ha]
      rw [hstep]
      exact hVV _ (balancedCore_subset V (hW_bal.smul_mem (hγ_norm _ hr_lt.le) (hch _ hi_lt)))
        _ (balancedCore_subset V hrem)
  · cases down <;> simp [u, γ, mul_inv_cancel₀ hM_ne, hz0]
  · cases down <;> simp [u, γ, Nat.mul_div_left M hk, mul_inv_cancel₀ hM_ne, Nat.mul_mod_left, hz0]

/-- Between any two chain-recurrent vectors `x, y ∈ tvsChainRecurrentSet T` and for every
neighborhood `U ∈ 𝓝 0`, there exists a finite `U`-chain for `T` from `x` to `y`. -/
theorem exists_tvsChain_between_of_mem_chainRecurrentSet (T : X →L[𝕜] X) {x y : X}
    (hx : x ∈ tvsChainRecurrentSet T) (hy : y ∈ tvsChainRecurrentSet T) {U : Set X}
    (hU : U ∈ 𝓝 (0 : X)) :
    ∃ (k : ℕ) (z : ℕ → X), IsTVSChain T U k z ∧ z 0 = x ∧ z k = y := by
  obtain ⟨p, u, hu, hu0, hup⟩ := exists_tvsChain_ramp true T hx hU
  obtain ⟨q, v, hv, hv0, hvq⟩ := exists_tvsChain_ramp false T hy hU
  simp only [↓reduceIte, Bool.false_eq_true] at hu0 hup hv0 hvq
  refine ⟨p + q, fun j ↦ if j < p then u j else v (j - p),
    isTVSChain_append hu hv (hup.trans hv0.symm), by simp [show 0 < p from hu.1, hu0], ?_⟩
  simp [show ¬ p + q < p by omega, hvq]

/-- Every chain-recurrent continuous linear operator with the finite shadowing property on a
topological vector space over `ℝ` or `ℂ` is topologically mixing. -/
theorem isTopologicallyMixing_of_hasFiniteShadowingTVS_of_isTVSChainRecurrent {S : X →L[𝕜] X}
    (hfin : HasFiniteShadowingTVS S) (hcr : IsTVSChainRecurrent S) :
    Dynamics.IsTopologicallyMixing ⇑S := by
  intro A B hAo ⟨a, haA⟩ hBo ⟨b, hbB⟩
  have hV₁ : (fun v : X ↦ a - v) ⁻¹' A ∈ 𝓝 (0 : X) :=
    (continuous_const.sub continuous_id).continuousAt (by simpa using hAo.mem_nhds haA)
  have hV₂ : (fun v : X ↦ b - v) ⁻¹' B ∈ 𝓝 (0 : X) :=
    (continuous_const.sub continuous_id).continuousAt (by simpa using hBo.mem_nhds hbB)
  obtain ⟨U, hU, hshad⟩ := hfin _ (Filter.inter_mem hV₁ hV₂)
  have h0U : (0 : X) ∈ U := mem_of_mem_nhds hU
  obtain ⟨p, u, ⟨hp, hch_u⟩, hu0, hup⟩ :=
    exists_tvsChain_ramp true S (hcr.symm ▸ Set.mem_univ a) hU
  obtain ⟨q, v, ⟨hq, hch_v⟩, hv0, hvq⟩ :=
    exists_tvsChain_ramp false S (hcr.symm ▸ Set.mem_univ b) hU
  simp only [↓reduceIte, Bool.false_eq_true] at hu0 hup hv0 hvq
  refine ⟨p + q, fun n hn ↦ ?_⟩
  let c : ℕ → X := fun j ↦ if j < p then u j else if j ≤ n - q then 0 else v (j - (n - q))
  have hc_chain : IsTVSChain S U n c := by
    refine ⟨by omega, fun j hj ↦ ?_⟩
    by_cases h1 : j + 1 < p
    · have hj_p : j < p := by omega
      simp only [c, hj_p, h1, ↓reduceIte]; exact hch_u j hj_p
    · by_cases h2 : j < p
      · have hj1_eq : j + 1 = p := by omega
        have hle_nq : j + 1 ≤ n - q := by omega
        have hleft : c j = u j := ite_eq_left h2
        have hright : c (j + 1) = u (j + 1) := by
          simp only [c, h1, hle_nq, ↓reduceIte]; rw [hj1_eq, hup]
        rw [hleft, hright]; exact hch_u j h2
      · by_cases h3 : j + 1 ≤ n - q
        · simp only [c, h2, h1, show j ≤ n - q by omega, h3, ↓reduceIte, map_zero, sub_self]
          exact h0U
        · by_cases h4 : j ≤ n - q
          · simp only [c, h2, h1, h4, h3, ↓reduceIte, show j + 1 - (n - q) = 1 by omega, ← hv0]
            exact hch_v 0 hq
          · simp only [c, h2, h1, h4, h3, ↓reduceIte,
              show j + 1 - (n - q) = (j - (n - q)) + 1 by omega]
            exact hch_v (j - (n - q)) (by omega)
  obtain ⟨w, hw⟩ := hshad n c hc_chain
  have hw0 := (hw 0 (Nat.zero_le n)).1
  have hwn := (hw n le_rfl).2
  have hc0 : c 0 = a := by simp [c, show 0 < p from hp, hu0]
  have hcn : c n = b := by
    simp [c, show ¬ n < p by omega, show ¬ n ≤ n - q by omega, show n - (n - q) = q by omega, hvq]
  rw [hc0, pow_zero, one_apply_eq_self] at hw0
  rw [hcn, Dynamics.clm_pow_apply_eq_iterate] at hwn
  exact ⟨(⇑S)^[n] w, ⟨w, by simpa [sub_sub_cancel] using hw0, rfl⟩,
    by simpa [sub_sub_cancel] using hwn⟩

/-- For operators with the finite shadowing property, chain recurrence and topological mixing are
equivalent. -/
theorem isTVSChainRecurrent_iff_isTopologicallyMixing_of_hasFiniteShadowingTVS {S : X →L[𝕜] X}
    (hfin : HasFiniteShadowingTVS S) :
    IsTVSChainRecurrent S ↔ Dynamics.IsTopologicallyMixing ⇑S := by
  refine ⟨isTopologicallyMixing_of_hasFiniteShadowingTVS_of_isTVSChainRecurrent hfin, fun hmix ↦ ?_⟩
  rw [isTVSChainRecurrent_def, ← Set.univ_subset_iff]
  refine Set.Subset.trans (fun x _ ↦ ?_) (nonwanderingSet_subset_tvsChainRecurrentSet S)
  rw [Dynamics.mem_nonwanderingSet_iff, Dynamics.isNonwanderingPt_iff_isOpen]
  intro U hUo hxU
  obtain ⟨N, hN⟩ := hmix U U hUo ⟨x, hxU⟩ hUo ⟨x, hxU⟩
  exact ⟨N + 1, by omega, Set.image_inter_nonempty_iff.mp (hN (N + 1) (Nat.le_add_right N 1))⟩

end ChainConcatenationAndMixing

end SubspaceAndConcatenation

/-! ### 3. Dynamical Consequences of Periodic Shadowing and Generalized Hyperbolicity -/

section PeriodicShadowingConsequences

section NonwanderingRestriction

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- Restriction of `T : X →L[𝕜] X` to its nonwandering set `Dynamics.nonwanderingSet ⇑T`. -/
def restrictNonwandering (T : X →L[𝕜] X) :
    Dynamics.nonwanderingSet ⇑T → Dynamics.nonwanderingSet ⇑T :=
  (Dynamics.mapsTo_nonwanderingSet T.continuous).restrict ⇑T _ _

/-- Definitional characterization of `restrictNonwandering` via coercion to `X`. -/
lemma restrictNonwandering_def (T : X →L[𝕜] X) (x : Dynamics.nonwanderingSet ⇑T) :
    (restrictNonwandering T x : X) = T (x : X) := rfl

/-- Coercing `restrictNonwandering T x` to `X` gives `T (x : X)`. -/
@[simp, grind =] lemma coe_restrictNonwandering_apply (T : X →L[𝕜] X)
    (x : Dynamics.nonwanderingSet ⇑T) : (restrictNonwandering T x : X) = T (x : X) := rfl

private lemma coe_restrictNonwandering_iterate (T : X →L[𝕜] X) (n : ℕ)
    (x : Dynamics.nonwanderingSet ⇑T) :
    ((restrictNonwandering T)^[n] x : X) = (⇑T)^[n] (x : X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_restrictNonwandering_apply,
      ih]

/-- Under `HasPeriodicShadowingTVS T`, the closure of `Function.periodicPts ⇑T` in `X` coincides
with `tvsChainRecurrentSet T`. -/
theorem HasPeriodicShadowingTVS.closure_periodicPts_eq_tvsChainRecurrentSet
    [IsTopologicalAddGroup X] {T : X →L[𝕜] X} (hper : HasPeriodicShadowingTVS T) :
    closure (Function.periodicPts ⇑T) = tvsChainRecurrentSet T := by
  refine Set.Subset.antisymm
    (closure_minimal (periodicPts_subset_tvsChainRecurrentSet T) (isClosed_tvsChainRecurrentSet T))
    fun x hx ↦ mem_closure_iff_nhds.mpr fun A hA ↦ ?_
  have hV : (fun v : X ↦ x - v) ⁻¹' A ∈ 𝓝 (0 : X) :=
    (continuous_const.sub continuous_id).continuousAt (by simpa using hA)
  obtain ⟨U, hU, hshad⟩ := hper.exists_periodicPt_of_cycle hV
  obtain ⟨k, z, hcyc, hz0⟩ := hx U hU
  obtain ⟨a, ha_per, ha_all, _⟩ := hshad k z hcyc
  have ha0 := ha_all 0
  simp only [Nat.zero_mod, hz0, pow_zero, one_apply_eq_self] at ha0
  exact ⟨a, by simpa [sub_sub_cancel] using ha0, ha_per⟩

/-- Under `HasPeriodicShadowingTVS T`, the nonwandering set `Dynamics.nonwanderingSet ⇑T` coincides
with `tvsChainRecurrentSet T`. -/
theorem nonwanderingSet_eq_tvsChainRecurrentSet_of_hasPeriodicShadowingTVS
    [IsTopologicalAddGroup X] {T : X →L[𝕜] X} (hper : HasPeriodicShadowingTVS T) :
    Dynamics.nonwanderingSet ⇑T = tvsChainRecurrentSet T :=
  Set.Subset.antisymm (nonwanderingSet_subset_tvsChainRecurrentSet T)
    (hper.closure_periodicPts_eq_tvsChainRecurrentSet ▸
      Dynamics.closure_periodicPts_subset_nonwanderingSet ⇑T)

/-- Under `HasPeriodicShadowingTVS T`, `Function.periodicPts ⇑(restrictChainRecurrent T)` is dense
in `chainRecurrentSubmodule T`. -/
theorem HasPeriodicShadowingTVS.dense_periodicPts_restrictChainRecurrent
    [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X] {T : X →L[𝕜] X}
    (hper : HasPeriodicShadowingTVS T) :
    Dense (Function.periodicPts ⇑(restrictChainRecurrent T)) := by
  intro y; rw [mem_closure_iff_nhds]; intro B hB
  rw [nhds_induced, Filter.mem_comap] at hB; obtain ⟨A, hA, hAB⟩ := hB
  have hy_cl : (y : X) ∈ closure (Function.periodicPts ⇑T) :=
    hper.closure_periodicPts_eq_tvsChainRecurrentSet.symm ▸ y.2
  obtain ⟨a, haA, ha_per⟩ := mem_closure_iff_nhds.mp hy_cl A hA
  let a_Y : chainRecurrentSubmodule T := ⟨a, periodicPts_subset_tvsChainRecurrentSet T ha_per⟩
  exact ⟨a_Y, hAB haA, (mem_periodicPts_restrictChainRecurrent_iff T a_Y).mpr ha_per⟩

/-- Under `HasPeriodicShadowingTVS T`, the restriction `restrictChainRecurrent T` also has the
periodic shadowing property. -/
theorem HasPeriodicShadowingTVS.restrictChainRecurrent
    [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X] {T : X →L[𝕜] X}
    (hper : HasPeriodicShadowingTVS T) :
    HasPeriodicShadowingTVS (Papers.arxiv_2403_02843.restrictChainRecurrent T) := by
  let S := Papers.arxiv_2403_02843.restrictChainRecurrent T
  intro V_Y hV_Y; rw [nhds_induced, Filter.mem_comap] at hV_Y; obtain ⟨V, hV, hVV_Y⟩ := hV_Y
  obtain ⟨U, hU, hshad⟩ := hper V hV
  refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt (by simpa using hU),
    fun x_Y ⟨k, hk, hper_x⟩ hx_Y ↦ ?_⟩
  obtain ⟨a, ha_per, ha⟩ := hshad (fun j ↦ (x_Y j : X))
    ⟨k, hk, fun j ↦ congrArg Subtype.val (hper_x j)⟩ hx_Y
  let a_Y : chainRecurrentSubmodule T := ⟨a, periodicPts_subset_tvsChainRecurrentSet T ha_per⟩
  refine ⟨a_Y, (mem_periodicPts_restrictChainRecurrent_iff T a_Y).mpr ha_per, fun j ↦ hVV_Y ?_⟩
  change (x_Y j : X) - ((S ^ j) a_Y : X) ∈ V; rw [coe_restrictChainRecurrent_pow_apply]; exact ha j

/-- Under `HasStrictPeriodicShadowingTVS T`, the restriction `restrictChainRecurrent T` also has
the strict periodic shadowing property. -/
theorem HasStrictPeriodicShadowingTVS.restrictChainRecurrent
    [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X] {T : X →L[𝕜] X}
    (hsper : HasStrictPeriodicShadowingTVS T) :
    HasStrictPeriodicShadowingTVS (Papers.arxiv_2403_02843.restrictChainRecurrent T) := by
  let S := Papers.arxiv_2403_02843.restrictChainRecurrent T
  intro V_Y hV_Y; rw [nhds_induced, Filter.mem_comap] at hV_Y; obtain ⟨V, hV, hVV_Y⟩ := hV_Y
  obtain ⟨U, hU, hshad⟩ := hsper V hV
  refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt (by simpa using hU),
    fun k x_Y hk hper_x hx_Y ↦ ?_⟩
  obtain ⟨a, ha_pow, ha⟩ := hshad k (fun j ↦ (x_Y j : X)) hk
    (fun j ↦ congrArg Subtype.val (hper_x j)) hx_Y
  have ha_per : a ∈ Function.periodicPts ⇑T :=
    ⟨k, hk, by change (⇑T)^[k] a = a; rwa [← Dynamics.clm_pow_apply_eq_iterate]⟩
  let a_Y : chainRecurrentSubmodule T := ⟨a, periodicPts_subset_tvsChainRecurrentSet T ha_per⟩
  refine ⟨a_Y, Subtype.ext (by rw [coe_restrictChainRecurrent_pow_apply, ha_pow]),
    fun j ↦ hVV_Y ?_⟩
  change (x_Y j : X) - ((S ^ j) a_Y : X) ∈ V; rw [coe_restrictChainRecurrent_pow_apply]; exact ha j

/-- Under `HasPeriodicShadowingTVS T`, `restrictChainRecurrent T` is chain recurrent. -/
theorem HasPeriodicShadowingTVS.isTVSChainRecurrent_restrictChainRecurrent
    [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X] {T : X →L[𝕜] X}
    (hper : HasPeriodicShadowingTVS T) :
    IsTVSChainRecurrent (Papers.arxiv_2403_02843.restrictChainRecurrent T) := by
  let S := Papers.arxiv_2403_02843.restrictChainRecurrent T
  rw [isTVSChainRecurrent_def, ← Set.univ_subset_iff,
    ← hper.dense_periodicPts_restrictChainRecurrent.closure_eq]
  exact closure_minimal (periodicPts_subset_tvsChainRecurrentSet S)
    (isClosed_tvsChainRecurrentSet S)

end NonwanderingRestriction

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

section TVS

variable [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]

/-- Under `HasPeriodicShadowingTVS T`, the restriction `restrictChainRecurrent T` has the finite
shadowing property. -/
theorem HasPeriodicShadowingTVS.hasFiniteShadowingTVS_restrictChainRecurrent {T : X →L[𝕜] X}
    (hper : HasPeriodicShadowingTVS T) :
    HasFiniteShadowingTVS (Papers.arxiv_2403_02843.restrictChainRecurrent T) := by
  let S := Papers.arxiv_2403_02843.restrictChainRecurrent T
  intro V_Y hV_Y; rw [nhds_induced, Filter.mem_comap] at hV_Y; obtain ⟨V, hV, hVV_Y⟩ := hV_Y
  obtain ⟨U, hU, hshad⟩ := hper.exists_periodicPt_of_cycle hV
  refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt (by simpa using hU),
    fun k x_Y ⟨hk, hch⟩ ↦ ?_⟩
  obtain ⟨m, w, hw, hw0, hwm⟩ :=
    exists_tvsChain_between_of_mem_chainRecurrentSet T (x_Y k).2 (x_Y 0).2 hU
  let z : ℕ → X := fun j ↦ if j < k then (x_Y j : X) else w (j - k)
  have hm_pos : 1 ≤ m := hw.1
  have hz0 : z 0 = (x_Y 0 : X) := by simp [z, show 0 < k from hk]
  have hzk : z (k + m) = (x_Y 0 : X) := by simp [z, show ¬ k + m < k by omega, hwm]
  obtain ⟨a, ha_per, _, ha_lt⟩ := hshad (k + m) z
    ⟨isTVSChain_append ⟨hk, fun j hj ↦ hch j hj⟩ hw hw0.symm, hzk.trans hz0.symm⟩
  let a_Y : chainRecurrentSubmodule T := ⟨a, periodicPts_subset_tvsChainRecurrentSet T ha_per⟩
  refine ⟨a_Y, fun j hj ↦ hVV_Y ?_⟩
  have hz_eq : z j = (x_Y j : X) := by
    by_cases hlt : j < k
    · simp [z, hlt]
    · simp [z, show j = k by omega, hw0]
  have hmem := ha_lt j (by omega); rw [hz_eq] at hmem
  change (x_Y j : X) - ((S ^ j) a_Y : X) ∈ V; rwa [coe_restrictChainRecurrent_pow_apply]

/-- Under `HasPeriodicShadowingTVS T`, `restrictChainRecurrent T` is topologically mixing. -/
theorem HasPeriodicShadowingTVS.isTopologicallyMixing_restrictChainRecurrent {T : X →L[𝕜] X}
    (hper : HasPeriodicShadowingTVS T) :
    Dynamics.IsTopologicallyMixing ⇑(Papers.arxiv_2403_02843.restrictChainRecurrent T) :=
  isTopologicallyMixing_of_hasFiniteShadowingTVS_of_isTVSChainRecurrent
    hper.hasFiniteShadowingTVS_restrictChainRecurrent
    hper.isTVSChainRecurrent_restrictChainRecurrent

/-- Under `HasPeriodicShadowingTVS T`, `restrictChainRecurrent T` is Devaney chaotic. -/
theorem HasPeriodicShadowingTVS.isDevaneyChaotic_restrictChainRecurrent {T : X →L[𝕜] X}
    (hper : HasPeriodicShadowingTVS T) :
    IsDevaneyChaotic ⇑(Papers.arxiv_2403_02843.restrictChainRecurrent T) :=
  ⟨hper.isTopologicallyMixing_restrictChainRecurrent.isTopologicallyTransitive,
    hper.dense_periodicPts_restrictChainRecurrent⟩

/-- Combined dynamical consequences for an operator `T : X →L[𝕜] X` with the periodic shadowing
property: density of periodic points in `CR(T)`, finite and periodic shadowing of `T|_{CR(T)}`, and
topological mixing and Devaney chaos of `T|_{CR(T)}`. -/
theorem HasPeriodicShadowingTVS.periodicShadowing_consequences {T : X →L[𝕜] X}
    (hper : HasPeriodicShadowingTVS T) :
    closure (Function.periodicPts ⇑T) = tvsChainRecurrentSet T ∧
      (HasFiniteShadowingTVS (Papers.arxiv_2403_02843.restrictChainRecurrent T) ∧
        HasPeriodicShadowingTVS (Papers.arxiv_2403_02843.restrictChainRecurrent T)) ∧
      (Dynamics.IsTopologicallyMixing ⇑(Papers.arxiv_2403_02843.restrictChainRecurrent T) ∧
        IsDevaneyChaotic ⇑(Papers.arxiv_2403_02843.restrictChainRecurrent T)) :=
  ⟨hper.closure_periodicPts_eq_tvsChainRecurrentSet,
    ⟨hper.hasFiniteShadowingTVS_restrictChainRecurrent, hper.restrictChainRecurrent⟩,
    ⟨hper.isTopologicallyMixing_restrictChainRecurrent,
      hper.isDevaneyChaotic_restrictChainRecurrent⟩⟩

/-- Combined dynamical consequences for an operator `T : X →L[𝕜] X` with the strict periodic
shadowing property: density of periodic points in `CR(T)`, finite and strict periodic shadowing of
`T|_{CR(T)}`, and topological mixing and Devaney chaos of `T|_{CR(T)}`. -/
theorem HasStrictPeriodicShadowingTVS.periodicShadowing_consequences {T : X →L[𝕜] X}
    (hsper : HasStrictPeriodicShadowingTVS T) :
    closure (Function.periodicPts ⇑T) = tvsChainRecurrentSet T ∧
      (HasFiniteShadowingTVS (Papers.arxiv_2403_02843.restrictChainRecurrent T) ∧
        HasStrictPeriodicShadowingTVS (Papers.arxiv_2403_02843.restrictChainRecurrent T)) ∧
      (Dynamics.IsTopologicallyMixing ⇑(Papers.arxiv_2403_02843.restrictChainRecurrent T) ∧
        IsDevaneyChaotic ⇑(Papers.arxiv_2403_02843.restrictChainRecurrent T)) :=
  have hper := hsper.hasPeriodicShadowingTVS
  ⟨hper.closure_periodicPts_eq_tvsChainRecurrentSet,
    ⟨hper.hasFiniteShadowingTVS_restrictChainRecurrent, hsper.restrictChainRecurrent⟩,
    ⟨hper.isTopologicallyMixing_restrictChainRecurrent,
      hper.isDevaneyChaotic_restrictChainRecurrent⟩⟩

/-- Under `HasPeriodicShadowingTVS T`, the restriction `T|_{Ω(T)}` to the nonwandering set is
topologically mixing. -/
theorem HasPeriodicShadowingTVS.isTopologicallyMixing_restrictNonwandering {T : X →L[𝕜] X}
    (hper : HasPeriodicShadowingTVS T) :
    Dynamics.IsTopologicallyMixing (restrictNonwandering T) := by
  let e : Dynamics.nonwanderingSet ⇑T ≃ₜ chainRecurrentSubmodule T :=
    Homeomorph.setCongr (nonwanderingSet_eq_tvsChainRecurrentSet_of_hasPeriodicShadowingTVS hper)
  intro A B hAo hAne hBo hBne
  obtain ⟨N, hN⟩ := hper.isTopologicallyMixing_restrictChainRecurrent (e '' A) (e '' B)
    (e.isOpenMap A hAo) (hAne.image e) (e.isOpenMap B hBo) (hBne.image e)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨_, ⟨_, ⟨x, hxA, rfl⟩, rfl⟩, y, hyB, hy_eq⟩ := hN n hn
  have hiter : (⇑(Papers.arxiv_2403_02843.restrictChainRecurrent T))^[n] (e x) =
      e ((restrictNonwandering T)^[n] x) := Subtype.ext <| by
    rw [← Dynamics.clm_pow_apply_eq_iterate, coe_restrictChainRecurrent_pow_apply,
      Dynamics.clm_pow_apply_eq_iterate]
    exact (coe_restrictNonwandering_iterate T n x).symm
  rw [hiter] at hy_eq
  exact ⟨(restrictNonwandering T)^[n] x, ⟨x, hxA, rfl⟩, e.injective hy_eq.symm ▸ hyB⟩

/-- Under `HasPeriodicShadowingTVS T`, the restriction `T|_{Ω(T)}` to the nonwandering set is
Devaney chaotic. -/
theorem HasPeriodicShadowingTVS.isDevaneyChaotic_restrictNonwandering {T : X →L[𝕜] X}
    (hper : HasPeriodicShadowingTVS T) :
    IsDevaneyChaotic (restrictNonwandering T) := by
  refine ⟨hper.isTopologicallyMixing_restrictNonwandering.isTopologicallyTransitive, ?_⟩
  let e : chainRecurrentSubmodule T ≃ₜ Dynamics.nonwanderingSet ⇑T :=
    (Homeomorph.setCongr
      (nonwanderingSet_eq_tvsChainRecurrentSet_of_hasPeriodicShadowingTVS hper)).symm
  refine (e.surjective.denseRange.dense_image e.continuous
    hper.dense_periodicPts_restrictChainRecurrent).mono ?_
  rintro _ ⟨y, ⟨k, hk, hky⟩, rfl⟩
  refine ⟨k, hk, Subtype.ext ?_⟩
  rw [coe_restrictNonwandering_iterate]
  have h1 : ((⇑(Papers.arxiv_2403_02843.restrictChainRecurrent T))^[k] y : X) = (y : X) :=
    congrArg Subtype.val hky
  rwa [← Dynamics.clm_pow_apply_eq_iterate, coe_restrictChainRecurrent_pow_apply,
    Dynamics.clm_pow_apply_eq_iterate] at h1

end TVS

/-- Every generalized hyperbolic operator `T : X →L[𝕜] X` on a Hausdorff sequentially complete
locally convex space satisfies:
(a) `closure (Function.periodicPts ⇑T) = tvsChainRecurrentSet T` (and periodic points of
`T|_{CR(T)}` are dense in `CR(T)`);
(b) `T|_{CR(T)}` has the finite shadowing property and the strict periodic shadowing property;
(c) `T|_{CR(T)}` is topologically mixing and Devaney chaotic. -/
theorem IsGenHyperbolic.periodicShadowing_consequences [IsTopologicalAddGroup X]
    [PolynormableSpace 𝕜 X] [T2Space X] [IsSeqComplete X] {T : X →L[𝕜] X}
    (hgh : IsGenHyperbolic T) :
    closure (Function.periodicPts ⇑T) = tvsChainRecurrentSet T ∧
      (HasFiniteShadowingTVS (Papers.arxiv_2403_02843.restrictChainRecurrent T) ∧
        HasStrictPeriodicShadowingTVS (Papers.arxiv_2403_02843.restrictChainRecurrent T)) ∧
      (Dynamics.IsTopologicallyMixing ⇑(Papers.arxiv_2403_02843.restrictChainRecurrent T) ∧
        IsDevaneyChaotic ⇑(Papers.arxiv_2403_02843.restrictChainRecurrent T)) :=
  hgh.hasStrictPeriodicShadowingTVS.periodicShadowing_consequences

end PeriodicShadowingConsequences

end Papers.arxiv_2403_02843
