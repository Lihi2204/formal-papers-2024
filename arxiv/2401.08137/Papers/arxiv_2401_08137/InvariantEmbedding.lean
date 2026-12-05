module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.DiscreteOrbits

import Mathlib.Data.ZMod.Defs
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Invariant-Subset Embeddings and Omega-Transitivity

This module continues `Papers/arxiv-2401.08137/DiscreteOrbits.lean` with the topological embedding
and omega-transitivity results of Section 2.1 (`main.tex` L287–311):

1. **Invariant-subset restrictions and compact dynamical embeddings**:
   the restricted subspace homeomorphism `invariantSetHomeomorph` on any $T$-invariant subset
   $M \subseteq X$ ($T(M) = M$), exact bridges for $\omega$- and $\alpha$-limit sets between $M$
   and $X$, the compact-to-Hausdorff image homeomorphism `compactInjOnHomeomorph`, the conjugate
   induced homeomorphism `inducedImageHomeomorph` on $h(M)$, and the ambient embedding criterion
   `dynamicalEmbedsIn_of_injOn_compact_invariant`.
2. **Omega-transitivity and inverse symmetry on second-countable Baire spaces**:
   `IsOmegaTransitive` ($\exists x,\, \omega_f(x) = X$), its implication to
   `Dynamics.IsPointTransitive`, topological conjugacy invariance, the repaired equivalence
   `isOmegaTransitive_symm_iff` ($T^{-1}$ is omega-transitive iff $T$ is omega-transitive on any
   second-countable Baire space, with zero separation axioms), and the compact pseudometric
   consequence `exists_discreteOmegaLimit_eq_alphaLimit`.
3. **Nontriviality witnesses**:
   positive and negative `[Nontrivial]` witnesses for `IsOmegaTransitive`.

## Main declarations

- `Papers.arxiv_2401_08137.invariantSetHomeomorph`,
  `Papers.arxiv_2401_08137.compactInjOnHomeomorph`,
  `Papers.arxiv_2401_08137.inducedImageHomeomorph`,
  `Papers.arxiv_2401_08137.dynamicalEmbedsIn_of_injOn_compact_invariant`: restricted
  invariant-set homeomorphisms, subtype limit-set bridges, and compact dynamical embeddings.
- `Papers.arxiv_2401_08137.IsOmegaTransitive`,
  `Papers.arxiv_2401_08137.isOmegaTransitive_symm_iff`,
  `Papers.arxiv_2401_08137.exists_discreteOmegaLimit_eq_alphaLimit`: omega-transitivity and its
  inverse equivalence on second-countable Baire spaces.

## Source correspondence

Corresponds to `main.tex` (Section 2.1, L287–311):
- Definition 2.4 (L287–297): `invariantSetHomeomorph`,
  `mem_discreteOmegaLimit_invariantSetHomeomorph_iff`, `mem_alphaLimit_invariantSetHomeomorph_iff`,
  `image_val_discreteOmegaLimit_invariantSetHomeomorph`,
  `image_val_alphaLimit_invariantSetHomeomorph`, `compactInjOnHomeomorph`, `inducedImageHomeomorph`,
  `isTopologicalConjugacy_compactInjOnHomeomorph`, `dynamicalEmbedsIn_of_injOn_compact_invariant`.
- Definition 2.5 & Lemma 2.1 (L298–311): `IsOmegaTransitive`,
  `IsOmegaTransitive.isPointTransitive`, `isOmegaTransitive_symm_iff`,
  `exists_discreteOmegaLimit_eq_alphaLimit` (see `README.md#formalization-notes` and
  `Counterexamples.lean` for the `[SecondCountableTopology X]` requirement in Lemma 2.1).
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set
open scoped Topology

/-! ### Restricted homeomorphisms on invariant subsets and dynamical embeddings -/

section InvariantSubsetsAndEmbeddings

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For an exact $T$-invariant subset $M \subseteq X$ ($T(M) = M$), a point $x \in X$ lies in $M$
if and only if $T(x) \in M$. -/
theorem mem_iff_apply_mem_of_image_eq (T : X ≃ₜ X) {M : Set X} (hM : ⇑T '' M = M) (x : X) :
    x ∈ M ↔ T x ∈ M := by
  constructor
  · intro hx
    rw [← hM]
    exact ⟨x, hx, rfl⟩
  · intro hTx
    rw [← hM] at hTx
    rcases hTx with ⟨z, hz, hz_eq⟩
    rwa [← T.injective hz_eq]

/-- Exact $T$-invariance $T(M) = M$ implies exact inverse invariance $T^{-1}(M) = M$. -/
theorem symm_image_eq_of_image_eq (T : X ≃ₜ X) {M : Set X} (hM : ⇑T '' M = M) :
    ⇑T.symm '' M = M := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_iff_apply_mem_of_image_eq T hM (T.symm y)).mpr (by simpa using hy)
  · intro hx
    exact ⟨T x, (mem_iff_apply_mem_of_image_eq T hM x).mp hx, T.symm_apply_apply x⟩

/-- Restricted self-homeomorphism $M \simeq_t M$ induced by $T : X \simeq_t X$ on a $T$-invariant
subset $M \subseteq X$ satisfying $T(M) = M$. -/
def invariantSetHomeomorph (T : X ≃ₜ X) {M : Set X} (hM : ⇑T '' M = M) : M ≃ₜ M :=
  T.subtype (mem_iff_apply_mem_of_image_eq T hM)

/-- Coercion of `invariantSetHomeomorph T hM x` to the ambient space agrees with `T x`. -/
@[simp, grind =]
lemma coe_invariantSetHomeomorph_apply (T : X ≃ₜ X) {M : Set X} (hM : ⇑T '' M = M) (x : M) :
    ((invariantSetHomeomorph T hM x : M) : X) = T x := (rfl)

/-- Coercion of `(invariantSetHomeomorph T hM).symm x` to the ambient space agrees with
`T.symm x`. -/
@[simp, grind =]
lemma coe_invariantSetHomeomorph_symm_apply (T : X ≃ₜ X) {M : Set X} (hM : ⇑T '' M = M) (x : M) :
    (((invariantSetHomeomorph T hM).symm x : M) : X) = T.symm x := (rfl)

/-- The inverse of `invariantSetHomeomorph T hM` coincides with `invariantSetHomeomorph T.symm` on
$M$. -/
theorem invariantSetHomeomorph_symm (T : X ≃ₜ X) {M : Set X} (hM : ⇑T '' M = M) :
    (invariantSetHomeomorph T hM).symm =
      invariantSetHomeomorph T.symm (symm_image_eq_of_image_eq T hM) := by
  ext x
  rfl

/-- Natural iterates of `invariantSetHomeomorph T hM` coerce to ambient iterates `(⇑T)^[n]`. -/
@[simp]
theorem coe_invariantSetHomeomorph_iterate_apply (T : X ≃ₜ X) {M : Set X} (hM : ⇑T '' M = M)
    (n : ℕ) (x : M) :
    (((⇑(invariantSetHomeomorph T hM))^[n] x : M) : X) = (⇑T)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      coe_invariantSetHomeomorph_apply, ih]

/-- Natural iterates of `(invariantSetHomeomorph T hM).symm` coerce to ambient inverse iterates
`(⇑T.symm)^[n]`. -/
@[simp]
theorem coe_invariantSetHomeomorph_symm_iterate_apply (T : X ≃ₜ X) {M : Set X} (hM : ⇑T '' M = M)
    (n : ℕ) (x : M) :
    (((⇑(invariantSetHomeomorph T hM).symm)^[n] x : M) : X) = (⇑T.symm)^[n] x := by
  rw [invariantSetHomeomorph_symm]
  exact coe_invariantSetHomeomorph_iterate_apply T.symm (symm_image_eq_of_image_eq T hM) n x

/-- Natural group powers of `invariantSetHomeomorph T hM` coerce to `(T ^ n) x`. -/
@[simp]
theorem coe_invariantSetHomeomorph_pow_apply (T : X ≃ₜ X) {M : Set X} (hM : ⇑T '' M = M)
    (n : ℕ) (x : M) :
    (((invariantSetHomeomorph T hM ^ n) x : M) : X) = (T ^ n) x := by
  rw [Dynamics.homeomorph_pow_eq_iterate, Dynamics.homeomorph_pow_eq_iterate,
    coe_invariantSetHomeomorph_iterate_apply]

/-- Integer group powers of `invariantSetHomeomorph T hM` coerce to `(T ^ m) x`. -/
@[simp]
theorem coe_invariantSetHomeomorph_zpow_apply (T : X ≃ₜ X) {M : Set X} (hM : ⇑T '' M = M)
    (m : ℤ) (x : M) :
    (((invariantSetHomeomorph T hM ^ m) x : M) : X) = (T ^ m) x := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Dynamics.homeomorph_zpow_natCast_eq_iterate,
      Dynamics.homeomorph_zpow_natCast_eq_iterate, coe_invariantSetHomeomorph_iterate_apply]
  | negSucc n =>
    have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← Dynamics.homeomorph_symm_zpow_apply, ← Dynamics.homeomorph_symm_zpow_apply,
      Dynamics.homeomorph_zpow_natCast_eq_iterate, Dynamics.homeomorph_zpow_natCast_eq_iterate,
      coe_invariantSetHomeomorph_symm_iterate_apply]

/-- Subspace bridge for $\omega$-limit membership on any $T$-invariant subset $M \subseteq X$:
for $x, y \in M$, $(y : X) \in \omega^T(x)$ in $X$ iff $y \in \omega^{T|_M}(x)$ in $M$. -/
theorem mem_discreteOmegaLimit_invariantSetHomeomorph_iff (T : X ≃ₜ X) {M : Set X}
    (hM : ⇑T '' M = M) (x y : M) :
    (y : X) ∈ Dynamics.discreteOmegaLimit ⇑T (x : X) ↔
      y ∈ Dynamics.discreteOmegaLimit ⇑(invariantSetHomeomorph T hM) x := by
  rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt,
    Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt]
  have hcomp : (fun n : ℕ ↦ (⇑T)^[n] (x : X)) =
      Subtype.val ∘ fun n : ℕ ↦ (⇑(invariantSetHomeomorph T hM))^[n] x := by
    ext n
    exact (coe_invariantSetHomeomorph_iterate_apply T hM n x).symm
  have hind : Topology.IsInducing (Subtype.val : M → X) := Topology.IsInducing.subtypeVal
  rw [hcomp, MapClusterPt, ← Filter.map_map, ← MapClusterPt, hind.mapClusterPt_iff,
    ← MapClusterPt]

/-- Subspace bridge for $\alpha$-limit membership on any $T$-invariant subset $M \subseteq X$:
for $x, y \in M$, $(y : X) \in \alpha^T(x)$ in $X$ iff $y \in \alpha^{T|_M}(x)$ in $M$. -/
theorem mem_alphaLimit_invariantSetHomeomorph_iff (T : X ≃ₜ X) {M : Set X}
    (hM : ⇑T '' M = M) (x y : M) :
    (y : X) ∈ alphaLimit T (x : X) ↔ y ∈ alphaLimit (invariantSetHomeomorph T hM) x := by
  rw [alphaLimit_def T (x : X), alphaLimit_def (invariantSetHomeomorph T hM) x,
    invariantSetHomeomorph_symm T hM]
  exact mem_discreteOmegaLimit_invariantSetHomeomorph_iff T.symm
    (symm_image_eq_of_image_eq T hM) x y

/-- For a closed $T$-invariant subset $M \subseteq X$ and $x \in M$, pushing forward
$\omega^{T|_M}(x)$ to $X$ recovers $\omega^T(x)$ identically. -/
theorem image_val_discreteOmegaLimit_invariantSetHomeomorph (T : X ≃ₜ X) {M : Set X}
    (hM : ⇑T '' M = M) (hM_closed : IsClosed M) (x : M) :
    Subtype.val '' Dynamics.discreteOmegaLimit ⇑(invariantSetHomeomorph T hM) x =
      Dynamics.discreteOmegaLimit ⇑T (x : X) := by
  ext z
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_discreteOmegaLimit_invariantSetHomeomorph_iff T hM x y).mpr hy
  · intro hz
    have hinv : Dynamics.IsClosedInvariant ⇑T M :=
      ⟨hM_closed, fun w hw ↦ (mem_iff_apply_mem_of_image_eq T hM w).mp hw⟩
    have hzM : z ∈ M :=
      (discreteOmegaLimit_subset_closure_forwardOrbit ⇑T (x : X)).trans
        (hinv.forwardOrbitClosure_subset x.2) hz
    exact ⟨⟨z, hzM⟩, (mem_discreteOmegaLimit_invariantSetHomeomorph_iff T hM x ⟨z, hzM⟩).mp hz, rfl⟩

/-- For a closed $T$-invariant subset $M \subseteq X$ and $x \in M$, pushing forward
$\alpha^{T|_M}(x)$ to $X$ recovers $\alpha^T(x)$ identically. -/
theorem image_val_alphaLimit_invariantSetHomeomorph (T : X ≃ₜ X) {M : Set X}
    (hM : ⇑T '' M = M) (hM_closed : IsClosed M) (x : M) :
    Subtype.val '' alphaLimit (invariantSetHomeomorph T hM) x = alphaLimit T (x : X) := by
  rw [alphaLimit_def T (x : X), alphaLimit_def (invariantSetHomeomorph T hM) x,
    invariantSetHomeomorph_symm T hM]
  exact image_val_discreteOmegaLimit_invariantSetHomeomorph T.symm
    (symm_image_eq_of_image_eq T hM) hM_closed x

/-- Homeomorphism $M \simeq_t h(M)$ induced by a map $h : X \to Y$ that is continuous and injective
on a compact subset $M \subseteq X$ into a Hausdorff space $Y$. -/
noncomputable def compactInjOnHomeomorph [T2Space Y] {M : Set X} (hM_comp : IsCompact M)
    {h : X → Y} (hh_cont : ContinuousOn h M) (hh_inj : Set.InjOn h M) : M ≃ₜ h '' M := by
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hM_comp
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn h M hh_inj)
    ((continuousOn_iff_continuous_domRestrict.mp hh_cont).subtype_mk fun x ↦ ⟨x.1, x.2, rfl⟩)

/-- Coercion of `compactInjOnHomeomorph` to the target space $Y$ evaluates to $h(x)$. -/
@[simp, grind =]
lemma coe_compactInjOnHomeomorph_apply [T2Space Y] {M : Set X} (hM_comp : IsCompact M)
    {h : X → Y} (hh_cont : ContinuousOn h M) (hh_inj : Set.InjOn h M) (x : M) :
    ((compactInjOnHomeomorph hM_comp hh_cont hh_inj x : h '' M) : Y) = h x := (rfl)

/-- Evaluation of `(compactInjOnHomeomorph ...).symm` on an image point `h x` for `x ∈ M`. -/
@[simp]
lemma compactInjOnHomeomorph_symm_apply [T2Space Y] {M : Set X} (hM_comp : IsCompact M)
    {h : X → Y} (hh_cont : ContinuousOn h M) (hh_inj : Set.InjOn h M) {x : X} (hx : x ∈ M) :
    (compactInjOnHomeomorph hM_comp hh_cont hh_inj).symm ⟨h x, ⟨x, hx, rfl⟩⟩ = ⟨x, hx⟩ :=
  (compactInjOnHomeomorph hM_comp hh_cont hh_inj).injective (Subtype.ext (by simp))

/-- Induced self-homeomorphism on the compact image $h(M) \subseteq Y$ obtained by transporting
`invariantSetHomeomorph T hM_inv` across `compactInjOnHomeomorph`. -/
noncomputable def inducedImageHomeomorph [T2Space Y] (T : X ≃ₜ X) {M : Set X}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M) {h : X → Y}
    (hh_cont : ContinuousOn h M) (hh_inj : Set.InjOn h M) : (h '' M) ≃ₜ (h '' M) :=
  (compactInjOnHomeomorph hM_comp hh_cont hh_inj).symm.trans
    ((invariantSetHomeomorph T hM_inv).trans (compactInjOnHomeomorph hM_comp hh_cont hh_inj))

/-- Pointwise evaluation of `inducedImageHomeomorph` on $h(x)$ for $x \in M$. -/
@[simp]
theorem coe_inducedImageHomeomorph_apply [T2Space Y] (T : X ≃ₜ X) {M : Set X}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M) {h : X → Y}
    (hh_cont : ContinuousOn h M) (hh_inj : Set.InjOn h M) {x : X} (hx : x ∈ M) :
    ((inducedImageHomeomorph T hM_inv hM_comp hh_cont hh_inj ⟨h x, ⟨x, hx, rfl⟩⟩ : h '' M) : Y) =
      h (T x) := by
  change ((compactInjOnHomeomorph hM_comp hh_cont hh_inj
    (invariantSetHomeomorph T hM_inv
      ((compactInjOnHomeomorph hM_comp hh_cont hh_inj).symm ⟨h x, ⟨x, hx, rfl⟩⟩)) : h '' M) : Y) =
    h (T x)
  rw [compactInjOnHomeomorph_symm_apply hM_comp hh_cont hh_inj hx, coe_compactInjOnHomeomorph_apply,
    coe_invariantSetHomeomorph_apply]

/-- `compactInjOnHomeomorph` is a topological conjugacy from $T|_M$ to `inducedImageHomeomorph` on
$h(M)$, without requiring an ambient extension of the dynamics to all of $Y$. -/
theorem isTopologicalConjugacy_compactInjOnHomeomorph [T2Space Y] (T : X ≃ₜ X) {M : Set X}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M) {h : X → Y}
    (hh_cont : ContinuousOn h M) (hh_inj : Set.InjOn h M) :
    (compactInjOnHomeomorph hM_comp hh_cont hh_inj).IsTopologicalConjugacy
      ⇑(invariantSetHomeomorph T hM_inv)
      ⇑(inducedImageHomeomorph T hM_inv hM_comp hh_cont hh_inj) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  rintro ⟨x, hx⟩
  apply Subtype.ext
  change h (T x) =
    ((inducedImageHomeomorph T hM_inv hM_comp hh_cont hh_inj ⟨h x, ⟨x, hx, rfl⟩⟩ : h '' M) : Y)
  exact (coe_inducedImageHomeomorph_apply T hM_inv hM_comp hh_cont hh_inj hx).symm

/-- Topological conjugacy between $T|_M$ and the induced homeomorphism on $h(M)$. -/
theorem isTopologicallyConjugate_invariantSetHomeomorph_inducedImageHomeomorph [T2Space Y]
    (T : X ≃ₜ X) {M : Set X} (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M) {h : X → Y}
    (hh_cont : ContinuousOn h M) (hh_inj : Set.InjOn h M) :
    Dynamics.IsTopologicallyConjugate ⇑(invariantSetHomeomorph T hM_inv)
      ⇑(inducedImageHomeomorph T hM_inv hM_comp hh_cont hh_inj) :=
  Dynamics.isTopologicallyConjugate_iff.mpr
    ⟨compactInjOnHomeomorph hM_comp hh_cont hh_inj,
      isTopologicalConjugacy_compactInjOnHomeomorph T hM_inv hM_comp hh_cont hh_inj⟩

/-- Integer-iterate equivariance `(inducedImageHomeomorph ... ^ k) (h x) = h ((T ^ k) x)` for all
$k \in \mathbb{Z}$ and $x \in M$. -/
theorem coe_inducedImageHomeomorph_zpow_apply [T2Space Y] (T : X ≃ₜ X) {M : Set X}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M) {h : X → Y}
    (hh_cont : ContinuousOn h M) (hh_inj : Set.InjOn h M) (k : ℤ) {x : X} (hx : x ∈ M) :
    (((inducedImageHomeomorph T hM_inv hM_comp hh_cont hh_inj ^ k)
      ⟨h x, ⟨x, hx, rfl⟩⟩ : h '' M) : Y) = h ((T ^ k) x) := by
  have hconj := isTopologicalConjugacy_compactInjOnHomeomorph T hM_inv hM_comp hh_cont hh_inj
  have hzpow := Dynamics.semiconj_homeomorph_zpow (e := (compactInjOnHomeomorph hM_comp hh_cont
    hh_inj).toEquiv) (Homeomorph.isTopologicalConjugacy_iff.mp hconj) k ⟨x, hx⟩
  have hval : (((inducedImageHomeomorph T hM_inv hM_comp hh_cont hh_inj ^ k)
      (compactInjOnHomeomorph hM_comp hh_cont hh_inj ⟨x, hx⟩) : h '' M) : Y) =
      ((compactInjOnHomeomorph hM_comp hh_cont hh_inj
        ((invariantSetHomeomorph T hM_inv ^ k) ⟨x, hx⟩) : h '' M) : Y) :=
    congrArg Subtype.val hzpow.symm
  rw [coe_compactInjOnHomeomorph_apply, coe_invariantSetHomeomorph_zpow_apply] at hval
  exact hval

/-- Compact invariant dynamical embedding criterion: if $M \subseteq X$ is compact and satisfies
$T(M) = M$, $Y$ is Hausdorff, $h : X \to Y$ is continuous and injective on $M$, and $g : Y \to Y$
intertwines $T$ and $g$ on $M$, then $(M, T|_M)$ embeds dynamically in $(Y, g)$. -/
theorem dynamicalEmbedsIn_of_injOn_compact_invariant [T2Space Y] (T : X ≃ₜ X) {M : Set X}
    (hM_inv : ⇑T '' M = M) (hM_comp : IsCompact M) {h : X → Y}
    (hh_cont : ContinuousOn h M) (hh_inj : Set.InjOn h M) {g : Y → Y}
    (hg : ∀ x ∈ M, h (T x) = g (h x)) :
    Dynamics.DynamicalEmbedsIn ⇑(invariantSetHomeomorph T hM_inv) g := by
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hM_comp
  exact Dynamics.dynamicalEmbedsIn_of_continuous_injective_equivariant
    (φ := M.domRestrict h) (continuousOn_iff_continuous_domRestrict.mp hh_cont)
    (fun x₁ x₂ hx ↦ Subtype.ext (hh_inj x₁.2 x₂.2 hx)) fun x ↦ hg x.1 x.2

end InvariantSubsetsAndEmbeddings

/-! ### Omega-transitivity and inverse symmetry on second-countable Baire spaces -/

section OmegaTransitivity

/-- A map $f : X \to X$ is omega-transitive if there exists a point $x \in X$ whose discrete
$\omega$-limit set $\omega_f(x)$ equals the entire space $X$. -/
def IsOmegaTransitive {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  ∃ x : X, Dynamics.discreteOmegaLimit f x = Set.univ

/-- Definitional unfolding of `IsOmegaTransitive`. -/
lemma isOmegaTransitive_def {X : Type*} [TopologicalSpace X] (f : X → X) :
    IsOmegaTransitive f = ∃ x : X, Dynamics.discreteOmegaLimit f x = Set.univ := (rfl)

/-- Characterization of `IsOmegaTransitive`. -/
@[simp, grind =]
lemma isOmegaTransitive_iff {X : Type*} [TopologicalSpace X] {f : X → X} :
    IsOmegaTransitive f ↔ ∃ x : X, Dynamics.discreteOmegaLimit f x = Set.univ := Iff.rfl

/-- Every space admitting an omega-transitive self-map is nonempty. -/
theorem IsOmegaTransitive.nonempty {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : IsOmegaTransitive f) : Nonempty X := by
  rcases isOmegaTransitive_iff.mp hf with ⟨x, _⟩
  exact ⟨x⟩

/-- Every omega-transitive self-map is point-transitive (`Dynamics.IsPointTransitive`). -/
theorem IsOmegaTransitive.isPointTransitive {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : IsOmegaTransitive f) : Dynamics.IsPointTransitive f := by
  rcases isOmegaTransitive_iff.mp hf with ⟨x, hx⟩
  refine Dynamics.isPointTransitive_iff.mpr ⟨x, Dynamics.isTransitivePoint_iff.mpr ?_⟩
  rw [dense_iff_closure_eq]
  have hsub := discreteOmegaLimit_subset_closure_forwardOrbit f x
  rw [hx, Dynamics.forwardOrbit_def] at hsub
  exact Set.eq_univ_of_univ_subset hsub

/-- Two-way invariance of `IsOmegaTransitive` under a topological conjugacy (requiring zero
compactness or separation axioms). -/
theorem isOmegaTransitive_iff_of_isTopologicalConjugacy {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) :
    IsOmegaTransitive f ↔ IsOmegaTransitive g := by
  rw [isOmegaTransitive_iff, isOmegaTransitive_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨h x, ?_⟩
    rw [← hh.image_discreteOmegaLimit, hx, Set.image_univ, h.surjective.range_eq]
  · rintro ⟨y, hy⟩
    refine ⟨h.symm y, ?_⟩
    rw [← hh.symm.image_discreteOmegaLimit, hy, Set.image_univ, h.symm.surjective.range_eq]

private lemma isOmegaTransitive_symm_of_isOmegaTransitive {X : Type*} [TopologicalSpace X]
    [BaireSpace X] [SecondCountableTopology X] (T : X ≃ₜ X) (hT : IsOmegaTransitive ⇑T) :
    IsOmegaTransitive ⇑T.symm := by
  rcases isOmegaTransitive_iff.mp hT with ⟨x₀, hx₀⟩
  have hvisit : ∀ U : Set X, IsOpen U → U.Nonempty → ∀ M : ℕ, ∃ r ≥ M, (⇑T)^[r] x₀ ∈ U := by
    intro U hUo ⟨u, hu⟩ M
    have hu_om : u ∈ Dynamics.discreteOmegaLimit ⇑T x₀ := hx₀ ▸ Set.mem_univ u
    rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently] at hu_om
    simp_rw [Filter.frequently_atTop] at hu_om
    exact hu_om U (hUo.mem_nhds hu) M
  let B := TopologicalSpace.countableBasis X
  let W : B × ℕ → Set X := fun p ↦ ⋃ m : {m : ℕ // p.2 ≤ m}, (⇑T)^[m.1] '' (p.1 : Set X)
  have hW_open : ∀ p : B × ℕ, IsOpen (W p) := by
    intro p
    refine isOpen_iUnion fun m ↦ ?_
    have himg : (⇑T)^[m.1] '' (p.1 : Set X) = ⇑(T ^ m.1) '' (p.1 : Set X) := by
      ext z
      simp [Dynamics.homeomorph_pow_eq_iterate]
    rw [himg]
    exact (T ^ m.1).isOpenMap _ (TopologicalSpace.isOpen_of_mem_countableBasis p.1.2)
  have hW_dense : ∀ p : B × ℕ, Dense (W p) := by
    intro p
    rw [dense_iff_inter_open]
    intro V hVo hVne
    obtain ⟨r₁, -, hr₁⟩ := hvisit (p.1 : Set X)
      (TopologicalSpace.isOpen_of_mem_countableBasis p.1.2)
      (TopologicalSpace.nonempty_of_mem_countableBasis p.1.2) 0
    obtain ⟨r₂, hr₂_ge, hr₂⟩ := hvisit V hVo hVne (r₁ + p.2)
    refine ⟨(⇑T)^[r₂] x₀, hr₂, Set.mem_iUnion.mpr ⟨⟨r₂ - r₁, by omega⟩, (⇑T)^[r₁] x₀, hr₁, ?_⟩⟩
    have hr : (r₂ - r₁) + r₁ = r₂ := by omega
    rw [← Function.iterate_add_apply, hr]
  have hInter_dense : Dense (⋂ p : B × ℕ, W p) := dense_iInter_of_isOpen hW_open hW_dense
  obtain ⟨y, -, hy⟩ := hInter_dense.inter_open_nonempty Set.univ isOpen_univ ⟨x₀, Set.mem_univ x₀⟩
  rw [Set.mem_iInter] at hy
  refine isOmegaTransitive_iff.mpr ⟨y, Set.eq_univ_of_forall fun z ↦ ?_⟩
  rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently]
  simp_rw [Filter.frequently_atTop]
  intro U hU N
  obtain ⟨b, hbB, hzb, hbU⟩ := (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp hU
  have hyW := hy (⟨b, hbB⟩, N)
  simp only [W, Set.mem_iUnion, Set.mem_image, Subtype.exists] at hyW
  obtain ⟨m, hmN, w, hwb, hTw⟩ := hyW
  refine ⟨m, hmN, hbU ?_⟩
  have h_inv : (⇑T.symm)^[m] ((⇑T)^[m] w) = w :=
    Function.LeftInverse.iterate T.left_inv m w
  rwa [← hTw, h_inv]

/-- On any second-countable Baire space $X$ (with zero separation axioms), $T^{-1}$ is
omega-transitive if and only if $T$ is omega-transitive. -/
theorem isOmegaTransitive_symm_iff {X : Type*} [TopologicalSpace X] [BaireSpace X]
    [SecondCountableTopology X] (T : X ≃ₜ X) :
    IsOmegaTransitive ⇑T.symm ↔ IsOmegaTransitive ⇑T :=
  ⟨isOmegaTransitive_symm_of_isOmegaTransitive T.symm,
    isOmegaTransitive_symm_of_isOmegaTransitive T⟩

/-- In any pseudometric space $X$, if $x^* \in \alpha^T(x^*)$ and $\alpha^T(x^*)$ is compact, then
there exists $x'' \in \alpha^T(x^*)$ such that $\omega^T(x'') = \alpha^T(x^*)$. -/
theorem exists_discreteOmegaLimit_eq_alphaLimit {X : Type*} [PseudoMetricSpace X] (T : X ≃ₜ X)
    {xStar : X} (hcomp : IsCompact (alphaLimit T xStar)) (hmem : xStar ∈ alphaLimit T xStar) :
    ∃ x'' ∈ alphaLimit T xStar, Dynamics.discreteOmegaLimit ⇑T x'' = alphaLimit T xStar := by
  let M : Set X := alphaLimit T xStar
  have hM_inv : ⇑T '' M = M := image_alphaLimit_eq T xStar
  have hM_closed : IsClosed M := isClosed_alphaLimit T xStar
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hcomp
  have h_symm_trans : IsOmegaTransitive ⇑(invariantSetHomeomorph T hM_inv).symm := by
    refine isOmegaTransitive_iff.mpr ⟨⟨xStar, hmem⟩, ?_⟩
    have himg : Subtype.val ''
        alphaLimit (invariantSetHomeomorph T hM_inv) ⟨xStar, hmem⟩ = M :=
      image_val_alphaLimit_invariantSetHomeomorph T hM_inv hM_closed ⟨xStar, hmem⟩
    rw [alphaLimit_def] at himg
    apply Set.eq_univ_of_forall
    intro z
    have hz_img : (z : X) ∈ Subtype.val ''
        Dynamics.discreteOmegaLimit ⇑(invariantSetHomeomorph T hM_inv).symm ⟨xStar, hmem⟩ :=
      himg.symm ▸ z.2
    rcases hz_img with ⟨w, hw, hwz⟩
    rwa [Subtype.ext hwz] at hw
  obtain ⟨x'', hx''⟩ := isOmegaTransitive_iff.mp
    ((isOmegaTransitive_symm_iff (invariantSetHomeomorph T hM_inv)).mp h_symm_trans)
  refine ⟨x''.1, x''.2, ?_⟩
  rw [← image_val_discreteOmegaLimit_invariantSetHomeomorph T hM_inv hM_closed x'', hx'',
    Subtype.coe_image_univ]

end OmegaTransitivity

/-! ### Nontriviality witnesses for omega-transitivity -/

section Witnesses

/-- Unit addition $x \mapsto x + 1$ on $\mathrm{ZMod}\,2$ is omega-transitive. -/
theorem isOmegaTransitive_add_one_zmod_two :
    IsOmegaTransitive (fun x : ZMod 2 ↦ x + 1) := by
  refine isOmegaTransitive_iff.mpr ⟨0, Set.eq_univ_of_forall fun y ↦ ?_⟩
  rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently]
  simp_rw [Filter.frequently_atTop]
  have horb : ∀ k : ℕ, ((fun x : ZMod 2 ↦ x + 1)^[k] 0) = (k : ZMod 2) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
  intro U hU M
  have hyU : y ∈ U := mem_of_mem_nhds hU
  fin_cases y
  · refine ⟨2 * M, by omega, ?_⟩
    have hcast : ((2 * M : ℕ) : ZMod 2) = 0 := by push_cast; ring_nf; rfl
    rw [horb, hcast]
    exact hyU
  · refine ⟨2 * M + 1, by omega, ?_⟩
    have hcast : ((2 * M + 1 : ℕ) : ZMod 2) = 1 := by push_cast; ring_nf; rfl
    rw [horb, hcast]
    exact hyU

/-- The identity map on $\mathrm{ZMod}\,2$ is not omega-transitive. -/
theorem not_isOmegaTransitive_id_zmod_two :
    ¬ IsOmegaTransitive (id : ZMod 2 → ZMod 2) := by
  intro h
  rcases isOmegaTransitive_iff.mp h with ⟨x, hx⟩
  fin_cases x
  · have h1 : (1 : ZMod 2) ∈ Dynamics.discreteOmegaLimit (id : ZMod 2 → ZMod 2) 0 :=
      hx ▸ Set.mem_univ 1
    rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently] at h1
    simp_rw [Filter.frequently_atTop] at h1
    obtain ⟨n, -, hn⟩ := h1 ({1} : Set (ZMod 2))
      ((isOpen_discrete ({1} : Set (ZMod 2))).mem_nhds rfl) 0
    simp only [Function.iterate_id, id_eq, Set.mem_singleton_iff] at hn
    exact absurd hn (by decide)
  · have h0 : (0 : ZMod 2) ∈ Dynamics.discreteOmegaLimit (id : ZMod 2 → ZMod 2) 1 :=
      hx ▸ Set.mem_univ 0
    rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently] at h0
    simp_rw [Filter.frequently_atTop] at h0
    obtain ⟨n, -, hn⟩ := h0 ({0} : Set (ZMod 2))
      ((isOpen_discrete ({0} : Set (ZMod 2))).mem_nhds rfl) 0
    simp only [Function.iterate_id, id_eq, Set.mem_singleton_iff] at hn
    exact absurd hn (by decide)

/-- Positive `[Nontrivial]` witness for `IsOmegaTransitive`. -/
theorem exists_nontrivial_isOmegaTransitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (T : X ≃ₜ X),
      IsOmegaTransitive ⇑T :=
  ⟨ZMod 2, inferInstance, inferInstance, Homeomorph.addRight (1 : ZMod 2),
    isOmegaTransitive_add_one_zmod_two⟩

/-- Negative `[Nontrivial]` non-tautology witness for `IsOmegaTransitive`. -/
theorem exists_nontrivial_not_isOmegaTransitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (T : X ≃ₜ X),
      ¬ IsOmegaTransitive ⇑T :=
  ⟨ZMod 2, inferInstance, inferInstance, Homeomorph.refl (ZMod 2),
    not_isOmegaTransitive_id_zmod_two⟩

end Witnesses

end Papers.arxiv_2401_08137
