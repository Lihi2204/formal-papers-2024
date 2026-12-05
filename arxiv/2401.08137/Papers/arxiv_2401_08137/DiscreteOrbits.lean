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

public import PaperLib.Dynamics.Topological.Embedding

import Mathlib.Data.ZMod.Defs

/-!
# Discrete Orbits, Limit Sets, and Continuous Group Actions

This module formalizes the topological-dynamical orbit and limit-set foundations from Section 2.1
of Gao–Zhou (`main.tex` L255–286) on canonical `PaperLib.Dynamics` carriers:

1. **Continuous additive group actions and discrete $\mathbb{Z}$-actions**:
   `IsContinuousAddAction`, induced translation homeomorphisms `vaddHomeomorph`, and the discrete
   $\mathbb{Z}$-action `homeomorphIntAction` of a self-homeomorphism $T : X \simeq_t X$ via integer
   powers $(m, x) \mapsto (T^m)(x)$.
2. **Discrete orbits, $\omega$-limit sets, and $\alpha$-limit sets**:
   two-sided orbits `fullOrbit`, backward half-orbits `backwardOrbit`, $\alpha$-limit sets
   `alphaLimit`, orbit-shift invariance, sequential characterizations in first-countable spaces,
   nonemptiness and compactness under precompact (or bounded proper) half-orbits, unconditional
   bi-invariance under homeomorphisms (plus forward-compact Hausdorff invariance for continuous
   maps), and asymptotic distance attraction $\mathrm{infDist}(f^{[m]}(x), \omega_f(x)) \to 0$.
3. **Nontriviality witnesses**:
   positive and negative `[Nontrivial]` witnesses for `IsContinuousAddAction`.

## Main declarations

- `Papers.arxiv_2401_08137.IsContinuousAddAction`, `Papers.arxiv_2401_08137.vaddHomeomorph`,
  `Papers.arxiv_2401_08137.homeomorphIntAction`: continuous additive group actions, induced
  translation homeomorphisms, and the discrete $\mathbb{Z}$-action of a self-homeomorphism.
- `Papers.arxiv_2401_08137.fullOrbit`, `Papers.arxiv_2401_08137.backwardOrbit`,
  `Papers.arxiv_2401_08137.fullOrbit_eq_forwardOrbit_union_backwardOrbit`,
  `Papers.arxiv_2401_08137.alphaLimit`, `Papers.arxiv_2401_08137.alphaLimit_eq_iInter_closure`:
  full and backward orbits and $\alpha$-limit sets.
- `Papers.arxiv_2401_08137.mem_discreteOmegaLimit_iff_exists_strictMono_tendsto`,
  `Papers.arxiv_2401_08137.mem_alphaLimit_iff_exists_strictMono_tendsto`: sequential
  characterizations of $\omega$- and $\alpha$-limit sets in first-countable spaces.
- `Papers.arxiv_2401_08137.nonempty_discreteOmegaLimit_of_isCompact_closure`,
  `Papers.arxiv_2401_08137.isCompact_discreteOmegaLimit_of_isCompact_closure`,
  `Papers.arxiv_2401_08137.image_discreteOmegaLimit_eq_of_isCompact_closure`,
  `Papers.arxiv_2401_08137.image_discreteOmegaLimit_eq`,
  `Papers.arxiv_2401_08137.symm_image_discreteOmegaLimit_eq`,
  `Papers.arxiv_2401_08137.tendsto_infDist_discreteOmegaLimit`: compactness, bi-invariance, and
  metric distance attraction for $\omega$- and $\alpha$-limit sets.

## Source correspondence

Corresponds to `main.tex` (Section 2.1, L255–286):
- Definition 2.1 (L256–267): `IsContinuousAddAction`, `vaddHomeomorph`,
  `homeomorphIntAction`.
- Definitions 2.2–2.3 (L268–286): `fullOrbit`, `backwardOrbit`,
  `alphaLimit`, sequential characterizations, compactness, exact invariance, and metric attraction.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set
open scoped Topology

/-! ### Continuous additive group actions and discrete integer actions -/

section GroupActions

/-- An additive group $G$ acts continuously on a topological space $X$ if the action map
$(g, x) \mapsto g +_v x$ is jointly continuous on $G \times X$. -/
def IsContinuousAddAction (G X : Type*) [AddGroup G] [TopologicalSpace G]
    [TopologicalSpace X] [AddAction G X] : Prop :=
  ContinuousVAdd G X

/-- Definitional unfolding of `IsContinuousAddAction`. -/
lemma isContinuousAddAction_def (G X : Type*) [AddGroup G] [TopologicalSpace G]
    [TopologicalSpace X] [AddAction G X] :
    IsContinuousAddAction G X = ContinuousVAdd G X := (rfl)

/-- Characterization of `IsContinuousAddAction` via `ContinuousVAdd`. -/
@[simp, grind =]
lemma isContinuousAddAction_iff (G X : Type*) [AddGroup G] [TopologicalSpace G]
    [TopologicalSpace X] [AddAction G X] :
    IsContinuousAddAction G X ↔ ContinuousVAdd G X := Iff.rfl

/-- Joint continuity of $(g, x) \mapsto g +_v x$ under `IsContinuousAddAction`. -/
theorem IsContinuousAddAction.continuous_vadd {G X : Type*} [AddGroup G] [TopologicalSpace G]
    [TopologicalSpace X] [AddAction G X] (h : IsContinuousAddAction G X) :
    Continuous fun p : G × X ↦ p.1 +ᵥ p.2 :=
  @ContinuousVAdd.continuous_vadd G X _ _ _ (isContinuousAddAction_iff G X |>.mp h)

/-- Self-homeomorphism $x \mapsto g +_v x$ of $X$ induced by an element $g \in G$ of an additive
group acting continuously on $X$. -/
def vaddHomeomorph (G X : Type*) [AddGroup G] [TopologicalSpace G] [TopologicalSpace X]
    [AddAction G X] [ContinuousVAdd G X] (g : G) : X ≃ₜ X where
  toFun x := g +ᵥ x
  invFun x := (-g) +ᵥ x
  left_inv x := neg_vadd_vadd g x
  right_inv x := vadd_neg_vadd g x
  continuous_toFun := continuous_const.vadd continuous_id
  continuous_invFun := continuous_const.vadd continuous_id

/-- Pointwise evaluation of `vaddHomeomorph`. -/
@[simp, grind =]
lemma vaddHomeomorph_apply {G X : Type*} [AddGroup G] [TopologicalSpace G] [TopologicalSpace X]
    [AddAction G X] [ContinuousVAdd G X] (g : G) (x : X) :
    vaddHomeomorph G X g x = g +ᵥ x := (rfl)

/-- Pointwise evaluation of the inverse of `vaddHomeomorph`. -/
@[simp, grind =]
lemma vaddHomeomorph_symm_apply {G X : Type*} [AddGroup G] [TopologicalSpace G]
    [TopologicalSpace X] [AddAction G X] [ContinuousVAdd G X] (g : G) (x : X) :
    (vaddHomeomorph G X g).symm x = (-g) +ᵥ x := (rfl)

/-- At the identity $0 \in G$, `vaddHomeomorph` is the identity homeomorphism on $X$. -/
@[simp]
theorem vaddHomeomorph_zero (G X : Type*) [AddGroup G] [TopologicalSpace G] [TopologicalSpace X]
    [AddAction G X] [ContinuousVAdd G X] :
    vaddHomeomorph G X (0 : G) = Homeomorph.refl X := by
  ext x
  exact zero_vadd G x

/-- Group addition in $G$ corresponds to composition of `vaddHomeomorph` transformations:
`vaddHomeomorph G X (g₁ + g₂) x = vaddHomeomorph G X g₁ (vaddHomeomorph G X g₂ x)`. -/
theorem vaddHomeomorph_add_apply {G X : Type*} [AddGroup G] [TopologicalSpace G]
    [TopologicalSpace X] [AddAction G X] [ContinuousVAdd G X] (g₁ g₂ : G) (x : X) :
    vaddHomeomorph G X (g₁ + g₂) x = vaddHomeomorph G X g₁ (vaddHomeomorph G X g₂ x) :=
  add_vadd g₁ g₂ x

/-- The canonical discrete $\mathbb{Z}$-action $(m, x) \mapsto (T^m)(x)$ induced on $X$ by a
self-homeomorphism $T : X \simeq_t X$. -/
def homeomorphIntAction {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (m : ℤ) (x : X) : X :=
  (T ^ m) x

/-- Definitional unfolding of `homeomorphIntAction`. -/
lemma homeomorphIntAction_def {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (m : ℤ) (x : X) :
    homeomorphIntAction T m x = (T ^ m) x := (rfl)

/-- Pointwise evaluation of `homeomorphIntAction`. -/
@[simp, grind =]
lemma homeomorphIntAction_apply {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (m : ℤ) (x : X) :
    homeomorphIntAction T m x = (T ^ m) x := (rfl)

/-- Identity law `(T ^ (0 : ℤ)) x = x` for the integer-power action of a self-homeomorphism. -/
theorem homeomorph_zpow_zero_apply {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (x : X) :
    (T ^ (0 : ℤ)) x = x := by
  rw [zpow_zero]
  rfl

/-- Identity law `homeomorphIntAction T 0 x = x`. -/
theorem homeomorphIntAction_zero {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (x : X) :
    homeomorphIntAction T 0 x = x :=
  homeomorph_zpow_zero_apply T x

/-- Additive group-action law `homeomorphIntAction T (m + n) x =
homeomorphIntAction T m (homeomorphIntAction T n x)` for integer powers of $T : X \simeq_t X$. -/
theorem homeomorphIntAction_add {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (m n : ℤ) (x : X) :
    homeomorphIntAction T (m + n) x = homeomorphIntAction T m (homeomorphIntAction T n x) :=
  Dynamics.homeomorph_zpow_add_apply T m n x

/-- Joint continuity of $(m, x) \mapsto (T^m)(x)$ on $\mathbb{Z} \times X$ for any
self-homeomorphism $T : X \simeq_t X$. -/
theorem continuous_homeomorphIntAction {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) :
    Continuous fun p : ℤ × X ↦ homeomorphIntAction T p.1 p.2 :=
  continuous_prod_of_discrete_left.mpr fun m ↦ (T ^ m).continuous

end GroupActions

/-! ### Discrete orbits, omega-limit sets, and alpha-limit sets -/

private lemma image2_univ_singleton_eq_forwardOrbit {X : Type*} (f : X → X) (x : X) :
    Set.image2 (fun n y ↦ f^[n] y) (Set.univ : Set ℕ) ({x} : Set X) =
      Dynamics.forwardOrbit f x := by
  ext z
  simp [Dynamics.mem_forwardOrbit_iff]

section OrbitsAndLimitSets

variable {X : Type*} [TopologicalSpace X]

/-- The full two-sided orbit $O(x) = \{(T^m)(x) \mid m \in \mathbb{Z}\}$ of $x \in X$ under a
self-homeomorphism $T : X \simeq_t X$. -/
def fullOrbit (T : X ≃ₜ X) (x : X) : Set X :=
  Set.range fun m : ℤ ↦ (T ^ m) x

/-- Definitional unfolding of `fullOrbit`. -/
lemma fullOrbit_def (T : X ≃ₜ X) (x : X) :
    fullOrbit T x = Set.range fun m : ℤ ↦ (T ^ m) x := (rfl)

/-- Membership characterization for `fullOrbit`. -/
@[simp, grind =]
lemma mem_fullOrbit_iff {T : X ≃ₜ X} {x y : X} :
    y ∈ fullOrbit T x ↔ ∃ m : ℤ, (T ^ m) x = y := Iff.rfl

/-- Every point belongs to its own full two-sided orbit. -/
lemma mem_fullOrbit_self (T : X ≃ₜ X) (x : X) : x ∈ fullOrbit T x :=
  ⟨0, homeomorph_zpow_zero_apply T x⟩

/-- Every integer iterate `(T ^ m) x` belongs to `fullOrbit T x`. -/
lemma zpow_mem_fullOrbit (T : X ≃ₜ X) (x : X) (m : ℤ) : (T ^ m) x ∈ fullOrbit T x :=
  ⟨m, rfl⟩

/-- The full orbit of $x$ under $T^{-1}$ coincides with `fullOrbit T x`. -/
@[simp]
theorem fullOrbit_symm (T : X ≃ₜ X) (x : X) : fullOrbit T.symm x = fullOrbit T x := by
  ext y
  simp only [mem_fullOrbit_iff, Dynamics.homeomorph_symm_zpow_apply]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨-m, by simpa using hm⟩⟩

/-- Exact $T$-invariance $T(O(x)) = O(x)$ of the full two-sided orbit. -/
theorem image_fullOrbit_eq (T : X ≃ₜ X) (x : X) : ⇑T '' fullOrbit T x = fullOrbit T x := by
  ext y
  simp only [mem_image, mem_fullOrbit_iff]
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨1 + m, ?_⟩
    rw [Dynamics.homeomorph_zpow_add_apply, zpow_one]
  · rintro ⟨m, rfl⟩
    refine ⟨(T ^ (m - 1)) x, ⟨m - 1, rfl⟩, ?_⟩
    have hm : 1 + (m - 1) = m := by omega
    have hstep := Dynamics.homeomorph_zpow_add_apply T 1 (m - 1) x
    rw [hm, zpow_one] at hstep
    exact hstep.symm

/-- The backward (negative) half-orbit $O^-(x) = \{(T^{-n})(x) \mid n \in \mathbb{N}\}$ of $x \in X$
under a self-homeomorphism $T : X \simeq_t X$, defined as `Dynamics.forwardOrbit ⇑T.symm x`. -/
def backwardOrbit (T : X ≃ₜ X) (x : X) : Set X :=
  Dynamics.forwardOrbit ⇑T.symm x

/-- Definitional unfolding of `backwardOrbit`. -/
lemma backwardOrbit_def (T : X ≃ₜ X) (x : X) :
    backwardOrbit T x = Dynamics.forwardOrbit ⇑T.symm x := (rfl)

/-- Reversing time maps `backwardOrbit T.symm x` back to `Dynamics.forwardOrbit ⇑T x`. -/
@[simp]
lemma backwardOrbit_symm (T : X ≃ₜ X) (x : X) :
    backwardOrbit T.symm x = Dynamics.forwardOrbit ⇑T x := (rfl)

/-- Membership characterization for `backwardOrbit` via inverse iterates. -/
@[simp, grind =]
lemma mem_backwardOrbit_iff {T : X ≃ₜ X} {x y : X} :
    y ∈ backwardOrbit T x ↔ ∃ n : ℕ, (⇑T.symm)^[n] x = y :=
  Dynamics.mem_forwardOrbit_iff

/-- Characterization of `backwardOrbit T x` via nonpositive integer powers `(T ^ (-(n : ℤ))) x`. -/
theorem mem_backwardOrbit_iff_zpow {T : X ≃ₜ X} {x y : X} :
    y ∈ backwardOrbit T x ↔ ∃ n : ℕ, (T ^ (-(n : ℤ))) x = y := by
  rw [mem_backwardOrbit_iff]
  refine exists_congr fun n ↦ ?_
  rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate T.symm n x,
    Dynamics.homeomorph_symm_zpow_apply]

/-- Every point belongs to its own backward half-orbit. -/
lemma mem_backwardOrbit_self (T : X ≃ₜ X) (x : X) : x ∈ backwardOrbit T x :=
  Dynamics.mem_forwardOrbit_self ⇑T.symm x

/-- Decomposition $O(x) = O^+(x) \cup O^-(x)$ of the full orbit into forward and backward
half-orbits. -/
theorem fullOrbit_eq_forwardOrbit_union_backwardOrbit (T : X ≃ₜ X) (x : X) :
    fullOrbit T x = Dynamics.forwardOrbit ⇑T x ∪ backwardOrbit T x := by
  ext y
  rw [mem_fullOrbit_iff, mem_union, Dynamics.mem_forwardOrbit_iff, mem_backwardOrbit_iff_zpow]
  constructor
  · rintro ⟨m, rfl⟩
    rcases Int.le_total 0 m with hm | hm
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      exact Or.inl ⟨n, (Dynamics.homeomorph_zpow_natCast_eq_iterate T n x).symm⟩
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm)
      refine Or.inr ⟨n, ?_⟩
      have hmn : -((n : ℤ)) = m := by omega
      rw [hmn]
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨n, Dynamics.homeomorph_zpow_natCast_eq_iterate T n x⟩
    · exact ⟨-(n : ℤ), rfl⟩

/-- The $\alpha$-limit set $\alpha^T(x) = \omega^{T^{-1}}(x)$ of $x \in X$ under a
self-homeomorphism $T : X \simeq_t X$. -/
def alphaLimit (T : X ≃ₜ X) (x : X) : Set X :=
  Dynamics.discreteOmegaLimit ⇑T.symm x

/-- Definitional unfolding of `alphaLimit`. -/
lemma alphaLimit_def (T : X ≃ₜ X) (x : X) :
    alphaLimit T x = Dynamics.discreteOmegaLimit ⇑T.symm x := (rfl)

/-- Reversing time maps $\alpha^{T^{-1}}(x)$ back to $\omega^T(x)$. -/
@[simp]
theorem alphaLimit_symm (T : X ≃ₜ X) (x : X) :
    alphaLimit T.symm x = Dynamics.discreteOmegaLimit ⇑T x := (rfl)

/-- Cluster-point characterization of `alphaLimit`. -/
@[simp, grind =]
lemma mem_alphaLimit_iff_mapClusterPt {T : X ≃ₜ X} {x y : X} :
    y ∈ alphaLimit T x ↔ MapClusterPt y Filter.atTop (fun n : ℕ ↦ (⇑T.symm)^[n] x) :=
  Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt

/-- Every $\alpha$-limit set is closed in $X$. -/
theorem isClosed_alphaLimit (T : X ≃ₜ X) (x : X) : IsClosed (alphaLimit T x) :=
  Dynamics.isClosed_discreteOmegaLimit ⇑T.symm x

/-- Tail-closure intersection formula
$\alpha^T(x) = \bigcap_{N \in \mathbb{N}} \overline{\{(T^{-n})(x) \mid n \ge N\}}$. -/
theorem alphaLimit_eq_iInter_closure (T : X ≃ₜ X) (x : X) :
    alphaLimit T x = ⋂ N : ℕ, closure ((fun n : ℕ ↦ (T ^ (-(n : ℤ))) x) '' Set.Ici N) := by
  have hfun : (fun n : ℕ ↦ (⇑T.symm)^[n] x) = fun n : ℕ ↦ (T ^ (-(n : ℤ))) x := by
    ext n
    rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate T.symm n x,
      Dynamics.homeomorph_symm_zpow_apply]
  rw [alphaLimit_def, Dynamics.discreteOmegaLimit_eq_iInter_closure, hfun]

/-- Every discrete $\omega$-limit set is contained in the closure of the forward orbit. -/
theorem discreteOmegaLimit_subset_closure_forwardOrbit (f : X → X) (x : X) :
    Dynamics.discreteOmegaLimit f x ⊆ closure (Dynamics.forwardOrbit f x) := by
  rw [Dynamics.discreteOmegaLimit_eq_iInter_closure]
  refine (iInter_subset _ 0).trans (closure_mono ?_)
  rintro _ ⟨n, -, rfl⟩
  exact Dynamics.mem_forwardOrbit_iff.mpr ⟨n, rfl⟩

/-- Every $\alpha$-limit set is contained in the closure of the backward half-orbit. -/
theorem alphaLimit_subset_closure_backwardOrbit (T : X ≃ₜ X) (x : X) :
    alphaLimit T x ⊆ closure (backwardOrbit T x) :=
  discreteOmegaLimit_subset_closure_forwardOrbit ⇑T.symm x

/-- Every discrete $\omega$-limit set of $T : X \simeq_t X$ lies inside $\overline{O(x)}$. -/
theorem discreteOmegaLimit_subset_closure_fullOrbit (T : X ≃ₜ X) (x : X) :
    Dynamics.discreteOmegaLimit ⇑T x ⊆ closure (fullOrbit T x) := by
  rw [fullOrbit_eq_forwardOrbit_union_backwardOrbit]
  exact (discreteOmegaLimit_subset_closure_forwardOrbit ⇑T x).trans (closure_mono subset_union_left)

/-- Every $\alpha$-limit set of $T : X \simeq_t X$ lies inside $\overline{O(x)}$. -/
theorem alphaLimit_subset_closure_fullOrbit (T : X ≃ₜ X) (x : X) :
    alphaLimit T x ⊆ closure (fullOrbit T x) := by
  rw [fullOrbit_eq_forwardOrbit_union_backwardOrbit]
  exact (alphaLimit_subset_closure_backwardOrbit T x).trans (closure_mono subset_union_right)

/-- Shifting the base point forward by one step preserves `Dynamics.discreteOmegaLimit`
unconditionally (without requiring continuity of $f$). -/
theorem discreteOmegaLimit_apply_eq (f : X → X) (x : X) :
    Dynamics.discreteOmegaLimit f (f x) = Dynamics.discreteOmegaLimit f x := by
  ext y
  simp only [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently,
    Filter.frequently_atTop]
  constructor
  · intro h U hU M
    obtain ⟨k, hk, hmem⟩ := h U hU M
    refine ⟨k + 1, by omega, ?_⟩
    simpa only [Function.iterate_succ_apply] using hmem
  · intro h U hU M
    obtain ⟨n, hn, hmem⟩ := h U hU (M + 1)
    rcases n with _ | k
    · omega
    · refine ⟨k, by omega, ?_⟩
      simpa only [Function.iterate_succ_apply] using hmem

/-- Shifting the base point along any forward iterate $f^{[n]}(x)$ preserves
`Dynamics.discreteOmegaLimit`. -/
@[simp]
theorem discreteOmegaLimit_iterate_eq (f : X → X) (n : ℕ) (x : X) :
    Dynamics.discreteOmegaLimit f (f^[n] x) = Dynamics.discreteOmegaLimit f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', discreteOmegaLimit_apply_eq, ih]

/-- Shifting the base point along any integer iterate $(T^m)(x)$ of a self-homeomorphism preserves
`Dynamics.discreteOmegaLimit`. -/
@[simp]
theorem discreteOmegaLimit_zpow_eq (T : X ≃ₜ X) (m : ℤ) (x : X) :
    Dynamics.discreteOmegaLimit ⇑T ((T ^ m) x) = Dynamics.discreteOmegaLimit ⇑T x := by
  rcases Int.le_total 0 m with hm | hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [Dynamics.homeomorph_zpow_natCast_eq_iterate, discreteOmegaLimit_iterate_eq]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm)
    have h_eq : (⇑T)^[n] ((T ^ m) x) = x := by
      rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate, ← Dynamics.homeomorph_zpow_add_apply]
      have hzero : (n : ℤ) + m = 0 := by omega
      rw [hzero, homeomorph_zpow_zero_apply]
    rw [← discreteOmegaLimit_iterate_eq (⇑T) n ((T ^ m) x), h_eq]

/-- Shifting the base point along any integer iterate $(T^m)(x)$ preserves `alphaLimit`. -/
@[simp]
theorem alphaLimit_zpow_eq (T : X ≃ₜ X) (m : ℤ) (x : X) :
    alphaLimit T ((T ^ m) x) = alphaLimit T x := by
  have h_eq : (T ^ m) x = (T.symm ^ (-m)) x := by
    rw [Dynamics.homeomorph_symm_zpow_apply, neg_neg]
  rw [alphaLimit_def, h_eq, discreteOmegaLimit_zpow_eq]
  rfl

/-! #### Sequential characterization in first-countable spaces -/

/-- In a first-countable space $X$, a point $y \in X$ belongs to $\omega_f(x)$ if and only if there
exists a strictly increasing sequence $m : \mathbb{N} \to \mathbb{N}$ such that
$f^{[m(k)]}(x) \to y$ as $k \to \infty$. -/
theorem mem_discreteOmegaLimit_iff_exists_strictMono_tendsto [FirstCountableTopology X]
    {f : X → X} {x y : X} :
    y ∈ Dynamics.discreteOmegaLimit f x ↔
      ∃ m : ℕ → ℕ, StrictMono m ∧ Filter.Tendsto (fun k ↦ f^[m k] x) Filter.atTop (𝓝 y) := by
  rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently]
  simp_rw [Filter.frequently_atTop]
  constructor
  · intro hy
    obtain ⟨B, hB⟩ := (𝓝 y).exists_antitone_basis
    have hstep : ∀ k N : ℕ, ∃ n ≥ N, f^[n] x ∈ B k :=
      fun k N ↦ hy (B k) (hB.toHasBasis.mem_of_mem trivial) N
    let m : ℕ → ℕ := Nat.rec
      (Classical.choose (hstep 0 0))
      (fun k prev ↦ Classical.choose (hstep (k + 1) (prev + 1)))
    have hm_lt : ∀ k : ℕ, m k < m (k + 1) := fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hstep (k + 1) (m k + 1))).1
    have hm_mem : ∀ k : ℕ, f^[m k] x ∈ B k := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hstep 0 0)).2
      | succ k => exact (Classical.choose_spec (hstep (k + 1) (m k + 1))).2
    refine ⟨m, strictMono_nat_of_lt_succ hm_lt, hB.toHasBasis.tendsto_right_iff.mpr ?_⟩
    intro k _
    rw [Filter.eventually_atTop]
    exact ⟨k, fun j hj ↦ hB.antitone hj (hm_mem j)⟩
  · rintro ⟨m, hm, htend⟩ U hU N
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend hU)
    exact ⟨m (max K N), (hm.id_le (max K N)).trans' (le_max_right K N),
      hK (max K N) (le_max_left K N)⟩

/-- In a first-countable space $X$, a point $y \in X$ belongs to $\alpha^T(x)$ if and only if there
exists a strictly increasing sequence $m : \mathbb{N} \to \mathbb{N}$ such that
$(T^{-m(k)})(x) \to y$ as $k \to \infty$. -/
theorem mem_alphaLimit_iff_exists_strictMono_tendsto [FirstCountableTopology X]
    {T : X ≃ₜ X} {x y : X} :
    y ∈ alphaLimit T x ↔
      ∃ m : ℕ → ℕ, StrictMono m ∧
        Filter.Tendsto (fun k ↦ (T ^ (-(m k : ℤ))) x) Filter.atTop (𝓝 y) := by
  rw [alphaLimit_def, mem_discreteOmegaLimit_iff_exists_strictMono_tendsto]
  refine exists_congr fun m ↦ and_congr_right' ?_
  have hfun : (fun k ↦ (⇑T.symm)^[m k] x) = fun k ↦ (T ^ (-(m k : ℤ))) x := by
    ext k
    rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate T.symm (m k) x,
      Dynamics.homeomorph_symm_zpow_apply]
  rw [hfun]

/-! #### Compactness, invariance, and distance attraction -/

/-- If the forward orbit closure $\overline{O^+(x)}$ is compact, then $\omega_f(x)$ is nonempty. -/
theorem nonempty_discreteOmegaLimit_of_isCompact_closure {f : X → X} {x : X}
    (hc : IsCompact (closure (Dynamics.forwardOrbit f x))) :
    (Dynamics.discreteOmegaLimit f x).Nonempty := by
  rw [Dynamics.discreteOmegaLimit_def]
  refine nonempty_omegaLimit_of_isCompact_absorbing Filter.atTop (fun n y ↦ f^[n] y) {x} hc
    ⟨Set.univ, Filter.univ_mem, ?_⟩ (Set.singleton_nonempty x)
  rw [image2_univ_singleton_eq_forwardOrbit]

/-- If the forward orbit closure $\overline{O^+(x)}$ is compact, then $\omega_f(x)$ is compact. -/
theorem isCompact_discreteOmegaLimit_of_isCompact_closure {f : X → X} {x : X}
    (hc : IsCompact (closure (Dynamics.forwardOrbit f x))) :
    IsCompact (Dynamics.discreteOmegaLimit f x) :=
  hc.of_isClosed_subset (Dynamics.isClosed_discreteOmegaLimit f x)
    (discreteOmegaLimit_subset_closure_forwardOrbit f x)

/-- If the backward orbit closure $\overline{O^-(x)}$ is compact, then $\alpha^T(x)$ is nonempty. -/
theorem nonempty_alphaLimit_of_isCompact_closure {T : X ≃ₜ X} {x : X}
    (hc : IsCompact (closure (backwardOrbit T x))) :
    (alphaLimit T x).Nonempty :=
  nonempty_discreteOmegaLimit_of_isCompact_closure hc

/-- If the backward orbit closure $\overline{O^-(x)}$ is compact, then $\alpha^T(x)$ is compact. -/
theorem isCompact_alphaLimit_of_isCompact_closure {T : X ≃ₜ X} {x : X}
    (hc : IsCompact (closure (backwardOrbit T x))) :
    IsCompact (alphaLimit T x) :=
  isCompact_discreteOmegaLimit_of_isCompact_closure hc

/-- On a compact space $X$, $\omega_f(x)$ is always nonempty and compact. -/
theorem nonempty_discreteOmegaLimit [CompactSpace X] (f : X → X) (x : X) :
    (Dynamics.discreteOmegaLimit f x).Nonempty :=
  nonempty_discreteOmegaLimit_of_isCompact_closure isClosed_closure.isCompact

/-- On a compact space $X$, $\alpha^T(x)$ is always nonempty. -/
theorem nonempty_alphaLimit [CompactSpace X] (T : X ≃ₜ X) (x : X) :
    (alphaLimit T x).Nonempty :=
  nonempty_alphaLimit_of_isCompact_closure isClosed_closure.isCompact

/-- Forward invariance $f(\omega_f(x)) \subseteq \omega_f(x)$ under any continuous map $f$. -/
theorem image_discreteOmegaLimit_subset {f : X → X} (hf : Continuous f) (x : X) :
    f '' Dynamics.discreteOmegaLimit f x ⊆ Dynamics.discreteOmegaLimit f x := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently] at hy ⊢
  simp_rw [Filter.frequently_atTop] at hy ⊢
  intro V hV M
  obtain ⟨n, hn, hmem⟩ := hy (f ⁻¹' V) (hf.continuousAt hV) M
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply']
  exact hmem

/-- Exact forward invariance $f(\omega_f(x)) = \omega_f(x)$ for a continuous map $f : X \to X$ on a
Hausdorff space whenever $\overline{O^+(x)}$ is compact. -/
theorem image_discreteOmegaLimit_eq_of_isCompact_closure [T2Space X] {f : X → X} {x : X}
    (hf : Continuous f) (hc : IsCompact (closure (Dynamics.forwardOrbit f x))) :
    f '' Dynamics.discreteOmegaLimit f x = Dynamics.discreteOmegaLimit f x := by
  refine Subset.antisymm (image_discreteOmegaLimit_subset hf x) fun y hy ↦ ?_
  rw [Dynamics.discreteOmegaLimit_eq_iInter_closure] at hy ⊢
  rw [mem_iInter] at hy
  let tail : ℕ → Set X := fun N ↦ (fun n : ℕ ↦ f^[n] x) '' Set.Ici N
  let K : ℕ → Set X := fun N ↦ closure (tail N) ∩ f ⁻¹' {y}
  have htail_sub : ∀ N, closure (tail N) ⊆ closure (Dynamics.forwardOrbit f x) := fun N ↦ by
    refine closure_mono ?_
    rintro _ ⟨n, -, rfl⟩
    exact Dynamics.mem_forwardOrbit_iff.mpr ⟨n, rfl⟩
  have hK_closed : ∀ N, IsClosed (K N) := fun N ↦
    isClosed_closure.inter (isClosed_singleton.preimage hf)
  have hK_comp : ∀ N, IsCompact (K N) := fun N ↦
    hc.of_isClosed_subset (hK_closed N) (inter_subset_left.trans (htail_sub N))
  have hK_ne : ∀ N, (K N).Nonempty := fun N ↦ by
    have himg_closed : IsClosed (f '' closure (tail N)) :=
      ((hc.of_isClosed_subset isClosed_closure (htail_sub N)).image hf).isClosed
    have hsub : tail (N + 1) ⊆ f '' closure (tail N) := by
      rintro _ ⟨n, hn, rfl⟩
      rw [Set.mem_Ici] at hn
      rcases n with _ | k
      · omega
      · refine ⟨f^[k] x, subset_closure ⟨k, Set.mem_Ici.mpr (by omega), rfl⟩, ?_⟩
        exact (Function.iterate_succ_apply' f k x).symm
    obtain ⟨z, hz, hzy⟩ := closure_minimal hsub himg_closed (hy (N + 1))
    exact ⟨z, hz, hzy⟩
  have hK_dir : Directed (· ⊇ ·) K := fun N₁ N₂ ↦
    ⟨max N₁ N₂,
      inter_subset_inter_left _ (closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left _ _)))),
      inter_subset_inter_left _ (closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_right _ _))))⟩
  obtain ⟨z, hz⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hK_dir hK_ne hK_comp
      hK_closed
  rw [mem_iInter] at hz
  exact ⟨z, mem_iInter.mpr fun N ↦ (hz N).1, (hz 0).2⟩

/-- Unconditional exact invariance $T(\omega^T(x)) = \omega^T(x)$ for any self-homeomorphism
$T : X \simeq_t X$ (requiring zero compactness or separation axioms). -/
theorem image_discreteOmegaLimit_eq (T : X ≃ₜ X) (x : X) :
    ⇑T '' Dynamics.discreteOmegaLimit ⇑T x = Dynamics.discreteOmegaLimit ⇑T x := by
  have hconj : T.IsTopologicalConjugacy ⇑T ⇑T := fun _ ↦ rfl
  rw [hconj.image_discreteOmegaLimit]
  exact discreteOmegaLimit_apply_eq ⇑T x

/-- Unconditional exact inverse invariance $T^{-1}(\omega^T(x)) = \omega^T(x)$ for any
self-homeomorphism $T : X \simeq_t X$. -/
theorem symm_image_discreteOmegaLimit_eq (T : X ≃ₜ X) (x : X) :
    ⇑T.symm '' Dynamics.discreteOmegaLimit ⇑T x = Dynamics.discreteOmegaLimit ⇑T x := by
  have hconj : T.symm.IsTopologicalConjugacy ⇑T ⇑T := fun z ↦ by simp
  rw [hconj.image_discreteOmegaLimit]
  have hsymm : T.symm x = (T ^ (-1 : ℤ)) x := by
    rw [← Dynamics.homeomorph_symm_zpow_apply T 1 x, zpow_one]
  rw [hsymm, discreteOmegaLimit_zpow_eq]

/-- Unconditional exact invariance $T(\alpha^T(x)) = \alpha^T(x)$ of the $\alpha$-limit set under a
self-homeomorphism $T : X \simeq_t X$. -/
theorem image_alphaLimit_eq (T : X ≃ₜ X) (x : X) :
    ⇑T '' alphaLimit T x = alphaLimit T x :=
  symm_image_discreteOmegaLimit_eq T.symm x

/-- Unconditional exact inverse invariance $T^{-1}(\alpha^T(x)) = \alpha^T(x)$ of the
$\alpha$-limit set under a self-homeomorphism $T : X \simeq_t X$. -/
theorem symm_image_alphaLimit_eq (T : X ≃ₜ X) (x : X) :
    ⇑T.symm '' alphaLimit T x = alphaLimit T x :=
  image_discreteOmegaLimit_eq T.symm x

end OrbitsAndLimitSets

section MetricLimitSetAttraction

/-- In any pseudometric space, if $\overline{O^+(x)}$ is compact, then
$\mathrm{infDist}(f^{[m]}(x), \omega_f(x)) \to 0$ as $m \to \infty$. -/
theorem tendsto_infDist_discreteOmegaLimit {X : Type*} [PseudoMetricSpace X] {f : X → X} {x : X}
    (hc : IsCompact (closure (Dynamics.forwardOrbit f x))) :
    Filter.Tendsto (fun m : ℕ ↦ Metric.infDist (f^[m] x) (Dynamics.discreteOmegaLimit f x))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let U : Set X := {z : X | Metric.infDist z (Dynamics.discreteOmegaLimit f x) < ε}
  have hU_open : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hsub : Dynamics.discreteOmegaLimit f x ⊆ U := fun z hz ↦ by
    change Metric.infDist z (Dynamics.discreteOmegaLimit f x) < ε
    rwa [Metric.infDist_zero_of_mem hz]
  have habs : ∃ v ∈ (Filter.atTop : Filter ℕ),
      closure (Set.image2 (fun n y ↦ f^[n] y) v ({x} : Set X)) ⊆
        closure (Dynamics.forwardOrbit f x) :=
    ⟨Set.univ, Filter.univ_mem, by rw [image2_univ_singleton_eq_forwardOrbit]⟩
  obtain ⟨u, hu_mem, hu_sub⟩ :=
    eventually_closure_subset_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset' Filter.atTop
      (fun n y ↦ f^[n] y) {x} hc habs hU_open hsub
  refine Filter.mem_of_superset hu_mem fun m hm ↦ ?_
  have hlt : Metric.infDist (f^[m] x) (Dynamics.discreteOmegaLimit f x) < ε :=
    hu_sub (subset_closure (Set.mem_image2_of_mem hm (Set.mem_singleton x)))
  change dist (Metric.infDist (f^[m] x) (Dynamics.discreteOmegaLimit f x)) 0 < ε
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]

/-- In any pseudometric space, if $\overline{O^-(x)}$ is compact, then
$\mathrm{infDist}((T^{-m})(x), \alpha^T(x)) \to 0$ as $m \to \infty$. -/
theorem tendsto_infDist_alphaLimit {X : Type*} [PseudoMetricSpace X] {T : X ≃ₜ X} {x : X}
    (hc : IsCompact (closure (backwardOrbit T x))) :
    Filter.Tendsto (fun m : ℕ ↦ Metric.infDist ((T ^ (-(m : ℤ))) x) (alphaLimit T x))
      Filter.atTop (𝓝 0) := by
  have hfun : (fun m : ℕ ↦ Metric.infDist ((T ^ (-(m : ℤ))) x) (alphaLimit T x)) =
      fun m : ℕ ↦ Metric.infDist ((⇑T.symm)^[m] x) (Dynamics.discreteOmegaLimit ⇑T.symm x) := by
    ext m
    rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate T.symm m x,
      Dynamics.homeomorph_symm_zpow_apply, alphaLimit_def]
  rw [hfun]
  exact tendsto_infDist_discreteOmegaLimit hc

/-- In a proper pseudometric space, a bounded forward orbit has a nonempty $\omega$-limit set. -/
theorem nonempty_discreteOmegaLimit_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {f : X → X} {x : X} (hb : Bornology.IsBounded (Dynamics.forwardOrbit f x)) :
    (Dynamics.discreteOmegaLimit f x).Nonempty :=
  nonempty_discreteOmegaLimit_of_isCompact_closure hb.isCompact_closure

/-- In a proper pseudometric space, a bounded forward orbit has a compact $\omega$-limit set. -/
theorem isCompact_discreteOmegaLimit_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {f : X → X} {x : X} (hb : Bornology.IsBounded (Dynamics.forwardOrbit f x)) :
    IsCompact (Dynamics.discreteOmegaLimit f x) :=
  isCompact_discreteOmegaLimit_of_isCompact_closure hb.isCompact_closure

/-- In a proper metric space, a bounded forward orbit under a continuous map $f$ satisfies
$f(\omega_f(x)) = \omega_f(x)$. -/
theorem image_discreteOmegaLimit_eq_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {f : X → X} {x : X} (hf : Continuous f)
    (hb : Bornology.IsBounded (Dynamics.forwardOrbit f x)) :
    f '' Dynamics.discreteOmegaLimit f x = Dynamics.discreteOmegaLimit f x :=
  image_discreteOmegaLimit_eq_of_isCompact_closure hf hb.isCompact_closure

/-- In a proper pseudometric space, a bounded forward orbit satisfies
$\mathrm{infDist}(f^{[m]}(x), \omega_f(x)) \to 0$ as $m \to \infty$. -/
theorem tendsto_infDist_discreteOmegaLimit_of_isBounded {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {f : X → X} {x : X} (hb : Bornology.IsBounded (Dynamics.forwardOrbit f x)) :
    Filter.Tendsto (fun m : ℕ ↦ Metric.infDist (f^[m] x) (Dynamics.discreteOmegaLimit f x))
      Filter.atTop (𝓝 0) :=
  tendsto_infDist_discreteOmegaLimit hb.isCompact_closure

/-- In a proper pseudometric space, a bounded backward half-orbit has a nonempty $\alpha$-limit
set. -/
theorem nonempty_alphaLimit_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {T : X ≃ₜ X} {x : X} (hb : Bornology.IsBounded (backwardOrbit T x)) :
    (alphaLimit T x).Nonempty :=
  nonempty_alphaLimit_of_isCompact_closure hb.isCompact_closure

/-- In a proper pseudometric space, a bounded backward half-orbit has a compact $\alpha$-limit
set. -/
theorem isCompact_alphaLimit_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {T : X ≃ₜ X} {x : X} (hb : Bornology.IsBounded (backwardOrbit T x)) :
    IsCompact (alphaLimit T x) :=
  isCompact_alphaLimit_of_isCompact_closure hb.isCompact_closure

/-- In a proper pseudometric space, a bounded backward half-orbit satisfies
$\mathrm{infDist}((T^{-m})(x), \alpha^T(x)) \to 0$ as $m \to \infty$. -/
theorem tendsto_infDist_alphaLimit_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {T : X ≃ₜ X} {x : X} (hb : Bornology.IsBounded (backwardOrbit T x)) :
    Filter.Tendsto (fun m : ℕ ↦ Metric.infDist ((T ^ (-(m : ℤ))) x) (alphaLimit T x))
      Filter.atTop (𝓝 0) :=
  tendsto_infDist_alphaLimit hb.isCompact_closure

end MetricLimitSetAttraction

/-! ### Nontriviality witnesses for continuous additive actions -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsContinuousAddAction`: $\mathbb{R}$ acting on itself by
translation. -/
theorem exists_nontrivial_isContinuousAddAction :
    ∃ (G X : Type) (_ : Nontrivial G) (_ : Nontrivial X) (_ : AddGroup G)
      (_ : TopologicalSpace G) (_ : TopologicalSpace X) (_ : AddAction G X),
      IsContinuousAddAction G X :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    isContinuousAddAction_iff ℝ ℝ |>.mpr inferInstance⟩

/-- Negative `[Nontrivial]` non-tautology witness for `IsContinuousAddAction`: $\mathbb{Z}$
equipped with the indiscrete topology acting on discrete $\mathrm{ZMod}\,2$. -/
theorem exists_nontrivial_not_isContinuousAddAction :
    ∃ (G X : Type) (_ : Nontrivial G) (_ : Nontrivial X) (_ : AddGroup G)
      (_ : TopologicalSpace G) (_ : TopologicalSpace X) (_ : AddAction G X),
      ¬ IsContinuousAddAction G X := by
  let act : AddAction ℤ (ZMod 2) :=
    { vadd := fun m x ↦ (m : ZMod 2) + x
      zero_vadd := fun x ↦ by
        change ((0 : ℤ) : ZMod 2) + x = x
        simp
      add_vadd := fun m n x ↦ by
        change ((m + n : ℤ) : ZMod 2) + x = (m : ZMod 2) + ((n : ZMod 2) + x)
        push_cast
        ring }
  refine ⟨ℤ, ZMod 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance, act, ?_⟩
  intro hcont
  let _ : TopologicalSpace ℤ := ⊤
  let _ : AddAction ℤ (ZMod 2) := act
  have hc : Continuous (fun m : ℤ ↦ m +ᵥ (0 : ZMod 2)) :=
    hcont.continuous_vadd.comp (continuous_id.prodMk continuous_const)
  have hopen : IsOpen ((fun m : ℤ ↦ m +ᵥ (0 : ZMod 2)) ⁻¹' ({0} : Set (ZMod 2))) :=
    (isOpen_discrete ({0} : Set (ZMod 2))).preimage hc
  rw [TopologicalSpace.isOpen_top_iff] at hopen
  rcases hopen with h_empty | h_univ
  · have h0 : (0 : ℤ) ∈ (fun m : ℤ ↦ m +ᵥ (0 : ZMod 2)) ⁻¹' ({0} : Set (ZMod 2)) := by
      change ((0 : ℤ) : ZMod 2) + 0 = 0
      simp
    rw [h_empty] at h0
    exact h0
  · have h1 : (1 : ℤ) ∈ (fun m : ℤ ↦ m +ᵥ (0 : ZMod 2)) ⁻¹' ({0} : Set (ZMod 2)) := by
      rw [h_univ]
      trivial
    change ((1 : ℤ) : ZMod 2) + 0 = 0 at h1
    revert h1
    decide

end Witnesses

end Papers.arxiv_2401_08137
