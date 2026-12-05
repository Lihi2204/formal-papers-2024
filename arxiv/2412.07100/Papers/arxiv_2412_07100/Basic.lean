module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Hadadi, "Lyapunov stability of compact
   sets in locally compact metric spaces", arXiv:2412.07100, https://arxiv.org/abs/2412.07100v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07100/README.md.
-/

public import Mathlib.Dynamics.OmegaLimit
public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Topology.MetricSpace.Thickening

import Mathlib.Topology.Sequences

/-!
# Metric Set Neighborhoods, Semi-Trajectories, Invariant Sets, and $\omega$-Limits

Foundational metric-space neighborhood characterizations, dynamical semi-trajectories, set
invariance properties, and $\omega$-limit compactness and distance convergence for continuous
dynamical systems on metric spaces, formalizing lines 67–259 of Reza Hadadi, *Lyapunov stability
of compact sets in locally compact metric spaces* (`arXiv:2412.07100`).

## Main declarations

* `Papers.arxiv_2412_07100.infDistSphere`,
  `Papers.arxiv_2412_07100.infDistSphere_def`,
  `Papers.arxiv_2412_07100.mem_infDistSphere_iff`,
  `Papers.arxiv_2412_07100.isClosed_infDistSphere`,
  `Papers.arxiv_2412_07100.frontier_cthickening_subset_infDistSphere`,
  `Papers.arxiv_2412_07100.setOf_infDist_lt_eq_thickening`,
  `Papers.arxiv_2412_07100.setOf_infDist_le_eq_cthickening`:
  metric set-distance level sets $H(M, r) = \{x \in X : d(x, M) = r\}$ and bridges to
  `Metric.thickening` and `Metric.cthickening`.
* `Papers.arxiv_2412_07100.exists_thickening_subset_of_isOpen`,
  `Papers.arxiv_2412_07100.exists_infDist_lt_subset_of_isOpen`:
  open neighborhoods of compact sets contain metric thickenings (`\thlabel{L1}`).
* `Papers.arxiv_2412_07100.mem_nhdsSet_iff_exists_thickening_subset`,
  `Papers.arxiv_2412_07100.mem_nhdsSet_iff_exists_infDist_lt_subset`:
  characterization of neighborhoods `U ∈ 𝓝ˢ M` of compact sets via open metric thickenings
  (`\thlabel{P2}`).
* `Papers.arxiv_2412_07100.backwardOrbit`,
  `Papers.arxiv_2412_07100.backwardOrbit_def`,
  `Papers.arxiv_2412_07100.mem_backwardOrbit_iff`,
  `Papers.arxiv_2412_07100.backwardOrbit_eq_forwardOrbit_reverse`,
  `Papers.arxiv_2412_07100.forwardOrbit_eq_image_Ici`:
  negative semi-trajectories $\gamma^-(x)$ and interval-image characterizations.
* `Papers.arxiv_2412_07100.mem_omegaLimit_singleton_atTop_iff_seq`:
  sequential characterization of $\Omega(x) = \mathrm{omegaLimit}\ \mathrm{atTop}\ \varphi\ \{x\}$
  in first-countable spaces.
* `Papers.arxiv_2412_07100.IsBackwardInvariant`,
  `Papers.arxiv_2412_07100.isBackwardInvariant_def`,
  `Papers.arxiv_2412_07100.isBackwardInvariant_of_isInvariant`,
  `Papers.arxiv_2412_07100.isBackwardInvariant_iff_isForwardInvariant_reverse`,
  `Papers.arxiv_2412_07100.isInvariant_iff_isForwardInvariant_and_isBackwardInvariant`:
  negative invariance and decomposition of invariance into forward and backward invariance.
* `Papers.arxiv_2412_07100.isInvariant_iff_biUnion_orbit_eq`,
  `Papers.arxiv_2412_07100.isForwardInvariant_iff_biUnion_forwardOrbit_eq`,
  `Papers.arxiv_2412_07100.isBackwardInvariant_iff_biUnion_backwardOrbit_eq`:
  orbit-union characterizations $\gamma(M) = M$, $\gamma^+(M) = M$, and $\gamma^-(M) = M$
  (`\thlabel{P3}`).
* `Papers.arxiv_2412_07100.isClosed_omegaLimit_singleton`,
  `Papers.arxiv_2412_07100.isInvariant_omegaLimit_singleton`,
  `Papers.arxiv_2412_07100.closure_forwardOrbit_eq_union_omegaLimit`:
  closedness and invariance of $\Omega(x)$ and $\overline{\gamma^+(x)} = \gamma^+(x) \cup \Omega(x)$
  (`\thlabel{P4}`).
* `Papers.arxiv_2412_07100.omegaLimit_singleton_apply`,
  `Papers.arxiv_2412_07100.image_omegaLimit_singleton`,
  `Papers.arxiv_2412_07100.omegaLimit_singleton_eq_apply_and_image`:
  $\Omega(x) = \Omega(\varphi(x, t)) = \varphi(\Omega(x), t)$ (`\thlabel{L4'}`).
* `Papers.arxiv_2412_07100.isInvariant_iUnion`, `Papers.arxiv_2412_07100.isInvariant_iInter`,
  `Papers.arxiv_2412_07100.isForwardInvariant_iUnion`,
  `Papers.arxiv_2412_07100.isForwardInvariant_iInter`,
  `Papers.arxiv_2412_07100.isBackwardInvariant_iUnion`,
  `Papers.arxiv_2412_07100.isBackwardInvariant_iInter`:
  closure of invariant, positively invariant, and negatively invariant sets under arbitrary unions
  and intersections (`\thlabel{P5}`).
* `Papers.arxiv_2412_07100.isForwardInvariant_closure`,
  `Papers.arxiv_2412_07100.isBackwardInvariant_closure`,
  `Papers.arxiv_2412_07100.isInvariant_closure`:
  preservation of positive invariance, negative invariance, and invariance under topological closure
  (`\thlabel{P5'}`).
* `Papers.arxiv_2412_07100.isInvariant_compl_iff`:
  equivalence of invariance of $M$ and invariance of $X \setminus M$ (`\thlabel{P5''}`).
* `Papers.arxiv_2412_07100.exists_isCompact_cthickening`:
  existence of compact closed thickenings $S[M, \varepsilon]$ in locally compact metric spaces
  (`\thlabel{L6}`).
* `Papers.arxiv_2412_07100.exists_isCompact_cthickening_subset`:
  existence of compact closed thickenings inside any neighborhood $N \in \mathcal{N}(M)$
  (`\thlabel{L7}`).
* `Papers.arxiv_2412_07100.nonempty_and_isCompact_omegaLimit_iff_isCompact_closure_forwardOrbit`:
  in a locally compact metric space, $\Omega(x)$ is nonempty and compact if and only if
  $\overline{\gamma^+(x)}$ is compact (`\thlabel{P8}`).
* `Papers.arxiv_2412_07100.tendsto_infDist_omegaLimit_of_isCompact_closure_forwardOrbit`:
  if $\overline{\gamma^+(x)}$ is compact, then $\lim_{t \to \infty} d(\varphi(x, t), \Omega(x)) = 0$
  (`\thlabel{L9}`).

## Source correspondence

* Notation table (lines 81–87): `infDistSphere` ($H(M, r)$), `Metric.thickening`
  ($B(M, r)$ via `setOf_infDist_lt_eq_thickening`), and `Metric.cthickening` ($S[M, r]$ via
  `setOf_infDist_le_eq_cthickening`).
* Definition 1 (line 91): Mathlib's set-neighborhood filter `𝓝ˢ M` (`nhdsSet M`), characterized via
  open supersets by `mem_nhdsSet_iff_exists`.
* Lemma 1 (`\thlabel{L1}`, line 95): `exists_thickening_subset_of_isOpen`,
  `exists_infDist_lt_subset_of_isOpen`.
* Proposition 2 (`\thlabel{P2}`, line 107): `mem_nhdsSet_iff_exists_thickening_subset`,
  `mem_nhdsSet_iff_exists_infDist_lt_subset`.
* Definition 2 (line 117): Mathlib's `Flow ℝ X`.
* Definition 3 (line 129): `Flow.orbit`, `Flow.forwardOrbit`, `backwardOrbit`,
  `forwardOrbit_eq_image_Ici`, `backwardOrbit_eq_forwardOrbit_reverse`.
* Definition 4 (line 140): `omegaLimit Filter.atTop φ {x}` and
  `mem_omegaLimit_singleton_atTop_iff_seq`.
* Definition 5 (line 149): `IsInvariant`, `IsForwardInvariant`, `IsBackwardInvariant`,
  `isBackwardInvariant_iff_isForwardInvariant_reverse`,
  `isInvariant_iff_isForwardInvariant_and_isBackwardInvariant`.
* Proposition 3 (`\thlabel{P3}`, line 158): `isInvariant_iff_biUnion_orbit_eq`,
  `isForwardInvariant_iff_biUnion_forwardOrbit_eq`,
  `isBackwardInvariant_iff_biUnion_backwardOrbit_eq`.
* Proposition 4 (`\thlabel{P4}`, line 168): `isClosed_omegaLimit_singleton`,
  `isInvariant_omegaLimit_singleton`, `closure_forwardOrbit_eq_union_omegaLimit`.
* Lemma 5 (`\thlabel{L4'}`, line 188): `omegaLimit_singleton_apply`,
  `image_omegaLimit_singleton`, `omegaLimit_singleton_eq_apply_and_image`.
* Proposition 6 (`\thlabel{P5}`, line 198): `isInvariant_iUnion`, `isInvariant_iInter`,
  `isForwardInvariant_iUnion`, `isForwardInvariant_iInter`, `isBackwardInvariant_iUnion`,
  `isBackwardInvariant_iInter`.
* Proposition 7 (`\thlabel{P5'}`, line 206): `isForwardInvariant_closure`,
  `isBackwardInvariant_closure`, `isInvariant_closure`.
* Proposition 8 (`\thlabel{P5''}`, line 214): `isInvariant_compl_iff`.
* Lemma 9 (`\thlabel{L6}`, line 221): `exists_isCompact_cthickening`.
* Lemma 10 (`\thlabel{L7}`, line 231): `exists_isCompact_cthickening_subset`.
* Proposition 11 (`\thlabel{P8}`, line 240):
  `nonempty_and_isCompact_omegaLimit_iff_isCompact_closure_forwardOrbit`.
* Lemma 12 (`\thlabel{L9}`, line 251):
  `tendsto_infDist_omegaLimit_of_isCompact_closure_forwardOrbit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07100

open Filter Function Set Topology _root_.Flow

/-! ### Metric set-distance level sets and neighborhoods of compact sets -/

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- The set $H(M, r) = \{x \in X : d(x, M) = r\}$ of points at infimum distance $r$ from $M$. -/
@[expose] def infDistSphere (M : Set X) (r : ℝ) : Set X :=
  {x : X | Metric.infDist x M = r}

/-- Definitional expansion of `infDistSphere`. -/
theorem infDistSphere_def (M : Set X) (r : ℝ) :
    infDistSphere M r = {x : X | Metric.infDist x M = r} :=
  rfl

@[simp, grind =]
theorem mem_infDistSphere_iff {M : Set X} {r : ℝ} {x : X} :
    x ∈ infDistSphere M r ↔ Metric.infDist x M = r :=
  Iff.rfl

/-- For every subset $M \subseteq X$ and $r \in \mathbb{R}$, the distance level set
$H(M, r) = \{x \in X : d(x, M) = r\}$ is closed. -/
theorem isClosed_infDistSphere (M : Set X) (r : ℝ) : IsClosed (infDistSphere M r) :=
  isClosed_eq (Metric.continuous_infDist_pt M) continuous_const

/-- For a nonempty set $M \subseteq X$, the strict sublevel set $\{x \in X : d(x, M) < r\}$
coincides with the open metric thickening `Metric.thickening r M`. -/
theorem setOf_infDist_lt_eq_thickening {M : Set X} (hM : M.Nonempty) (r : ℝ) :
    {x : X | Metric.infDist x M < r} = Metric.thickening r M := by
  ext x
  exact (Metric.mem_thickening_iff_infDist_lt hM).symm

/-- For a nonempty set $M \subseteq X$ and $r \ge 0$, the closed sublevel set
$\{x \in X : d(x, M) \le r\}$ coincides with the closed metric thickening
`Metric.cthickening r M`. -/
theorem setOf_infDist_le_eq_cthickening {M : Set X} (hM : M.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    {x : X | Metric.infDist x M ≤ r} = Metric.cthickening r M := by
  ext x
  exact (TauCeti.mem_cthickening_iff_infDist_le hM hr).symm

/-- For a nonempty set $M \subseteq X$ and $r \ge 0$, the topological frontier of the closed
thickening `Metric.cthickening r M` is contained in `infDistSphere M r`. -/
theorem frontier_cthickening_subset_infDistSphere {M : Set X} (hM : M.Nonempty) {r : ℝ}
    (hr : 0 ≤ r) :
    frontier (Metric.cthickening r M) ⊆ infDistSphere M r := by
  rw [← setOf_infDist_le_eq_cthickening hM hr]
  exact frontier_le_subset_eq (Metric.continuous_infDist_pt M) continuous_const

/-- Every open neighborhood $O$ of a compact set $M$ (i.e., $O$ is open with $M \subseteq O$,
matching `O ∈ 𝓝ˢ M` via `mem_nhdsSet_iff_exists`) contains `Metric.thickening ε M` for some
$\varepsilon > 0$. -/
theorem exists_thickening_subset_of_isOpen {M O : Set X} (hM : IsCompact M) (hO : IsOpen O)
    (hMO : M ⊆ O) :
    ∃ ε > 0, Metric.thickening ε M ⊆ O :=
  hM.exists_thickening_subset_open hO hMO

/-- Every open neighborhood $O$ of a nonempty compact set $M$ contains the open set-distance
neighborhood $B(M, \varepsilon) = \{x \in X : d(x, M) < \varepsilon\}$ for some $\varepsilon > 0$.
-/
theorem exists_infDist_lt_subset_of_isOpen {M O : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    (hO : IsOpen O) (hMO : M ⊆ O) :
    ∃ ε > 0, {x : X | Metric.infDist x M < ε} ⊆ O := by
  obtain ⟨ε, hε, hsub⟩ := exists_thickening_subset_of_isOpen hM hO hMO
  exact ⟨ε, hε, (setOf_infDist_lt_eq_thickening hne ε).symm ▸ hsub⟩

/-- A set $U \subseteq X$ is a neighborhood of a compact set $M \subseteq X$ (`U ∈ 𝓝ˢ M`, i.e., $U$
contains an open set containing $M$ by `mem_nhdsSet_iff_exists`) if and only if there exists
$\varepsilon > 0$ such that `Metric.thickening ε M ⊆ U`. -/
theorem mem_nhdsSet_iff_exists_thickening_subset {M U : Set X} (hM : IsCompact M) :
    U ∈ 𝓝ˢ M ↔ ∃ ε > 0, Metric.thickening ε M ⊆ U :=
  (Metric.hasBasis_nhdsSet_thickening hM).mem_iff

/-- A set $U \subseteq X$ is a neighborhood of a nonempty compact set $M \subseteq X$ (`U ∈ 𝓝ˢ M`,
characterized via open supersets by `mem_nhdsSet_iff_exists`) if and only if there exists
$\varepsilon > 0$ such that $B(M, \varepsilon) = \{x \in X : d(x, M) < \varepsilon\} \subseteq U$.
-/
theorem mem_nhdsSet_iff_exists_infDist_lt_subset {M U : Set X} (hM : IsCompact M)
    (hne : M.Nonempty) :
    U ∈ 𝓝ˢ M ↔ ∃ ε > 0, {x : X | Metric.infDist x M < ε} ⊆ U := by
  rw [mem_nhdsSet_iff_exists_thickening_subset hM]
  exact exists_congr fun ε ↦ and_congr_right fun _ ↦
    by rw [setOf_infDist_lt_eq_thickening hne ε]

end PseudoMetricSpace

section LocallyCompactMetricSpace

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

/-- In a locally compact metric space $X$, every nonempty compact subset $M \subseteq X$ admits
$\varepsilon > 0$ such that its closed thickening `Metric.cthickening ε M` is compact. -/
theorem exists_isCompact_cthickening {M : Set X} (hM : IsCompact M) (hne : M.Nonempty) :
    ∃ ε > 0, IsCompact (Metric.cthickening ε M) := by
  let _ : Nonempty X := hne.nonempty
  exact hM.exists_isCompact_cthickening

/-- In a locally compact metric space $X$, for every neighborhood $N \in \mathcal{N}(M)$ of a
nonempty compact set $M \subseteq X$, there exists $\varepsilon > 0$ such that
`Metric.cthickening ε M` is compact and contained in $N$. -/
theorem exists_isCompact_cthickening_subset {M N : Set X} (hM : IsCompact M) (hne : M.Nonempty)
    (hN : N ∈ 𝓝ˢ M) :
    ∃ ε > 0, IsCompact (Metric.cthickening ε M) ∧ Metric.cthickening ε M ⊆ N := by
  obtain ⟨r, hr, hr_comp⟩ := exists_isCompact_cthickening hM hne
  obtain ⟨r', hr', hr'_sub⟩ := (Metric.hasBasis_nhdsSet_cthickening hM).mem_iff.mp hN
  refine ⟨min r r', lt_min hr hr', ?_, ?_⟩
  · exact hr_comp.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_left r r') M)
  · exact (Metric.cthickening_mono (min_le_right r r') M).trans hr'_sub

end LocallyCompactMetricSpace

/-! ### Negative invariance and invariant-set operations -/

section Invariance

/-- A subset $s \subseteq \alpha$ is backward-invariant (negatively invariant) under
$\phi : \tau \to \alpha \to \alpha$ if $\phi_t(s) \subseteq s$ for all $t \le 0$. -/
@[expose] def IsBackwardInvariant {τ α : Type*} [Preorder τ] [Zero τ] (ϕ : τ → α → α)
    (s : Set α) : Prop :=
  ∀ ⦃t⦄, t ≤ 0 → MapsTo (ϕ t) s s

/-- Definitional expansion of `IsBackwardInvariant`. -/
theorem isBackwardInvariant_def {τ α : Type*} [Preorder τ] [Zero τ] (ϕ : τ → α → α) (s : Set α) :
    IsBackwardInvariant ϕ s ↔ ∀ ⦃t⦄, t ≤ 0 → MapsTo (ϕ t) s s :=
  Iff.rfl

/-- Every invariant subset is backward-invariant. -/
theorem isBackwardInvariant_of_isInvariant {τ α : Type*} [Preorder τ] [Zero τ] {ϕ : τ → α → α}
    {s : Set α} (h : IsInvariant ϕ s) : IsBackwardInvariant ϕ s :=
  fun t _ht ↦ h t

/-- Over a linearly ordered time type, a subset is invariant if and only if it is both forward-
and backward-invariant. -/
theorem isInvariant_iff_isForwardInvariant_and_isBackwardInvariant {τ α : Type*} [LinearOrder τ]
    [Zero τ] {ϕ : τ → α → α} {s : Set α} :
    IsInvariant ϕ s ↔ IsForwardInvariant ϕ s ∧ IsBackwardInvariant ϕ s := by
  refine ⟨fun h ↦ ⟨h.isForwardInvariant, isBackwardInvariant_of_isInvariant h⟩, fun ⟨hf, hb⟩ t ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · exact hf ht
  · exact hb ht

/-- The union of an arbitrary indexed family of $\phi$-invariant subsets is $\phi$-invariant. -/
theorem isInvariant_iUnion {ι τ α : Type*} {ϕ : τ → α → α} {M : ι → Set α}
    (h : ∀ i, IsInvariant ϕ (M i)) : IsInvariant ϕ (⋃ i, M i) := by
  intro t x hx
  rcases mem_iUnion.mp hx with ⟨i, hxi⟩
  exact mem_iUnion.mpr ⟨i, h i t hxi⟩

/-- The intersection of an arbitrary indexed family of $\phi$-invariant subsets is
$\phi$-invariant. -/
theorem isInvariant_iInter {ι τ α : Type*} {ϕ : τ → α → α} {M : ι → Set α}
    (h : ∀ i, IsInvariant ϕ (M i)) : IsInvariant ϕ (⋂ i, M i) := by
  intro t x hx
  exact mem_iInter.mpr fun i ↦ h i t (mem_iInter.mp hx i)

/-- The union of an arbitrary indexed family of forward-invariant subsets is forward-invariant. -/
theorem isForwardInvariant_iUnion {ι τ α : Type*} [Preorder τ] [Zero τ] {ϕ : τ → α → α}
    {M : ι → Set α} (h : ∀ i, IsForwardInvariant ϕ (M i)) : IsForwardInvariant ϕ (⋃ i, M i) := by
  intro t ht x hx
  rcases mem_iUnion.mp hx with ⟨i, hxi⟩
  exact mem_iUnion.mpr ⟨i, h i ht hxi⟩

/-- The intersection of an arbitrary indexed family of forward-invariant subsets is
forward-invariant. -/
theorem isForwardInvariant_iInter {ι τ α : Type*} [Preorder τ] [Zero τ] {ϕ : τ → α → α}
    {M : ι → Set α} (h : ∀ i, IsForwardInvariant ϕ (M i)) : IsForwardInvariant ϕ (⋂ i, M i) := by
  intro t ht x hx
  exact mem_iInter.mpr fun i ↦ h i ht (mem_iInter.mp hx i)

/-- The union of an arbitrary indexed family of backward-invariant subsets is backward-invariant. -/
theorem isBackwardInvariant_iUnion {ι τ α : Type*} [Preorder τ] [Zero τ] {ϕ : τ → α → α}
    {M : ι → Set α} (h : ∀ i, IsBackwardInvariant ϕ (M i)) : IsBackwardInvariant ϕ (⋃ i, M i) := by
  intro t ht x hx
  rcases mem_iUnion.mp hx with ⟨i, hxi⟩
  exact mem_iUnion.mpr ⟨i, h i ht hxi⟩

/-- The intersection of an arbitrary indexed family of backward-invariant subsets is
backward-invariant. -/
theorem isBackwardInvariant_iInter {ι τ α : Type*} [Preorder τ] [Zero τ] {ϕ : τ → α → α}
    {M : ι → Set α} (h : ∀ i, IsBackwardInvariant ϕ (M i)) : IsBackwardInvariant ϕ (⋂ i, M i) := by
  intro t ht x hx
  exact mem_iInter.mpr fun i ↦ h i ht (mem_iInter.mp hx i)

/-- If $M \subseteq X$ is invariant under a flow $\varphi$, then its topological closure
$\overline{M}$ is also invariant under $\varphi$. -/
theorem isInvariant_closure {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X] [AddZero τ]
    {φ : Flow τ X} {M : Set X} (h : IsInvariant φ M) : IsInvariant φ (closure M) :=
  fun t ↦ (h t).closure (φ.continuous_toFun t)

/-- If $M \subseteq X$ is forward-invariant under a flow $\varphi$, then its topological closure
$\overline{M}$ is also forward-invariant under $\varphi$. -/
theorem isForwardInvariant_closure {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X]
    [AddZero τ] [Preorder τ] {φ : Flow τ X} {M : Set X} (h : IsForwardInvariant φ M) :
    IsForwardInvariant φ (closure M) :=
  fun t ht ↦ (h ht).closure (φ.continuous_toFun t)

/-- If $M \subseteq X$ is backward-invariant under a flow $\varphi$, then its topological closure
$\overline{M}$ is also backward-invariant under $\varphi$. -/
theorem isBackwardInvariant_closure {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X]
    [AddZero τ] [Preorder τ] {φ : Flow τ X} {M : Set X} (h : IsBackwardInvariant φ M) :
    IsBackwardInvariant φ (closure M) :=
  fun t ht ↦ (h ht).closure (φ.continuous_toFun t)

end Invariance

/-! ### Dynamical systems, semi-trajectories, and $\omega$-limit sets -/

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- The negative semi-trajectory $\gamma^-(x) = \{\varphi(x, t) : t \le 0\}$ through $x \in X$
under a continuous real flow $\varphi$. -/
@[expose] def backwardOrbit (φ : Flow ℝ X) (x : X) : Set X :=
  (fun t : ℝ ↦ φ t x) '' Set.Iic 0

/-- Definitional expansion of `backwardOrbit`. -/
theorem backwardOrbit_def (φ : Flow ℝ X) (x : X) :
    backwardOrbit φ x = (fun t : ℝ ↦ φ t x) '' Set.Iic 0 :=
  rfl

@[simp, grind =]
theorem mem_backwardOrbit_iff {φ : Flow ℝ X} {x y : X} :
    y ∈ backwardOrbit φ x ↔ ∃ t ≤ (0 : ℝ), φ t x = y := by
  simp [backwardOrbit_def]

/-- The positive semi-trajectory `Flow.forwardOrbit φ x` coincides with the image of $[0, \infty)$
under $t \mapsto \varphi(x, t)$. -/
theorem forwardOrbit_eq_image_Ici (φ : Flow ℝ X) (x : X) :
    φ.forwardOrbit x = (fun t : ℝ ↦ φ t x) '' Set.Ici 0 := by
  ext y
  rw [forwardOrbit_eq_range_nonneg]
  simp only [mem_range, Subtype.exists, exists_prop, mem_image, mem_Ici]

/-- The negative semi-trajectory of $\varphi$ through $x$ coincides with the positive
semi-trajectory of the time-reversed flow $\varphi.\mathrm{reverse}$ through $x$. -/
theorem backwardOrbit_eq_forwardOrbit_reverse (φ : Flow ℝ X) (x : X) :
    backwardOrbit φ x = φ.reverse.forwardOrbit x := by
  rw [forwardOrbit_eq_image_Ici]
  ext y
  simp only [mem_backwardOrbit_iff, mem_image, mem_Ici, reverse_apply]
  exact ⟨fun ⟨t, ht, htx⟩ ↦ ⟨-t, neg_nonneg.mpr ht, by rwa [neg_neg]⟩,
    fun ⟨t, ht, htx⟩ ↦ ⟨-t, neg_nonpos.mpr ht, htx⟩⟩

@[simp, grind =]
theorem isBackwardInvariant_iff_isForwardInvariant_reverse {φ : Flow ℝ X} {M : Set X} :
    IsBackwardInvariant φ M ↔ IsForwardInvariant φ.reverse M := by
  constructor
  · intro h t ht x hx
    exact h (neg_nonpos.mpr ht) hx
  · intro h t ht x hx
    simpa only [reverse_apply, neg_neg] using h (neg_nonneg.mpr ht) hx

/-- A subset $M \subseteq X$ is invariant under $\varphi$ if and only if
$\gamma(M) = \bigcup_{x \in M} \gamma(x) = M$. -/
theorem isInvariant_iff_biUnion_orbit_eq {φ : Flow ℝ X} {M : Set X} :
    IsInvariant φ M ↔ ⋃ x ∈ M, φ.orbit x = M := by
  constructor
  · intro h
    refine Subset.antisymm (iUnion₂_subset fun x hx ↦ ?_) fun x hx ↦
      mem_biUnion hx (φ.mem_orbit_self x)
    rintro y ⟨t, rfl⟩
    exact h t hx
  · intro h t x hx
    rw [← h]
    exact mem_biUnion hx (φ.mem_orbit x t)

/-- A subset $M \subseteq X$ is positively invariant under $\varphi$ if and only if
$\gamma^+(M) = \bigcup_{x \in M} \gamma^+(x) = M$. -/
theorem isForwardInvariant_iff_biUnion_forwardOrbit_eq {φ : Flow ℝ X} {M : Set X} :
    IsForwardInvariant φ M ↔ ⋃ x ∈ M, φ.forwardOrbit x = M := by
  constructor
  · intro h
    refine Subset.antisymm (iUnion₂_subset fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [forwardOrbit_eq_image_Ici]
      rintro y ⟨t, ht, rfl⟩
      exact h ht hx
    · refine mem_biUnion hx ?_
      rw [forwardOrbit_eq_image_Ici]
      exact ⟨0, le_rfl, φ.map_zero_apply x⟩
  · intro h t ht x hx
    rw [← h]
    refine mem_biUnion hx ?_
    rw [forwardOrbit_eq_image_Ici]
    exact ⟨t, ht, rfl⟩

/-- A subset $M \subseteq X$ is negatively invariant under $\varphi$ if and only if
$\gamma^-(M) = \bigcup_{x \in M} \gamma^-(x) = M$. -/
theorem isBackwardInvariant_iff_biUnion_backwardOrbit_eq {φ : Flow ℝ X} {M : Set X} :
    IsBackwardInvariant φ M ↔ ⋃ x ∈ M, backwardOrbit φ x = M := by
  rw [isBackwardInvariant_iff_isForwardInvariant_reverse,
    isForwardInvariant_iff_biUnion_forwardOrbit_eq]
  simp_rw [backwardOrbit_eq_forwardOrbit_reverse]

/-- A subset $M \subseteq X$ is invariant under $\varphi$ if and only if its complement
$X \setminus M$ is invariant under $\varphi$. -/
theorem isInvariant_compl_iff {φ : Flow ℝ X} {M : Set X} :
    IsInvariant φ Mᶜ ↔ IsInvariant φ M := by
  have haux : ∀ {S : Set X}, IsInvariant φ S → IsInvariant φ Sᶜ := by
    intro S hS t x hx hmem
    exact hx (by simpa only [map_neg_apply_map] using hS (-t) hmem)
  exact ⟨fun h ↦ compl_compl M ▸ haux h, haux⟩

/-- In a first-countable topological space $X$, a point $y \in X$ belongs to the $\omega$-limit set
$\Omega(x) = \mathrm{omegaLimit}\ \mathrm{atTop}\ \varphi\ \{x\}$ if and only if there exists a
sequence $t_n \to +\infty$ in $\mathbb{R}$ such that $\varphi(x, t_n) \to y$. -/
theorem mem_omegaLimit_singleton_atTop_iff_seq [FirstCountableTopology X] {φ : Flow ℝ X}
    {x y : X} :
    y ∈ omegaLimit Filter.atTop φ {x} ↔
      ∃ t : ℕ → ℝ,
        Filter.Tendsto t Filter.atTop Filter.atTop ∧
          Filter.Tendsto (fun n ↦ φ (t n) x) Filter.atTop (𝓝 y) := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
  constructor
  · intro h
    obtain ⟨U, hU⟩ := (𝓝 y).exists_antitone_basis
    have hstep : ∀ n : ℕ, ∃ r : ℝ, (n : ℝ) ≤ r ∧ φ r x ∈ U n := fun n ↦
      frequently_atTop.mp (h (U n) (hU.mem n)) (n : ℝ)
    choose t ht_ge ht_mem using hstep
    refine ⟨t, tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop, ?_⟩
    rw [hU.tendsto_right_iff]
    intro N _
    filter_upwards [eventually_ge_atTop N] with n hn using hU.antitone hn (ht_mem n)
  · rintro ⟨t, ht_top, ht_lim⟩ s hs
    rw [frequently_atTop]
    intro a
    obtain ⟨n, hna, hns⟩ :=
      ((ht_top.eventually (eventually_ge_atTop a)).and (ht_lim.eventually hs)).exists
    exact ⟨t n, hna, hns⟩

/-- For any $x \in X$, the $\omega$-limit set $\Omega(x)$ is closed. -/
theorem isClosed_omegaLimit_singleton (φ : Flow ℝ X) (x : X) :
    IsClosed (omegaLimit Filter.atTop φ {x}) :=
  isClosed_omegaLimit Filter.atTop φ {x}

/-- For any $x \in X$, the $\omega$-limit set $\Omega(x)$ is invariant under $\varphi$. -/
theorem isInvariant_omegaLimit_singleton (φ : Flow ℝ X) (x : X) :
    IsInvariant φ (omegaLimit Filter.atTop φ {x}) :=
  φ.isInvariant_omegaLimit Filter.atTop {x} fun t ↦ tendsto_atTop_add_const_left atTop t tendsto_id

/-- In a Hausdorff space $X$, the closure of the positive semi-trajectory through $x$ decomposes as
$\overline{\gamma^+(x)} = \gamma^+(x) \cup \Omega(x)$. -/
theorem closure_forwardOrbit_eq_union_omegaLimit [T2Space X] (φ : Flow ℝ X) (x : X) :
    closure (φ.forwardOrbit x) = φ.forwardOrbit x ∪ omegaLimit Filter.atTop φ {x} := by
  refine Subset.antisymm ?_ (union_subset subset_closure ?_)
  · intro y hy
    by_cases hy_om : y ∈ omegaLimit Filter.atTop φ {x}
    · exact Or.inr hy_om
    · left
      rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently,
        not_forall] at hy_om
      rcases hy_om with ⟨V, hV_not⟩
      rw [Classical.not_imp, not_frequently, eventually_atTop] at hV_not
      rcases hV_not with ⟨hVy, T, hT⟩
      have hsub : φ.forwardOrbit x ⊆
          (fun t : ℝ ↦ φ t x) '' Set.Icc 0 (max T 0) ∪
            (fun t : ℝ ↦ φ t x) '' Set.Ici (max T 0) := by
        rw [forwardOrbit_eq_image_Ici]
        rintro z ⟨t, ht : 0 ≤ t, rfl⟩
        rcases le_total t (max T 0) with hle | hge
        · exact Or.inl ⟨t, ⟨ht, hle⟩, rfl⟩
        · exact Or.inr ⟨t, hge, rfl⟩
      have hy_union : y ∈ closure ((fun t : ℝ ↦ φ t x) '' Set.Icc 0 (max T 0)) ∪
          closure ((fun t : ℝ ↦ φ t x) '' Set.Ici (max T 0)) := by
        rw [← closure_union]
        exact closure_mono hsub hy
      rcases hy_union with hy_seg | hy_tail
      · have hcomp : IsCompact ((fun t : ℝ ↦ φ t x) '' Set.Icc 0 (max T 0)) :=
          isCompact_Icc.image (φ.continuous continuous_id continuous_const)
        rw [hcomp.isClosed.closure_eq] at hy_seg
        rcases hy_seg with ⟨t, ⟨ht0, _⟩, rfl⟩
        rw [forwardOrbit_eq_image_Ici]
        exact ⟨t, ht0, rfl⟩
      · exfalso
        obtain ⟨z, hzV, t, ht, rfl⟩ := mem_closure_iff_nhds.mp hy_tail V hVy
        exact hT t ((le_max_left T 0).trans ht) hzV
  · intro y hy
    have hmem : y ∈ closure (image2 φ (Set.Ici (0 : ℝ)) ({x} : Set X)) :=
      omegaLimit_subset_closure_image2 Filter.atTop φ {x} (Ici_mem_atTop (0 : ℝ)) hy
    have heq : image2 φ (Set.Ici (0 : ℝ)) ({x} : Set X) = φ.forwardOrbit x := by
      rw [forwardOrbit_eq_image_Ici]
      ext z
      simp
    rwa [heq] at hmem

@[simp]
theorem omegaLimit_singleton_apply (φ : Flow ℝ X) (t : ℝ) (x : X) :
    omegaLimit Filter.atTop φ {φ t x} = omegaLimit Filter.atTop φ {x} := by
  simpa only [image_singleton] using
    φ.omegaLimit_image_eq Filter.atTop {x}
      (fun s ↦ tendsto_atTop_add_const_right atTop s tendsto_id) t

@[simp]
theorem image_omegaLimit_singleton (φ : Flow ℝ X) (t : ℝ) (x : X) :
    φ t '' omegaLimit Filter.atTop φ {x} = omegaLimit Filter.atTop φ {x} :=
  (φ.isInvariant_iff_image_eq _).mp (isInvariant_omegaLimit_singleton φ x) t

/-- For any $x \in X$ and $t \in \mathbb{R}$,
$\Omega(x) = \Omega(\varphi(x, t)) = \varphi(\Omega(x), t)$. -/
theorem omegaLimit_singleton_eq_apply_and_image (φ : Flow ℝ X) (t : ℝ) (x : X) :
    omegaLimit Filter.atTop φ {x} = omegaLimit Filter.atTop φ {φ t x} ∧
      omegaLimit Filter.atTop φ {φ t x} = φ t '' omegaLimit Filter.atTop φ {x} := by
  simp

end TopologicalSpace

/-! ### Local compactness, $\omega$-limit compactness, and distance convergence -/

section OmegaLimitCompact

/-- If $\overline{\gamma^+(x)}$ is compact in a pseudometric space $X$, then
$\lim_{t \to \infty} d(\varphi(x, t), \Omega(x)) = 0$. -/
theorem tendsto_infDist_omegaLimit_of_isCompact_closure_forwardOrbit {X : Type*}
    [PseudoMetricSpace X] {φ : Flow ℝ X} {x : X}
    (hcomp : IsCompact (closure (φ.forwardOrbit x))) :
    Filter.Tendsto
      (fun t : ℝ ↦ Metric.infDist (φ t x) (omegaLimit Filter.atTop φ {x}))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let U : Set X := {z : X | Metric.infDist z (omegaLimit Filter.atTop φ {x}) < ε}
  have hU_open : IsOpen U :=
    isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have hU_sub : omegaLimit Filter.atTop φ {x} ⊆ U := fun z hz ↦ by
    change Metric.infDist z (omegaLimit Filter.atTop φ {x}) < ε
    rwa [Metric.infDist_zero_of_mem hz]
  have habs : ∃ v ∈ (Filter.atTop : Filter ℝ),
      closure (image2 φ v ({x} : Set X)) ⊆ closure (φ.forwardOrbit x) := by
    refine ⟨Set.Ici 0, Ici_mem_atTop 0, closure_mono ?_⟩
    rw [forwardOrbit_eq_image_Ici]
    rintro z ⟨t, ht, y, hy, rfl⟩
    rw [mem_singleton_iff.mp hy]
    exact ⟨t, ht, rfl⟩
  obtain ⟨u, hu_mem, hu_sub⟩ :=
    eventually_closure_subset_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset'
      Filter.atTop φ {x} hcomp habs hU_open hU_sub
  obtain ⟨T, hT⟩ := mem_atTop_sets.mp hu_mem
  refine ⟨T, fun t ht ↦ ?_⟩
  have hmem : φ t x ∈ U := hu_sub (subset_closure ⟨t, hT t ht, x, mem_singleton x, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact hmem

/-- In a locally compact metric space $X$, for each $x \in X$, the $\omega$-limit set $\Omega(x)$
is nonempty and compact if and only if $\overline{\gamma^+(x)}$ is compact. -/
theorem nonempty_and_isCompact_omegaLimit_iff_isCompact_closure_forwardOrbit {X : Type*}
    [MetricSpace X] [LocallyCompactSpace X] (φ : Flow ℝ X) (x : X) :
    (omegaLimit Filter.atTop φ {x}).Nonempty ∧ IsCompact (omegaLimit Filter.atTop φ {x}) ↔
      IsCompact (closure (φ.forwardOrbit x)) := by
  let Ω : Set X := omegaLimit Filter.atTop φ {x}
  have habs : ∃ v ∈ (Filter.atTop : Filter ℝ),
      closure (image2 φ v ({x} : Set X)) ⊆ closure (φ.forwardOrbit x) := by
    refine ⟨Set.Ici 0, Ici_mem_atTop 0, closure_mono ?_⟩
    rw [forwardOrbit_eq_image_Ici]
    rintro z ⟨t, ht, y, hy, rfl⟩
    rw [mem_singleton_iff.mp hy]
    exact ⟨t, ht, rfl⟩
  constructor
  · rintro ⟨hΩ_ne, hΩ_comp⟩
    obtain ⟨ε, hε_pos, hS_comp⟩ := exists_isCompact_cthickening hΩ_comp hΩ_ne
    let S : Set X := Metric.cthickening ε Ω
    have htail : ∃ T ≥ (0 : ℝ), ∀ t ≥ T, φ t x ∈ S := by
      by_contra hnot
      push Not at hnot
      obtain ⟨w₀, hw₀⟩ := hΩ_ne
      have hw₀_cl := (mem_omegaLimit_singleton_iff_mapClusterPt Filter.atTop φ x w₀).mp hw₀
      have hw₀_freq : ∃ᶠ t in Filter.atTop, φ t x ∈ Metric.thickening ε Ω :=
        mapClusterPt_iff_frequently.mp hw₀_cl (Metric.thickening ε Ω)
          (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hε_pos Ω hw₀))
      have hhit : ∀ N : ℕ, ∃ s ≥ (N : ℝ), φ s x ∈ frontier S := by
        intro N
        obtain ⟨t₁, ht₁_ge, ht₁_in⟩ := frequently_atTop.mp hw₀_freq (max (N : ℝ) 0)
        have ht₁_N : (N : ℝ) ≤ t₁ := (le_max_left (N : ℝ) 0).trans ht₁_ge
        have ht₁_0 : (0 : ℝ) ≤ t₁ := (le_max_right (N : ℝ) 0).trans ht₁_ge
        obtain ⟨t₂, ht₂_ge, ht₂_out⟩ := hnot t₁ ht₁_0
        have h_in_int : φ t₁ x ∈ interior S :=
          Metric.thickening_subset_interior_cthickening ε Ω ht₁_in
        have hconn : IsPreconnected ((fun t : ℝ ↦ φ t x) '' Set.Icc t₁ t₂) :=
          isPreconnected_Icc.image _
            (φ.continuous continuous_id continuous_const).continuousOn
        have h_inter_int : (((fun t : ℝ ↦ φ t x) '' Set.Icc t₁ t₂) ∩ interior S).Nonempty :=
          ⟨φ t₁ x, ⟨t₁, ⟨le_rfl, ht₂_ge⟩, rfl⟩, h_in_int⟩
        have h_inter_compl : (((fun t : ℝ ↦ φ t x) '' Set.Icc t₁ t₂) ∩ Sᶜ).Nonempty :=
          ⟨φ t₂ x, ⟨t₂, ⟨ht₂_ge, le_rfl⟩, rfl⟩, ht₂_out⟩
        have h_not_sub : ¬ ((fun t : ℝ ↦ φ t x) '' Set.Icc t₁ t₂) ⊆ interior S ∪ Sᶜ := by
          intro hsub
          obtain ⟨z, -, hz_int, hz_compl⟩ :=
            hconn (interior S) Sᶜ isOpen_interior Metric.isClosed_cthickening.isOpen_compl
              hsub h_inter_int h_inter_compl
          exact hz_compl (interior_subset hz_int)
        obtain ⟨z, ⟨s, ⟨hs₁, _⟩, rfl⟩, hzs⟩ := Set.not_subset.mp h_not_sub
        have hs_front : φ s x ∈ frontier S := by
          rw [frontier, Metric.isClosed_cthickening.closure_eq]
          refine ⟨?_, fun h_int ↦ hzs (Or.inl h_int)⟩
          by_contra h_not_S
          exact hzs (Or.inr h_not_S)
        exact ⟨s, ht₁_N.trans hs₁, hs_front⟩
      choose s hs_ge hs_front using hhit
      have hs_top : Filter.Tendsto s Filter.atTop Filter.atTop :=
        tendsto_atTop_mono hs_ge tendsto_natCast_atTop_atTop
      have hF_comp : IsCompact (frontier S) :=
        hS_comp.of_isClosed_subset isClosed_frontier
          (frontier_subset_iff_isClosed.mpr Metric.isClosed_cthickening)
      obtain ⟨y, hy_front, ψ, hψ_mono, hy_lim⟩ := hF_comp.tendsto_subseq hs_front
      have hy_Ω : y ∈ Ω := by
        rw [mem_omegaLimit_singleton_atTop_iff_seq]
        exact ⟨s ∘ ψ, hs_top.comp hψ_mono.tendsto_atTop, hy_lim⟩
      have hy_dist : Metric.infDist y Ω = ε :=
        frontier_cthickening_subset_infDistSphere ⟨w₀, hw₀⟩ hε_pos.le hy_front
      have hy_zero : Metric.infDist y Ω = 0 := Metric.infDist_zero_of_mem hy_Ω
      linarith
    obtain ⟨T, hT_nonneg, hT⟩ := htail
    have hdecomp : φ.forwardOrbit x =
        (fun t : ℝ ↦ φ t x) '' Set.Icc 0 T ∪ (fun t : ℝ ↦ φ t x) '' Set.Ici T := by
      rw [forwardOrbit_eq_image_Ici]
      ext z
      simp only [mem_image, mem_Ici, mem_union, mem_Icc]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases le_total t T with hle | hge
        · exact Or.inl ⟨t, ⟨ht, hle⟩, rfl⟩
        · exact Or.inr ⟨t, hge, rfl⟩
      · rintro (⟨t, ⟨ht, _⟩, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨t, ht, rfl⟩
        · exact ⟨t, hT_nonneg.trans ht, rfl⟩
    rw [hdecomp, closure_union]
    have hcomp₁ : IsCompact (closure ((fun t : ℝ ↦ φ t x) '' Set.Icc 0 T)) := by
      have hc : IsCompact ((fun t : ℝ ↦ φ t x) '' Set.Icc 0 T) :=
        isCompact_Icc.image (φ.continuous continuous_id continuous_const)
      rwa [hc.isClosed.closure_eq]
    have hcomp₂ : IsCompact (closure ((fun t : ℝ ↦ φ t x) '' Set.Ici T)) := by
      refine hS_comp.of_isClosed_subset isClosed_closure
        (closure_minimal ?_ Metric.isClosed_cthickening)
      rintro z ⟨t, ht, rfl⟩
      exact hT t ht
    exact hcomp₁.union hcomp₂
  · intro hcomp
    refine ⟨nonempty_omegaLimit_of_isCompact_absorbing Filter.atTop φ {x} hcomp habs
      (singleton_nonempty x), ?_⟩
    refine hcomp.of_isClosed_subset (isClosed_omegaLimit_singleton φ x) ?_
    rw [closure_forwardOrbit_eq_union_omegaLimit φ x]
    exact subset_union_right

end OmegaLimitCompact

end Papers.arxiv_2412_07100
