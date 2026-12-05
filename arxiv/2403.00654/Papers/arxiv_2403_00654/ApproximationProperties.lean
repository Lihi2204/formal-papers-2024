module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huda Mohsin and Faik Mayah,
   "On δℙ-approximation Spaces", arXiv:2403.00654v1 (2024-03-01),
   https://arxiv.org/abs/2403.00654. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2403_00654.Defs

/-!
# General Properties of $\delta\mathbb{P}$-Approximation Spaces (`arXiv:2403.00654v1`)

Formalizes the general theorems, propositions, lemmas, and valid/repaired remarks from
Sections 3–4 of Huda Mohsin and Faik Mayah, *"On $\delta\mathbb{P}$-approximation Spaces"*
(`arXiv:2403.00654v1`, `my_paper.tex`):

1. **Boundaries, edges, region containment, memberships, and approximation chain**: decompositions
   of topological, $\mathbb{P}$-, and $\delta\mathbb{P}$-boundaries as unions of internal and
   external edges (Propositions 8 and 21 / per-environment Propositions 1 and 2); containment
   inside $S$ for the interior-difference regions (Regions 19, 22, 23) and disjointness from $S$
   for the closure-difference regions (Regions 15, 18, 24) from Remark 20 (per-environment
   Remark 6); strong/weak membership representations of lower and upper approximations (Remarks 10,
   23, and 24 / per-environment Remarks 3, 7, and 8, with the upper-approximation domain repaired
   to the full ambient space); and the six-step inclusion chain of Theorem 18 (per-environment
   Theorem 1).
2. **Accuracy monotonicity and definability classes**: nonnegativity, upper bound $1$, and
   $\alpha_{\mathbb{R}}(S) \le \alpha_{\mathbb{R}_{\mathbb{P}}}(S) \le
   \alpha_{\mathbb{R}_{\delta\mathbb{P}}}(S)$ for finite spaces and nonempty $S$; preorder
   properties of $\delta\mathbb{P}$-rough inclusion; containment hierarchy of $RD, IUD, EUD, TUD$
   across topological, $\mathbb{P}$-, and $\delta\mathbb{P}$-approximations (Remarks 13 and 32 /
   per-environment Remarks 4 and 9); and exactness/roughness implications (Proposition 34 /
   per-environment Proposition 3).
3. **Calculus, repaired union/intersection theorems, and partitions**: Proposition 37(5)–(6)
   (per-environment Proposition 5(5)–(6), while Propositions 36, 37(1)–(4), and 38 /
   per-environment Propositions 4, 5(1)–(4), and 6 hold via `PaperLib.Topology.GeneralizedOpen`);
   repaired distributivity laws for Theorem 39 (per-environment Theorem 2, under clopenness or
   $\delta\mathbb{P}$-exactness together with binary-intersection stability of
   $\delta\mathbb{P}$-open sets) and Theorem 40 (per-environment Theorem 3, under
   $\delta$-closed closure / $\delta$-open interior or semiregularity, complementing the
   unconditional $\delta$-closure/$\delta$-interior laws in `PaperLib.Topology.GeneralizedOpen`);
   and the singleton-closure partition theorem (Lemmas 41–42 and Proposition 43 / per-environment
   Lemmas 2–3 and Proposition 7, with index $c \in X$).

## Main declarations

- `Papers.arxiv_2403_00654.topoBdry_eq_internalEdg_union_externalEdg`,
  `Papers.arxiv_2403_00654.preBdry_eq_internalEdg_union_externalEdg`,
  `Papers.arxiv_2403_00654.deltaPreBdry_eq_internalEdg_union_externalEdg`
- `Papers.arxiv_2403_00654.preLowerTopoLowerDiff_subset`,
  `Papers.arxiv_2403_00654.deltaPreLowerPreLowerDiff_subset`,
  `Papers.arxiv_2403_00654.deltaPreLowerTopoLowerDiff_subset`,
  `Papers.arxiv_2403_00654.disjoint_topoUpperDeltaPreUpperDiff_self`,
  `Papers.arxiv_2403_00654.disjoint_preUpperDeltaPreUpperDiff_self`,
  `Papers.arxiv_2403_00654.disjoint_topoUpperPreUpperDiff_self`
- `Papers.arxiv_2403_00654.preInterior_eq_sep_preStrongMem`,
  `Papers.arxiv_2403_00654.preClosure_eq_setOf_preWeakMem`,
  `Papers.arxiv_2403_00654.deltaPreInterior_eq_sep_deltaPreStrongMem`,
  `Papers.arxiv_2403_00654.deltaPreClosure_eq_setOf_deltaPreWeakMem`
- `Papers.arxiv_2403_00654.approx_chain_subset`
- `Papers.arxiv_2403_00654.StrongMem.preStrongMem`,
  `Papers.arxiv_2403_00654.PreStrongMem.deltaPreStrongMem`,
  `Papers.arxiv_2403_00654.DeltaPreWeakMem.preWeakMem`,
  `Papers.arxiv_2403_00654.PreWeakMem.weakMem`
- `Papers.arxiv_2403_00654.topoAccuracy_nonneg`,
  `Papers.arxiv_2403_00654.deltaPreAccuracy_le_one`,
  `Papers.arxiv_2403_00654.topoAccuracy_le_preAccuracy`,
  `Papers.arxiv_2403_00654.preAccuracy_le_deltaPreAccuracy`
- `Papers.arxiv_2403_00654.topoRD_subset_preRD`, `Papers.arxiv_2403_00654.preRD_subset_deltaPreRD`,
  `Papers.arxiv_2403_00654.preIUD_subset_topoIUD`,
  `Papers.arxiv_2403_00654.deltaPreIUD_subset_preIUD`,
  `Papers.arxiv_2403_00654.preEUD_subset_topoEUD`,
  `Papers.arxiv_2403_00654.deltaPreEUD_subset_preEUD`,
  `Papers.arxiv_2403_00654.preTUD_subset_topoTUD`,
  `Papers.arxiv_2403_00654.deltaPreTUD_subset_preTUD`
- `Papers.arxiv_2403_00654.IsPreExact.isDeltaPreExact`,
  `Papers.arxiv_2403_00654.IsDeltaPreRough.isPreRough`
- `Papers.arxiv_2403_00654.deltaPreInterior_idem_subset_deltaPreClosure`,
  `Papers.arxiv_2403_00654.deltaPreInterior_deltaPreClosure_subset_deltaPreClosure_idem`
- `Papers.arxiv_2403_00654.deltaPreClosure_inter_of_isDeltaPreExact`,
  `Papers.arxiv_2403_00654.deltaPreInterior_union_of_isDeltaPreExact`
- `Papers.arxiv_2403_00654.deltaPreClosure_closure_union_eq_of_isDeltaClosed`,
  `Papers.arxiv_2403_00654.deltaPreInterior_interior_inter_eq_of_isDeltaOpen`,
  `Papers.arxiv_2403_00654.IsSemiregularSpace.deltaPreClosure_closure_union`,
  `Papers.arxiv_2403_00654.IsSemiregularSpace.deltaPreInterior_interior_inter`
- `Papers.arxiv_2403_00654.deltaPreClosure_singleton_eq_of_mem`,
  `Papers.arxiv_2403_00654.mem_deltaPreClosure_singleton_symm`,
  `Papers.arxiv_2403_00654.isPartition_range_deltaPreClosure_singleton`

## Source correspondence

Formalizes general statements from `my_paper.tex` (`arXiv:2403.00654v1`):
- Section 3 (`my_paper.tex`, lines 197–276): Proposition 8 (per-environment Proposition 1),
  Remark 10 (per-environment Remark 3), and Remark 13 (per-environment Remark 4).
- Section 4 (`my_paper.tex`, lines 316–801): Theorem 18 (per-environment Theorem 1), Remark 20
  (per-environment Remark 6, `lines 392–395`: Regions 15, 18, 19, 22, 23, 24), Proposition 21
  (per-environment Proposition 2), Remark 23 (per-environment Remark 7, `lines 451–460`),
  Remark 24 (per-environment Remark 8, `lines 463–473`), accuracy monotonicity after Table 1
  (`line 516`), Remark 32 (per-environment Remark 9, `lines 578–594`), Propositions 34 and 36–38
  (per-environment Propositions 3–6), amended Theorems 39–40 (per-environment Theorems 2–3),
  Lemmas 41–42 (per-environment Lemmas 2–3), and repaired Proposition 43 (per-environment
  Proposition 7, with corrected index $c \in X$). Statement discrepancies in Remarks 10(2), 20,
  and 23(2), Theorems 39 and 40, and Proposition 43 are repaired here and documented with concrete
  counterexamples in `Papers/arxiv_2403_00654/Counterexamples.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2403_00654

open Set TopologicalSpace

private lemma sdiff_eq_sdiff_union_sdiff {X : Type*} {A B C : Set X}
    (hAB : A ⊆ B) (hBC : B ⊆ C) : C \ A = (B \ A) ∪ (C \ B) := by
  ext x
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨hxC, hxA⟩
    by_cases hxB : x ∈ B
    · exact Or.inl ⟨hxB, hxA⟩
    · exact Or.inr ⟨hxC, hxB⟩
  · rintro (⟨hxB, hxA⟩ | ⟨hxC, hxB⟩)
    · exact ⟨hBC hxB, hxA⟩
    · exact ⟨hxC, fun hxA ↦ hxB (hAB hxA)⟩

private lemma accuracy_mono_of_ncard_pos {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) (hb₂ : 0 < b₂) :
    (a₁ : ℚ) / (b₁ : ℚ) ≤ (a₂ : ℚ) / (b₂ : ℚ) := by
  have hb₁ : 0 < b₁ := lt_of_lt_of_le hb₂ hb
  have hb₁q : (0 : ℚ) < b₁ := Nat.cast_pos.mpr hb₁
  have hb₂q : (0 : ℚ) < b₂ := Nat.cast_pos.mpr hb₂
  rw [div_le_div_iff₀ hb₁q hb₂q]
  exact mul_le_mul (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hb) (Nat.cast_nonneg b₂)
    (Nat.cast_nonneg a₂)

section BoundariesAndMemberships

variable {X : Type*} [TopologicalSpace X]

/-- The topological boundary $b(S) = \overline{S} \setminus \mathrm{int}(S)$ equals the union of
the topological internal edge and external edge $\underline{Edg}(S) \cup \overline{Edg}(S)$. -/
theorem topoBdry_eq_internalEdg_union_externalEdg (S : Set X) :
    topoBdry S = topoInternalEdg S ∪ topoExternalEdg S := by
  rw [topoBdry_eq, topoInternalEdg_eq, topoExternalEdg_eq]
  exact sdiff_eq_sdiff_union_sdiff interior_subset subset_closure

/-- The $\mathbb{P}$-boundary $\mathbb{P}b(S)$ equals the union of the $\mathbb{P}$-internal
edge and $\mathbb{P}$-external edge $\mathbb{P}\underline{Edg}(S) \cup
\mathbb{P}\overline{Edg}(S)$. -/
theorem preBdry_eq_internalEdg_union_externalEdg (S : Set X) :
    preBdry S = preInternalEdg S ∪ preExternalEdg S := by
  rw [preBdry_eq, preInternalEdg_eq, preExternalEdg_eq]
  exact sdiff_eq_sdiff_union_sdiff preInterior_subset subset_preClosure

/-- The $\delta\mathbb{P}$-boundary $\delta\mathbb{P}b(S)$ equals the union of the
$\delta\mathbb{P}$-internal edge and $\delta\mathbb{P}$-external edge
$\delta\mathbb{P}\underline{Edg}(S) \cup \delta\mathbb{P}\overline{Edg}(S)$. -/
theorem deltaPreBdry_eq_internalEdg_union_externalEdg (S : Set X) :
    deltaPreBdry S = deltaPreInternalEdg S ∪ deltaPreExternalEdg S := by
  rw [deltaPreBdry_eq, deltaPreInternalEdg_eq, deltaPreExternalEdg_eq]
  exact sdiff_eq_sdiff_union_sdiff deltaPreInterior_subset subset_deltaPreClosure

/-- The difference $\mathbb{P}\mathrm{int}(S) \setminus \mathrm{int}(S)$ is a subset of $S$. -/
theorem preLowerTopoLowerDiff_subset (S : Set X) :
    preLowerTopoLowerDiff S ⊆ S := by
  rw [preLowerTopoLowerDiff_eq]
  exact sdiff_subset.trans preInterior_subset

/-- The difference $\mathbb{P}\mathrm{int}_\delta(S) \setminus \mathbb{P}\mathrm{int}(S)$ is a
subset of $S$. -/
theorem deltaPreLowerPreLowerDiff_subset (S : Set X) :
    deltaPreLowerPreLowerDiff S ⊆ S := by
  rw [deltaPreLowerPreLowerDiff_eq]
  exact sdiff_subset.trans deltaPreInterior_subset

/-- The difference $\mathbb{P}\mathrm{int}_\delta(S) \setminus \mathrm{int}(S)$ is a subset of
$S$. -/
theorem deltaPreLowerTopoLowerDiff_subset (S : Set X) :
    deltaPreLowerTopoLowerDiff S ⊆ S := by
  rw [deltaPreLowerTopoLowerDiff_eq]
  exact sdiff_subset.trans deltaPreInterior_subset

/-- The difference $\overline{S} \setminus \mathbb{P}\mathrm{cl}_\delta(S)$ is disjoint from
$S$. -/
theorem disjoint_topoUpperDeltaPreUpperDiff_self (S : Set X) :
    Disjoint (topoUpperDeltaPreUpperDiff S) S := by
  rw [topoUpperDeltaPreUpperDiff_eq, Set.disjoint_left]
  rintro x ⟨_, hx⟩ hxS
  exact hx (subset_deltaPreClosure hxS)

/-- The difference $\mathbb{P}\mathrm{cl}(S) \setminus \mathbb{P}\mathrm{cl}_\delta(S)$ is
disjoint from $S$. -/
theorem disjoint_preUpperDeltaPreUpperDiff_self (S : Set X) :
    Disjoint (preUpperDeltaPreUpperDiff S) S := by
  rw [preUpperDeltaPreUpperDiff_eq, Set.disjoint_left]
  rintro x ⟨_, hx⟩ hxS
  exact hx (subset_deltaPreClosure hxS)

/-- The difference $\overline{S} \setminus \mathbb{P}\mathrm{cl}(S)$ is disjoint from $S$. -/
theorem disjoint_topoUpperPreUpperDiff_self (S : Set X) :
    Disjoint (topoUpperPreUpperDiff S) S := by
  rw [topoUpperPreUpperDiff_eq, Set.disjoint_left]
  rintro x ⟨_, hx⟩ hxS
  exact hx (subset_preClosure hxS)

/-- The $\mathbb{P}$-lower approximation $\mathbb{P}\mathrm{int}(S)$ equals
$\{y \in S \mid y \underline{\in}_\mathbb{P} S\}$. -/
theorem preInterior_eq_sep_preStrongMem (S : Set X) :
    preInterior S = {y ∈ S | PreStrongMem y S} := by
  ext y
  exact ⟨fun hy ↦ ⟨preInterior_subset hy, hy⟩, fun hy ↦ hy.2⟩

/-- The $\mathbb{P}$-upper approximation $\mathbb{P}\mathrm{cl}(S)$ equals
$\{y \in X \mid y \overline{\in}_\mathbb{P} S\}$ over the full ambient space $X$. -/
theorem preClosure_eq_setOf_preWeakMem (S : Set X) :
    preClosure S = {y : X | PreWeakMem y S} :=
  rfl

/-- The $\delta\mathbb{P}$-lower approximation $\mathbb{P}\mathrm{int}_\delta(S)$ equals
$\{y \in S \mid y \underline{\in}_{\delta\mathbb{P}} S\}$. -/
theorem deltaPreInterior_eq_sep_deltaPreStrongMem (S : Set X) :
    deltaPreInterior S = {y ∈ S | DeltaPreStrongMem y S} := by
  ext y
  exact ⟨fun hy ↦ ⟨deltaPreInterior_subset hy, hy⟩, fun hy ↦ hy.2⟩

/-- The $\delta\mathbb{P}$-upper approximation $\mathbb{P}\mathrm{cl}_\delta(S)$ equals
$\{y \in X \mid y \overline{\in}_{\delta\mathbb{P}} S\}$ over the full ambient space $X$. -/
theorem deltaPreClosure_eq_setOf_deltaPreWeakMem (S : Set X) :
    deltaPreClosure S = {y : X | DeltaPreWeakMem y S} :=
  rfl

/-- Six-step inclusion chain connecting topological, $\mathbb{P}$-, and
$\delta\mathbb{P}$-approximations of any subset $S \subseteq X$:
$\mathrm{int}(S) \subseteq \mathbb{P}\mathrm{int}(S) \subseteq \mathbb{P}\mathrm{int}_\delta(S)
\subseteq S \subseteq \mathbb{P}\mathrm{cl}_\delta(S) \subseteq \mathbb{P}\mathrm{cl}(S)
\subseteq \overline{S}$. -/
theorem approx_chain_subset (S : Set X) :
    interior S ⊆ preInterior S ∧
      preInterior S ⊆ deltaPreInterior S ∧
      deltaPreInterior S ⊆ S ∧
      S ⊆ deltaPreClosure S ∧
      deltaPreClosure S ⊆ preClosure S ∧
      preClosure S ⊆ closure S :=
  ⟨interior_subset_preInterior, preInterior_subset_deltaPreInterior, deltaPreInterior_subset,
    subset_deltaPreClosure, deltaPreClosure_subset_preClosure, preClosure_subset_closure⟩

/-- Topological strong membership implies $\mathbb{P}$-strong membership. -/
theorem StrongMem.preStrongMem {y : X} {S : Set X} (h : StrongMem y S) : PreStrongMem y S :=
  interior_subset_preInterior h

/-- $\mathbb{P}$-strong membership implies $\delta\mathbb{P}$-strong membership. -/
theorem PreStrongMem.deltaPreStrongMem {y : X} {S : Set X} (h : PreStrongMem y S) :
    DeltaPreStrongMem y S :=
  preInterior_subset_deltaPreInterior h

/-- $\delta\mathbb{P}$-weak membership implies $\mathbb{P}$-weak membership. -/
theorem DeltaPreWeakMem.preWeakMem {y : X} {S : Set X} (h : DeltaPreWeakMem y S) :
    PreWeakMem y S :=
  deltaPreClosure_subset_preClosure h

/-- $\mathbb{P}$-weak membership implies topological weak membership. -/
theorem PreWeakMem.weakMem {y : X} {S : Set X} (h : PreWeakMem y S) : WeakMem y S :=
  preClosure_subset_closure h

end BoundariesAndMemberships

section AccuracyAndInclusion

variable {X : Type*} [TopologicalSpace X]

/-- Topological accuracy of a nonempty subset of a finite topological space is nonnegative. -/
theorem topoAccuracy_nonneg [Finite X] {S : Set X} (hS : S.Nonempty) :
    0 ≤ topoAccuracy S := by
  rw [topoAccuracy_def]
  have hpos : 0 < (closure S).ncard := (hS.mono subset_closure).ncard_pos (Set.toFinite _)
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.mpr hpos).le

/-- $\delta\mathbb{P}$-accuracy of a nonempty subset of a finite topological space is at most
$1$. -/
theorem deltaPreAccuracy_le_one [Finite X] {S : Set X} (hS : S.Nonempty) :
    deltaPreAccuracy S ≤ 1 := by
  rw [deltaPreAccuracy_def]
  have hpos : 0 < (deltaPreClosure S).ncard :=
    (hS.mono subset_deltaPreClosure).ncard_pos (Set.toFinite _)
  have hle : (deltaPreInterior S).ncard ≤ (deltaPreClosure S).ncard :=
    Set.ncard_le_ncard (deltaPreInterior_subset.trans subset_deltaPreClosure) (Set.toFinite _)
  rw [div_le_one (Nat.cast_pos.mpr hpos)]
  exact Nat.cast_le.mpr hle

/-- Monotonicity of accuracy from topological to $\mathbb{P}$-approximations for finite spaces
and nonempty subsets $S \subseteq X$. -/
theorem topoAccuracy_le_preAccuracy [Finite X] {S : Set X} (hS : S.Nonempty) :
    topoAccuracy S ≤ preAccuracy S := by
  rw [topoAccuracy_def, preAccuracy_def]
  have hne : (preClosure S).Nonempty := hS.mono subset_preClosure
  exact accuracy_mono_of_ncard_pos
    (Set.ncard_le_ncard interior_subset_preInterior (Set.toFinite _))
    (Set.ncard_le_ncard preClosure_subset_closure (Set.toFinite _))
    (hne.ncard_pos (Set.toFinite _))

/-- Monotonicity of accuracy from $\mathbb{P}$- to $\delta\mathbb{P}$-approximations for finite
spaces and nonempty subsets $S \subseteq X$. -/
theorem preAccuracy_le_deltaPreAccuracy [Finite X] {S : Set X} (hS : S.Nonempty) :
    preAccuracy S ≤ deltaPreAccuracy S := by
  rw [preAccuracy_def, deltaPreAccuracy_def]
  have hne : (deltaPreClosure S).Nonempty := hS.mono subset_deltaPreClosure
  exact accuracy_mono_of_ncard_pos
    (Set.ncard_le_ncard preInterior_subset_deltaPreInterior (Set.toFinite _))
    (Set.ncard_le_ncard deltaPreClosure_subset_preClosure (Set.toFinite _))
    (hne.ncard_pos (Set.toFinite _))

/-- Reflexivity of `DeltaPreRoughBottomSubset`. -/
theorem deltaPreRoughBottomSubset_refl (S : Set X) : DeltaPreRoughBottomSubset S S :=
  Subset.rfl

/-- Transitivity of `DeltaPreRoughBottomSubset`. -/
theorem deltaPreRoughBottomSubset_trans {S N T : Set X}
    (h1 : DeltaPreRoughBottomSubset S N) (h2 : DeltaPreRoughBottomSubset N T) :
    DeltaPreRoughBottomSubset S T :=
  h1.trans h2

/-- Reflexivity of `DeltaPreRoughTopSubset`. -/
theorem deltaPreRoughTopSubset_refl (S : Set X) : DeltaPreRoughTopSubset S S :=
  Subset.rfl

/-- Transitivity of `DeltaPreRoughTopSubset`. -/
theorem deltaPreRoughTopSubset_trans {S N T : Set X}
    (h1 : DeltaPreRoughTopSubset S N) (h2 : DeltaPreRoughTopSubset N T) :
    DeltaPreRoughTopSubset S T :=
  h1.trans h2

/-- Reflexivity of `DeltaPreRoughSubset`. -/
theorem deltaPreRoughSubset_refl (S : Set X) : DeltaPreRoughSubset S S :=
  ⟨Subset.rfl, Subset.rfl⟩

/-- Transitivity of `DeltaPreRoughSubset`. -/
theorem deltaPreRoughSubset_trans {S N T : Set X}
    (h1 : DeltaPreRoughSubset S N) (h2 : DeltaPreRoughSubset N T) :
    DeltaPreRoughSubset S T :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

end AccuracyAndInclusion

section DefinabilityAndExactness

variable {X : Type*} [TopologicalSpace X]

/-- A subset is $\mathbb{P}$-rough if and only if it is not $\mathbb{P}$-exact. -/
theorem isPreRough_iff_not_isPreExact {S : Set X} : IsPreRough S ↔ ¬ IsPreExact S :=
  Iff.rfl

/-- A subset is $\delta\mathbb{P}$-rough if and only if it is not $\delta\mathbb{P}$-exact. -/
theorem isDeltaPreRough_iff_not_isDeltaPreExact {S : Set X} :
    IsDeltaPreRough S ↔ ¬ IsDeltaPreExact S :=
  Iff.rfl

private lemma closure_eq_univ_of_preInterior_eq_empty {S : Set X}
    (hInt : preInterior S = ∅) (hCl : closure S = Set.univ) : S = ∅ := by
  have hPre : IsPreopen S := by
    rw [isPreopen_iff, hCl, interior_univ]
    exact subset_univ S
  rw [← hPre.preInterior_eq, hInt]

private lemma preClosure_eq_self_of_interior_eq_empty {S : Set X}
    (hInt : interior S = ∅) : preClosure S = S := by
  rw [preClosure_eq_union_closure_interior, hInt, closure_empty, union_empty]

private lemma deltaPreClosure_eq_self_of_interior_eq_empty {S : Set X}
    (hInt : interior S = ∅) : deltaPreClosure S = S := by
  have hdi : deltaInterior S = ∅ :=
    eq_empty_of_subset_empty (deltaInterior_subset_interior.trans hInt.subset)
  rw [deltaPreClosure_eq_union_closure_deltaInterior, hdi, closure_empty, union_empty]

/-- Containment of topological roughly definable sets in $\mathbb{P}$-roughly definable sets:
$RD(X) \subseteq \mathbb{P}RD(X)$. -/
theorem topoRD_subset_preRD : TopoRD X ⊆ PreRD X := by
  intro S ⟨hInt, hCl⟩
  refine ⟨hInt.mono interior_subset_preInterior, fun hEq ↦ hCl ?_⟩
  exact eq_univ_of_univ_subset (hEq ▸ preClosure_subset_closure)

/-- Containment of $\mathbb{P}$-roughly definable sets in $\delta\mathbb{P}$-roughly definable
sets: $\mathbb{P}RD(X) \subseteq \delta\mathbb{P}RD(X)$. -/
theorem preRD_subset_deltaPreRD : PreRD X ⊆ DeltaPreRD X := by
  intro S ⟨hInt, hCl⟩
  refine ⟨hInt.mono preInterior_subset_deltaPreInterior, fun hEq ↦ hCl ?_⟩
  exact eq_univ_of_univ_subset (hEq ▸ deltaPreClosure_subset_preClosure)

/-- Containment of $\mathbb{P}$-internally undefinable sets in topologically internally
undefinable sets: $\mathbb{P}IUD(X) \subseteq IUD(X)$. -/
theorem preIUD_subset_topoIUD : PreIUD X ⊆ TopoIUD X := by
  intro S ⟨hInt, hCl⟩
  refine ⟨eq_empty_of_subset_empty (interior_subset_preInterior.trans hInt.subset), fun hUniv ↦ ?_⟩
  have hS : S = ∅ := closure_eq_univ_of_preInterior_eq_empty hInt hUniv
  rw [hS, closure_empty] at hUniv
  rw [hS, preClosure_empty, ← hUniv] at hCl
  exact hCl rfl

/-- Containment of $\delta\mathbb{P}$-internally undefinable sets in $\mathbb{P}$-internally
undefinable sets: $\delta\mathbb{P}IUD(X) \subseteq \mathbb{P}IUD(X)$. -/
theorem deltaPreIUD_subset_preIUD : DeltaPreIUD X ⊆ PreIUD X := by
  intro S ⟨hInt, hCl⟩
  have hPreInt : preInterior S = ∅ :=
    eq_empty_of_subset_empty (preInterior_subset_deltaPreInterior.trans hInt.subset)
  have hInt0 : interior S = ∅ :=
    eq_empty_of_subset_empty (interior_subset_preInterior.trans hPreInt.subset)
  refine ⟨hPreInt, fun hUniv ↦ hCl ?_⟩
  rw [preClosure_eq_self_of_interior_eq_empty hInt0] at hUniv
  rw [hUniv, deltaPreClosure_univ]

/-- Containment of $\mathbb{P}$-externally undefinable sets in topologically externally
undefinable sets: $\mathbb{P}EUD(X) \subseteq EUD(X)$. -/
theorem preEUD_subset_topoEUD : PreEUD X ⊆ TopoEUD X := by
  intro S ⟨hInt, hCl⟩
  have hCl' : closure S = Set.univ :=
    eq_univ_of_univ_subset (hCl ▸ preClosure_subset_closure)
  refine ⟨?_, hCl'⟩
  by_contra hEmpty
  rw [not_nonempty_iff_eq_empty] at hEmpty
  have hPreS : preClosure S = S := preClosure_eq_self_of_interior_eq_empty hEmpty
  have hS : S = Set.univ := hPreS ▸ hCl
  have hIntUniv : interior S = Set.univ := by rw [hS, interior_univ]
  rw [hEmpty] at hIntUniv
  obtain ⟨x, _⟩ := hInt
  have : x ∈ (∅ : Set X) := hIntUniv.symm ▸ Set.mem_univ x
  exact this

/-- Containment of $\delta\mathbb{P}$-externally undefinable sets in $\mathbb{P}$-externally
undefinable sets: $\delta\mathbb{P}EUD(X) \subseteq \mathbb{P}EUD(X)$. -/
theorem deltaPreEUD_subset_preEUD : DeltaPreEUD X ⊆ PreEUD X := by
  intro S ⟨hInt, hCl⟩
  have hCl' : preClosure S = Set.univ :=
    eq_univ_of_univ_subset (hCl ▸ deltaPreClosure_subset_preClosure)
  refine ⟨?_, hCl'⟩
  by_contra hEmpty
  rw [not_nonempty_iff_eq_empty] at hEmpty
  have hInt0 : interior S = ∅ :=
    eq_empty_of_subset_empty (interior_subset_preInterior.trans hEmpty.subset)
  have hS : S = Set.univ := (deltaPreClosure_eq_self_of_interior_eq_empty hInt0) ▸ hCl
  have hPreUniv : preInterior S = Set.univ := by rw [hS, preInterior_univ]
  rw [hEmpty] at hPreUniv
  obtain ⟨x, _⟩ := hInt
  have : x ∈ (∅ : Set X) := hPreUniv.symm ▸ Set.mem_univ x
  exact this

/-- Containment of $\mathbb{P}$-totally undefinable sets in topologically totally undefinable
sets: $\mathbb{P}TUD(X) \subseteq TUD(X)$. -/
theorem preTUD_subset_topoTUD : PreTUD X ⊆ TopoTUD X := by
  intro S ⟨hInt, hCl⟩
  exact ⟨eq_empty_of_subset_empty (interior_subset_preInterior.trans hInt.subset),
    eq_univ_of_univ_subset (hCl ▸ preClosure_subset_closure)⟩

/-- Containment of $\delta\mathbb{P}$-totally undefinable sets in $\mathbb{P}$-totally
undefinable sets: $\delta\mathbb{P}TUD(X) \subseteq \mathbb{P}TUD(X)$. -/
theorem deltaPreTUD_subset_preTUD : DeltaPreTUD X ⊆ PreTUD X := by
  intro S ⟨hInt, hCl⟩
  exact ⟨eq_empty_of_subset_empty (preInterior_subset_deltaPreInterior.trans hInt.subset),
    eq_univ_of_univ_subset (hCl ▸ deltaPreClosure_subset_preClosure)⟩

/-- Every $\mathbb{P}$-exact subset of $X$ is $\delta\mathbb{P}$-exact. -/
theorem IsPreExact.isDeltaPreExact {S : Set X} (h : IsPreExact S) : IsDeltaPreExact S := by
  rw [isDeltaPreExact_iff]
  have h1 : deltaPreClosure S ⊆ S :=
    deltaPreClosure_subset_preClosure.trans (h ▸ preInterior_subset)
  have h2 : S ⊆ deltaPreInterior S :=
    (h ▸ subset_preClosure).trans preInterior_subset_deltaPreInterior
  exact Subset.antisymm (h1.trans h2) (deltaPreInterior_subset.trans subset_deltaPreClosure)

/-- Every $\delta\mathbb{P}$-rough subset of $X$ is $\mathbb{P}$-rough. -/
theorem IsDeltaPreRough.isPreRough {S : Set X} (h : IsDeltaPreRough S) : IsPreRough S :=
  fun hExact ↦ h (IsPreExact.isDeltaPreExact hExact)

end DefinabilityAndExactness

section CalculusAndRepairedTheorems

variable {X : Type*} [TopologicalSpace X]

/-- Nested inclusion of iterated $\delta\mathbb{P}$-lower approximations inside the
$\delta\mathbb{P}$-upper approximation of $\mathbb{P}\mathrm{int}_\delta(S)$:
$\mathbb{P}\mathrm{int}_\delta(\mathbb{P}\mathrm{int}_\delta(S)) \subseteq
\mathbb{P}\mathrm{cl}_\delta(\mathbb{P}\mathrm{int}_\delta(S))$. -/
theorem deltaPreInterior_idem_subset_deltaPreClosure (S : Set X) :
    deltaPreInterior (deltaPreInterior S) ⊆ deltaPreClosure (deltaPreInterior S) := by
  rw [deltaPreInterior_idem]
  exact subset_deltaPreClosure

/-- Inclusion of the $\delta\mathbb{P}$-lower approximation of $\mathbb{P}\mathrm{cl}_\delta(S)$
inside the iterated $\delta\mathbb{P}$-upper approximation:
$\mathbb{P}\mathrm{int}_\delta(\mathbb{P}\mathrm{cl}_\delta(S)) \subseteq
\mathbb{P}\mathrm{cl}_\delta(\mathbb{P}\mathrm{cl}_\delta(S))$. -/
theorem deltaPreInterior_deltaPreClosure_subset_deltaPreClosure_idem (S : Set X) :
    deltaPreInterior (deltaPreClosure S) ⊆ deltaPreClosure (deltaPreClosure S) := by
  rw [deltaPreClosure_idem]
  exact deltaPreInterior_subset

/-- Upper-approximation distributivity over binary intersection holds for a
$\delta\mathbb{P}$-exact subset $S$ when $\delta\mathbb{P}$-open sets are closed under binary
intersections (see also `IsClopen.deltaPreClosure_inter` for the unconditional clopen case). -/
theorem deltaPreClosure_inter_of_isDeltaPreExact
    (hInter : ∀ U V : Set X, IsDeltaPreopen U → IsDeltaPreopen V → IsDeltaPreopen (U ∩ V))
    {S : Set X} (hS : IsDeltaPreExact S) (N : Set X) :
    deltaPreClosure (S ∩ N) = deltaPreClosure S ∩ deltaPreClosure N := by
  refine Subset.antisymm deltaPreClosure_inter_subset ?_
  have hSopen : IsDeltaPreopen S :=
    (isDeltaPreExact_iff_isDeltaPreopen_and_isDeltaPreclosed.mp hS).1
  have hSclosed : IsDeltaPreclosed S :=
    (isDeltaPreExact_iff_isDeltaPreopen_and_isDeltaPreclosed.mp hS).2
  intro x ⟨hxS, hxN⟩
  rw [hSclosed.deltaPreClosure_eq] at hxS
  rw [mem_deltaPreClosure_iff] at hxN ⊢
  intro U hU hxU
  obtain ⟨y, ⟨hyU, hyS⟩, hyN⟩ := hxN (U ∩ S) (hInter U S hU hSopen) ⟨hxU, hxS⟩
  exact ⟨y, hyU, hyS, hyN⟩

/-- Lower-approximation distributivity over binary union holds for a $\delta\mathbb{P}$-exact
subset $S$ when $\delta\mathbb{P}$-open sets are closed under binary intersections (see also
`IsClopen.deltaPreInterior_union` for the unconditional clopen case). -/
theorem deltaPreInterior_union_of_isDeltaPreExact
    (hInter : ∀ U V : Set X, IsDeltaPreopen U → IsDeltaPreopen V → IsDeltaPreopen (U ∩ V))
    {S : Set X} (hS : IsDeltaPreExact S) (N : Set X) :
    deltaPreInterior (S ∪ N) = deltaPreInterior S ∪ deltaPreInterior N := by
  have hSc : IsDeltaPreExact Sᶜ := by
    rw [isDeltaPreExact_iff_isDeltaPreopen_and_isDeltaPreclosed] at hS ⊢
    exact ⟨isDeltaPreclosed_iff.mp hS.2, isDeltaPreclosed_compl_iff.mpr hS.1⟩
  rw [← compl_inj_iff, compl_deltaPreInterior, compl_union, compl_union, compl_deltaPreInterior,
    compl_deltaPreInterior]
  exact deltaPreClosure_inter_of_isDeltaPreExact hInter hSc Nᶜ

/-- Union-distributivity of `deltaPreClosure` with $\overline{S}$ when $\overline{S}$ is
$\delta$-closed (for the unconditional version replacing $\overline{S}$ by
$\delta\text{-}\mathrm{cl}(S)$, see `TopologicalSpace.deltaPreClosure_deltaClosure_union`). -/
theorem deltaPreClosure_closure_union_eq_of_isDeltaClosed {S : Set X}
    (hS : IsDeltaClosed (closure S)) (N : Set X) :
    deltaPreClosure (closure S ∪ N) = closure S ∪ deltaPreClosure N := by
  rw [← hS.deltaClosure_eq]
  exact deltaPreClosure_deltaClosure_union

/-- Intersection-distributivity of `deltaPreInterior` with $\mathrm{int}(S)$ when $\mathrm{int}(S)$
is $\delta$-open (for the unconditional version replacing $\mathrm{int}(S)$ by
$\delta\text{-}\mathrm{int}(S)$, see `TopologicalSpace.deltaPreInterior_deltaInterior_inter`). -/
theorem deltaPreInterior_interior_inter_eq_of_isDeltaOpen {S : Set X}
    (hS : IsDeltaOpen (interior S)) (N : Set X) :
    deltaPreInterior (interior S ∩ N) = interior S ∩ deltaPreInterior N := by
  rw [← hS.deltaInterior_eq]
  exact deltaPreInterior_deltaInterior_inter

/-- On semiregular spaces, $\mathbb{P}\mathrm{cl}_\delta(\overline{S} \cup N) =
\overline{S} \cup \mathbb{P}\mathrm{cl}_\delta(N)$. -/
theorem IsSemiregularSpace.deltaPreClosure_closure_union [IsSemiregularSpace X] (S N : Set X) :
    deltaPreClosure (closure S ∪ N) = closure S ∪ deltaPreClosure N := by
  rw [← IsSemiregularSpace.deltaClosure_eq_closure]
  exact deltaPreClosure_deltaClosure_union

/-- On semiregular spaces, $\mathbb{P}\mathrm{int}_\delta(\mathrm{int}(S) \cap N) =
\mathrm{int}(S) \cap \mathbb{P}\mathrm{int}_\delta(N)$. -/
theorem IsSemiregularSpace.deltaPreInterior_interior_inter [IsSemiregularSpace X] (S N : Set X) :
    deltaPreInterior (interior S ∩ N) = interior S ∩ deltaPreInterior N := by
  rw [← IsSemiregularSpace.deltaInterior_eq_interior]
  exact deltaPreInterior_deltaInterior_inter

end CalculusAndRepairedTheorems

section Partitions

variable {X : Type*} [TopologicalSpace X]

/-- Mutual singleton $\delta\mathbb{P}$-closure membership forces equality of singleton
$\delta\mathbb{P}$-closures: if $c \in \mathbb{P}\mathrm{cl}_\delta(\{d\})$ and
$d \in \mathbb{P}\mathrm{cl}_\delta(\{c\})$, then
$\mathbb{P}\mathrm{cl}_\delta(\{c\}) = \mathbb{P}\mathrm{cl}_\delta(\{d\})$. -/
theorem deltaPreClosure_singleton_eq_of_mem {c d : X}
    (hc : c ∈ deltaPreClosure ({d} : Set X)) (hd : d ∈ deltaPreClosure ({c} : Set X)) :
    deltaPreClosure ({c} : Set X) = deltaPreClosure ({d} : Set X) :=
  Subset.antisymm
    (deltaPreClosure_minimal (singleton_subset_iff.mpr hc) isDeltaPreclosed_deltaPreClosure)
    (deltaPreClosure_minimal (singleton_subset_iff.mpr hd) isDeltaPreclosed_deltaPreClosure)

/-- If every $\delta\mathbb{P}$-open subset of $X$ is $\delta\mathbb{P}$-closed, then
$d \in \mathbb{P}\mathrm{cl}_\delta(\{c\})$ implies $c \in \mathbb{P}\mathrm{cl}_\delta(\{d\})$. -/
theorem mem_deltaPreClosure_singleton_symm
    (h : ∀ S : Set X, IsDeltaPreopen S → IsDeltaPreclosed S) {c d : X}
    (hd : d ∈ deltaPreClosure ({c} : Set X)) :
    c ∈ deltaPreClosure ({d} : Set X) := by
  rw [mem_deltaPreClosure_iff] at hd ⊢
  intro U hU hcU
  by_contra hDisj
  rw [Set.not_nonempty_iff_eq_empty] at hDisj
  have hdUc : d ∈ Uᶜ := fun hdU ↦
    Set.notMem_empty d (hDisj ▸ ⟨hdU, rfl⟩)
  have hUc : IsDeltaPreopen Uᶜ := isDeltaPreclosed_iff.mp (h U hU)
  obtain ⟨y, hyUc, rfl⟩ := hd Uᶜ hUc hdUc
  exact hyUc hcU

/-- If every $\delta\mathbb{P}$-open subset of $X$ is $\delta\mathbb{P}$-closed, then the
singleton $\delta\mathbb{P}$-closures $\{\mathbb{P}\mathrm{cl}_\delta(\{c\}) \mid c \in X\}$
form a partition of $X$. -/
theorem isPartition_range_deltaPreClosure_singleton
    (h : ∀ S : Set X, IsDeltaPreopen S → IsDeltaPreclosed S) :
    Setoid.IsPartition (Set.range fun c : X ↦ deltaPreClosure ({c} : Set X)) := by
  refine ⟨?_, fun a ↦ ⟨deltaPreClosure ({a} : Set X), ?_, ?_⟩⟩
  · rintro ⟨c, hc⟩
    dsimp only at hc
    have hcMem : c ∈ deltaPreClosure ({c} : Set X) := subset_deltaPreClosure rfl
    rw [hc] at hcMem
    exact hcMem
  · exact ⟨⟨a, rfl⟩, subset_deltaPreClosure rfl⟩
  · rintro B ⟨⟨c, rfl⟩, haB⟩
    dsimp only at haB ⊢
    have hcMem : c ∈ deltaPreClosure ({a} : Set X) :=
      mem_deltaPreClosure_singleton_symm h haB
    exact deltaPreClosure_singleton_eq_of_mem hcMem haB

end Partitions

end Papers.arxiv_2403_00654
