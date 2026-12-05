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
public import Papers.arxiv_2403_00654.Examples

/-!
# Source Counterexamples for `arXiv:2403.00654v1`

Provides formal, kernel-checked Lean 4 counterexamples on genuine relational approximation spaces
`RelApproxSpace (Fin 4) R` and `Ex1Space` witnessing every statement discrepancy documented in
`README.md#formalization-notes` from `my_paper.tex` (`arXiv:2403.00654v1`):

1. **Theorem 39(1)–(2) (per-environment Theorem 2(1)–(2))** (`my_paper.tex`, lines 712–745): a
   four-point relational approximation space `Thm2Space` with a $\delta\mathbb{P}$-exact subset $S$
   and $N \subseteq \mathbb{X}$ refuting $\underline{\mathbb{R}}_{\delta\mathbb{P}}(S \cup N) =
   \underline{\mathbb{R}}_{\delta\mathbb{P}}(S) \cup
   \underline{\mathbb{R}}_{\delta\mathbb{P}}(N)$ and dually
   $\overline{\mathbb{R}}_{\delta\mathbb{P}}(S' \cap N') =
   \overline{\mathbb{R}}_{\delta\mathbb{P}}(S') \cap
   \overline{\mathbb{R}}_{\delta\mathbb{P}}(N')$.
2. **Theorem 40(1)–(2) (per-environment Theorem 3(1)–(2))** (`my_paper.tex`, lines 751–769): a
   non-semiregular four-point relational approximation space `Thm3Space` refuting
   $\overline{\mathbb{R}}_{\delta\mathbb{P}}(\mathrm{cl}(S) \cup N) =
   \mathrm{cl}(S) \cup \overline{\mathbb{R}}_{\delta\mathbb{P}}(N)$ and
   $\underline{\mathbb{R}}_{\delta\mathbb{P}}(\mathrm{int}(S') \cap N') =
   \mathrm{int}(S') \cap \underline{\mathbb{R}}_{\delta\mathbb{P}}(N')$.
3. **Remarks 10(2), 20, and 23(2) (per-environment Remarks 3(2), 6, and 7(2))** (`my_paper.tex`,
   lines 228, 393, and 457): counterexamples on `Ex1Space` and `Thm3Space` showing upper
   approximations are not restricted to $y \in S$, and that literal Region 14
   ($\overline{\mathbb{R}}(S) \setminus \underline{\mathbb{R}}_{\delta\mathbb{P}}(S)$) need not be
   disjoint from $S$.
4. **Example 33, sentence 3 (per-environment Example 6)** (`my_paper.tex`, line 597): refutation of
   $\{u_2\} \in \delta\mathbb{P}IUD(\mathbb{X})$ on `Ex1Space`.
5. **Definition 31(1) and Proposition 43 (per-environment Definition 14(1) and Proposition 7)**
   (`my_paper.tex`, lines 564 and 795): witnesses that testing
   $\overline{\mathbb{R}}_{\delta\mathbb{P}}(\mathbb{X}) \neq \mathbb{X}$ is vacuously false and
   indexing $\{\overline{\mathbb{R}}_{\delta\mathbb{P}}(\{c\}) \mid c \in S\}$ by a proper
   nonempty $\delta\mathbb{P}$-open subset $S \subsetneq \mathbb{X}$ fails to cover $\mathbb{X}$.

## Main declarations

- `Papers.arxiv_2403_00654.relThm2`, `Papers.arxiv_2403_00654.Thm2Space`,
  `Papers.arxiv_2403_00654.thm2Pt`
- `Papers.arxiv_2403_00654.thm2_part1_counterexample`,
  `Papers.arxiv_2403_00654.thm2_part2_counterexample`
- `Papers.arxiv_2403_00654.relThm3`, `Papers.arxiv_2403_00654.Thm3Space`,
  `Papers.arxiv_2403_00654.thm3Pt`
- `Papers.arxiv_2403_00654.thm3_part1_counterexample`,
  `Papers.arxiv_2403_00654.thm3_part2_counterexample`
- `Papers.arxiv_2403_00654.remark3_part2_counterexample`,
  `Papers.arxiv_2403_00654.remark6_literal_region14_counterexample`,
  `Papers.arxiv_2403_00654.remark7_part2_counterexample`
- `Papers.arxiv_2403_00654.example6_sentence3_refutation`
- `Papers.arxiv_2403_00654.def14_part1_literal_empty`,
  `Papers.arxiv_2403_00654.prop7_literal_index_counterexample`

## Source correspondence

Formalizes counterexamples to statements in `my_paper.tex` (`arXiv:2403.00654v1`), supporting
`README.md#formalization-notes`:
- Theorem 39(1)–(2) (per-environment Theorem 2(1)–(2), `my_paper.tex`, lines 712–745)
- Theorem 40(1)–(2) (per-environment Theorem 3(1)–(2), `my_paper.tex`, lines 751–769)
- Remark 10(2) (per-environment Remark 3(2), `my_paper.tex`, line 228), Remark 20 (per-environment
  Remark 6, line 393), and Remark 23(2) (per-environment Remark 7(2), line 457)
- Example 33, sentence 3 (per-environment Example 6, `my_paper.tex`, line 597)
- Definition 31(1) (per-environment Definition 14(1), `my_paper.tex`, line 564) and
  Proposition 43 (per-environment Proposition 7, `my_paper.tex`, line 795)
-/

@[expose] public section

namespace Papers.arxiv_2403_00654

open Set TopologicalSpace

section Theorem2Counterexample

/-- Binary relation on `Fin 4` with right neighborhoods $0\mathbb{R} = \emptyset$,
$1\mathbb{R} = \emptyset$, $2\mathbb{R} = \{0\}$, and $3\mathbb{R} = \{1, 2\}$. -/
def relThm2 (x y : Fin 4) : Prop :=
  (x = 2 ∧ y = 0) ∨ (x = 3 ∧ (y = 1 ∨ y = 2))

/-- Unfolding characterization of `Papers.arxiv_2403_00654.relThm2`. -/
@[simp, grind =]
lemma relThm2_iff {x y : Fin 4} :
    relThm2 x y ↔ (x = 2 ∧ y = 0) ∨ (x = 3 ∧ (y = 1 ∨ y = 2)) :=
  Iff.rfl

/-- Relational approximation space `RelApproxSpace (Fin 4) relThm2`. -/
abbrev Thm2Space : Type :=
  RelApproxSpace (Fin 4) relThm2

/-- Canonical embedding `Fin 4 → Thm2Space`. -/
def thm2Pt (i : Fin 4) : Thm2Space :=
  WithTopology.toTopology (relTopology relThm2) i

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.thm2Pt`. -/
lemma thm2Pt_def (i : Fin 4) :
    thm2Pt i = WithTopology.toTopology (relTopology relThm2) i :=
  rfl

/-- `Papers.arxiv_2403_00654.thm2Pt` is injective. -/
theorem thm2Pt_injective : Function.Injective thm2Pt := by
  intro i j hij
  exact congrArg WithTopology.ofTopology hij

private lemma relThm2_rightNhds :
    relRightNhd relThm2 0 = ∅ ∧
      relRightNhd relThm2 1 = ∅ ∧
      relRightNhd relThm2 2 = {0} ∧
      relRightNhd relThm2 3 = {1, 2} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y <;> fin_cases y <;> simp

private lemma thm2Pre_open_cond_iff {V : Set (Fin 4)} :
    (V = ∅ ∨ V = {0} ∨ V = {1, 2} ∨ V = {0, 1, 2} ∨ V = Set.univ) ↔
      ((1 : Fin 4) ∈ V ↔ (2 : Fin 4) ∈ V) ∧
      ((3 : Fin 4) ∈ V → (0 : Fin 4) ∈ V ∧ (1 : Fin 4) ∈ V ∧ (2 : Fin 4) ∈ V) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h12, h3⟩
    by_cases hv3 : (3 : Fin 4) ∈ V
    · obtain ⟨hv0, hv1, hv2⟩ := h3 hv3
      right; right; right; right
      ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
    · by_cases hv1 : (1 : Fin 4) ∈ V
      · have hv2 : (2 : Fin 4) ∈ V := h12.mp hv1
        by_cases hv0 : (0 : Fin 4) ∈ V
        · right; right; right; left
          ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
        · right; right; left
          ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
      · have hv2 : (2 : Fin 4) ∉ V := fun h ↦ hv1 (h12.mpr h)
        by_cases hv0 : (0 : Fin 4) ∈ V
        · right; left
          ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
        · left
          ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]

private lemma thm2GenerateOpen_iff {V : Set (Fin 4)} :
    TopologicalSpace.GenerateOpen (Set.range (relRightNhd relThm2)) V ↔
      ((1 : Fin 4) ∈ V ↔ (2 : Fin 4) ∈ V) ∧
      ((3 : Fin 4) ∈ V → (0 : Fin 4) ∈ V ∧ (1 : Fin 4) ∈ V ∧ (2 : Fin 4) ∈ V) := by
  constructor
  · intro hV
    induction hV with
    | basic s hs =>
      obtain ⟨x, rfl⟩ := hs
      fin_cases x <;> simp
    | univ => simp
    | inter s t _ _ ihs iht =>
      refine ⟨⟨fun ⟨h1s, h1t⟩ ↦ ⟨ihs.1.mp h1s, iht.1.mp h1t⟩,
        fun ⟨h2s, h2t⟩ ↦ ⟨ihs.1.mpr h2s, iht.1.mpr h2t⟩⟩, fun ⟨h3s, h3t⟩ ↦ ?_⟩
      exact ⟨⟨(ihs.2 h3s).1, (iht.2 h3t).1⟩, ⟨(ihs.2 h3s).2.1, (iht.2 h3t).2.1⟩,
        ⟨(ihs.2 h3s).2.2, (iht.2 h3t).2.2⟩⟩
    | sUnion S _ ihS =>
      refine ⟨?_, ?_⟩
      · constructor <;> rintro ⟨s, hsS, hxs⟩
        · exact ⟨s, hsS, (ihS s hsS).1.mp hxs⟩
        · exact ⟨s, hsS, (ihS s hsS).1.mpr hxs⟩
      · rintro ⟨s, hsS, h3s⟩
        have h := (ihS s hsS).2 h3s
        exact ⟨⟨s, hsS, h.1⟩, ⟨s, hsS, h.2.1⟩, ⟨s, hsS, h.2.2⟩⟩
  · intro h
    rcases thm2Pre_open_cond_iff.mpr h with (rfl | rfl | rfl | rfl | rfl)
    · rw [← relThm2_rightNhds.1]
      exact GenerateOpen.basic _ ⟨0, rfl⟩
    · rw [← relThm2_rightNhds.2.2.1]
      exact GenerateOpen.basic _ ⟨2, rfl⟩
    · rw [← relThm2_rightNhds.2.2.2]
      exact GenerateOpen.basic _ ⟨3, rfl⟩
    · have hEq : ({0, 1, 2} : Set (Fin 4)) = ⋃₀ {({0} : Set (Fin 4)), ({1, 2} : Set (Fin 4))} := by
        ext x; fin_cases x <;> simp
      rw [hEq]
      refine GenerateOpen.sUnion _ fun s hs ↦ ?_
      rcases hs with rfl | rfl
      · exact GenerateOpen.basic _ ⟨2, relThm2_rightNhds.2.2.1⟩
      · exact GenerateOpen.basic _ ⟨3, relThm2_rightNhds.2.2.2⟩
    · exact GenerateOpen.univ

private lemma isOpen_thm2Space_iff {U : Set Thm2Space} :
    IsOpen U ↔
      U = ∅ ∨ U = {thm2Pt 0} ∨ U = {thm2Pt 1, thm2Pt 2} ∨
        U = {thm2Pt 0, thm2Pt 1, thm2Pt 2} ∨ U = Set.univ := by
  rw [isOpen_relApproxSpace_iff, thm2GenerateOpen_iff, ← thm2Pre_open_cond_iff]
  have hImg : ∀ V : Set (Fin 4),
      WithTopology.toTopology (relTopology relThm2) ⁻¹' U = V ↔ U = thm2Pt '' V := by
    intro V
    constructor
    · intro h
      ext z
      rw [← h]
      exact ⟨fun hz ↦
        ⟨z.ofTopology, hz, WithTopology.toTopology_ofTopology (relTopology relThm2) z⟩,
        fun ⟨i, hi, hiEq⟩ ↦ hiEq ▸ hi⟩
    · intro h
      rw [h]
      ext i
      exact thm2Pt_injective.mem_set_image
  simp only [hImg]
  have he : thm2Pt '' ∅ = (∅ : Set Thm2Space) := image_empty _
  have h0 : thm2Pt '' ({0} : Set (Fin 4)) = {thm2Pt 0} := image_singleton
  have h12 : thm2Pt '' ({1, 2} : Set (Fin 4)) = {thm2Pt 1, thm2Pt 2} := by
    ext z; simp [thm2Pt_def]
  have h012 : thm2Pt '' ({0, 1, 2} : Set (Fin 4)) = {thm2Pt 0, thm2Pt 1, thm2Pt 2} := by
    ext z; simp [thm2Pt_def]
  have hu : thm2Pt '' (Set.univ : Set (Fin 4)) = Set.univ := by
    ext z
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨z.ofTopology, WithTopology.toTopology_ofTopology (relTopology relThm2) z⟩
  rw [he, h0, h12, h012, hu]

private lemma thm2Pt_mem_interior_iff {S : Set Thm2Space} :
    (thm2Pt 0 ∈ interior S ↔ thm2Pt 0 ∈ S) ∧
      (thm2Pt 1 ∈ interior S ↔ thm2Pt 1 ∈ S ∧ thm2Pt 2 ∈ S) ∧
      (thm2Pt 2 ∈ interior S ↔ thm2Pt 1 ∈ S ∧ thm2Pt 2 ∈ S) ∧
      (thm2Pt 3 ∈ interior S ↔
        thm2Pt 0 ∈ S ∧ thm2Pt 1 ∈ S ∧ thm2Pt 2 ∈ S ∧ thm2Pt 3 ∈ S) := by
  have h0open : IsOpen ({thm2Pt 0} : Set Thm2Space) :=
    isOpen_thm2Space_iff.mpr (Or.inr (Or.inl rfl))
  have h12open : IsOpen ({thm2Pt 1, thm2Pt 2} : Set Thm2Space) :=
    isOpen_thm2Space_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun h ↦ interior_subset h,
      fun h ↦ interior_maximal (singleton_subset_iff.mpr h) h0open rfl⟩
  · constructor
    · intro h
      have hsub : interior S ⊆ S := interior_subset
      rcases isOpen_thm2Space_iff.mp isOpen_interior with (hU | hU | hU | hU | hU)
      · rw [hU] at h; exact False.elim h
      · rw [hU] at h; exact False.elim (thm2Pt_injective.ne (by decide : (1 : Fin 4) ≠ 0) h)
      · rw [hU] at hsub; exact ⟨hsub (Or.inl rfl), hsub (Or.inr rfl)⟩
      · rw [hU] at hsub; exact ⟨hsub (Or.inr (Or.inl rfl)), hsub (Or.inr (Or.inr rfl))⟩
      · rw [hU] at hsub; exact ⟨hsub (Set.mem_univ _), hsub (Set.mem_univ _)⟩
    · rintro ⟨h1, h2⟩
      refine interior_maximal ?_ h12open (Or.inl rfl)
      rintro z (rfl | rfl) <;> assumption
  · constructor
    · intro h
      have hsub : interior S ⊆ S := interior_subset
      rcases isOpen_thm2Space_iff.mp isOpen_interior with (hU | hU | hU | hU | hU)
      · rw [hU] at h; exact False.elim h
      · rw [hU] at h; exact False.elim (thm2Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h)
      · rw [hU] at hsub; exact ⟨hsub (Or.inl rfl), hsub (Or.inr rfl)⟩
      · rw [hU] at hsub; exact ⟨hsub (Or.inr (Or.inl rfl)), hsub (Or.inr (Or.inr rfl))⟩
      · rw [hU] at hsub; exact ⟨hsub (Set.mem_univ _), hsub (Set.mem_univ _)⟩
    · rintro ⟨h1, h2⟩
      refine interior_maximal ?_ h12open (Or.inr rfl)
      rintro z (rfl | rfl) <;> assumption
  · constructor
    · intro h
      have hsub : interior S ⊆ S := interior_subset
      rcases isOpen_thm2Space_iff.mp isOpen_interior with (hU | hU | hU | hU | hU)
      · rw [hU] at h; exact False.elim h
      · rw [hU] at h; exact False.elim (thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 0) h)
      · rw [hU] at h
        rcases h with h3 | h3
        · exact False.elim (thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h3)
        · exact False.elim (thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 2) h3)
      · rw [hU] at h
        rcases h with h3 | h3 | h3
        · exact False.elim (thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 0) h3)
        · exact False.elim (thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h3)
        · exact False.elim (thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 2) h3)
      · rw [hU] at hsub
        exact ⟨hsub (Set.mem_univ _), hsub (Set.mem_univ _), hsub (Set.mem_univ _),
          hsub (Set.mem_univ _)⟩
    · rintro ⟨h0, h1, h2, h3⟩
      refine interior_maximal ?_ isOpen_univ (Set.mem_univ _)
      intro z _
      obtain ⟨i, rfl⟩ : ∃ i : Fin 4, thm2Pt i = z :=
        ⟨z.ofTopology, WithTopology.toTopology_ofTopology (relTopology relThm2) z⟩
      fin_cases i <;> assumption

private lemma thm2Pt_mem_closure_iff {S : Set Thm2Space} :
    (thm2Pt 0 ∈ closure S ↔ thm2Pt 0 ∈ S) ∧
      (thm2Pt 1 ∈ closure S ↔ thm2Pt 1 ∈ S ∨ thm2Pt 2 ∈ S) ∧
      (thm2Pt 2 ∈ closure S ↔ thm2Pt 1 ∈ S ∨ thm2Pt 2 ∈ S) ∧
      (thm2Pt 3 ∈ closure S ↔
        thm2Pt 0 ∈ S ∨ thm2Pt 1 ∈ S ∨ thm2Pt 2 ∈ S ∨ thm2Pt 3 ∈ S) := by
  have h := thm2Pt_mem_interior_iff (S := Sᶜ)
  simp only [interior_compl, mem_compl_iff] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← not_iff_not, h.1]
  · rw [← not_iff_not, h.2.1]; simp only [not_or]
  · rw [← not_iff_not, h.2.2.1]; simp only [not_or]
  · rw [← not_iff_not, h.2.2.2]; simp only [not_or]

private lemma thm2Pt_cases (z : Thm2Space) :
    z = thm2Pt 0 ∨ z = thm2Pt 1 ∨ z = thm2Pt 2 ∨ z = thm2Pt 3 := by
  have hz : z = thm2Pt z.ofTopology :=
    (WithTopology.toTopology_ofTopology (relTopology relThm2) z).symm
  have h : z.ofTopology = 0 ∨ z.ofTopology = 1 ∨ z.ofTopology = 2 ∨ z.ofTopology = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (hz.trans (congrArg thm2Pt h))
  · exact Or.inr (Or.inl (hz.trans (congrArg thm2Pt h)))
  · exact Or.inr (Or.inr (Or.inl (hz.trans (congrArg thm2Pt h))))
  · exact Or.inr (Or.inr (Or.inr (hz.trans (congrArg thm2Pt h))))

private lemma thm2_eq_int_cl_0 :
    interior (closure ({thm2Pt 0} : Set Thm2Space)) = {thm2Pt 0} := by
  ext z
  rcases thm2Pt_cases z with rfl | rfl | rfl | rfl
  · rw [thm2Pt_mem_interior_iff.1, thm2Pt_mem_closure_iff.1]
  · rw [thm2Pt_mem_interior_iff.2.1, thm2Pt_mem_closure_iff.2.1]
    simp only [mem_singleton_iff]
    constructor
    · rintro ⟨h1 | h2, _⟩
      · exact False.elim (thm2Pt_injective.ne (by decide : (1 : Fin 4) ≠ 0) h1)
      · exact False.elim (thm2Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h2)
    · intro h; exact False.elim (thm2Pt_injective.ne (by decide : (1 : Fin 4) ≠ 0) h)
  · rw [thm2Pt_mem_interior_iff.2.2.1, thm2Pt_mem_closure_iff.2.1]
    simp only [mem_singleton_iff]
    constructor
    · rintro ⟨h1 | h2, _⟩
      · exact False.elim (thm2Pt_injective.ne (by decide : (1 : Fin 4) ≠ 0) h1)
      · exact False.elim (thm2Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h2)
    · intro h; exact False.elim (thm2Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h)
  · rw [thm2Pt_mem_interior_iff.2.2.2, thm2Pt_mem_closure_iff.2.1]
    simp only [mem_singleton_iff]
    constructor
    · rintro ⟨_, h1 | h2, _⟩
      · exact False.elim (thm2Pt_injective.ne (by decide : (1 : Fin 4) ≠ 0) h1)
      · exact False.elim (thm2Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h2)
    · intro h; exact False.elim (thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 0) h)

private lemma thm2_eq_int_cl_12 :
    interior (closure ({thm2Pt 1, thm2Pt 2} : Set Thm2Space)) = {thm2Pt 1, thm2Pt 2} := by
  ext z
  rcases thm2Pt_cases z with rfl | rfl | rfl | rfl
  · rw [thm2Pt_mem_interior_iff.1, thm2Pt_mem_closure_iff.1]
  · rw [thm2Pt_mem_interior_iff.2.1, thm2Pt_mem_closure_iff.2.1, thm2Pt_mem_closure_iff.2.2.1]
    simp
  · rw [thm2Pt_mem_interior_iff.2.2.1, thm2Pt_mem_closure_iff.2.1, thm2Pt_mem_closure_iff.2.2.1]
    simp
  · rw [thm2Pt_mem_interior_iff.2.2.2, thm2Pt_mem_closure_iff.1]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h0 | h0, _⟩
      · exact False.elim (thm2Pt_injective.ne (by decide : (0 : Fin 4) ≠ 1) h0)
      · exact False.elim (thm2Pt_injective.ne (by decide : (0 : Fin 4) ≠ 2) h0)
    · rintro (h | h)
      · exact False.elim (thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h)
      · exact False.elim (thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 2) h)

private instance instIsSemiregularSpaceThm2Space : IsSemiregularSpace Thm2Space := by
  refine ⟨fun x O hO ↦ ?_⟩
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hO
  have h0open : IsOpen ({thm2Pt 0} : Set Thm2Space) :=
    isOpen_thm2Space_iff.mpr (Or.inr (Or.inl rfl))
  have h12open : IsOpen ({thm2Pt 1, thm2Pt 2} : Set Thm2Space) :=
    isOpen_thm2Space_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  rcases isOpen_thm2Space_iff.mp hVopen with (rfl | rfl | rfl | rfl | rfl)
  · exact False.elim hxV
  · exact ⟨{thm2Pt 0}, h0open.mem_nhds hxV, thm2_eq_int_cl_0.subset.trans hVsub⟩
  · exact ⟨{thm2Pt 1, thm2Pt 2}, h12open.mem_nhds hxV, thm2_eq_int_cl_12.subset.trans hVsub⟩
  · rcases hxV with rfl | rfl | rfl
    · refine ⟨{thm2Pt 0}, h0open.mem_nhds rfl, thm2_eq_int_cl_0.subset.trans ?_⟩
      exact Set.Subset.trans (fun _ h ↦ Or.inl h) hVsub
    · refine ⟨{thm2Pt 1, thm2Pt 2}, h12open.mem_nhds (Or.inl rfl),
        thm2_eq_int_cl_12.subset.trans ?_⟩
      exact Set.Subset.trans (fun _ h ↦ Or.inr h) hVsub
    · refine ⟨{thm2Pt 1, thm2Pt 2}, h12open.mem_nhds (Or.inr rfl),
        thm2_eq_int_cl_12.subset.trans ?_⟩
      exact Set.Subset.trans (fun _ h ↦ Or.inr h) hVsub
  · exact ⟨Set.univ, isOpen_univ.mem_nhds (Set.mem_univ _), by simpa using hVsub⟩

/-- There exist subsets $S, N \subseteq \mathrm{Thm2Space}$ such that $S$ is
$\delta\mathbb{P}$-exact and
$\mathbb{P}\mathrm{int}_\delta(S \cup N) \neq
\mathbb{P}\mathrm{int}_\delta(S) \cup \mathbb{P}\mathrm{int}_\delta(N)$. -/
theorem thm2_part1_counterexample :
    ∃ (S N : Set Thm2Space),
      IsDeltaPreExact S ∧ deltaPreInterior (S ∪ N) ≠ deltaPreInterior S ∪ deltaPreInterior N := by
  let S : Set Thm2Space := {thm2Pt 1}
  let N : Set Thm2Space := {thm2Pt 0, thm2Pt 3}
  have hSexact : IsDeltaPreExact S := by
    rw [isDeltaPreExact_iff, IsSemiregularSpace.deltaPreClosure_eq_preClosure,
      IsSemiregularSpace.deltaPreInterior_eq_preInterior, preClosure_eq_union_closure_interior,
      preInterior_eq_inter_interior_closure]
    have hintS : interior S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
      rcases thm2Pt_cases z with rfl | rfl | rfl | rfl
      · exact thm2Pt_injective.ne (by decide : (0 : Fin 4) ≠ 1) (thm2Pt_mem_interior_iff.1.mp hz)
      · exact thm2Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1)
          (thm2Pt_mem_interior_iff.2.1.mp hz).2
      · exact thm2Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1)
          (thm2Pt_mem_interior_iff.2.2.1.mp hz).2
      · exact thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1)
          (thm2Pt_mem_interior_iff.2.2.2.mp hz).2.2.2
    have h1cl : thm2Pt 1 ∈ interior (closure S) := by
      rw [thm2Pt_mem_interior_iff.2.1, thm2Pt_mem_closure_iff.2.1, thm2Pt_mem_closure_iff.2.2.1]
      exact ⟨Or.inl rfl, Or.inl rfl⟩
    rw [hintS, closure_empty, union_empty]
    exact Subset.antisymm
      (subset_inter Subset.rfl (singleton_subset_iff.mpr h1cl)) inter_subset_left
  refine ⟨S, N, hSexact, fun hEq ↦ ?_⟩
  have h3in : thm2Pt 3 ∈ deltaPreInterior (S ∪ N) := by
    rw [IsSemiregularSpace.deltaPreInterior_eq_preInterior, preInterior_eq_inter_interior_closure]
    refine ⟨Or.inr (Or.inr rfl), ?_⟩
    rw [thm2Pt_mem_interior_iff.2.2.2, thm2Pt_mem_closure_iff.1, thm2Pt_mem_closure_iff.2.1,
      thm2Pt_mem_closure_iff.2.2.1, thm2Pt_mem_closure_iff.2.2.2]
    exact ⟨Or.inr (Or.inl rfl), Or.inl (Or.inl rfl), Or.inl (Or.inl rfl),
      Or.inr (Or.inl (Or.inl rfl))⟩
  rw [hEq] at h3in
  rcases h3in with h3S | h3N
  · exact thm2Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) (deltaPreInterior_subset h3S)
  · rw [IsSemiregularSpace.deltaPreInterior_eq_preInterior, preInterior_eq_inter_interior_closure,
      mem_inter_iff, thm2Pt_mem_interior_iff.2.2.2, thm2Pt_mem_closure_iff.2.1] at h3N
    rcases h3N.2.2.1 with (h1 | h2)
    · rcases h1 with h | h
      · exact thm2Pt_injective.ne (by decide : (1 : Fin 4) ≠ 0) h
      · exact thm2Pt_injective.ne (by decide : (1 : Fin 4) ≠ 3) h
    · rcases h2 with h | h
      · exact thm2Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h
      · exact thm2Pt_injective.ne (by decide : (2 : Fin 4) ≠ 3) h

/-- There exist subsets $S, N \subseteq \mathrm{Thm2Space}$ such that $S$ is
$\delta\mathbb{P}$-exact and
$\mathbb{P}\mathrm{cl}_\delta(S \cap N) \neq
\mathbb{P}\mathrm{cl}_\delta(S) \cap \mathbb{P}\mathrm{cl}_\delta(N)$. -/
theorem thm2_part2_counterexample :
    ∃ (S N : Set Thm2Space),
      IsDeltaPreExact S ∧ deltaPreClosure (S ∩ N) ≠ deltaPreClosure S ∩ deltaPreClosure N := by
  obtain ⟨S₀, N₀, hS₀, hNe⟩ := thm2_part1_counterexample
  have hS₀c : IsDeltaPreExact S₀ᶜ := by
    rw [isDeltaPreExact_iff_isDeltaPreopen_and_isDeltaPreclosed] at hS₀ ⊢
    exact ⟨isDeltaPreclosed_iff.mp hS₀.2, isDeltaPreclosed_compl_iff.mpr hS₀.1⟩
  refine ⟨S₀ᶜ, N₀ᶜ, hS₀c, fun hEq ↦ hNe ?_⟩
  rw [← compl_inj_iff, compl_deltaPreInterior, compl_union, compl_union, compl_deltaPreInterior,
    compl_deltaPreInterior]
  exact hEq

end Theorem2Counterexample

section Theorem3Counterexample

/-- Binary relation on `Fin 4` generating a non-semiregular four-point relational space with right
neighborhoods $0\mathbb{R} = \emptyset$, $1\mathbb{R} = \{0\}$, $2\mathbb{R} = \{1, 2\}$, and
$3\mathbb{R} = \{0, 1, 3\}$. -/
def relThm3 (x y : Fin 4) : Prop :=
  (x = 1 ∧ y = 0) ∨ (x = 2 ∧ (y = 1 ∨ y = 2)) ∨ (x = 3 ∧ (y = 0 ∨ y = 1 ∨ y = 3))

/-- Unfolding characterization of `Papers.arxiv_2403_00654.relThm3`. -/
@[simp, grind =]
lemma relThm3_iff {x y : Fin 4} :
    relThm3 x y ↔
      (x = 1 ∧ y = 0) ∨ (x = 2 ∧ (y = 1 ∨ y = 2)) ∨ (x = 3 ∧ (y = 0 ∨ y = 1 ∨ y = 3)) :=
  Iff.rfl

/-- Relational approximation space `RelApproxSpace (Fin 4) relThm3`. -/
abbrev Thm3Space : Type :=
  RelApproxSpace (Fin 4) relThm3

/-- Canonical embedding `Fin 4 → Thm3Space`. -/
def thm3Pt (i : Fin 4) : Thm3Space :=
  WithTopology.toTopology (relTopology relThm3) i

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.thm3Pt`. -/
lemma thm3Pt_def (i : Fin 4) :
    thm3Pt i = WithTopology.toTopology (relTopology relThm3) i :=
  rfl

/-- `Papers.arxiv_2403_00654.thm3Pt` is injective. -/
theorem thm3Pt_injective : Function.Injective thm3Pt := by
  intro i j hij
  exact congrArg WithTopology.ofTopology hij

private lemma relThm3_rightNhds :
    relRightNhd relThm3 0 = ∅ ∧
      relRightNhd relThm3 1 = {0} ∧
      relRightNhd relThm3 2 = {1, 2} ∧
      relRightNhd relThm3 3 = {0, 1, 3} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y <;> fin_cases y <;> simp

private lemma thm3Pre_open_cond_iff {V : Set (Fin 4)} :
    (V = ∅ ∨ V = {0} ∨ V = {1} ∨ V = {0, 1} ∨ V = {1, 2} ∨ V = {0, 1, 2} ∨
        V = {0, 1, 3} ∨ V = Set.univ) ↔
      ((2 : Fin 4) ∈ V → (1 : Fin 4) ∈ V) ∧
      ((3 : Fin 4) ∈ V → (0 : Fin 4) ∈ V ∧ (1 : Fin 4) ∈ V) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h21, h3⟩
    by_cases hv3 : (3 : Fin 4) ∈ V
    · obtain ⟨hv0, hv1⟩ := h3 hv3
      by_cases hv2 : (2 : Fin 4) ∈ V
      · right; right; right; right; right; right; right
        ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
      · right; right; right; right; right; right; left
        ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
    · by_cases hv2 : (2 : Fin 4) ∈ V
      · have hv1 : (1 : Fin 4) ∈ V := h21 hv2
        by_cases hv0 : (0 : Fin 4) ∈ V
        · right; right; right; right; right; left
          ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
        · right; right; right; right; left
          ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
      · by_cases hv0 : (0 : Fin 4) ∈ V <;> by_cases hv1 : (1 : Fin 4) ∈ V
        · right; right; right; left; ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
        · right; left; ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
        · right; right; left; ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
        · left; ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]

private lemma thm3GenerateOpen_iff {V : Set (Fin 4)} :
    TopologicalSpace.GenerateOpen (Set.range (relRightNhd relThm3)) V ↔
      ((2 : Fin 4) ∈ V → (1 : Fin 4) ∈ V) ∧
      ((3 : Fin 4) ∈ V → (0 : Fin 4) ∈ V ∧ (1 : Fin 4) ∈ V) := by
  constructor
  · intro hV
    induction hV with
    | basic s hs =>
      obtain ⟨x, rfl⟩ := hs
      fin_cases x <;> simp
    | univ => simp
    | inter s t _ _ ihs iht =>
      exact ⟨fun ⟨h2s, h2t⟩ ↦ ⟨ihs.1 h2s, iht.1 h2t⟩,
        fun ⟨h3s, h3t⟩ ↦ ⟨⟨(ihs.2 h3s).1, (iht.2 h3t).1⟩, ⟨(ihs.2 h3s).2, (iht.2 h3t).2⟩⟩⟩
    | sUnion S _ ihS =>
      refine ⟨?_, ?_⟩
      · rintro ⟨s, hsS, h2s⟩
        exact ⟨s, hsS, (ihS s hsS).1 h2s⟩
      · rintro ⟨s, hsS, h3s⟩
        have h := (ihS s hsS).2 h3s
        exact ⟨⟨s, hsS, h.1⟩, ⟨s, hsS, h.2⟩⟩
  · intro h
    have h0 : GenerateOpen (Set.range (relRightNhd relThm3)) ({0} : Set (Fin 4)) := by
      rw [← relThm3_rightNhds.2.1]; exact GenerateOpen.basic _ ⟨1, rfl⟩
    have h12 : GenerateOpen (Set.range (relRightNhd relThm3)) ({1, 2} : Set (Fin 4)) := by
      rw [← relThm3_rightNhds.2.2.1]; exact GenerateOpen.basic _ ⟨2, rfl⟩
    have h013 : GenerateOpen (Set.range (relRightNhd relThm3)) ({0, 1, 3} : Set (Fin 4)) := by
      rw [← relThm3_rightNhds.2.2.2]; exact GenerateOpen.basic _ ⟨3, rfl⟩
    have h1 : GenerateOpen (Set.range (relRightNhd relThm3)) ({1} : Set (Fin 4)) := by
      have hEq : ({1} : Set (Fin 4)) = {1, 2} ∩ {0, 1, 3} := by
        ext x; fin_cases x <;> simp
      rw [hEq]
      exact GenerateOpen.inter _ _ h12 h013
    rcases thm3Pre_open_cond_iff.mpr h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [← relThm3_rightNhds.1]; exact GenerateOpen.basic _ ⟨0, rfl⟩
    · exact h0
    · exact h1
    · have hEq : ({0, 1} : Set (Fin 4)) = ⋃₀ {({0} : Set (Fin 4)), ({1} : Set (Fin 4))} := by
        ext x; fin_cases x <;> simp
      rw [hEq]
      refine GenerateOpen.sUnion _ fun s hs ↦ ?_
      rcases hs with rfl | rfl <;> assumption
    · exact h12
    · have hEq : ({0, 1, 2} : Set (Fin 4)) = ⋃₀ {({0} : Set (Fin 4)), ({1, 2} : Set (Fin 4))} := by
        ext x; fin_cases x <;> simp
      rw [hEq]
      refine GenerateOpen.sUnion _ fun s hs ↦ ?_
      rcases hs with rfl | rfl <;> assumption
    · exact h013
    · exact GenerateOpen.univ

private lemma isOpen_thm3Space_iff {U : Set Thm3Space} :
    IsOpen U ↔
      U = ∅ ∨ U = {thm3Pt 0} ∨ U = {thm3Pt 1} ∨ U = {thm3Pt 0, thm3Pt 1} ∨
        U = {thm3Pt 1, thm3Pt 2} ∨ U = {thm3Pt 0, thm3Pt 1, thm3Pt 2} ∨
        U = {thm3Pt 0, thm3Pt 1, thm3Pt 3} ∨ U = Set.univ := by
  rw [isOpen_relApproxSpace_iff, thm3GenerateOpen_iff, ← thm3Pre_open_cond_iff]
  have hImg : ∀ V : Set (Fin 4),
      WithTopology.toTopology (relTopology relThm3) ⁻¹' U = V ↔ U = thm3Pt '' V := by
    intro V
    constructor
    · intro h
      ext z
      rw [← h]
      exact ⟨fun hz ↦
        ⟨z.ofTopology, hz, WithTopology.toTopology_ofTopology (relTopology relThm3) z⟩,
        fun ⟨i, hi, hiEq⟩ ↦ hiEq ▸ hi⟩
    · intro h
      rw [h]
      ext i
      exact thm3Pt_injective.mem_set_image
  simp only [hImg]
  have he : thm3Pt '' ∅ = (∅ : Set Thm3Space) := image_empty _
  have h0 : thm3Pt '' ({0} : Set (Fin 4)) = {thm3Pt 0} := image_singleton
  have h1 : thm3Pt '' ({1} : Set (Fin 4)) = {thm3Pt 1} := image_singleton
  have h01 : thm3Pt '' ({0, 1} : Set (Fin 4)) = {thm3Pt 0, thm3Pt 1} := by
    ext z; simp [thm3Pt_def]
  have h12 : thm3Pt '' ({1, 2} : Set (Fin 4)) = {thm3Pt 1, thm3Pt 2} := by
    ext z; simp [thm3Pt_def]
  have h012 : thm3Pt '' ({0, 1, 2} : Set (Fin 4)) = {thm3Pt 0, thm3Pt 1, thm3Pt 2} := by
    ext z; simp [thm3Pt_def]
  have h013 : thm3Pt '' ({0, 1, 3} : Set (Fin 4)) = {thm3Pt 0, thm3Pt 1, thm3Pt 3} := by
    ext z; simp [thm3Pt_def]
  have hu : thm3Pt '' (Set.univ : Set (Fin 4)) = Set.univ := by
    ext z
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨z.ofTopology, WithTopology.toTopology_ofTopology (relTopology relThm3) z⟩
  rw [he, h0, h1, h01, h12, h012, h013, hu]

private lemma thm3Pt_mem_interior_iff {S : Set Thm3Space} :
    (thm3Pt 0 ∈ interior S ↔ thm3Pt 0 ∈ S) ∧
      (thm3Pt 1 ∈ interior S ↔ thm3Pt 1 ∈ S) ∧
      (thm3Pt 2 ∈ interior S ↔ thm3Pt 1 ∈ S ∧ thm3Pt 2 ∈ S) ∧
      (thm3Pt 3 ∈ interior S ↔ thm3Pt 0 ∈ S ∧ thm3Pt 1 ∈ S ∧ thm3Pt 3 ∈ S) := by
  have h0open : IsOpen ({thm3Pt 0} : Set Thm3Space) :=
    isOpen_thm3Space_iff.mpr (Or.inr (Or.inl rfl))
  have h1open : IsOpen ({thm3Pt 1} : Set Thm3Space) :=
    isOpen_thm3Space_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h12open : IsOpen ({thm3Pt 1, thm3Pt 2} : Set Thm3Space) :=
    isOpen_thm3Space_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h013open : IsOpen ({thm3Pt 0, thm3Pt 1, thm3Pt 3} : Set Thm3Space) :=
    isOpen_thm3Space_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun h ↦ interior_subset h,
      fun h ↦ interior_maximal (singleton_subset_iff.mpr h) h0open rfl⟩
  · exact ⟨fun h ↦ interior_subset h,
      fun h ↦ interior_maximal (singleton_subset_iff.mpr h) h1open rfl⟩
  · constructor
    · intro h
      have hsub : interior S ⊆ S := interior_subset
      rcases isOpen_thm3Space_iff.mp isOpen_interior with
        (hU | hU | hU | hU | hU | hU | hU | hU)
      · rw [hU] at h; exact False.elim h
      · rw [hU] at h; exact False.elim (thm3Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h)
      · rw [hU] at h; exact False.elim (thm3Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h)
      · rw [hU] at h
        rcases h with h2 | h2
        · exact False.elim (thm3Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h2)
        · exact False.elim (thm3Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h2)
      · rw [hU] at hsub; exact ⟨hsub (Or.inl rfl), hsub (Or.inr rfl)⟩
      · rw [hU] at hsub; exact ⟨hsub (Or.inr (Or.inl rfl)), hsub (Or.inr (Or.inr rfl))⟩
      · rw [hU] at h
        rcases h with h2 | h2 | h2
        · exact False.elim (thm3Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h2)
        · exact False.elim (thm3Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h2)
        · exact False.elim (thm3Pt_injective.ne (by decide : (2 : Fin 4) ≠ 3) h2)
      · rw [hU] at hsub; exact ⟨hsub (Set.mem_univ _), hsub (Set.mem_univ _)⟩
    · rintro ⟨h1, h2⟩
      refine interior_maximal ?_ h12open (Or.inr rfl)
      rintro z (rfl | rfl) <;> assumption
  · constructor
    · intro h
      have hsub : interior S ⊆ S := interior_subset
      rcases isOpen_thm3Space_iff.mp isOpen_interior with
        (hU | hU | hU | hU | hU | hU | hU | hU)
      · rw [hU] at h; exact False.elim h
      · rw [hU] at h; exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 0) h)
      · rw [hU] at h; exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h)
      · rw [hU] at h
        rcases h with h3 | h3
        · exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 0) h3)
        · exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h3)
      · rw [hU] at h
        rcases h with h3 | h3
        · exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h3)
        · exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 2) h3)
      · rw [hU] at h
        rcases h with h3 | h3 | h3
        · exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 0) h3)
        · exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h3)
        · exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 2) h3)
      · rw [hU] at hsub
        exact ⟨hsub (Or.inl rfl), hsub (Or.inr (Or.inl rfl)), hsub (Or.inr (Or.inr rfl))⟩
      · rw [hU] at hsub
        exact ⟨hsub (Set.mem_univ _), hsub (Set.mem_univ _), hsub (Set.mem_univ _)⟩
    · rintro ⟨h0, h1, h3⟩
      refine interior_maximal ?_ h013open (Or.inr (Or.inr rfl))
      rintro z (rfl | rfl | rfl) <;> assumption

private lemma thm3Pt_mem_closure_iff {S : Set Thm3Space} :
    (thm3Pt 0 ∈ closure S ↔ thm3Pt 0 ∈ S) ∧
      (thm3Pt 1 ∈ closure S ↔ thm3Pt 1 ∈ S) ∧
      (thm3Pt 2 ∈ closure S ↔ thm3Pt 1 ∈ S ∨ thm3Pt 2 ∈ S) ∧
      (thm3Pt 3 ∈ closure S ↔ thm3Pt 0 ∈ S ∨ thm3Pt 1 ∈ S ∨ thm3Pt 3 ∈ S) := by
  have h := thm3Pt_mem_interior_iff (S := Sᶜ)
  simp only [interior_compl, mem_compl_iff] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← not_iff_not, h.1]
  · rw [← not_iff_not, h.2.1]
  · rw [← not_iff_not, h.2.2.1]; simp only [not_or]
  · rw [← not_iff_not, h.2.2.2]; simp only [not_or]

private lemma thm3Pt_cases (z : Thm3Space) :
    z = thm3Pt 0 ∨ z = thm3Pt 1 ∨ z = thm3Pt 2 ∨ z = thm3Pt 3 := by
  have hz : z = thm3Pt z.ofTopology :=
    (WithTopology.toTopology_ofTopology (relTopology relThm3) z).symm
  have h : z.ofTopology = 0 ∨ z.ofTopology = 1 ∨ z.ofTopology = 2 ∨ z.ofTopology = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (hz.trans (congrArg thm3Pt h))
  · exact Or.inr (Or.inl (hz.trans (congrArg thm3Pt h)))
  · exact Or.inr (Or.inr (Or.inl (hz.trans (congrArg thm3Pt h))))
  · exact Or.inr (Or.inr (Or.inr (hz.trans (congrArg thm3Pt h))))

private lemma thm3Space_isRegularOpen_12 :
    IsRegularOpen ({thm3Pt 1, thm3Pt 2} : Set Thm3Space) := by
  rw [isRegularOpen_iff]
  ext z
  rcases thm3Pt_cases z with rfl | rfl | rfl | rfl
  · rw [thm3Pt_mem_interior_iff.1, thm3Pt_mem_closure_iff.1]
  · rw [thm3Pt_mem_interior_iff.2.1, thm3Pt_mem_closure_iff.2.1]
  · rw [thm3Pt_mem_interior_iff.2.2.1, thm3Pt_mem_closure_iff.2.1, thm3Pt_mem_closure_iff.2.2.1]
    simp
  · rw [thm3Pt_mem_interior_iff.2.2.2, thm3Pt_mem_closure_iff.1]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h0 | h0, _⟩
      · exact False.elim (thm3Pt_injective.ne (by decide : (0 : Fin 4) ≠ 1) h0)
      · exact False.elim (thm3Pt_injective.ne (by decide : (0 : Fin 4) ≠ 2) h0)
    · rintro (h | h)
      · exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h)
      · exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 2) h)

private lemma thm3Space_deltaInterior_singleton_one :
    deltaInterior ({thm3Pt 1} : Set Thm3Space) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  obtain ⟨U, hU, hzU, hUsub⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hz
  have hz1 : z = thm3Pt 1 := hUsub hzU
  subst hz1
  have h12sub : ({thm3Pt 1, thm3Pt 2} : Set Thm3Space) ⊆ U := by
    have h1U : ({thm3Pt 1} : Set Thm3Space) ⊆ U := singleton_subset_iff.mpr hzU
    have hcl : interior (closure ({thm3Pt 1} : Set Thm3Space)) ⊆ U :=
      (interior_mono (closure_mono h1U)).trans hU.interior_closure.subset
    refine fun w hw ↦ hcl ?_
    rcases hw with rfl | rfl
    · rw [thm3Pt_mem_interior_iff.2.1, thm3Pt_mem_closure_iff.2.1]; rfl
    · rw [thm3Pt_mem_interior_iff.2.2.1, thm3Pt_mem_closure_iff.2.1,
        thm3Pt_mem_closure_iff.2.2.1]
      exact ⟨rfl, Or.inl rfl⟩
  have h2mem : thm3Pt 2 ∈ ({thm3Pt 1} : Set Thm3Space) :=
    hUsub (h12sub (Or.inr rfl))
  exact thm3Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h2mem

private lemma thm3Pt3_mem_deltaPreClosure_12 :
    thm3Pt 3 ∈ deltaPreClosure ({thm3Pt 1, thm3Pt 2} : Set Thm3Space) := by
  rw [deltaPreClosure_eq_union_closure_deltaInterior]
  refine Or.inr ?_
  have h12sub : ({thm3Pt 1, thm3Pt 2} : Set Thm3Space) ⊆ deltaInterior {thm3Pt 1, thm3Pt 2} :=
    deltaInterior_maximal Subset.rfl thm3Space_isRegularOpen_12.isDeltaOpen
  refine closure_mono h12sub ?_
  rw [thm3Pt_mem_closure_iff.2.2.2]
  exact Or.inr (Or.inl (Or.inl rfl))

/-- There exist subsets $S, N \subseteq \mathrm{Thm3Space}$ such that
$\mathbb{P}\mathrm{cl}_\delta(\overline{S} \cup N) \neq
\overline{S} \cup \mathbb{P}\mathrm{cl}_\delta(N)$. -/
theorem thm3_part1_counterexample :
    ∃ (S N : Set Thm3Space),
      deltaPreClosure (closure S ∪ N) ≠ closure S ∪ deltaPreClosure N := by
  let S : Set Thm3Space := {thm3Pt 2}
  let N : Set Thm3Space := {thm3Pt 1}
  have hclS : closure S = S := by
    ext z
    rcases thm3Pt_cases z with rfl | rfl | rfl | rfl
    · simp [S, thm3Pt_mem_closure_iff.1]
    · simp [S, thm3Pt_mem_closure_iff.2.1]
    · simp [S, thm3Pt_mem_closure_iff.2.2.1]
    · rw [thm3Pt_mem_closure_iff.2.2.2]
      simp only [S, mem_singleton_iff]
      constructor
      · rintro (h | h | h)
        · exact False.elim (thm3Pt_injective.ne (by decide : (0 : Fin 4) ≠ 2) h)
        · exact False.elim (thm3Pt_injective.ne (by decide : (1 : Fin 4) ≠ 2) h)
        · exact h
      · intro h
        exact False.elim (thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 2) h)
  have hdpN : deltaPreClosure N = N := by
    rw [deltaPreClosure_eq_union_closure_deltaInterior, thm3Space_deltaInterior_singleton_one,
      closure_empty, union_empty]
  have h3in : thm3Pt 3 ∈ deltaPreClosure (closure S ∪ N) := by
    rw [hclS, deltaPreClosure_eq_union_closure_deltaInterior]
    refine Or.inr ?_
    have h12sub : ({thm3Pt 1, thm3Pt 2} : Set Thm3Space) ⊆ deltaInterior (S ∪ N) :=
      deltaInterior_maximal (fun _ h ↦ h.symm) thm3Space_isRegularOpen_12.isDeltaOpen
    refine closure_mono h12sub ?_
    rw [thm3Pt_mem_closure_iff.2.2.2]
    exact Or.inr (Or.inl (Or.inl rfl))
  refine ⟨S, N, fun hEq ↦ ?_⟩
  rw [hEq, hclS, hdpN] at h3in
  rcases h3in with h3 | h3
  · exact thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 2) h3
  · exact thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h3

/-- There exist subsets $S, N \subseteq \mathrm{Thm3Space}$ such that
$\mathbb{P}\mathrm{int}_\delta(\mathrm{int}(S) \cap N) \neq
\mathrm{int}(S) \cap \mathbb{P}\mathrm{int}_\delta(N)$. -/
theorem thm3_part2_counterexample :
    ∃ (S N : Set Thm3Space),
      deltaPreInterior (interior S ∩ N) ≠ interior S ∩ deltaPreInterior N := by
  obtain ⟨S₀, N₀, hNe⟩ := thm3_part1_counterexample
  refine ⟨S₀ᶜ, N₀ᶜ, fun hEq ↦ hNe ?_⟩
  rw [← compl_inj_iff, compl_deltaPreClosure, compl_union, compl_union, ← interior_compl,
    compl_deltaPreClosure]
  exact hEq

end Theorem3Counterexample

section RemarksExample6Def14Prop7

/-- In `Ex1Space`, $\mathbb{P}\mathrm{cl}(\{2\}) \neq
\{y \in \{2\} \mid y \overline{\in}_\mathbb{P} \{2\}\}$ because
$0 \in \mathbb{P}\mathrm{cl}(\{2\})$ while $0 \notin \{2\}$. -/
theorem remark3_part2_counterexample :
    preClosure ({ex1Pt 2} : Set Ex1Space) ≠
      {y ∈ ({ex1Pt 2} : Set Ex1Space) | PreWeakMem y {ex1Pt 2}} := by
  intro hEq
  have h0 : ex1Pt 0 ∈ preClosure ({ex1Pt 2} : Set Ex1Space) :=
    ex2_nonconverse_preWeakMem.1
  rw [hEq] at h0
  exact ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 2) h0.1

/-- There exists a nonempty subset $S \subseteq \mathrm{Thm3Space}$ such that
$\overline{S} \setminus \mathbb{P}\mathrm{int}_\delta(S)$ is not disjoint from $S$. -/
theorem remark6_literal_region14_counterexample :
    ∃ S : Set Thm3Space,
      S.Nonempty ∧ ¬ Disjoint (topoUpperDeltaPreLowerDiff S) S := by
  let S : Set Thm3Space := {thm3Pt 0, thm3Pt 3}
  have hCompl : Sᶜ = ({thm3Pt 1, thm3Pt 2} : Set Thm3Space) := by
    ext z
    rcases thm3Pt_cases z with rfl | rfl | rfl | rfl
    · simp [S, thm3Pt_injective.eq_iff]
    · simp [S, thm3Pt_injective.eq_iff]
    · simp [S, thm3Pt_injective.eq_iff]
    · simp [S, thm3Pt_injective.eq_iff]
  refine ⟨S, ⟨thm3Pt 0, Or.inl rfl⟩, fun hDisj ↦ ?_⟩
  have h3S : thm3Pt 3 ∈ S := Or.inr rfl
  have h3notInt : thm3Pt 3 ∉ deltaPreInterior S := by
    rw [← mem_compl_iff, compl_deltaPreInterior, hCompl]
    exact thm3Pt3_mem_deltaPreClosure_12
  have h3diff : thm3Pt 3 ∈ topoUpperDeltaPreLowerDiff S := by
    rw [topoUpperDeltaPreLowerDiff_eq]
    exact ⟨subset_closure h3S, h3notInt⟩
  exact Set.disjoint_left.mp hDisj h3diff h3S

/-- In `Thm3Space`, $\mathbb{P}\mathrm{cl}_\delta(\{1, 2\}) \neq
\{y \in \{1, 2\} \mid y \overline{\in}_{\delta\mathbb{P}} \{1, 2\}\}$ because
$3 \in \mathbb{P}\mathrm{cl}_\delta(\{1, 2\})$ while $3 \notin \{1, 2\}$. -/
theorem remark7_part2_counterexample :
    deltaPreClosure ({thm3Pt 1, thm3Pt 2} : Set Thm3Space) ≠
      {y ∈ ({thm3Pt 1, thm3Pt 2} : Set Thm3Space) | DeltaPreWeakMem y {thm3Pt 1, thm3Pt 2}} := by
  intro hEq
  have h3 : thm3Pt 3 ∈ deltaPreClosure ({thm3Pt 1, thm3Pt 2} : Set Thm3Space) :=
    thm3Pt3_mem_deltaPreClosure_12
  rw [hEq] at h3
  rcases h3.1 with h | h
  · exact thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h
  · exact thm3Pt_injective.ne (by decide : (3 : Fin 4) ≠ 2) h

/-- In `Ex1Space`, $\{1\} \notin \delta\mathbb{P}IUD$. -/
theorem example6_sentence3_refutation :
    ({ex1Pt 1} : Set Ex1Space) ∉ DeltaPreIUD Ex1Space :=
  ex6_definability_separations.2.1.2

/-- Testing $\mathbb{P}\mathrm{cl}_\delta(\mathrm{univ}) \neq \mathrm{univ}$ is always false
because $\mathbb{P}\mathrm{cl}_\delta(\mathrm{univ}) = \mathrm{univ}$. -/
theorem def14_part1_literal_empty (X : Type*) [TopologicalSpace X] :
    ¬ (deltaPreClosure (Set.univ : Set X) ≠ Set.univ) := by
  rw [not_not, deltaPreClosure_univ]

/-- There exist a topological space $X$ in which every $\delta\mathbb{P}$-open subset is
$\delta\mathbb{P}$-closed and a nonempty $\delta\mathbb{P}$-open subset $S \subseteq X$ for
which $\{\mathbb{P}\mathrm{cl}_\delta(\{c\}) \mid c \in S\}$ fails to form a partition of
$X$. -/
theorem prop7_literal_index_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : Set X),
      S.Nonempty ∧ IsDeltaPreopen S ∧
        (∀ T : Set X, IsDeltaPreopen T → IsDeltaPreclosed T) ∧
        ¬ Setoid.IsPartition {B : Set X | ∃ c ∈ S, B = deltaPreClosure ({c} : Set X)} := by
  refine ⟨Ex1Space, inferInstance, {ex1Pt 0}, ⟨ex1Pt 0, rfl⟩, ex1Space_isDeltaPreopen _,
    fun T _ ↦ isDeltaPreclosed_iff.mpr (ex1Space_isDeltaPreopen Tᶜ), fun hPart ↦ ?_⟩
  obtain ⟨B, ⟨⟨c, hc, hB⟩, _⟩, _⟩ := hPart.2 (ex1Pt 1)
  have h1mem : ex1Pt 1 ∈ B := by assumption
  rw [hB, hc, ex1Space_deltaPreClosure_eq] at h1mem
  exact ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 0) h1mem

end RemarksExample6Def14Prop7

end Papers.arxiv_2403_00654
