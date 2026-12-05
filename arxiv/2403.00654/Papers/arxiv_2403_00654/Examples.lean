module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huda Mohsin and Faik Mayah,
   "On δℙ-approximation Spaces", arXiv:2403.00654v1 (2024-03-01),
   https://arxiv.org/abs/2403.00654. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2403_00654.Defs

/-!
# Concrete Examples and Table 1 from `arXiv:2403.00654v1`

Formalizes the finite relational approximation space and all concrete worked examples from
Section 4 of Huda Mohsin and Faik Mayah, *"On $\delta\mathbb{P}$-approximation Spaces"*
(`arXiv:2403.00654v1`, `my_paper.tex`):

1. **Example 15 (per-environment Example 1)**: `ex1Rel` on `Fin 4`
   ($0 \mapsto u_1, 1 \mapsto u_2, 2 \mapsto u_3, 3 \mapsto u_4$) generates
   `Ex1Space := RelApproxSpace (Fin 4) ex1Rel` with open sets
   $\{\emptyset, \{u_3\}, \{u_4\}, \{u_3, u_4\}, \{u_1, u_2, u_3\}, \mathbb{X}\}$, and every
   subset $S \subseteq \mathbb{X}$ is $\delta\mathbb{P}$-open (hence $\delta\mathbb{P}$-exact).
2. **Example 25 (per-environment Example 2)**: explicit non-converse witnesses for strong and
   weak membership chains in `Ex1Space` (recording both the literal statement for $u_3$ and the
   active non-converse witness at $u_2$).
3. **Example 26 (per-environment Example 3) and Table 1**: exact topological, $\mathbb{P}$-, and
   $\delta\mathbb{P}$-accuracy measures for all 14 nonempty proper subsets of `Ex1Space`, plus the
   text's highlighted comparisons on $\{u_3, u_4\}$ and $\{u_1, u_3, u_4\}$.
4. **Examples 28, 30, 33, 35 (per-environment Examples 4–7)**: $\delta\mathbb{P}$-rough inclusion
   of $\{u_2, u_4\}$ in $\{u_1, u_2, u_4\}$, $\delta\mathbb{P}$-exactness of $\{u_2, u_3, u_4\}$,
   separation of the $RD/IUD/EUD$ definability classes, and exactness/roughness separation
   witnesses.

## Main declarations

- `Papers.arxiv_2403_00654.ex1Rel`, `Papers.arxiv_2403_00654.Ex1Space`,
  `Papers.arxiv_2403_00654.ex1Pt`
- `Papers.arxiv_2403_00654.isOpen_ex1Space_iff`,
  `Papers.arxiv_2403_00654.ex1Space_isDeltaPreopen`,
  `Papers.arxiv_2403_00654.ex1Space_deltaPreInterior_eq`,
  `Papers.arxiv_2403_00654.ex1Space_deltaPreClosure_eq`
- `Papers.arxiv_2403_00654.ex2_literal_deltaPreStrong_vs_preStrong`,
  `Papers.arxiv_2403_00654.ex2_nonconverse_strongMem`,
  `Papers.arxiv_2403_00654.ex2_nonconverse_preStrongMem`,
  `Papers.arxiv_2403_00654.ex2_nonconverse_weakMem`,
  `Papers.arxiv_2403_00654.ex2_nonconverse_preWeakMem`
- `Papers.arxiv_2403_00654.ex3_table1_rows`
- `Papers.arxiv_2403_00654.ex4_deltaPreRough_inclusions`,
  `Papers.arxiv_2403_00654.ex5_deltaPreExact`,
  `Papers.arxiv_2403_00654.ex6_definability_separations`,
  `Papers.arxiv_2403_00654.ex7_exactness_separations`

## Source correspondence

Formalizes Section 4 examples from `my_paper.tex` (`arXiv:2403.00654v1`):
- Example 15 (per-environment Example 1, `my_paper.tex`, lines 287–290)
- Example 25 (per-environment Example 2, `my_paper.tex`, line 478)
- Example 26 (per-environment Example 3), Table 1, and accuracy comparisons (`my_paper.tex`,
  lines 485–516)
- Examples 28, 30, 33, and 35 (per-environment Examples 4–7, `my_paper.tex`, lines 535–618,
  valid claims; refutations of the contradictory sentence in Example 33 / per-environment
  Example 6 and Remark 10(2) / per-environment Remark 3(2) on `Ex1Space` are in
  `Papers/arxiv_2403_00654/Counterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2403_00654

open Set TopologicalSpace

section Example1Space

/-- The four-point binary relation
$\{(0,0),(0,1),(0,2),(1,2),(2,3)\}$ on `Fin 4`. -/
def ex1Rel (x y : Fin 4) : Prop :=
  (x = 0 ∧ (y = 0 ∨ y = 1 ∨ y = 2)) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)

/-- Unfolding characterization of `Papers.arxiv_2403_00654.ex1Rel`. -/
@[simp, grind =]
lemma ex1Rel_iff {x y : Fin 4} :
    ex1Rel x y ↔ (x = 0 ∧ (y = 0 ∨ y = 1 ∨ y = 2)) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) :=
  Iff.rfl

/-- The relational approximation space `RelApproxSpace (Fin 4) ex1Rel`. -/
abbrev Ex1Space : Type :=
  RelApproxSpace (Fin 4) ex1Rel

/-- Canonical embedding `Fin 4 → Ex1Space` mapping $0,1,2,3$ to $u_1,u_2,u_3,u_4$. -/
def ex1Pt (i : Fin 4) : Ex1Space :=
  WithTopology.toTopology (relTopology ex1Rel) i

/-- Explicit equational unfolding of `Papers.arxiv_2403_00654.ex1Pt`. -/
lemma ex1Pt_def (i : Fin 4) :
    ex1Pt i = WithTopology.toTopology (relTopology ex1Rel) i :=
  rfl

/-- `Papers.arxiv_2403_00654.ex1Pt` is injective. -/
theorem ex1Pt_injective : Function.Injective ex1Pt := by
  intro i j hij
  exact congrArg WithTopology.ofTopology hij

/-- Right neighborhoods of `ex1Rel`. -/
theorem ex1Rel_rightNhds :
    relRightNhd ex1Rel 0 = {0, 1, 2} ∧
      relRightNhd ex1Rel 1 = {2} ∧
      relRightNhd ex1Rel 2 = {3} ∧
      relRightNhd ex1Rel 3 = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y <;> fin_cases y <;> simp

private lemma ex1Pre_open_cond_iff {V : Set (Fin 4)} :
    (V = ∅ ∨ V = {2} ∨ V = {3} ∨ V = {2, 3} ∨ V = {0, 1, 2} ∨ V = Set.univ) ↔
      ((0 : Fin 4) ∈ V → (1 : Fin 4) ∈ V ∧ (2 : Fin 4) ∈ V) ∧
      ((1 : Fin 4) ∈ V → (0 : Fin 4) ∈ V ∧ (2 : Fin 4) ∈ V) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro ⟨h0, h1⟩
    by_cases hv0 : (0 : Fin 4) ∈ V
    · obtain ⟨hv1, hv2⟩ := h0 hv0
      by_cases hv3 : (3 : Fin 4) ∈ V
      · right; right; right; right; right
        ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
      · right; right; right; right; left
        ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
    · have hv1 : (1 : Fin 4) ∉ V := fun h ↦ hv0 (h1 h).1
      by_cases hv2 : (2 : Fin 4) ∈ V
      · by_cases hv3 : (3 : Fin 4) ∈ V
        · right; right; right; left
          ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
        · right; left
          ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
      · by_cases hv3 : (3 : Fin 4) ∈ V
        · right; right; left
          ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]
        · left
          ext x; fin_cases x <;> simp [hv0, hv1, hv2, hv3]

private lemma ex1GenerateOpen_iff {V : Set (Fin 4)} :
    TopologicalSpace.GenerateOpen (Set.range (relRightNhd ex1Rel)) V ↔
      ((0 : Fin 4) ∈ V → (1 : Fin 4) ∈ V ∧ (2 : Fin 4) ∈ V) ∧
      ((1 : Fin 4) ∈ V → (0 : Fin 4) ∈ V ∧ (2 : Fin 4) ∈ V) := by
  constructor
  · intro hV
    induction hV with
    | basic s hs =>
      obtain ⟨x, rfl⟩ := hs
      fin_cases x <;> simp
    | univ => simp
    | inter s t _ _ ihs iht =>
      exact ⟨fun h ↦ ⟨⟨(ihs.1 h.1).1, (iht.1 h.2).1⟩, ⟨(ihs.1 h.1).2, (iht.1 h.2).2⟩⟩,
        fun h ↦ ⟨⟨(ihs.2 h.1).1, (iht.2 h.2).1⟩, ⟨(ihs.2 h.1).2, (iht.2 h.2).2⟩⟩⟩
    | sUnion S _ ihS =>
      refine ⟨?_, ?_⟩ <;> rintro ⟨s, hsS, hxs⟩
      · exact ⟨⟨s, hsS, ((ihS s hsS).1 hxs).1⟩, ⟨s, hsS, ((ihS s hsS).1 hxs).2⟩⟩
      · exact ⟨⟨s, hsS, ((ihS s hsS).2 hxs).1⟩, ⟨s, hsS, ((ihS s hsS).2 hxs).2⟩⟩
  · intro h
    rcases ex1Pre_open_cond_iff.mpr h with (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [← ex1Rel_rightNhds.2.2.2]
      exact GenerateOpen.basic _ ⟨3, rfl⟩
    · rw [← ex1Rel_rightNhds.2.1]
      exact GenerateOpen.basic _ ⟨1, rfl⟩
    · rw [← ex1Rel_rightNhds.2.2.1]
      exact GenerateOpen.basic _ ⟨2, rfl⟩
    · have hEq : ({2, 3} : Set (Fin 4)) = ⋃₀ {({2} : Set (Fin 4)), ({3} : Set (Fin 4))} := by
        ext x; simp [or_comm]
      rw [hEq]
      refine GenerateOpen.sUnion _ fun s hs ↦ ?_
      rcases hs with rfl | rfl
      · exact GenerateOpen.basic _ ⟨1, ex1Rel_rightNhds.2.1⟩
      · exact GenerateOpen.basic _ ⟨2, ex1Rel_rightNhds.2.2.1⟩
    · rw [← ex1Rel_rightNhds.1]
      exact GenerateOpen.basic _ ⟨0, rfl⟩
    · exact GenerateOpen.univ

/-- Complete classification of open sets in `Ex1Space`:
$\tau = \{\emptyset, \{u_3\}, \{u_4\}, \{u_3, u_4\}, \{u_1, u_2, u_3\}, \mathbb{X}\}$. -/
theorem isOpen_ex1Space_iff {U : Set Ex1Space} :
    IsOpen U ↔
      U = ∅ ∨ U = {ex1Pt 2} ∨ U = {ex1Pt 3} ∨ U = {ex1Pt 2, ex1Pt 3} ∨
        U = {ex1Pt 0, ex1Pt 1, ex1Pt 2} ∨ U = Set.univ := by
  rw [isOpen_relApproxSpace_iff, ex1GenerateOpen_iff, ← ex1Pre_open_cond_iff]
  have hImg : ∀ V : Set (Fin 4),
      WithTopology.toTopology (relTopology ex1Rel) ⁻¹' U = V ↔
        U = ex1Pt '' V := by
    intro V
    constructor
    · intro h
      ext z
      rw [← h]
      exact ⟨fun hz ↦ ⟨z.ofTopology, hz, WithTopology.toTopology_ofTopology (relTopology ex1Rel) z⟩,
        fun ⟨i, hi, hiEq⟩ ↦ hiEq ▸ hi⟩
    · intro h
      rw [h]
      ext i
      exact ex1Pt_injective.mem_set_image
  simp only [hImg]
  have he : ex1Pt '' ∅ = (∅ : Set Ex1Space) := image_empty _
  have h2 : ex1Pt '' ({2} : Set (Fin 4)) = {ex1Pt 2} := image_singleton
  have h3 : ex1Pt '' ({3} : Set (Fin 4)) = {ex1Pt 3} := image_singleton
  have h23 : ex1Pt '' ({2, 3} : Set (Fin 4)) = {ex1Pt 2, ex1Pt 3} := by
    ext z; simp [ex1Pt_def]
  have h012 : ex1Pt '' ({0, 1, 2} : Set (Fin 4)) = {ex1Pt 0, ex1Pt 1, ex1Pt 2} := by
    ext z; simp [ex1Pt_def]
  have hu : ex1Pt '' (Set.univ : Set (Fin 4)) = Set.univ := by
    ext z
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨z.ofTopology, WithTopology.toTopology_ofTopology (relTopology ex1Rel) z⟩
  rw [he, h2, h3, h23, h012, hu]

private lemma ex1Pt_mem_interior_iff {S : Set Ex1Space} :
    (ex1Pt 0 ∈ interior S ↔ ex1Pt 0 ∈ S ∧ ex1Pt 1 ∈ S ∧ ex1Pt 2 ∈ S) ∧
      (ex1Pt 1 ∈ interior S ↔ ex1Pt 0 ∈ S ∧ ex1Pt 1 ∈ S ∧ ex1Pt 2 ∈ S) ∧
      (ex1Pt 2 ∈ interior S ↔ ex1Pt 2 ∈ S) ∧
      (ex1Pt 3 ∈ interior S ↔ ex1Pt 3 ∈ S) := by
  have h012open : IsOpen ({ex1Pt 0, ex1Pt 1, ex1Pt 2} : Set Ex1Space) :=
    isOpen_ex1Space_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h2open : IsOpen ({ex1Pt 2} : Set Ex1Space) :=
    isOpen_ex1Space_iff.mpr (Or.inr (Or.inl rfl))
  have h3open : IsOpen ({ex1Pt 3} : Set Ex1Space) :=
    isOpen_ex1Space_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hsub : interior S ⊆ S := interior_subset
      rcases isOpen_ex1Space_iff.mp isOpen_interior with (hU | hU | hU | hU | hU | hU)
      · rw [hU] at h; exact False.elim h
      · rw [hU] at h; exact False.elim (ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 2) h)
      · rw [hU] at h; exact False.elim (ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 3) h)
      · rw [hU] at h
        rcases h with h0 | h0
        · exact False.elim (ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 2) h0)
        · exact False.elim (ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 3) h0)
      · rw [hU] at hsub
        exact ⟨hsub (Or.inl rfl), hsub (Or.inr (Or.inl rfl)), hsub (Or.inr (Or.inr rfl))⟩
      · rw [hU] at hsub
        exact ⟨hsub (Set.mem_univ _), hsub (Set.mem_univ _), hsub (Set.mem_univ _)⟩
    · rintro ⟨h0, h1, h2⟩
      refine interior_maximal ?_ h012open (Or.inl rfl)
      rintro z (rfl | rfl | rfl) <;> assumption
  · constructor
    · intro h
      have hsub : interior S ⊆ S := interior_subset
      rcases isOpen_ex1Space_iff.mp isOpen_interior with (hU | hU | hU | hU | hU | hU)
      · rw [hU] at h; exact False.elim h
      · rw [hU] at h; exact False.elim (ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 2) h)
      · rw [hU] at h; exact False.elim (ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 3) h)
      · rw [hU] at h
        rcases h with h1 | h1
        · exact False.elim (ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 2) h1)
        · exact False.elim (ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 3) h1)
      · rw [hU] at hsub
        exact ⟨hsub (Or.inl rfl), hsub (Or.inr (Or.inl rfl)), hsub (Or.inr (Or.inr rfl))⟩
      · rw [hU] at hsub
        exact ⟨hsub (Set.mem_univ _), hsub (Set.mem_univ _), hsub (Set.mem_univ _)⟩
    · rintro ⟨h0, h1, h2⟩
      refine interior_maximal ?_ h012open (Or.inr (Or.inl rfl))
      rintro z (rfl | rfl | rfl) <;> assumption
  · exact ⟨fun h ↦ interior_subset h,
      fun h ↦ interior_maximal (singleton_subset_iff.mpr h) h2open rfl⟩
  · exact ⟨fun h ↦ interior_subset h,
      fun h ↦ interior_maximal (singleton_subset_iff.mpr h) h3open rfl⟩

private lemma ex1Pt_mem_closure_iff {S : Set Ex1Space} :
    (ex1Pt 0 ∈ closure S ↔ ex1Pt 0 ∈ S ∨ ex1Pt 1 ∈ S ∨ ex1Pt 2 ∈ S) ∧
      (ex1Pt 1 ∈ closure S ↔ ex1Pt 0 ∈ S ∨ ex1Pt 1 ∈ S ∨ ex1Pt 2 ∈ S) ∧
      (ex1Pt 2 ∈ closure S ↔ ex1Pt 2 ∈ S) ∧
      (ex1Pt 3 ∈ closure S ↔ ex1Pt 3 ∈ S) := by
  have h := ex1Pt_mem_interior_iff (S := Sᶜ)
  simp only [interior_compl, mem_compl_iff] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← not_iff_not, h.1]; simp only [not_or]
  · rw [← not_iff_not, h.2.1]; simp only [not_or]
  · rw [← not_iff_not, h.2.2.1]
  · rw [← not_iff_not, h.2.2.2]

private lemma ex1Pt_mem_preInterior_iff {S : Set Ex1Space} :
    (ex1Pt 0 ∈ preInterior S ↔ ex1Pt 0 ∈ S ∧ ex1Pt 2 ∈ S) ∧
      (ex1Pt 1 ∈ preInterior S ↔ ex1Pt 1 ∈ S ∧ ex1Pt 2 ∈ S) ∧
      (ex1Pt 2 ∈ preInterior S ↔ ex1Pt 2 ∈ S) ∧
      (ex1Pt 3 ∈ preInterior S ↔ ex1Pt 3 ∈ S) := by
  rw [preInterior_eq_inter_interior_closure]
  have hi := ex1Pt_mem_interior_iff (S := closure S)
  have hc := ex1Pt_mem_closure_iff (S := S)
  simp only [mem_inter_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hi.1, hc.1, hc.2.1, hc.2.2.1]
    exact ⟨fun ⟨h0, _, _, h2⟩ ↦ ⟨h0, h2⟩,
      fun ⟨h0, h2⟩ ↦ ⟨h0, Or.inr (Or.inr h2), Or.inr (Or.inr h2), h2⟩⟩
  · rw [hi.2.1, hc.1, hc.2.1, hc.2.2.1]
    exact ⟨fun ⟨h1, _, _, h2⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr (Or.inr h2), Or.inr (Or.inr h2), h2⟩⟩
  · rw [hi.2.2.1, hc.2.2.1]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩
  · rw [hi.2.2.2, hc.2.2.2]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

private lemma ex1Pt_mem_preClosure_iff {S : Set Ex1Space} :
    (ex1Pt 0 ∈ preClosure S ↔ ex1Pt 0 ∈ S ∨ ex1Pt 2 ∈ S) ∧
      (ex1Pt 1 ∈ preClosure S ↔ ex1Pt 1 ∈ S ∨ ex1Pt 2 ∈ S) ∧
      (ex1Pt 2 ∈ preClosure S ↔ ex1Pt 2 ∈ S) ∧
      (ex1Pt 3 ∈ preClosure S ↔ ex1Pt 3 ∈ S) := by
  rw [preClosure_eq_union_closure_interior]
  have hc := ex1Pt_mem_closure_iff (S := interior S)
  have hi := ex1Pt_mem_interior_iff (S := S)
  simp only [mem_union]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc.1, hi.1, hi.2.1, hi.2.2.1]
    exact ⟨Or.imp_right (fun h ↦ by rcases h with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | h2 <;> exact h2),
      Or.imp_right (fun h2 ↦ Or.inr (Or.inr h2))⟩
  · rw [hc.2.1, hi.1, hi.2.1, hi.2.2.1]
    exact ⟨Or.imp_right (fun h ↦ by rcases h with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | h2 <;> exact h2),
      Or.imp_right (fun h2 ↦ Or.inr (Or.inr h2))⟩
  · rw [hc.2.2.1, hi.2.2.1]
    exact ⟨fun h ↦ h.elim id id, Or.inl⟩
  · rw [hc.2.2.2, hi.2.2.2]
    exact ⟨fun h ↦ h.elim id id, Or.inl⟩

/-- Every subset of `Ex1Space` is $\delta\mathbb{P}$-open. -/
theorem ex1Space_isDeltaPreopen (S : Set Ex1Space) : IsDeltaPreopen S := by
  have h012open : IsOpen ({ex1Pt 0, ex1Pt 1, ex1Pt 2} : Set Ex1Space) :=
    isOpen_ex1Space_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h2open : IsOpen ({ex1Pt 2} : Set Ex1Space) :=
    isOpen_ex1Space_iff.mpr (Or.inr (Or.inl rfl))
  have h3open : IsOpen ({ex1Pt 3} : Set Ex1Space) :=
    isOpen_ex1Space_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hA012 : ∀ A : Set Ex1Space, IsOpen A →
      (ex1Pt 0 ∈ A ∨ ex1Pt 1 ∈ A ∨ ex1Pt 2 ∈ A) →
      {ex1Pt 0, ex1Pt 1, ex1Pt 2} ⊆ interior (closure A) := by
    intro A hA hmem
    have hc := ex1Pt_mem_closure_iff (S := A)
    have hsub : {ex1Pt 0, ex1Pt 1, ex1Pt 2} ⊆ closure A := by
      rintro z (rfl | rfl | rfl)
      · exact hc.1.mpr hmem
      · exact hc.2.1.mpr hmem
      · rcases hmem with h0 | h1 | h2
        · rcases isOpen_ex1Space_iff.mp hA with (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact False.elim h0
          · exact False.elim (ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 2) h0)
          · exact False.elim (ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 3) h0)
          · rcases h0 with h0 | h0
            · exact False.elim (ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 2) h0)
            · exact False.elim (ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 3) h0)
          · exact hc.2.2.1.mpr (Or.inr (Or.inr rfl))
          · exact hc.2.2.1.mpr (Set.mem_univ _)
        · rcases isOpen_ex1Space_iff.mp hA with (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact False.elim h1
          · exact False.elim (ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 2) h1)
          · exact False.elim (ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 3) h1)
          · rcases h1 with h1 | h1
            · exact False.elim (ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 2) h1)
            · exact False.elim (ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 3) h1)
          · exact hc.2.2.1.mpr (Or.inr (Or.inr rfl))
          · exact hc.2.2.1.mpr (Set.mem_univ _)
        · exact hc.2.2.1.mpr h2
    exact interior_maximal hsub h012open
  have hs0 : IsDeltaPreopen ({ex1Pt 0} : Set Ex1Space) := by
    rw [isDeltaPreopen_iff, singleton_subset_iff]
    refine interior_maximal (fun z hz ↦ ?_) h012open (Or.inl rfl)
    refine mem_deltaClosure_iff_forall_isOpen.mpr fun A hA hzA ↦ ?_
    have hz012 : ex1Pt 0 ∈ A ∨ ex1Pt 1 ∈ A ∨ ex1Pt 2 ∈ A := by
      rcases hz with rfl | rfl | rfl
      · exact Or.inl hzA
      · exact Or.inr (Or.inl hzA)
      · exact Or.inr (Or.inr hzA)
    exact ⟨ex1Pt 0, rfl, hA012 A hA hz012 (Or.inl rfl)⟩
  have hs1 : IsDeltaPreopen ({ex1Pt 1} : Set Ex1Space) := by
    rw [isDeltaPreopen_iff, singleton_subset_iff]
    refine interior_maximal (fun z hz ↦ ?_) h012open (Or.inr (Or.inl rfl))
    refine mem_deltaClosure_iff_forall_isOpen.mpr fun A hA hzA ↦ ?_
    have hz012 : ex1Pt 0 ∈ A ∨ ex1Pt 1 ∈ A ∨ ex1Pt 2 ∈ A := by
      rcases hz with rfl | rfl | rfl
      · exact Or.inl hzA
      · exact Or.inr (Or.inl hzA)
      · exact Or.inr (Or.inr hzA)
    exact ⟨ex1Pt 1, rfl, hA012 A hA hz012 (Or.inr (Or.inl rfl))⟩
  have hs2 : IsDeltaPreopen ({ex1Pt 2} : Set Ex1Space) := h2open.isDeltaPreopen
  have hs3 : IsDeltaPreopen ({ex1Pt 3} : Set Ex1Space) := h3open.isDeltaPreopen
  have hEq : S = ⋃ x : S, ({(x : Ex1Space)} : Set Ex1Space) := by
    ext y
    simp
  rw [hEq]
  refine IsDeltaPreopen.iUnion fun ⟨x, _⟩ ↦ ?_
  have hx : ∃ i : Fin 4, ex1Pt i = x :=
    ⟨x.ofTopology, WithTopology.toTopology_ofTopology (relTopology ex1Rel) x⟩
  obtain ⟨i, rfl⟩ := hx
  fin_cases i
  · exact hs0
  · exact hs1
  · exact hs2
  · exact hs3

/-- Every subset of `Ex1Space` has $\mathbb{P}\mathrm{int}_\delta(S) = S$. -/
theorem ex1Space_deltaPreInterior_eq (S : Set Ex1Space) : deltaPreInterior S = S :=
  (ex1Space_isDeltaPreopen S).deltaPreInterior_eq

/-- Every subset of `Ex1Space` has $\mathbb{P}\mathrm{cl}_\delta(S) = S$. -/
theorem ex1Space_deltaPreClosure_eq (S : Set Ex1Space) : deltaPreClosure S = S := by
  rw [← compl_inj_iff, compl_deltaPreClosure, ex1Space_deltaPreInterior_eq]

/-- Every subset of `Ex1Space` is $\delta\mathbb{P}$-exact. -/
theorem ex1Space_isDeltaPreExact (S : Set Ex1Space) : IsDeltaPreExact S := by
  rw [isDeltaPreExact_iff, ex1Space_deltaPreClosure_eq, ex1Space_deltaPreInterior_eq]

end Example1Space

section Examples2To7

private lemma ncard_ex1Set_eq (q : Fin 4 → Bool) :
    ({x : Ex1Space | q x.ofTopology = true} : Set Ex1Space).ncard =
      (Finset.univ.filter fun i : Fin 4 ↦ q i = true).card := by
  have hIm : {x : Ex1Space | q x.ofTopology = true} = ex1Pt '' {i : Fin 4 | q i = true} := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofTopology, hx, WithTopology.toTopology_ofTopology (relTopology ex1Rel) x⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [hIm, Set.ncard_image_of_injective _ ex1Pt_injective]
  have hFin : ({i : Fin 4 | q i = true} : Set (Fin 4)) =
      ((Finset.univ.filter fun i : Fin 4 ↦ q i = true : Finset (Fin 4)) : Set (Fin 4)) := by
    ext i; simp
  rw [hFin, Set.ncard_coe_finset]

private def ex1QInt (p : Fin 4 → Bool) : Fin 4 → Bool
  | 0 => p 0 && p 1 && p 2
  | 1 => p 0 && p 1 && p 2
  | 2 => p 2
  | 3 => p 3

private def ex1QCl (p : Fin 4 → Bool) : Fin 4 → Bool
  | 0 => p 0 || p 1 || p 2
  | 1 => p 0 || p 1 || p 2
  | 2 => p 2
  | 3 => p 3

private def ex1QPreInt (p : Fin 4 → Bool) : Fin 4 → Bool
  | 0 => p 0 && p 2
  | 1 => p 1 && p 2
  | 2 => p 2
  | 3 => p 3

private def ex1QPreCl (p : Fin 4 → Bool) : Fin 4 → Bool
  | 0 => p 0 || p 2
  | 1 => p 1 || p 2
  | 2 => p 2
  | 3 => p 3

private lemma ex1Pt_ofTopology (i : Fin 4) : (ex1Pt i).ofTopology = i :=
  rfl

private lemma ex1_accuracies_compute (p : Fin 4 → Bool)
    (hi hc hpi hpc hdp : ℕ)
    (h1 : (Finset.univ.filter fun i : Fin 4 ↦ ex1QInt p i = true).card = hi)
    (h2 : (Finset.univ.filter fun i : Fin 4 ↦ ex1QCl p i = true).card = hc)
    (h3 : (Finset.univ.filter fun i : Fin 4 ↦ ex1QPreInt p i = true).card = hpi)
    (h4 : (Finset.univ.filter fun i : Fin 4 ↦ ex1QPreCl p i = true).card = hpc)
    (h5 : (Finset.univ.filter fun i : Fin 4 ↦ p i = true).card = hdp) :
    topoAccuracy ({x : Ex1Space | p x.ofTopology = true} : Set Ex1Space) = (hi : ℚ) / hc ∧
      preAccuracy ({x : Ex1Space | p x.ofTopology = true} : Set Ex1Space) = (hpi : ℚ) / hpc ∧
      deltaPreAccuracy ({x : Ex1Space | p x.ofTopology = true} : Set Ex1Space) =
        (hdp : ℚ) / hdp := by
  have hintSet : interior ({x : Ex1Space | p x.ofTopology = true} : Set Ex1Space) =
      {x : Ex1Space | ex1QInt p x.ofTopology = true} := by
    ext x
    obtain ⟨i, rfl⟩ : ∃ i : Fin 4, ex1Pt i = x :=
      ⟨x.ofTopology, WithTopology.toTopology_ofTopology (relTopology ex1Rel) x⟩
    fin_cases i <;>
      simp [ex1Pt_mem_interior_iff, ex1Pt_ofTopology, ex1QInt, Bool.and_eq_true, and_assoc]
  have hclSet : closure ({x : Ex1Space | p x.ofTopology = true} : Set Ex1Space) =
      {x : Ex1Space | ex1QCl p x.ofTopology = true} := by
    ext x
    obtain ⟨i, rfl⟩ : ∃ i : Fin 4, ex1Pt i = x :=
      ⟨x.ofTopology, WithTopology.toTopology_ofTopology (relTopology ex1Rel) x⟩
    fin_cases i <;>
      simp [ex1Pt_mem_closure_iff, ex1Pt_ofTopology, ex1QCl, Bool.or_eq_true, or_assoc]
  have hpiSet : preInterior ({x : Ex1Space | p x.ofTopology = true} : Set Ex1Space) =
      {x : Ex1Space | ex1QPreInt p x.ofTopology = true} := by
    ext x
    obtain ⟨i, rfl⟩ : ∃ i : Fin 4, ex1Pt i = x :=
      ⟨x.ofTopology, WithTopology.toTopology_ofTopology (relTopology ex1Rel) x⟩
    fin_cases i <;>
      simp [ex1Pt_mem_preInterior_iff, ex1Pt_ofTopology, ex1QPreInt, Bool.and_eq_true]
  have hpcSet : preClosure ({x : Ex1Space | p x.ofTopology = true} : Set Ex1Space) =
      {x : Ex1Space | ex1QPreCl p x.ofTopology = true} := by
    ext x
    obtain ⟨i, rfl⟩ : ∃ i : Fin 4, ex1Pt i = x :=
      ⟨x.ofTopology, WithTopology.toTopology_ofTopology (relTopology ex1Rel) x⟩
    fin_cases i <;>
      simp [ex1Pt_mem_preClosure_iff, ex1Pt_ofTopology, ex1QPreCl, Bool.or_eq_true]
  rw [topoAccuracy_def, preAccuracy_def, deltaPreAccuracy_def, ex1Space_deltaPreInterior_eq,
    ex1Space_deltaPreClosure_eq, hintSet, hclSet, hpiSet, hpcSet]
  rw [ncard_ex1Set_eq, ncard_ex1Set_eq, ncard_ex1Set_eq, ncard_ex1Set_eq, ncard_ex1Set_eq]
  rw [h1, h2, h3, h4, h5]
  exact ⟨rfl, rfl, rfl⟩

private lemma set_pred_eq_1 (a : Fin 4) :
    ({x : Ex1Space | decide (x.ofTopology = a) = true} : Set Ex1Space) = {ex1Pt a} := by
  ext x
  simp only [mem_ofPred_eq, decide_eq_true_eq, mem_singleton_iff]
  constructor
  · intro h
    rw [← h, ex1Pt_def, WithTopology.toTopology_ofTopology]
  · rintro rfl
    simp [ex1Pt_def]

private lemma set_pred_eq_2 (a b : Fin 4) :
    ({x : Ex1Space | (decide (x.ofTopology = a) || decide (x.ofTopology = b)) = true} :
      Set Ex1Space) = {ex1Pt a, ex1Pt b} := by
  ext x
  simp only [mem_ofPred_eq, Bool.or_eq_true, decide_eq_true_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; rw [← h, ex1Pt_def, WithTopology.toTopology_ofTopology]
    · right; rw [← h, ex1Pt_def, WithTopology.toTopology_ofTopology]
  · rintro (rfl | rfl) <;> simp [ex1Pt_def]

private lemma set_pred_eq_3 (a b c : Fin 4) :
    ({x : Ex1Space |
      (decide (x.ofTopology = a) || decide (x.ofTopology = b) || decide (x.ofTopology = c)) =
        true} : Set Ex1Space) = {ex1Pt a, ex1Pt b, ex1Pt c} := by
  ext x
  simp only [mem_ofPred_eq, Bool.or_eq_true, decide_eq_true_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ((h | h) | h)
    · left; rw [← h, ex1Pt_def, WithTopology.toTopology_ofTopology]
    · right; left; rw [← h, ex1Pt_def, WithTopology.toTopology_ofTopology]
    · right; right; rw [← h, ex1Pt_def, WithTopology.toTopology_ofTopology]
  · rintro (rfl | rfl | rfl) <;> simp [ex1Pt_def]

/-- In `Ex1Space`, $u_2$ satisfies $\delta\mathbb{P}$-strong membership in $\{u_2, u_4\}$
while $u_3$ does not satisfy $\mathbb{P}$-strong membership in $\{u_2, u_4\}$. -/
theorem ex2_literal_deltaPreStrong_vs_preStrong :
    DeltaPreStrongMem (ex1Pt 1) ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) ∧
      ¬ PreStrongMem (ex1Pt 2) ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) := by
  rw [deltaPreStrongMem_iff, ex1Space_deltaPreInterior_eq, preStrongMem_iff,
    ex1Pt_mem_preInterior_iff.2.2.1]
  refine ⟨Or.inl rfl, ?_⟩
  rintro (h | h)
  · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h
  · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 3) h

/-- In `Ex1Space`, $u_2 \underline{\in}_{\delta\mathbb{P}} \{u_2, u_4\}$ while
$u_2 \underline{\notin}_\mathbb{P} \{u_2, u_4\}$, separating $\delta\mathbb{P}$-strong from
$\mathbb{P}$-strong membership at the same point. -/
theorem ex2_nonconverse_strongMem :
    DeltaPreStrongMem (ex1Pt 1) ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) ∧
      ¬ PreStrongMem (ex1Pt 1) ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) := by
  rw [deltaPreStrongMem_iff, ex1Space_deltaPreInterior_eq, preStrongMem_iff,
    ex1Pt_mem_preInterior_iff.2.1]
  refine ⟨Or.inl rfl, fun ⟨_, h2⟩ ↦ ?_⟩
  rcases h2 with h | h
  · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h
  · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 3) h

/-- In `Ex1Space`, $u_1 \underline{\in}_\mathbb{P} \{u_1, u_3\}$ while
$u_1 \underline{\notin} \{u_1, u_3\}$, separating $\mathbb{P}$-strong from topological strong
membership. -/
theorem ex2_nonconverse_preStrongMem :
    PreStrongMem (ex1Pt 0) ({ex1Pt 0, ex1Pt 2} : Set Ex1Space) ∧
      ¬ StrongMem (ex1Pt 0) ({ex1Pt 0, ex1Pt 2} : Set Ex1Space) := by
  rw [preStrongMem_iff, ex1Pt_mem_preInterior_iff.1, strongMem_iff, ex1Pt_mem_interior_iff.1]
  refine ⟨⟨Or.inl rfl, Or.inr rfl⟩, fun ⟨_, h1, _⟩ ↦ ?_⟩
  rcases h1 with h | h
  · exact ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 0) h
  · exact ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 2) h

/-- In `Ex1Space`, $u_2 \overline{\in} \{u_1, u_4\}$ while
$u_2 \overline{\notin}_\mathbb{P} \{u_1, u_4\}$, separating topological weak from
$\mathbb{P}$-weak membership. -/
theorem ex2_nonconverse_weakMem :
    WeakMem (ex1Pt 1) ({ex1Pt 0, ex1Pt 3} : Set Ex1Space) ∧
      ¬ PreWeakMem (ex1Pt 1) ({ex1Pt 0, ex1Pt 3} : Set Ex1Space) := by
  rw [weakMem_iff, ex1Pt_mem_closure_iff.2.1, preWeakMem_iff, ex1Pt_mem_preClosure_iff.2.1]
  refine ⟨Or.inl (Or.inl rfl), ?_⟩
  rintro ((h | h) | (h | h))
  · exact ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 0) h
  · exact ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 3) h
  · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h
  · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 3) h

/-- In `Ex1Space`, $u_1 \overline{\in}_\mathbb{P} \{u_3\}$ while
$u_1 \overline{\notin}_{\delta\mathbb{P}} \{u_3\}$, separating $\mathbb{P}$-weak from
$\delta\mathbb{P}$-weak membership. -/
theorem ex2_nonconverse_preWeakMem :
    PreWeakMem (ex1Pt 0) ({ex1Pt 2} : Set Ex1Space) ∧
      ¬ DeltaPreWeakMem (ex1Pt 0) ({ex1Pt 2} : Set Ex1Space) := by
  rw [preWeakMem_iff, ex1Pt_mem_preClosure_iff.1, deltaPreWeakMem_iff, ex1Space_deltaPreClosure_eq]
  refine ⟨Or.inr rfl, fun h ↦ ?_⟩
  exact ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 2) h

/-- Exact rational values of topological, $\mathbb{P}$-, and $\delta\mathbb{P}$-accuracy
measures across all 14 proper nonempty subsets of `Ex1Space`. -/
theorem ex3_table1_rows :
    (topoAccuracy ({ex1Pt 0} : Set Ex1Space) = 0 ∧
      preAccuracy ({ex1Pt 0} : Set Ex1Space) = 0 ∧
      deltaPreAccuracy ({ex1Pt 0} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 1} : Set Ex1Space) = 0 ∧
      preAccuracy ({ex1Pt 1} : Set Ex1Space) = 0 ∧
      deltaPreAccuracy ({ex1Pt 1} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 2} : Set Ex1Space) = 1 / 3 ∧
      preAccuracy ({ex1Pt 2} : Set Ex1Space) = 1 / 3 ∧
      deltaPreAccuracy ({ex1Pt 2} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 3} : Set Ex1Space) = 1 ∧
      preAccuracy ({ex1Pt 3} : Set Ex1Space) = 1 ∧
      deltaPreAccuracy ({ex1Pt 3} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 0, ex1Pt 1} : Set Ex1Space) = 0 ∧
      preAccuracy ({ex1Pt 0, ex1Pt 1} : Set Ex1Space) = 0 ∧
      deltaPreAccuracy ({ex1Pt 0, ex1Pt 1} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 0, ex1Pt 2} : Set Ex1Space) = 1 / 3 ∧
      preAccuracy ({ex1Pt 0, ex1Pt 2} : Set Ex1Space) = 2 / 3 ∧
      deltaPreAccuracy ({ex1Pt 0, ex1Pt 2} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 0, ex1Pt 3} : Set Ex1Space) = 1 / 3 ∧
      preAccuracy ({ex1Pt 0, ex1Pt 3} : Set Ex1Space) = 1 / 2 ∧
      deltaPreAccuracy ({ex1Pt 0, ex1Pt 3} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 1, ex1Pt 2} : Set Ex1Space) = 1 / 3 ∧
      preAccuracy ({ex1Pt 1, ex1Pt 2} : Set Ex1Space) = 2 / 3 ∧
      deltaPreAccuracy ({ex1Pt 1, ex1Pt 2} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) = 1 / 3 ∧
      preAccuracy ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) = 1 / 2 ∧
      deltaPreAccuracy ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 2, ex1Pt 3} : Set Ex1Space) = 1 / 2 ∧
      preAccuracy ({ex1Pt 2, ex1Pt 3} : Set Ex1Space) = 1 / 2 ∧
      deltaPreAccuracy ({ex1Pt 2, ex1Pt 3} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 0, ex1Pt 1, ex1Pt 2} : Set Ex1Space) = 1 ∧
      preAccuracy ({ex1Pt 0, ex1Pt 1, ex1Pt 2} : Set Ex1Space) = 1 ∧
      deltaPreAccuracy ({ex1Pt 0, ex1Pt 1, ex1Pt 2} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 0, ex1Pt 1, ex1Pt 3} : Set Ex1Space) = 1 / 3 ∧
      preAccuracy ({ex1Pt 0, ex1Pt 1, ex1Pt 3} : Set Ex1Space) = 1 / 3 ∧
      deltaPreAccuracy ({ex1Pt 0, ex1Pt 1, ex1Pt 3} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 0, ex1Pt 2, ex1Pt 3} : Set Ex1Space) = 1 / 2 ∧
      preAccuracy ({ex1Pt 0, ex1Pt 2, ex1Pt 3} : Set Ex1Space) = 3 / 4 ∧
      deltaPreAccuracy ({ex1Pt 0, ex1Pt 2, ex1Pt 3} : Set Ex1Space) = 1) ∧
    (topoAccuracy ({ex1Pt 1, ex1Pt 2, ex1Pt 3} : Set Ex1Space) = 1 / 2 ∧
      preAccuracy ({ex1Pt 1, ex1Pt 2, ex1Pt 3} : Set Ex1Space) = 3 / 4 ∧
      deltaPreAccuracy ({ex1Pt 1, ex1Pt 2, ex1Pt 3} : Set Ex1Space) = 1) := by
  have r1 := ex1_accuracies_compute (fun i ↦ decide (i = 0)) 0 2 0 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := ex1_accuracies_compute (fun i ↦ decide (i = 1)) 0 2 0 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r3 := ex1_accuracies_compute (fun i ↦ decide (i = 2)) 1 3 1 3 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r4 := ex1_accuracies_compute (fun i ↦ decide (i = 3)) 1 1 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r5 := ex1_accuracies_compute (fun i ↦ decide (i = 0) || decide (i = 1)) 0 2 0 2 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r6 := ex1_accuracies_compute (fun i ↦ decide (i = 0) || decide (i = 2)) 1 3 2 3 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r7 := ex1_accuracies_compute (fun i ↦ decide (i = 0) || decide (i = 3)) 1 3 1 2 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r8 := ex1_accuracies_compute (fun i ↦ decide (i = 1) || decide (i = 2)) 1 3 2 3 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r9 := ex1_accuracies_compute (fun i ↦ decide (i = 1) || decide (i = 3)) 1 3 1 2 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r10 := ex1_accuracies_compute (fun i ↦ decide (i = 2) || decide (i = 3)) 2 4 2 4 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r11 := ex1_accuracies_compute
    (fun i ↦ decide (i = 0) || decide (i = 1) || decide (i = 2)) 3 3 3 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r12 := ex1_accuracies_compute
    (fun i ↦ decide (i = 0) || decide (i = 1) || decide (i = 3)) 1 3 1 3 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r13 := ex1_accuracies_compute
    (fun i ↦ decide (i = 0) || decide (i = 2) || decide (i = 3)) 2 4 3 4 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have r14 := ex1_accuracies_compute
    (fun i ↦ decide (i = 1) || decide (i = 2) || decide (i = 3)) 2 4 3 4 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [set_pred_eq_1] at r1 r2 r3 r4
  rw [set_pred_eq_2] at r5 r6 r7 r8 r9 r10
  rw [set_pred_eq_3] at r11 r12 r13 r14
  norm_num at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩

/-- In `Ex1Space`, $\{u_2, u_4\}$ is $\delta\mathbb{P}$-roughly bottom, top, and
two-sided included in $\{u_1, u_2, u_4\}$. -/
theorem ex4_deltaPreRough_inclusions :
    DeltaPreRoughBottomSubset ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) {ex1Pt 0, ex1Pt 1, ex1Pt 3} ∧
      DeltaPreRoughTopSubset ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) {ex1Pt 0, ex1Pt 1, ex1Pt 3} ∧
      DeltaPreRoughSubset ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) {ex1Pt 0, ex1Pt 1, ex1Pt 3} := by
  have hsub : ({ex1Pt 1, ex1Pt 3} : Set Ex1Space) ⊆ {ex1Pt 0, ex1Pt 1, ex1Pt 3} := by
    rintro z (rfl | rfl) <;> simp
  have hbot : DeltaPreRoughBottomSubset ({ex1Pt 1, ex1Pt 3} : Set Ex1Space)
      {ex1Pt 0, ex1Pt 1, ex1Pt 3} := by
    rw [deltaPreRoughBottomSubset_iff, ex1Space_deltaPreInterior_eq, ex1Space_deltaPreInterior_eq]
    exact hsub
  have htop : DeltaPreRoughTopSubset ({ex1Pt 1, ex1Pt 3} : Set Ex1Space)
      {ex1Pt 0, ex1Pt 1, ex1Pt 3} := by
    rw [deltaPreRoughTopSubset_iff, ex1Space_deltaPreClosure_eq, ex1Space_deltaPreClosure_eq]
    exact hsub
  exact ⟨hbot, htop, hbot, htop⟩

/-- In `Ex1Space`, $\{u_2, u_3, u_4\}$ is $\delta\mathbb{P}$-exact. -/
theorem ex5_deltaPreExact : IsDeltaPreExact ({ex1Pt 1, ex1Pt 2, ex1Pt 3} : Set Ex1Space) :=
  ex1Space_isDeltaPreExact _

/-- In `Ex1Space`, $\{u_1, u_2\} \in \delta\mathbb{P}RD \setminus \mathbb{P}RD$,
$\{u_2\} \in \mathbb{P}IUD \setminus \delta\mathbb{P}IUD$, and
$\{u_1, u_3, u_4\} \in \mathbb{P}EUD \setminus \delta\mathbb{P}EUD$. -/
theorem ex6_definability_separations :
    ({ex1Pt 0, ex1Pt 1} ∈ DeltaPreRD Ex1Space ∧ {ex1Pt 0, ex1Pt 1} ∉ PreRD Ex1Space) ∧
      ({ex1Pt 1} ∈ PreIUD Ex1Space ∧ {ex1Pt 1} ∉ DeltaPreIUD Ex1Space) ∧
      ({ex1Pt 0, ex1Pt 2, ex1Pt 3} ∈ PreEUD Ex1Space ∧
        {ex1Pt 0, ex1Pt 2, ex1Pt 3} ∉ DeltaPreEUD Ex1Space) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_deltaPreRD_iff, ex1Space_deltaPreInterior_eq, ex1Space_deltaPreClosure_eq]
    refine ⟨⟨ex1Pt 0, Or.inl rfl⟩, fun hEq ↦ ?_⟩
    have hmem : ex1Pt 2 ∈ ({ex1Pt 0, ex1Pt 1} : Set Ex1Space) := hEq ▸ Set.mem_univ _
    rcases hmem with h | h
    · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h
    · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h
  · rw [mem_preRD_iff]
    rintro ⟨⟨z, hz⟩, _⟩
    obtain ⟨i, rfl⟩ : ∃ i : Fin 4, ex1Pt i = z :=
      ⟨z.ofTopology, WithTopology.toTopology_ofTopology (relTopology ex1Rel) z⟩
    fin_cases i
    · rcases (ex1Pt_mem_preInterior_iff.1.mp hz).2 with h | h
      · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h
      · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h
    · rcases (ex1Pt_mem_preInterior_iff.2.1.mp hz).2 with h | h
      · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h
      · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h
    · rcases ex1Pt_mem_preInterior_iff.2.2.1.mp hz with h | h
      · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h
      · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h
    · rcases ex1Pt_mem_preInterior_iff.2.2.2.mp hz with h | h
      · exact ex1Pt_injective.ne (by decide : (3 : Fin 4) ≠ 0) h
      · exact ex1Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1) h
  · rw [mem_preIUD_iff]
    refine ⟨eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_, fun hEq ↦ ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 4, ex1Pt i = z :=
        ⟨z.ofTopology, WithTopology.toTopology_ofTopology (relTopology ex1Rel) z⟩
      fin_cases i
      · exact ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 1)
          (ex1Pt_mem_preInterior_iff.1.mp hz).1
      · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1)
          (ex1Pt_mem_preInterior_iff.2.1.mp hz).2
      · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1)
          (ex1Pt_mem_preInterior_iff.2.2.1.mp hz)
      · exact ex1Pt_injective.ne (by decide : (3 : Fin 4) ≠ 1)
          (ex1Pt_mem_preInterior_iff.2.2.2.mp hz)
    · have hmem : ex1Pt 0 ∈ preClosure ({ex1Pt 1} : Set Ex1Space) := hEq ▸ Set.mem_univ _
      rcases ex1Pt_mem_preClosure_iff.1.mp hmem with h | h
      · exact ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 1) h
      · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h
  · rw [mem_deltaPreIUD_iff, ex1Space_deltaPreInterior_eq]
    rintro ⟨hEmpty, _⟩
    have hmem : ex1Pt 1 ∈ (∅ : Set Ex1Space) := hEmpty ▸ rfl
    exact hmem
  · rw [mem_preEUD_iff]
    refine ⟨⟨ex1Pt 0, ex1Pt_mem_preInterior_iff.1.mpr ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩, ?_⟩
    refine eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨i, rfl⟩ : ∃ i : Fin 4, ex1Pt i = z :=
      ⟨z.ofTopology, WithTopology.toTopology_ofTopology (relTopology ex1Rel) z⟩
    fin_cases i
    · exact ex1Pt_mem_preClosure_iff.1.mpr (Or.inl (Or.inl rfl))
    · exact ex1Pt_mem_preClosure_iff.2.1.mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact ex1Pt_mem_preClosure_iff.2.2.1.mpr (Or.inr (Or.inl rfl))
    · exact ex1Pt_mem_preClosure_iff.2.2.2.mpr (Or.inr (Or.inr rfl))
  · rw [mem_deltaPreEUD_iff, ex1Space_deltaPreClosure_eq]
    rintro ⟨_, hEq⟩
    have hmem : ex1Pt 1 ∈ ({ex1Pt 0, ex1Pt 2, ex1Pt 3} : Set Ex1Space) := hEq ▸ Set.mem_univ _
    rcases hmem with h | h | h
    · exact ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 0) h
    · exact ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 2) h
    · exact ex1Pt_injective.ne (by decide : (1 : Fin 4) ≠ 3) h

/-- In `Ex1Space`, $\{u_1, u_2\}$ is $\delta\mathbb{P}$-exact without being $\mathbb{P}$-exact,
and $\{u_2, u_3, u_4\}$ is $\mathbb{P}$-rough without being $\delta\mathbb{P}$-rough. -/
theorem ex7_exactness_separations :
    (IsDeltaPreExact ({ex1Pt 0, ex1Pt 1} : Set Ex1Space) ∧
      ¬ IsPreExact ({ex1Pt 0, ex1Pt 1} : Set Ex1Space)) ∧
    (IsPreRough ({ex1Pt 1, ex1Pt 2, ex1Pt 3} : Set Ex1Space) ∧
      ¬ IsDeltaPreRough ({ex1Pt 1, ex1Pt 2, ex1Pt 3} : Set Ex1Space)) := by
  refine ⟨⟨ex1Space_isDeltaPreExact _, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    have h0 : ex1Pt 0 ∈ preClosure ({ex1Pt 0, ex1Pt 1} : Set Ex1Space) :=
      subset_preClosure (Or.inl rfl)
    rw [isPreExact_iff.mp h] at h0
    rcases (ex1Pt_mem_preInterior_iff.1.mp h0).2 with h2 | h2
    · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 0) h2
    · exact ex1Pt_injective.ne (by decide : (2 : Fin 4) ≠ 1) h2
  · intro h
    have h0 : ex1Pt 0 ∈ preClosure ({ex1Pt 1, ex1Pt 2, ex1Pt 3} : Set Ex1Space) :=
      ex1Pt_mem_preClosure_iff.1.mpr (Or.inr (Or.inr (Or.inl rfl)))
    rw [h] at h0
    rcases preInterior_subset h0 with h' | h' | h'
    · exact ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 1) h'
    · exact ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 2) h'
    · exact ex1Pt_injective.ne (by decide : (0 : Fin 4) ≠ 3) h'
  · rw [isDeltaPreRough_iff, not_not, ex1Space_deltaPreClosure_eq, ex1Space_deltaPreInterior_eq]

end Examples2To7

end Papers.arxiv_2403_00654
