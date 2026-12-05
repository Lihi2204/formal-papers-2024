module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq,
"A Few Projective Classes of (Non-Hausdorff) Topological Spaces",
arXiv:2404.18614 (v2), https://arxiv.org/abs/2404.18614v2.
Original paper copyright (c) 2024 Jean Goubault-Larrecq (with Open Access CC-BY notice applied
by the author), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_18614.ProjectiveClasses
public import Papers.arxiv_2404_18614.KnijnenburgExample

/-!
# Repaired Coherent Weakly Hausdorff EP-System

This module constructs a repaired $\omega$-projective ep-system $(X''_n, e_{mn}, p_{mn})_{m \le n}$
of compact, coherent, Keimel--Lawson weakly Hausdorff spaces whose projective limit fails to be
Keimel--Lawson weakly Hausdorff, realizing the second assertion of Corollary 5.4 from Section 5 of
Jean Goubault-Larrecq, *A Few Projective Classes of
(Non-Hausdorff) Topological Spaces* (`arXiv:2404.18614v2`).

In each stage $X''_n$, we impose $c_i \le'' c_j$ for all $i \le j \in \mathbb{N}$ independently of
the stage index $n$ (unlike the stage-dependent order $n \le i \le j$ of Example 5.3 in
`Papers.arxiv_2404_18614.KnijnenburgCohExample`, where the inclusions $e_{mn}$ fail to be
monotone). Every stage is Noetherian and Alexandroff-discrete in its Scott topology—hence compact,
coherent, and Keimel--Lawson weakly Hausdorff—the transition pairs $(e_{mn}, p_{mn})$ are genuine
ep-pairs for all $m \le n$, and the projective limit is not Keimel--Lawson weakly Hausdorff because
the limit threads $(a_n)_{n \in \mathbb{N}}$ and $(b_n)_{n \in \mathbb{N}}$ have disjoint upward
closures yet no disjoint open neighborhoods.

## Main declarations

- `Papers.arxiv_2404_18614.KnijnenburgCohEpStage`,
  `Papers.arxiv_2404_18614.knijnenburgCohEpToStage`,
  `Papers.arxiv_2404_18614.knijnenburgStageToCohEp`,
  `Papers.arxiv_2404_18614.KnijnenburgCohEpStage.le`,
  `Papers.arxiv_2404_18614.instPartialOrderKnijnenburgCohEpStage`: stage posets $X''_n$ with
  $c_i \le'' c_j$ for all $i \le j$.
- `Papers.arxiv_2404_18614.isOpen_withScott_cohEp_of_isUpperSet`,
  `Papers.arxiv_2404_18614.instAlexandrovDiscreteKnijnenburgCohEpStage`,
  `Papers.arxiv_2404_18614.noetherianSpace_knijnenburgCohEpStage`,
  `Papers.arxiv_2404_18614.compact_coherent_weaklyHausdorff_knijnenburgCohEpStage`: every stage
  `Topology.WithScott (KnijnenburgCohEpStage n)` is Alexandroff-discrete, Noetherian, compact,
  coherent, and Keimel--Lawson weakly Hausdorff.
- `Papers.arxiv_2404_18614.knijnenburgCohEpProj`,
  `Papers.arxiv_2404_18614.knijnenburgCohEpEmb`,
  `Papers.arxiv_2404_18614.knijnenburgCohEpEmb_id`,
  `Papers.arxiv_2404_18614.knijnenburgCohEpEmb_comp`,
  `Papers.arxiv_2404_18614.isEpPair_knijnenburgCohEpStage`,
  `Papers.arxiv_2404_18614.knijnenburgCohEpDiagram`,
  `Papers.arxiv_2404_18614.isEpSystem_knijnenburgCohEpDiagram`,
  `Papers.arxiv_2404_18614.knijnenburgCohEpCone`,
  `Papers.arxiv_2404_18614.isLimitKnijnenburgCohEpCone`,
  `Papers.arxiv_2404_18614.not_weaklyHausdorffSpace_knijnenburgCohEpLimit`: the repaired
  $\omega$-projective ep-system and proof that its projective limit fails to be Keimel--Lawson
  weakly Hausdorff.

## Source correspondence

- `projlim.tex` (`arXiv:2404.18614v2`), Section 5:
  repaired ep-system witness for `\label{corl:wH:proj:coh}` (sentence 2), companion to
  `\label{exa:knijnenburg:coh}`.

## Formalization notes

See `Papers/arxiv_2404_18614/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2404_18614/KnijnenburgCohExample.lean`: the stage-dependent order $c_i \le'_n c_j$
($n \le i \le j$) of Example 5.3 fails to yield an ep-system
(`not_isEpProjection_knijnenburgCohStageProj`), whereas dropping the stage threshold $n \le i$
preserves stagewise compactness, coherence, and weak Hausdorffness while restoring the functorial
ep-system property and preserving the failure of weak Hausdorffness in the projective limit.
-/

public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Opposite Set TopologicalSpace Topology
open PaperLib PaperLib.TopologicalSpace

/-! ### 1. Stage Posets $X''_n$ with Stage-Independent Chain $c_0 \le'' c_1 \le'' \cdots$ -/

/-- Elements of the $n$-th repaired stage $X''_n$: identical underlying set to
`KnijnenburgStage n`. -/
inductive KnijnenburgCohEpStage (n : ℕ) : Type where
  | a (k : Fin (n + 1)) : KnijnenburgCohEpStage n
  | b (k : Fin (n + 1)) : KnijnenburgCohEpStage n
  | c (k : ℕ) : KnijnenburgCohEpStage n
  deriving DecidableEq

/-- Underlying-point bijection `KnijnenburgCohEpStage n → KnijnenburgStage n`. -/
@[expose] def knijnenburgCohEpToStage {n : ℕ} : KnijnenburgCohEpStage n → KnijnenburgStage n
  | .a k => .a k
  | .b k => .b k
  | .c k => .c k

/-- Underlying-point bijection `KnijnenburgStage n → KnijnenburgCohEpStage n`. -/
@[expose] def knijnenburgStageToCohEp {n : ℕ} : KnijnenburgStage n → KnijnenburgCohEpStage n
  | .a k => .a k
  | .b k => .b k
  | .c k => .c k

@[simp] lemma knijnenburgCohEpToStage_toCohEp {n : ℕ} (x : KnijnenburgStage n) :
    knijnenburgCohEpToStage (knijnenburgStageToCohEp x) = x := by
  cases x <;> rfl

@[simp] lemma knijnenburgStageToCohEp_toStage {n : ℕ} (x : KnijnenburgCohEpStage n) :
    knijnenburgStageToCohEp (knijnenburgCohEpToStage x) = x := by
  cases x <;> rfl

/-- Stage-independent partial order $\le''$ on `KnijnenburgCohEpStage n`: $x \le'' y$ iff
$x \le y$ in `KnijnenburgStage n` or $x = c_i$ and $y = c_j$ with $i \le j$. -/
@[expose] def KnijnenburgCohEpStage.le {n : ℕ} (x y : KnijnenburgCohEpStage n) : Prop :=
  knijnenburgCohEpToStage x ≤ knijnenburgCohEpToStage y ∨
    ∃ i j : ℕ, i ≤ j ∧ x = .c i ∧ y = .c j

/-- Definitional unfolding of `KnijnenburgCohEpStage.le`. -/
theorem knijnenburgCohEpStage_le_def {n : ℕ} (x y : KnijnenburgCohEpStage n) :
    KnijnenburgCohEpStage.le x y =
      (knijnenburgCohEpToStage x ≤ knijnenburgCohEpToStage y ∨
        ∃ i j : ℕ, i ≤ j ∧ x = .c i ∧ y = .c j) := rfl

instance instPartialOrderKnijnenburgCohEpStage (n : ℕ) :
    PartialOrder (KnijnenburgCohEpStage n) where
  le := KnijnenburgCohEpStage.le
  le_refl _ := Or.inl le_rfl
  le_trans x y z hxy hyz := by
    rcases hxy with h₁ | ⟨i, j, hij, rfl, rfl⟩
    · rcases hyz with h₂ | ⟨i, j, hij, hy, rfl⟩
      · exact Or.inl (h₁.trans h₂)
      · subst hy
        rw [knijnenburgStage_le_iff] at h₁
        cases x with
        | a k =>
          refine Or.inl ?_
          rw [knijnenburgStage_le_iff]
          exact KnijnenburgElem.a_le_c_iff.mpr
            (WithTop.coe_le_coe.mpr
              ((WithTop.coe_le_coe.mp (KnijnenburgElem.a_le_c_iff.mp h₁)).trans hij))
        | b k =>
          refine Or.inl ?_
          rw [knijnenburgStage_le_iff]
          exact KnijnenburgElem.b_le_c_iff.mpr
            (WithTop.coe_le_coe.mpr
              ((WithTop.coe_le_coe.mp (KnijnenburgElem.b_le_c_iff.mp h₁)).trans hij))
        | c r =>
          have hri : r = i := KnijnenburgElem.c_le_c_iff.mp h₁
          subst hri
          exact Or.inr ⟨r, j, hij, rfl, rfl⟩
    · rcases hyz with h₂ | ⟨j', k, hjk, hjj', rfl⟩
      · rw [knijnenburgStage_le_iff] at h₂
        cases z with
        | a _ => exact False.elim (KnijnenburgElem.not_c_le_a _ _ h₂)
        | b _ => exact False.elim (KnijnenburgElem.not_c_le_b _ _ h₂)
        | c r =>
          have hjr : j = r := KnijnenburgElem.c_le_c_iff.mp h₂
          subst hjr
          exact Or.inr ⟨i, j, hij, rfl, rfl⟩
      · injection hjj' with hjeq
        subst hjeq
        exact Or.inr ⟨i, k, hij.trans hjk, rfl, rfl⟩
  le_antisymm x y hxy hyx := by
    rcases hxy with h₁ | ⟨i, j, hij, rfl, rfl⟩
    · rcases hyx with h₂ | ⟨i, j, _, hy, hx⟩
      · have h' := congrArg knijnenburgStageToCohEp (le_antisymm h₁ h₂)
        simpa using h'
      · subst hx hy
        rw [knijnenburgStage_le_iff] at h₁
        have hji : j = i := KnijnenburgElem.c_le_c_iff.mp h₁
        subst hji
        rfl
    · rcases hyx with h₂ | ⟨j', i', hji, h2, h3⟩
      · rw [knijnenburgStage_le_iff] at h₂
        have hji : j = i := KnijnenburgElem.c_le_c_iff.mp h₂
        subst hji
        rfl
      · injection h2 with hjj'
        injection h3 with hii'
        subst hjj' hii'
        exact congrArg KnijnenburgCohEpStage.c (Nat.le_antisymm hij hji)

namespace KnijnenburgCohEpStage

@[simp] lemma a_le_a_iff {n : ℕ} {k l : Fin (n + 1)} :
    (a k : KnijnenburgCohEpStage n) ≤ a l ↔ k.1 ≤ l.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h₁ | ⟨_, _, _, h2, _⟩
    · rw [knijnenburgStage_le_iff] at h₁
      exact WithTop.coe_le_coe.mp (KnijnenburgElem.a_le_a_iff.mp h₁)
    · cases h2
  · exact Or.inl ((knijnenburgStage_le_iff _ _).mpr
      (KnijnenburgElem.a_le_a_iff.mpr (WithTop.coe_le_coe.mpr h)))

@[simp] lemma b_le_b_iff {n : ℕ} {k l : Fin (n + 1)} :
    (b k : KnijnenburgCohEpStage n) ≤ b l ↔ k.1 ≤ l.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h₁ | ⟨_, _, _, h2, _⟩
    · rw [knijnenburgStage_le_iff] at h₁
      exact WithTop.coe_le_coe.mp (KnijnenburgElem.b_le_b_iff.mp h₁)
    · cases h2
  · exact Or.inl ((knijnenburgStage_le_iff _ _).mpr
      (KnijnenburgElem.b_le_b_iff.mpr (WithTop.coe_le_coe.mpr h)))

@[simp] lemma a_le_c_iff {n : ℕ} {k : Fin (n + 1)} {j : ℕ} :
    (a k : KnijnenburgCohEpStage n) ≤ c j ↔ k.1 ≤ j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h₁ | ⟨_, _, _, h2, _⟩
    · rw [knijnenburgStage_le_iff] at h₁
      exact WithTop.coe_le_coe.mp (KnijnenburgElem.a_le_c_iff.mp h₁)
    · cases h2
  · exact Or.inl ((knijnenburgStage_le_iff _ _).mpr
      (KnijnenburgElem.a_le_c_iff.mpr (WithTop.coe_le_coe.mpr h)))

@[simp] lemma b_le_c_iff {n : ℕ} {k : Fin (n + 1)} {j : ℕ} :
    (b k : KnijnenburgCohEpStage n) ≤ c j ↔ k.1 ≤ j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h₁ | ⟨_, _, _, h2, _⟩
    · rw [knijnenburgStage_le_iff] at h₁
      exact WithTop.coe_le_coe.mp (KnijnenburgElem.b_le_c_iff.mp h₁)
    · cases h2
  · exact Or.inl ((knijnenburgStage_le_iff _ _).mpr
      (KnijnenburgElem.b_le_c_iff.mpr (WithTop.coe_le_coe.mpr h)))

@[simp] lemma c_le_c_iff {n : ℕ} {i j : ℕ} :
    (c i : KnijnenburgCohEpStage n) ≤ c j ↔ i ≤ j := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨i, j, h, rfl, rfl⟩⟩
  rcases h with h₁ | ⟨i', j', hij, hi, hj⟩
  · rw [knijnenburgStage_le_iff] at h₁
    exact (KnijnenburgElem.c_le_c_iff.mp h₁).le
  · injection hi with hi'
    injection hj with hj'
    subst hi' hj'
    exact hij

@[simp] lemma not_a_le_b {n : ℕ} (k l : Fin (n + 1)) :
    ¬ (a k : KnijnenburgCohEpStage n) ≤ b l := by
  rintro (h₁ | ⟨_, _, _, h2, _⟩)
  · rw [knijnenburgStage_le_iff] at h₁
    exact KnijnenburgElem.not_a_le_b _ _ h₁
  · cases h2

@[simp] lemma not_b_le_a {n : ℕ} (k l : Fin (n + 1)) :
    ¬ (b k : KnijnenburgCohEpStage n) ≤ a l := by
  rintro (h₁ | ⟨_, _, _, h2, _⟩)
  · rw [knijnenburgStage_le_iff] at h₁
    exact KnijnenburgElem.not_b_le_a _ _ h₁
  · cases h2

@[simp] lemma not_c_le_a {n : ℕ} (i : ℕ) (k : Fin (n + 1)) :
    ¬ (c i : KnijnenburgCohEpStage n) ≤ a k := by
  rintro (h₁ | ⟨_, _, _, _, h2⟩)
  · rw [knijnenburgStage_le_iff] at h₁
    exact KnijnenburgElem.not_c_le_a _ _ h₁
  · cases h2

@[simp] lemma not_c_le_b {n : ℕ} (i : ℕ) (k : Fin (n + 1)) :
    ¬ (c i : KnijnenburgCohEpStage n) ≤ b k := by
  rintro (h₁ | ⟨_, _, _, _, h2⟩)
  · rw [knijnenburgStage_le_iff] at h₁
    exact KnijnenburgElem.not_c_le_b _ _ h₁
  · cases h2

end KnijnenburgCohEpStage

/-! ### 2. Alexandroff, Noetherian, Compact, Coherent, and Weakly Hausdorff Stages -/

private lemma finite_Iic_knijnenburgCohEpStage {n : ℕ} (u : KnijnenburgCohEpStage n) :
    (Iic u).Finite := by
  let bound : ℕ := match u with | .c m => m | _ => 0
  have hsub : Iic u ⊆ (range (KnijnenburgCohEpStage.a (n := n))) ∪
      (range (KnijnenburgCohEpStage.b (n := n))) ∪
      (KnijnenburgCohEpStage.c (n := n) '' Iic bound) := by
    intro d hd
    cases d with
    | a k => exact Or.inl (Or.inl ⟨k, rfl⟩)
    | b k => exact Or.inl (Or.inr ⟨k, rfl⟩)
    | c k =>
      refine Or.inr ⟨k, ?_, rfl⟩
      cases u with
      | a r => exact False.elim (KnijnenburgCohEpStage.not_c_le_a k r hd)
      | b r => exact False.elim (KnijnenburgCohEpStage.not_c_le_b k r hd)
      | c m => exact KnijnenburgCohEpStage.c_le_c_iff.mp hd
  exact (((finite_range (KnijnenburgCohEpStage.a (n := n))).union
    (finite_range (KnijnenburgCohEpStage.b (n := n)))).union
    ((finite_Iic bound).image (KnijnenburgCohEpStage.c (n := n)))).subset hsub

private lemma mem_of_directedOn_isLUB_knijnenburgCohEpStage {n : ℕ}
    {D : Set (Topology.WithScott (KnijnenburgCohEpStage n))}
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    {u : Topology.WithScott (KnijnenburgCohEpStage n)} (hDlub : IsLUB D u) : u ∈ D := by
  let D₀ : Set (KnijnenburgCohEpStage n) := Topology.WithScott.ofScott '' D
  have hD₀ne : D₀.Nonempty := hDne.image Topology.WithScott.ofScott
  have hD₀dir : DirectedOn (· ≤ ·) D₀ := directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)
  have hD₀fin : D₀.Finite :=
    (finite_Iic_knijnenburgCohEpStage (Topology.WithScott.ofScott u)).subset fun _ ⟨d, hdD, hdeq⟩ ↦
      hdeq ▸ hDlub.1 hdD
  obtain ⟨v, hvmax⟩ := hD₀fin.exists_maximal hD₀ne
  obtain ⟨d, hdD, hdv⟩ := hvmax.prop
  have hdlub : IsLUB D d :=
    ⟨fun z hz ↦ by
      obtain ⟨w, hwD₀, hzw, hvw⟩ :=
        hD₀dir (Topology.WithScott.ofScott z) ⟨z, hz, rfl⟩ v hvmax.prop
      have hveq : v = w := le_antisymm hvw (hvmax.le_of_ge hwD₀ hvw)
      exact hzw.trans (hveq ▸ hdv.symm.le),
      fun b hb ↦ hb hdD⟩
  exact hDlub.unique hdlub ▸ hdD

/-- Every upper set in `Topology.WithScott (KnijnenburgCohEpStage n)` is Scott-open. -/
theorem isOpen_withScott_cohEp_of_isUpperSet {n : ℕ}
    {s : Set (Topology.WithScott (KnijnenburgCohEpStage n))} (hs : IsUpperSet s) : IsOpen s := by
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (α := Topology.WithScott (KnijnenburgCohEpStage n)) (D := univ), dirSupInaccOn_univ]
  exact ⟨hs, fun _ hDne hDdir u hDlub hu ↦
    ⟨u, mem_of_directedOn_isLUB_knijnenburgCohEpStage hDne hDdir hDlub, hu⟩⟩

/-- Every stage `Topology.WithScott (KnijnenburgCohEpStage n)` is Alexandroff-discrete. -/
instance instAlexandrovDiscreteKnijnenburgCohEpStage (n : ℕ) :
    AlexandrovDiscrete (Topology.WithScott (KnijnenburgCohEpStage n)) where
  isOpen_sInter S hS := by
    refine isOpen_withScott_cohEp_of_isUpperSet fun x y hxy hx U hUS ↦ ?_
    have hUup := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (KnijnenburgCohEpStage n)) (D := univ)).mp (hS U hUS)).1
    exact hUup hxy (hx U hUS)

private lemma isCompact_knijnenburgCohEpStage_set {n : ℕ}
    (A : Set (Topology.WithScott (KnijnenburgCohEpStage n))) : IsCompact A := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ ?_
  by_cases hc : ∃ k : ℕ, Topology.WithScott.toScott (KnijnenburgCohEpStage.c k) ∈ A
  · let k₀ := Nat.find hc
    have hk₀ : Topology.WithScott.toScott (KnijnenburgCohEpStage.c k₀) ∈ A := Nat.find_spec hc
    have hfin_set : ((range (KnijnenburgCohEpStage.a (n := n))) ∪
        (range (KnijnenburgCohEpStage.b (n := n))) ∪
        (KnijnenburgCohEpStage.c (n := n) '' Iio k₀)).Finite :=
      ((finite_range (KnijnenburgCohEpStage.a (n := n))).union
        (finite_range (KnijnenburgCohEpStage.b (n := n)))).union
        ((finite_Iio k₀).image (KnijnenburgCohEpStage.c (n := n)))
    let S₀ : Set (Topology.WithScott (KnijnenburgCohEpStage n)) :=
      A ∩ (Topology.WithScott.toScott ''
        ((range (KnijnenburgCohEpStage.a (n := n))) ∪
          (range (KnijnenburgCohEpStage.b (n := n))) ∪
          (KnijnenburgCohEpStage.c (n := n) '' Iio k₀)))
    have hS₀_fin : S₀.Finite := (hfin_set.image Topology.WithScott.toScott).inter_of_right A
    obtain ⟨t₀, ht₀⟩ := hS₀_fin.isCompact.elim_finite_subcover U hU fun x hx ↦ hcov hx.1
    obtain ⟨ic₀, hic₀⟩ := mem_iUnion.mp (hcov hk₀)
    have hUic₀ := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (KnijnenburgCohEpStage n)) (D := univ)).mp (hU ic₀)).1
    refine ⟨insert ic₀ t₀, fun x hxA ↦ ?_⟩
    cases hx : Topology.WithScott.ofScott x with
    | a r =>
      have hxS₀ : x ∈ S₀ := ⟨hxA, Topology.WithScott.ofScott x, Or.inl (Or.inl ⟨r, hx.symm⟩),
        Topology.WithScott.toScott_ofScott x⟩
      obtain ⟨i, hit₀, hxi⟩ := mem_iUnion₂.mp (ht₀ hxS₀)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit₀, hxi⟩
    | b r =>
      have hxS₀ : x ∈ S₀ := ⟨hxA, Topology.WithScott.ofScott x, Or.inl (Or.inr ⟨r, hx.symm⟩),
        Topology.WithScott.toScott_ofScott x⟩
      obtain ⟨i, hit₀, hxi⟩ := mem_iUnion₂.mp (ht₀ hxS₀)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit₀, hxi⟩
    | c r =>
      by_cases hr : r < k₀
      · have hxS₀ : x ∈ S₀ := ⟨hxA, Topology.WithScott.ofScott x, Or.inr ⟨r, hr, hx.symm⟩,
          Topology.WithScott.toScott_ofScott x⟩
        obtain ⟨i, hit₀, hxi⟩ := mem_iUnion₂.mp (ht₀ hxS₀)
        exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit₀, hxi⟩
      · have hle_r : k₀ ≤ r := Nat.le_of_not_lt hr
        have hxr : x = Topology.WithScott.toScott (.c r) :=
          Topology.WithScott.ofScott.injective hx
        refine mem_iUnion₂.mpr ⟨ic₀, Finset.mem_insert_self _ _, hUic₀ ?_ hic₀⟩
        rw [hxr]
        exact KnijnenburgCohEpStage.c_le_c_iff.mpr hle_r
  · push Not at hc
    have hfin_set : ((range (KnijnenburgCohEpStage.a (n := n))) ∪
        (range (KnijnenburgCohEpStage.b (n := n)))).Finite :=
      (finite_range (KnijnenburgCohEpStage.a (n := n))).union
        (finite_range (KnijnenburgCohEpStage.b (n := n)))
    have hA_fin : A.Finite := by
      refine (hfin_set.image Topology.WithScott.toScott).subset fun x hxA ↦ ?_
      refine ⟨Topology.WithScott.ofScott x, ?_, Topology.WithScott.toScott_ofScott x⟩
      cases hx : Topology.WithScott.ofScott x with
      | a r => exact Or.inl ⟨r, rfl⟩
      | b r => exact Or.inr ⟨r, rfl⟩
      | c r =>
        have hxr : x = Topology.WithScott.toScott (.c r) :=
          Topology.WithScott.ofScott.injective hx
        exact False.elim (hc r (hxr ▸ hxA))
    exact hA_fin.isCompact.elim_finite_subcover U hU hcov

/-- Every stage `Topology.WithScott (KnijnenburgCohEpStage n)` is a Noetherian space. -/
theorem noetherianSpace_knijnenburgCohEpStage (n : ℕ) :
    NoetherianSpace (Topology.WithScott (KnijnenburgCohEpStage n)) :=
  (List.TFAE.out (noetherianSpace_seq_tfae (X := Topology.WithScott (KnijnenburgCohEpStage n)))
    1 3).mpr fun A ↦ isCompact_knijnenburgCohEpStage_set A

/-- Every stage `Topology.WithScott (KnijnenburgCohEpStage n)` is compact, coherent, and
Keimel--Lawson weakly Hausdorff. -/
theorem compact_coherent_weaklyHausdorff_knijnenburgCohEpStage (n : ℕ) :
    CompactSpace (Topology.WithScott (KnijnenburgCohEpStage n)) ∧
      IsCoherentSpace (Topology.WithScott (KnijnenburgCohEpStage n)) ∧
      WeaklyHausdorffSpace (Topology.WithScott (KnijnenburgCohEpStage n)) := by
  have : NoetherianSpace (Topology.WithScott (KnijnenburgCohEpStage n)) :=
    noetherianSpace_knijnenburgCohEpStage n
  exact ⟨⟨isCompact_knijnenburgCohEpStage_set univ⟩,
    IsCoherentSpace.of_noetherianSpace,
    WeaklyHausdorffSpace.of_alexandrovDiscrete⟩

/-! ### 3. Repaired EP-System $(X''_n, p_{mn}, e_{mn})_{m \le n}$ -/

private def knijnenburgCohEpStageBond {m n : ℕ} (_ : m ≤ n) :
    KnijnenburgCohEpStage n → KnijnenburgCohEpStage m
  | .a k => .a ⟨min k.1 m, Nat.lt_succ_of_le (min_le_right k.1 m)⟩
  | .b k => .b ⟨min k.1 m, Nat.lt_succ_of_le (min_le_right k.1 m)⟩
  | .c k => .c k

private def knijnenburgCohEpStageEmb {m n : ℕ} (h : m ≤ n) :
    KnijnenburgCohEpStage m → KnijnenburgCohEpStage n
  | .a k => .a ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.2) h)⟩
  | .b k => .b ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.2) h)⟩
  | .c k => .c k

/-- Bonding projection `knijnenburgCohEpProj h : WithScott (KnijnenburgCohEpStage n) →
WithScott (KnijnenburgCohEpStage m)` clamping $a_k, b_k$ at $m$ and fixing $c_k$. -/
def knijnenburgCohEpProj {m n : ℕ} (h : m ≤ n) :
    Topology.WithScott (KnijnenburgCohEpStage n) → Topology.WithScott (KnijnenburgCohEpStage m) :=
  fun x ↦ Topology.WithScott.toScott (knijnenburgCohEpStageBond h (Topology.WithScott.ofScott x))

/-- Section embedding `knijnenburgCohEpEmb h : WithScott (KnijnenburgCohEpStage m) →
WithScott (KnijnenburgCohEpStage n)` given by the stagewise inclusion. -/
def knijnenburgCohEpEmb {m n : ℕ} (h : m ≤ n) :
    Topology.WithScott (KnijnenburgCohEpStage m) → Topology.WithScott (KnijnenburgCohEpStage n) :=
  fun x ↦ Topology.WithScott.toScott (knijnenburgCohEpStageEmb h (Topology.WithScott.ofScott x))

@[simp] lemma knijnenburgCohEpProj_a {m n : ℕ} (h : m ≤ n) (k : Fin (n + 1)) :
    knijnenburgCohEpProj h (Topology.WithScott.toScott (.a k)) =
      Topology.WithScott.toScott (.a ⟨min k.1 m, Nat.lt_succ_of_le (min_le_right k.1 m)⟩) := by
  rfl

@[simp] lemma knijnenburgCohEpProj_b {m n : ℕ} (h : m ≤ n) (k : Fin (n + 1)) :
    knijnenburgCohEpProj h (Topology.WithScott.toScott (.b k)) =
      Topology.WithScott.toScott (.b ⟨min k.1 m, Nat.lt_succ_of_le (min_le_right k.1 m)⟩) := by
  rfl

@[simp] lemma knijnenburgCohEpProj_c {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    knijnenburgCohEpProj h (Topology.WithScott.toScott (.c k)) =
      Topology.WithScott.toScott (.c k) := by
  rfl

@[simp] lemma knijnenburgCohEpEmb_a {m n : ℕ} (h : m ≤ n) (k : Fin (m + 1)) :
    knijnenburgCohEpEmb h (Topology.WithScott.toScott (.a k)) =
      Topology.WithScott.toScott
        (.a ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.2) h)⟩) := by
  rfl

@[simp] lemma knijnenburgCohEpEmb_b {m n : ℕ} (h : m ≤ n) (k : Fin (m + 1)) :
    knijnenburgCohEpEmb h (Topology.WithScott.toScott (.b k)) =
      Topology.WithScott.toScott
        (.b ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.2) h)⟩) := by
  rfl

@[simp] lemma knijnenburgCohEpEmb_c {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    knijnenburgCohEpEmb h (Topology.WithScott.toScott (.c k)) =
      Topology.WithScott.toScott (.c k) := by
  rfl

private lemma monotone_knijnenburgCohEpStageBond {m n : ℕ} (h : m ≤ n) :
    Monotone (knijnenburgCohEpStageBond h) := by
  intro x y hxy
  cases x <;> cases y <;> simp only [knijnenburgCohEpStageBond,
    KnijnenburgCohEpStage.a_le_a_iff, KnijnenburgCohEpStage.b_le_b_iff,
    KnijnenburgCohEpStage.a_le_c_iff, KnijnenburgCohEpStage.b_le_c_iff,
    KnijnenburgCohEpStage.c_le_c_iff, KnijnenburgCohEpStage.not_a_le_b,
    KnijnenburgCohEpStage.not_b_le_a, KnijnenburgCohEpStage.not_c_le_a,
    KnijnenburgCohEpStage.not_c_le_b] at hxy ⊢
  · exact min_le_min_right m hxy
  · exact (min_le_left _ _).trans hxy
  · exact min_le_min_right m hxy
  · exact (min_le_left _ _).trans hxy
  · exact hxy

private lemma monotone_knijnenburgCohEpStageEmb {m n : ℕ} (h : m ≤ n) :
    Monotone (knijnenburgCohEpStageEmb h) := by
  intro x y hxy
  cases x <;> cases y <;> simp only [knijnenburgCohEpStageEmb,
    KnijnenburgCohEpStage.a_le_a_iff, KnijnenburgCohEpStage.b_le_b_iff,
    KnijnenburgCohEpStage.a_le_c_iff, KnijnenburgCohEpStage.b_le_c_iff,
    KnijnenburgCohEpStage.c_le_c_iff, KnijnenburgCohEpStage.not_a_le_b,
    KnijnenburgCohEpStage.not_b_le_a, KnijnenburgCohEpStage.not_c_le_a,
    KnijnenburgCohEpStage.not_c_le_b] at hxy ⊢ <;> exact hxy

private lemma continuous_cohEp_of_monotone {m n : ℕ}
    {f : KnijnenburgCohEpStage m → KnijnenburgCohEpStage n} (hf : Monotone f) :
    Continuous fun x : Topology.WithScott (KnijnenburgCohEpStage m) ↦
      Topology.WithScott.toScott (f (Topology.WithScott.ofScott x)) := by
  rw [continuous_def]
  intro U hUo
  have hUup := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (α := Topology.WithScott (KnijnenburgCohEpStage n)) (D := univ)).mp hUo).1
  exact isOpen_withScott_cohEp_of_isUpperSet fun _ _ hxy hx ↦ hUup (hf hxy) hx

/-- For every `m ≤ n`, `(knijnenburgCohEpEmb h, knijnenburgCohEpProj h)` is an ep-pair. -/
theorem isEpPair_knijnenburgCohEpStage {m n : ℕ} (h : m ≤ n) :
    IsEpPair (knijnenburgCohEpEmb h) (knijnenburgCohEpProj h) where
  continuous_emb := continuous_cohEp_of_monotone (monotone_knijnenburgCohEpStageEmb h)
  continuous_proj := continuous_cohEp_of_monotone (monotone_knijnenburgCohEpStageBond h)
  proj_comp_emb x := by
    apply Topology.WithScott.ofScott.injective
    cases hx : Topology.WithScott.ofScott x with
    | a k =>
      have hk : min k.1 m = k.1 := min_eq_left (Nat.lt_succ_iff.mp k.2)
      simp only [knijnenburgCohEpProj, knijnenburgCohEpEmb, knijnenburgCohEpStageBond,
        knijnenburgCohEpStageEmb, hx, Topology.WithScott.ofScott_toScott]
      exact congrArg KnijnenburgCohEpStage.a (Fin.ext hk)
    | b k =>
      have hk : min k.1 m = k.1 := min_eq_left (Nat.lt_succ_iff.mp k.2)
      simp only [knijnenburgCohEpProj, knijnenburgCohEpEmb, knijnenburgCohEpStageBond,
        knijnenburgCohEpStageEmb, hx, Topology.WithScott.ofScott_toScott]
      exact congrArg KnijnenburgCohEpStage.b (Fin.ext hk)
    | c k =>
      simp only [knijnenburgCohEpProj, knijnenburgCohEpEmb, knijnenburgCohEpStageBond,
        knijnenburgCohEpStageEmb, hx, Topology.WithScott.ofScott_toScott]
  specializes_emb_proj y := by
    rw [specializes_iff_forall_open]
    intro U hUo hyU
    have hUup := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (KnijnenburgCohEpStage n)) (D := univ)).mp hUo).1
    refine hUup ?_ hyU
    change knijnenburgCohEpStageEmb h (knijnenburgCohEpStageBond h (Topology.WithScott.ofScott y)) ≤
      Topology.WithScott.ofScott y
    cases hy : Topology.WithScott.ofScott y with
    | a k => exact KnijnenburgCohEpStage.a_le_a_iff.mpr (min_le_left _ _)
    | b k => exact KnijnenburgCohEpStage.b_le_b_iff.mpr (min_le_left _ _)
    | c k => exact KnijnenburgCohEpStage.c_le_c_iff.mpr le_rfl

lemma knijnenburgCohEpProj_id (m : ℕ) (x : Topology.WithScott (KnijnenburgCohEpStage m)) :
    knijnenburgCohEpProj le_rfl x = x := by
  apply Topology.WithScott.ofScott.injective
  cases hx : Topology.WithScott.ofScott x with
  | a k =>
    have hk : min k.1 m = k.1 := min_eq_left (Nat.lt_succ_iff.mp k.2)
    simp only [knijnenburgCohEpProj, knijnenburgCohEpStageBond, hx,
      Topology.WithScott.ofScott_toScott]
    exact congrArg KnijnenburgCohEpStage.a (Fin.ext hk)
  | b k =>
    have hk : min k.1 m = k.1 := min_eq_left (Nat.lt_succ_iff.mp k.2)
    simp only [knijnenburgCohEpProj, knijnenburgCohEpStageBond, hx,
      Topology.WithScott.ofScott_toScott]
    exact congrArg KnijnenburgCohEpStage.b (Fin.ext hk)
  | c k =>
    simp only [knijnenburgCohEpProj, knijnenburgCohEpStageBond, hx,
      Topology.WithScott.ofScott_toScott]

lemma knijnenburgCohEpProj_comp ⦃m n r : ℕ⦄ (h₁₂ : m ≤ n) (h₂₃ : n ≤ r)
    (x : Topology.WithScott (KnijnenburgCohEpStage r)) :
    knijnenburgCohEpProj (h₁₂.trans h₂₃) x =
      knijnenburgCohEpProj h₁₂ (knijnenburgCohEpProj h₂₃ x) := by
  apply Topology.WithScott.ofScott.injective
  cases hx : Topology.WithScott.ofScott x with
  | a k =>
    simp only [knijnenburgCohEpProj, knijnenburgCohEpStageBond, hx,
      Topology.WithScott.ofScott_toScott]
    exact congrArg KnijnenburgCohEpStage.a (Fin.ext (by dsimp; rw [min_assoc, min_eq_right h₁₂]))
  | b k =>
    simp only [knijnenburgCohEpProj, knijnenburgCohEpStageBond, hx,
      Topology.WithScott.ofScott_toScott]
    exact congrArg KnijnenburgCohEpStage.b (Fin.ext (by dsimp; rw [min_assoc, min_eq_right h₁₂]))
  | c k =>
    simp only [knijnenburgCohEpProj, knijnenburgCohEpStageBond, hx,
      Topology.WithScott.ofScott_toScott]

lemma continuous_knijnenburgCohEpProj ⦃m n : ℕ⦄ (h : m ≤ n) :
    Continuous (knijnenburgCohEpProj h) :=
  (isEpPair_knijnenburgCohEpStage h).continuous_proj

/-- Contravariant $\omega$-projective ep-diagram `ℕᵒᵖ ⥤ TopCat.{0}` of compact, coherent,
Keimel--Lawson weakly Hausdorff stages `Topology.WithScott (KnijnenburgCohEpStage n)`. -/
@[expose] def knijnenburgCohEpDiagram : ℕᵒᵖ ⥤ TopCat.{0} :=
  projectiveSystemFunctor (fun n ↦ Topology.WithScott (KnijnenburgCohEpStage n))
    (fun _ _ h ↦ knijnenburgCohEpProj h)
    knijnenburgCohEpProj_id knijnenburgCohEpProj_comp continuous_knijnenburgCohEpProj

/-- Identity law for `knijnenburgCohEpEmb`. -/
theorem knijnenburgCohEpEmb_id (m : ℕ) (x : Topology.WithScott (KnijnenburgCohEpStage m)) :
    knijnenburgCohEpEmb le_rfl x = x := by
  apply Topology.WithScott.ofScott.injective
  cases hx : Topology.WithScott.ofScott x <;>
    simp only [knijnenburgCohEpEmb, knijnenburgCohEpStageEmb, hx,
      Topology.WithScott.ofScott_toScott]

/-- Composition law for `knijnenburgCohEpEmb`. -/
theorem knijnenburgCohEpEmb_comp {m n r : ℕ} (hmn : m ≤ n) (hnr : n ≤ r)
    (x : Topology.WithScott (KnijnenburgCohEpStage m)) :
    knijnenburgCohEpEmb (hmn.trans hnr) x =
      knijnenburgCohEpEmb hnr (knijnenburgCohEpEmb hmn x) := by
  apply Topology.WithScott.ofScott.injective
  cases hx : Topology.WithScott.ofScott x <;>
    simp only [knijnenburgCohEpEmb, knijnenburgCohEpStageEmb, hx,
      Topology.WithScott.ofScott_toScott]

/-- `knijnenburgCohEpDiagram` is an ep-system (`IsEpSystem`). -/
theorem isEpSystem_knijnenburgCohEpDiagram : IsEpSystem knijnenburgCohEpDiagram :=
  ⟨fun _ _ h ↦ knijnenburgCohEpEmb h, knijnenburgCohEpEmb_id,
    fun _ _ _ hij hjk x ↦ knijnenburgCohEpEmb_comp hij hjk x,
    fun _ _ h ↦ isEpPair_knijnenburgCohEpStage h⟩

/-- Canonical limit cone over `knijnenburgCohEpDiagram` in `TopCat.{0}` with vertex
`Topology.DirectedInverseLimit (fun n ↦ Topology.WithScott (KnijnenburgCohEpStage n))
(fun _ _ h ↦ knijnenburgCohEpProj h)`. -/
@[expose] def knijnenburgCohEpCone : Cone knijnenburgCohEpDiagram :=
  projectiveSystemCone (fun n ↦ Topology.WithScott (KnijnenburgCohEpStage n))
    (fun _ _ h ↦ knijnenburgCohEpProj h)
    knijnenburgCohEpProj_id knijnenburgCohEpProj_comp continuous_knijnenburgCohEpProj

/-- `knijnenburgCohEpCone` is a limit cone in `TopCat.{0}`. -/
def isLimitKnijnenburgCohEpCone : IsLimit knijnenburgCohEpCone :=
  isLimitProjectiveSystemCone (fun n ↦ Topology.WithScott (KnijnenburgCohEpStage n))
    (fun _ _ h ↦ knijnenburgCohEpProj h)
    knijnenburgCohEpProj_id knijnenburgCohEpProj_comp continuous_knijnenburgCohEpProj

/-! ### 4. Failure of Weak Hausdorffness in the Projective Limit -/

private def knijnenburgCohEpATop : knijnenburgCohEpCone.pt :=
  ⟨fun n ↦ Topology.WithScott.toScott (.a ⟨n, Nat.lt_succ_self n⟩), fun _ _ h ↦ by
    simp only [knijnenburgCohEpProj_a]
    exact congrArg (fun x ↦ Topology.WithScott.toScott (KnijnenburgCohEpStage.a x))
      (Fin.ext (min_eq_right h))⟩

private def knijnenburgCohEpBTop : knijnenburgCohEpCone.pt :=
  ⟨fun n ↦ Topology.WithScott.toScott (.b ⟨n, Nat.lt_succ_self n⟩), fun _ _ h ↦ by
    simp only [knijnenburgCohEpProj_b]
    exact congrArg (fun x ↦ Topology.WithScott.toScott (KnijnenburgCohEpStage.b x))
      (Fin.ext (min_eq_right h))⟩

private def knijnenburgCohEpCSeq (k : ℕ) : knijnenburgCohEpCone.pt :=
  ⟨fun _ ↦ Topology.WithScott.toScott (.c k), fun _ _ _ ↦ rfl⟩

/-- The projective limit `knijnenburgCohEpCone.pt` of the repaired ep-system of compact, coherent,
Keimel--Lawson weakly Hausdorff stages fails to be Keimel--Lawson weakly Hausdorff. -/
theorem not_weaklyHausdorffSpace_knijnenburgCohEpLimit :
    ¬ WeaklyHausdorffSpace knijnenburgCohEpCone.pt := by
  intro hwH
  let aTop : knijnenburgCohEpCone.pt := knijnenburgCohEpATop
  let bTop : knijnenburgCohEpCone.pt := knijnenburgCohEpBTop
  have hsub : nhdsKer ({aTop} : Set knijnenburgCohEpCone.pt) ∩
      nhdsKer ({bTop} : Set knijnenburgCohEpCone.pt) ⊆ ∅ := by
    intro z ⟨hza, hzb⟩
    have hspec_a : z ⤳ aTop := mem_nhdsKer_singleton.mp hza
    have hspec_b : z ⤳ bTop := mem_nhdsKer_singleton.mp hzb
    have hle_a : ∀ n : ℕ, (KnijnenburgCohEpStage.a ⟨n, Nat.lt_succ_self n⟩) ≤
        Topology.WithScott.ofScott (z.1 n) := fun n ↦ by
      have h := specializes_iff_mem_closure.mp
        (hspec_a.map (Topology.DirectedInverseLimit.continuous_proj n))
      rwa [Topology.IsScott.closure_singleton] at h
    have hle_b : ∀ n : ℕ, (KnijnenburgCohEpStage.b ⟨n, Nat.lt_succ_self n⟩) ≤
        Topology.WithScott.ofScott (z.1 n) := fun n ↦ by
      have h := specializes_iff_mem_closure.mp
        (hspec_b.map (Topology.DirectedInverseLimit.continuous_proj n))
      rwa [Topology.IsScott.closure_singleton] at h
    have ha0 := hle_a 0
    have hb0 := hle_b 0
    cases hz0 : Topology.WithScott.ofScott (z.1 0) with
    | a r =>
      rw [hz0] at hb0
      exact KnijnenburgCohEpStage.not_b_le_a _ _ hb0
    | b r =>
      rw [hz0] at ha0
      exact KnijnenburgCohEpStage.not_a_le_b _ _ ha0
    | c k =>
      have hbond := congrArg Topology.WithScott.ofScott (z.bond (Nat.zero_le (k + 1)))
      rw [hz0] at hbond
      have hzk1 : Topology.WithScott.ofScott (z.1 (k + 1)) = .c k := by
        cases h : Topology.WithScott.ofScott (z.1 (k + 1)) with
        | a r =>
          have h' : knijnenburgCohEpStageBond (Nat.zero_le (k + 1)) (.a r) = .c k := by
            simpa [knijnenburgCohEpProj, h] using hbond
          cases h'
        | b r =>
          have h' : knijnenburgCohEpStageBond (Nat.zero_le (k + 1)) (.b r) = .c k := by
            simpa [knijnenburgCohEpProj, h] using hbond
          cases h'
        | c r =>
          have h' : knijnenburgCohEpStageBond (Nat.zero_le (k + 1)) (.c r) = .c k := by
            simpa [knijnenburgCohEpProj, h] using hbond
          cases h'
          rfl
      have hak1 := hle_a (k + 1)
      rw [hzk1, KnijnenburgCohEpStage.a_le_c_iff] at hak1
      exact Nat.not_succ_le_self k hak1
  obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ :=
    weaklyHausdorffSpace_iff_pointwise.mp hwH aTop bTop isOpen_empty hsub
  have hUeq := Topology.DirectedInverseLimit.iUnion_preimage_maxOpenBelow_eq
    (P := fun n ↦ Topology.WithScott (KnijnenburgCohEpStage n))
    (f := fun _ _ h ↦ knijnenburgCohEpProj h) continuous_knijnenburgCohEpProj hUo
  have hVeq := Topology.DirectedInverseLimit.iUnion_preimage_maxOpenBelow_eq
    (P := fun n ↦ Topology.WithScott (KnijnenburgCohEpStage n))
    (f := fun _ _ h ↦ knijnenburgCohEpProj h) continuous_knijnenburgCohEpProj hVo
  obtain ⟨m₁, hm₁⟩ := mem_iUnion.mp (hUeq.symm ▸ haU)
  obtain ⟨m₂, hm₂⟩ := mem_iUnion.mp (hVeq.symm ▸ hbV)
  let K : ℕ := max m₁ m₂
  have hU₁up := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (α := Topology.WithScott (KnijnenburgCohEpStage m₁)) (D := univ)).mp
      (Topology.DirectedInverseLimit.isOpen_maxOpenBelow U m₁)).1
  have hV₂up := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (α := Topology.WithScott (KnijnenburgCohEpStage m₂)) (D := univ)).mp
      (Topology.DirectedInverseLimit.isOpen_maxOpenBelow V m₂)).1
  have hcU : knijnenburgCohEpCSeq K ∈ U :=
    Topology.DirectedInverseLimit.preimage_maxOpenBelow_subset U m₁
      (hU₁up (KnijnenburgCohEpStage.a_le_c_iff.mpr (le_max_left m₁ m₂)) hm₁)
  have hcV : knijnenburgCohEpCSeq K ∈ V :=
    Topology.DirectedInverseLimit.preimage_maxOpenBelow_subset V m₂
      (hV₂up (KnijnenburgCohEpStage.b_le_c_iff.mpr (le_max_right m₁ m₂)) hm₂)
  exact hUV ⟨hcU, hcV⟩

end Papers.arxiv_2404_18614
