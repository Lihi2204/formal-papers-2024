module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfie Davies, Vishal Yadav, "Invertibility
   in the Misère Multiverse", arXiv:2410.06924v1, https://arxiv.org/abs/2410.06924, DOI:
   https://doi.org/10.37236/13504. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06924.Basic
public import Papers.arxiv_2410_06924.Invertibility
public import Papers.arxiv_2410_06924.Weak

/-!
# Source Discrepancy Witnesses for `arXiv:2410.06924`

This module formalizes, under standard Lean axioms, plain-carrier counterexamples and sharpness
witnesses for source discrepancies in Alfie Davies and Vishal Yadav, *"Invertibility in the Misère
Multiverse"* (`arXiv:2410.06924`, `paper.tex`):

1. **Unamended `prop:birth1` (lines 1043–1048)**: for the plain hereditary game monoid
   `errataNatMonoid = Set.range natGame` (and its finite subset `errataTwoElemSet = {0, one}`),
   the birthday-1 game `*` satisfies `IsLeftStrong errataNatMonoid (* + conj *)` yet
   `¬ MisereEquiv errataNatMonoid (* + conj *) 0` (witnessed on `one ∈ errataNatMonoid`). The
   repaired characterization (`prop_birth1`) is proved in `Papers.arxiv_2410_06924.Reduced`.
2. **Literal set-level weakening ends in Definition 5.7 (lines 1431–1441)**: under universal
   quantification over arbitrary sets `A` containing `X` (not required to be closed under `+`),
   no game `X` satisfies `IsLeftWeakening X` (`not_isLeftWeakening`), `IsRightWeakening X`
   (`not_isRightWeakening`), or `IsWeakening X` (`not_isWeakening`): for any plain `X` of formal
   birthday `b`, testing `A = {X}` against `mk {negNatGame (b + 1)} ∅ false false` refutes
   `IsLeftWeak {X}`. The inhabited monoid- and universe-level predicates
   (`IsMonoidLeftWeakening`, `IsUniverseWeakeningLeftEnd`) are developed in
   `Papers.arxiv_2410_06924.Weak`.
3. **Subgroup / nonemptiness guard in `prop:conj-subgroup` and `cor:left-end-invert`
   (lines 550–567, 1520–1525)**: on the monoid of games `monoidJ` (which contains `leftEndTwo` and
   has identity `minusOne + leftEndTwo ≡[monoidJ] 0`, hence `0 ∉ monoidJ`),
   `conjInvSet monoidJ = ∅`, so its image in `(MonoidQuot monoidJ)ˣ` is empty and cannot form a
   subgroup (or the trivial group `{1}`). Conversely, `errataSymmMonoid = {n • (1 + 1̄) | 1 ≤ n}`
   shows that `(conjInvSet A).Nonempty` is strictly more general than `0 ∈ A` as a hypothesis for
   `conjInvSubgroup`.

## Main declarations

- `Papers.arxiv_2410_06924.errata_prop_birth1_counterexample`,
  `Papers.arxiv_2410_06924.errata_prop_birth1_twoElem_counterexample`: plain-monoid and
  two-element counterexamples to unamended `prop:birth1`.
- `Papers.arxiv_2410_06924.not_isLeftWeakening`,
  `Papers.arxiv_2410_06924.not_isRightWeakening`,
  `Papers.arxiv_2410_06924.not_isWeakening`: emptiness of the literal set-level weakening
  predicates in Definition 5.7.
- `Papers.arxiv_2410_06924.conjInvSet_monoidJ_eq_empty`,
  `Papers.arxiv_2410_06924.errata_prop_conj_subgroup_counterexample`: counterexample on `monoidJ`
  when `conjInvSet A = ∅`.
- `Papers.arxiv_2410_06924.errataSymmMonoid`,
  `Papers.arxiv_2410_06924.errataSymmMonoid_conjInvSubgroup_witness`: monoid with `0 ∉ A` and
  `(conjInvSet A).Nonempty`.

## Source correspondence

- `prop:conj-subgroup` (`paper.tex`, lines 550–567) and `cor:left-end-invert`
  (`paper.tex`, lines 1520–1525): counterexample on `monoidJ` and sharpness witness
  `errataSymmMonoid`.
- `prop:birth1` (`paper.tex`, lines 1043–1053): counterexample to
  the unamended statement when $\mathcal{A}$ is not closed under conjugation.
- Definition 5.7 (`paper.tex`, lines 1431–1441): emptiness of
  set-level weakening ends (`not_isLeftWeakening`, `not_isRightWeakening`, `not_isWeakening`).
-/

public section

namespace Papers.arxiv_2410_06924

open SetTheory SetTheory.AugGame

/-! ### 1. Disjunctive Sum of Non-Negative Integer Games -/

private theorem natGame_add_aux (s : ℕ) :
    ∀ m n : ℕ, m + n = s → natGame m + natGame n = natGame s := by
  induction s with
  | zero =>
    intro m n hmn
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := ⟨by omega, by omega⟩
    simp
  | succ s ih =>
    intro m n hmn
    cases m with
    | zero =>
      obtain rfl : n = s + 1 := by omega
      simp
    | succ m' =>
      cases n with
      | zero =>
        obtain rfl : m' = s := by omega
        simp
      | succ n' =>
        have ih₁ : natGame m' + natGame (n' + 1) = natGame s := ih m' (n' + 1) (by omega)
        have ih₂ : natGame (m' + 1) + natGame n' = natGame s := ih (m' + 1) n' (by omega)
        rw [natGame_succ n'] at ih₁
        rw [natGame_succ m'] at ih₂
        apply AugGame.ext
        · simp [natGame_succ, leftOpts_add, ih₁, ih₂]
        · simp [natGame_succ, rightOpts_add]
        · simp [natGame_succ, hasLeftTomb_add]
        · simp [natGame_succ, hasRightTomb_add]

/-- Disjunctive sum of plain natural-number games agrees with addition on `ℕ`. -/
theorem natGame_add (m n : ℕ) : natGame m + natGame n = natGame (m + n) :=
  natGame_add_aux (m + n) m n rfl

/-! ### 2. The Plain Hereditary Monoid `errataNatMonoid` and Subset `errataTwoElemSet` -/

/-- The set `{0, 1, 2, ...}` of plain non-negative integer games. -/
noncomputable def errataNatMonoid : Set AugGame :=
  Set.range natGame

theorem mem_errataNatMonoid_iff {G : AugGame} :
    G ∈ errataNatMonoid ↔ ∃ n : ℕ, natGame n = G :=
  Iff.rfl

/-- The finite hereditary subset `{0, 1}` of plain games. -/
noncomputable def errataTwoElemSet : Set AugGame :=
  {0, one}

theorem mem_errataTwoElemSet_iff {G : AugGame} :
    G ∈ errataTwoElemSet ↔ G = 0 ∨ G = one :=
  Set.mem_insert_iff

theorem zero_mem_errataNatMonoid : (0 : AugGame) ∈ errataNatMonoid :=
  ⟨0, natGame_zero⟩

theorem one_mem_errataNatMonoid : one ∈ errataNatMonoid :=
  ⟨1, natGame_one⟩

theorem errataTwoElemSet_subset_errataNatMonoid : errataTwoElemSet ⊆ errataNatMonoid := by
  intro G hG
  rcases mem_errataTwoElemSet_iff.mp hG with rfl | rfl
  · exact zero_mem_errataNatMonoid
  · exact one_mem_errataNatMonoid

/-- Every game in `errataNatMonoid` is plain. -/
theorem errataNatMonoid_isPlain : ∀ X ∈ errataNatMonoid, X.IsPlain := by
  rintro _ ⟨n, rfl⟩
  exact natGame_isPlain n

/-- `errataNatMonoid` is hereditary (closed under Left and Right ordinary options). -/
theorem errataNatMonoid_hereditary : IsHereditarySet errataNatMonoid := by
  rintro _ ⟨n, rfl⟩ G' hG'
  cases n with
  | zero => simp at hG'
  | succ k =>
    simp only [natGame_succ, leftOpts_mk, rightOpts_mk, Finset.union_empty,
      Finset.mem_singleton] at hG'
    subst hG'
    exact ⟨k, rfl⟩

/-- `errataNatMonoid` is closed under disjunctive sum. -/
theorem errataNatMonoid_additive : IsAdditiveSet errataNatMonoid := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact ⟨m + n, (natGame_add m n).symm⟩

/-- `errataNatMonoid` is a monoid of plain games with identity `0`. -/
theorem errataNatMonoid_isGameMonoid : IsGameMonoid errataNatMonoid :=
  isGameMonoid_of_zero_mem (fun _ hX ↦ errataNatMonoid_isPlain _ hX)
    zero_mem_errataNatMonoid errataNatMonoid_additive

/-- `errataTwoElemSet` consists of plain games and is hereditary. -/
theorem errataTwoElemSet_hereditary :
    (∀ X ∈ errataTwoElemSet, X.IsPlain) ∧ IsHereditarySet errataTwoElemSet := by
  refine ⟨fun X hX ↦ errataNatMonoid_isPlain X (errataTwoElemSet_subset_errataNatMonoid hX), ?_⟩
  intro G hG G' hG'
  rcases mem_errataTwoElemSet_iff.mp hG with rfl | rfl
  · simp at hG'
  · simp only [leftOpts_one, rightOpts_one, Finset.union_empty, Finset.mem_singleton] at hG'
    exact mem_errataTwoElemSet_iff.mpr (Or.inl hG')

/-- `0` is the unique Left end-like game in `errataNatMonoid`. -/
theorem eq_zero_of_mem_errataNatMonoid_isLeftEndLike {X : AugGame}
    (hX : X ∈ errataNatMonoid) (hXL : X.IsLeftEndLike) : X = 0 := by
  rcases hX with ⟨n, rfl⟩
  cases n with
  | zero => exact natGame_zero
  | succ k =>
    rw [natGame_succ, isLeftEndLike_mk] at hXL
    rcases hXL with hEmpty | hTomb
    · exact absurd hEmpty (Finset.singleton_ne_empty _)
    · cases hTomb

/-! ### 3. Play Evaluation on `star` and Failure of Modulo-`A` Equivalence -/

private theorem star_isPlain_local : star.IsPlain := by
  rw [star_def, isPlain_mk_iff]
  simp

private theorem formalBirthday_star_local : star.formalBirthday = 1 := by
  rw [star_def, formalBirthday_mk]
  simp

private theorem not_winsRight_star_local : ¬ star.winsRight := by
  rw [winsRight_iff, star_def, isRightEndLike_mk, rightOpts_mk]
  rintro ((hEmpty | hTomb) | ⟨y, hy, hNotWin⟩)
  · exact Finset.singleton_ne_empty 0 hEmpty
  · cases hTomb
  · rw [Finset.mem_singleton] at hy
    subst hy
    exact hNotWin winsLeft_zero

private theorem winsLeft_star_add_star_local : (star + star).winsLeft := by
  rw [winsLeft_iff]
  refine Or.inr ⟨star, ?_, not_winsRight_star_local⟩
  rw [leftOpts_add]
  apply Finset.mem_union_left
  rw [Finset.mem_image]
  exact ⟨0, by simp, zero_add star⟩

/-- `star + conj star` is Left `errataNatMonoid`-strong. -/
theorem errataNatMonoid_isLeftStrong_star :
    IsLeftStrong errataNatMonoid (star + conj star) := by
  intro X hX hXL
  have hX0 : X = 0 := eq_zero_of_mem_errataNatMonoid_isLeftEndLike hX hXL
  subst hX0
  rw [conj_star, add_zero]
  exact winsLeft_star_add_star_local

/-- Right wins moving first on `one = {0 | ·}`. -/
theorem winsRight_one : one.winsRight := by
  rw [winsRight_iff, one_def, isRightEndLike_mk]
  exact Or.inl (Or.inl rfl)

private theorem winsLeft_star_add_one_local : (star + one).winsLeft := by
  rw [winsLeft_iff]
  refine Or.inr ⟨star, ?_, not_winsRight_star_local⟩
  rw [leftOpts_add]
  apply Finset.mem_union_right
  rw [Finset.mem_image]
  exact ⟨0, by simp, add_zero star⟩

/-- Right loses moving first on `star + conj star + one`. -/
theorem not_winsRight_star_add_conj_star_add_one :
    ¬ (star + conj star + one).winsRight := by
  rw [conj_star, winsRight_iff]
  rintro (hEnd | ⟨y, hy, hNotWin⟩)
  · rw [isRightEndLike_add, isRightEndLike_add, star_def, isRightEndLike_mk] at hEnd
    rcases hEnd.1.1 with hEmpty | hTomb
    · exact Finset.singleton_ne_empty 0 hEmpty
    · cases hTomb
  · rw [rightOpts_add, rightOpts_one, Finset.image_empty, Finset.union_empty,
      Finset.mem_image] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [rightOpts_add, rightOpts_star, Finset.mem_union, Finset.mem_image,
      Finset.mem_image] at hz
    have hzEq : z = star := by
      rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
      · rw [Finset.mem_singleton] at hw
        subst hw
        simp
    subst hzEq
    exact hNotWin winsLeft_star_add_one_local

/-- `star + conj star` is not Right `errataNatMonoid`-strong. -/
theorem not_isRightStrong_errataNatMonoid_star :
    ¬ IsRightStrong errataNatMonoid (star + conj star) := by
  intro hR
  have hOneEnd : one.IsRightEndLike := by
    rw [one_def, isRightEndLike_mk]
    exact Or.inl rfl
  exact not_winsRight_star_add_conj_star_add_one (hR one one_mem_errataNatMonoid hOneEnd)

/-- `star + conj star` is not equivalent to `0` modulo `errataTwoElemSet`. -/
theorem not_misereEquiv_errataTwoElemSet_star :
    ¬ MisereEquiv errataTwoElemSet (star + conj star) 0 := by
  intro hEq
  have hOneMem : one ∈ errataTwoElemSet := mem_errataTwoElemSet_iff.mpr (Or.inr rfl)
  have hLE : (star + conj star + one).outcome ≤ (0 + one).outcome := hEq.2 one hOneMem
  rw [zero_add, outcome_le_outcome_iff, outcomeR_le_outcomeR_iff] at hLE
  exact not_winsRight_star_add_conj_star_add_one (hLE.2 winsRight_one)

/-- `star + conj star` is not equivalent to `0` modulo `errataNatMonoid`. -/
theorem not_misereEquiv_errataNatMonoid_star :
    ¬ MisereEquiv errataNatMonoid (star + conj star) 0 := fun hEq ↦
  not_misereEquiv_errataTwoElemSet_star
    (misereEquiv_of_subset errataTwoElemSet_subset_errataNatMonoid hEq)

/-- Complete plain-monoid counterexample showing that for a non-conjugate-closed hereditary monoid
`A` of plain games (`errataNatMonoid`) and a plain game `G` of formal birthday `1` (`star`), Left
`A`-strength of `G + conj G` does not imply `G + conj G ≡[A] 0`. -/
theorem errata_prop_birth1_counterexample :
    (∀ X ∈ errataNatMonoid, X.IsPlain) ∧
    IsHereditarySet errataNatMonoid ∧
    IsGameMonoid errataNatMonoid ∧
    star.IsPlain ∧
    star.formalBirthday = 1 ∧
    IsLeftStrong errataNatMonoid (star + conj star) ∧
    ¬ IsRightStrong errataNatMonoid (star + conj star) ∧
    ¬ MisereEquiv errataNatMonoid (star + conj star) 0 :=
  ⟨errataNatMonoid_isPlain,
   errataNatMonoid_hereditary,
   errataNatMonoid_isGameMonoid,
   star_isPlain_local,
   formalBirthday_star_local,
   errataNatMonoid_isLeftStrong_star,
   not_isRightStrong_errataNatMonoid_star,
   not_misereEquiv_errataNatMonoid_star⟩

/-- Finite two-element plain hereditary counterexample on `errataTwoElemSet = {0, one}`. -/
theorem errata_prop_birth1_twoElem_counterexample :
    (∀ X ∈ errataTwoElemSet, X.IsPlain) ∧
    IsHereditarySet errataTwoElemSet ∧
    star.IsPlain ∧
    star.formalBirthday = 1 ∧
    IsLeftStrong errataTwoElemSet (star + conj star) ∧
    ¬ MisereEquiv errataTwoElemSet (star + conj star) 0 :=
  ⟨errataTwoElemSet_hereditary.1,
   errataTwoElemSet_hereditary.2,
   star_isPlain_local,
   formalBirthday_star_local,
   fun X hX hXL ↦ errataNatMonoid_isLeftStrong_star X
     (errataTwoElemSet_subset_errataNatMonoid hX) hXL,
   not_misereEquiv_errataTwoElemSet_star⟩

/-! ### 4. Emptiness of Set-Level Weakening Ends (Definition 5.7) -/

private theorem negNatGame_leftOpts_empty : ∀ k : ℕ, (negNatGame k).leftOpts = ∅
  | 0 => by rw [negNatGame_zero, leftOpts_zero]
  | k + 1 => by rw [negNatGame_succ, leftOpts_mk]

private theorem negNatGame_add_wins :
    ∀ (N k : ℕ) (Y : AugGame), k + Y.formalBirthday ≤ N → Y.IsPlain →
      (Y.formalBirthday ≤ k → (negNatGame k + Y).winsLeft) ∧
      (Y.formalBirthday + 1 ≤ k → ¬ (negNatGame k + Y).winsRight) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro k Y hN hYP
    refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
    · by_cases hYL : Y.leftOpts = ∅
      · refine winsLeft_iff.mpr (Or.inl (isLeftEndLike_add.mpr ⟨?_, ?_⟩))
        · rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inl (negNatGame_leftOpts_empty k)
        · rw [isLeftEndLike_iff_empty_or_tomb]; exact Or.inl hYL
      · obtain ⟨yL, hyL⟩ := Finset.nonempty_iff_ne_empty.mpr hYL
        have hltY := formalBirthday_lt_of_mem_left hyL
        have hyLP := (isPlain_iff.mp hYP).2.2.1 yL hyL
        have hNR : ¬ (negNatGame k + yL).winsRight :=
          (ih (k + yL.formalBirthday) (by omega) k yL (le_refl _) hyLP).2 (by omega)
        refine winsLeft_iff.mpr (Or.inr ⟨negNatGame k + yL, ?_, hNR⟩)
        rw [leftOpts_add]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyL)
    · cases k with
      | zero => omega
      | succ k' =>
        rw [winsRight_iff]; push Not
        refine ⟨?_, fun u hu ↦ ?_⟩
        · intro hREnd
          have hNegEnd := (isRightEndLike_add.mp hREnd).1
          rw [negNatGame_succ, isRightEndLike_mk] at hNegEnd
          rcases hNegEnd with h0 | ht
          · exact Finset.singleton_ne_empty (negNatGame k') h0
          · cases ht
        · rw [rightOpts_add, Finset.mem_union] at hu
          rcases hu with h1 | h2
          · rw [Finset.mem_image] at h1
            rcases h1 with ⟨z, hz, rfl⟩
            rw [negNatGame_succ, rightOpts_mk, Finset.mem_singleton] at hz
            subst hz
            exact (ih (k' + Y.formalBirthday) (by omega) k' Y (le_refl _) hYP).1 (by omega)
          · rw [Finset.mem_image] at h2
            rcases h2 with ⟨yR, hyR, rfl⟩
            have hltY := formalBirthday_lt_of_mem_right hyR
            have hyRP := (isPlain_iff.mp hYP).2.2.2 yR hyR
            exact (ih (k' + 1 + yR.formalBirthday) (by omega) (k' + 1) yR (le_refl _) hyRP).1
              (by omega)

/-- No game `X` satisfies the literal set-level predicate `IsLeftWeakening X` (quantifying over
all sets `A` containing `X`, not necessarily closed under addition): for any plain `X`, testing
`A = {X}` against `G = mk {negNatGame (X.formalBirthday + 1)} ∅ false false` shows `G` is Left
`{X}`-strong without being Left end-like. -/
theorem not_isLeftWeakening (X : AugGame) : ¬ IsLeftWeakening X := by
  intro hLW
  rcases isLeftWeakening_iff.mp hLW with ⟨hXP, -, hW⟩
  have hWeak : IsLeftWeak ({X} : Set AugGame) := hW {X} (Set.mem_singleton X)
  let G := mk {negNatGame (X.formalBirthday + 1)} ∅ false false
  have hNotEnd : ¬ G.IsLeftEndLike := by
    rw [isLeftEndLike_mk]
    rintro (h0 | ht)
    · exact Finset.singleton_ne_empty _ h0
    · cases ht
  have hStrong : IsLeftStrong ({X} : Set AugGame) G := by
    intro Z hZ _
    rw [Set.mem_singleton_iff.mp hZ]
    have hNR : ¬ (negNatGame (X.formalBirthday + 1) + X).winsRight :=
      (negNatGame_add_wins _ (X.formalBirthday + 1) X (le_refl _) hXP).2 (le_refl _)
    refine winsLeft_iff.mpr (Or.inr ⟨negNatGame (X.formalBirthday + 1) + X, ?_, hNR⟩)
    rw [leftOpts_add]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [G]))
  exact hNotEnd (isLeftWeak_iff.mp hWeak G hStrong)

/-- No game `X` satisfies the literal set-level predicate `IsRightWeakening X`. -/
theorem not_isRightWeakening (X : AugGame) : ¬ IsRightWeakening X := by
  intro hRW
  rcases isRightWeakening_iff.mp hRW with ⟨hXP, hXR, hW⟩
  refine not_isLeftWeakening (conj X)
    (isLeftWeakening_iff.mpr ⟨hXP.conj, isLeftEnd_conj.mpr hXR, fun A hXA ↦ ?_⟩)
  rw [isLeftWeak_iff]; intro G hS
  have hWR : IsRightWeak (conj '' A) := hW (conj '' A) ⟨conj X, hXA, conj_conj X⟩
  have hSR : IsRightStrong (conj '' A) (conj G) := by
    rintro _ ⟨Z, hZA, rfl⟩ hZR
    rw [← conj_add, winsRight_conj_iff]
    exact hS Z hZA (isRightEndLike_conj.mp hZR)
  exact isRightEndLike_conj.mp (isRightWeak_iff.mp hWR (conj G) hSR)

/-- No game `X` satisfies the literal set-level predicate `IsWeakening X`. -/
theorem not_isWeakening (X : AugGame) : ¬ IsWeakening X :=
  fun h ↦ not_isLeftWeakening X (isWeakening_iff.mp h).1

/-! ### 5. Subgroup Guard for `prop:conj-subgroup` and `cor:left-end-invert` -/

/-- In the monoid `monoidJ` (which contains `leftEndTwo` and lacks `0`), `conjInvSet monoidJ`
is empty. -/
theorem conjInvSet_monoidJ_eq_empty : conjInvSet monoidJ = ∅ := by
  ext G
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hG
  have h0 : G = 0 := (cor_left_end_invert isGameMonoid_monoidJ leftEndTwo_mem_monoidJ).2 G hG
  obtain ⟨n, m, hnm, hEq⟩ := mem_monoidJ_iff.mp (mem_conjInvSet_iff.mp hG).1
  rw [h0] at hEq
  have hne : (n • minusOne + m • leftEndTwo).rightOpts.Nonempty := by
    rcases n with _ | k
    · rcases m with _ | k
      · omega
      · have htwo : twoGame ∈ leftEndTwo.rightOpts := by
          rw [rightOpts_leftEndTwo]; exact Finset.mem_singleton_self _
        rw [zero_nsmul, zero_add, succ_nsmul, rightOpts_add]
        exact ⟨k • leftEndTwo + twoGame,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ htwo)⟩
    · have h0m : (0 : AugGame) ∈ minusOne.rightOpts := by
        rw [rightOpts_minusOne]; exact Finset.mem_singleton_self _
      rw [succ_nsmul, rightOpts_add, rightOpts_add]
      exact ⟨(k • minusOne + 0) + m • leftEndTwo,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h0m)))⟩
  rw [← hEq, rightOpts_zero] at hne
  exact Finset.notMem_empty _ hne.choose_spec

/-- Counterexample to unamended `prop:conj-subgroup` and the second sentence of
`cor:left-end-invert`: `monoidJ` is a game monoid containing `leftEndTwo`, yet `conjInvSet
monoidJ` is empty so its image in `(MonoidQuot monoidJ)ˣ` cannot form a subgroup. -/
theorem errata_prop_conj_subgroup_counterexample :
    IsGameMonoid monoidJ ∧
    leftEndTwo ∈ monoidJ ∧
    conjInvSet monoidJ = ∅ ∧
    ¬ ∃ H : @Subgroup (@Units (MonoidQuot monoidJ)
          (commMonoidMonoidQuot isGameMonoid_monoidJ).toMonoid)
        (@Units.instGroup (MonoidQuot monoidJ)
          (commMonoidMonoidQuot isGameMonoid_monoidJ).toMonoid),
        (H : Set (@Units (MonoidQuot monoidJ)
          (commMonoidMonoidQuot isGameMonoid_monoidJ).toMonoid)) =
          {u | ∃ G, ∃ hG : G ∈ conjInvSet monoidJ,
            u = toConjUnit isGameMonoid_monoidJ G hG} :=
  ⟨isGameMonoid_monoidJ, leftEndTwo_mem_monoidJ, conjInvSet_monoidJ_eq_empty,
    not_exists_subgroup_conjInvSet_of_empty isGameMonoid_monoidJ conjInvSet_monoidJ_eq_empty⟩

/-- The positive-multiples monoid `{n • (1 + 1̄) | 1 ≤ n}`: a game monoid not containing `0`
whose conjugate-invertible set `conjInvSet errataSymmMonoid` is nevertheless nonempty (in fact,
equal to `errataSymmMonoid`), showing `(conjInvSet A).Nonempty` is strictly more general than
`0 ∈ A` for `conjInvSubgroup`. -/
def errataSymmMonoid : Set AugGame :=
  {G | ∃ n : ℕ, 1 ≤ n ∧ G = n • (one + minusOne)}

theorem mem_errataSymmMonoid_iff {G : AugGame} :
    G ∈ errataSymmMonoid ↔ ∃ n : ℕ, 1 ≤ n ∧ G = n • (one + minusOne) :=
  Iff.rfl

private theorem nsmul_one_add_minusOne_eq (n : ℕ) :
    n • (one + minusOne) = n • one + n • minusOne := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, succ_nsmul, ih]
    ac_rfl

private theorem isPlain_one_add_minusOne : (one + minusOne).IsPlain := by
  have h1 : one.IsPlain := by rw [one_def, isPlain_mk_iff]; simp
  exact h1.add (conj_one ▸ h1.conj)

/-- `0 ∉ errataSymmMonoid` (every element has a nonempty Left option set). -/
theorem zero_not_mem_errataSymmMonoid : (0 : AugGame) ∉ errataSymmMonoid := by
  rintro ⟨n, hn, hEq⟩
  rcases n with _ | k
  · omega
  · have h0o : (0 : AugGame) ∈ one.leftOpts := by
      rw [leftOpts_one]; exact Finset.mem_singleton_self _
    have h0om : (0 : AugGame) + minusOne ∈ (one + minusOne).leftOpts := by
      rw [leftOpts_add]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h0o)
    have hmem : k • (one + minusOne) + (0 + minusOne) ∈
        ((k + 1) • (one + minusOne)).leftOpts := by
      rw [succ_nsmul, leftOpts_add]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h0om)
    rw [← hEq, leftOpts_zero] at hmem
    exact Finset.notMem_empty _ hmem

theorem errataSymmMonoid_subset_intMonoid : errataSymmMonoid ⊆ intMonoid := by
  rintro _ ⟨n, _, rfl⟩
  exact mem_intMonoid_iff.mpr ⟨n, n, nsmul_one_add_minusOne_eq n⟩

theorem misereEquiv_errataSymmMonoid_zero (n : ℕ) :
    MisereEquiv errataSymmMonoid (n • (one + minusOne)) 0 := by
  refine misereEquiv_of_subset errataSymmMonoid_subset_intMonoid ?_
  rw [nsmul_one_add_minusOne_eq, show (0 : AugGame) = (0 : ℕ) • one + (0 : ℕ) • minusOne by
    simp, intMonoid_equiv_iff]
  omega

/-- `errataSymmMonoid` is a game monoid with identity `one + minusOne`. -/
theorem isGameMonoid_errataSymmMonoid : IsGameMonoid errataSymmMonoid := by
  have hPlainN : ∀ m : ℕ, (m • (one + minusOne)).IsPlain := by
    intro m
    induction m with
    | zero => exact isPlain_zero
    | succ k ih => exact succ_nsmul (one + minusOne) k ▸ ih.add isPlain_one_add_minusOne
  refine isGameMonoid_def.mpr ⟨?_, ?_, one + minusOne, ⟨1, le_refl 1, (one_nsmul _).symm⟩, ?_⟩
  · rintro _ ⟨n, _, rfl⟩; exact hPlainN n
  · rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
    exact ⟨n + m, by omega, (add_nsmul (one + minusOne) n m).symm⟩
  · exact one_nsmul (one + minusOne) ▸ misereEquiv_errataSymmMonoid_zero 1

theorem conjInvSet_errataSymmMonoid_eq :
    conjInvSet errataSymmMonoid = errataSymmMonoid := by
  ext G
  rw [mem_conjInvSet_iff]
  refine ⟨fun h ↦ h.1, fun hG ↦ ⟨hG, ?_⟩⟩
  obtain ⟨n, hn, rfl⟩ := hG
  have hc : ∀ m : ℕ, conj (m • (one + minusOne)) = m • (one + minusOne) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, conj_add, ih, conj_add, conj_one, conj_minusOne, add_comm minusOne one]
  rw [isConjInvertible_iff, hc n]
  refine ⟨⟨n, hn, rfl⟩, ?_⟩
  rw [← two_nsmul, ← mul_nsmul]
  exact misereEquiv_errataSymmMonoid_zero (n * 2)

/-- Witness showing `(conjInvSet A).Nonempty` is strictly weaker than `0 ∈ A` for
`conjInvSubgroup`: `errataSymmMonoid` is a game monoid with `0 ∉ errataSymmMonoid`, yet
`(conjInvSet errataSymmMonoid).Nonempty` and `conjInvSubgroup` forms the trivial subgroup `{1}`.
-/
theorem errataSymmMonoid_conjInvSubgroup_witness :
    IsGameMonoid errataSymmMonoid ∧
    (0 : AugGame) ∉ errataSymmMonoid ∧
    ∃ hNe : (conjInvSet errataSymmMonoid).Nonempty,
      ∀ u : @Units (MonoidQuot errataSymmMonoid)
          (commMonoidMonoidQuot isGameMonoid_errataSymmMonoid).toMonoid,
        u ∈ conjInvSubgroup isGameMonoid_errataSymmMonoid hNe ↔
          @Eq (@Units (MonoidQuot errataSymmMonoid)
            (commMonoidMonoidQuot isGameMonoid_errataSymmMonoid).toMonoid) u 1 := by
  have hNe : (conjInvSet errataSymmMonoid).Nonempty := by
    rw [conjInvSet_errataSymmMonoid_eq]
    exact ⟨one + minusOne, 1, le_refl 1, (one_nsmul _).symm⟩
  refine ⟨isGameMonoid_errataSymmMonoid, zero_not_mem_errataSymmMonoid, hNe, fun u ↦ ?_⟩
  let _ : CommMonoid (MonoidQuot errataSymmMonoid) :=
    commMonoidMonoidQuot isGameMonoid_errataSymmMonoid
  refine ⟨fun hu ↦ ?_, by rintro rfl; exact (conjInvSubgroup _ hNe).one_mem⟩
  obtain ⟨G, hG, rfl⟩ := ((prop_conj_subgroup isGameMonoid_errataSymmMonoid).2.2.2 hNe u).mp hu
  obtain ⟨n, hn, rfl⟩ := (mem_conjInvSet_iff.mp hG).1
  refine Units.ext ?_
  rw [Units.val_one, val_toConjUnit]
  exact (toMonoidQuot_eq_one_iff isGameMonoid_errataSymmMonoid ⟨n, hn, rfl⟩).mpr
    (misereEquiv_errataSymmMonoid_zero n)

end Papers.arxiv_2410_06924
