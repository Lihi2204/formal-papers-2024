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
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Weak Universes, Weakening Ends, and the Group Monoid $\mathcal{J}$ (`arXiv:2410.06924`, §5)

Formalization of Section 5 (*Weak universes*) of Alfie Davies and Vishal Yadav, *"Invertibility
in the Misère Multiverse"* (`arXiv:2410.06924`), under standard Lean axioms (`def:weak`,
`prop:weak-agree`, `prop:weak-implies-red`, `cor:weak-implies-red`, `prob:reduced-weak`,
`prob:weak-weakening`, `thm:weakening-game`, `cor:universe-weak`, `cor:left-end-invert`,
`minWeakUniverse`, `weakUniverseFamily`, and `monoidJ`).
-/

public section

namespace Papers.arxiv_2410_06924

open SetTheory SetTheory.AugGame

/-! ### Private Structural and Play Helpers -/

private theorem isLeftEnd_iff_leftOpts {G : AugGame} : G.IsLeftEnd ↔ G.leftOpts = ∅ :=
  by rw [← mk_eta G, isLeftEnd_mk, leftOpts_mk]
private theorem isRightEnd_iff_rightOpts {G : AugGame} : G.IsRightEnd ↔ G.rightOpts = ∅ :=
  by rw [← mk_eta G, isRightEnd_mk, rightOpts_mk]
private theorem isLeftEnd_of_plain_endLike {G : AugGame} (hP : G.IsPlain) (hE : G.IsLeftEndLike) :
    G.IsLeftEnd := isLeftEnd_iff_leftOpts.mpr <|
  ((isLeftEndLike_iff_empty_or_tomb G).mp hE).resolve_right (by simp [(isPlain_iff.mp hP).1])
private theorem isRightEnd_of_plain_endLike {G : AugGame} (hP : G.IsPlain)
    (hE : G.IsRightEndLike) : G.IsRightEnd := isRightEnd_iff_rightOpts.mpr <|
  ((isRightEndLike_iff_empty_or_tomb G).mp hE).resolve_right (by simp [(isPlain_iff.mp hP).2.1])
private theorem not_isLeftEndLike_of_mem {G x : AugGame} (hP : G.IsPlain) (hx : x ∈ G.leftOpts) :
    ¬ G.IsLeftEndLike := fun hE ↦
  by simp [isLeftEnd_iff_leftOpts.mp (isLeftEnd_of_plain_endLike hP hE)] at hx
private theorem not_isRightEndLike_of_mem {G y : AugGame} (hP : G.IsPlain)
    (hy : y ∈ G.rightOpts) : ¬ G.IsRightEndLike := fun hE ↦
  by simp [isRightEnd_iff_rightOpts.mp (isRightEnd_of_plain_endLike hP hE)] at hy
private theorem eq_zero_of_plain_ends {G : AugGame} (hP : G.IsPlain) (hL : G.IsLeftEnd)
    (hR : G.IsRightEnd) : G = 0 := let ⟨htL, htR, _, _⟩ := isPlain_iff.mp hP
  AugGame.ext (isLeftEnd_iff_leftOpts.mp hL |>.trans leftOpts_zero.symm)
    (isRightEnd_iff_rightOpts.mp hR |>.trans rightOpts_zero.symm)
    (htL.trans hasLeftTomb_zero.symm) (htR.trans hasRightTomb_zero.symm)
private theorem outcome_eq_L_or_N {G : AugGame} :
    (G.outcome = MisereOutcome.L ↔ G.winsLeft ∧ ¬ G.winsRight) ∧
      (G.outcome = MisereOutcome.N ↔ G.winsLeft ∧ G.winsRight) := by
  have h : (MisereOutcome.N ≤ G.outcome ↔ G.winsLeft) ∧
      (G.outcome ≤ MisereOutcome.N ↔ G.winsRight) := by
    refine ⟨?_, ?_⟩ <;> (rw [← outcome_zero, outcome_le_outcome_iff, outcomeL_le_outcomeL_iff,
      outcomeR_le_outcomeR_iff]; first
      | exact ⟨fun h ↦ h.1 winsLeft_zero, fun h ↦ ⟨fun _ ↦ h, fun _ ↦ winsRight_zero⟩⟩
      | exact ⟨fun h ↦ h.2 winsRight_zero, fun h ↦ ⟨fun _ ↦ winsLeft_zero, fun _ ↦ h⟩⟩)
  rw [← h.1, ← h.2]; refine ⟨?_, ?_⟩ <;> cases G.outcome <;> decide
private theorem nsmul_mem_of_pos {A : Set AugGame} (hAdd : IsAdditiveSet A) {X : AugGame}
    (hX : X ∈ A) : ∀ {k : ℕ}, 1 ≤ k → k • X ∈ A
  | 0, hk => by omega | 1, _ => by rwa [one_nsmul]
  | k + 2, _ => by rw [succ_nsmul]; exact hAdd _ (nsmul_mem_of_pos hAdd hX (by omega)) X hX
private theorem isPlain_nsmul {X : AugGame} (hX : X.IsPlain) : ∀ k : ℕ, (k • X).IsPlain
  | 0 => zero_nsmul X ▸ isPlain_zero | k + 1 => succ_nsmul X k ▸ (isPlain_nsmul hX k).add hX
private theorem opts_nsmul_empty {X : AugGame} :
    (X.IsLeftEnd → ∀ k : ℕ, (k • X).leftOpts = ∅) ∧
      (X.IsRightEnd → ∀ k : ℕ, (k • X).rightOpts = ∅) :=
  ⟨fun h k ↦ by induction k <;> simp [succ_nsmul, leftOpts_add, isLeftEnd_iff_leftOpts.mp h, *],
   fun h k ↦ by induction k <;> simp [succ_nsmul, rightOpts_add,
     isRightEnd_iff_rightOpts.mp h, *]⟩
private theorem rightOpts_natGame : ∀ n : ℕ, (natGame n).rightOpts = ∅
  | 0 => rightOpts_zero | _ + 1 => rightOpts_mk _ _ _ _
private theorem mem_leftOpts_add_left {G H x : AugGame} (hx : x ∈ G.leftOpts) :
    x + H ∈ (G + H).leftOpts := leftOpts_add G H ▸ Finset.mem_union_left _
  (Finset.mem_image_of_mem _ hx)
private theorem mem_leftOpts_add_right {G H x : AugGame} (hx : x ∈ H.leftOpts) :
    G + x ∈ (G + H).leftOpts := leftOpts_add G H ▸ Finset.mem_union_right _
  (Finset.mem_image_of_mem _ hx)
private theorem mem_rightOpts_add_left {G H y : AugGame} (hy : y ∈ G.rightOpts) :
    y + H ∈ (G + H).rightOpts := rightOpts_add G H ▸ Finset.mem_union_left _
  (Finset.mem_image_of_mem _ hy)
private theorem mem_rightOpts_add_right {G H y : AugGame} (hy : y ∈ H.rightOpts) :
    G + y ∈ (G + H).rightOpts := rightOpts_add G H ▸ Finset.mem_union_right _
  (Finset.mem_image_of_mem _ hy)
private noncomputable def natSum : List ℕ → AugGame | [] => 0 | a :: l => natGame a + natSum l
private def natWeight : List ℕ → ℕ | [] => 0 | a :: l => a + natWeight l
private theorem rightOpts_natSum : ∀ l : List ℕ, (natSum l).rightOpts = ∅
  | [] => rightOpts_zero
  | _ :: l => by simp [natSum, rightOpts_add, rightOpts_natGame, rightOpts_natSum l]
private theorem not_isLeftEndLike_natSum_of_pos :
    ∀ {l : List ℕ}, 1 ≤ natWeight l → ¬ (natSum l).IsLeftEndLike
  | [], h => by simp [natWeight] at h
  | 0 :: l, h => fun hE ↦
    not_isLeftEndLike_natSum_of_pos (by simp [natWeight] at h; omega) (isLeftEndLike_add.mp hE).2
  | (_ + 1) :: _, _ => fun hE ↦ by
    have ha := (isLeftEndLike_add.mp hE).1; rw [natGame_succ, isLeftEndLike_mk] at ha; simp at ha
private theorem mem_leftOpts_natSum : ∀ {l : List ℕ} {z : AugGame}, z ∈ (natSum l).leftOpts →
    ∃ l' : List ℕ, z = natSum l' ∧ natWeight l' + 1 = natWeight l
  | [], _, hz => by simp [natSum] at hz
  | a :: l, _, hz => by
    rw [natSum, leftOpts_add, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · cases a with | zero => simp at hx | succ a' =>
      rw [natGame_succ, leftOpts_mk, Finset.mem_singleton] at hx
      exact ⟨a' :: l, hx ▸ rfl, by simp [natWeight]; omega⟩
    · obtain ⟨l', rfl, _⟩ := mem_leftOpts_natSum hy
      exact ⟨a :: l', rfl, by simp [natWeight]; omega⟩
private theorem natSum_eq_zero_of_weight_zero : ∀ {l : List ℕ}, natWeight l = 0 → natSum l = 0
  | [], _ => rfl | a :: l, h => by
    have h' : a = 0 ∧ natWeight l = 0 := Nat.add_eq_zero_iff.mp h
    rw [natSum, h'.1, natGame_zero, zero_add, natSum_eq_zero_of_weight_zero h'.2]
private theorem not_winsLeft_add_nsmul_add_natSum {X : AugGame} (hXEnd : X.IsLeftEnd) {m : ℕ}
    (hm : 2 ≤ m) (hOpt : natGame m ∈ X.rightOpts) : ∀ (n : ℕ) (H : AugGame) (k : ℕ) (l : List ℕ),
      H.formalBirthday + natWeight l + (m + 1) * k ≤ n → 1 ≤ natWeight l →
      H.formalBirthday + 1 ≤ natWeight l + k → ¬ (H + k • X + natSum l).winsLeft := by
  intro n; induction n with | zero => intro _ _ _ _ hpos; omega | succ n ih =>
    intro H k l hbound hpos hpot; rw [winsLeft_iff]; push Not
    refine ⟨fun hEnd ↦ not_isLeftEndLike_natSum_of_pos hpos (isLeftEndLike_add.mp hEnd).2, ?_⟩
    have hstep (A : AugGame) (l' : List ℕ) (k' : ℕ)
        (hb1 : A.formalBirthday + natWeight l' + (m + 1) * k' ≤ n)
        (hp1 : 1 ≤ natWeight l' ∨ 1 ≤ k') (hpt1 : A.formalBirthday ≤ natWeight l' + k') :
        (A + k' • X + natSum l').winsRight := by
      cases k' with
      | zero =>
        by_cases hAR : A.IsRightEndLike
        · rw [winsRight_iff, zero_nsmul, add_zero, isRightEndLike_add]
          exact .inl ⟨hAR, (isRightEnd_iff_rightOpts.mpr (rightOpts_natSum l')).isRightEndLike⟩
        · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
            hAR ((isRightEndLike_iff_empty_or_tomb _).mpr <| .inl h0)
          have := formalBirthday_lt_of_mem_right hy
          exact winsRight_iff.mpr (.inr ⟨_, mem_rightOpts_add_left (mem_rightOpts_add_left hy),
            ih y 0 l' (by omega) (hp1.resolve_right (by omega)) (by omega)⟩)
      | succ j =>
        rw [Nat.mul_succ] at hb1; rw [winsRight_iff]
        have heq : A + (j • X + natGame m) + natSum l' = A + j • X + natSum (m :: l') := by
          change _ = A + j • X + (natGame m + natSum l'); ac_rfl
        exact .inr ⟨_, heq ▸ mem_rightOpts_add_left (mem_rightOpts_add_right
          ((succ_nsmul X j).symm ▸ mem_rightOpts_add_right hOpt)), ih A j (m :: l')
          (by simp [natWeight]; omega) (by simp [natWeight]; omega) (by simp [natWeight]; omega)⟩
    intro z hz; rw [leftOpts_add, leftOpts_add, opts_nsmul_empty.1 hXEnd k] at hz
    simp only [Finset.image_empty, Finset.union_empty, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with ⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨z', hz', rfl⟩
    · have := formalBirthday_lt_of_mem_left hx
      exact hstep x l k (by omega) (.inl hpos) (by omega)
    · obtain ⟨l', rfl, _⟩ := mem_leftOpts_natSum hz'; by_cases h0 : natWeight l' = 0 ∧ k = 0
      · rw [h0.2, zero_nsmul, natSum_eq_zero_of_weight_zero h0.1, add_zero, add_zero]
        exact winsRight_iff.mpr (.inl ((isRightEndLike_iff_empty_or_tomb _).mpr <| .inl
          (Finset.eq_empty_iff_forall_notMem.mpr fun _ hy ↦
            by have := formalBirthday_lt_of_mem_right hy; omega)))
      · exact hstep H l' k (by omega) (by omega) (by omega)

/-! ### 1. Weak Sets and Weak Universes -/

/-- A set of games `A` is *Left weak* (`def:weak`) if an augmented form `G` is Left `A`-strong if
and only if `G` is Left end-like. -/
def IsLeftWeak (A : Set AugGame) : Prop := ∀ G : AugGame, IsLeftStrong A G ↔ G.IsLeftEndLike
theorem isLeftWeak_def {A : Set AugGame} :
    IsLeftWeak A ↔ ∀ G : AugGame, IsLeftStrong A G ↔ G.IsLeftEndLike := Iff.rfl
/-- `A` is Left weak iff every Left `A`-strong form is Left end-like. -/
theorem isLeftWeak_iff {A : Set AugGame} :
    IsLeftWeak A ↔ ∀ G, IsLeftStrong A G → G.IsLeftEndLike :=
  ⟨fun h G hS ↦ (h G).mp hS, fun h G ↦ ⟨h G, fun hE ↦ isLeftStrong_of_isLeftEndLike hE⟩⟩
/-- A set of games `A` is *Right weak* (`def:weak`) if an augmented form `G` is Right `A`-strong
if and only if `G` is Right end-like. -/
def IsRightWeak (A : Set AugGame) : Prop := ∀ G : AugGame, IsRightStrong A G ↔ G.IsRightEndLike
theorem isRightWeak_def {A : Set AugGame} :
    IsRightWeak A ↔ ∀ G : AugGame, IsRightStrong A G ↔ G.IsRightEndLike := Iff.rfl
/-- `A` is Right weak iff every Right `A`-strong form is Right end-like. -/
theorem isRightWeak_iff {A : Set AugGame} :
    IsRightWeak A ↔ ∀ G, IsRightStrong A G → G.IsRightEndLike :=
  ⟨fun h G hS ↦ (h G).mp hS, fun h G ↦ ⟨h G, fun hE ↦ isRightStrong_of_isRightEndLike hE⟩⟩
/-- A set of games `A` is *weak* (`def:weak`) if it is both Left weak and Right weak. -/
def IsWeak (A : Set AugGame) : Prop := IsLeftWeak A ∧ IsRightWeak A
@[simp] theorem isWeak_iff {A : Set AugGame} : IsWeak A ↔ IsLeftWeak A ∧ IsRightWeak A := Iff.rfl
/-- A conjugate-closed set of games is Left weak if and only if it is Right weak. -/
theorem isLeftWeak_iff_isRightWeak_of_conjClosed {A : Set AugGame} (hConj : IsConjClosedSet A) :
    IsLeftWeak A ↔ IsRightWeak A := by
  rw [isLeftWeak_iff, isRightWeak_iff]
  exact ⟨fun hL G hR ↦ isLeftEndLike_conj.mp (hL (conj G) ((isLeftStrong_conj_iff hConj).mpr hR)),
    fun hR G hL ↦ isRightEndLike_conj.mp (hR (conj G) ((isRightStrong_conj_iff hConj).mpr hL))⟩
/-- For a conjugate-closed set of games `A`, `IsWeak A` is equivalent to `IsLeftWeak A`. -/
theorem isWeak_iff_isLeftWeak_of_conjClosed {A : Set AugGame} (hConj : IsConjClosedSet A) :
    IsWeak A ↔ IsLeftWeak A := by
  rw [isWeak_iff, ← isLeftWeak_iff_isRightWeak_of_conjClosed hConj, and_self]
/-- **Proposition**: the full misère universe $\mathcal{M}$ (`MisereUniverse.full`) is weak. -/
theorem prop_full_isWeak : IsWeak (MisereUniverse.full : Set AugGame) := by
  rw [isWeak_iff_isLeftWeak_of_conjClosed MisereUniverse.full.conjClosed, isLeftWeak_iff]
  intro G hStrong; by_contra hNotEnd
  have hWinL := hStrong (mk ∅ {natGame G.formalBirthday} false false)
    (MisereUniverse.mem_full_iff.mpr <| isPlain_mk_iff.mpr
      ⟨rfl, rfl, by simp, fun _ hy ↦ (Finset.mem_singleton.mp hy) ▸ natGame_isPlain _⟩)
    (by rw [isLeftEndLike_mk]; exact .inl rfl)
  rw [winsLeft_iff] at hWinL; rcases hWinL with hEnd | ⟨z, hz, hNotWinR⟩
  · exact hNotEnd (isLeftEndLike_add.mp hEnd).1
  · rw [leftOpts_add, leftOpts_mk] at hz; simp only [Finset.image_empty, Finset.union_empty,
      Finset.mem_image] at hz; obtain ⟨x, hx, rfl⟩ := hz; apply hNotWinR; rw [winsRight_iff]
    refine .inr ⟨_, mem_rightOpts_add_right
      (by rw [rightOpts_mk]; exact Finset.mem_singleton_self _), ?_⟩
    have := formalBirthday_lt_of_mem_left hx
    have hnot := not_winsLeft_add_nsmul_add_natSum leftEndTwo_isLeftEnd (le_refl 2)
      (by rw [rightOpts_leftEndTwo]; exact Finset.mem_singleton_self _)
      (x.formalBirthday + G.formalBirthday) x 0 [G.formalBirthday]
      (by simp [natWeight]) (by simp [natWeight]; omega) (by simp [natWeight]; omega)
    rwa [zero_nsmul, add_zero, natSum, natSum, add_zero] at hnot
/-- **Proposition (`prop:weak-agree`)**: any two weak universes `U` and `W` induce the exact same
comparison preorder `≥` on all augmented forms. -/
theorem prop_weak_agree {U W : MisereUniverse} (hU : IsWeak (U : Set AugGame))
    (hW : IsWeak (W : Set AugGame)) (G H : AugGame) : MisereLE U G H ↔ MisereLE W G H := by
  suffices ∀ n : ℕ, ∀ A B : AugGame, A.formalBirthday + B.formalBirthday < n →
      (MisereLE U A B ↔ MisereLE W A B) from
    this (G.formalBirthday + H.formalBirthday + 1) G H (Nat.lt_succ_self _)
  intro n; induction n with | zero => intro _ _ h; omega | succ n ih =>
    intro A B hAB; rw [misereLE_iff, misereLE_iff, hU.1 A, hW.1 A, hU.2 B, hW.2 B]
    refine and_congr (forall₂_congr fun _ hA' ↦ ?_) (and_congr (forall₂_congr fun _ hB' ↦ ?_)
      Iff.rfl) <;> [have := formalBirthday_lt_of_mem_right hA';
                    have := formalBirthday_lt_of_mem_left hB'] <;>
      exact or_congr (exists_congr fun _ ↦ and_congr_right fun h₁ ↦ ih _ _ (by
        (first | have := formalBirthday_lt_of_mem_right h₁
               | have := formalBirthday_lt_of_mem_left h₁); omega))
        (exists_congr fun _ ↦ and_congr_right fun h₂ ↦ ih _ _ (by
          (first | have := formalBirthday_lt_of_mem_left h₂
                 | have := formalBirthday_lt_of_mem_right h₂); omega))
/-- **Corollary of `prop:weak-agree`**: any two weak universes `U` and `W` induce the exact same
equivalence relation `≡` on all augmented forms. -/
theorem prop_weak_agree_equiv {U W : MisereUniverse}
    (hU : IsWeak (U : Set AugGame)) (hW : IsWeak (W : Set AugGame)) (G H : AugGame) :
    MisereEquiv U G H ↔ MisereEquiv W G H :=
  and_congr (prop_weak_agree hU hW G H) (prop_weak_agree hU hW H G)
/-- Every weak universe `U` induces the full-misère comparison preorder `MisereLE full`. -/
theorem misereLE_iff_full_of_isWeak {U : MisereUniverse} (hU : IsWeak (U : Set AugGame))
    (G H : AugGame) : MisereLE U G H ↔ MisereLE MisereUniverse.full G H :=
  prop_weak_agree hU prop_full_isWeak G H

/-! ### 2. Weak Monoids and Universes Are Reduced -/

/-- Any plain `A`-invertible game over a Left weak set `A` is a Left end. -/
theorem isLeftEnd_of_isLeftWeak_and_invertible {A : Set AugGame}
    (hW : IsLeftWeak A) {G : AugGame} (hPlain : G.IsPlain) (hInv : IsMisereInvertible A G) :
    G.IsLeftEnd := let ⟨_, _, hEq⟩ := isMisereInvertible_iff.mp hInv
  isLeftEnd_of_plain_endLike hPlain
    (isLeftEndLike_add.mp ((hW _).mp (isLeftStrong_of_misereLE hEq.1 isLeftEndLike_zero))).1
/-- Any plain `A`-invertible game over a Right weak set `A` is a Right end. -/
theorem isRightEnd_of_isRightWeak_and_invertible {A : Set AugGame}
    (hW : IsRightWeak A) {G : AugGame} (hPlain : G.IsPlain) (hInv : IsMisereInvertible A G) :
    G.IsRightEnd := let ⟨_, _, hEq⟩ := isMisereInvertible_iff.mp hInv
  isRightEnd_of_plain_endLike hPlain
    (isRightEndLike_add.mp ((hW _).mp (isRightStrong_of_misereLE hEq.2 isRightEndLike_zero))).1
/-- **Proposition (`prop:weak-implies-red`, Left half)**: in a Left weak monoid of games `A`,
every element of `invSet A` is a Left end. -/
theorem prop_leftWeak_inv_isLeftEnd {A : Set AugGame} (hA : IsGameMonoid A)
    (hW : IsLeftWeak A) {G : AugGame} (hG : G ∈ invSet A) : G.IsLeftEnd :=
  let ⟨hGA, hInv⟩ := mem_invSet_iff.mp hG
  isLeftEnd_of_isLeftWeak_and_invertible hW (hA.isPlain hGA) hInv
/-- **Proposition (`prop:weak-implies-red`, Right half)**: in a Right weak monoid of games `A`,
every element of `invSet A` is a Right end. -/
theorem prop_rightWeak_inv_isRightEnd {A : Set AugGame} (hA : IsGameMonoid A)
    (hW : IsRightWeak A) {G : AugGame} (hG : G ∈ invSet A) : G.IsRightEnd :=
  let ⟨hGA, hInv⟩ := mem_invSet_iff.mp hG
  isRightEnd_of_isRightWeak_and_invertible hW (hA.isPlain hGA) hInv
/-- In any weak monoid of games `A`, every element of `invSet A` equals `0` as a game form. -/
theorem prop_weak_inv_eq_zero {A : Set AugGame} (hA : IsGameMonoid A)
    (hW : IsWeak A) {G : AugGame} (hG : G ∈ invSet A) : G = 0 :=
  eq_zero_of_plain_ends (hA.isPlain (mem_invSet_iff.mp hG).1)
    (prop_leftWeak_inv_isLeftEnd hA hW.1 hG) (prop_rightWeak_inv_isRightEnd hA hW.2 hG)
/-- **Proposition (`prop:weak-implies-red`)**: every weak monoid of games is reduced. -/
theorem prop_weak_implies_reduced {A : Set AugGame} (hA : IsGameMonoid A)
    (hW : IsWeak A) : IsReducedSet A := isReducedSet_iff.mpr fun G hGA hInv ↦ by
  rw [prop_weak_inv_eq_zero hA hW (mem_invSet_iff.mpr ⟨hGA, hInv⟩)]; exact misereEquiv_refl A 0
/-- **Corollary (`cor:weak-implies-red`)**: every weak misère universe is reduced. -/
theorem cor_weak_implies_reduced {U : MisereUniverse} (hW : IsWeak (U : Set AugGame)) :
    IsReducedUniverse U := isReducedUniverse_iff.mpr <|
  isReducedSet_iff.mp (prop_weak_implies_reduced (MisereUniverse.isGameMonoid U) hW)
/-- The full misère universe $\mathcal{M}$ is reduced. -/
theorem isReducedUniverse_full : IsReducedUniverse MisereUniverse.full :=
  cor_weak_implies_reduced prop_full_isWeak

/-! ### 3. Open Problems, Weakening Ends, and `thm:weakening-game` -/

/-- **Open Problem (`prob:reduced-weak`)**: must every reduced misère universe be weak? -/
def ReducedImpliesWeakQuestion : Prop :=
  ∀ U : MisereUniverse, IsReducedUniverse U → IsWeak (U : Set AugGame)
@[simp] theorem reducedImpliesWeakQuestion_iff : ReducedImpliesWeakQuestion ↔
    ∀ U : MisereUniverse, IsReducedUniverse U → IsWeak (U : Set AugGame) := Iff.rfl
/-- Literal set-level *Left weakening* predicate (empty on all games; see
`Papers.«arxiv-2410.06924».not_isLeftWeakening` in `Errata.lean` and the inhabited monoid-level
predicate `IsMonoidLeftWeakening` below). -/
def IsLeftWeakening (X : AugGame) : Prop :=
  X.IsPlain ∧ X.IsLeftEnd ∧ ∀ A : Set AugGame, X ∈ A → IsLeftWeak A
@[simp] theorem isLeftWeakening_iff {X : AugGame} : IsLeftWeakening X ↔
    X.IsPlain ∧ X.IsLeftEnd ∧ ∀ A : Set AugGame, X ∈ A → IsLeftWeak A := Iff.rfl
/-- Literal set-level *Right weakening* predicate (empty on all games; see `Errata.lean`). -/
def IsRightWeakening (X : AugGame) : Prop :=
  X.IsPlain ∧ X.IsRightEnd ∧ ∀ A : Set AugGame, X ∈ A → IsRightWeak A
@[simp] theorem isRightWeakening_iff {X : AugGame} : IsRightWeakening X ↔
    X.IsPlain ∧ X.IsRightEnd ∧ ∀ A : Set AugGame, X ∈ A → IsRightWeak A := Iff.rfl
/-- Literal set-level *weakening* predicate (empty on all games; see `Errata.lean`). -/
def IsWeakening (X : AugGame) : Prop := IsLeftWeakening X ∧ IsRightWeakening X
@[simp] theorem isWeakening_iff {X : AugGame} :
    IsWeakening X ↔ IsLeftWeakening X ∧ IsRightWeakening X := Iff.rfl
/-- A plain Left end `X ∈ ℳ` is *Left weakening for monoids of games*. -/
def IsMonoidLeftWeakening (X : AugGame) : Prop :=
  X.IsPlain ∧ X.IsLeftEnd ∧ ∀ A : Set AugGame, IsGameMonoid A → X ∈ A → IsLeftWeak A
@[simp] theorem isMonoidLeftWeakening_iff {X : AugGame} : IsMonoidLeftWeakening X ↔
    X.IsPlain ∧ X.IsLeftEnd ∧ ∀ A : Set AugGame, IsGameMonoid A → X ∈ A → IsLeftWeak A := Iff.rfl
/-- A plain Right end `X ∈ ℳ` is *Right weakening for monoids of games*. -/
def IsMonoidRightWeakening (X : AugGame) : Prop :=
  X.IsPlain ∧ X.IsRightEnd ∧ ∀ A : Set AugGame, IsGameMonoid A → X ∈ A → IsRightWeak A
@[simp] theorem isMonoidRightWeakening_iff {X : AugGame} : IsMonoidRightWeakening X ↔
    X.IsPlain ∧ X.IsRightEnd ∧ ∀ A : Set AugGame, IsGameMonoid A → X ∈ A → IsRightWeak A :=
  Iff.rfl

private theorem isGameMonoid_image_conj {A : Set AugGame} (hA : IsGameMonoid A) :
    IsGameMonoid (conj '' A) := by
  obtain ⟨hPlain, hAdd, e, heA, he0⟩ := isGameMonoid_def.mp hA
  refine isGameMonoid_def.mpr ⟨?_, ?_, conj e, ⟨e, heA, rfl⟩, ?_⟩
  · rintro _ ⟨G, hGA, rfl⟩; exact (hPlain hGA).conj
  · rintro _ ⟨G₁, hG₁, rfl⟩ _ ⟨G₂, hG₂, rfl⟩
    exact ⟨G₁ + G₂, hAdd G₁ hG₁ G₂ hG₂, conj_add G₁ G₂⟩
  · constructor <;> rintro _ ⟨X, hXA, rfl⟩
    · have h := he0.2 X hXA
      rw [← conj_add, ← conj_zero, ← conj_add, outcome_le_outcome_iff,
        outcomeL_le_outcomeL_iff, outcomeR_le_outcomeR_iff, winsLeft_conj_iff,
        winsRight_conj_iff, winsLeft_conj_iff, winsRight_conj_iff]
      rw [outcome_le_outcome_iff, outcomeL_le_outcomeL_iff, outcomeR_le_outcomeR_iff] at h
      exact ⟨h.2, h.1⟩
    · have h := he0.1 X hXA
      rw [← conj_add, ← conj_zero, ← conj_add, outcome_le_outcome_iff,
        outcomeL_le_outcomeL_iff, outcomeR_le_outcomeR_iff, winsLeft_conj_iff,
        winsRight_conj_iff, winsLeft_conj_iff, winsRight_conj_iff]
      rw [outcome_le_outcome_iff, outcomeL_le_outcomeL_iff, outcomeR_le_outcomeR_iff] at h
      exact ⟨h.2, h.1⟩

/-- Conjugation exchanges monoid-level Left weakening ends and Right weakening ends. -/
theorem isMonoidRightWeakening_conj_iff {X : AugGame} :
    IsMonoidRightWeakening (conj X) ↔ IsMonoidLeftWeakening X :=
  ⟨fun ⟨hP, hE, hW⟩ ↦ ⟨by simpa using hP.conj, isRightEnd_conj.mp hE, fun A hA hXA ↦
    isLeftWeak_iff.mpr fun G hS ↦ isRightEndLike_conj.mp <|
      (hW (conj '' A) (isGameMonoid_image_conj hA) ⟨X, hXA, rfl⟩ (conj G)).mp
        fun _ ⟨_, hZA, hEq⟩ hYR ↦ by
          subst hEq; rw [← conj_add, winsRight_conj_iff]
          exact hS _ hZA (isRightEndLike_conj.mp hYR)⟩,
    fun ⟨hP, hE, hW⟩ ↦ ⟨hP.conj, isRightEnd_conj.mpr hE, fun A hA hXA ↦
      isRightWeak_iff.mpr fun G hS ↦ isLeftEndLike_conj.mp <|
        (hW (conj '' A) (isGameMonoid_image_conj hA) ⟨conj X, hXA, conj_conj X⟩ (conj G)).mp
          fun _ ⟨_, hZA, hEq⟩ hYL ↦ by
            subst hEq; rw [← conj_add, winsLeft_conj_iff]
            exact hS _ hZA (isLeftEndLike_conj.mp hYL)⟩⟩

/-- A conjugate-closed set contains a monoid-level Left weakening end iff it contains a
monoid-level Right weakening end. -/
theorem exists_isMonoidLeftWeakening_iff_of_conjClosed {A : Set AugGame}
    (hConj : IsConjClosedSet A) :
    (∃ X ∈ A, IsMonoidLeftWeakening X) ↔ (∃ X ∈ A, IsMonoidRightWeakening X) :=
  ⟨fun ⟨X, hXA, hX⟩ ↦ ⟨conj X, hConj X hXA, isMonoidRightWeakening_conj_iff.mpr hX⟩,
    fun ⟨X, hXA, hX⟩ ↦
      ⟨conj X, hConj X hXA, isMonoidRightWeakening_conj_iff.mp (by rwa [conj_conj])⟩⟩

/-- A plain Left end `X ∈ ℳ` is a *weakening Left end for universes*. -/
def IsUniverseWeakeningLeftEnd (X : AugGame) : Prop :=
  X.IsPlain ∧ X.IsLeftEnd ∧ ∀ U : MisereUniverse, X ∈ U → IsWeak (U : Set AugGame)
@[simp] theorem isUniverseWeakeningLeftEnd_iff {X : AugGame} : IsUniverseWeakeningLeftEnd X ↔
    X.IsPlain ∧ X.IsLeftEnd ∧ ∀ U : MisereUniverse, X ∈ U → IsWeak (U : Set AugGame) := Iff.rfl
/-- Every monoid-level Left weakening end is a weakening Left end for universes. -/
theorem IsMonoidLeftWeakening.isUniverseWeakeningLeftEnd {X : AugGame}
    (hX : IsMonoidLeftWeakening X) : IsUniverseWeakeningLeftEnd X :=
  ⟨hX.1, hX.2.1, fun U hXU ↦ (isWeak_iff_isLeftWeak_of_conjClosed U.conjClosed).mpr
    (hX.2.2 U (MisereUniverse.isGameMonoid U) hXU)⟩
/-- **Open Problem (`prob:weak-weakening`)**: is a misère universe weak iff it contains a
weakening Left end? -/
def WeakHasWeakeningEndQuestion : Prop :=
  ∀ U : MisereUniverse, IsWeak (U : Set AugGame) ↔ ∃ X ∈ U, IsUniverseWeakeningLeftEnd X
theorem weakHasWeakeningEndQuestion_def : WeakHasWeakeningEndQuestion ↔ ∀ U : MisereUniverse,
    IsWeak (U : Set AugGame) ↔ ∃ X ∈ U, IsUniverseWeakeningLeftEnd X := Iff.rfl
/-- Equivalence of the two formulations of `prob:weak-weakening`. -/
theorem weakHasWeakeningEndQuestion_iff : WeakHasWeakeningEndQuestion ↔
    ∀ U : MisereUniverse, IsWeak (U : Set AugGame) → ∃ X ∈ U, IsUniverseWeakeningLeftEnd X :=
  forall_congr' fun _ ↦ ⟨fun h ↦ h.mp, fun h ↦ ⟨h, fun ⟨_, hXU, hW⟩ ↦ hW.2.2 _ hXU⟩⟩
/-- Monoid generalization of `prob:weak-weakening`. -/
def MonoidWeakHasWeakeningEndQuestion : Prop :=
  ∀ A : Set AugGame, IsGameMonoid A → (IsLeftWeak A ↔ ∃ X ∈ A, IsMonoidLeftWeakening X)
theorem monoidWeakHasWeakeningEndQuestion_iff : MonoidWeakHasWeakeningEndQuestion ↔
    ∀ A : Set AugGame, IsGameMonoid A → IsLeftWeak A → ∃ X ∈ A, IsMonoidLeftWeakening X :=
  forall_congr' fun A ↦ imp_congr_right fun hA ↦
    ⟨fun h ↦ h.mp, fun h ↦ ⟨h, fun ⟨_, hXA, hW⟩ ↦ hW.2.2 A hA hXA⟩⟩
/-- General weakening theorem: if a game monoid `A` contains a Left end `X` with Right option
`natGame m` (`2 ≤ m`), then `A` is Left weak. -/
theorem isLeftWeak_of_natGame_mem_rightOpts {A : Set AugGame} (hA : IsGameMonoid A)
    {X : AugGame} (hXA : X ∈ A) (hXEnd : X.IsLeftEnd) {m : ℕ} (hm : 2 ≤ m)
    (hOpt : natGame m ∈ X.rightOpts) : IsLeftWeak A := by
  rw [isLeftWeak_iff]; intro G hStrong; by_contra hNotEnd
  obtain ⟨x₀, hx₀⟩ : G.leftOpts.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
    hNotEnd ((isLeftEndLike_iff_empty_or_tomb _).mpr <| .inl h0)
  have hb : 1 ≤ G.formalBirthday := by have := formalBirthday_lt_of_mem_left hx₀; omega
  obtain ⟨k', hk'⟩ : ∃ k', G.formalBirthday = k' + 1 := ⟨G.formalBirthday - 1, by omega⟩
  have hWinL := hStrong (G.formalBirthday • X) (nsmul_mem_of_pos hA.additive hXA hb)
    (isLeftEnd_iff_leftOpts.mpr (opts_nsmul_empty.1 hXEnd _)).isLeftEndLike
  rw [winsLeft_iff] at hWinL; rcases hWinL with hSumEnd | ⟨z, hz, hNotWinR⟩
  · exact hNotEnd (isLeftEndLike_add.mp hSumEnd).1
  · rw [leftOpts_add, opts_nsmul_empty.1 hXEnd] at hz; simp only [Finset.image_empty,
      Finset.union_empty, Finset.mem_image] at hz; obtain ⟨x, hx, rfl⟩ := hz
    apply hNotWinR; rw [hk', winsRight_iff]; right
    have heq : x + (k' • X + natGame m) = x + k' • X + natSum [m] := by
      rw [natSum, natSum, add_zero, add_assoc]
    have := formalBirthday_lt_of_mem_left hx
    exact ⟨_, heq ▸ mem_rightOpts_add_right ((succ_nsmul X k').symm ▸ mem_rightOpts_add_right
      hOpt), not_winsLeft_add_nsmul_add_natSum hXEnd hm hOpt (x.formalBirthday + m + (m + 1) * k')
        x k' [m] (by simp [natWeight]) (by simp [natWeight]; omega) (by simp [natWeight]; omega)⟩
/-- Every plain Left end having Right option `natGame m` (`2 ≤ m`) is monoid Left weakening. -/
theorem isMonoidLeftWeakening_of_natGame_mem_rightOpts {X : AugGame}
    (hPlain : X.IsPlain) (hEnd : X.IsLeftEnd) {m : ℕ} (hm : 2 ≤ m)
    (hOpt : natGame m ∈ X.rightOpts) : IsMonoidLeftWeakening X :=
  ⟨hPlain, hEnd, fun _ hA hXA ↦ isLeftWeak_of_natGame_mem_rightOpts hA hXA hEnd hm hOpt⟩
/-- Countable family of Left ends `{· | m}` (`m : ℕ`), generalizing `leftEndTwo`. -/
noncomputable def leftEndNat (m : ℕ) : AugGame := mk ∅ {natGame m} false false
theorem leftEndNat_two : leftEndNat 2 = leftEndTwo :=
  have hP := isPlain_iff.mp leftEndTwo_isPlain
  AugGame.ext (by rw [leftEndNat, leftOpts_mk, leftOpts_leftEndTwo])
    (by rw [leftEndNat, rightOpts_mk, rightOpts_leftEndTwo]; rfl)
    (by rw [leftEndNat, hasLeftTomb_mk, hP.1]) (by rw [leftEndNat, hasRightTomb_mk, hP.2.1])
theorem leftEndNat_injective : Function.Injective leftEndNat := fun a b hab ↦ by
  simpa [leftEndNat, natGame_formalBirthday] using
    congrArg (fun g ↦ g.rightOpts.sup formalBirthday) hab
theorem isMonoidLeftWeakening_leftEndNat {m : ℕ} (hm : 2 ≤ m) :
    IsMonoidLeftWeakening (leftEndNat m) :=
  isMonoidLeftWeakening_of_natGame_mem_rightOpts (isPlain_mk_iff.mpr ⟨rfl, rfl, by simp,
    fun _ hy ↦ (Finset.mem_singleton.mp hy) ▸ natGame_isPlain m⟩)
    (by rw [leftEndNat, isLeftEnd_mk]) hm (by rw [leftEndNat, rightOpts_mk]; simp)
/-- **Theorem (`thm:weakening-game`)**: any game monoid `A` containing `leftEndTwo` is Left
weak. -/
theorem thm_weakening_game {A : Set AugGame} (hA : IsGameMonoid A) (hmem : leftEndTwo ∈ A) :
    IsLeftWeak A := isLeftWeak_of_natGame_mem_rightOpts hA hmem leftEndTwo_isLeftEnd (le_refl 2)
  (by rw [rightOpts_leftEndTwo]; exact Finset.mem_singleton_self _)
/-- `leftEndTwo` (`{· | 2}`) is Left weakening for monoids of games. -/
theorem isMonoidLeftWeakening_leftEndTwo : IsMonoidLeftWeakening leftEndTwo :=
  ⟨leftEndTwo_isPlain, leftEndTwo_isLeftEnd, fun _ hA hmem ↦ thm_weakening_game hA hmem⟩
/-- `leftEndTwo` (`{· | 2}`) is a weakening Left end for universes. -/
theorem isUniverseWeakeningLeftEnd_leftEndTwo : IsUniverseWeakeningLeftEnd leftEndTwo :=
  isMonoidLeftWeakening_leftEndTwo.isUniverseWeakeningLeftEnd
/-- **Corollary (`cor:universe-weak`)**: any universe containing `leftEndTwo` is weak and
reduced. -/
theorem cor_universe_weak {U : MisereUniverse} (hmem : leftEndTwo ∈ U) :
    IsWeak (U : Set AugGame) ∧ IsReducedUniverse U :=
  let hW := (isWeak_iff_isLeftWeak_of_conjClosed U.conjClosed).mpr
    (thm_weakening_game (MisereUniverse.isGameMonoid U) hmem)
  ⟨hW, cor_weak_implies_reduced hW⟩
/-- **Corollary (`cor:left-end-invert`)**: in a game monoid `A` containing `leftEndTwo`,
elements of `invSet A` are Left ends and elements of `conjInvSet A` equal `0`. -/
theorem cor_left_end_invert {A : Set AugGame} (hA : IsGameMonoid A) (hmem : leftEndTwo ∈ A) :
    (∀ G ∈ invSet A, G.IsLeftEnd) ∧ (∀ G ∈ conjInvSet A, G = 0) :=
  have hLW : IsLeftWeak A := thm_weakening_game hA hmem
  ⟨fun _ hG ↦ prop_leftWeak_inv_isLeftEnd hA hLW hG, fun _ hG ↦ eq_zero_of_plain_ends
    (hA.isPlain (mem_conjInvSet_iff.mp hG).1)
    (prop_leftWeak_inv_isLeftEnd hA hLW (conjInvSet_subset_invSet A hG))
    (isLeftEnd_conj.mp (prop_leftWeak_inv_isLeftEnd hA hLW
      (conjInvSet_subset_invSet A (conj_mem_conjInvSet hG))))⟩
/-- When `leftEndTwo ∈ A`, `conjInvSet A` is nonempty if and only if `0 ∈ A`. -/
theorem conjInvSet_nonempty_iff_zero_mem_of_leftEndTwo_mem {A : Set AugGame}
    (hA : IsGameMonoid A) (hmem : leftEndTwo ∈ A) :
    (conjInvSet A).Nonempty ↔ (0 : AugGame) ∈ A :=
  ⟨fun ⟨G, hG⟩ ↦ (cor_left_end_invert hA hmem).2 G hG ▸ (mem_conjInvSet_iff.mp hG).1,
    conjInvSet_nonempty_of_zero_mem⟩
/-- When `conjInvSet A` is nonempty (equivalently `0 ∈ A`) and `leftEndTwo ∈ A`,
`conjInvSubgroup hA hNe` equals `{1}`. -/
theorem mem_conjInvSubgroup_iff_eq_one_of_leftEndTwo_mem {A : Set AugGame}
    (hA : IsGameMonoid A) (hNe : (conjInvSet A).Nonempty) (hmem : leftEndTwo ∈ A)
    (u : @Units (MonoidQuot A) (commMonoidMonoidQuot hA).toMonoid) :
    u ∈ conjInvSubgroup hA hNe ↔
      @Eq (@Units (MonoidQuot A) (commMonoidMonoidQuot hA).toMonoid) u 1 := by
  let _ : CommMonoid (MonoidQuot A) := commMonoidMonoidQuot hA
  have h1m : (1 : (MonoidQuot A)ˣ) ∈ conjInvSubgroup hA hNe := (conjInvSubgroup hA hNe).one_mem
  obtain ⟨G₁, hG₁, h1eq⟩ := ((prop_conj_subgroup hA).2.2.2 hNe 1).mp h1m
  obtain rfl : G₁ = 0 := (cor_left_end_invert hA hmem).2 G₁ hG₁
  refine ⟨fun hu ↦ ?_, by rintro rfl; exact h1m⟩
  obtain ⟨G, hG, rfl⟩ := ((prop_conj_subgroup hA).2.2.2 hNe u).mp hu
  obtain rfl : G = 0 := (cor_left_end_invert hA hmem).2 G hG; exact h1eq.symm

/-! ### 4. Universal Closure, $\mathcal{D}(\{\cdot \mid 2\})$, and Uncountable Families -/

private theorem isPlain_of_isSubposition {G H : AugGame} (hG : G.IsPlain)
    (hsub : IsSubposition H G) : H.IsPlain := by
  induction G using AugGame.inductionOn with | h G ihL ihR =>
    rcases isSubposition_iff.mp hsub with rfl | ⟨x, hx, h⟩ | ⟨y, hy, h⟩
    exacts [hG, ihL x hx ((isPlain_iff.mp hG).2.2.1 x hx) h,
      ihR y hy ((isPlain_iff.mp hG).2.2.2 y hy) h]
private theorem mem_of_isSubposition {U : MisereUniverse} {G H : AugGame} (hG : G ∈ U)
    (hsub : IsSubposition H G) : H ∈ U := by
  induction G using AugGame.inductionOn with | h G ihL ihR =>
    rcases isSubposition_iff.mp hsub with rfl | ⟨x, hx, h⟩ | ⟨y, hy, h⟩
    exacts [hG, ihL x hx (U.leftOpts_mem hG hx) h, ihR y hy (U.rightOpts_mem hG hy) h]
private theorem isSubposition_conj {G H : AugGame} (h : IsSubposition H G) :
    IsSubposition (conj H) (conj G) := by
  induction G using AugGame.inductionOn with | h G ihL ihR =>
    rcases isSubposition_iff.mp h with rfl | ⟨x, hx, h'⟩ | ⟨y, hy, h'⟩
    exacts [isSubposition_refl _, .of_mem_right ((rightOpts_conj _).symm ▸
      Finset.mem_image_of_mem conj hx) (ihL x hx h'), .of_mem_left ((leftOpts_conj _).symm ▸
      Finset.mem_image_of_mem conj hy) (ihR y hy h')]
private theorem exists_add_of_isSubposition_add {G₁ G₂ H : AugGame}
    (h : IsSubposition H (G₁ + G₂)) :
    ∃ H₁ H₂, IsSubposition H₁ G₁ ∧ IsSubposition H₂ G₂ ∧ H = H₁ + H₂ := by
  suffices ∀ n : ℕ, ∀ A B : AugGame, A.formalBirthday + B.formalBirthday < n →
      IsSubposition H (A + B) → ∃ H₁ H₂, IsSubposition H₁ A ∧ IsSubposition H₂ B ∧ H = H₁ + H₂
    from this (G₁.formalBirthday + G₂.formalBirthday + 1) G₁ G₂ (Nat.lt_succ_self _) h
  intro n; induction n with | zero => intro _ _ hn; omega | succ n ih =>
    intro A B hn hsub; rcases isSubposition_iff.mp hsub with rfl | ⟨z, hz, h'⟩ | ⟨z, hz, h'⟩
    · exact ⟨A, B, isSubposition_refl A, isSubposition_refl B, rfl⟩
    · rw [leftOpts_add, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hz
      rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> have := formalBirthday_lt_of_mem_left hx
      · obtain ⟨_, _, h₁, h₂, rfl⟩ := ih x B (by omega) h'
        exact ⟨_, _, .of_mem_left hx h₁, h₂, rfl⟩
      · obtain ⟨_, _, h₁, h₂, rfl⟩ := ih A x (by omega) h'
        exact ⟨_, _, h₁, .of_mem_left hx h₂, rfl⟩
    · rw [rightOpts_add, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hz
      rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> have := formalBirthday_lt_of_mem_right hy
      · obtain ⟨_, _, h₁, h₂, rfl⟩ := ih y B (by omega) h'
        exact ⟨_, _, .of_mem_right hy h₁, h₂, rfl⟩
      · obtain ⟨_, _, h₁, h₂, rfl⟩ := ih A y (by omega) h'
        exact ⟨_, _, h₁, .of_mem_right hy h₂, rfl⟩
private theorem eq_natGame_of_isSubposition_natGame :
    ∀ {r : ℕ} {H : AugGame}, IsSubposition H (natGame r) → ∃ j ≤ r, H = natGame j
  | 0, _, h => by rcases isSubposition_iff.mp h with rfl | ⟨_, hx, _⟩ | ⟨_, hy, _⟩ <;> simp_all
  | r + 1, _, h => by
    rcases isSubposition_iff.mp h with rfl | ⟨x, hx, h'⟩ | ⟨y, hy, _⟩
    · exact ⟨r + 1, le_refl _, rfl⟩
    · rw [natGame_succ, leftOpts_mk, Finset.mem_singleton] at hx
      obtain ⟨j, _, rfl⟩ := eq_natGame_of_isSubposition_natGame (hx ▸ h')
      exact ⟨j, by omega, rfl⟩
    · rw [natGame_succ, rightOpts_mk] at hy; simp at hy
private theorem isDeadEnding_natGame : ∀ n : ℕ, MisereUniverse.IsDeadEnding (natGame n)
  | 0 => MisereUniverse.isDeadEnding_zero | n + 1 => by
    rw [natGame_succ, MisereUniverse.isDeadEnding_iff]
    refine ⟨natGame_isPlain (n + 1), by simp, fun _ x hx ↦ ?_, fun x hx ↦ ?_, by simp⟩ <;>
      · rw [leftOpts_mk, Finset.mem_singleton] at hx; subst hx
        first | exact rightOpts_natGame n | exact isDeadEnding_natGame n
/-- The universal closure $\mathcal{D}(S)$: the least `MisereUniverse` containing `S`. -/
noncomputable def universeClosure (S : Set AugGame) (hPlain : ∀ ⦃G⦄, G ∈ S → G.IsPlain) :
    MisereUniverse where
  carrier := {G | ∀ U : MisereUniverse, S ⊆ (U : Set AugGame) → G ∈ U}
  plain_mem := fun {_} hG ↦ MisereUniverse.full.isPlain
    (hG MisereUniverse.full fun _ hX ↦ MisereUniverse.mem_full_iff.mpr (hPlain hX))
  zero_mem' := fun U _ ↦ U.zero_mem
  add_mem' := fun {_ _} hG hH U hSU ↦ U.add_mem (hG U hSU) (hH U hSU)
  conj_mem' := fun {_} hG U hSU ↦ U.conj_mem (hG U hSU)
  leftOpts_mem' := fun {_} hG _ hx U hSU ↦ U.leftOpts_mem (hG U hSU) hx
  rightOpts_mem' := fun {_} hG _ hy U hSU ↦ U.rightOpts_mem (hG U hSU) hy
  dicotic_mem' := fun {_ _} hL hR hLU hRU U hSU ↦
    U.dicotic_mem hL hR (fun x hx ↦ hLU x hx U hSU) (fun y hy ↦ hRU y hy U hSU)
theorem mem_universeClosure_iff {S : Set AugGame}
    {hPlain : ∀ ⦃G⦄, G ∈ S → G.IsPlain} {G : AugGame} :
    G ∈ universeClosure S hPlain ↔ ∀ U : MisereUniverse, S ⊆ (U : Set AugGame) → G ∈ U := Iff.rfl
theorem subset_universeClosure {S : Set AugGame} (hPlain : ∀ ⦃G⦄, G ∈ S → G.IsPlain) :
    S ⊆ (universeClosure S hPlain : Set AugGame) := fun _ hGS _ hSU ↦ hSU hGS
theorem universeClosure_le {S : Set AugGame} {hPlain : ∀ ⦃G⦄, G ∈ S → G.IsPlain}
    {U : MisereUniverse} (hSU : S ⊆ (U : Set AugGame)) :
    (universeClosure S hPlain : Set AugGame) ⊆ (U : Set AugGame) := fun _ hG ↦ hG U hSU
/-- $\mathcal{D}(\{\cdot \mid 2\})$, minimal among reduced misère universes. -/
noncomputable def minWeakUniverse : MisereUniverse :=
  universeClosure {leftEndTwo} fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ leftEndTwo_isPlain
theorem leftEndTwo_mem_minWeakUniverse : leftEndTwo ∈ minWeakUniverse :=
  subset_universeClosure _ (Set.mem_singleton leftEndTwo)
theorem isWeak_minWeakUniverse : IsWeak (minWeakUniverse : Set AugGame) :=
  (cor_universe_weak leftEndTwo_mem_minWeakUniverse).1
theorem isReducedUniverse_minWeakUniverse : IsReducedUniverse minWeakUniverse :=
  (cor_universe_weak leftEndTwo_mem_minWeakUniverse).2
/-- The dead-ending subuniverse $\mathcal{D}(\overline{1})$ generated by `minusOne`. -/
noncomputable def dMinusOne : MisereUniverse := universeClosure {minusOne}
  fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ negNatGame_one ▸ negNatGame_isPlain 1
theorem dMinusOne_le_minWeakUniverse :
    (dMinusOne : Set AugGame) ⊆ (minWeakUniverse : Set AugGame) := by
  refine universeClosure_le (Set.singleton_subset_iff.mpr ?_)
  have h2 := minWeakUniverse.rightOpts_mem leftEndTwo_mem_minWeakUniverse
    (by rw [rightOpts_leftEndTwo]; exact Finset.mem_singleton_self _)
  exact conj_one ▸ minWeakUniverse.conj_mem (minWeakUniverse.leftOpts_mem h2
    (by change natGame 1 ∈ (natGame 2).leftOpts; rw [natGame_succ, leftOpts_mk]; simp))
private theorem isSubposition_add_left_of_isPlain {G₁ G₂ K : AugGame} (hG₂ : G₂.IsPlain)
    (hK : IsSubposition K G₁) : IsSubposition K (G₁ + G₂) := by
  have hz : IsSubposition 0 G₂ := by
    induction G₂ using AugGame.inductionOn with | h G ihL ihR =>
      rcases Finset.eq_empty_or_nonempty G.leftOpts with hL | ⟨x, hx⟩
      · rcases Finset.eq_empty_or_nonempty G.rightOpts with hR | ⟨y, hy⟩
        · rw [eq_zero_of_plain_ends hG₂ (isLeftEnd_iff_leftOpts.mpr hL)
            (isRightEnd_iff_rightOpts.mpr hR)]; exact isSubposition_refl 0
        · exact .of_mem_right hy (ihR y hy ((isPlain_iff.mp hG₂).2.2.2 y hy))
      · exact .of_mem_left hx (ihL x hx ((isPlain_iff.mp hG₂).2.2.1 x hx))
  have hright (A B L : AugGame) (hsub : IsSubposition L B) : IsSubposition (A + L) (A + B) := by
    induction B using AugGame.inductionOn with | h B ihL ihR =>
      rcases isSubposition_iff.mp hsub with rfl | ⟨x, hx, h'⟩ | ⟨y, hy, h'⟩
      exacts [isSubposition_refl _, .of_mem_left (mem_leftOpts_add_right hx) (ihL x hx h'),
        .of_mem_right (mem_rightOpts_add_right hy) (ihR y hy h')]
  have h0 := hright G₁ G₂ 0 hz; rw [add_zero] at h0; exact hK.trans h0
private noncomputable def minWeakDichotomyUniverse : MisereUniverse where
  carrier := {G | G.IsPlain ∧ ∀ H, IsSubposition H G → MisereUniverse.IsDeadEnding H ∨
    IsSubposition leftEndTwo H ∨ IsSubposition (conj leftEndTwo) H}
  plain_mem := fun {_} hG ↦ hG.1
  zero_mem' := ⟨isPlain_zero, fun _ hs ↦ by
    obtain ⟨j, _, h⟩ := eq_natGame_of_isSubposition_natGame (r := 0) hs
    exact .inl (h ▸ isDeadEnding_natGame j)⟩
  add_mem' := fun {_ _} h₁ h₂ ↦ ⟨h₁.1.add h₂.1, fun H hs ↦ by
    obtain ⟨H₁, H₂, hS₁, hS₂, rfl⟩ := exists_add_of_isSubposition_add hs
    have hP₁ := isPlain_of_isSubposition h₁.1 hS₁; have hP₂ := isPlain_of_isSubposition h₂.1 hS₂
    rcases h₁.2 H₁ hS₁ with hD₁ | hL₁ | hR₁
    · rcases h₂.2 H₂ hS₂ with hD₂ | hL₂ | hR₂
      · exact .inl (MisereUniverse.isDeadEnding_add hD₁ hD₂)
      · rw [add_comm]; exact .inr (.inl (isSubposition_add_left_of_isPlain hP₁ hL₂))
      · rw [add_comm]; exact .inr (.inr (isSubposition_add_left_of_isPlain hP₁ hR₂))
    exacts [.inr (.inl (isSubposition_add_left_of_isPlain hP₂ hL₁)),
      .inr (.inr (isSubposition_add_left_of_isPlain hP₂ hR₁))]⟩
  conj_mem' := fun {_} hG ↦ ⟨hG.1.conj, fun H hsub ↦ by
    rcases hG.2 (conj H) (by simpa using isSubposition_conj hsub) with hD | hL | hR
    exacts [.inl (by simpa using MisereUniverse.isDeadEnding_conj hD),
      .inr (.inr (by simpa using isSubposition_conj hL)),
      .inr (.inl (by simpa using isSubposition_conj hR))]⟩
  leftOpts_mem' := fun {_} hG x hx ↦
    ⟨(isPlain_iff.mp hG.1).2.2.1 x hx, fun H hsub ↦ hG.2 H (.of_mem_left hx hsub)⟩
  rightOpts_mem' := fun {_} hG y hy ↦
    ⟨(isPlain_iff.mp hG.1).2.2.2 y hy, fun H hsub ↦ hG.2 H (.of_mem_right hy hsub)⟩
  dicotic_mem' := fun {L R} hL hR hLU hRU ↦ by
    have hP : (mk L R false false).IsPlain :=
      isPlain_mk_iff.mpr ⟨rfl, rfl, fun x hx ↦ (hLU x hx).1, fun y hy ↦ (hRU y hy).1⟩
    refine ⟨hP, fun H hsub ↦ ?_⟩
    rcases isSubposition_iff.mp hsub with rfl | ⟨x, hx, h'⟩ | ⟨y, hy, h'⟩
    · by_cases hall : (∀ x ∈ L, MisereUniverse.IsDeadEnding x) ∧
          (∀ y ∈ R, MisereUniverse.IsDeadEnding y)
      · exact .inl (MisereUniverse.isDeadEnding_iff.mpr ⟨hP, fun hE ↦ absurd (by simpa using hE)
          hL.ne_empty, fun hE ↦ absurd (by simpa using hE) hR.ne_empty,
          fun x hx ↦ hall.1 x (by simpa using hx), fun y hy ↦ hall.2 y (by simpa using hy)⟩)
      · rw [not_and_or, not_forall, not_forall] at hall; rcases hall with hxn | hyn
        · obtain ⟨x, hxL, hxnd⟩ : ∃ x ∈ L, ¬ MisereUniverse.IsDeadEnding x :=
            let ⟨x, hx⟩ := hxn; by push Not at hx; exact ⟨x, hx⟩
          rcases (hLU x hxL).2 x (isSubposition_refl x) with hD | hLs | hRs
          exacts [absurd hD hxnd, .inr (.inl (.of_mem_left (by rwa [leftOpts_mk]) hLs)),
            .inr (.inr (.of_mem_left (by rwa [leftOpts_mk]) hRs))]
        · obtain ⟨y, hyR, hynd⟩ : ∃ y ∈ R, ¬ MisereUniverse.IsDeadEnding y :=
            let ⟨y, hy⟩ := hyn; by push Not at hy; exact ⟨y, hy⟩
          rcases (hRU y hyR).2 y (isSubposition_refl y) with hD | hLs | hRs
          exacts [absurd hD hynd, .inr (.inl (.of_mem_right (by rwa [rightOpts_mk]) hLs)),
            .inr (.inr (.of_mem_right (by rwa [rightOpts_mk]) hRs))]
    exacts [(hLU x (by rwa [← leftOpts_mk L R false false])).2 H h',
      (hRU y (by rwa [← rightOpts_mk L R false false])).2 H h']
private theorem not_winsLeft_mk_singleton_zero {R : Finset AugGame} :
    ¬ (mk {0} R false false).winsLeft := fun h ↦ by
  rw [winsLeft_iff] at h; rcases h with hE | ⟨x, hx, hR⟩
  · rw [isLeftEndLike_mk] at hE; simp at hE
  · rw [leftOpts_mk, Finset.mem_singleton] at hx; exact hR (hx ▸ winsRight_zero)
private theorem not_isReducedUniverse_of_subset_deadEnding_aux {V : MisereUniverse}
    (hV : (V : Set AugGame) ⊆ (MisereUniverse.deadEnding : Set AugGame)) :
    ¬ IsReducedUniverse V := by
  have hdicho : V = MisereUniverse.dicot ∨ one ∈ V := by
    by_cases hEq : V = MisereUniverse.dicot; · exact .inl hEq
    right; obtain ⟨G₀, hG₀V, hG₀nd⟩ : ∃ G ∈ V, ¬ MisereUniverse.IsDicotic G := by
      by_contra hall; push Not at hall; exact hEq (MisereUniverse.ext fun G ↦ ⟨fun hG ↦
        MisereUniverse.mem_dicot_iff.mpr (hall G hG), fun hG ↦ MisereUniverse.dicot_le V hG⟩)
    suffices ∀ n : ℕ, ∀ G : AugGame, G.formalBirthday < n → G ∈ V →
        ¬ MisereUniverse.IsDicotic G → one ∈ V from
      this (G₀.formalBirthday + 1) G₀ (Nat.lt_succ_self _) hG₀V hG₀nd
    intro n; induction n with | zero => intro _ hn; omega | succ n ih =>
      intro G hn hGV hGnd
      by_cases hexL : ∃ x ∈ G.leftOpts, ¬ MisereUniverse.IsDicotic x
      · obtain ⟨x, hx, hxnd⟩ := hexL; exact ih x
          (by have := formalBirthday_lt_of_mem_left hx; omega) (V.leftOpts_mem hGV hx) hxnd
      · by_cases hexR : ∃ y ∈ G.rightOpts, ¬ MisereUniverse.IsDicotic y
        · obtain ⟨y, hy, hynd⟩ := hexR; exact ih y
            (by have := formalBirthday_lt_of_mem_right hy; omega) (V.rightOpts_mem hGV hy) hynd
        · push Not at hexL hexR
          have hG0 : G ≠ 0 := fun h0 ↦ hGnd (h0 ▸ MisereUniverse.isDicotic_zero)
          have hHelper (K : AugGame) (hKV : K ∈ V) (hK0 : K ≠ 0) (hKR : K.rightOpts = ∅)
              (hKLd : ∀ x ∈ K.leftOpts, MisereUniverse.IsDicotic x) : K = one := by
            have hKP := V.isPlain hKV; have hKD := MisereUniverse.mem_deadEnding_iff.mp (hV hKV)
            have hKLne : K.leftOpts.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hKLe ↦ hK0
              (eq_zero_of_plain_ends hKP (isLeftEnd_iff_leftOpts.mpr hKLe)
                (isRightEnd_iff_rightOpts.mpr hKR))
            have hK0x (x) (hx : x ∈ K.leftOpts) : x = 0 := by
              rcases (MisereUniverse.isDicotic_iff.mp (hKLd x hx)).2.1 with rfl | ⟨_, hne⟩
              exacts [rfl, absurd ((MisereUniverse.isDeadEnding_iff.mp hKD).2.2.1 hKR x hx)
                hne.ne_empty]
            rcases isPlain_iff.mp hKP with ⟨htL, htR, _, _⟩
            apply AugGame.ext <;> simp [Finset.eq_singleton_iff_nonempty_unique_mem.mpr
              ⟨hKLne, hK0x⟩, hKR, htL, htR]
          by_cases hGR : G.rightOpts = ∅
          · exact (hHelper G hGV hG0 hGR hexL) ▸ hGV
          · have hGL : G.leftOpts = ∅ := by_contra fun hGLe ↦
              hGnd (MisereUniverse.isDicotic_iff.mpr ⟨V.isPlain hGV, .inr
                ⟨Finset.nonempty_iff_ne_empty.mpr hGLe, Finset.nonempty_iff_ne_empty.mpr hGR⟩,
                hexL, hexR⟩)
            have hCLd : ∀ z ∈ (conj G).leftOpts, MisereUniverse.IsDicotic z := fun z hz ↦ by
              rw [leftOpts_conj, Finset.mem_image] at hz; obtain ⟨y, hy, rfl⟩ := hz
              exact MisereUniverse.isDicotic_conj (hexR y hy)
            exact (hHelper (conj G) (V.conj_mem hGV) (fun hc0 ↦ hG0 (by rw [← conj_conj G, hc0,
              conj_zero])) (by rw [rightOpts_conj, hGL]; simp) hCLd) ▸ (V.conj_mem hGV)
  have hConjZero {U : MisereUniverse} {G H : AugGame} (hLE : MisereLE U (G + H) 0)
      (hc : conj (G + H) = G + H) : MisereEquiv U (G + H) 0 :=
    ⟨hLE, by have hC := (misereLE_conj_iff U.conjClosed).mpr hLE; rwa [conj_zero, hc] at hC⟩
  have hContra {U : MisereUniverse} {R : Finset AugGame} {A : AugGame}
      (hEq : A = mk {0} R false false) (hLE : MisereLE U A 0) : False :=
    not_winsLeft_mk_singleton_zero <| hEq ▸ ((outcomeL_le_outcomeL_iff.mp
      (outcome_le_outcome_iff.mp (misereLE_outcome_le U.zero_mem hLE)).1) winsLeft_zero)
  intro hRed; rw [isReducedUniverse_iff] at hRed; rcases hdicho with rfl | hone
  · have hStarEq : MisereEquiv MisereUniverse.dicot (AugGame.star + AugGame.star) 0 := by
      refine hConjZero (misereLE_of_maintained_and_strong MisereUniverse.dicot.hereditary
        ?_ ?_ ?_ ?_) (by rw [conj_add, conj_star])
      · intro y hy; rw [rightOpts_add, rightOpts_star] at hy
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hy
        right; rcases hy with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
          exact ⟨0, by simp [leftOpts_star], by simp [misereLE_refl]⟩
      · intro x hx; simp at hx
      · intro _ X hXD hXL
        have hXE := isLeftEnd_iff_leftOpts.mp
          (isLeftEnd_of_plain_endLike (MisereUniverse.dicot.isPlain hXD) hXL)
        rcases (MisereUniverse.isDicotic_iff.mp (MisereUniverse.mem_dicot_iff.mp hXD)).2.1 with
          rfl | ⟨hne, _⟩
        · rw [add_zero, winsLeft_iff]; right; refine ⟨(0 : AugGame) + AugGame.star,
            mem_leftOpts_add_left (by rw [leftOpts_star]; simp), ?_⟩
          rw [zero_add, ← winsLeft_conj_iff, conj_star, star_def]
          exact not_winsLeft_mk_singleton_zero
        · exact absurd hXE hne.ne_empty
      · have hStarP : (AugGame.star).IsPlain := isPlain_mk_iff.mpr ⟨rfl, rfl,
          fun _ hx ↦ (Finset.mem_singleton.mp hx) ▸ isPlain_zero,
          fun _ hy ↦ (Finset.mem_singleton.mp hy) ▸ isPlain_zero⟩
        exact fun hRE ↦ absurd hRE (not_isRightEndLike_of_mem (hStarP.add hStarP)
          (mem_rightOpts_add_left (by rw [rightOpts_star]; exact Finset.mem_singleton_self 0)))
    have hS : (AugGame.star) ∈ MisereUniverse.dicot :=
      star_def ▸ MisereUniverse.dicot.mk_zero_zero_mem
    exact hContra (R := {0}) star_def (hRed (AugGame.star) hS
      (isMisereInvertible_iff.mpr ⟨AugGame.star, hS, hStarEq⟩)).1
  · have hmP : minusOne.IsPlain := negNatGame_one ▸ negNatGame_isPlain 1
    have h0m : (0 : AugGame) ∈ minusOne.rightOpts := by rw [rightOpts_minusOne]; simp
    have hOneEq : MisereEquiv MisereUniverse.deadEnding (one + minusOne) 0 := by
      refine hConjZero (misereLE_of_maintained_and_strong MisereUniverse.deadEnding.hereditary
        ?_ ?_ ?_ ?_) (by rw [conj_add, conj_one, conj_minusOne, add_comm])
      · intro y hy; rw [rightOpts_add, rightOpts_one, rightOpts_minusOne] at hy
        simp only [Finset.image_empty, Finset.empty_union, Finset.mem_image, Finset.mem_singleton]
          at hy; obtain ⟨_, rfl, rfl⟩ := hy; rw [add_zero]
        exact .inr ⟨0, by rw [leftOpts_one]; simp, misereLE_refl _ 0⟩
      · intro x hx; simp at hx
      · intro _ X hXE hXL
        have hDead := MisereUniverse.mem_deadEnding_iff.mp hXE
        have hXE0 := isLeftEnd_iff_leftOpts.mp
          (isLeftEnd_of_plain_endLike (MisereUniverse.deadEnding.isPlain hXE) hXL)
        rw [winsLeft_iff]; right; refine ⟨(0 + minusOne) + X,
          mem_leftOpts_add_left (mem_leftOpts_add_left (by rw [leftOpts_one]; simp)), ?_⟩
        rw [zero_add, winsRight_iff]; push Not
        refine ⟨not_isRightEndLike_of_mem (hmP.add (MisereUniverse.deadEnding.isPlain hXE))
          (mem_rightOpts_add_left h0m), fun z hz ↦ ?_⟩
        rw [rightOpts_add, rightOpts_minusOne] at hz
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hz
        rcases hz with ⟨_, rfl, rfl⟩ | ⟨y, hy, rfl⟩ <;> rw [winsLeft_iff]
        · exact .inl (by rw [zero_add]; exact (isLeftEnd_iff_leftOpts.mpr hXE0).isLeftEndLike)
        · exact .inl (isLeftEnd_iff_leftOpts.mpr (by rw [leftOpts_add, leftOpts_minusOne,
            (MisereUniverse.isDeadEnding_iff.mp hDead).2.1 hXE0 y hy]; simp)).isLeftEndLike
      · exact fun hRE ↦ absurd hRE (not_isRightEndLike_of_mem
          ((natGame_one ▸ natGame_isPlain 1).add hmP) (mem_rightOpts_add_right h0m))
    exact hContra (R := ∅) one_def (hRed one hone (isMisereInvertible_iff.mpr
      ⟨minusOne, conj_one ▸ V.conj_mem hone, misereEquiv_of_subset hV hOneEq⟩)).1
/-- No subuniverse of $\mathcal{E}$ (including $\mathcal{D}$ and $\mathcal{D}(\overline{1})$) is
reduced. -/
theorem not_isReducedUniverse_of_subset_deadEnding {V : MisereUniverse}
    (hV : (V : Set AugGame) ⊆ (MisereUniverse.deadEnding : Set AugGame)) :
    ¬ IsReducedUniverse V := not_isReducedUniverse_of_subset_deadEnding_aux hV
theorem not_isReducedUniverse_dicot : ¬ IsReducedUniverse MisereUniverse.dicot :=
  not_isReducedUniverse_of_subset_deadEnding (MisereUniverse.dicot_le MisereUniverse.deadEnding)
theorem not_isReducedUniverse_dMinusOne : ¬ IsReducedUniverse dMinusOne := by
  refine not_isReducedUniverse_of_subset_deadEnding (universeClosure_le ?_)
  rw [Set.singleton_subset_iff]; change minusOne ∈ MisereUniverse.deadEnding
  rw [MisereUniverse.mem_deadEnding_iff, ← negNatGame_one]
  exact MisereUniverse.isDeadEnding_conj (isDeadEnding_natGame 1)
/-- $\mathcal{D}(\{\cdot \mid 2\})$ (`minWeakUniverse`) is minimal among reduced universes. -/
theorem minWeakUniverse_minimal_reduced {V : MisereUniverse}
    (hsub : (V : Set AugGame) ⊆ (minWeakUniverse : Set AugGame))
    (hRed : IsReducedUniverse V) : V = minWeakUniverse := by
  by_cases hmem : leftEndTwo ∈ V
  · exact MisereUniverse.ext fun G ↦
      ⟨fun hG ↦ hsub hG, fun hG ↦ universeClosure_le (Set.singleton_subset_iff.mpr hmem) hG⟩
  · exfalso; refine not_isReducedUniverse_of_subset_deadEnding (V := V) ?_ hRed
    have hDich : (minWeakUniverse : Set AugGame) ⊆ (minWeakDichotomyUniverse : Set AugGame) := by
      refine universeClosure_le (Set.singleton_subset_iff.mpr ⟨leftEndTwo_isPlain, fun H hH ↦ ?_⟩)
      rcases isSubposition_iff.mp hH with rfl | ⟨x, hx, _⟩ | ⟨y, hy, h'⟩
      · exact .inr (.inl (isSubposition_refl leftEndTwo))
      · simp at hx
      · rw [rightOpts_leftEndTwo, Finset.mem_singleton] at hy; subst hy
        obtain ⟨j, _, rfl⟩ := eq_natGame_of_isSubposition_natGame (r := 2) h'
        exact .inl (isDeadEnding_natGame j)
    intro G hGV; rcases (hDich (hsub hGV)).2 G (isSubposition_refl G) with hDead | hL | hR
    · exact MisereUniverse.mem_deadEnding_iff.mpr hDead
    · exact absurd (mem_of_isSubposition hGV hL) hmem
    · exact absurd (conj_conj leftEndTwo ▸ V.conj_mem (mem_of_isSubposition hGV hR)) hmem
/-- Left end `{· | 2, n}` used to construct uncountably many weak universes. -/
noncomputable def pairLeftEnd (n : ℕ) : AugGame := mk ∅ {twoGame, natGame n} false false
theorem pairLeftEnd_isPlain (n : ℕ) : (pairLeftEnd n).IsPlain := by
  rw [pairLeftEnd, isPlain_mk_iff]; refine ⟨rfl, rfl, by simp, fun y hy ↦ ?_⟩
  rcases Finset.mem_insert.mp hy with rfl | hy'
  exacts [natGame_isPlain 2, (Finset.mem_singleton.mp hy') ▸ natGame_isPlain n]
/-- Family of universal closures generated by `{{· | 2, n} : n ∈ S}` for `S ⊆ ℕ_{≥ 3}`. -/
noncomputable def weakUniverseFamily (S : Set {n : ℕ // 3 ≤ n}) : MisereUniverse :=
  universeClosure {G | ∃ n ∈ S, G = pairLeftEnd n.1}
    fun _ ⟨n, _, hEq⟩ ↦ hEq ▸ pairLeftEnd_isPlain n.1
private theorem formalBirthday_twoGame : twoGame.formalBirthday = 2 := by
  change (natGame 2).formalBirthday = 2; exact natGame_formalBirthday 2
private noncomputable def avoidPairUniverse (k : ℕ) : MisereUniverse where
  carrier := {G | G.IsPlain ∧ ¬ IsSubposition (pairLeftEnd k) G ∧
    ¬ IsSubposition (conj (pairLeftEnd k)) G}
  plain_mem := fun {_} hG ↦ hG.1
  zero_mem' := by
    have hlt := formalBirthday_lt_of_mem_right (G := pairLeftEnd k) (y := natGame k)
      (by rw [pairLeftEnd, rightOpts_mk]; simp)
    rw [natGame_formalBirthday] at hlt
    refine ⟨isPlain_zero, ?_, ?_⟩ <;> intro hsub <;> have hb := hsub.formalBirthday_le <;>
      simp [formalBirthday_conj] at hb <;> omega
  add_mem' := fun {G₁ G₂} h₁ h₂ ↦ by
    have hNoSum {A B : AugGame} (hPA : A.IsPlain) (hPB : B.IsPlain)
        (hnA : ¬ IsSubposition (pairLeftEnd k) A) (hnB : ¬ IsSubposition (pairLeftEnd k) B)
        (hsub : IsSubposition (pairLeftEnd k) (A + B)) : False := by
      obtain ⟨H₁, H₂, hS₁, hS₂, hEq⟩ := exists_add_of_isSubposition_add hsub
      by_cases h₁0 : H₁ = 0; · exact hnB (hEq ▸ h₁0 ▸ (zero_add H₂).symm ▸ hS₂)
      by_cases h₂0 : H₂ = 0; · exact hnA (hEq ▸ h₂0 ▸ (add_zero H₁).symm ▸ hS₁)
      have hLE : (H₁ + H₂).leftOpts = ∅ := by rw [← hEq, pairLeftEnd, leftOpts_mk]
      rw [leftOpts_add, Finset.union_eq_empty, Finset.image_eq_empty, Finset.image_eq_empty]
        at hLE
      have pickR {H : AugGame} (h0 : H ≠ 0) (hP : H.IsPlain) (hL : H.leftOpts = ∅) :
          H.rightOpts.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hR ↦
        h0 (eq_zero_of_plain_ends hP (isLeftEnd_iff_leftOpts.mpr hL)
          (isRightEnd_iff_rightOpts.mpr hR))
      obtain ⟨y₁, hy₁⟩ := pickR h₁0 (isPlain_of_isSubposition hPA hS₁) hLE.1
      obtain ⟨y₂, hy₂⟩ := pickR h₂0 (isPlain_of_isSubposition hPB hS₂) hLE.2
      have hyM : y₁ + H₂ ∈ (pairLeftEnd k).rightOpts := hEq.symm ▸ mem_rightOpts_add_left hy₁
      have hyS : y₁ + y₂ ∈ (y₁ + H₂).rightOpts := mem_rightOpts_add_right hy₂
      rw [pairLeftEnd, rightOpts_mk] at hyM; rcases Finset.mem_insert.mp hyM with htwo | hnat
      · rw [htwo, show (twoGame : AugGame) = natGame 2 from rfl, rightOpts_natGame] at hyS
        simp at hyS
      · rw [Finset.mem_singleton.mp hnat, rightOpts_natGame] at hyS; simp at hyS
    refine ⟨h₁.1.add h₂.1, hNoSum h₁.1 h₂.1 h₁.2.1 h₂.2.1, fun hsubC ↦ ?_⟩
    have hsub' : IsSubposition (pairLeftEnd k) (conj G₁ + conj G₂) := by
      have h := isSubposition_conj hsubC; rwa [conj_conj, conj_add] at h
    exact hNoSum h₁.1.conj h₂.1.conj (fun h ↦ h₁.2.2 (by simpa using isSubposition_conj h))
      (fun h ↦ h₂.2.2 (by simpa using isSubposition_conj h)) hsub'
  conj_mem' := fun {_} hG ↦ ⟨hG.1.conj, fun h ↦ hG.2.2 (by simpa using isSubposition_conj h),
    fun h ↦ hG.2.1 (by simpa using isSubposition_conj h)⟩
  leftOpts_mem' := fun {_} hG x hx ↦ ⟨(isPlain_iff.mp hG.1).2.2.1 x hx,
    fun h ↦ hG.2.1 (.of_mem_left hx h), fun h ↦ hG.2.2 (.of_mem_left hx h)⟩
  rightOpts_mem' := fun {_} hG y hy ↦ ⟨(isPlain_iff.mp hG.1).2.2.2 y hy,
    fun h ↦ hG.2.1 (.of_mem_right hy h), fun h ↦ hG.2.2 (.of_mem_right hy h)⟩
  dicotic_mem' := fun {L R} hL hR hLU hRU ↦ by
    refine ⟨isPlain_mk_iff.mpr ⟨rfl, rfl, fun x hx ↦ (hLU x hx).1, fun y hy ↦ (hRU y hy).1⟩,
      ?_, ?_⟩ <;> (
      intro hsub; rcases isSubposition_iff.mp hsub with hEq | ⟨x, hx, h'⟩ | ⟨y, hy, h'⟩
      · first
        | exact hL.ne_empty (by
            rw [← leftOpts_mk L R false false, ← hEq, pairLeftEnd, leftOpts_mk])
        | exact hR.ne_empty (by
            rw [← rightOpts_mk L R false false, ← hEq, rightOpts_conj, pairLeftEnd]; simp)
      · rw [leftOpts_mk] at hx; first | exact (hLU x hx).2.1 h' | exact (hLU x hx).2.2 h'
      · rw [rightOpts_mk] at hy; first | exact (hRU y hy).2.1 h' | exact (hRU y hy).2.2 h')
theorem pairLeftEnd_mem_weakUniverseFamily_iff (S : Set {n : ℕ // 3 ≤ n})
    (k : {n : ℕ // 3 ≤ n}) : pairLeftEnd k.1 ∈ weakUniverseFamily S ↔ k ∈ S := by
  refine ⟨fun hmem ↦ ?_, fun hkS ↦ subset_universeClosure _ ⟨k, hkS, rfl⟩⟩; by_contra hkNot
  refine (hmem (avoidPairUniverse k.1) ?_).2.1 (isSubposition_refl _); rintro _ ⟨m, hmS, rfl⟩
  have hmk : m.1 ≠ k.1 := fun hEq ↦ hkNot ((Subtype.ext hEq) ▸ hmS)
  have hRStep {T y : AugGame} (hT : T = pairLeftEnd k.1 ∨ T = conj (pairLeftEnd k.1))
      (hy : y ∈ (pairLeftEnd m.1).rightOpts) (h' : IsSubposition T y) : False := by
    rw [pairLeftEnd, rightOpts_mk] at hy; obtain ⟨j, hEq⟩ : ∃ j, T = natGame j := by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact ⟨_, (eq_natGame_of_isSubposition_natGame (r := 2) h').choose_spec.2⟩
      · exact ⟨_, (eq_natGame_of_isSubposition_natGame
          (Finset.mem_singleton.mp hy' ▸ h')).choose_spec.2⟩
    rcases hT with rfl | rfl
    · have hR : (pairLeftEnd k.1).rightOpts = (natGame j).rightOpts := by rw [hEq]
      rw [pairLeftEnd, rightOpts_mk, rightOpts_natGame] at hR; exact Finset.insert_ne_empty _ _ hR
    · have hL : (conj (pairLeftEnd k.1)).leftOpts = (natGame j).leftOpts := by rw [hEq]
      have hmem {g : AugGame} (hg : g ∈ ({twoGame, natGame k.1} : Finset AugGame)) :
          conj g ∈ (natGame j).leftOpts := by
        rw [← hL, leftOpts_conj, pairLeftEnd, rightOpts_mk]; exact Finset.mem_image_of_mem conj hg
      have hm2 := hmem (Finset.mem_insert_self twoGame _)
      have hmk' := hmem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      cases j with | zero => simp at hm2 | succ _ =>
        rw [natGame_succ, leftOpts_mk, Finset.mem_singleton] at hm2 hmk'
        have hb : (conj twoGame).formalBirthday = (conj (natGame k.1)).formalBirthday :=
          by rw [hm2, hmk']
        rw [formalBirthday_conj, formalBirthday_conj, formalBirthday_twoGame,
          natGame_formalBirthday] at hb; have := k.2; omega
  refine ⟨pairLeftEnd_isPlain m.1, ?_, ?_⟩ <;> intro hsub <;>
    rcases isSubposition_iff.mp hsub with hEq | ⟨x, hx, _⟩ | ⟨y, hy, h'⟩ <;>
    try (rw [pairLeftEnd, leftOpts_mk] at hx; simp at hx)
  · have hR : (pairLeftEnd k.1).rightOpts = (pairLeftEnd m.1).rightOpts := by rw [hEq]
    rw [pairLeftEnd, pairLeftEnd, rightOpts_mk, rightOpts_mk] at hR
    rcases Finset.mem_insert.mp (hR ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _) :
        natGame k.1 ∈ ({twoGame, natGame m.1} : Finset AugGame)) with htwo | hmEq
    · have := congrArg formalBirthday htwo
      rw [natGame_formalBirthday, formalBirthday_twoGame] at this; have := k.2; omega
    · have := congrArg formalBirthday (Finset.mem_singleton.mp hmEq)
      simp [natGame_formalBirthday] at this; exact hmk this.symm
  · exact hRStep (.inl rfl) hy h'
  · have hL : (conj (pairLeftEnd k.1)).leftOpts = (pairLeftEnd m.1).leftOpts := by rw [hEq]
    rw [leftOpts_conj, pairLeftEnd, rightOpts_mk, pairLeftEnd, leftOpts_mk] at hL
    have : conj twoGame ∈ (∅ : Finset AugGame) :=
      hL ▸ Finset.mem_image_of_mem conj (Finset.mem_insert_self _ _); simp at this
  · exact hRStep (.inr rfl) hy h'
/-- The map `S ↦ weakUniverseFamily S` from subsets of $\mathbb{N}_{\ge 3}$ to misère universes is
injective. -/
theorem weakUniverseFamily_injective : Function.Injective weakUniverseFamily := fun S₁ S₂ hEq ↦ by
  ext k; rw [← pairLeftEnd_mem_weakUniverseFamily_iff S₁ k,
    ← pairLeftEnd_mem_weakUniverseFamily_iff S₂ k, hEq]
/-- For every nonempty subset `S ⊆ ℕ_{≥ 3}`, `weakUniverseFamily S` is weak and hence reduced. -/
theorem isWeak_weakUniverseFamily_of_nonempty {S : Set {n : ℕ // 3 ≤ n}} (hS : S.Nonempty) :
    IsWeak (weakUniverseFamily S : Set AugGame) ∧ IsReducedUniverse (weakUniverseFamily S) := by
  obtain ⟨n, hnS⟩ := hS
  have hW := (isWeak_iff_isLeftWeak_of_conjClosed (weakUniverseFamily S).conjClosed).mpr <|
    isLeftWeak_of_natGame_mem_rightOpts (MisereUniverse.isGameMonoid _)
      ((pairLeftEnd_mem_weakUniverseFamily_iff S n).mpr hnS) (by rw [pairLeftEnd, isLeftEnd_mk])
      (le_refl 2) (by rw [pairLeftEnd, rightOpts_mk]; exact Finset.mem_insert_self _ _)
  exact ⟨hW, cor_weak_implies_reduced hW⟩
/-- There are uncountably many weak misère universes. -/
theorem not_countable_weak_universes :
    ¬ Countable {U : MisereUniverse // IsWeak (U : Set AugGame)} := by
  let embSet (T : Set ℕ) : Set {n : ℕ // 3 ≤ n} :=
    insert ⟨3, le_refl 3⟩ {n | ∃ t ∈ T, n.1 = t + 4}
  have hembInj : Function.Injective embSet := fun T₁ T₂ hEq ↦ Set.ext fun t ↦ by
    have hiff := Set.ext_iff.mp hEq ⟨t + 4, by omega⟩
    simp only [embSet, Set.mem_insert_iff, Subtype.ext_iff, Set.mem_ofPred_eq,
      show t + 4 ≠ 3 by omega, false_or] at hiff
    exact ⟨fun ht ↦ let ⟨t', h, he⟩ := hiff.mp ⟨t, ht, rfl⟩; (by omega : t = t') ▸ h,
      fun ht ↦ let ⟨t', h, he⟩ := hiff.mpr ⟨t, ht, rfl⟩; (by omega : t = t') ▸ h⟩
  intro _; obtain ⟨g, hg⟩ :=
    Countable.exists_injective_nat {U : MisereUniverse // IsWeak (U : Set AugGame)}
  let f : Set ℕ → ℕ := fun T ↦ g ⟨weakUniverseFamily (embSet T),
    (isWeak_weakUniverseFamily_of_nonempty ⟨⟨3, le_refl 3⟩, Set.mem_insert _ _⟩).1⟩
  have hf : Function.Injective f := fun _ _ h ↦
    hembInj (weakUniverseFamily_injective (Subtype.ext_iff.mp (hg h)))
  let D : Set ℕ := {k : ℕ | ∃ S : Set ℕ, f S = k ∧ k ∉ S}
  have hnotD : f D ∉ D := fun hmem ↦ let ⟨_, hS, hnot⟩ := hmem; hnot ((hf hS).symm ▸ hmem)
  exact hnotD ⟨D, rfl, hnotD⟩
/-- There are uncountably many reduced misère universes. -/
theorem not_countable_reduced_universes :
    ¬ Countable {U : MisereUniverse // IsReducedUniverse U} := fun _ ↦
  not_countable_weak_universes <| Function.Injective.countable
    (f := fun (x : {U : MisereUniverse // IsWeak (U : Set AugGame)}) ↦
      (⟨x.1, cor_weak_implies_reduced x.2⟩ : {U : MisereUniverse // IsReducedUniverse U}))
    fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

/-! ### 5. The Non-Reduced Left Weak Group Monoid $\mathcal{J}$ -/

/-- The additive subsemigroup $\mathcal{J} = \langle \overline{1}, \{\cdot \mid 2\}\rangle$. -/
def monoidJ : Set AugGame := {G | ∃ n m : ℕ, 1 ≤ n + m ∧ G = n • minusOne + m • leftEndTwo}
@[simp] theorem mem_monoidJ_iff {G : AugGame} :
    G ∈ monoidJ ↔ ∃ n m : ℕ, 1 ≤ n + m ∧ G = n • minusOne + m • leftEndTwo := Iff.rfl
theorem minusOne_mem_monoidJ : minusOne ∈ monoidJ :=
  ⟨1, 0, by omega, by rw [one_nsmul, zero_nsmul, add_zero]⟩
theorem leftEndTwo_mem_monoidJ : leftEndTwo ∈ monoidJ :=
  ⟨0, 1, by omega, by rw [zero_nsmul, one_nsmul, zero_add]⟩
private theorem nsmul_minusOne_eq_negNatGame : ∀ n : ℕ, n • minusOne = negNatGame n
  | 0 => by rw [zero_nsmul, negNatGame_zero] | 1 => by rw [one_nsmul, negNatGame_one]
  | n + 2 => by
    have ih := nsmul_minusOne_eq_negNatGame (n + 1); rw [succ_nsmul, ih]
    rcases isPlain_iff.mp ((negNatGame_isPlain (n + 1)).add
      (negNatGame_one ▸ negNatGame_isPlain 1)) with ⟨htL, htR, _, _⟩
    refine AugGame.ext (by simp [leftOpts_add, negNatGame_succ, leftOpts_minusOne]) ?_
      (by rw [htL, negNatGame_succ, hasLeftTomb_mk])
      (by rw [htR, negNatGame_succ, hasRightTomb_mk])
    rw [rightOpts_add, negNatGame_succ (n + 1), rightOpts_mk, rightOpts_minusOne]; ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact .inr ⟨0, rfl, add_zero _⟩⟩
    rintro (⟨y, hy, rfl⟩ | ⟨y, rfl, rfl⟩)
    · rw [negNatGame_succ, rightOpts_mk, Finset.mem_singleton] at hy
      rw [hy, ← nsmul_minusOne_eq_negNatGame n, ← succ_nsmul, ih]
    · rw [add_zero]
private theorem mem_rightOpts_nsmul_leftEndTwo :
    ∀ {k : ℕ} {z : AugGame}, z ∈ (k • leftEndTwo).rightOpts →
      ∃ k', k = k' + 1 ∧ z = k' • leftEndTwo + twoGame
  | 0, _, hz => by simp at hz
  | k + 1, _, hz => by
    rw [succ_nsmul, rightOpts_add, rightOpts_leftEndTwo, Finset.mem_union, Finset.mem_image,
      Finset.mem_image] at hz; rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨k', rfl, rfl⟩ := mem_rightOpts_nsmul_leftEndTwo hy
      exact ⟨k' + 1, rfl, by rw [succ_nsmul]; ac_rfl⟩
    · rw [Finset.mem_singleton.mp hy]; exact ⟨k, rfl, rfl⟩
private theorem isLeftEnd_J (n m : ℕ) : (n • minusOne + m • leftEndTwo).IsLeftEnd := by
  rw [isLeftEnd_iff_leftOpts, leftOpts_add, opts_nsmul_empty.1 (by simp [isLeftEnd_iff_leftOpts]),
    opts_nsmul_empty.1 leftEndTwo_isLeftEnd]; simp
private theorem isPlain_minusOne : minusOne.IsPlain := negNatGame_one ▸ negNatGame_isPlain 1
private theorem mem_rightOpts_succ_minusOne (n' : ℕ) :
    n' • minusOne ∈ ((n' + 1) • minusOne).rightOpts := by
  rw [nsmul_minusOne_eq_negNatGame, nsmul_minusOne_eq_negNatGame, negNatGame_succ, rightOpts_mk]
  exact Finset.mem_singleton_self _
private theorem winsLeft_posJ :
    ∀ (M : ℕ) (n k p q : ℕ), n + 3 * k + 2 * p + q ≤ M → k + 2 * p + q ≤ n →
      (n • minusOne + k • leftEndTwo + p • twoGame + q • one).winsLeft := by
  intro M; induction M with
  | zero => intro n k p q hM _; simp [show n = 0 ∧ k = 0 ∧ p = 0 ∧ q = 0 by omega]
  | succ M ih =>
    intro n k p q hM hbal
    have hNotRL (p' q' : ℕ) (hn1 : 1 ≤ n) (hbal' : k + 2 * p' + q' + 1 ≤ n)
        (hM' : n + 3 * k + 2 * p' + q' ≤ M) :
        ¬ (n • minusOne + k • leftEndTwo + p' • twoGame + q' • one).winsRight := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩; rw [winsRight_iff]; push Not
      have hP := (((isPlain_nsmul isPlain_minusOne (n' + 1)).add (isPlain_nsmul leftEndTwo_isPlain
        k)).add (isPlain_nsmul (natGame_isPlain 2) p')).add (isPlain_nsmul (natGame_isPlain 1) q')
      refine ⟨not_isRightEndLike_of_mem hP (mem_rightOpts_add_left <| mem_rightOpts_add_left <|
        mem_rightOpts_add_left <| mem_rightOpts_succ_minusOne n'), fun z hz ↦ ?_⟩
      rw [rightOpts_add, opts_nsmul_empty.2 (by simp [isRightEnd_iff_rightOpts]),
        Finset.image_empty, Finset.union_empty, Finset.mem_image] at hz; obtain ⟨w, hw, rfl⟩ := hz
      rw [rightOpts_add, opts_nsmul_empty.2 (isRightEnd_iff_rightOpts.mpr (rightOpts_natGame 2) :
        twoGame.IsRightEnd), Finset.image_empty, Finset.union_empty, Finset.mem_image] at hw
      obtain ⟨u, hu, rfl⟩ := hw; rw [rightOpts_add, Finset.mem_union, Finset.mem_image,
        Finset.mem_image] at hu
      rcases hu with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [nsmul_minusOne_eq_negNatGame (n' + 1), negNatGame_succ, rightOpts_mk,
          Finset.mem_singleton, ← nsmul_minusOne_eq_negNatGame n'] at hy
        subst hy; exact ih n' k p' q' (by omega) (by omega)
      · obtain ⟨k', rfl, rfl⟩ := mem_rightOpts_nsmul_leftEndTwo hy
        rw [show (n' + 1) • minusOne + (k' • leftEndTwo + twoGame) + p' • twoGame + q' • one =
          (n' + 1) • minusOne + k' • leftEndTwo + (p' + 1) • twoGame + q' • one by
          change _ = (n' + 1) • minusOne + k' • leftEndTwo + (p' • twoGame + twoGame) + q' • one
          ac_rfl]
        exact ih (n' + 1) k' (p' + 1) q' (by omega) (by omega)
    cases q with
    | zero => cases p with
      | zero => rw [zero_nsmul, zero_nsmul, add_zero, add_zero, winsLeft_iff]
                exact .inl (isLeftEnd_J n k).isLeftEndLike
      | succ p' =>
        rw [winsLeft_iff]; right; refine ⟨_, ?_, hNotRL p' 1 (by omega) (by omega) (by omega)⟩
        rw [show n • minusOne + k • leftEndTwo + (p' + 1) • twoGame + (0 : ℕ) • one =
            (n • minusOne + k • leftEndTwo + p' • twoGame) + twoGame by
            rw [zero_nsmul, add_zero, succ_nsmul]; ac_rfl,
          show n • minusOne + k • leftEndTwo + p' • twoGame + (1 : ℕ) • one =
            (n • minusOne + k • leftEndTwo + p' • twoGame) + one by rw [one_nsmul]]
        exact mem_leftOpts_add_right
          (by change natGame 1 ∈ (natGame 2).leftOpts; rw [natGame_succ, leftOpts_mk]; simp)
    | succ q' =>
      rw [winsLeft_iff]; right; refine ⟨_, ?_, hNotRL p q' (by omega) (by omega) (by omega)⟩
      rw [show n • minusOne + k • leftEndTwo + p • twoGame + (q' + 1) • one =
        (n • minusOne + k • leftEndTwo + p • twoGame + q' • one) + one by rw [succ_nsmul]; ac_rfl]
      have h01 := mem_leftOpts_add_right (G := n • minusOne + k • leftEndTwo + p • twoGame +
        q' • one) (by rw [leftOpts_one]; exact Finset.mem_singleton_self 0)
      rwa [add_zero] at h01
/-- Outcome on $\mathcal{J}$: `n • minusOne + m • leftEndTwo` has `.L` if `m < n`, else `.N`. -/
theorem outcome_nsmul_minusOne_add_leftEndTwo (n m : ℕ) :
    (n • minusOne + m • leftEndTwo).outcome =
      if m < n then MisereOutcome.L else MisereOutcome.N := by
  have hWinL : (n • minusOne + m • leftEndTwo).winsLeft :=
    winsLeft_iff.mpr (.inl (isLeftEnd_J n m).isLeftEndLike)
  split_ifs with hlt
  · rw [outcome_eq_L_or_N.1]; refine ⟨hWinL, ?_⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩; rw [winsRight_iff]; push Not
    have hP := (isPlain_nsmul isPlain_minusOne (n' + 1)).add (isPlain_nsmul leftEndTwo_isPlain m)
    refine ⟨not_isRightEndLike_of_mem hP (mem_rightOpts_add_left
      (mem_rightOpts_succ_minusOne n')), fun z hz ↦ ?_⟩
    rw [rightOpts_add, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hz
    rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [nsmul_minusOne_eq_negNatGame (n' + 1), negNatGame_succ, rightOpts_mk,
        Finset.mem_singleton, ← nsmul_minusOne_eq_negNatGame n'] at hy
      subst hy; exact winsLeft_iff.mpr (.inl (isLeftEnd_J n' m).isLeftEndLike)
    · obtain ⟨m', rfl, rfl⟩ := mem_rightOpts_nsmul_leftEndTwo hy
      have hpos := winsLeft_posJ ((n' + 1) + 3 * m' + 2) (n' + 1) m' 1 0 (le_refl _) (by omega)
      rwa [one_nsmul, zero_nsmul, add_zero, add_assoc] at hpos
  · rw [outcome_eq_L_or_N.2]; refine ⟨hWinL, ?_⟩; cases m with
    | zero => rw [show n = 0 by omega, zero_nsmul, zero_nsmul, add_zero]; exact winsRight_zero
    | succ m' =>
      rw [winsRight_iff]; right
      have hy : m' • leftEndTwo + twoGame ∈ ((m' + 1) • leftEndTwo).rightOpts := by
        rw [succ_nsmul]; exact mem_rightOpts_add_right
          (by rw [rightOpts_leftEndTwo]; exact Finset.mem_singleton_self twoGame)
      refine ⟨n • minusOne + (m' • leftEndTwo + twoGame), mem_rightOpts_add_right hy, ?_⟩
      have hb : (n • minusOne).formalBirthday = n := by
        rw [nsmul_minusOne_eq_negNatGame, negNatGame_formalBirthday]
      have hnot := not_winsLeft_add_nsmul_add_natSum leftEndTwo_isLeftEnd (le_refl 2)
        (by rw [rightOpts_leftEndTwo]; exact Finset.mem_singleton_self _)
        (n + 2 + 3 * m') (n • minusOne) m' [2]
        (by rw [hb]; simp [natWeight]) (by simp [natWeight]) (by rw [hb]; simp [natWeight]; omega)
      rwa [natSum, natSum, add_zero, add_assoc] at hnot
private theorem add_nsmul_minusOne_leftEndTwo (a b c d : ℕ) :
    (a • minusOne + b • leftEndTwo) + (c • minusOne + d • leftEndTwo) =
      (a + c) • minusOne + (b + d) • leftEndTwo := by rw [add_nsmul, add_nsmul]; ac_rfl
/-- Equivalence modulo `monoidJ` between combinations of `minusOne` and `leftEndTwo` is
characterized by the integer difference `(n : ℤ) - m`. -/
theorem nsmul_minusOne_add_leftEndTwo_equiv_iff (n₁ m₁ n₂ m₂ : ℕ) :
    MisereEquiv monoidJ (n₁ • minusOne + m₁ • leftEndTwo) (n₂ • minusOne + m₂ • leftEndTwo) ↔
      (n₁ : ℤ) - m₁ = (n₂ : ℤ) - m₂ := by
  constructor
  · intro hEq; by_contra hne
    have hsep (a₁ b₁ a₂ b₂ : ℕ) (hlt : a₂ + b₁ < a₁ + b₂)
        (hLE : MisereLE monoidJ (a₂ • minusOne + b₂ • leftEndTwo)
          (a₁ • minusOne + b₁ • leftEndTwo)) : False := by
      have hout := hLE ((b₁ + 1) • minusOne + a₁ • leftEndTwo) ⟨b₁ + 1, a₁, by omega, rfl⟩
      rw [add_nsmul_minusOne_leftEndTwo, add_nsmul_minusOne_leftEndTwo,
        outcome_nsmul_minusOne_add_leftEndTwo, outcome_nsmul_minusOne_add_leftEndTwo,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : b₁ + a₁ < a₁ + (b₁ + 1)) h),
        ite_eq_right_iff.mpr (fun h ↦ by omega)] at hout; revert hout; decide
    rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [hsep n₂ m₂ n₁ m₁ (by omega) hEq.1, hsep n₁ m₁ n₂ m₂ (by omega) hEq.2]
  · intro hdiff; have hsum : ∀ X ∈ monoidJ, ((n₁ • minusOne + m₁ • leftEndTwo) + X).outcome =
        ((n₂ • minusOne + m₂ • leftEndTwo) + X).outcome := fun X ⟨a, b, _, hX⟩ ↦ by
      rw [hX, add_nsmul_minusOne_leftEndTwo, add_nsmul_minusOne_leftEndTwo,
        outcome_nsmul_minusOne_add_leftEndTwo, outcome_nsmul_minusOne_add_leftEndTwo]
      simp only [show (m₁ + b < n₁ + a) ↔ (m₂ + b < n₂ + a) by omega]
    exact ⟨fun X hX ↦ by rw [hsum X hX], fun X hX ↦ by rw [hsum X hX]⟩
/-- `n • minusOne + m • leftEndTwo ≡[monoidJ] 0` if and only if `n = m`. -/
theorem nsmul_minusOne_add_leftEndTwo_equiv_zero_iff (n m : ℕ) :
    MisereEquiv monoidJ (n • minusOne + m • leftEndTwo) 0 ↔ n = m := by
  have h0 : (0 : AugGame) = (0 : ℕ) • minusOne + (0 : ℕ) • leftEndTwo := by simp
  rw [h0, nsmul_minusOne_add_leftEndTwo_equiv_iff]; omega
private theorem id_monoidJ_equiv_zero : MisereEquiv monoidJ (minusOne + leftEndTwo) 0 := by
  rw [show minusOne + leftEndTwo = (1 : ℕ) • minusOne + (1 : ℕ) • leftEndTwo by
    rw [one_nsmul, one_nsmul], nsmul_minusOne_add_leftEndTwo_equiv_zero_iff]
/-- $\mathcal{J}$ (`monoidJ`) is a monoid of games with identity `minusOne + leftEndTwo`. -/
theorem isGameMonoid_monoidJ : IsGameMonoid monoidJ :=
  isGameMonoid_def.mpr ⟨fun _ ⟨n, m, _, h⟩ ↦ h ▸ (isPlain_nsmul isPlain_minusOne n).add
      (isPlain_nsmul leftEndTwo_isPlain m),
    fun _ ⟨n₁, m₁, _, h₁⟩ _ ⟨n₂, m₂, _, h₂⟩ ↦ ⟨n₁ + n₂, m₁ + m₂, by omega,
      h₁ ▸ h₂ ▸ add_nsmul_minusOne_leftEndTwo n₁ m₁ n₂ m₂⟩,
    minusOne + leftEndTwo, ⟨1, 1, by omega, by rw [one_nsmul, one_nsmul]⟩, id_monoidJ_equiv_zero⟩
/-- $\mathcal{J}$ (`monoidJ`) is Left weak. -/
theorem isLeftWeak_monoidJ : IsLeftWeak monoidJ :=
  thm_weakening_game isGameMonoid_monoidJ leftEndTwo_mem_monoidJ
/-- Commutative monoid instance on `MonoidQuot monoidJ`. -/
@[instance_reducible]
noncomputable instance instCommMonoidMonoidQuotJ : CommMonoid (MonoidQuot monoidJ) where
  one := toMonoidQuot (minusOne + leftEndTwo)
    (mem_monoidJ_iff.mpr ⟨1, 1, by omega, by rw [one_nsmul, one_nsmul]⟩)
  mul := Quotient.lift₂ (fun (x y : {G : AugGame // G ∈ monoidJ}) ↦ toMonoidQuot (x.1 + y.1)
      (isGameMonoid_monoidJ.additive x.1 x.2 y.1 y.2))
    (fun _ y₁ x₂ _ hx hy ↦ Quotient.sound <| misereEquiv_trans
      (misereEquiv_add_right isGameMonoid_monoidJ.additive y₁.2 hx)
      (misereEquiv_add_left isGameMonoid_monoidJ.additive x₂.2 hy))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z ↦ Quotient.sound
    (by change MisereEquiv monoidJ ((x.1 + y.1) + z.1) (x.1 + (y.1 + z.1))
        rw [add_assoc]; exact misereEquiv_refl monoidJ _)
  one_mul a := Quotient.inductionOn a fun x ↦ Quotient.sound
    (by change MisereEquiv monoidJ ((minusOne + leftEndTwo) + x.1) x.1
        simpa using misereEquiv_add_right isGameMonoid_monoidJ.additive x.2 id_monoidJ_equiv_zero)
  mul_one a := Quotient.inductionOn a fun x ↦ Quotient.sound
    (by change MisereEquiv monoidJ (x.1 + (minusOne + leftEndTwo)) x.1
        simpa using misereEquiv_add_left isGameMonoid_monoidJ.additive x.2 id_monoidJ_equiv_zero)
  mul_comm a b := Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound
    (by change MisereEquiv monoidJ (x.1 + y.1) (y.1 + x.1)
        rw [add_comm]; exact misereEquiv_refl monoidJ _)
private noncomputable def monoidJWeight (G : AugGame) (hG : G ∈ monoidJ) : ℤ :=
  (hG.choose : ℤ) - (hG.choose_spec.choose : ℤ)
private theorem monoidJWeight_eq {n m : ℕ} {G : AugGame} (hG : G ∈ monoidJ)
    (hEq : G = n • minusOne + m • leftEndTwo) : monoidJWeight G hG = (n : ℤ) - (m : ℤ) :=
  (nsmul_minusOne_add_leftEndTwo_equiv_iff _ _ _ _).mp
    (by rw [← hG.choose_spec.choose_spec.2, hEq]; exact misereEquiv_refl _ _)
private noncomputable def intToMonoidJ (z : Multiplicative ℤ) : MonoidQuot monoidJ :=
  let k : ℤ := Multiplicative.toAdd z
  if 0 ≤ k then toMonoidQuot ((k.toNat + 1) • minusOne + (1 : ℕ) • leftEndTwo)
    ⟨k.toNat + 1, 1, by omega, rfl⟩
  else toMonoidQuot ((1 : ℕ) • minusOne + ((-k).toNat + 1) • leftEndTwo)
    ⟨1, (-k).toNat + 1, by omega, rfl⟩
/-- Explicit isomorphism `MonoidQuot monoidJ ≃* Multiplicative ℤ` (`J / ≡ ≅ ℤ`). -/
noncomputable def monoidQuotJMulEquivInt : MonoidQuot monoidJ ≃* Multiplicative ℤ where
  toFun := Quotient.lift (fun (x : {G : AugGame // G ∈ monoidJ}) ↦
      Multiplicative.ofAdd (monoidJWeight x.1 x.2))
    (fun x y (hxy : MisereEquiv monoidJ x.1 y.1) ↦ by
      have hx := x.2.choose_spec.choose_spec.2; have hy := y.2.choose_spec.choose_spec.2
      rw [monoidJWeight_eq x.2 hx, monoidJWeight_eq y.2 hy, hx, hy] at *
      exact congrArg Multiplicative.ofAdd
        ((nsmul_minusOne_add_leftEndTwo_equiv_iff _ _ _ _).mp hxy))
  invFun := intToMonoidJ
  left_inv a := Quotient.inductionOn a fun x ↦ by
    obtain ⟨n, m, _, hx⟩ := x.2
    change intToMonoidJ (Multiplicative.ofAdd (monoidJWeight x.1 x.2)) = _
    rw [monoidJWeight_eq x.2 hx]; dsimp [intToMonoidJ]; split_ifs <;> (
      refine Quotient.sound ?_; change MisereEquiv monoidJ _ x.1
      rw [hx, nsmul_minusOne_add_leftEndTwo_equiv_iff]; omega)
  right_inv z := by
    set k : ℤ := Multiplicative.toAdd z; dsimp [intToMonoidJ]; split_ifs with hk <;> (
      change Multiplicative.ofAdd (monoidJWeight _ _) = z
      rw [monoidJWeight_eq _ rfl, show ((_ : ℕ) : ℤ) - ((_ : ℕ) : ℤ) = k by omega]
      exact ofAdd_toAdd z)
  map_mul' a b := Quotient.inductionOn₂ a b fun x y ↦ by
    have hx := x.2.choose_spec.choose_spec.2; have hy := y.2.choose_spec.choose_spec.2
    have hsum : x.1 + y.1 = (x.2.choose + y.2.choose) • minusOne +
        (x.2.choose_spec.choose + y.2.choose_spec.choose) • leftEndTwo := by
      rw [← add_nsmul_minusOne_leftEndTwo, ← hx, ← hy]
    change Multiplicative.ofAdd (monoidJWeight (x.1 + y.1)
        (isGameMonoid_monoidJ.additive x.1 x.2 y.1 y.2)) =
      Multiplicative.ofAdd (monoidJWeight x.1 x.2) * Multiplicative.ofAdd (monoidJWeight y.1 y.2)
    rw [monoidJWeight_eq _ hsum, monoidJWeight_eq x.2 hx, monoidJWeight_eq y.2 hy, ← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (by omega)
/-- Every element of $\mathcal{J}$ is $\mathcal{J}$-invertible (`invSet monoidJ = monoidJ`). -/
theorem invSet_monoidJ : invSet monoidJ = monoidJ := by
  ext G; rw [mem_invSet_iff]; refine ⟨fun h ↦ h.1, fun hG ↦ ⟨hG, ?_⟩⟩
  obtain ⟨n, m, _, rfl⟩ := hG; rw [isMisereInvertible_iff]
  refine ⟨(m + 1) • minusOne + (n + 1) • leftEndTwo, ⟨m + 1, n + 1, by omega, rfl⟩, ?_⟩
  rw [add_nsmul_minusOne_leftEndTwo, show n + (m + 1) = m + (n + 1) by omega]
  exact (nsmul_minusOne_add_leftEndTwo_equiv_zero_iff _ _).mpr rfl
/-- The Left weak monoid $\mathcal{J}$ is *not* reduced (`minusOne ∈ invSet monoidJ`). -/
theorem not_isReducedSet_monoidJ : ¬ IsReducedSet monoidJ := by
  rw [isReducedSet_iff]; intro hRed
  have hm : minusOne ∈ invSet monoidJ := by rw [invSet_monoidJ]; exact minusOne_mem_monoidJ
  have hEq0 := hRed minusOne minusOne_mem_monoidJ (mem_invSet_iff.mp hm).2
  rw [show minusOne = (1 : ℕ) • minusOne + (0 : ℕ) • leftEndTwo by
    rw [one_nsmul, zero_nsmul, add_zero], nsmul_minusOne_add_leftEndTwo_equiv_zero_iff] at hEq0
  omega
/-- $\mathcal{J}$ does not have the conjugate property (`conjInvSet monoidJ = ∅ ≠ invSet _`). -/
theorem not_hasConjugateProperty_monoidJ : ¬ HasConjugateProperty monoidJ := by
  rw [hasConjugateProperty_iff]; intro hConj
  have hm : minusOne ∈ invSet monoidJ := by rw [invSet_monoidJ]; exact minusOne_mem_monoidJ
  have h0 : minusOne = 0 := (cor_left_end_invert isGameMonoid_monoidJ leftEndTwo_mem_monoidJ).2
    minusOne (mem_conjInvSet_iff.mpr ⟨minusOne_mem_monoidJ, hConj _ minusOne_mem_monoidJ
      (mem_invSet_iff.mp hm).2⟩)
  have hmem : (0 : AugGame) ∈ minusOne.rightOpts := by rw [rightOpts_minusOne]; simp
  rw [h0, rightOpts_zero] at hmem; simp at hmem
/-- In $\mathcal{J}$, $1 + \overline{1} \not\equiv_{\mathcal{J}} 0$. -/
theorem not_misereEquiv_monoidJ_one_add_minusOne : ¬ MisereEquiv monoidJ (one + minusOne) 0 :=
  fun hEq ↦ not_isLeftEndLike_of_mem ((natGame_one ▸ natGame_isPlain 1).add isPlain_minusOne)
    (mem_leftOpts_add_left (by rw [leftOpts_one]; exact Finset.mem_singleton_self 0))
    ((isLeftWeak_monoidJ (one + minusOne)).mp (isLeftStrong_of_misereLE hEq.1 isLeftEndLike_zero))
/-- In $\mathcal{J}$, `leftEndTwo + conj leftEndTwo` is not equivalent to `0`. -/
theorem not_misereEquiv_monoidJ_leftEndTwo_add_conj :
    ¬ MisereEquiv monoidJ (leftEndTwo + conj leftEndTwo) 0 := fun hEq ↦
  not_isLeftEndLike_of_mem (leftEndTwo_isPlain.add leftEndTwo_isPlain.conj)
    (mem_leftOpts_add_right (by rw [leftOpts_conj, rightOpts_leftEndTwo]
                                exact Finset.mem_image_of_mem conj (Finset.mem_singleton_self _)))
    ((isLeftWeak_monoidJ (leftEndTwo + conj leftEndTwo)).mp
      (isLeftStrong_of_misereLE hEq.1 isLeftEndLike_zero))

end Papers.arxiv_2410_06924
