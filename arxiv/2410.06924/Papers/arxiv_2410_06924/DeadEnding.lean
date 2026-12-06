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

public import Papers.arxiv_2410_06924.Invertibility

import Mathlib.Tactic.Linarith

/-!
# Dead-Ending Invertibility Characterization (`arXiv:2410.06924`, Section 3)

Formalization of the Milley–Renault dead-ending invertibility characterization restated in
Section 3 of Davies & Yadav, *"Invertibility in the Misère Multiverse"* (`arXiv:2410.06924`,
DOI `10.37236/13504`), under standard Lean axioms:

- `Papers.«arxiv-2410.06924».thm_deadEnding_invertible`: a dead-ending game
  `G ∈ MisereUniverse.deadEnding` is $\mathcal{E}$-invertible if and only if no subposition of
  `simplestForm MisereUniverse.deadEnding G` has outcome `MisereOutcome.P`.
-/

public section

namespace Papers.arxiv_2410_06924

open SetTheory SetTheory.AugGame

private theorem outcome_le_iff {G H : AugGame} : G.outcome ≤ H.outcome ↔
    (G.winsLeft → H.winsLeft) ∧ (H.winsRight → G.winsRight) := by
  rw [outcome_le_outcome_iff, outcomeL_le_outcomeL_iff, outcomeR_le_outcomeR_iff]
private theorem isLeftEndLike_iff {G : AugGame} :
    G.IsLeftEndLike ↔ G.leftOpts = ∅ ∨ G.hasLeftTomb = true := isLeftEndLike_iff_empty_or_tomb G
private theorem isRightEndLike_iff {G : AugGame} : G.IsRightEndLike ↔
    G.rightOpts = ∅ ∨ G.hasRightTomb = true := isRightEndLike_iff_empty_or_tomb G
private theorem outcome_wins_iff {G : AugGame} :
    (G.outcome = .L ↔ G.winsLeft ∧ ¬ G.winsRight) ∧
    (G.outcome = .R ↔ ¬ G.winsLeft ∧ G.winsRight) ∧
    (G.outcome = .N ↔ G.winsLeft ∧ G.winsRight) ∧
    (G.outcome = .P ↔ ¬ G.winsLeft ∧ ¬ G.winsRight) := by
  have h1 := @outcome_le_iff 0 G; have h2 := @outcome_le_iff G 0; rw [outcome_zero] at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases h : G.outcome <;>
    simp [h, winsLeft_zero, winsRight_zero] at h1 h2 ⊢ <;> tauto
private theorem mem_leftOpts_add_left {G H x : AugGame} (hx : x ∈ G.leftOpts) :
    x + H ∈ (G + H).leftOpts :=
  leftOpts_add G H ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
private theorem mem_leftOpts_add_right {G H x : AugGame} (hx : x ∈ H.leftOpts) :
    G + x ∈ (G + H).leftOpts :=
  leftOpts_add G H ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
private theorem mem_rightOpts_add_left {G H y : AugGame} (hy : y ∈ G.rightOpts) :
    y + H ∈ (G + H).rightOpts :=
  rightOpts_add G H ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
private theorem mem_rightOpts_add_right {G H y : AugGame} (hy : y ∈ H.rightOpts) :
    G + y ∈ (G + H).rightOpts :=
  rightOpts_add G H ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
private theorem mem_leftOpts_add {G H u : AugGame} : u ∈ (G + H).leftOpts ↔
    (∃ a ∈ G.leftOpts, u = a + H) ∨ (∃ b ∈ H.leftOpts, u = G + b) := by
  simp only [leftOpts_add, Finset.mem_union, Finset.mem_image, eq_comm]
private theorem mem_rightOpts_add {G H u : AugGame} : u ∈ (G + H).rightOpts ↔
    (∃ a ∈ G.rightOpts, u = a + H) ∨ (∃ b ∈ H.rightOpts, u = G + b) := by
  simp only [rightOpts_add, Finset.mem_union, Finset.mem_image, eq_comm]
private theorem winsLeft_of_opt {G x : AugGame} (hx : x ∈ G.leftOpts) (hn : ¬ x.winsRight) :
    G.winsLeft := winsLeft_iff.mpr (Or.inr ⟨x, hx, hn⟩)
private theorem winsRight_of_opt {G y : AugGame} (hy : y ∈ G.rightOpts) (hn : ¬ y.winsLeft) :
    G.winsRight := winsRight_iff.mpr (Or.inr ⟨y, hy, hn⟩)
private theorem not_winsLeft_iff {G : AugGame} : ¬ G.winsLeft ↔
    ¬ G.IsLeftEndLike ∧ ∀ x ∈ G.leftOpts, x.winsRight := by rw [winsLeft_iff]; push Not; rfl
private theorem not_winsRight_iff {G : AugGame} : ¬ G.winsRight ↔
    ¬ G.IsRightEndLike ∧ ∀ y ∈ G.rightOpts, y.winsLeft := by rw [winsRight_iff]; push Not; rfl
private theorem not_isLeftEndLike_of_plain {G : AugGame} (hP : G.IsPlain) :
    ¬ G.IsLeftEndLike ↔ G.leftOpts.Nonempty := by
  rw [isLeftEndLike_iff, (isPlain_iff.mp hP).1, Finset.nonempty_iff_ne_empty]; simp
private theorem not_isRightEndLike_of_plain {G : AugGame} (hP : G.IsPlain) :
    ¬ G.IsRightEndLike ↔ G.rightOpts.Nonempty := by
  rw [isRightEndLike_iff, (isPlain_iff.mp hP).2.1, Finset.nonempty_iff_ne_empty]; simp
private theorem eq_zero_of_plain_opts {G : AugGame} (hP : G.IsPlain) (hL : G.leftOpts = ∅)
    (hR : G.rightOpts = ∅) : G = 0 := AugGame.ext (hL.trans leftOpts_zero.symm)
  (hR.trans rightOpts_zero.symm) ((isPlain_iff.mp hP).1.trans hasLeftTomb_zero.symm)
  ((isPlain_iff.mp hP).2.1.trans hasRightTomb_zero.symm)
private theorem isPlain_one_local : one.IsPlain := by rw [one_def, isPlain_mk_iff]; simp
private theorem isPlain_minusOne_local : minusOne.IsPlain := conj_one ▸ isPlain_one_local.conj
private theorem conj_nsmul (G : AugGame) : ∀ n : ℕ, conj (n • G) = n • conj G
  | 0 => by simp | n + 1 => by simp [succ_nsmul, conj_add, conj_nsmul G n]
private theorem conj_add_conj_self (G : AugGame) : conj (G + conj G) = G + conj G := by
  rw [conj_add, conj_conj, add_comm]

/-! ### 4b. Dead-Ending Characterization ($\mathcal{E}^\times$) -/

private noncomputable abbrev DE : MisereUniverse := MisereUniverse.deadEnding
private theorem de_r_l_empty {X y : AugGame} (hX : X ∈ DE) (hXL : X.leftOpts = ∅)
    (hy : y ∈ X.rightOpts) : y.leftOpts = ∅ :=
  (MisereUniverse.isDeadEnding_iff.mp (MisereUniverse.mem_deadEnding_iff.mp hX)).2.1 hXL y hy
private theorem winsRight_plain_cases {A : AugGame} (hA : A.IsPlain) (hw : A.winsRight) :
    A.rightOpts = ∅ ∨ ∃ y ∈ A.rightOpts, ¬ y.winsLeft := by
  rcases (winsRight_iff.trans (or_congr_left isRightEndLike_iff)).mp hw with (h0 | hT) | h
  exacts [Or.inl h0, by rw [(isPlain_iff.mp hA).2.1] at hT; simp at hT, Or.inr h]
private theorem de_rightEnd_not_winsLeft {Z : AugGame} (hZ : Z ∈ DE) (hZR : Z.rightOpts = ∅)
    (hne : Z ≠ 0) : ¬ Z.winsLeft := by
  have hZD := MisereUniverse.isDeadEnding_iff.mp (MisereUniverse.mem_deadEnding_iff.mp hZ)
  rw [not_winsLeft_iff, not_isLeftEndLike_of_plain hZD.1]
  exact ⟨Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hne (eq_zero_of_plain_opts hZD.1 h0 hZR),
    fun x hx ↦ winsRight_iff.mpr (Or.inl (isRightEndLike_iff.mpr (Or.inl (hZD.2.2.1 hZR x hx))))⟩
private theorem de_leftEnd_not_winsRight {Z : AugGame} (hZ : Z ∈ DE) (hZL : Z.leftOpts = ∅)
    (hne : Z ≠ 0) : ¬ Z.winsRight := by
  rw [← winsLeft_conj_iff]; exact de_rightEnd_not_winsLeft (DE.conj_mem hZ) (by simp [hZL])
    fun hc0 ↦ hne (by simpa [conj_conj] using congrArg conj hc0)

private noncomputable def waitDead : ℕ → AugGame
  | 0 => 0 | n + 1 => mk ∅ {0, waitDead n} false false
private theorem waitDead_mem : ∀ n : ℕ, waitDead n ∈ DE
  | 0 => DE.zero_mem
  | n + 1 => by
    rw [waitDead, MisereUniverse.mem_deadEnding_iff, MisereUniverse.isDeadEnding_iff]
    refine ⟨isPlain_mk_iff.mpr ⟨rfl, rfl, by simp, fun y hy ↦ (Finset.mem_insert.mp hy).elim
      (· ▸ isPlain_zero) (fun h ↦ Finset.mem_singleton.mp h ▸ DE.plain_mem (waitDead_mem n))⟩,
      ?_, by simp, by simp, fun y hy ↦ by
        rcases Finset.mem_insert.mp (rightOpts_mk _ _ _ _ ▸ hy) with rfl | h
        · exact MisereUniverse.isDeadEnding_zero
        · exact Finset.mem_singleton.mp h ▸ MisereUniverse.mem_deadEnding_iff.mp (waitDead_mem n)⟩
    intro _ y hy; rcases Finset.mem_insert.mp (rightOpts_mk _ _ _ _ ▸ hy) with rfl | h
    · exact leftOpts_zero
    · rw [Finset.mem_singleton.mp h]; cases n <;> simp [waitDead]

private theorem not_outcome_P_of_isLeftStrong_deadEnding {H : AugGame}
    (hH : HasExpansion DE H) (hStrong : IsLeftStrong DE (H + conj H)) : H.outcome ≠ .P := by
  have hLose : ∀ (N : ℕ) (A B : AugGame) (n : ℕ), A.formalBirthday + B.formalBirthday + n ≤ N →
      A ∈ DE → B ∈ DE → ¬ A.winsLeft → ¬ B.winsLeft →
      A.formalBirthday + B.formalBirthday + 1 ≤ n → ¬ (A + B + waitDead n).winsLeft := by
    intro N; induction N using Nat.strong_induction_on with | ind N ih =>
    intro A B n hN hA hB hnA hnB hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [not_winsLeft_iff]
    refine ⟨fun h ↦ hnA (winsLeft_iff.mpr (Or.inl (isLeftEndLike_add.mp
      (isLeftEndLike_add.mp h).1).1)), fun u hu ↦ ?_⟩
    have hSide P Q k (hPQ : P.formalBirthday + Q.formalBirthday + (k + 1) ≤ N) (hP : P ∈ DE)
        (hQ : Q ∈ DE) (hnP : ¬ P.winsLeft) (hnQ : ¬ Q.winsLeft)
        (hkb : P.formalBirthday + Q.formalBirthday + 1 ≤ k + 1)
        pL (hpL : pL ∈ P.leftOpts) : (pL + Q + waitDead (k + 1)).winsRight := by
      have hpLD := DE.leftOpts_mem hP hpL
      rcases winsRight_plain_cases (DE.plain_mem hpLD)
          (by_contra fun hnr ↦ hnP (winsLeft_of_opt hpL hnr)) with hpR | ⟨pLR, hpLR, hnpLR⟩
      · by_cases hp0 : pL = 0
        · subst hp0; exact winsRight_of_opt (mem_rightOpts_add_right (by
            rw [waitDead, rightOpts_mk]; exact Finset.mem_insert_self _ _)) (by simpa using hnQ)
        · have := formalBirthday_lt_of_mem_left hpL
          exact winsRight_of_opt (mem_rightOpts_add_right (by rw [waitDead, rightOpts_mk]; simp))
            (ih _ (by omega) pL Q k (le_refl _) hpLD hQ
              (de_rightEnd_not_winsLeft hpLD hpR hp0) hnQ (by omega))
      · have := lt_trans (formalBirthday_lt_of_mem_right hpLR) (formalBirthday_lt_of_mem_left hpL)
        exact winsRight_of_opt (mem_rightOpts_add_left (mem_rightOpts_add_left hpLR))
          (ih _ (by omega) pLR Q (k + 1) (le_refl _) (DE.rightOpts_mem hpLD hpLR) hQ hnpLR hnQ
            (by omega))
    rcases mem_leftOpts_add.mp hu with ⟨v, hv, rfl⟩ | ⟨w, hw, _⟩
    · rcases mem_leftOpts_add.mp hv with ⟨aL, haL, rfl⟩ | ⟨bL, hbL, rfl⟩
      · exact hSide A B m hN hA hB hnA hnB hn aL haL
      · rw [show A + bL + waitDead (m + 1) = bL + A + waitDead (m + 1) by ac_rfl]
        exact hSide B A m (by omega) hB hA hnB hnA (by omega) bL hbL
    · simp [waitDead] at hw
  intro hP; obtain ⟨H', hH'E, hEq⟩ := equiv_mem_of_hasExpansion hH
  have hStrong' :=
    (isLeftStrong_congr (add_conj_congr_equiv hH (hasExpansion_of_mem hH'E) hEq)).mp hStrong
  have h0 := hEq.1 0 DE.zero_mem; have h1 := hEq.2 0 DE.zero_mem
  simp only [add_zero, hP] at h0 h1
  have hOut' := outcome_wins_iff.2.2.2.mp (le_antisymm h0 h1)
  let n := H'.formalBirthday + (conj H').formalBirthday + 1
  have hWL : (waitDead n).IsLeftEndLike := isLeftEndLike_iff.mpr (Or.inl (by simp [n, waitDead]))
  exact hLose _ H' (conj H') n (le_refl _) hH'E (DE.conj_mem hH'E) hOut'.1
    (by rw [winsLeft_conj_iff]; exact hOut'.2) (le_refl _)
    (hStrong' (waitDead n) (waitDead_mem n) hWL)

private def NoPSubpos (G : AugGame) : Prop :=
  ∀ G', IsSubposition G' G → G'.outcome ≠ .P
private theorem outcome_conj_eq_L_iff {G : AugGame} :
    (conj G).outcome = .L ↔ G.outcome = .R := by
  rw [outcome_wins_iff.1, outcome_wins_iff.2.1, winsLeft_conj_iff, winsRight_conj_iff, and_comm]
private theorem outcome_R_of_noP {G : AugGame} (hG : NoPSubpos G) (hn : ¬ G.winsLeft) :
    G.outcome = .R := outcome_wins_iff.2.1.mpr ⟨hn, by_contra fun hr ↦
  hG G (isSubposition_refl G) (outcome_wins_iff.2.2.2.mpr ⟨hn, hr⟩)⟩
private theorem isSubposition_conj_iff {G G' : AugGame} :
    IsSubposition G' (conj G) ↔ IsSubposition (conj G') G := by
  have hAux : ∀ A B, IsSubposition B (conj A) → IsSubposition (conj B) A := fun A ↦ by
    induction A using AugGame.inductionOn with | h A ihL ihR =>
    intro B hBA; rcases isSubposition_iff.mp hBA with rfl | ⟨x, hx, h⟩ | ⟨y, hy, h⟩
    · rw [conj_conj]; exact isSubposition_refl _
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (leftOpts_conj A ▸ hx)
      exact IsSubposition.of_mem_right hy (ihR y hy B h)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (rightOpts_conj A ▸ hy)
      exact IsSubposition.of_mem_left hx (ihL x hx B h)
  exact ⟨hAux G G', fun h ↦ by
    have h1 := hAux (conj G) (conj G') (by rw [conj_conj]; exact h); rwa [conj_conj] at h1⟩
private theorem noPSubpos_conj {G : AugGame} (h : NoPSubpos G) : NoPSubpos (conj G) :=
  fun G' hsub hP ↦ h (conj G') (isSubposition_conj_iff.mp hsub) <| by
    rw [outcome_wins_iff.2.2.2, winsLeft_conj_iff, winsRight_conj_iff, and_comm]
    exact outcome_wins_iff.2.2.2.mp hP

private theorem de_add_leftEnd_wins :
    ∀ (N : ℕ) (A X : AugGame), A.formalBirthday + X.formalBirthday ≤ N → A ∈ DE → NoPSubpos A →
      X ∈ DE → X.leftOpts = ∅ →
      (A.winsLeft → (A + X).winsLeft) ∧ (¬ A.winsRight → ¬ (A + X).winsRight) := by
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro A X hN hAE hAP hXE hXL; refine ⟨fun hAW ↦ ?_, fun hnAR ↦ ?_⟩
  · rcases winsLeft_iff.mp hAW with hAE' | ⟨aL, haL, hnaLR⟩
    · exact winsLeft_iff.mpr
        (Or.inl (isLeftEndLike_add.mpr ⟨hAE', isLeftEndLike_iff.mpr (Or.inl hXL)⟩))
    · have := formalBirthday_lt_of_mem_left haL
      exact winsLeft_of_opt (mem_leftOpts_add_left haL) ((ih _ (by omega) aL X (le_refl _)
        (DE.leftOpts_mem hAE haL) (fun _ hs ↦ hAP _ (.of_mem_left haL hs)) hXE hXL).2 hnaLR)
  · rw [not_winsRight_iff]
    refine ⟨fun h ↦ hnAR (winsRight_iff.mpr (Or.inl (isRightEndLike_add.mp h).1)), fun u hu ↦ ?_⟩
    rcases mem_rightOpts_add.mp hu with ⟨aR, haR, rfl⟩ | ⟨xR, hxR, rfl⟩
    · have := formalBirthday_lt_of_mem_right haR
      exact (ih _ (by omega) aR X (le_refl _) (DE.rightOpts_mem hAE haR)
        (fun _ hs ↦ hAP _ (.of_mem_right haR hs)) hXE hXL).1
        (by_contra fun hnL ↦ hnAR (winsRight_of_opt haR hnL))
    · have := formalBirthday_lt_of_mem_right hxR
      exact (ih _ (by omega) A xR (le_refl _) hAE hAP (DE.rightOpts_mem hXE hxR)
        (de_r_l_empty hXE hXL hxR)).1 (by_contra fun hnAL ↦
          hAP A (isSubposition_refl A) (outcome_wins_iff.2.2.2.mpr ⟨hnAL, hnAR⟩))

private theorem de_leftEnd_noP {Z : AugGame} (hZ : Z ∈ DE) (hZL : Z.leftOpts = ∅) :
    NoPSubpos Z := by
  have hSubL : ∀ A B, IsSubposition B A → A ∈ DE → A.leftOpts = ∅ → B.leftOpts = ∅ := fun A ↦ by
    induction A using AugGame.inductionOn with | h A ihL ihR =>
    intro B hBA hAE hAL; rcases isSubposition_iff.mp hBA with rfl | ⟨x, hx, _⟩ | ⟨y, hy, h'⟩
    exacts [hAL, by simp [hAL] at hx,
      ihR y hy B h' (DE.rightOpts_mem hAE hy) (de_r_l_empty hAE hAL hy)]
  exact fun G' hsub hP ↦ (outcome_wins_iff.2.2.2.mp hP).1
    (winsLeft_iff.mpr (Or.inl (isLeftEndLike_iff.mpr (Or.inl (hSubL Z G' hsub hZ hZL)))))

private theorem isSubposition_add_iff {A B S : AugGame} : IsSubposition S (A + B) ↔
    ∃ A' B', IsSubposition A' A ∧ IsSubposition B' B ∧ S = A' + B' := by
  have hAddL {P P' Q : AugGame} (h : IsSubposition P' P) : IsSubposition (P' + Q) (P + Q) := by
    induction P using AugGame.inductionOn with | h P ihL ihR =>
    rcases isSubposition_iff.mp h with rfl | ⟨x, hx, h'⟩ | ⟨y, hy, h'⟩
    exacts [isSubposition_refl _, IsSubposition.of_mem_left (mem_leftOpts_add_left hx)
      (ihL x hx h'), IsSubposition.of_mem_right (mem_rightOpts_add_left hy) (ihR y hy h')]
  refine ⟨?_, fun ⟨A', B', hA', hB', hEq⟩ ↦ hEq ▸ IsSubposition.trans (hAddL hA')
    (by rw [add_comm A B', add_comm A B]; exact hAddL hB')⟩
  have hAux : ∀ (n : ℕ) (P Q T : AugGame), P.formalBirthday + Q.formalBirthday ≤ n →
      IsSubposition T (P + Q) →
      ∃ P' Q', IsSubposition P' P ∧ IsSubposition Q' Q ∧ T = P' + Q' := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro P Q T hPQ hT; rcases isSubposition_iff.mp hT with rfl | ⟨u, hu, huT⟩ | ⟨v, hv, hvT⟩
    · exact ⟨P, Q, isSubposition_refl _, isSubposition_refl _, rfl⟩
    · rcases mem_leftOpts_add.mp hu with ⟨pL, hpL, rfl⟩ | ⟨qL, hqL, rfl⟩
      · have := formalBirthday_lt_of_mem_left hpL
        obtain ⟨P', Q', hP', hQ', rfl⟩ := ih _ (by omega) pL Q T (le_refl _) huT
        exact ⟨P', Q', IsSubposition.of_mem_left hpL hP', hQ', rfl⟩
      · have := formalBirthday_lt_of_mem_left hqL
        obtain ⟨P', Q', hP', hQ', rfl⟩ := ih _ (by omega) P qL T (le_refl _) huT
        exact ⟨P', Q', hP', IsSubposition.of_mem_left hqL hQ', rfl⟩
    · rcases mem_rightOpts_add.mp hv with ⟨pR, hpR, rfl⟩ | ⟨qR, hqR, rfl⟩
      · have := formalBirthday_lt_of_mem_right hpR
        obtain ⟨P', Q', hP', hQ', rfl⟩ := ih _ (by omega) pR Q T (le_refl _) hvT
        exact ⟨P', Q', IsSubposition.of_mem_right hpR hP', hQ', rfl⟩
      · have := formalBirthday_lt_of_mem_right hqR
        obtain ⟨P', Q', hP', hQ', rfl⟩ := ih _ (by omega) P qR T (le_refl _) hvT
        exact ⟨P', Q', hP', IsSubposition.of_mem_right hqR hQ', rfl⟩
  exact hAux _ A B S (le_refl _)

private def HereditaryInv (A : AugGame) : Prop :=
  ∀ S, IsSubposition S A → S ∈ DE ∧ MisereEquiv DE (S + conj S) 0
private theorem hereditaryInv_conj {A : AugGame} (hA : HereditaryInv A) :
    HereditaryInv (conj A) := fun S hS ↦ have h1 := hA (conj S) (isSubposition_conj_iff.mp hS)
  ⟨conj_conj S ▸ DE.conj_mem h1.1, by simpa [conj_conj, add_comm] using h1.2⟩
private theorem hereditaryInv_add {A B : AugGame} (hA : HereditaryInv A) (hB : HereditaryInv B) :
    HereditaryInv (A + B) := fun S hS ↦ by
  obtain ⟨A', B', hA', hB', rfl⟩ := isSubposition_add_iff.mp hS
  have h1 := hA A' hA'; have h2 := hB B' hB'; refine ⟨DE.add_mem h1.1 h2.1, ?_⟩
  rw [show (A' + B') + conj (A' + B') = (A' + conj A') + (B' + conj B') by rw [conj_add]; ac_rfl]
  exact misereEquiv_zero_add DE.additive (DE.add_mem h2.1 (DE.conj_mem h2.1)) h1.2 h2.2
private theorem hereditaryInv_noP {A : AugGame} (hA : HereditaryInv A) : NoPSubpos A :=
  fun S hS ↦ not_outcome_P_of_isLeftStrong_deadEnding (hasExpansion_of_mem (hA S hS).1)
    (isLeftStrong_of_misereLE (hA S hS).2.1 isLeftEndLike_zero)

private theorem isDeadEnding_one : one ∈ DE := by
  rw [one_def, MisereUniverse.mem_deadEnding_iff, MisereUniverse.isDeadEnding_iff]
  refine ⟨isPlain_mk_iff.mpr ⟨rfl, rfl, fun _ hx ↦ Finset.mem_singleton.mp hx ▸ isPlain_zero,
    by simp⟩, by simp, fun _ x hx ↦ Finset.mem_singleton.mp (leftOpts_mk {0} ∅ false false ▸ hx)
      ▸ rightOpts_zero, fun x hx ↦ Finset.mem_singleton.mp (leftOpts_mk {0} ∅ false false ▸ hx) ▸
      MisereUniverse.isDeadEnding_zero, by simp⟩
private theorem isDeadEnding_minusOne : minusOne ∈ DE := conj_one ▸ DE.conj_mem isDeadEnding_one
private theorem de_one_add_minusOne : MisereEquiv DE (one + minusOne) 0 := by
  refine misereEquiv_of_symm_le DE.conjClosed (conj_one ▸ conj_add_conj_self one)
    (misereLE_of_maintained_and_strong DE.hereditary ?_ (fun _ h ↦ by simp at h) ?_
      (fun _ ↦ isRightStrong_of_isRightEndLike isRightEndLike_zero))
  · intro u hu; rcases mem_rightOpts_add.mp hu with ⟨y, hy, _⟩ | ⟨y, hy, rfl⟩
    · simp at hy
    · rw [rightOpts_minusOne, Finset.mem_singleton] at hy; subst hy
      exact Or.inr ⟨0 + 0, mem_leftOpts_add_left (by simp), by simp⟩
  · intro _ X hX hXL
    have hne : minusOne + X ≠ 0 := fun h0 ↦ by
      have hr : (minusOne + X).rightOpts = ∅ := h0 ▸ rightOpts_zero
      rw [rightOpts_add, Finset.union_eq_empty, Finset.image_eq_empty] at hr; simp at hr
    exact winsLeft_of_opt (mem_leftOpts_add_left (by simp)) (de_leftEnd_not_winsRight
      (DE.add_mem isDeadEnding_minusOne hX)
      (by simp [leftOpts_eq_empty_of_mem_and_isLeftEndLike hX hXL]) hne)

private theorem hereditaryInv_natGame (n : ℕ) : HereditaryInv (natGame n) := by
  have hmem : ∀ k : ℕ, natGame k ∈ DE := fun k ↦ by
    rw [← nsmul_one_eq_natGame]; induction k with
    | zero => simp [DE.zero_mem]
    | succ k ih => rw [succ_nsmul]; exact DE.add_mem ih isDeadEnding_one
  have heq : ∀ k : ℕ, MisereEquiv DE (natGame k + conj (natGame k)) 0 := fun k ↦ by
    rw [← nsmul_one_eq_natGame, conj_nsmul, conj_one]; induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, succ_nsmul, show (k • one + one) + (k • minusOne + minusOne) =
        (k • one + k • minusOne) + (one + minusOne) by ac_rfl]
      exact misereEquiv_zero_add DE.additive (DE.add_mem isDeadEnding_one isDeadEnding_minusOne)
        ih de_one_add_minusOne
  have hsub : ∀ k T, IsSubposition T (natGame k) → ∃ m ≤ k, T = natGame m := fun k ↦ by
    induction k with
    | zero => intro T hT; rcases isSubposition_iff.mp hT with rfl | ⟨x, hx, _⟩ | ⟨y, hy, _⟩
              exacts [⟨0, le_refl _, rfl⟩, by simp at hx, by simp at hy]
    | succ k ih =>
      intro T hT; rw [isSubposition_iff, natGame_succ] at hT
      rcases hT with rfl | ⟨x, hx, hsub'⟩ | ⟨y, hy, _⟩
      · exact ⟨k + 1, le_refl _, rfl⟩
      · rw [leftOpts_mk, Finset.mem_singleton] at hx; subst hx
        obtain ⟨m, hm, rfl⟩ := ih T hsub'; exact ⟨m, by omega, rfl⟩
      · simp at hy
  intro S hS; obtain ⟨m, _, rfl⟩ := hsub n S hS; exact ⟨hmem m, heq m⟩

private theorem hereditaryInv_intGame (z : ℤ) : HereditaryInv (intGame z) := by
  by_cases hz : 0 ≤ z
  · simp [intGame_def, hz, hereditaryInv_natGame]
  · simp only [intGame_def, hz, ↓reduceIte, ← conj_natGame]
    exact hereditaryInv_conj (hereditaryInv_natGame (-z).toNat)
private theorem rightOpts_intGame_nonneg {k : ℤ} (hk : 0 ≤ k) : (intGame k).rightOpts = ∅ := by
  simp only [intGame_def, hk, ↓reduceIte, ← nsmul_one_eq_natGame, rightOpts_nsmul_one_empty]
private theorem rightOpts_intGame_neg {k : ℤ} (hk : ¬ 0 ≤ k) :
    (intGame k).rightOpts = {intGame (k + 1)} := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m + 1 : ℕ) := ⟨(-k).toNat - 1, by omega⟩
  simp only [intGame_def, show ¬ (0 ≤ -((m + 1 : ℕ) : ℤ)) by omega, ↓reduceIte,
    show (-(-((m + 1 : ℕ) : ℤ))).toNat = m + 1 by omega, negNatGame_succ, rightOpts_mk]
  congr 1; cases m with | zero => simp | succ m' =>
    have h1 : ¬ (0 ≤ (-((m' + 1 + 1 : ℕ) : ℤ) + 1)) := by omega
    have h2 : (-(-((m' + 1 + 1 : ℕ) : ℤ) + 1)).toNat = m' + 1 := by omega
    simp only [h1, ↓reduceIte, h2]
private theorem de_intGame_add_one (z : ℤ) :
    MisereEquiv DE (intGame z + one) (intGame (z + 1)) := by
  by_cases hz : 0 ≤ z
  · have hz1 : 0 ≤ z + 1 := by omega
    simp only [intGame_def, hz, hz1, ↓reduceIte, show (z + 1).toNat = z.toNat + 1 by omega,
      ← nsmul_one_eq_natGame, succ_nsmul, misereEquiv_refl]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = -(m + 1 : ℕ) := ⟨(-z).toNat - 1, by omega⟩
    have hneg1 : intGame (-((m + 1 : ℕ) : ℤ)) = m • minusOne + minusOne := by
      simp only [intGame_def, show ¬ (0 ≤ -((m + 1 : ℕ) : ℤ)) by omega, ↓reduceIte,
        show (-(-((m + 1 : ℕ) : ℤ))).toNat = m + 1 by omega, ← nsmul_minusOne_eq_negNatGame,
        succ_nsmul]
    rw [hneg1, add_assoc, show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega]
    have hEq := misereEquiv_add_left DE.additive (K := m • minusOne) (by
      rw [nsmul_minusOne_eq_negNatGame]
      exact (hereditaryInv_conj (hereditaryInv_natGame m) _ (isSubposition_refl _)).1)
      de_one_add_minusOne
    rw [add_zero, add_comm one minusOne] at hEq; refine misereEquiv_trans hEq ?_
    cases m with | zero => simp [intGame_def] | succ k =>
      have h1 : ¬ (0 ≤ -((k + 1 : ℕ) : ℤ)) := by omega
      have h2 : (-(-((k + 1 : ℕ) : ℤ))).toNat = k + 1 := by omega
      simp only [intGame_def, h1, ↓reduceIte, h2, ← nsmul_minusOne_eq_negNatGame, misereEquiv_refl]

private theorem winsLeft_intGame_anti {A : AugGame} (hA : HereditaryInv A) {a b : ℤ}
    (hab : a ≤ b) (hb : (A + intGame b).winsLeft) : (A + intGame a).winsLeft := by
  have hStep : ∀ (N : ℕ) (X : AugGame), X.formalBirthday ≤ N → X.IsPlain → NoPSubpos X →
      ¬ X.winsLeft → ¬ (X + one).winsLeft := by
    intro N; induction N using Nat.strong_induction_on with | ind N ih =>
    intro X hN hXP hXnoP hnXL
    have hXR := (outcome_wins_iff.2.1.mp (outcome_R_of_noP hXnoP hnXL)).2; rw [not_winsLeft_iff]
    refine ⟨by rw [isLeftEndLike_add]; exact fun h ↦ hnXL (winsLeft_iff.mpr (Or.inl h.1)),
      fun u hu ↦ ?_⟩
    rcases mem_leftOpts_add.mp hu with ⟨xL, hxL, rfl⟩ | ⟨w, hw, rfl⟩
    · have hxLP := (isPlain_iff.mp hXP).2.2.1 xL hxL
      rcases winsRight_plain_cases hxLP (by_contra fun hn ↦ hnXL (winsLeft_of_opt hxL hn)) with
        hxR0 | ⟨xLR, hxLR, hnxLRL⟩
      · exact winsRight_iff.mpr (Or.inl (isRightEndLike_iff.mpr
          (Or.inl (by rw [rightOpts_add, rightOpts_one, hxR0]; simp))))
      · have := lt_trans (formalBirthday_lt_of_mem_right hxLR) (formalBirthday_lt_of_mem_left hxL)
        exact winsRight_of_opt (mem_rightOpts_add_left hxLR) (ih _ (by omega) xLR (le_refl _)
          ((isPlain_iff.mp hxLP).2.2.2 xLR hxLR)
          (fun _ hs ↦ hXnoP _ (.of_mem_left hxL (.of_mem_right hxLR hs))) hnxLRL)
    · rw [leftOpts_one, Finset.mem_singleton] at hw; subst hw; simpa using hXR
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  induction m generalizing a with | zero => simpa using hb | succ k ih =>
    by_contra hna
    have h1 := misereEquiv_add_left DE.additive (hA A (isSubposition_refl _)).1
      (de_intGame_add_one a)
    have hAK := hereditaryInv_add hA (hereditaryInv_intGame a)
    have hnotL := hStep _ _ (le_refl _) (DE.plain_mem (hAK _ (isSubposition_refl _)).1)
      (hereditaryInv_noP hAK) hna
    have h0 := (outcome_le_iff.mp (h1.1 0 DE.zero_mem)).1
    rw [← add_assoc, add_zero, add_zero] at h0
    exact hnotL (h0 (ih (by omega)
      (by rwa [show a + 1 + (k : ℤ) = a + ((k + 1 : ℕ) : ℤ) by omega])))

private theorem plain_natGame_bounds : ∀ (n : ℕ) (P : AugGame), P.IsPlain → P.formalBirthday ≤ n →
    (∀ k : ℕ, n ≤ k → (P + natGame k).winsRight) ∧
    (∀ k : ℕ, n + 1 ≤ k → ¬ (P + natGame k).winsLeft) := by
  intro n; induction n with
  | zero =>
    intro P hPP hbP
    have hP0 : P = 0 := eq_zero_of_plain_opts hPP
      (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        by have := formalBirthday_lt_of_mem_left hx; omega)
      (Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
        by have := formalBirthday_lt_of_mem_right hy; omega)
    subst hP0; refine ⟨fun k _ ↦ ?_, fun k hk ↦ ?_⟩
    · rw [zero_add, winsRight_iff, isRightEndLike_iff, ← nsmul_one_eq_natGame]
      exact Or.inl (Or.inl (rightOpts_nsmul_one_empty k))
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; rw [zero_add, not_winsLeft_iff]
      refine ⟨by rw [not_isLeftEndLike_of_plain (natGame_isPlain _), natGame_succ, leftOpts_mk];
                  exact Finset.singleton_nonempty _, fun u hu ↦ ?_⟩
      rw [natGame_succ, leftOpts_mk, Finset.mem_singleton] at hu; subst hu
      rw [winsRight_iff, isRightEndLike_iff, ← nsmul_one_eq_natGame]
      exact Or.inl (Or.inl (rightOpts_nsmul_one_empty k'))
  | succ n ih =>
    intro P hPP hbP
    have hRight k (hk : n + 1 ≤ k) : (P + natGame k).winsRight := by
      by_cases hPR : P.rightOpts = ∅
      · exact winsRight_iff.mpr (Or.inl (isRightEndLike_iff.mpr (Or.inl (by
          rw [rightOpts_add, hPR, Finset.image_empty, Finset.empty_union,
            ← nsmul_one_eq_natGame, rightOpts_nsmul_one_empty, Finset.image_empty]))))
      · obtain ⟨pR, hpR⟩ := Finset.nonempty_iff_ne_empty.mpr hPR
        have := formalBirthday_lt_of_mem_right hpR
        exact winsRight_of_opt (mem_rightOpts_add_left hpR)
          ((ih pR ((isPlain_iff.mp hPP).2.2.2 pR hpR) (by omega)).2 k hk)
    refine ⟨hRight, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; rw [not_winsLeft_iff]
    refine ⟨fun hEnd ↦ by
      have hE := (isLeftEndLike_add.mp hEnd).2
      rw [isLeftEndLike_iff, (isPlain_iff.mp (natGame_isPlain _)).1, natGame_succ,
        leftOpts_mk] at hE; simp at hE, fun u hu ↦ ?_⟩
    rcases mem_leftOpts_add.mp hu with ⟨pL, hpL, rfl⟩ | ⟨w, hw, rfl⟩
    · have := formalBirthday_lt_of_mem_left hpL
      exact (ih pL ((isPlain_iff.mp hPP).2.2.1 pL hpL) (by omega)).1 (m + 1) (by omega)
    · rw [natGame_succ, leftOpts_mk, Finset.mem_singleton] at hw; subst hw
      exact hRight m (by omega)

private theorem plain_intGame_bounds {P : AugGame} (hP : P.IsPlain) :
    (∀ k : ℤ, (P.formalBirthday + 1 : ℤ) ≤ k → ¬ (P + intGame k).winsLeft) ∧
    (∀ k : ℤ, k ≤ -(P.formalBirthday + 1 : ℤ) → (P + intGame k).winsLeft) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [intGame_def, show 0 ≤ k by omega, ↓reduceIte]
    exact (plain_natGame_bounds P.formalBirthday P hP (le_refl _)).2 k.toNat (by omega)
  · simp only [intGame_def, show ¬ (0 ≤ k) by omega, ↓reduceIte]
    rw [← winsRight_conj_iff, conj_add, ← conj_natGame, conj_conj]
    exact (plain_natGame_bounds (conj P).formalBirthday (conj P) hP.conj (le_refl _)).1
      (-k).toNat (by simp; omega)
private theorem plain_intGame_exists (P : AugGame) (hP : P.IsPlain) :
    ∃ m : ℕ, ¬ (P + intGame ((m : ℤ) - ((P.formalBirthday + 1 : ℕ) : ℤ))).winsLeft :=
  ⟨2 * (P.formalBirthday + 1), by
    have h1 := (plain_intGame_bounds hP).1 (P.formalBirthday + 1 : ℤ) (by omega)
    rwa [show ((2 * (P.formalBirthday + 1) : ℕ) : ℤ) - ((P.formalBirthday + 1 : ℕ) : ℤ) =
      (P.formalBirthday + 1 : ℤ) by omega]⟩
private noncomputable def rthresh (A : AugGame) : ℤ := by
  classical exact if h : A.IsPlain then
    (Nat.find (plain_intGame_exists A h) : ℤ) - ((A.formalBirthday + 1 : ℕ) : ℤ) else 0
private theorem not_winsLeft_intGame_rthresh {A : AugGame} (hA : A.IsPlain) :
    ¬ (A + intGame (rthresh A)).winsLeft := by
  classical simpa [rthresh, hA] using Nat.find_spec (plain_intGame_exists A hA)
private theorem winsLeft_intGame_lt_rthresh {A : AugGame} (hA : HereditaryInv A) {k : ℤ}
    (hk : k < rthresh A) : (A + intGame k).winsLeft := by
  classical
  have hAP := DE.plain_mem (hA A (isSubposition_refl _)).1
  simp only [rthresh, hAP, ↓reduceDIte] at hk; set b : ℕ := A.formalBirthday + 1
  by_cases hkb : -(b : ℤ) ≤ k
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m : ℤ) - (b : ℤ) := ⟨(k + b).toNat, by omega⟩
    subst hm; by_contra hnw; exact Nat.find_min (plain_intGame_exists A hAP) (by omega) hnw
  · exact (plain_intGame_bounds hAP).2 k (by omega)
private theorem not_winsLeft_intGame_ge_rthresh {A : AugGame} (hA : HereditaryInv A) {k : ℤ}
    (hk : rthresh A ≤ k) : ¬ (A + intGame k).winsLeft := fun hb ↦
  not_winsLeft_intGame_rthresh (DE.plain_mem (hA A (isSubposition_refl _)).1)
    (winsLeft_intGame_anti hA hk hb)

private theorem de_noP_L_add_leftEnd :
    ∀ (N : ℕ) (A B X : AugGame), A.formalBirthday + B.formalBirthday + X.formalBirthday ≤ N →
      A ∈ DE → B ∈ DE → X ∈ DE → X.leftOpts = ∅ → NoPSubpos A → NoPSubpos B →
      (A.outcome = .L → B.winsLeft → (A + B + X).winsLeft) ∧
      (A.outcome = .L → B.outcome = .L → ¬ (A + B + X).winsRight) := by
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro A B X hN hAE hBE hXE hXL hAP hBP; refine ⟨fun hAL hBW ↦ ?_, fun hAL hBL ↦ ?_⟩
  · by_cases hBEnd : B.IsLeftEndLike
    · rw [add_assoc]; exact (de_add_leftEnd_wins _ A (B + X) (le_refl _) hAE hAP
        (DE.add_mem hBE hXE)
        (by simp [leftOpts_eq_empty_of_mem_and_isLeftEndLike hBE hBEnd, hXL])).1
        (outcome_wins_iff.1.mp hAL).1
    · obtain ⟨bL, hbL, hnbLR⟩ := (winsLeft_iff.mp hBW).resolve_left hBEnd
      have hbLP : NoPSubpos bL := fun _ hs ↦ hBP _ (.of_mem_left hbL hs)
      have hbLL : bL.winsLeft := by_contra fun hn ↦
        hbLP bL (isSubposition_refl bL) (outcome_wins_iff.2.2.2.mpr ⟨hn, hnbLR⟩)
      have := formalBirthday_lt_of_mem_left hbL
      exact winsLeft_of_opt (mem_leftOpts_add_left (mem_leftOpts_add_right hbL))
        ((ih _ (by omega) A bL X (le_refl _) hAE (DE.leftOpts_mem hBE hbL)
          hXE hXL hAP hbLP).2 hAL (outcome_wins_iff.1.mpr ⟨hbLL, hnbLR⟩))
  · have hnAR := (outcome_wins_iff.1.mp hAL).2; have hnBR := (outcome_wins_iff.1.mp hBL).2
    rw [not_winsRight_iff]
    refine ⟨fun h ↦ hnAR (winsRight_iff.mpr (Or.inl (isRightEndLike_add.mp
      (isRightEndLike_add.mp h).1).1)), fun u hu ↦ ?_⟩
    rcases mem_rightOpts_add.mp hu with ⟨p, hp, rfl⟩ | ⟨xR, hxR, rfl⟩
    · rcases mem_rightOpts_add.mp hp with ⟨aR, haR, rfl⟩ | ⟨bR, hbR, rfl⟩
      · have := formalBirthday_lt_of_mem_right haR
        rw [show aR + B + X = B + aR + X by ac_rfl]
        exact (ih _ (by omega) B aR X (le_refl _) hBE (DE.rightOpts_mem hAE haR) hXE hXL hBP
          (fun _ hs ↦ hAP _ (.of_mem_right haR hs))).1 hBL
          (by_contra fun hn ↦ hnAR (winsRight_of_opt haR hn))
      · have := formalBirthday_lt_of_mem_right hbR
        exact (ih _ (by omega) A bR X (le_refl _) hAE (DE.rightOpts_mem hBE hbR) hXE hXL hAP
          (fun _ hs ↦ hBP _ (.of_mem_right hbR hs))).1 hAL
          (by_contra fun hn ↦ hnBR (winsRight_of_opt hbR hn))
    · have := formalBirthday_lt_of_mem_right hxR
      exact (ih _ (by omega) A B xR (le_refl _) hAE hBE (DE.rightOpts_mem hXE hxR)
        (de_r_l_empty hXE hXL hxR) hAP hBP).1 hAL (outcome_wins_iff.1.mp hBL).1

private theorem de_shift_R : ∀ (N : ℕ) (X Y : AugGame), X.formalBirthday + Y.formalBirthday ≤ N →
    HereditaryInv X → HereditaryInv Y → ¬ (X + one).winsLeft → ¬ Y.winsLeft →
    ¬ (X + Y).winsLeft := by
  have hOutR {A B : AugGame} (hAE : A ∈ DE) (hBE : B ∈ DE) (hAP : NoPSubpos A) (hBP : NoPSubpos B)
      (hAR : A.outcome = .R) (hBR : B.outcome = .R) : (A + B).outcome = .R := by
    have h := de_noP_L_add_leftEnd _ (conj A) (conj B) 0 (le_refl _) (DE.conj_mem hAE)
      (DE.conj_mem hBE) DE.zero_mem leftOpts_zero (noPSubpos_conj hAP) (noPSubpos_conj hBP)
    have hcA := outcome_conj_eq_L_iff.mpr hAR; have hcB := outcome_conj_eq_L_iff.mpr hBR
    rw [add_zero] at h; rw [← outcome_conj_eq_L_iff, conj_add]
    exact outcome_wins_iff.1.mpr ⟨h.1 hcA (outcome_wins_iff.1.mp hcB).1, h.2 hcA hcB⟩
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro X Y hN hX hY hnX1 hnY
  have hXE := (hX X (isSubposition_refl _)).1; have hYE := (hY Y (isSubposition_refl _)).1
  have hXnoP := hereditaryInv_noP hX; have hYnoP := hereditaryInv_noP hY
  have hXR : X.winsRight := by
    have h0 := mt (fun hw ↦ winsLeft_of_opt
      (mem_leftOpts_add_right (leftOpts_one ▸ Finset.mem_singleton_self 0)) hw) hnX1
    simpa [add_zero] using h0
  by_cases hX0 : X = 0; · subst hX0; simpa using hnY
  have hXnotEnd : ¬ X.IsLeftEndLike := fun hXL ↦ absurd hXR
    (de_leftEnd_not_winsRight hXE (leftOpts_eq_empty_of_mem_and_isLeftEndLike hXE hXL) hX0)
  have hYoutR := outcome_R_of_noP hYnoP hnY; rw [not_winsLeft_iff]
  refine ⟨by rw [isLeftEndLike_add]; exact fun h ↦ hXnotEnd h.1, fun u hu ↦ ?_⟩
  rcases mem_leftOpts_add.mp hu with ⟨xL, hxL, rfl⟩ | ⟨yL, hyL, rfl⟩
  · have := formalBirthday_lt_of_mem_left hxL
    have hxLH : HereditaryInv xL := fun _ hs ↦ hX _ (.of_mem_left hxL hs)
    have hxLE := (hxLH xL (isSubposition_refl _)).1
    rcases winsRight_plain_cases ((DE.plain_mem hxLE).add isPlain_one_local)
        (by_contra fun hnr ↦ hnX1 (winsLeft_of_opt (mem_leftOpts_add_left hxL) hnr)) with
        hR0 | ⟨v, hv, hnv⟩
    · rw [rightOpts_add, rightOpts_one, Finset.image_empty, Finset.union_empty,
        Finset.image_eq_empty] at hR0
      by_cases hxL0 : xL = 0; · subst hxL0; simpa using (outcome_wins_iff.2.1.mp hYoutR).2
      exact (outcome_wins_iff.2.1.mp (hOutR hxLE hYE (hereditaryInv_noP hxLH) hYnoP
        (outcome_R_of_noP (hereditaryInv_noP hxLH) (de_rightEnd_not_winsLeft hxLE hR0 hxL0))
        hYoutR)).2
    · rcases mem_rightOpts_add.mp hv with ⟨xLR, hxLR, rfl⟩ | ⟨w, hw, _⟩
      · have := formalBirthday_lt_of_mem_right hxLR
        exact winsRight_of_opt (mem_rightOpts_add_left hxLR) (ih _ (by omega) xLR Y (le_refl _)
          (fun _ hs ↦ hxLH _ (.of_mem_right hxLR hs)) hY hnv hnY)
      · simp at hw
  · have := formalBirthday_lt_of_mem_left hyL
    have hyLH : HereditaryInv yL := fun _ hs ↦ hY _ (.of_mem_left hyL hs)
    have hyLE := (hyLH yL (isSubposition_refl _)).1
    rcases winsRight_plain_cases (DE.plain_mem hyLE)
        (by_contra fun hnr ↦ hnY (winsLeft_of_opt hyL hnr)) with hR0 | ⟨yLR, hyLR, hnyLR⟩
    · by_cases hyL0 : yL = 0; · subst hyL0; simpa using hXR
      have hyLoutR := outcome_R_of_noP (hereditaryInv_noP hyLH)
        (de_rightEnd_not_winsLeft hyLE hR0 hyL0)
      rcases winsRight_plain_cases (DE.plain_mem hXE) hXR with hXR0 | ⟨xR, hxR, hnxR⟩
      · exact (outcome_wins_iff.2.1.mp (hOutR hXE hyLE hXnoP (hereditaryInv_noP hyLH)
          (outcome_R_of_noP hXnoP (de_rightEnd_not_winsLeft hXE hXR0 hX0)) hyLoutR)).2
      · have hxRH : HereditaryInv xR := fun _ hs ↦ hX _ (.of_mem_right hxR hs)
        exact winsRight_of_opt (mem_rightOpts_add_left hxR)
          (outcome_wins_iff.2.1.mp (hOutR (hxRH xR (isSubposition_refl _)).1 hyLE
            (hereditaryInv_noP hxRH) (hereditaryInv_noP hyLH)
            (outcome_R_of_noP (hereditaryInv_noP hxRH) hnxR) hyLoutR)).1
    · have := formalBirthday_lt_of_mem_right hyLR
      exact winsRight_of_opt (mem_rightOpts_add_right hyLR) (ih _ (by omega) X yLR (le_refl _)
        hX (fun _ hs ↦ hyLH _ (.of_mem_right hyLR hs)) hnX1 hnyLR)

private theorem de_rthresh_le_winsLeft {A B : AugGame}
    (hA : HereditaryInv A) (hB : HereditaryInv B) (hle : rthresh A ≤ rthresh B) :
    (B + conj A).winsLeft := by
  by_contra hn
  have h1 := misereEquiv_add_left DE.additive (hA A (isSubposition_refl _)).1
    (de_intGame_add_one (rthresh A - 1))
  rw [show rthresh A - 1 + 1 = rthresh A by omega, ← add_assoc] at h1
  have hn1 : ¬ ((A + intGame (rthresh A - 1)) + one).winsLeft := fun hw ↦ by
    have h0 := (outcome_le_iff.mp (h1.2 0 DE.zero_mem)).1 (by simpa using hw); rw [add_zero] at h0
    exact not_winsLeft_intGame_rthresh (DE.plain_mem (hA A (isSubposition_refl _)).1) h0
  have hnSum := de_shift_R _ (A + intGame (rthresh A - 1)) (B + conj A) (le_refl _)
    (hereditaryInv_add hA (hereditaryInv_intGame _)) (hereditaryInv_add hB (hereditaryInv_conj hA))
    hn1 hn
  have hEq : MisereEquiv DE ((A + intGame (rthresh A - 1)) + (B + conj A))
      (B + intGame (rthresh A - 1)) := by
    rw [show (A + intGame (rthresh A - 1)) + (B + conj A) =
      (A + conj A) + (B + intGame (rthresh A - 1)) by ac_rfl]
    have h0 := misereEquiv_add_right DE.additive (DE.add_mem (hB B (isSubposition_refl _)).1
      (hereditaryInv_intGame (rthresh A - 1) _ (isSubposition_refl _)).1)
      (hA A (isSubposition_refl _)).2
    rwa [zero_add] at h0
  have h0 := (outcome_le_iff.mp (hEq.1 0 DE.zero_mem)).1
    (by simpa using winsLeft_intGame_lt_rthresh hB (by omega))
  rw [add_zero] at h0; exact hnSum h0

private theorem de_noP_inv_aux {G : AugGame} (hG : G ∈ DE) (hGnoP : NoPSubpos G)
    (hSubInv : ∀ S, IsSubposition S G → S ≠ G → HereditaryInv S)
    (hGRne : G.rightOpts.Nonempty) (hGW : G.winsLeft) : MisereEquiv DE (G + conj G) 0 := by
  have hSubL x (hx : x ∈ G.leftOpts) : HereditaryInv x :=
    hSubInv x (.of_mem_left hx (isSubposition_refl _))
      fun h ↦ lt_irrefl _ (h ▸ formalBirthday_lt_of_mem_left hx)
  have hSubR y (hy : y ∈ G.rightOpts) : HereditaryInv y :=
    hSubInv y (.of_mem_right hy (isSubposition_refl _))
      fun h ↦ lt_irrefl _ (h ▸ formalBirthday_lt_of_mem_right hy)
  have hMin (s : Finset AugGame) (hs : s.Nonempty) : ∃ y₀ ∈ s, ∀ y ∈ s, rthresh y₀ ≤ rthresh y := by
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert a s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hsn
      · exact ⟨a, Finset.mem_singleton_self _, fun y hy ↦ by rw [Finset.mem_singleton.mp hy]⟩
      · obtain ⟨m, hm, hmin⟩ := ih hsn; by_cases h : rthresh a ≤ rthresh m
        · exact ⟨a, Finset.mem_insert_self _ _, fun y hy ↦ (Finset.mem_insert.mp hy).elim
            (· ▸ le_refl _) (fun hy ↦ le_trans h (hmin y hy))⟩
        · exact ⟨m, Finset.mem_insert_of_mem hm, fun y hy ↦ (Finset.mem_insert.mp hy).elim
            (· ▸ by omega) (fun hy ↦ hmin y hy)⟩
  obtain ⟨y₀, hy₀, hy₀min⟩ := hMin G.rightOpts hGRne; set k₀ := rthresh y₀
  have hMain : ∀ (M : ℕ) (v X : AugGame), v.formalBirthday + X.formalBirthday ≤ M →
      HereditaryInv v → rthresh v ≤ k₀ → X ∈ DE → X.leftOpts = ∅ →
      ¬ (G + conj v + X).winsRight ∧ (G + conj v + X).winsLeft := by
    intro M; induction M using Nat.strong_induction_on with | ind M ih =>
    intro v X hM hv hvk₀ hX hXL; have hvE := (hv v (isSubposition_refl _)).1
    have hRStep {w} (hwH : HereditaryInv w) (hwv : w ∈ v.leftOpts) : (G + conj w + X).winsLeft := by
      have hwE := (hwH w (isSubposition_refl _)).1
      by_cases hw0 : w = 0
      · subst hw0; simp only [conj_zero, add_zero]
        exact (de_add_leftEnd_wins _ G X (le_refl _) hG hGnoP hX hXL).1 hGW
      by_cases hwR : ∃ wR ∈ w.rightOpts, rthresh wR ≤ k₀
      · obtain ⟨wR, hwR, hwRk⟩ := hwR
        have := lt_trans (formalBirthday_lt_of_mem_right hwR) (formalBirthday_lt_of_mem_left hwv)
        exact winsLeft_of_opt (mem_leftOpts_add_left (mem_leftOpts_add_right
          (leftOpts_conj w ▸ Finset.mem_image_of_mem conj hwR)))
          (ih _ (by omega) wR X (le_refl _) (fun _ hs ↦ hwH _ (.of_mem_right hwR hs)) hwRk hX hXL).1
      · push Not at hwR
        have hwkR : (w + intGame k₀).winsRight := by_contra fun hnr ↦
          not_winsLeft_intGame_ge_rthresh hv hvk₀ (winsLeft_of_opt (mem_leftOpts_add_left hwv) hnr)
        have hnwL : ¬ w.winsLeft := by
          rcases winsRight_plain_cases ((DE.plain_mem hwE).add
              (DE.plain_mem (hereditaryInv_intGame k₀ _ (isSubposition_refl _)).1)) hwkR with
              hR0 | ⟨r, hr, hnr⟩
          · by_cases hk₀ : 0 ≤ k₀
            · rw [rightOpts_add, rightOpts_intGame_nonneg hk₀, Finset.image_empty,
                Finset.union_empty, Finset.image_eq_empty] at hR0
              exact de_rightEnd_not_winsLeft hwE hR0 hw0
            · rw [rightOpts_add, rightOpts_intGame_neg hk₀, Finset.union_eq_empty,
                Finset.image_eq_empty] at hR0; simp at hR0
          · rcases mem_rightOpts_add.mp hr with ⟨wR, hwRm, rfl⟩ | ⟨z, hz, rfl⟩
            · exact absurd (winsLeft_intGame_lt_rthresh
                (fun _ hs ↦ hwH _ (.of_mem_right hwRm hs)) (hwR wR hwRm)) hnr
            · by_cases hk₀ : 0 ≤ k₀
              · rw [rightOpts_intGame_nonneg hk₀] at hz; simp at hz
              · rw [rightOpts_intGame_neg hk₀, Finset.mem_singleton] at hz; subst hz; intro hwL
                exact hnr (winsLeft_intGame_anti hwH (b := 0) (by omega)
                  (by simpa [intGame_def] using hwL))
        rw [show G + conj w + X = conj w + G + X by ac_rfl]
        exact (de_noP_L_add_leftEnd _ (conj w) G X (le_refl _) (DE.conj_mem hwE) hG hX hXL
          (hereditaryInv_noP (hereditaryInv_conj hwH)) hGnoP).1
          (outcome_conj_eq_L_iff.mpr (outcome_R_of_noP (hereditaryInv_noP hwH) hnwL)) hGW
    have hcRL : ¬ (G + conj v + X).winsRight := by
      have hnotEndR : ¬ (G + conj v + X).IsRightEndLike := by
        rw [isRightEndLike_add, isRightEndLike_add, not_and_or, not_and_or]
        left; left; rw [not_isRightEndLike_of_plain (DE.plain_mem hG)]; exact hGRne
      rw [not_winsRight_iff]; refine ⟨hnotEndR, fun u hu ↦ ?_⟩
      rcases mem_rightOpts_add.mp hu with ⟨p, hp, rfl⟩ | ⟨xR, hxR, rfl⟩
      · rcases mem_rightOpts_add.mp hp with ⟨y, hy, rfl⟩ | ⟨cw, hcw, rfl⟩
        · exact (de_add_leftEnd_wins _ (y + conj v) X (le_refl _)
            (DE.add_mem ((hSubR y hy) y (isSubposition_refl _)).1 (DE.conj_mem hvE))
            (hereditaryInv_noP (hereditaryInv_add (hSubR y hy) (hereditaryInv_conj hv)))
            hX hXL).1 (de_rthresh_le_winsLeft hv (hSubR y hy) (le_trans hvk₀ (hy₀min y hy)))
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (rightOpts_conj v ▸ hcw)
          exact hRStep (fun _ hs ↦ hv _ (.of_mem_left hw hs)) hw
      · have := formalBirthday_lt_of_mem_right hxR
        exact (ih _ (by omega) v xR (le_refl _) hv hvk₀ (DE.rightOpts_mem hX hxR)
          (de_r_l_empty hX hXL hxR)).2
    refine ⟨hcRL, ?_⟩
    by_cases hv0 : v = 0
    · subst hv0; simp only [conj_zero, add_zero]
      exact (de_add_leftEnd_wins _ G X (le_refl _) hG hGnoP hX hXL).1 hGW
    by_cases hvW : v.winsLeft
    · have hvRne := Finset.nonempty_iff_ne_empty.mpr fun hR ↦
        absurd hvW (de_rightEnd_not_winsLeft hvE hR hv0)
      have hExV₁ : ∃ v₁ ∈ v.rightOpts, rthresh v₁ ≤ rthresh v := by
        by_contra hnone; push Not at hnone; set r := rthresh v
        have hr0 : 0 ≤ r := by_contra fun hrn ↦ not_winsLeft_intGame_ge_rthresh hv
          (show r ≤ 0 by omega) (by simpa [intGame_def] using hvW)
        have hnR : ¬ (v + intGame r).winsRight := by
          rw [not_winsRight_iff, not_isRightEndLike_of_plain ((DE.plain_mem hvE).add
            (DE.plain_mem (hereditaryInv_intGame r _ (isSubposition_refl _)).1))]
          refine ⟨by rw [rightOpts_add, rightOpts_intGame_nonneg hr0, Finset.image_empty,
            Finset.union_empty]; exact hvRne.image _, fun u hu ↦ ?_⟩
          rcases mem_rightOpts_add.mp hu with ⟨v₁, hv₁, rfl⟩ | ⟨z, hz, _⟩
          · exact winsLeft_intGame_lt_rthresh (fun _ hs ↦ hv _ (.of_mem_right hv₁ hs))
              (hnone v₁ hv₁)
          · simp [rightOpts_intGame_nonneg hr0] at hz
        exact hereditaryInv_noP (hereditaryInv_add hv (hereditaryInv_intGame r))
          (v + intGame r) (isSubposition_refl _) (outcome_wins_iff.2.2.2.mpr
            ⟨not_winsLeft_intGame_rthresh (DE.plain_mem hvE), hnR⟩)
      obtain ⟨v₁, hv₁, hv₁r⟩ := hExV₁; have := formalBirthday_lt_of_mem_right hv₁
      exact winsLeft_of_opt (mem_leftOpts_add_left (mem_leftOpts_add_right
        (leftOpts_conj v ▸ Finset.mem_image_of_mem conj hv₁)))
        (ih _ (by omega) v₁ X (le_refl _) (fun _ hs ↦ hv _ (.of_mem_right hv₁ hs))
          (le_trans hv₁r hvk₀) hX hXL).1
    · rw [show G + conj v + X = conj v + G + X by ac_rfl]
      exact (de_noP_L_add_leftEnd _ (conj v) G X (le_refl _) (DE.conj_mem hvE) hG hX hXL
        (hereditaryInv_noP (hereditaryInv_conj hv)) hGnoP).1
        (outcome_conj_eq_L_iff.mpr (outcome_R_of_noP (hereditaryInv_noP hv) hvW)) hGW
  refine misereEquiv_of_symm_le DE.conjClosed (conj_add_conj_self G)
    (misereLE_of_maintained_and_strong DE.hereditary ?_ (fun _ h ↦ by simp at h) ?_
      (fun _ ↦ isRightStrong_of_isRightEndLike isRightEndLike_zero))
  · intro u hu; rcases mem_rightOpts_add.mp hu with ⟨y, hy, rfl⟩ | ⟨cx, hcx, rfl⟩
    · exact Or.inr ⟨y + conj y, mem_leftOpts_add_right (leftOpts_conj G ▸
        Finset.mem_image_of_mem conj hy), (hSubR y hy y (isSubposition_refl _)).2.1⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (rightOpts_conj G ▸ hcx)
      exact Or.inr ⟨x + conj x, mem_leftOpts_add_left hx,
        (hSubL x hx x (isSubposition_refl _)).2.1⟩
  · intro _ X hX hXL
    exact winsLeft_of_opt (mem_leftOpts_add_left (mem_leftOpts_add_right
      (leftOpts_conj G ▸ Finset.mem_image_of_mem conj hy₀)))
      (hMain _ y₀ X (le_refl _) (hSubR y₀ hy₀) (le_refl _) hX
        (leftOpts_eq_empty_of_mem_and_isLeftEndLike hX hXL)).1

private theorem de_noP_inv : ∀ (N : ℕ) (G : AugGame),
    G.formalBirthday ≤ N → G ∈ DE → NoPSubpos G → MisereEquiv DE (G + conj G) 0 := by
  have hSubB {S G : AugGame} (hS : IsSubposition S G) (hSne : S ≠ G) :
      S.formalBirthday < G.formalBirthday := by
    induction G using AugGame.inductionOn with | h G ihL ihR =>
    rcases isSubposition_iff.mp hS with rfl | ⟨x, hx, h'⟩ | ⟨y, hy, h'⟩
    exacts [absurd rfl hSne, lt_of_le_of_lt h'.formalBirthday_le
      (formalBirthday_lt_of_mem_left hx), lt_of_le_of_lt h'.formalBirthday_le
      (formalBirthday_lt_of_mem_right hy)]
  have hSubM {P Q : AugGame} (hP : P ∈ DE) (hsub : IsSubposition Q P) : Q ∈ DE := by
    induction P using AugGame.inductionOn with | h P ihL ihR =>
    rcases isSubposition_iff.mp hsub with rfl | ⟨x, hx, h'⟩ | ⟨y, hy, h'⟩
    exacts [hP, ihL x hx (DE.leftOpts_mem hP hx) h', ihR y hy (DE.rightOpts_mem hP hy) h']
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro G hN hG hGnoP
  have hSubInv S (hS : IsSubposition S G) (hSne : S ≠ G) : HereditaryInv S := fun T hT ↦
    have := hSubB hS hSne; have hTb := hT.formalBirthday_le
    have hTsub := hT.trans hS; have hTE := hSubM hG hTsub
    ⟨hTE, ih T.formalBirthday (by omega) T (le_refl _) hTE (fun W hW ↦ hGnoP W (hW.trans hTsub))⟩
  by_cases hG0 : G = 0; · subst hG0; simp
  by_cases hGW : G.winsLeft
  · exact de_noP_inv_aux hG hGnoP hSubInv (Finset.nonempty_iff_ne_empty.mpr
      fun hR ↦ absurd hGW (de_rightEnd_not_winsLeft hG hR hG0)) hGW
  · have hcGW : (conj G).winsLeft := by
      rw [winsLeft_conj_iff]; by_contra hnr
      exact hGnoP G (isSubposition_refl G) (outcome_wins_iff.2.2.2.mpr ⟨hGW, hnr⟩)
    have hcEq := de_noP_inv_aux (DE.conj_mem hG) (noPSubpos_conj hGnoP) (fun S hS hSne ↦ by
        have hcS := hSubInv (conj S) (isSubposition_conj_iff.mp hS)
          (fun h ↦ hSne (by simpa [conj_conj] using congrArg conj h))
        simpa [conj_conj] using hereditaryInv_conj hcS)
      (Finset.nonempty_iff_ne_empty.mpr fun hR ↦ absurd hcGW (de_rightEnd_not_winsLeft
        (DE.conj_mem hG) hR (fun h0 ↦ hG0 (by simpa [conj_conj] using congrArg conj h0)))) hcGW
    rwa [conj_conj, add_comm] at hcEq

private theorem de_mk_minusOne_leftEnd_props {E : AugGame} (hEE : E ∈ DE) (hEL : E.leftOpts = ∅) :
    let g := mk {minusOne} {E} false false
    g ∈ DE ∧ NoPSubpos g ∧ (∀ P, g ∈ P.leftOpts → IsLeftStrong DE P) := by
  intro g
  have hgE : g ∈ DE := DE.dicotic_mem ⟨minusOne, Finset.mem_singleton_self _⟩ ⟨E,
    Finset.mem_singleton_self _⟩ (fun x hx ↦ Finset.mem_singleton.mp hx ▸ isDeadEnding_minusOne)
    (fun y hy ↦ Finset.mem_singleton.mp hy ▸ hEE)
  have hgL : g.winsLeft := winsLeft_of_opt (x := minusOne) (by simp [g]) (by
    rw [not_winsRight_iff, not_isRightEndLike_of_plain isPlain_minusOne_local]
    refine ⟨by simp, fun y hy ↦ ?_⟩
    rw [rightOpts_minusOne, Finset.mem_singleton] at hy; subst hy; exact winsLeft_zero)
  have hgNoP : NoPSubpos g := fun S hS ↦ by
    rcases isSubposition_iff.mp hS with rfl | ⟨x, hx, hsub⟩ | ⟨y, hy, hsub⟩
    · exact fun hP ↦ absurd hgL (outcome_wins_iff.2.2.2.mp hP).1
    · rw [show g.leftOpts = {minusOne} by simp [g], Finset.mem_singleton] at hx; subst hx
      exact de_leftEnd_noP isDeadEnding_minusOne leftOpts_minusOne S hsub
    · rw [show g.rightOpts = {E} by simp [g], Finset.mem_singleton] at hy; subst hy
      exact de_leftEnd_noP hEE hEL S hsub
  refine ⟨hgE, hgNoP, fun P hgP X hXE hXL ↦ ?_⟩
  have hXL0 := leftOpts_eq_empty_of_mem_and_isLeftEndLike hXE hXL
  refine winsLeft_of_opt (mem_leftOpts_add_left hgP) ?_
  rw [not_winsRight_iff, not_isRightEndLike_of_plain ((DE.plain_mem hgE).add (DE.plain_mem hXE))]
  refine ⟨by rw [rightOpts_add]; exact Finset.Nonempty.inl ⟨E + X,
      Finset.mem_image_of_mem _ (by simp [g])⟩, fun u hu ↦ ?_⟩
  rcases mem_rightOpts_add.mp hu with ⟨r, hr, rfl⟩ | ⟨xR, hxR, rfl⟩
  · rw [show g.rightOpts = {E} by simp [g], Finset.mem_singleton] at hr; subst hr
    exact winsLeft_iff.mpr (Or.inl (isLeftEndLike_iff.mpr (Or.inl (by simp [hEL, hXL0]))))
  · have hxRE := DE.rightOpts_mem hXE hxR; have hxRL := de_r_l_empty hXE hXL0 hxR
    refine winsLeft_of_opt (mem_leftOpts_add_left (x := minusOne) (by simp [g])) ?_
    rw [not_winsRight_iff,
      not_isRightEndLike_of_plain (isPlain_minusOne_local.add (DE.plain_mem hxRE))]
    refine ⟨by rw [rightOpts_add]; exact Finset.Nonempty.inl ⟨0 + xR,
        Finset.mem_image_of_mem _ (by simp)⟩, fun v hv ↦ ?_⟩
    rcases mem_rightOpts_add.mp hv with ⟨z, hz, rfl⟩ | ⟨xRR, hxRR, rfl⟩
    · rw [rightOpts_minusOne, Finset.mem_singleton] at hz; subst hz
      exact winsLeft_iff.mpr (Or.inl (isLeftEndLike_iff.mpr (Or.inl (by simp [hxRL]))))
    · exact winsLeft_iff.mpr (Or.inl (isLeftEndLike_iff.mpr
        (Or.inl (by simp [de_r_l_empty hxRE hxRL hxRR]))))

private theorem de_mk_rightEnd_one_props {E : AugGame} (hEE : E ∈ DE) (hER : E.rightOpts = ∅) :
    let g := mk {E} {one} false false
    g ∈ DE ∧ NoPSubpos g ∧ (∀ P, g ∈ P.rightOpts → IsRightStrong DE P) := by
  intro g; have h := de_mk_minusOne_leftEnd_props (DE.conj_mem hEE) (by simp [hER])
  have hc : conj (mk {minusOne} {conj E} false false) = g := by simp [g, conj_mk, conj_conj]
  refine ⟨hc ▸ DE.conj_mem h.1, hc ▸ noPSubpos_conj h.2.1, fun P hgP ↦ ?_⟩
  rw [← isLeftStrong_conj_iff DE.conjClosed]
  exact h.2.2 (conj P) (leftOpts_conj P ▸ Finset.mem_image.mpr ⟨g, hgP, by rw [← hc, conj_conj]⟩)

private theorem exists_mem_de_noP_of_hasExpansion :
    ∀ (N : ℕ) (T : AugGame), T.formalBirthday ≤ N → HasExpansion DE T → NoPSubpos T →
      ∃ P ∈ DE, MisereEquiv DE P T ∧ NoPSubpos P := by
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro T hN hT hTnoP
  choose fL hfLE hfLeq hfLnoP using fun (x : {x // x ∈ T.leftOpts}) ↦
    ih x.1.formalBirthday (by have := formalBirthday_lt_of_mem_left x.2; omega) x.1 (le_refl _)
      (hasExpansion_of_mem_left hT x.2) (fun _ hs ↦ hTnoP _ (.of_mem_left x.2 hs))
  choose fR hfRE hfReq hfRnoP using fun (y : {y // y ∈ T.rightOpts}) ↦
    ih y.1.formalBirthday (by have := formalBirthday_lt_of_mem_right y.2; omega) y.1 (le_refl _)
      (hasExpansion_of_mem_right hT y.2) (fun _ hs ↦ hTnoP _ (.of_mem_right y.2 hs))
  classical
  let EL := if h : T.IsLeftEndLike then ((hasExpansion_iff.mp hT).2.1 h).choose else 0
  let ER := if h : T.IsRightEndLike then ((hasExpansion_iff.mp hT).2.2.1 h).choose else 0
  let gL := mk {minusOne} {EL} false false; let gR := mk {ER} {one} false false
  let L' := if T.IsLeftEndLike then insert gL (T.leftOpts.attach.image fL)
    else T.leftOpts.attach.image fL
  let R' := if T.IsRightEndLike then insert gR (T.rightOpts.attach.image fR)
    else T.rightOpts.attach.image fR
  let P := mk L' R' false false
  have hELspec (h : T.IsLeftEndLike) : EL ∈ DE ∧ EL.leftOpts = ∅ ∧ MisereLE DE T EL := by
    simp only [EL, h, ↓reduceDIte]; exact ((hasExpansion_iff.mp hT).2.1 h).choose_spec
  have hERspec (h : T.IsRightEndLike) : ER ∈ DE ∧ ER.rightOpts = ∅ ∧ MisereLE DE ER T := by
    simp only [ER, h, ↓reduceDIte]; exact ((hasExpansion_iff.mp hT).2.2.1 h).choose_spec
  have memL' {a} : a ∈ L' ↔ (T.IsLeftEndLike ∧ a = gL) ∨ ∃ x : {x // x ∈ T.leftOpts}, fL x = a :=
    by by_cases hL : T.IsLeftEndLike <;> simp [L', hL, eq_comm]
  have memR' {b} : b ∈ R' ↔ (T.IsRightEndLike ∧ b = gR) ∨ ∃ y : {y // y ∈ T.rightOpts}, fR y = b :=
    by by_cases hR : T.IsRightEndLike <;> simp [R', hR, eq_comm]
  have hL'ne : L'.Nonempty := by
    by_cases hL : T.IsLeftEndLike; · exact ⟨gL, memL'.mpr (Or.inl ⟨hL, rfl⟩)⟩
    obtain ⟨x, hx⟩ :=
      Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hL (isLeftEndLike_iff.mpr (Or.inl h0))
    exact ⟨fL ⟨x, hx⟩, memL'.mpr (Or.inr ⟨⟨x, hx⟩, rfl⟩)⟩
  have hR'ne : R'.Nonempty := by
    by_cases hR : T.IsRightEndLike; · exact ⟨gR, memR'.mpr (Or.inl ⟨hR, rfl⟩)⟩
    obtain ⟨y, hy⟩ :=
      Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hR (isRightEndLike_iff.mpr (Or.inl h0))
    exact ⟨fR ⟨y, hy⟩, memR'.mpr (Or.inr ⟨⟨y, hy⟩, rfl⟩)⟩
  have hPE : P ∈ DE := DE.dicotic_mem hL'ne hR'ne
    (fun x hx ↦ (memL'.mp hx).elim
      (fun ⟨hL, h⟩ ↦ h ▸ (de_mk_minusOne_leftEnd_props (hELspec hL).1 (hELspec hL).2.1).1)
      (fun ⟨x₀, h⟩ ↦ h ▸ hfLE x₀))
    (fun y hy ↦ (memR'.mp hy).elim
      (fun ⟨hR, h⟩ ↦ h ▸ (de_mk_rightEnd_one_props (hERspec hR).1 (hERspec hR).2.1).1)
      (fun ⟨y₀, h⟩ ↦ h ▸ hfRE y₀))
  have hPeqT : MisereEquiv DE P T := by
    refine ⟨misereLE_of_maintained_and_strong DE.hereditary
        (fun y hy ↦ (memR'.mp (rightOpts_mk L' R' false false ▸ hy)).elim
          (fun ⟨hR, h⟩ ↦ Or.inr ⟨ER, by simp [h, gR], (hERspec hR).2.2⟩)
          (fun ⟨y₀, h⟩ ↦ Or.inl ⟨y₀.1, y₀.2, h ▸ (hfReq y₀).1⟩))
        (fun x hx ↦ Or.inl ⟨fL ⟨x, hx⟩, leftOpts_mk L' R' false false ▸
          memL'.mpr (Or.inr ⟨⟨x, hx⟩, rfl⟩), (hfLeq ⟨x, hx⟩).1⟩)
        (fun hTL ↦ (de_mk_minusOne_leftEnd_props (hELspec hTL).1 (hELspec hTL).2.1).2.2 P
          (leftOpts_mk L' R' false false ▸ memL'.mpr (Or.inl ⟨hTL, rfl⟩)))
        (fun hPR ↦ absurd hPR (by rw [isRightEndLike_mk, Bool.false_eq_true, or_false];
                                   exact hR'ne.ne_empty)),
      misereLE_of_maintained_and_strong DE.hereditary
        (fun y hy ↦ Or.inl ⟨fR ⟨y, hy⟩, rightOpts_mk L' R' false false ▸
          memR'.mpr (Or.inr ⟨⟨y, hy⟩, rfl⟩), (hfReq ⟨y, hy⟩).2⟩)
        (fun x hx ↦ (memL'.mp (leftOpts_mk L' R' false false ▸ hx)).elim
          (fun ⟨hL, h⟩ ↦ Or.inr ⟨EL, by simp [h, gL], (hELspec hL).2.2⟩)
          (fun ⟨x₀, h⟩ ↦ Or.inl ⟨x₀.1, x₀.2, h ▸ (hfLeq x₀).2⟩))
        (fun hPL ↦ absurd hPL (by rw [isLeftEndLike_mk, Bool.false_eq_true, or_false];
                                   exact hL'ne.ne_empty))
        (fun hTR ↦ (de_mk_rightEnd_one_props (hERspec hTR).1 (hERspec hTR).2.1).2.2 P
          (rightOpts_mk L' R' false false ▸ memR'.mpr (Or.inl ⟨hTR, rfl⟩)))⟩
  have hPnoP : NoPSubpos P := fun S hS ↦ by
    rcases isSubposition_iff.mp hS with rfl | ⟨x, hx, hsub⟩ | ⟨y, hy, hsub⟩
    · intro hP; have h0 := hPeqT.1 0 DE.zero_mem; have h1 := hPeqT.2 0 DE.zero_mem
      simp only [add_zero] at h0 h1
      exact hTnoP T (isSubposition_refl T) ((le_antisymm h1 h0).symm.trans hP)
    · rcases memL'.mp (leftOpts_mk L' R' false false ▸ hx) with ⟨hL, rfl⟩ | ⟨x₀, rfl⟩
      · exact (de_mk_minusOne_leftEnd_props (hELspec hL).1 (hELspec hL).2.1).2.1 S hsub
      · exact hfLnoP x₀ S hsub
    · rcases memR'.mp (rightOpts_mk L' R' false false ▸ hy) with ⟨hR, rfl⟩ | ⟨y₀, rfl⟩
      · exact (de_mk_rightEnd_one_props (hERspec hR).1 (hERspec hR).2.1).2.1 S hsub
      · exact hfRnoP y₀ S hsub
  exact ⟨P, hPE, hPeqT, hPnoP⟩

private theorem deadEnding_inv_of_noPSubpos (S : AugGame) (hExp : HasExpansion DE S)
    (hS : IsSimplestForm DE S) (hNoP : ∀ G', IsSubposition G' S → G'.outcome ≠ .P) :
    IsMisereInvertible DE S := by
  induction S using AugGame.inductionOn with | h S ihL ihR =>
  rw [thm_invertibility_characterisation DE hExp, simplestForm_eq_self hS]
  refine ⟨?_, fun x hx ↦ ihL x hx (hasExpansion_of_mem_left hExp hx) (hS.of_mem_left hx)
      (fun _ hs ↦ hNoP _ (.of_mem_left hx hs)), fun y hy ↦ ihR y hy
      (hasExpansion_of_mem_right hExp hy) (hS.of_mem_right hy)
      (fun _ hs ↦ hNoP _ (.of_mem_right hy hs))⟩
  obtain ⟨P, hPE, hPeqS, hPnoP⟩ := exists_mem_de_noP_of_hasExpansion
    S.formalBirthday S (le_refl _) hExp hNoP
  exact isLeftStrong_of_misereLE (misereEquiv_trans (add_conj_congr_equiv hExp
    (hasExpansion_of_mem hPE) (misereEquiv_symm hPeqS))
    (de_noP_inv P.formalBirthday P (le_refl _) hPE hPnoP)).1 isLeftEndLike_zero

/-- **Dead-Ending Invertibility Characterization (Milley–Renault)**: a dead-ending game
`G ∈ \mathcal{E}` is $\mathcal{E}$-invertible iff no subposition of `simplestForm
MisereUniverse.deadEnding G` has outcome `MisereOutcome.P`. -/
theorem thm_deadEnding_invertible {G : AugGame} (hG : G ∈ MisereUniverse.deadEnding) :
    IsMisereInvertible MisereUniverse.deadEnding G ↔
      ∀ G', IsSubposition G' (simplestForm MisereUniverse.deadEnding G) →
        G'.outcome ≠ MisereOutcome.P := by
  have hNoP : ∀ S, HasExpansion DE S → IsSimplestForm DE S → IsMisereInvertible DE S →
      ∀ G', IsSubposition G' S → G'.outcome ≠ .P := fun S ↦ by
    induction S using AugGame.inductionOn with | h S ihL ihR =>
    intro hExp hS hInv G' hsub; have hC := (thm_invertibility_characterisation DE hExp).mp hInv
    rw [simplestForm_eq_self hS] at hC
    rcases isSubposition_iff.mp hsub with rfl | ⟨x, hx, hsub'⟩ | ⟨y, hy, hsub'⟩
    exacts [not_outcome_P_of_isLeftStrong_deadEnding hExp hC.1,
      ihL x hx (hasExpansion_of_mem_left hExp hx) (hS.of_mem_left hx) (hC.2.1 x hx) G' hsub',
      ihR y hy (hasExpansion_of_mem_right hExp hy) (hS.of_mem_right hy) (hC.2.2 y hy) G' hsub']
  exact (inv_simplestForm_equiv_of_misereEquiv DE (hasExpansion_of_mem hG)
    (simplestForm_hasExpansion hG) (misereEquiv_simplestForm DE G)).trans
    ⟨hNoP _ (simplestForm_hasExpansion hG) (simplestForm_isSimplestForm DE G),
     deadEnding_inv_of_noPSubpos _ (simplestForm_hasExpansion hG)
       (simplestForm_isSimplestForm DE G)⟩

end Papers.arxiv_2410_06924
