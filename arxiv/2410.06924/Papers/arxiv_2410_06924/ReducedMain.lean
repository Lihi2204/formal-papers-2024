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
public import Papers.arxiv_2410_06924.Reduced

/-!
# Characterization of Reduced Universes (`arXiv:2410.06924`, Section 4 Main Results)

This module combines the Section 3 invertibility characterization
(`Papers.«arxiv-2410.06924».Invertibility`) with the Section 4 day-one classification and
killer-game theory (`Papers.«arxiv-2410.06924».Reduced`) to prove all main propositions,
corollaries, and theorems of Section 4 of Alfie Davies and Vishal Yadav, *"Invertibility in the
Misère Multiverse"* (`arXiv:2410.06924`, *The Electronic Journal of Combinatorics*, DOI
`10.37236/13504`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.06924».cor_birth_one_invert`: birthday-1 invertibility criterion
  (`cor:birth-1-invert`).
- `Papers.«arxiv-2410.06924».cor_invertible_birthdays`: every non-reduced universe admits
  $\mathcal{U}$-invertible games in $\hat{\mathcal{U}}$ of every formal birthday `n : ℕ`
  (`cor:invertible-birthdays`).
- `Papers.«arxiv-2410.06924».prop_disintegrator`, `Papers.«arxiv-2410.06924».prop_starkiller`,
  `Papers.«arxiv-2410.06924».prop_super_starkiller`: exact invertibility characterizations for
  `1`, `*`, and `{■, 0 | 0}` (`prop:disintegrator`, `prop:starkiller`, `prop:super-starkiller`).
- `Papers.«arxiv-2410.06924».cor_deadEnding_star_invertible`: `*` is invertible in a dead-ending
  universe $\mathcal{U} \subseteq \mathcal{E}$ iff $\mathcal{U} = \mathcal{D}$.
- `Papers.«arxiv-2410.06924».thm_birth_one_invertible_exists`: characterization of universes
  containing a $\mathcal{U}$-invertible plain game of formal birthday `1`.
- `Papers.«arxiv-2410.06924».thm_reduced`: characterization of reduced universes (`thm:reduced`).

## Source correspondence

- `cor:invertible-birthdays` (`paper.tex`, lines 916–934):
  `Papers.«arxiv-2410.06924».cor_invertible_birthdays`.
- `cor:birth-1-invert` (`paper.tex`, lines 1021–1034):
  `Papers.«arxiv-2410.06924».cor_birth_one_invert`.
- `prop:disintegrator` (`paper.tex`, lines 1092–1097):
  `Papers.«arxiv-2410.06924».prop_disintegrator`.
- `prop:starkiller` (`paper.tex`, lines 1134–1138):
  `Papers.«arxiv-2410.06924».prop_starkiller`.
- Dead-ending `*` corollary (`paper.tex`, lines 1153–1167):
  `Papers.«arxiv-2410.06924».cor_deadEnding_star_invertible`.
- Birthday-1 invertible existence theorem (`paper.tex`,
  lines 1173–1184): `Papers.«arxiv-2410.06924».thm_birth_one_invertible_exists`.
- `prop:super-starkiller` (`paper.tex`, lines 1231–1236):
  `Papers.«arxiv-2410.06924».prop_super_starkiller`.
- `thm:reduced` (`paper.tex`, lines 1289–1307):
  `Papers.«arxiv-2410.06924».thm_reduced`.
-/

public section

namespace Papers.arxiv_2410_06924

open SetTheory SetTheory.AugGame

/-! ### 1. Birthday-One Invertibility and Invertible Birthdays -/

/-- **Birthday-1 Invertibility Criterion (`cor:birth-1-invert`)**: for any misère universe `U` and
any `G ∈ \hat{U}` of formal birthday `1`, `G` is `U`-invertible iff `G + conj G` is Left
`U`-strong. -/
theorem cor_birth_one_invert {U : MisereUniverse} {G : AugGame}
    (hExp : HasExpansion U G) (hb : G.formalBirthday = 1) :
    IsMisereInvertible U G ↔ IsLeftStrong U (G + conj G) := by
  refine ⟨fun hInv ↦ ((thm_invertibility_characterisation U hExp).mp hInv).1,
    fun hLS ↦ isMisereInvertible_of_hasExpansion_formalBirthday_one_isLeftStrong hExp hb hLS⟩

private theorem eq_zero_of_formalBirthday_eq_zero {G : AugGame} (hb : G.formalBirthday = 0) :
    G = 0 := by
  have hL : G.leftOpts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have := formalBirthday_lt_of_mem_left hx; omega
  have hR : G.rightOpts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
    have := formalBirthday_lt_of_mem_right hy; omega
  have hT : (G.hasLeftTomb || G.hasRightTomb) = false := by
    by_contra ht
    have h1 : (G.hasLeftTomb || G.hasRightTomb) = true := Bool.eq_true_of_not_eq_false ht
    rw [← mk_eta G, formalBirthday_mk] at hb
    simp [hL, hR, h1] at hb
  rw [Bool.or_eq_false_iff] at hT
  exact AugGame.ext (hL.trans leftOpts_zero.symm) (hR.trans rightOpts_zero.symm)
    (hT.1.trans hasLeftTomb_zero.symm) (hT.2.trans hasRightTomb_zero.symm)

private theorem zero_mem_rightOpts_of_conj_leftOpts {G : AugGame}
    (h0 : (0 : AugGame) ∈ (conj G).leftOpts) : (0 : AugGame) ∈ G.rightOpts := by
  rw [leftOpts_conj, Finset.mem_image] at h0
  rcases h0 with ⟨y, hy, hy0⟩
  have : y = 0 := by simpa [conj_zero] using congrArg conj hy0
  rwa [← this]

private theorem formalBirthday_nsmul_of_birthday_one {G : AugGame}
    (hb : G.formalBirthday = 1) (hOpt : (0 : AugGame) ∈ G.leftOpts ∨ (0 : AugGame) ∈ G.rightOpts) :
    ∀ n : ℕ, (n • G).formalBirthday = n
  | 0 => by simp
  | n + 1 => by
    have ih := formalBirthday_nsmul_of_birthday_one hb hOpt n
    have hOptZeroL : ∀ x ∈ G.leftOpts, x = 0 := fun x hx ↦ by
      have hlt := formalBirthday_lt_of_mem_left hx
      exact eq_zero_of_formalBirthday_eq_zero (by omega)
    have hOptZeroR : ∀ y ∈ G.rightOpts, y = 0 := fun y hy ↦ by
      have hlt := formalBirthday_lt_of_mem_right hy
      exact eq_zero_of_formalBirthday_eq_zero (by omega)
    have hAddLe : ∀ A : AugGame, (A + G).formalBirthday ≤ A.formalBirthday + 1 := fun A ↦ by
      induction A using AugGame.inductionOn with
      | h A ihL ihR =>
        rw [← mk_eta (A + G), formalBirthday_mk]
        refine max_le (max_le ?_ ?_) (by split_ifs <;> omega)
        · rw [Finset.sup_le_iff]
          intro u hu
          rcases Finset.mem_union.mp (leftOpts_add A G ▸ hu) with h1 | h2
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
            have hlt := formalBirthday_lt_of_mem_left ha
            have hle := ihL a ha
            omega
          · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h2
            rw [hOptZeroL g hg, add_zero]
        · rw [Finset.sup_le_iff]
          intro u hu
          rcases Finset.mem_union.mp (rightOpts_add A G ▸ hu) with h1 | h2
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
            have hlt := formalBirthday_lt_of_mem_right ha
            have hle := ihR a ha
            omega
          · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h2
            rw [hOptZeroR g hg, add_zero]
    have hGe : n < (n • G + G).formalBirthday := by
      rcases hOpt with h0L | h0R
      · have hMem : n • G ∈ (n • G + G).leftOpts := by
          rw [leftOpts_add]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, h0L, add_zero (n • G)⟩)
        simpa [ih] using formalBirthday_lt_of_mem_left hMem
      · have hMem : n • G ∈ (n • G + G).rightOpts := by
          rw [rightOpts_add]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, h0R, add_zero (n • G)⟩)
        simpa [ih] using formalBirthday_lt_of_mem_right hMem
    rw [succ_nsmul]
    have hLe := hAddLe (n • G)
    omega

private theorem hasExpansion_nsmul {U : MisereUniverse} {G : AugGame} (hExp : HasExpansion U G) :
    ∀ n : ℕ, HasExpansion U (n • G)
  | 0 => by simp
  | n + 1 => by rw [succ_nsmul]; exact (hasExpansion_nsmul hExp n).add hExp

private theorem isMisereInvertible_nsmul {U : MisereUniverse} {G : AugGame}
    (hExp : HasExpansion U G) (hInv : IsMisereInvertible U G) :
    ∀ n : ℕ, IsMisereInvertible U (n • G)
  | 0 => by simp [zero_isMisereInvertible U]
  | n + 1 => by
    obtain ⟨H₁, hH₁U, hEq₁⟩ := isMisereInvertible_iff.mp (isMisereInvertible_nsmul hExp hInv n)
    obtain ⟨H₂, hH₂U, hEq₂⟩ := isMisereInvertible_iff.mp hInv
    refine isMisereInvertible_iff.mpr ⟨H₁ + H₂, U.add_mem hH₁U hH₂U, ?_⟩
    rw [succ_nsmul, show n • G + G + (H₁ + H₂) = (n • G + H₁) + (G + H₂) by ac_rfl]
    have h1 := hasExpansion_add_congr
      ((hasExpansion_nsmul hExp n).add (hasExpansion_of_mem hH₁U))
      (hasExpansion_zero U) (hExp.add (hasExpansion_of_mem hH₂U)) hEq₁
    rw [zero_add] at h1
    exact misereEquiv_trans h1 hEq₂

/-- Every non-zero `U`-simplest, `U`-invertible game `S ∈ \hat{U}` has a `U`-simplest,
`U`-invertible subposition `G' ∈ \hat{U}` of formal birthday `1`. -/
theorem exists_simplestForm_birthday_one_invertible {U : MisereUniverse} :
    ∀ (N : ℕ) (S : AugGame), S.formalBirthday ≤ N → HasExpansion U S → IsSimplestForm U S →
      IsMisereInvertible U S → 1 ≤ S.formalBirthday →
      ∃ G' : AugGame, IsSubposition G' S ∧ HasExpansion U G' ∧ IsSimplestForm U G' ∧
        IsMisereInvertible U G' ∧ G'.formalBirthday = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro S hN hExp hS hInv hPos
    by_cases hOne : S.formalBirthday = 1
    · exact ⟨S, isSubposition_refl S, hExp, hS, hInv, hOne⟩
    · have hGe2 : 2 ≤ S.formalBirthday := by omega
      have hOptPos : (∃ x ∈ S.leftOpts, 1 ≤ x.formalBirthday) ∨
          (∃ y ∈ S.rightOpts, 1 ≤ y.formalBirthday) := by
        by_contra hAll0
        push Not at hAll0
        have hLe1 : S.formalBirthday ≤ 1 := by
          rw [← mk_eta S, formalBirthday_mk]
          refine max_le (max_le ?_ ?_) (by split_ifs <;> omega)
          · rw [Finset.sup_le_iff]; intro x hx; have := hAll0.1 x hx; omega
          · rw [Finset.sup_le_iff]; intro y hy; have := hAll0.2 y hy; omega
        omega
      have hChar := (thm_invertibility_characterisation U hExp).mp hInv
      rw [simplestForm_eq_self hS] at hChar
      rcases hOptPos with ⟨x, hx, hxPos⟩ | ⟨y, hy, hyPos⟩
      · have hlt := formalBirthday_lt_of_mem_left hx
        obtain ⟨G', hSub, hGExp, hGS, hGInv, hGb⟩ := ih x.formalBirthday (by omega) x (le_refl _)
          (hasExpansion_of_mem_left hExp hx) (hS.of_mem_left hx) (hChar.2.1 x hx) hxPos
        exact ⟨G', IsSubposition.of_mem_left hx hSub, hGExp, hGS, hGInv, hGb⟩
      · have hlt := formalBirthday_lt_of_mem_right hy
        obtain ⟨G', hSub, hGExp, hGS, hGInv, hGb⟩ := ih y.formalBirthday (by omega) y (le_refl _)
          (hasExpansion_of_mem_right hExp hy) (hS.of_mem_right hy) (hChar.2.2 y hy) hyPos
        exact ⟨G', IsSubposition.of_mem_right hy hSub, hGExp, hGS, hGInv, hGb⟩

/-- **Invertible Birthdays (`cor:invertible-birthdays`)**: if a misère universe `U` is not reduced,
then for every `n : ℕ` there exists a `U`-invertible game `G ∈ \hat{U}` of formal birthday `n`. -/
theorem cor_invertible_birthdays {U : MisereUniverse} (hNotRed : ¬ IsReducedUniverse U) (n : ℕ) :
    ∃ G : AugGame, HasExpansion U G ∧ IsMisereInvertible U G ∧ G.formalBirthday = n := by
  obtain ⟨G₀, hG₀U, hNe0, hInv0⟩ := not_isReducedUniverse_iff.mp hNotRed
  set S := simplestForm U G₀
  have hSExp : HasExpansion U S := simplestForm_hasExpansion hG₀U
  have hSS : IsSimplestForm U S := simplestForm_isSimplestForm U G₀
  have hSInv : IsMisereInvertible U S :=
    (inv_simplestForm_equiv_of_misereEquiv U (hasExpansion_of_mem hG₀U) hSExp
      (misereEquiv_simplestForm U G₀)).mp hInv0
  have hSPos : 1 ≤ S.formalBirthday := by
    by_contra h0
    have hEq0 : S = 0 := eq_zero_of_formalBirthday_eq_zero (by omega)
    exact hNe0 (hEq0 ▸ misereEquiv_simplestForm U G₀)
  obtain ⟨G', -, hG'Exp, hG'S, hG'Inv, hG'b⟩ :=
    exists_simplestForm_birthday_one_invertible S.formalBirthday S (le_refl _) hSExp hSS hSInv hSPos
  have hZeroOpt : (0 : AugGame) ∈ G'.leftOpts ∨ (0 : AugGame) ∈ G'.rightOpts := by
    rcases simplestForm_formalBirthday_one_cases hG'b hG'S with
      rfl | h | rfl | rfl | h | rfl | h | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (zero_mem_rightOpts_of_conj_leftOpts (by rw [h]; simp))
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr (zero_mem_rightOpts_of_conj_leftOpts (by rw [h]; simp))
    · exact Or.inl (by simp)
    · exact Or.inr (zero_mem_rightOpts_of_conj_leftOpts (by rw [h]; simp))
    · exact Or.inl (by simp)
  exact ⟨n • G', hasExpansion_nsmul hG'Exp n, isMisereInvertible_nsmul hG'Exp hG'Inv n,
    formalBirthday_nsmul_of_birthday_one hG'b hZeroOpt n⟩

/-! ### 2. Disintegrator, Starkiller, and Super Starkiller Invertibility Propositions -/

/-- **Disintegrator Invertibility Proposition (`prop:disintegrator`)**: if `1 ∈ \hat{U}`, then
`1` is `U`-invertible iff `U` contains no Left end that is a disintegrator. -/
theorem prop_disintegrator {U : MisereUniverse} (hExp : HasExpansion U one) :
    IsMisereInvertible U one ↔ ¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsDisintegrator X := by
  rw [cor_birth_one_invert hExp formalBirthday_one, conj_one]
  exact isLeftStrong_one_add_minusOne_iff U

/-- **Starkiller Invertibility Proposition (`prop:starkiller`)**: for any misère universe `U`,
`*` is `U`-invertible iff `U` contains no Left end that is a starkiller. -/
theorem prop_starkiller (U : MisereUniverse) :
    IsMisereInvertible U star ↔ ¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsStarkiller X := by
  have hStarU : star ∈ U := by rw [star_def]; exact U.mk_zero_zero_mem
  rw [cor_birth_one_invert (hasExpansion_of_mem hStarU) formalBirthday_star, conj_star]
  exact isLeftStrong_star_add_star_iff U

/-- **Dead-Ending `*` Corollary**: in any dead-ending misère universe `U ⊆ E`, `*` is
`U`-invertible iff `U = D` (the dicot universe). -/
theorem cor_deadEnding_star_invertible {U : MisereUniverse}
    (hDE : (U : Set AugGame) ⊆ (MisereUniverse.deadEnding : Set AugGame)) :
    IsMisereInvertible U star ↔ U = MisereUniverse.dicot := by
  have hStarU : star ∈ (U : Set AugGame) := by rw [star_def]; exact U.mk_zero_zero_mem
  have hConjProp := (hasConjugateProperty_iff.mp (thm_conjugate_property U)) star hStarU
  refine ⟨fun hInv ↦ (isConjInvertible_star_subset_deadEnding_iff hDE).mp (hConjProp hInv),
    fun hEq ↦ ?_⟩
  obtain ⟨hConjMem, hEq0⟩ := isConjInvertible_iff.mp
    ((isConjInvertible_star_subset_deadEnding_iff hDE).mpr hEq)
  exact isMisereInvertible_iff.mpr ⟨conj star, hConjMem, hEq0⟩

/-- **Birthday-One Plain Invertibility Theorem**: a misère universe `U` contains a `U`-invertible
plain game `G ∈ U` of formal birthday `1` iff either `U` contains no Left-end starkiller or
`1 ∈ U` and `U` contains no Left-end disintegrator. -/
theorem thm_birth_one_invertible_exists (U : MisereUniverse) :
    (∃ G ∈ U, G.formalBirthday = 1 ∧ IsMisereInvertible U G) ↔
      (¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsStarkiller X) ∨
        (one ∈ U ∧ ¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsDisintegrator X) := by
  constructor
  · rintro ⟨G, hGU, hb, hInv⟩
    rcases isPlain_formalBirthday_one_cases (U.isPlain hGU) hb with rfl | rfl | rfl
    · exact Or.inr ⟨hGU, (prop_disintegrator (hasExpansion_of_mem hGU)).mp hInv⟩
    · have hOneU : one ∈ U := conj_minusOne ▸ U.conj_mem hGU
      have hOneInv : IsMisereInvertible U one := by
        obtain ⟨H, hHU, hEq⟩ := isMisereInvertible_iff.mp hInv
        refine isMisereInvertible_iff.mpr ⟨conj H, U.conj_mem hHU, ?_⟩
        have hC := (misereEquiv_conj_iff U.conjClosed).mpr hEq
        rwa [conj_add, conj_minusOne, conj_zero] at hC
      exact Or.inr ⟨hOneU, (prop_disintegrator (hasExpansion_of_mem hOneU)).mp hOneInv⟩
    · exact Or.inl ((prop_starkiller U).mp hInv)
  · rintro (hNoSk | ⟨hOneU, hNoDis⟩)
    · exact ⟨star, by rw [star_def]; exact U.mk_zero_zero_mem, formalBirthday_star,
        (prop_starkiller U).mpr hNoSk⟩
    · exact ⟨one, hOneU, formalBirthday_one,
        (prop_disintegrator (hasExpansion_of_mem hOneU)).mpr hNoDis⟩

/-- **Super Starkiller Invertibility Proposition (`prop:super-starkiller`)**: if
`{■, 0 | 0} ∈ \hat{U}`, then `{■, 0 | 0}` is `U`-invertible iff `U` contains no Left end that is a
super starkiller. -/
theorem prop_super_starkiller {U : MisereUniverse} (hExp : HasExpansion U tombStarLeft) :
    IsMisereInvertible U tombStarLeft ↔ ¬ ∃ X ∈ U, X.IsLeftEnd ∧ IsSuperStarkiller X := by
  rw [cor_birth_one_invert hExp formalBirthday_tombStarLeft]
  exact isLeftStrong_tombStarLeft_add_conj_iff U

/-! ### 3. Characterization of Reduced Universes (`thm:reduced`) -/

private theorem isMisereInvertible_conj_iff {U : MisereUniverse} {G : AugGame} :
    IsMisereInvertible U (conj G) ↔ IsMisereInvertible U G := by
  have hFwd : ∀ {A : AugGame}, IsMisereInvertible U A → IsMisereInvertible U (conj A) := by
    intro A hInv
    obtain ⟨H, hHU, hEq⟩ := isMisereInvertible_iff.mp hInv
    refine isMisereInvertible_iff.mpr ⟨conj H, U.conj_mem hHU, ?_⟩
    have hC := (misereEquiv_conj_iff U.conjClosed).mpr hEq
    rwa [conj_add, conj_zero] at hC
  exact ⟨fun h ↦ by simpa [conj_conj] using hFwd h, hFwd⟩

/-- **Characterization of Reduced Universes (`thm:reduced`)**: a misère universe `U` is reduced iff
1. whenever `1 ∈ \hat{U}`, `U` contains a Left-end disintegrator;
2. `U` contains a Left-end starkiller;
3. whenever `{■, 0 | 0} ∈ \hat{U}`, `U` contains a Left-end super starkiller;
4. `{■, 0 | ·} ∉ \hat{U}`; and
5. `{■, 0 | 0, ■} ∉ \hat{U}`. -/
theorem thm_reduced (U : MisereUniverse) :
    IsReducedUniverse U ↔
      (HasExpansion U one → ∃ X ∈ U, X.IsLeftEnd ∧ IsDisintegrator X) ∧
      (∃ X ∈ U, X.IsLeftEnd ∧ IsStarkiller X) ∧
      (HasExpansion U tombStarLeft → ∃ X ∈ U, X.IsLeftEnd ∧ IsSuperStarkiller X) ∧
      ¬ HasExpansion U tombZeroLeft ∧
      ¬ HasExpansion U tombStarBoth := by
  constructor
  · intro hRed
    have hRem := reduced_not_hasExpansion_remaining_forms hRed
    refine ⟨?_, ?_, ?_, hRem.1, hRem.2⟩
    · intro hOneExp
      by_contra hNoDis
      exact not_isReducedUniverse_of_hasExpansion_isMisereInvertible hOneExp
        (not_misereEquiv_zero_one U) ((prop_disintegrator hOneExp).mpr hNoDis) hRed
    · by_contra hNoSk
      have hStarU : star ∈ U := by rw [star_def]; exact U.mk_zero_zero_mem
      exact not_isReducedUniverse_of_hasExpansion_isMisereInvertible (hasExpansion_of_mem hStarU)
        (not_misereEquiv_zero_star U) ((prop_starkiller U).mpr hNoSk) hRed
    · intro hTSLExp
      by_contra hNoSSk
      exact not_isReducedUniverse_of_hasExpansion_isMisereInvertible hTSLExp
        (not_misereEquiv_zero_tombStarLeft U) ((prop_super_starkiller hTSLExp).mpr hNoSSk) hRed
  · rintro ⟨h1, h2, h3, h4, h5⟩
    by_contra hNotRed
    obtain ⟨G₀, hG₀U, hNe0, hInv0⟩ := not_isReducedUniverse_iff.mp hNotRed
    set S := simplestForm U G₀
    have hSExp : HasExpansion U S := simplestForm_hasExpansion hG₀U
    have hSS : IsSimplestForm U S := simplestForm_isSimplestForm U G₀
    have hSInv : IsMisereInvertible U S :=
      (inv_simplestForm_equiv_of_misereEquiv U (hasExpansion_of_mem hG₀U) hSExp
        (misereEquiv_simplestForm U G₀)).mp hInv0
    have hSPos : 1 ≤ S.formalBirthday := by
      by_contra h0
      have hEq0 : S = 0 := eq_zero_of_formalBirthday_eq_zero (by omega)
      exact hNe0 (hEq0 ▸ misereEquiv_simplestForm U G₀)
    obtain ⟨G', -, hG'Exp, hG'S, hG'Inv, hG'b⟩ :=
      exists_simplestForm_birthday_one_invertible S.formalBirthday S (le_refl _)
        hSExp hSS hSInv hSPos
    rcases simplestForm_formalBirthday_one_cases hG'b hG'S with
      rfl | h | rfl | rfl | h | rfl | h | rfl
    · exact ((prop_disintegrator hG'Exp).mp hG'Inv) (h1 hG'Exp)
    · have hExp1 : HasExpansion U one := h ▸ hG'Exp.conj
      have hInv1 : IsMisereInvertible U one := h ▸ isMisereInvertible_conj_iff.mpr hG'Inv
      exact ((prop_disintegrator hExp1).mp hInv1) (h1 hExp1)
    · exact ((prop_starkiller U).mp hG'Inv) h2
    · exact h4 hG'Exp
    · exact h4 (h ▸ hG'Exp.conj)
    · exact ((prop_super_starkiller hG'Exp).mp hG'Inv) (h3 hG'Exp)
    · have hExpTSL : HasExpansion U tombStarLeft := h ▸ hG'Exp.conj
      have hInvTSL : IsMisereInvertible U tombStarLeft :=
        h ▸ isMisereInvertible_conj_iff.mpr hG'Inv
      exact ((prop_super_starkiller hExpTSL).mp hInvTSL) (h3 hExpTSL)
    · exact h5 hG'Exp

end Papers.arxiv_2410_06924
