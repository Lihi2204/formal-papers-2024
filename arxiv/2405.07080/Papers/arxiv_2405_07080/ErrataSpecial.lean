module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Allen, José J. La Luz, Stephen
   Majewicz, Marcos Zyman, "Pseudocentralizers and the Chermak Delgado Measure of the Mod
   $p^{n}$ Heisenberg Group", arXiv:2405.07080, https://arxiv.org/abs/2405.07080. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07080.InjectiveSets


/-!
# Special Generating Set and Proper Commutativity Errata (`arXiv:2405.07080`)

This module formalizes compiling counterexamples on genuine `ModHeisenberg` carriers for the
errata around special generating sets, supercommuting generators, proper commutativity, and
injective sets in Allen–La Luz–Majewicz–Zyman (`arXiv:2405.07080`), contrasting them with the
repaired statements in `Representation.lean`:

1. **Literal Lemma `super` (1) failure (`super_one_literal_false_example`)**:
   In $\mathcal{H}(3^2)$, taking $S = \{h_0, h, h_1\}$ with $h_0 = (1, 0, 0)$, $h = (0, 0, 1)$,
   and $h_1 = (0, 0, 2)$ gives a special generating set (witnessed by $h_0$) with
   $h, h_1 \in S^\dagger$, $\nu(h) = \nu(S^\dagger) = 0$, and $[h_1, h] = 1$. Because $h$ itself is
   not the special-witness generator ($h_1 \sim h^2$), no $w, r'_1, r'_3$ satisfy
   $0 \le r'_1, r'_3 < 3^{\nu(h_1)} = 1$, $r'_1 + r'_3 > 0$, and
   $h_1 \sim h^w (r'_1, 0, r'_3)^{3^{2 - \nu(h)}}$.

2. **Literal Lemma `l:Properly` and Lemma `l:Special` failure (`properly_literal_false_example`,
   `special_literal_false_example`)**:
   In $\mathcal{H}(3^4)$, taking $S = \{h_0, h_1, h_2\}$ with $h_0 = (3, 0, 0)$, $h_1 = (0, 0, 3)$,
   and $h_2 = (0, 0, 27)$ gives a special generating set (witnessed by $h_0$) with
   $\nu(h_1) = \nu(S^\dagger) = 1$, while $h_2 \in S^\dagger - \{h_1\}$ commutes with $h_1$ and
   supercommutes with $h_1$ (via $(r'_1, r'_3) = (0, 1)$), yet commutes improperly with $h_1$
   since $[(0, 0, 1), {}_\nu h_1]|_2 = 0$ has valuation $4 \ge 1 = \nu(h_1)$. Moreover,
   $\{h_1, h_0\}$ satisfies all clauses of Definition `d:InjectiveSet1` with
   $\mu(h_1, h_0) = 1 \le 4 = \mu(h_1, h_2)$ (and symmetrically $\mu(h_0, h_1) = 1 \le 3 =
   \mu(h_0, h_2)$), demonstrating that Lemma `l:Special` likewise requires $h_1$ to be the
   special-witness generator as well as the normalization of Lemma `super` (2).

3. **Need for Lemma `super` (2) even at the special-witness generator
   (`special_at_non_supercommuting_improper_example`)**:
   In $\mathcal{H}(3^3)$, $S = \{(3, 0, 0), (3, 0, 9)\}$ is special at $h_1 = (3, 0, 0)$
   (`IsSpecialGenSetAt`), and $h_2 = (3, 0, 9)$ commutes with $h_1$ and satisfies the
   $\mu$-minimality clause of Definition `d:InjectiveSet1`, yet $h_2$ is neither supercommuting
   nor properly commuting with $h_1$ until Lemma `super` (2) replaces $h_2$ by $h_1^{-1} h_2$.

All declarations live inside `namespace Papers.arxiv_2405_07080`.
-/

@[expose] public section

namespace Papers.arxiv_2405_07080

open Subgroup TauCeti

section Helpers

private lemma not_mem_center_mkVec {r : ℕ} {a b c : ZMod r}
    (h : a ≠ 0 ∨ c ≠ 0) : mkVec a b c ∉ center (ModHeisenberg r) := by
  rw [mem_center_iff]
  rintro ⟨ha, hc⟩
  rcases h with hne | hne
  · exact hne ha
  · exact hne hc

private lemma not_equivModCenter_pow_of_y_eq_zero {p n : ℕ}
    {S : Set (ModHeisenberg (p ^ n))} {h₀ : ModHeisenberg (p ^ n)} (hy0 : h₀.y = 0)
    (hne : ∀ x ∈ S, x ≠ h₀ → x.y ≠ 0) :
    ∀ x ∈ nonCentral S, x ≠ h₀ → ∀ w : ℕ, ¬ (x ~ₕ h₀ ^ w) := by
  intro x hx hneq w heq
  rw [mem_nonCentral_iff] at hx
  rw [equivModCenter_iff_eq_xy, pow_eq_mkVec] at heq
  exact hne x hx.1 hneq (by simpa [hy0] using heq.2)

end Helpers

section SuperOneErratum

private lemma mod9_setup :
    let h₀ : ModHeisenberg (3 ^ 2) := mkVec 1 0 0
    let h : ModHeisenberg (3 ^ 2) := mkVec 0 0 1
    let h₁ : ModHeisenberg (3 ^ 2) := mkVec 0 0 2
    let S : Set (ModHeisenberg (3 ^ 2)) := {h₀, h, h₁}
    let H : Subgroup (ModHeisenberg (3 ^ 2)) := Subgroup.closure S
    IsSpecialGenSet H S ∧
      IsSpecialGenSetAt H S h₀ ∧
      ¬ IsSpecialGenSetAt H S h ∧
      h ∈ nonCentral S ∧
      nuElt h = nuSet (nonCentral S) ∧
      nuElt h = 0 ∧
      h₁ ∈ nonCentral S ∧
      h₁ ≠ h ∧
      Commute h₁ h ∧
      nuElt h₁ = 0 ∧
      (h₁ ~ₕ h ^ 2) := by
  intro h₀ h h₁ S H
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h1k : zmodPartK (1 : ZMod (3 ^ 2)) = 0 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 1) (k₀ := 0) (by omega) (by decide) (by decide)
  have h2k : zmodPartK (2 : ZMod (3 ^ 2)) = 0 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 2) (k₀ := 0) (by omega) (by decide) (by decide)
  have h0k : zmodPartK (0 : ZMod (3 ^ 2)) = 2 := (zmodPartK_eq_n_iff hp3).mpr rfl
  have hnu_h0 : nuElt h₀ = 0 := by rw [nuElt_def]; simp [h₀, h1k, h0k]
  have hnu_h : nuElt h = 0 := by rw [nuElt_def]; simp [h, h1k, h0k]
  have hnu_h1 : nuElt h₁ = 0 := by rw [nuElt_def]; simp [h₁, h2k, h0k]
  have hh0_nc : h₀ ∈ nonCentral S :=
    (mem_nonCentral_iff).mpr ⟨by simp [S], not_mem_center_mkVec (Or.inl (by decide))⟩
  have hh_nc : h ∈ nonCentral S :=
    (mem_nonCentral_iff).mpr ⟨by simp [S], not_mem_center_mkVec (Or.inr (by decide))⟩
  have hh1_nc : h₁ ∈ nonCentral S :=
    (mem_nonCentral_iff).mpr ⟨by simp [S], not_mem_center_mkVec (Or.inr (by decide))⟩
  have hnuS : nuSet (nonCentral S) = 0 :=
    Nat.eq_zero_of_le_zero ((nuSet_le_nuElt hh0_nc).trans hnu_h0.le)
  have hspec0 : ∀ x ∈ nonCentral S, x ≠ h₀ → ∀ w : ℕ, ¬ (x ~ₕ h₀ ^ w) :=
    not_equivModCenter_pow_of_y_eq_zero rfl fun x hx hne ↦ by
      rcases (by simpa [S] using hx : x = h₀ ∨ x = h ∨ x = h₁) with rfl | rfl | rfl
      · exact absurd rfl hne
      · decide
      · decide
  have hS_at0 : IsSpecialGenSetAt H S h₀ := ⟨rfl, hh0_nc, hnu_h0.trans hnuS.symm, hspec0⟩
  have hne1 : h₁ ≠ h := fun heq ↦
    (by decide : (2 : ZMod (3 ^ 2)) ≠ 1) (congrArg HeisenbergGroup.y heq)
  have hcomm : Commute h₁ h := by
    change h₁ * h = h * h₁
    ext <;> decide
  have h_pow : h₁ ~ₕ h ^ 2 := by
    rw [equivModCenter_iff_eq_xy, pow_eq_mkVec]
    exact ⟨by decide, by decide⟩
  have h_not_at_h : ¬ IsSpecialGenSetAt H S h := fun hSh ↦ hSh.2.2.2 h₁ hh1_nc hne1 2 h_pow
  exact ⟨hS_at0.isSpecialGenSet, hS_at0, h_not_at_h, hh_nc, hnu_h.trans hnuS.symm, hnu_h,
    hh1_nc, hne1, hcomm, hnu_h1, h_pow⟩

/-- **Counterexample to literal Lemma `super` (1)**:
in `ModHeisenberg (3 ^ 2)`, `S = {h₀, h, h₁}` with `h₀ = mkVec 1 0 0`, `h = mkVec 0 0 1`,
`h₁ = mkVec 0 0 2` is a special generating set for `H = Subgroup.closure S` (witnessed by `h₀`),
`h ∈ nonCentral S` satisfies `nuElt h = nuSet (nonCentral S) = 0`, and `h₁ ∈ nonCentral S - {h}`
commutes with `h`, yet no `w, r₁', r₃' : ℕ` satisfy `r₁', r₃' < 3 ^ nuElt h₁`, `0 < r₁' + r₃'`,
and `h₁ ~ₕ h ^ w * (mkVec r₁' 0 r₃') ^ 3 ^ (2 - nuElt h)` (because `nuElt h₁ = 0` forces
`r₁' = r₃' = 0`). -/
theorem super_one_literal_false_example :
    let h₀ : ModHeisenberg (3 ^ 2) := mkVec 1 0 0
    let h : ModHeisenberg (3 ^ 2) := mkVec 0 0 1
    let h₁ : ModHeisenberg (3 ^ 2) := mkVec 0 0 2
    let S : Set (ModHeisenberg (3 ^ 2)) := {h₀, h, h₁}
    let H : Subgroup (ModHeisenberg (3 ^ 2)) := Subgroup.closure S
    IsSpecialGenSet H S ∧
      (nonCentral S).Nonempty ∧
      h ∈ nonCentral S ∧
      nuElt h = nuSet (nonCentral S) ∧
      nuElt h = 0 ∧
      h₁ ∈ nonCentral S ∧
      h₁ ≠ h ∧
      Commute h₁ h ∧
      nuElt h₁ = 0 ∧
      ¬ ∃ w r₁' r₃' : ℕ,
        r₁' < 3 ^ nuElt h₁ ∧ r₃' < 3 ^ nuElt h₁ ∧ 0 < r₁' + r₃' ∧
          (h₁ ~ₕ h ^ w *
            (mkVec (r₁' : ZMod (3 ^ 2)) 0 (r₃' : ZMod (3 ^ 2))) ^ 3 ^ (2 - nuElt h)) := by
  obtain ⟨hspec, _, _, hh_nc, hnu_eq, hnu_h, hh1_nc, hne1, hcomm, hnu_h1, _⟩ := mod9_setup
  refine ⟨hspec, ⟨_, hh_nc⟩, hh_nc, hnu_eq, hnu_h, hh1_nc, hne1, hcomm, hnu_h1, ?_⟩
  rintro ⟨w, r₁', r₃', hr₁, hr₃, hpos, _⟩
  rw [hnu_h1, pow_zero] at hr₁ hr₃
  omega

/-- Contrast with the repaired statement `super_one`: in `super_one_literal_false_example`,
`S` is special at `h₀` (`IsSpecialGenSetAt H S h₀`), whereas `S` is not special at `h` because
`h₁ ~ₕ h ^ 2` (`¬ IsSpecialGenSetAt H S h`). Whenever `IsSpecialGenSetAt H' S' h'` holds,
`super_one` yields the repaired supercommuting representation. -/
theorem super_one_repair_contrast_example :
    let h₀ : ModHeisenberg (3 ^ 2) := mkVec 1 0 0
    let h : ModHeisenberg (3 ^ 2) := mkVec 0 0 1
    let h₁ : ModHeisenberg (3 ^ 2) := mkVec 0 0 2
    let S : Set (ModHeisenberg (3 ^ 2)) := {h₀, h, h₁}
    let H : Subgroup (ModHeisenberg (3 ^ 2)) := Subgroup.closure S
    IsSpecialGenSetAt H S h₀ ∧ ¬ IsSpecialGenSetAt H S h ∧ (h₁ ~ₕ h ^ 2) := by
  obtain ⟨_, hS0, hnS, _, _, _, _, _, _, _, h_pow⟩ := mod9_setup
  exact ⟨hS0, hnS, h_pow⟩

/-- Direct interface showing `IsSpecialGenSetAt H S h` supplies the exact hypotheses required by
the repaired theorem `super_one`. -/
theorem super_one_of_isSpecialGenSetAt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S : Set (ModHeisenberg (p ^ n))}
    {h h₁ : ModHeisenberg (p ^ n)} (hS : IsSpecialGenSetAt H S h)
    (hh₁ : h₁ ∈ nonCentral S) (hne : h₁ ≠ h) (hcomm : Commute h₁ h) :
    ∃ w r₁' r₃' : ℕ, r₁' < p ^ nuElt h ∧ r₃' < p ^ nuElt h ∧
      r₁' < p ^ nuElt h₁ ∧ r₃' < p ^ nuElt h₁ ∧ 0 < r₁' + r₃' ∧
      (h₁ ~ₕ h ^ w *
        (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) ∧
      (r₁' ≠ 0 → 2 * nuElt h ≤ n + r₁'.factorization p) ∧
      (r₃' ≠ 0 → 2 * nuElt h ≤ n + r₃'.factorization p) :=
  super_one hp hn hS.2.1 hS.2.2.1 hS.2.2.2 hh₁ hne hcomm

end SuperOneErratum

section ProperlyAndSpecialErrata

private lemma mod81_three_ne_zero : (3 : ZMod (3 ^ 4)) ≠ 0 := by decide
private lemma mod81_27_ne_zero : (27 : ZMod (3 ^ 4)) ≠ 0 := by decide

private lemma mod81_k3 : zmodPartK (3 : ZMod (3 ^ 4)) = 1 :=
  zmodPartK_unique Nat.prime_three mod81_three_ne_zero (r₀ := 1) (k₀ := 1)
    (by omega) (by decide) (by decide)

private lemma mod81_k27 : zmodPartK (27 : ZMod (3 ^ 4)) = 3 :=
  zmodPartK_unique Nat.prime_three mod81_27_ne_zero (r₀ := 1) (k₀ := 3)
    (by omega) (by decide) (by decide)

private lemma mod81_k0 : zmodPartK (0 : ZMod (3 ^ 4)) = 4 :=
  (zmodPartK_eq_n_iff Nat.prime_three).mpr rfl

private lemma mod81_setup :
    let h₀ : ModHeisenberg (3 ^ 4) := mkVec 3 0 0
    let h₁ : ModHeisenberg (3 ^ 4) := mkVec 0 0 3
    let h₂ : ModHeisenberg (3 ^ 4) := mkVec 0 0 27
    let S : Set (ModHeisenberg (3 ^ 4)) := {h₀, h₁, h₂}
    let H : Subgroup (ModHeisenberg (3 ^ 4)) := Subgroup.closure S
    IsSpecialGenSet H S ∧
      IsSpecialGenSetAt H S h₀ ∧
      ¬ IsSpecialGenSetAt H S h₁ ∧
      h₀ ∈ nonCentral S ∧
      h₁ ∈ nonCentral S ∧
      h₂ ∈ nonCentral S ∧
      h₁ ≠ h₀ ∧
      h₂ ≠ h₁ ∧
      nuElt h₀ = 1 ∧
      nuElt h₁ = 1 ∧
      nuElt h₂ = 3 ∧
      nuSet (nonCentral S) = 1 ∧
      Commute h₁ h₂ ∧
      IsSupercommuting h₁ h₂ ∧
      CommutesImproperly h₁ h₂ ∧
      ¬ CommutesProperly h₁ h₂ ∧
      CommutesProperly h₀ h₂ := by
  intro h₀ h₁ h₂ S H
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hnu0 : nuElt h₀ = 1 := by rw [nuElt_def]; simp [h₀, mod81_k3]
  have hnu1 : nuElt h₁ = 1 := by rw [nuElt_def]; simp [h₁, mod81_k3]
  have hnu2 : nuElt h₂ = 3 := by rw [nuElt_def]; simp [h₂, mod81_k27]
  have hh0_nc : h₀ ∈ nonCentral S :=
    (mem_nonCentral_iff).mpr ⟨by simp [S], not_mem_center_mkVec (Or.inl mod81_three_ne_zero)⟩
  have hh1_nc : h₁ ∈ nonCentral S :=
    (mem_nonCentral_iff).mpr ⟨by simp [S], not_mem_center_mkVec (Or.inr mod81_three_ne_zero)⟩
  have hh2_nc : h₂ ∈ nonCentral S :=
    (mem_nonCentral_iff).mpr ⟨by simp [S], not_mem_center_mkVec (Or.inr mod81_27_ne_zero)⟩
  have hnuS : nuSet (nonCentral S) = 1 := by
    refine le_antisymm ((nuSet_le_nuElt hh0_nc).trans hnu0.le) ?_
    obtain ⟨x, hx, heq⟩ := exists_mem_nuElt_eq_nuSet ⟨h₀, hh0_nc⟩
    rw [← heq]
    rcases (by simpa [S] using (mem_nonCentral_iff).mp hx |>.1 : x = h₀ ∨ x = h₁ ∨ x = h₂) with
      rfl | rfl | rfl <;> omega
  have hspec0 : ∀ x ∈ nonCentral S, x ≠ h₀ → ∀ w : ℕ, ¬ (x ~ₕ h₀ ^ w) :=
    not_equivModCenter_pow_of_y_eq_zero rfl fun x hx hne ↦ by
      rcases (by simpa [S] using hx : x = h₀ ∨ x = h₁ ∨ x = h₂) with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact mod81_three_ne_zero
      · exact mod81_27_ne_zero
  have hS_at0 : IsSpecialGenSetAt H S h₀ := ⟨rfl, hh0_nc, hnu0.trans hnuS.symm, hspec0⟩
  have h10 : h₁ ≠ h₀ := fun heq ↦
    mod81_three_ne_zero (congrArg HeisenbergGroup.x heq).symm
  have h21 : h₂ ≠ h₁ := fun heq ↦
    (by decide : (27 : ZMod (3 ^ 4)) ≠ 3) (congrArg HeisenbergGroup.y heq)
  have h20 : h₂ ≠ h₀ := fun heq ↦
    mod81_27_ne_zero (congrArg HeisenbergGroup.y heq)
  have h_not_at1 : ¬ IsSpecialGenSetAt H S h₁ := by
    intro hS1
    refine hS1.2.2.2 h₂ hh2_nc h21 9 ?_
    rw [equivModCenter_iff_eq_xy, pow_eq_mkVec]
    exact ⟨by decide, by decide⟩
  have hcomm12 : Commute h₁ h₂ := by
    change h₁ * h₂ = h₂ * h₁
    ext <;> decide
  have heq_sup : h₂ ~ₕ (mkVec (0 : ZMod (3 ^ 4)) 0 1) ^ 3 ^ (4 - nuElt h₁) := by
    rw [hnu1, equivModCenter_iff_eq_xy, pow_eq_mkVec]
    exact ⟨by decide, by decide⟩
  have hsup12 : IsSupercommuting h₁ h₂ :=
    ⟨0, 1, by rw [hnu1]; norm_num, by rw [hnu1]; norm_num, by omega, heq_sup⟩
  have hnot_prop12 : ¬ CommutesProperly h₁ h₂ := by
    intro hprop
    obtain ⟨r₁', r₃', hr₁, hr₃, _, heq', hlt⟩ := hprop
    have hpar := isSupercommuting_unique_params hp3
      hr₁ hr₃ (by rw [hnu1]; norm_num) (by rw [hnu1]; norm_num) heq' heq_sup
    have hr1_0 : r₁' = 0 := hpar.1
    subst hr1_0
    have hnured_x : (nuRed h₁).x = 0 := by
      rw [nuRed_def]
      have hz0 : zmodPartR h₁.x = 0 := (zmodPartR_eq_zero_iff hp3).mpr rfl
      change (zmodPartR h₁.x : ZMod (3 ^ 4)) * _ = 0
      rw [hz0, Nat.cast_zero, zero_mul]
    have hpc0 : (paperComm (mkVec (0 : ZMod (3 ^ 4)) 0 (r₃' : ZMod (3 ^ 4))) (nuRed h₁)).z = 0 := by
      rw [paperComm_eq_mkVec]
      change (0 : ZMod (3 ^ 4)) * (nuRed h₁).y - (r₃' : ZMod (3 ^ 4)) * (nuRed h₁).x = 0
      rw [hnured_x, zero_mul, mul_zero, sub_zero]
    rw [Nat.cast_zero, hpc0, mod81_k0, hnu1] at hlt
    omega
  have hsup02 : IsSupercommuting h₀ h₂ := by
    refine ⟨0, 1, by rw [hnu0]; norm_num, by rw [hnu0]; norm_num, by omega, ?_⟩
    rw [hnu0, equivModCenter_iff_eq_xy, pow_eq_mkVec]
    exact ⟨by decide, by decide⟩
  have hprop02 : CommutesProperly h₀ h₂ :=
    commutesProperly_of_isSpecialGenSetAt hp3 (by omega) hS_at0 hh2_nc h20 hsup02
  exact ⟨hS_at0.isSpecialGenSet, hS_at0, h_not_at1, hh0_nc, hh1_nc, hh2_nc, h10, h21,
    hnu0, hnu1, hnu2, hnuS, hcomm12, hsup12, ⟨hsup12, hnot_prop12⟩, hnot_prop12, hprop02⟩

/-- **Counterexample to literal Lemma `l:Properly`**:
in `ModHeisenberg (3 ^ 4)`, `S = {mkVec 3 0 0, mkVec 0 0 3, mkVec 0 0 27}` is a special
generating set for `H = Subgroup.closure S` (witnessed by `h₀ = mkVec 3 0 0`), and
`h₁ = mkVec 0 0 3 ∈ nonCentral S` satisfies `nuElt h₁ = nuSet (nonCentral S) = 1`.
Nevertheless `h₂ = mkVec 0 0 27 ∈ nonCentral S - {h₁}` commutes and is supercommuting with
`h₁` (via `(0, 1)`), yet `CommutesImproperly h₁ h₂` (`¬ CommutesProperly h₁ h₂`). By contrast,
at the special-witness generator `h₀`, `CommutesProperly h₀ h₂` holds as guaranteed by
`commutesProperly_of_isSpecialGenSetAt`. -/
theorem properly_literal_false_example :
    let h₀ : ModHeisenberg (3 ^ 4) := mkVec 3 0 0
    let h₁ : ModHeisenberg (3 ^ 4) := mkVec 0 0 3
    let h₂ : ModHeisenberg (3 ^ 4) := mkVec 0 0 27
    let S : Set (ModHeisenberg (3 ^ 4)) := {h₀, h₁, h₂}
    let H : Subgroup (ModHeisenberg (3 ^ 4)) := Subgroup.closure S
    IsSpecialGenSet H S ∧
      (nonCentral S).Nonempty ∧
      h₁ ∈ nonCentral S ∧
      nuElt h₁ = nuSet (nonCentral S) ∧
      nuElt h₁ = 1 ∧
      h₂ ∈ nonCentral S ∧
      h₂ ≠ h₁ ∧
      Commute h₁ h₂ ∧
      IsSupercommuting h₁ h₂ ∧
      CommutesImproperly h₁ h₂ ∧
      ¬ CommutesProperly h₁ h₂ ∧
      IsSpecialGenSetAt H S h₀ ∧
      ¬ IsSpecialGenSetAt H S h₁ ∧
      CommutesProperly h₀ h₂ := by
  obtain ⟨hS, hS0, hn1, hh0, hh1, hh2, _, h21, _, hnu1, _, hnuS, hcomm, hsup, himp, hnp,
    hp02⟩ := mod81_setup
  exact ⟨hS, ⟨_, hh0⟩, hh1, hnu1.trans hnuS.symm, hnu1, hh2, h21, hcomm, hsup, himp, hnp, hS0,
    hn1, hp02⟩

/-- **Counterexample to literal Lemma `l:Special` (with Definition `d:InjectiveSet1`)**:
in the same `ModHeisenberg (3 ^ 4)` example (`S = {h₀, h₁, h₂}` with `h₀ = mkVec 3 0 0`,
`h₁ = mkVec 0 0 3`, `h₂ = mkVec 0 0 27`), `I = {h₁, h₀}` satisfies `IsInjectiveSet S I`
(every condition of literal Definition `d:InjectiveSet1`: `I ⊆ nonCentral S`, `I.ncard = 2`,
maximal cardinality `≤ 2`, `nuSet I = nuSet (nonCentral S) = nuElt h₁`, and
`muPair h₁ h₀ = 1 ≤ 4 = muPair h₁ h₂`, and symmetrically `muPair h₀ h₁ = 1 ≤ 3 = muPair h₀ h₂`).
Yet `h₂ ∈ nonCentral S - {h₁}` commutes with `h₁` and `CommutesImproperly h₁ h₂`
(`¬ CommutesProperly h₁ h₂`). -/
theorem special_literal_false_example :
    let h₀ : ModHeisenberg (3 ^ 4) := mkVec 3 0 0
    let h₁ : ModHeisenberg (3 ^ 4) := mkVec 0 0 3
    let h₂ : ModHeisenberg (3 ^ 4) := mkVec 0 0 27
    let S : Set (ModHeisenberg (3 ^ 4)) := {h₀, h₁, h₂}
    let H : Subgroup (ModHeisenberg (3 ^ 4)) := Subgroup.closure S
    let I : Set (ModHeisenberg (3 ^ 4)) := {h₁, h₀}
    IsSpecialGenSet H S ∧
      IsInjectiveSet S I ∧
      I ⊆ nonCentral S ∧
      I.ncard = 2 ∧
      (∀ I' : Set (ModHeisenberg (3 ^ 4)),
        I' ⊆ nonCentral S → I'.ncard ≤ 2 → I'.ncard ≤ I.ncard) ∧
      nuSet I = nuSet (nonCentral S) ∧
      nuSet (nonCentral S) = nuElt h₁ ∧
      muPair h₁ h₀ = 1 ∧
      muPair h₁ h₂ = 4 ∧
      (∀ hj ∈ nonCentral S, hj ≠ h₁ → muPair h₁ h₀ ≤ muPair h₁ hj) ∧
      muPair h₀ h₁ = 1 ∧
      muPair h₀ h₂ = 3 ∧
      (∀ hj ∈ nonCentral S, hj ≠ h₀ → muPair h₀ h₁ ≤ muPair h₀ hj) ∧
      h₂ ∈ nonCentral S ∧
      h₂ ≠ h₁ ∧
      Commute h₁ h₂ ∧
      CommutesImproperly h₁ h₂ ∧
      ¬ CommutesProperly h₁ h₂ := by
  intro h₀ h₁ h₂ S H I
  obtain ⟨hS, _, _, hh0, hh1, hh2, h10, h21, hnu0, hnu1, hnu2, hnuS, hcomm, _, himp, hnp, _⟩ :=
    mod81_setup
  have hI_sub : I ⊆ nonCentral S := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx0
    · exact hh1
    · rw [Set.mem_singleton_iff.mp hx0]; exact hh0
  have hI_card : I.ncard = 2 := Set.ncard_pair h10
  have hI_nu : nuSet I = nuSet (nonCentral S) := by
    rw [nuSet_pair_eq_min, hnu1, hnu0, min_self, hnuS]
  have hmu10 : muPair h₁ h₀ = 1 := by
    rw [muPair_def, hnu1, hnu0]; simp [h₀, h₁, mod81_k3]
  have hmu12 : muPair h₁ h₂ = 4 := by
    rw [muPair_def, hnu1, hnu2]; simp [h₁, h₂, mod81_k3, mod81_k27]
  have hmu01 : muPair h₀ h₁ = 1 := by rw [muPair_comm, hmu10]
  have hmu02 : muPair h₀ h₂ = 3 := by
    rw [muPair_def, hnu0, hnu2]; simp [h₀, h₂, mod81_k3, mod81_k27]
  have hmin1 : ∀ hj ∈ nonCentral S, hj ≠ h₁ → muPair h₁ h₀ ≤ muPair h₁ hj := by
    intro hj hjn hj1
    rcases (by simpa [S] using (mem_nonCentral_iff).mp hjn |>.1 :
        hj = h₀ ∨ hj = h₁ ∨ hj = h₂) with rfl | rfl | rfl
    · exact le_rfl
    · exact absurd rfl hj1
    · omega
  have hmin0 : ∀ hj ∈ nonCentral S, hj ≠ h₀ → muPair h₀ h₁ ≤ muPair h₀ hj := by
    intro hj hjn hj0
    rcases (by simpa [S] using (mem_nonCentral_iff).mp hjn |>.1 :
        hj = h₀ ∨ hj = h₁ ∨ hj = h₂) with rfl | rfl | rfl
    · exact absurd rfl hj0
    · exact le_rfl
    · omega
  have hI_set : IsInjectiveSet S I :=
    ⟨⟨hI_sub, hI_card.le, fun _ ↦ ⟨hI_nu, ⟨h₁, hh1, hnu1.trans hnuS.symm⟩⟩,
      fun _ ↦ ⟨h₁, h₀, h10, rfl, hnu1.trans hnuS.symm, hmin1⟩⟩,
      fun _ hJ ↦ hJ.2.1.trans_eq hI_card.symm⟩
  exact ⟨hS, hI_set, hI_sub, hI_card, fun _ _ hle ↦ hle.trans hI_card.ge, hI_nu,
    hnuS.trans hnu1.symm, hmu10, hmu12, hmin1, hmu01, hmu02, hmin0, hh2, h21, hcomm, himp, hnp⟩

/-- **Need for Lemma `super` (2) even at the special-witness generator**:
in `ModHeisenberg (3 ^ 3)`, `h₁ = mkVec 3 0 0` and `h₂ = mkVec 3 0 9` form a generating set
`S = {h₁, h₂}` of `H = Subgroup.closure S` that is special at `h₁` (`IsSpecialGenSetAt H S h₁`)
with `IsInjectiveSet S S`. Although `Commute h₁ h₂`, `h₂` is not supercommuting with `h₁` and
hence `¬ CommutesProperly h₁ h₂`. Applying Lemma `super` (2) replaces `h₂` by
`h₂' = h₁⁻¹ * h₂ = mkVec 0 0 9`, producing a generating set `T = {h₁, h₂'}` for `H` that is
special at `h₁` with `CommutesProperly h₁ h₂'`. -/
theorem special_at_non_supercommuting_improper_example :
    let h₁ : ModHeisenberg (3 ^ 3) := mkVec 3 0 0
    let h₂ : ModHeisenberg (3 ^ 3) := mkVec 3 0 9
    let S : Set (ModHeisenberg (3 ^ 3)) := {h₁, h₂}
    let H : Subgroup (ModHeisenberg (3 ^ 3)) := Subgroup.closure S
    let h₂' : ModHeisenberg (3 ^ 3) := h₁⁻¹ * h₂
    let T : Set (ModHeisenberg (3 ^ 3)) := {h₁, h₂'}
    IsSpecialGenSetAt H S h₁ ∧
      IsInjectiveSet S S ∧
      S ⊆ nonCentral S ∧
      S.ncard = 2 ∧
      nuSet S = nuSet (nonCentral S) ∧
      nuSet (nonCentral S) = nuElt h₁ ∧
      (∀ hj ∈ nonCentral S, hj ≠ h₁ → muPair h₁ h₂ ≤ muPair h₁ hj) ∧
      h₂ ∈ nonCentral S ∧
      h₂ ≠ h₁ ∧
      Commute h₁ h₂ ∧
      ¬ IsSupercommuting h₁ h₂ ∧
      ¬ CommutesProperly h₁ h₂ ∧
      IsSpecialGenSetAt H T h₁ ∧
      h₂' ∈ nonCentral T ∧
      h₂' ≠ h₁ ∧
      Commute h₁ h₂' ∧
      IsSupercommuting h₁ h₂' ∧
      CommutesProperly h₁ h₂' := by
  intro h₁ h₂ S H h₂' T
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h3k : zmodPartK (3 : ZMod (3 ^ 3)) = 1 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 1) (k₀ := 1) (by omega) (by decide) (by decide)
  have h9k : zmodPartK (9 : ZMod (3 ^ 3)) = 2 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 1) (k₀ := 2) (by omega) (by decide) (by decide)
  have h0k : zmodPartK (0 : ZMod (3 ^ 3)) = 3 := (zmodPartK_eq_n_iff hp3).mpr rfl
  have hnu1 : nuElt h₁ = 1 := by rw [nuElt_def]; simp [h₁, h3k, h0k]
  have hnu2 : nuElt h₂ = 1 := by rw [nuElt_def]; simp [h₂, h3k, h9k]
  have h2'_val : h₂' = mkVec 0 0 9 := by
    change (mkVec (3 : ZMod (3 ^ 3)) 0 0)⁻¹ * mkVec 3 0 9 = mkVec 0 0 9
    rw [mkVec_inv, mkVec_mul]
    ext <;> decide
  have hh1_nc : h₁ ∈ nonCentral S :=
    (mem_nonCentral_iff).mpr ⟨by simp [S], not_mem_center_mkVec (Or.inl (by decide))⟩
  have hh2_nc : h₂ ∈ nonCentral S :=
    (mem_nonCentral_iff).mpr ⟨by simp [S], not_mem_center_mkVec (Or.inr (by decide))⟩
  have h21 : h₂ ≠ h₁ := fun heq ↦
    (by decide : (9 : ZMod (3 ^ 3)) ≠ 0) (congrArg HeisenbergGroup.y heq)
  have hS_sub : S ⊆ nonCentral S := fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hx2
    · exact hh1_nc
    · rw [Set.mem_singleton_iff.mp hx2]; exact hh2_nc
  have hnc_eq : nonCentral S = S := Set.Subset.antisymm (fun _ hx ↦ hx.1) hS_sub
  have hnuS : nuSet (nonCentral S) = 1 := by
    rw [hnc_eq, nuSet_pair_eq_min, hnu1, hnu2, min_self]
  have hspecS : ∀ x ∈ nonCentral S, x ≠ h₁ → ∀ w : ℕ, ¬ (x ~ₕ h₁ ^ w) :=
    not_equivModCenter_pow_of_y_eq_zero rfl fun x hx hne ↦ by
      rcases (by simpa [S] using hx : x = h₁ ∨ x = h₂) with rfl | rfl
      · exact absurd rfl hne
      · decide
  have hS_at : IsSpecialGenSetAt H S h₁ := ⟨rfl, hh1_nc, hnu1.trans hnuS.symm, hspecS⟩
  have hcomm12 : Commute h₁ h₂ := by
    change h₁ * h₂ = h₂ * h₁
    ext <;> decide
  have hnsup12 : ¬ IsSupercommuting h₁ h₂ := by
    rintro ⟨r₁', r₃', hr₁, _, _, heq⟩
    rw [hnu1, equivModCenter_iff_eq_xy, pow_eq_mkVec] at heq
    have hx : (3 : ZMod (3 ^ 3)) = ((3 ^ 2 : ℕ) : ZMod (3 ^ 3)) * (r₁' : ZMod (3 ^ 3)) := by
      simpa [h₂, Nat.cast_pow] using heq.1
    rw [hnu1] at hr₁
    interval_cases r₁' <;> exact absurd hx (by decide)
  have hnprop12 : ¬ CommutesProperly h₁ h₂ := by
    rintro ⟨r₁', r₃', hr₁, hr₃, hpos, heq, _⟩
    exact hnsup12 ⟨r₁', r₃', hr₁, hr₃, hpos, heq⟩
  have hT_gen : Subgroup.closure T = H := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro g (rfl | hg)
      · exact Subgroup.subset_closure (by simp [S])
      · rw [Set.mem_singleton_iff.mp hg]
        exact H.mul_mem (H.inv_mem (Subgroup.subset_closure (by simp [S])))
          (Subgroup.subset_closure (by simp [S]))
    · rw [Subgroup.closure_le]
      rintro g (rfl | hg)
      · exact Subgroup.subset_closure (by simp [T])
      · rw [Set.mem_singleton_iff.mp hg, show h₂ = h₁ * h₂' by simp [h₂']]
        exact (Subgroup.closure T).mul_mem (Subgroup.subset_closure (by simp [T]))
          (Subgroup.subset_closure (by simp [T]))
  have hh1_T : h₁ ∈ nonCentral T := ⟨by simp [T], hh1_nc.2⟩
  have hh2'_T : h₂' ∈ nonCentral T := by
    rw [mem_nonCentral_iff, h2'_val]
    exact ⟨by rw [← h2'_val]; simp [T], not_mem_center_mkVec (Or.inr (by decide))⟩
  have h2'1 : h₂' ≠ h₁ := by
    intro heq
    rw [h2'_val] at heq
    exact (by decide : (9 : ZMod (3 ^ 3)) ≠ 0) (congrArg HeisenbergGroup.y heq)
  have hnu2' : nuElt h₂' = 2 := by rw [nuElt_def, h2'_val]; simp [h9k, h0k]
  have hnuT : nuSet (nonCentral T) = 1 := by
    refine le_antisymm ((nuSet_le_nuElt hh1_T).trans hnu1.le) ?_
    obtain ⟨x, hx, heq⟩ := exists_mem_nuElt_eq_nuSet ⟨h₁, hh1_T⟩
    rw [← heq]
    rcases (by simpa [T] using (mem_nonCentral_iff).mp hx |>.1 : x = h₁ ∨ x = h₂') with
      rfl | rfl <;> omega
  have hspecT : ∀ x ∈ nonCentral T, x ≠ h₁ → ∀ w : ℕ, ¬ (x ~ₕ h₁ ^ w) :=
    not_equivModCenter_pow_of_y_eq_zero rfl fun x hx hne ↦ by
      rcases (by simpa [T] using hx : x = h₁ ∨ x = h₂') with rfl | rfl
      · exact absurd rfl hne
      · rw [h2'_val]; decide
  have hT_at : IsSpecialGenSetAt H T h₁ := ⟨hT_gen, hh1_T, hnu1.trans hnuT.symm, hspecT⟩
  have hcomm12' : Commute h₁ h₂' := by
    rw [h2'_val]
    change h₁ * mkVec 0 0 9 = mkVec 0 0 9 * h₁
    ext <;> decide
  have heq_sup' : h₂' ~ₕ (mkVec (0 : ZMod (3 ^ 3)) 0 1) ^ 3 ^ (3 - nuElt h₁) := by
    rw [h2'_val, hnu1, equivModCenter_iff_eq_xy, pow_eq_mkVec]
    exact ⟨by decide, by decide⟩
  have hsup12' : IsSupercommuting h₁ h₂' :=
    ⟨0, 1, by rw [hnu1]; norm_num, by rw [hnu1]; norm_num, by omega, heq_sup'⟩
  have hprop12' : CommutesProperly h₁ h₂' :=
    commutesProperly_of_isSpecialGenSetAt hp3 (by omega) hT_at hh2'_T h2'1 hsup12'
  have hminS : ∀ hj ∈ nonCentral S, hj ≠ h₁ → muPair h₁ h₂ ≤ muPair h₁ hj := by
    intro hj hjn hj1
    rw [hnc_eq] at hjn
    rcases Set.mem_insert_iff.mp hjn with rfl | hj2
    · exact absurd rfl hj1
    · rw [Set.mem_singleton_iff.mp hj2]
  have hI_S : IsInjectiveSet S S :=
    ⟨⟨hS_sub, (Set.ncard_pair h21.symm).le,
      fun _ ↦ ⟨by rw [hnc_eq], ⟨h₁, hh1_nc, hnu1.trans hnuS.symm⟩⟩,
      fun _ ↦ ⟨h₁, h₂, h21.symm, rfl, hnu1.trans hnuS.symm, hminS⟩⟩,
      fun _ hJ ↦ hJ.2.1.trans_eq (Set.ncard_pair h21.symm).symm⟩
  exact ⟨hS_at, hI_S, hS_sub, Set.ncard_pair h21.symm, by rw [hnc_eq], hnuS.trans hnu1.symm, hminS,
    hh2_nc, h21, hcomm12, hnsup12, hnprop12, hT_at, hh2'_T, h2'1, hcomm12', hsup12', hprop12'⟩

end ProperlyAndSpecialErrata

end Papers.arxiv_2405_07080
