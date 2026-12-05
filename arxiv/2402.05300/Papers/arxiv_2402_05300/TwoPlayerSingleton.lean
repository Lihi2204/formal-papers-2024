module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.Formulation
public import Papers.arxiv_2402_05300.TwoPlayerCandidates

/-!
# Explicit Solution and Best-Response Property of the Two-Player Singleton Game ($m = 2, r = 1$)

Formalization of the explicit optimal maximin strategy, maximin value, and opponent best-response
property (Lemma 4) for the two-player singleton resource-sharing game ($m = 2, r = 1$) in
Section III-A (`\label{subsec:m2r1}`, `main.tex:445-505`) of Mevan Wijewardena and Michael J.
Neely, *Multi-Player Resource-Sharing Games with Fair Reward Allocation* (`arXiv:2402.05300v4`),
proved directly via Lemma 3 (`\label{lemma:lagrange_lemma}`, `isMaxOn_of_lagrange_multiplier`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05300.twoPlayerSingletonDenom`,
  `Papers.arxiv_2402_05300.twoPlayerSingletonVal`,
  `Papers.arxiv_2402_05300.twoPlayerSingletonArgmax`,
  `Papers.arxiv_2402_05300.twoPlayerSingletonOpt`:
  partial inverse sums, objective sequence $M_k$, threshold index $v$, and closed-form strategy
  $\vec{p}^*$.
- `Papers.arxiv_2402_05300.twoPlayerSingletonOpt_mem_hypersimplex`,
  `Papers.arxiv_2402_05300.worstCaseUtility_twoPlayerSingletonOpt`,
  `Papers.arxiv_2402_05300.isMaxOn_twoPlayerSingletonOpt`,
  `Papers.arxiv_2402_05300.maximinUtility_two_one_eq`:
  simplex membership, worst-case evaluation, global optimality, and maximin value for
  $m = 2, r = 1$.
- `Papers.arxiv_2402_05300.pureSingletonAction`,
  `Papers.arxiv_2402_05300.pureSingletonStrategy`,
  `Papers.arxiv_2402_05300.twoPlayerOpponentReward`:
  pure singleton opponent action $\vec{x}^*$, pure mixed strategy in $\Delta_n$, and player 2
  expected reward $h(\vec{q})$ under $(\vec{p}, \vec{q})$.
- `Papers.arxiv_2402_05300.expectedUtility_twoPlayerSingletonOpt_pureSingletonAction_zero`,
  `Papers.arxiv_2402_05300.isMinOn_pureSingletonAction_zero_twoPlayerSingletonOpt`,
  `Papers.arxiv_2402_05300.twoPlayerOpponentReward_le_pureSingletonStrategy_zero`,
  `Papers.arxiv_2402_05300.lemma4_twoPlayerSingleton_bestResponse`:
  Lemma 4, proving that the pure strategy on resource $1$
  simultaneously achieves player 1's worst case against $\vec{p}^*$ and maximizes player 2's
  expected reward over $\Delta_n$.
- `Papers.arxiv_2402_05300.twoPlayer_singleton_witness`,
  `Papers.arxiv_2402_05300.twoPlayer_singleton_bestResponse_witness`:
  concrete intended-domain witnesses ($n = 3, m = 2, r = 1, E = (6, 4, 2)$).

## Source correspondence

- Section III-A, `main.tex:445-505`, equations and, Lemma 3, and Lemma 4
  (`\label{lemma:kind_of_nash_}`,
  `main.tex:463-505`).

## Source notes

None.
-/

public section

open Set

namespace Papers.arxiv_2402_05300

private theorem maximinUtility_eq_of_isMaxOn_sing {n m r : ℕ} {E : Fin n → ℝ}
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n (r : ℝ))
    (hmax : IsMaxOn (worstCaseUtility m r E) (hypersimplex n (r : ℝ)) pStar) :
    maximinUtility m r E = worstCaseUtility m r E pStar :=
  le_antisymm (by
    rw [maximinUtility_def]
    refine csSup_le ⟨_, Set.mem_image_of_mem _ hpStar⟩ fun _ ⟨_, hq, h⟩ ↦ h ▸ hmax hq)
    (worstCaseUtility_le_maximinUtility E hpStar)

/-- Partial inverse-reward sum $\sum_{j=0}^{k} 1 / E_j$ for the $m = 2, r = 1$ solution. -/
noncomputable def twoPlayerSingletonDenom {n : ℕ} (E : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j : Fin n with j ≤ k, 1 / E j

theorem twoPlayerSingletonDenom_def {n : ℕ} (E : Fin n → ℝ) (k : Fin n) :
    twoPlayerSingletonDenom E k = ∑ j : Fin n with j ≤ k, 1 / E j := by rfl

theorem twoPlayerSingletonDenom_pos {n : ℕ} {E : Fin n → ℝ} (hE : IsPosReward E) (k : Fin n) :
    0 < twoPlayerSingletonDenom E k := by
  rw [twoPlayerSingletonDenom_def]
  exact Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (hE j))
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩

private theorem twoPlayerSingletonDenom_step {n : ℕ} (E : Fin n → ℝ) {i i' : Fin n}
    (hstep : i'.1 = i.1 + 1) :
    twoPlayerSingletonDenom E i' = twoPlayerSingletonDenom E i + 1 / E i' := by
  have hfilt : Finset.univ.filter (fun k : Fin n ↦ k ≤ i') =
      insert i' (Finset.univ.filter (fun k : Fin n ↦ k ≤ i)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff]; omega
  have hnot : i' ∉ Finset.univ.filter (fun k : Fin n ↦ k ≤ i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  rw [twoPlayerSingletonDenom_def, twoPlayerSingletonDenom_def, hfilt,
    Finset.sum_insert hnot, add_comm]

/-- Objective sequence $M_k = \frac{(k + 1) - 1/2}{\sum_{j=0}^k 1 / E_j}$ (in 0-based `Fin n`
indexing) for the $m = 2, r = 1$ explicit solution. -/
noncomputable def twoPlayerSingletonVal {n : ℕ} (E : Fin n → ℝ) (k : Fin n) : ℝ :=
  ((k.1 : ℝ) + 1 / 2) / twoPlayerSingletonDenom E k

theorem twoPlayerSingletonVal_def {n : ℕ} (E : Fin n → ℝ) (k : Fin n) :
    twoPlayerSingletonVal E k = ((k.1 : ℝ) + 1 / 2) / twoPlayerSingletonDenom E k := by rfl

private theorem singleton_argmax_nonempty {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) :
    (Finset.univ.filter fun k : Fin n ↦
      twoPlayerSingletonVal E k =
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (twoPlayerSingletonVal E)).Nonempty := by
  obtain ⟨k, hk, hval⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    (twoPlayerSingletonVal E)
  exact ⟨k, Finset.mem_filter.mpr ⟨hk, hval.symm⟩⟩

/-- Least-index maximizer $u = \arg\max_{0 \le k < n} M_k$ for $m = 2, r = 1$. -/
noncomputable def twoPlayerSingletonArgmax {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) : Fin n :=
  (Finset.univ.filter fun k : Fin n ↦
    twoPlayerSingletonVal E k =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (twoPlayerSingletonVal E)).min'
    (singleton_argmax_nonempty hn E)

theorem twoPlayerSingletonVal_argmax_eq {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) :
    twoPlayerSingletonVal E (twoPlayerSingletonArgmax hn E) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (twoPlayerSingletonVal E) := by
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (singleton_argmax_nonempty hn E))).2

theorem le_twoPlayerSingletonVal_argmax {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) (k : Fin n) :
    twoPlayerSingletonVal E k ≤ twoPlayerSingletonVal E (twoPlayerSingletonArgmax hn E) := by
  rw [twoPlayerSingletonVal_argmax_eq hn E]
  exact Finset.le_sup' (twoPlayerSingletonVal E) (Finset.mem_univ k)

/-- Explicit optimal maximin strategy $\vec{p}^*$ for the two-player singleton game
($m = 2, r = 1$). -/
noncomputable def twoPlayerSingletonOpt {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let u := twoPlayerSingletonArgmax hn E
  WithLp.toLp 2 fun k : Fin n ↦ if k ≤ u then 1 / (E k * twoPlayerSingletonDenom E u) else 0

theorem twoPlayerSingletonOpt_def {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) :
    twoPlayerSingletonOpt hn E =
      let u := twoPlayerSingletonArgmax hn E
      WithLp.toLp 2 fun k : Fin n ↦
        if k ≤ u then 1 / (E k * twoPlayerSingletonDenom E u) else 0 := by rfl

@[simp, grind =]
theorem twoPlayerSingletonOpt_apply {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) (k : Fin n) :
    twoPlayerSingletonOpt hn E k =
      if k ≤ twoPlayerSingletonArgmax hn E then
        1 / (E k * twoPlayerSingletonDenom E (twoPlayerSingletonArgmax hn E))
      else 0 := by rfl

/-- Membership of `twoPlayerSingletonOpt hn E` in the simplex $\mathcal{I}$ (`hypersimplex n 1`).
-/
theorem twoPlayerSingletonOpt_mem_hypersimplex {n : ℕ} (hn : 0 < n) {E : Fin n → ℝ}
    (hE : IsPosReward E) : twoPlayerSingletonOpt hn E ∈ hypersimplex n 1 := by
  let u := twoPlayerSingletonArgmax hn E
  have hD := twoPlayerSingletonDenom_pos hE u
  rw [mem_hypersimplex_iff]; refine ⟨fun k ↦ ?_, ?_⟩
  · simp only [twoPlayerSingletonOpt_apply]; split_ifs with hk
    · have hEk := hE k
      have hterm : 1 / E k ≤ twoPlayerSingletonDenom E u := by
        rw [twoPlayerSingletonDenom_def]
        exact Finset.single_le_sum (fun j _ ↦ (one_div_pos.mpr (hE j)).le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (mul_pos hEk hD)]; exact (div_le_iff₀' hEk).mp hterm
    · exact ⟨le_rfl, zero_le_one⟩
  · simp only [twoPlayerSingletonOpt_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ u),
        1 / (E k * twoPlayerSingletonDenom E u)) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ u), 1 / E k) /
          twoPlayerSingletonDenom E u := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, ← twoPlayerSingletonDenom_def, div_self hD.ne']

private theorem actionSet_one_one_iff {n : ℕ} {x : Fin n → ℕ} :
    x ∈ actionSet n 1 1 ↔ ∃ j : Fin n, x = fun k ↦ if k = j then 1 else 0 := by
  rw [mem_actionSet_iff, one_mul]; refine ⟨fun ⟨hle, hs⟩ ↦ ?_, ?_⟩
  · have hex : ∃ j : Fin n, x j = 1 := by
      by_contra hnone; push Not at hnone
      have hz : ∑ k : Fin n, x k = 0 := Finset.sum_eq_zero fun k _ ↦ by
        have := hle k; have := hnone k; omega
      omega
    obtain ⟨j, hj⟩ := hex; refine ⟨j, funext fun k ↦ ?_⟩
    by_cases hkj : k = j
    · simp [hkj, hj]
    · simp only [hkj, ↓reduceIte]
      by_contra hk0
      have hk1 : 1 ≤ x k := Nat.pos_of_ne_zero hk0
      have hadd := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
      have hle_sum := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (x i))
        (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      omega
  · rintro ⟨j, rfl⟩
    exact ⟨fun k ↦ by by_cases h : k = j <;> simp [h], by simp⟩

private theorem worstCaseUtility_two_one_eq_sup {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    worstCaseUtility 2 1 E p = (∑ k : Fin n, p k * E k) -
      (1 / 2 : ℝ) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ p j * E j) := by
  have hexp : ∀ j : Fin n,
      expectedUtility E p (fun k ↦ if k = j then 1 else 0) =
        (∑ k : Fin n, p k * E k) - (1 / 2 : ℝ) * (p j * E j) := fun j ↦ by
    rw [expectedUtility_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ p k * E k) (Finset.mem_univ j)]
    have hrest : ∑ k ∈ Finset.univ.erase j, E k * p k / (1 + ((if k = j then 1 else 0 : ℕ) : ℝ))
        = ∑ k ∈ Finset.univ.erase j, p k * E k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk, mul_comm]
    rw [hrest]; simp only [↓reduceIte, Nat.cast_one]; ring
  obtain ⟨j₀, _, hsup⟩ :=
    Finset.exists_mem_eq_sup' (⟨⟨0, hn⟩, Finset.mem_univ _⟩) (fun j : Fin n ↦ p j * E j)
  have hx0 : (fun k : Fin n ↦ if k = j₀ then (1 : ℕ) else 0) ∈ actionSet n 1 1 :=
    actionSet_one_one_iff.mpr ⟨j₀, rfl⟩
  refine le_antisymm ?_ ?_
  · have hle := worstCaseUtility_le_expectedUtility (m := 2) E p hx0
    rw [hexp j₀, ← hsup] at hle; exact hle
  · rw [le_worstCaseUtility_iff (by omega) hn E p _]; intro x hx
    obtain ⟨j, rfl⟩ := actionSet_one_one_iff.mp hx
    rw [hexp j]
    linarith [Finset.le_sup' (fun k : Fin n ↦ p k * E k) (Finset.mem_univ j)]

/-- Worst-case expected utility of `twoPlayerSingletonOpt hn E` equals
`twoPlayerSingletonVal E (twoPlayerSingletonArgmax hn E)`. -/
theorem worstCaseUtility_twoPlayerSingletonOpt {n : ℕ} (hn : 0 < n) {E : Fin n → ℝ}
    (hE : IsPosReward E) :
    worstCaseUtility 2 1 E (twoPlayerSingletonOpt hn E) =
      twoPlayerSingletonVal E (twoPlayerSingletonArgmax hn E) := by
  let u := twoPlayerSingletonArgmax hn E
  have hD := twoPlayerSingletonDenom_pos hE u
  have hprod : ∀ k : Fin n, twoPlayerSingletonOpt hn E k * E k =
      if k ≤ u then 1 / twoPlayerSingletonDenom E u else 0 := fun k ↦ by
    rw [twoPlayerSingletonOpt_apply]
    split_ifs
    · dsimp only [u] at hD ⊢; have := (hE k).ne'; have := hD.ne'; field_simp
    · ring
  have hsup : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun j ↦ twoPlayerSingletonOpt hn E j * E j) = 1 / twoPlayerSingletonDenom E u := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · rw [hprod j]; split_ifs
      · exact le_rfl
      · positivity
    · calc 1 / twoPlayerSingletonDenom E u = twoPlayerSingletonOpt hn E u * E u := by
            rw [hprod u]; simp
        _ ≤ Finset.univ.sup' _ (fun j ↦ twoPlayerSingletonOpt hn E j * E j) :=
            Finset.le_sup' (fun j ↦ twoPlayerSingletonOpt hn E j * E j) (Finset.mem_univ u)
  have hsum : (∑ k : Fin n, twoPlayerSingletonOpt hn E k * E k) =
      ((u.1 : ℝ) + 1) / twoPlayerSingletonDenom E u := by
    simp_rw [hprod, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun k : Fin n ↦ k ≤ u)).card = u.1 + 1 := by
      have hbij : Finset.univ.filter (fun k : Fin n ↦ k ≤ u) =
          (Finset.range (u.1 + 1)).attach.image fun j ↦ ⟨j.1, by
            have := Finset.mem_range.mp j.2; omega⟩ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff, Fin.le_def, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨k.1, by omega, rfl⟩, fun ⟨a, ha, h⟩ ↦ by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    rw [hcard, Nat.cast_add, Nat.cast_one]; ring
  rw [worstCaseUtility_two_one_eq_sup hn, hsup, hsum, twoPlayerSingletonVal_def]; ring

/-- Optimality of `twoPlayerSingletonOpt hn E` for $m = 2, r = 1$ under positive nonincreasing
rewards $E_0 \ge E_1 \ge \dots \ge E_{n-1} > 0$. -/
theorem isMaxOn_twoPlayerSingletonOpt {n : ℕ} (hn : 0 < n) {E : Fin n → ℝ}
    (hE : IsPosReward E) (hAnti : Antitone E) :
    IsMaxOn (worstCaseUtility 2 1 E) (hypersimplex n 1) (twoPlayerSingletonOpt hn E) := by
  let u := twoPlayerSingletonArgmax hn E
  let M := twoPlayerSingletonVal E u
  let D := twoPlayerSingletonDenom E u
  have hD := twoPlayerSingletonDenom_pos hE u
  have hM_le_Eu : M ≤ E u := by
    rcases Nat.eq_zero_or_pos u.1 with hu0 | hu_pos
    · have hfilt : Finset.univ.filter (fun j : Fin n ↦ j ≤ u) = {u} := by
        ext j; simp [Fin.le_def, Fin.ext_iff, hu0]
      have hD0 : D = 1 / E u := by
        dsimp only [D]; rw [twoPlayerSingletonDenom_def, hfilt, Finset.sum_singleton]
      have hM0 : M = E u / 2 := by
        dsimp only [M]; rw [twoPlayerSingletonVal_def, hu0, Nat.cast_zero, zero_add]
        change (1 / 2 : ℝ) / D = E u / 2; rw [hD0]; field_simp [(hE u).ne']
      linarith [hE u]
    · let u' : Fin n := ⟨u.1 - 1, by omega⟩
      have hstep := twoPlayerSingletonDenom_step E (show u.1 = u'.1 + 1 by dsimp [u']; omega)
      have hle := le_twoPlayerSingletonVal_argmax hn E u'
      rw [twoPlayerSingletonVal_def, twoPlayerSingletonVal_def, hstep] at hle
      have hDu' := twoPlayerSingletonDenom_pos hE u'
      have hnum : (u.1 : ℝ) + 1 / 2 = ((u'.1 : ℝ) + 1 / 2) + 1 := by
        have : u.1 = u'.1 + 1 := by dsimp [u']; omega
        rw [this]; push_cast; ring
      rw [hnum, div_le_div_iff₀ hDu' (by rw [← hstep]; exact hD)] at hle
      have hEu := hE u
      have h1 : ((u'.1 : ℝ) + 1 / 2 + 1) * (1 / E u) ≤ twoPlayerSingletonDenom E u := by
        rw [hstep]; nlinarith
      dsimp only [M]; rw [twoPlayerSingletonVal_def, div_le_iff₀ hD]
      have h2 := mul_le_mul_of_nonneg_right h1 hEu.le
      rw [mul_assoc, one_div_mul_cancel hEu.ne', mul_one] at h2; linarith [hnum]
  have hEk_le_M : ∀ k : Fin n, u < k → E k ≤ M := by
    intro k hk
    let uNext : Fin n := ⟨u.1 + 1, by omega⟩
    have hstep := twoPlayerSingletonDenom_step E (show uNext.1 = u.1 + 1 from rfl)
    have hle := le_twoPlayerSingletonVal_argmax hn E uNext
    rw [twoPlayerSingletonVal_def, twoPlayerSingletonVal_def, hstep] at hle
    have hDuNext := twoPlayerSingletonDenom_pos hE uNext
    have hnum : (uNext.1 : ℝ) + 1 / 2 = ((u.1 : ℝ) + 1 / 2) + 1 := by
      dsimp [uNext]; push_cast; ring
    rw [hnum, div_le_div_iff₀ (by rw [← hstep]; exact hDuNext) hD] at hle
    have hEuNext := hE uNext
    have h1 : D ≤ ((u.1 : ℝ) + 1 / 2) * (1 / E uNext) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hEuNext.le
    rw [mul_assoc, one_div_mul_cancel hEuNext.ne', mul_one] at h2
    have hEuNext_le_M : E uNext ≤ M := (le_div_iff₀ hD).mpr (by linarith)
    exact (hAnti (show uNext ≤ k by change u.1 + 1 ≤ k.1; omega)).trans hEuNext_le_M
  let μ : Fin n → ℝ := fun k ↦ if k ≤ u then 1 - M / E k else 0
  have hμ_nn : ∀ k ∈ Finset.univ, 0 ≤ μ k := fun k _ ↦ by
    dsimp only [μ]; split_ifs with hk
    · rw [sub_nonneg, div_le_one (hE k)]; exact hM_le_Eu.trans (hAnti hk)
    · exact le_rfl
  have hμ_sum : ∑ k : Fin n, μ k = 1 / 2 := by
    simp only [μ, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun k : Fin n ↦ k ≤ u)).card = u.1 + 1 := by
      have hbij : Finset.univ.filter (fun k : Fin n ↦ k ≤ u) =
          (Finset.range (u.1 + 1)).attach.image fun j ↦ ⟨j.1, by
            have := Finset.mem_range.mp j.2; omega⟩ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff, Fin.le_def, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨k.1, by omega, rfl⟩, fun ⟨a, ha, h⟩ ↦ by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hMsum : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ u), M / E k) = M * D := by
      dsimp only [D]; rw [twoPlayerSingletonDenom_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcard, hMsum, Nat.cast_add, Nat.cast_one]
    have hMD : M * D = (u.1 : ℝ) + 1 / 2 := by
      dsimp only [M, D]; rw [twoPlayerSingletonVal_def]; exact div_mul_cancel₀ _ hD.ne'
    linarith
  let Y : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {qγ | qγ.1 ∈ hypersimplex n 1}
  let z₀ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun qγ ↦ (∑ k : Fin n, qγ.1 k * E k) - qγ.2 / 2
  let z : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun k qγ ↦ qγ.2 - qγ.1 k * E k
  let pStar := twoPlayerSingletonOpt hn E
  let γStar := 1 / D
  have hlag_eq : ∀ qγ : EuclideanSpace ℝ (Fin n) × ℝ,
      z₀ qγ + ∑ k : Fin n, μ k * z k qγ =
        ∑ k : Fin n, qγ.1 k * (E k * (1 - μ k)) := fun qγ ↦ by
    have hcoeff : ∀ k : Fin n, qγ.1 k * E k + μ k * (qγ.2 - qγ.1 k * E k) =
        qγ.1 k * (E k * (1 - μ k)) + μ k * qγ.2 := fun _ ↦ by ring
    dsimp only [z₀, z]; rw [sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    simp_rw [hcoeff]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum]; ring
  have hstar_val : ∑ k : Fin n, pStar k * (E k * (1 - μ k)) = M := by
    have hterm : ∀ k : Fin n, pStar k * (E k * (1 - μ k)) =
        if k ≤ u then M / (E k * D) else 0 := fun k ↦ by
      dsimp only [pStar, μ]; rw [twoPlayerSingletonOpt_apply]
      change (if k ≤ u then 1 / (E k * D) else 0) * _ = _
      split_ifs with hk
      · have hEk := (hE k).ne'; field_simp; ring
      · simp
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      show ∀ k : Fin n, M / (E k * D) = (M / D) * (1 / E k) from fun k ↦ by ring,
      ← Finset.mul_sum, ← twoPlayerSingletonDenom_def]
    exact div_mul_cancel₀ M hD.ne'
  have hopt : ∀ qγ ∈ Y, z₀ qγ + ∑ k : Fin n, μ k * z k qγ ≤
      z₀ (pStar, γStar) + ∑ k : Fin n, μ k * z k (pStar, γStar) := by
    intro qγ hqγ; rw [hlag_eq, hlag_eq, hstar_val]
    calc ∑ k : Fin n, qγ.1 k * (E k * (1 - μ k))
        ≤ ∑ k : Fin n, qγ.1 k * M := Finset.sum_le_sum fun k _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (hqγ.1 k).1
          dsimp only [μ]; split_ifs with hk
          · have := (hE k).ne'; field_simp; ring_nf; exact le_rfl
          · have hlt : u < k := not_le.mp hk; linarith [hEk_le_M k hlt]
      _ = (∑ k : Fin n, qγ.1 k) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hqγ.2, one_mul]
  have hfeas : ∀ k ∈ Finset.univ, 0 ≤ z k (pStar, γStar) := fun k _ ↦ by
    dsimp only [z, pStar, γStar]; rw [twoPlayerSingletonOpt_apply]
    change 0 ≤ 1 / D - (if k ≤ u then 1 / (E k * D) else 0) * E k
    split_ifs
    · have := (hE k).ne'; field_simp; ring_nf; exact le_rfl
    · rw [zero_mul, sub_zero]; positivity
  have hcompl : ∀ k ∈ Finset.univ, 0 < μ k → z k (pStar, γStar) = 0 := fun k _ hμk ↦ by
    have hk : k ≤ u := by
      by_contra hnot; simp only [μ, hnot, ↓reduceIte] at hμk; exact lt_irrefl 0 hμk
    dsimp only [z, pStar, γStar]; rw [twoPlayerSingletonOpt_apply]
    change 1 / D - (if k ≤ u then 1 / (E k * D) else 0) * E k = 0
    simp only [hk, ↓reduceIte]; have := (hE k).ne'; field_simp; ring
  intro p hp
  let γ : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k : Fin n ↦ p k * E k)
  have hle_lag := le_of_lagrange_multiplier hμ_nn hopt hfeas hcompl (x := (p, γ)) hp
    fun k _ ↦ sub_nonneg.mpr (Finset.le_sup' (fun j : Fin n ↦ p j * E j) (Finset.mem_univ k))
  have hp_eq : worstCaseUtility 2 1 E p = z₀ (p, γ) := by
    rw [worstCaseUtility_two_one_eq_sup hn]; dsimp only [z₀, γ]; ring
  have hstar_eq : z₀ (pStar, γStar) = worstCaseUtility 2 1 E (twoPlayerSingletonOpt hn E) := by
    have hsum_star : (∑ k : Fin n, μ k * z k (pStar, γStar)) = 0 := Finset.sum_eq_zero fun k hk ↦ by
      rcases eq_or_lt_of_le (hμ_nn k hk) with h0 | hpos
      · simp [← h0]
      · simp [hcompl k hk hpos]
    have hlag_star := hlag_eq (pStar, γStar); rw [hsum_star, add_zero, hstar_val] at hlag_star
    rw [hlag_star, worstCaseUtility_twoPlayerSingletonOpt hn hE]
  change worstCaseUtility 2 1 E p ≤ worstCaseUtility 2 1 E (twoPlayerSingletonOpt hn E)
  linarith

/-- Optimal maximin value $f^{\mathrm{maximin}} = \max_{0 \le k < n} M_k$ for $m = 2, r = 1$ under
positive nonincreasing rewards. -/
theorem maximinUtility_two_one_eq {n : ℕ} (hn : 0 < n) {E : Fin n → ℝ}
    (hE : IsPosReward E) (hAnti : Antitone E) :
    maximinUtility 2 1 E = twoPlayerSingletonVal E (twoPlayerSingletonArgmax hn E) :=
  (maximinUtility_eq_of_isMaxOn_sing (r := 1)
    (by simpa using twoPlayerSingletonOpt_mem_hypersimplex hn hE)
    (by simpa using isMaxOn_twoPlayerSingletonOpt hn hE hAnti)).trans
    (worstCaseUtility_twoPlayerSingletonOpt hn hE)

private theorem fin3_cases' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- Concrete intended-domain witness for $n = 3, m = 2, r = 1$ with rewards $E = (6, 4, 2)$:
verifies optimal index $u = 1$ (`twoPlayerSingletonArgmax`), $\vec{p}^* = (2/5, 3/5, 0)$, and
$f^{\mathrm{maximin}} = 18/5$. -/
theorem twoPlayer_singleton_witness :
    let E : Fin 3 → ℝ := ![6, 4, 2]
    IsPosReward E ∧ Antitone E ∧ twoPlayerSingletonArgmax (by decide) E = 1 ∧
      twoPlayerSingletonOpt (by decide) E = !₂[2 / 5, 3 / 5, 0] ∧
      maximinUtility 2 1 E = 18 / 5 := by
  dsimp only; set E : Fin 3 → ℝ := ![6, 4, 2]
  have hE : IsPosReward E := fun k ↦ by fin_cases k <;> norm_num [E]
  have hAnti : Antitone E := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp [E] at hjk ⊢ <;> norm_num
  have hD0 : twoPlayerSingletonDenom E 0 = 1 / 6 := by
    rw [twoPlayerSingletonDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hD1 : twoPlayerSingletonDenom E 1 = 5 / 12 := by
    rw [twoPlayerSingletonDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hD2 : twoPlayerSingletonDenom E 2 = 11 / 12 := by
    rw [twoPlayerSingletonDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hM0 : twoPlayerSingletonVal E 0 = 3 := by rw [twoPlayerSingletonVal_def, hD0]; norm_num
  have hM1 : twoPlayerSingletonVal E 1 = 18 / 5 := by rw [twoPlayerSingletonVal_def, hD1]; norm_num
  have hM2 : twoPlayerSingletonVal E 2 = 30 / 11 := by rw [twoPlayerSingletonVal_def, hD2]; norm_num
  have hval_u : twoPlayerSingletonVal E (twoPlayerSingletonArgmax (by decide : 0 < 3) E) =
      18 / 5 := by
    rw [twoPlayerSingletonVal_argmax_eq]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
      (hM1 ▸ Finset.le_sup' (twoPlayerSingletonVal E) (Finset.mem_univ (1 : Fin 3)))
    rcases fin3_cases' j with rfl | rfl | rfl <;> linarith
  have hu : twoPlayerSingletonArgmax (by decide) E = 1 := by
    rcases fin3_cases' (twoPlayerSingletonArgmax (by decide : 0 < 3) E) with h | h | h
    · rw [h, hM0] at hval_u; norm_num at hval_u
    · exact h
    · rw [h, hM2] at hval_u; norm_num at hval_u
  have hp : twoPlayerSingletonOpt (by decide) E = !₂[2 / 5, 3 / 5, 0] := by
    ext k; rw [twoPlayerSingletonOpt_apply, hu]
    fin_cases k <;> simp [Fin.le_def, hD1, E] <;> norm_num
  refine ⟨hE, hAnti, hu, hp, ?_⟩
  rw [maximinUtility_two_one_eq (by decide) hE hAnti, hu, hM1]

/-! ### Opponent Best-Response Property for $m = 2, r = 1$ -/

/-- Pure singleton opponent action selecting resource `k` with multiplicity $1$ and all other
resources with multiplicity $0$. -/
def pureSingletonAction {n : ℕ} (k : Fin n) : Fin n → ℕ :=
  fun i ↦ if i = k then 1 else 0

@[simp]
theorem pureSingletonAction_apply {n : ℕ} (k i : Fin n) :
    pureSingletonAction k i = if i = k then 1 else 0 := by rfl

theorem pureSingletonAction_mem_actionSet {n : ℕ} (k : Fin n) :
    pureSingletonAction k ∈ actionSet n 1 1 :=
  actionSet_one_one_iff.mpr ⟨k, rfl⟩

/-- Pure singleton mixed strategy in $\Delta_n$ placing unit probability mass on resource `k`. -/
def pureSingletonStrategy {n : ℕ} (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i = k then 1 else 0

@[simp]
theorem pureSingletonStrategy_apply {n : ℕ} (k i : Fin n) :
    pureSingletonStrategy k i = if i = k then 1 else 0 := by rfl

theorem pureSingletonStrategy_mem_hypersimplex {n : ℕ} (k : Fin n) :
    pureSingletonStrategy k ∈ hypersimplex n 1 := by
  rw [mem_hypersimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [pureSingletonStrategy_apply]
    split_ifs <;> norm_num
  · simp only [pureSingletonStrategy_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Expected reward of player 2 under strategy profile `(p, q)` in the two-player singleton game:
when player 2 chooses resource `j`, she receives `E j / 2` if player 1 also picks `j` and `E j`
otherwise. -/
noncomputable def twoPlayerOpponentReward {n : ℕ} (E : Fin n → ℝ)
    (p q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, q j * (p j * E j / 2 + (1 - p j) * E j)

theorem twoPlayerOpponentReward_pureSingletonStrategy {n : ℕ} (E : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    twoPlayerOpponentReward E p (pureSingletonStrategy k) =
      p k * E k / 2 + (1 - p k) * E k := by
  unfold twoPlayerOpponentReward
  simp only [pureSingletonStrategy_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Against `twoPlayerSingletonOpt`, selecting resource $0$ achieves player 1's exact worst-case
expected utility. -/
theorem expectedUtility_twoPlayerSingletonOpt_pureSingletonAction_zero {n : ℕ} (hn : 0 < n)
    {E : Fin n → ℝ} (hE : IsPosReward E) :
    expectedUtility E (twoPlayerSingletonOpt hn E) (pureSingletonAction ⟨0, hn⟩) =
      worstCaseUtility 2 1 E (twoPlayerSingletonOpt hn E) := by
  let pStar := twoPlayerSingletonOpt hn E
  let v := twoPlayerSingletonArgmax hn E
  have hD := twoPlayerSingletonDenom_pos hE v
  have hprod : ∀ k : Fin n, pStar k * E k =
      if k ≤ v then 1 / twoPlayerSingletonDenom E v else 0 := fun k ↦ by
    dsimp only [pStar]; rw [twoPlayerSingletonOpt_apply]
    split_ifs
    · dsimp only [v] at hD ⊢; have := (hE k).ne'; have := hD.ne'; field_simp
    · ring
  have hsup : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ pStar j * E j) =
      1 / twoPlayerSingletonDenom E v := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · rw [hprod j]; split_ifs
      · exact le_rfl
      · positivity
    · calc 1 / twoPlayerSingletonDenom E v = pStar v * E v := by
            rw [hprod v]; simp
        _ ≤ Finset.univ.sup' _ (fun j ↦ pStar j * E j) :=
            Finset.le_sup' (fun j ↦ pStar j * E j) (Finset.mem_univ v)
  have h0le : (⟨0, hn⟩ : Fin n) ≤ v := Nat.zero_le v.1
  have h0prod : pStar ⟨0, hn⟩ * E ⟨0, hn⟩ = 1 / twoPlayerSingletonDenom E v := by
    rw [hprod ⟨0, hn⟩]; simp only [h0le, ↓reduceIte]
  have hexp : expectedUtility E pStar (pureSingletonAction ⟨0, hn⟩) =
      (∑ k : Fin n, pStar k * E k) - (1 / 2 : ℝ) * (pStar ⟨0, hn⟩ * E ⟨0, hn⟩) := by
    rw [expectedUtility_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ pStar k * E k)
        (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    have hrest :
        ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          E k * pStar k / (1 + (pureSingletonAction ⟨0, hn⟩ k : ℝ)) =
        ∑ k ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), pStar k * E k :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [pureSingletonAction_apply, Finset.ne_of_mem_erase hk, mul_comm]
    rw [hrest, pureSingletonAction_apply]; simp only [↓reduceIte, Nat.cast_one]; ring
  rw [worstCaseUtility_two_one_eq_sup hn, hsup, hexp, h0prod]

/-- Against `twoPlayerSingletonOpt`, selecting resource $0$ minimizes player 1's expected utility
over `actionSet n 1 1`. -/
theorem isMinOn_pureSingletonAction_zero_twoPlayerSingletonOpt {n : ℕ} (hn : 0 < n)
    {E : Fin n → ℝ} (hE : IsPosReward E) :
    IsMinOn (expectedUtility E (twoPlayerSingletonOpt hn E)) (actionSet n 1 1)
      (pureSingletonAction ⟨0, hn⟩) := by
  intro x hx
  change expectedUtility E (twoPlayerSingletonOpt hn E) (pureSingletonAction ⟨0, hn⟩) ≤
    expectedUtility E (twoPlayerSingletonOpt hn E) x
  rw [expectedUtility_twoPlayerSingletonOpt_pureSingletonAction_zero hn hE]
  exact worstCaseUtility_le_expectedUtility (m := 2) E (twoPlayerSingletonOpt hn E) hx

private theorem card_filter_le_fin {n : ℕ} (v : Fin n) :
    (Finset.univ.filter (fun k : Fin n ↦ k ≤ v)).card = v.1 + 1 := by
  rw [← Finset.card_range (v.1 + 1)]
  refine Finset.card_bij (fun k _ ↦ k.1)
    (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) v.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩, rfl⟩)

/-- Under positive nonincreasing rewards, player 2 cannot increase her expected reward over
`pureSingletonStrategy 0` by deviating to any mixed strategy `q ∈ hypersimplex n 1` when
player 1 plays `twoPlayerSingletonOpt`. -/
theorem twoPlayerOpponentReward_le_pureSingletonStrategy_zero {n : ℕ} (hn : 0 < n)
    {E : Fin n → ℝ} (hE : IsPosReward E) (hAnti : Antitone E)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ hypersimplex n 1) :
    twoPlayerOpponentReward E (twoPlayerSingletonOpt hn E) q ≤
      twoPlayerOpponentReward E (twoPlayerSingletonOpt hn E) (pureSingletonStrategy ⟨0, hn⟩) := by
  let pStar := twoPlayerSingletonOpt hn E
  let v := twoPlayerSingletonArgmax hn E
  let D := twoPlayerSingletonDenom E v
  let C := 1 / D
  have hD : 0 < D := twoPlayerSingletonDenom_pos hE v
  have h0le : (⟨0, hn⟩ : Fin n) ≤ v := Nat.zero_le v.1
  have hprod : ∀ k : Fin n, pStar k * E k = if k ≤ v then C else 0 := fun k ↦ by
    dsimp only [pStar, C, D]; rw [twoPlayerSingletonOpt_apply]
    split_ifs
    · dsimp only [v] at hD ⊢; have := (hE k).ne'; have := hD.ne'; field_simp
    · ring
  have h0_eq : twoPlayerOpponentReward E pStar (pureSingletonStrategy ⟨0, hn⟩) =
      E ⟨0, hn⟩ - C / 2 := by
    rw [twoPlayerOpponentReward_pureSingletonStrategy]
    have h0p : pStar ⟨0, hn⟩ * E ⟨0, hn⟩ = C := by
      rw [hprod ⟨0, hn⟩]; simp only [h0le, ↓reduceIte]
    linarith
  have hterm_le : ∀ j : Fin n, pStar j * E j / 2 + (1 - pStar j) * E j ≤ E ⟨0, hn⟩ - C / 2 := by
    intro j
    by_cases hj : j ≤ v
    · have hjp : pStar j * E j = C := by rw [hprod j]; simp only [hj, ↓reduceIte]
      have hEj : E j ≤ E ⟨0, hn⟩ := hAnti (Nat.zero_le j.1)
      linarith
    · have hjp : pStar j * E j = 0 := by rw [hprod j]; simp only [hj, ↓reduceIte]
      have hlt : v.1 + 1 < n := by
        have hlt_j : v < j := not_le.mp hj
        exact lt_of_le_of_lt hlt_j j.2
      let vNext : Fin n := ⟨v.1 + 1, hlt⟩
      have hstep := twoPlayerSingletonDenom_step E (show vNext.1 = v.1 + 1 from rfl)
      have hle_val := le_twoPlayerSingletonVal_argmax hn E vNext
      rw [twoPlayerSingletonVal_def, twoPlayerSingletonVal_def, hstep] at hle_val
      have hDvNext := twoPlayerSingletonDenom_pos hE vNext
      have hnum : (vNext.1 : ℝ) + 1 / 2 = ((v.1 : ℝ) + 1 / 2) + 1 := by
        dsimp [vNext]; push_cast; ring
      rw [hnum, div_le_div_iff₀ (by rw [← hstep]; exact hDvNext) hD] at hle_val
      have hD_le : D ≤ ((v.1 : ℝ) + 1 / 2) * (1 / E vNext) := by dsimp only [D]; nlinarith
      have hcard : (Finset.univ.filter (fun k : Fin n ↦ k ≤ v)).card = v.1 + 1 :=
        card_filter_le_fin v
      have hD_ge : ((v.1 : ℝ) + 1) / E ⟨0, hn⟩ ≤ D := by
        dsimp only [D]; rw [twoPlayerSingletonDenom_def]
        calc ((v.1 : ℝ) + 1) / E ⟨0, hn⟩
            = ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ v), 1 / E ⟨0, hn⟩ := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
          _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ v), 1 / E k :=
              Finset.sum_le_sum fun k _ ↦
                one_div_le_one_div_of_le (hE k) (hAnti (Nat.zero_le k.1))
      have hE0 := hE ⟨0, hn⟩
      have hEvNext := hE vNext
      have hDE0 : (v.1 : ℝ) + 1 ≤ D * E ⟨0, hn⟩ := (div_le_iff₀ hE0).mp hD_ge
      have hDEv : D * E vNext ≤ (v.1 : ℝ) + 1 / 2 := by
        have h := mul_le_mul_of_nonneg_right hD_le hEvNext.le
        rw [mul_assoc, one_div_mul_cancel hEvNext.ne', mul_one] at h; exact h
      have hEvNext_mul : ((v.1 : ℝ) + 1) * E vNext ≤ ((v.1 : ℝ) + 1 / 2) * E ⟨0, hn⟩ := by
        have h1 : ((v.1 : ℝ) + 1) * E vNext ≤ (D * E ⟨0, hn⟩) * E vNext :=
          mul_le_mul_of_nonneg_right hDE0 hEvNext.le
        have h2 : (D * E vNext) * E ⟨0, hn⟩ ≤ ((v.1 : ℝ) + 1 / 2) * E ⟨0, hn⟩ :=
          mul_le_mul_of_nonneg_right hDEv hE0.le
        linarith
      have hC_mul : ((v.1 : ℝ) + 1) * C ≤ E ⟨0, hn⟩ := by
        dsimp only [C]; rw [mul_one_div, div_le_iff₀ hD]; linarith
      have hv1_pos : (0 : ℝ) < (v.1 : ℝ) + 1 := by positivity
      have hEvNext_le : E vNext ≤ E ⟨0, hn⟩ - C / 2 := by nlinarith
      have hEj_le : E j ≤ E vNext := hAnti (show vNext ≤ j by change v.1 + 1 ≤ j.1; omega)
      linarith
  rw [h0_eq]; unfold twoPlayerOpponentReward
  calc ∑ j : Fin n, q j * (pStar j * E j / 2 + (1 - pStar j) * E j)
      ≤ ∑ j : Fin n, q j * (E ⟨0, hn⟩ - C / 2) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm_le j) (hq.1 j).1
    _ = (∑ j : Fin n, q j) * (E ⟨0, hn⟩ - C / 2) := (Finset.sum_mul _ _ _).symm
    _ = E ⟨0, hn⟩ - C / 2 := by rw [hq.2, one_mul]

/-- Combined statement of the opponent best-response property for the two-player singleton game
($m = 2, r = 1, n \ge 2$): against `twoPlayerSingletonOpt`, selecting resource $0$ belongs to
`actionSet n 1 1`, minimizes player 1's expected utility, and maximizes player 2's expected reward
over `hypersimplex n 1`. -/
theorem lemma4_twoPlayerSingleton_bestResponse {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : IsPosReward E) (hAnti : Antitone E) :
    let pStar := twoPlayerSingletonOpt (by omega) E
    pureSingletonAction ⟨0, by omega⟩ ∈ actionSet n 1 1 ∧
      IsMinOn (expectedUtility E pStar) (actionSet n 1 1) (pureSingletonAction ⟨0, by omega⟩) ∧
      ∀ q ∈ hypersimplex n 1,
        twoPlayerOpponentReward E pStar q ≤
          twoPlayerOpponentReward E pStar (pureSingletonStrategy ⟨0, by omega⟩) :=
  ⟨pureSingletonAction_mem_actionSet ⟨0, by omega⟩,
    isMinOn_pureSingletonAction_zero_twoPlayerSingletonOpt (by omega) hE,
    fun _ hq ↦ twoPlayerOpponentReward_le_pureSingletonStrategy_zero (by omega) hE hAnti hq⟩

/-- Concrete non-degenerate intended-domain witness for the opponent best-response property on
$n = 3, E = (6, 4, 2)$ (where $v = 1 < 2$, $\vec{p}^* = (2/5, 3/5, 0)$, worst-case utility is
$18/5$, and player 2's best-response reward is $24/5$). -/
theorem twoPlayer_singleton_bestResponse_witness :
    let E : Fin 3 → ℝ := ![6, 4, 2]
    let pStar := twoPlayerSingletonOpt (by decide) E
    IsPosReward E ∧ Antitone E ∧ twoPlayerSingletonArgmax (by decide) E = 1 ∧
      pStar = !₂[2 / 5, 3 / 5, 0] ∧
      pureSingletonAction (0 : Fin 3) ∈ actionSet 3 1 1 ∧
      IsMinOn (expectedUtility E pStar) (actionSet 3 1 1) (pureSingletonAction 0) ∧
      expectedUtility E pStar (pureSingletonAction 0) = 18 / 5 ∧
      maximinUtility 2 1 E = 18 / 5 ∧
      twoPlayerOpponentReward E pStar (pureSingletonStrategy 0) = 24 / 5 ∧
      ∀ q ∈ hypersimplex 3 1, twoPlayerOpponentReward E pStar q ≤ 24 / 5 := by
  dsimp only
  obtain ⟨hE, hAnti, hu, hp, hmax⟩ := twoPlayer_singleton_witness
  have hL4 := lemma4_twoPlayerSingleton_bestResponse (n := 3) (by decide) hE hAnti
  have hexp0 :
      expectedUtility (![6, 4, 2] : Fin 3 → ℝ)
        (twoPlayerSingletonOpt (by decide) ![6, 4, 2]) (pureSingletonAction (0 : Fin 3)) =
      18 / 5 := by
    change expectedUtility (![6, 4, 2] : Fin 3 → ℝ)
        (twoPlayerSingletonOpt (by decide) ![6, 4, 2])
        (pureSingletonAction ⟨0, by decide⟩) = 18 / 5
    rw [expectedUtility_twoPlayerSingletonOpt_pureSingletonAction_zero (by decide) hE,
      worstCaseUtility_twoPlayerSingletonOpt (by decide) hE,
      ← maximinUtility_two_one_eq (by decide) hE hAnti, hmax]
  have hopp0 :
      twoPlayerOpponentReward (![6, 4, 2] : Fin 3 → ℝ)
        (twoPlayerSingletonOpt (by decide) ![6, 4, 2]) (pureSingletonStrategy (0 : Fin 3)) =
      24 / 5 := by
    rw [twoPlayerOpponentReward_pureSingletonStrategy, hp]
    simp; norm_num
  refine ⟨hE, hAnti, hu, hp, hL4.1, hL4.2.1, hexp0, hmax, hopp0, fun q hq ↦ ?_⟩
  rw [← hopp0]
  exact hL4.2.2 q hq

end Papers.arxiv_2402_05300

end
