module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Pudwell, "On an Erdős-Szekeres Game",
   arXiv:2411.17875, https://arxiv.org/abs/2411.17875, DOI:
   https://doi.org/10.46298/dmtcs.14855. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17875.OtherDirections

/-!
# Move-Count Range and Strategy Length Bounds (Section 7.3, Table 1)

This module formalizes Section 3 (`b = 2` move counts and explicit strategy) and Section 7.3
(`\label{T:range}`, Table 1, lines 1496–1522) of Lara Pudwell, *On an Erdős-Szekeres Game*
(`arXiv:2411.17875`, DMTCS vol. 27:1, 2026), under standard Lean axioms:

1. **General move-count bounds**: every `(a, b)` permutation game (`b ≤ a`, `1 ≤ b`) lasts between
   `b` and `(a - 1) * (b - 1) + 1` moves, with both endpoints attained (`min_ab_le_gameEndTurn`,
   `b_le_gameEndTurn`, `exists_strategies_gameEndTurn_eq_b`,
   `exists_strategies_gameEndTurn_eq_max`).
2. **`b = 2` strategy and move counts**: `permStrategyB2` always ends in `≤ a` moves, wins for
   Player 1 when `Even a` and for Player 2 when `Odd a`, and takes `a` moves against any
   non-suicidal opponent.
3. **`b = 3` strategy move counts**: `permStrategyB3 a` (`3 ≤ a`) ends in `≤ 2 * a - 2` moves
   against every opponent and equals `2 * a - 2` against any opponent avoiding premature losing
   moves (`gameEndTurn_permStrategyB3_eq_of_open_avoiding`,
   `gameEndTurn_permStrategyB3_le_and_attained`).

## Source correspondence

- `ESgame_final.tex`:
  - Section 3 (lines 241–246): `b = 2` largest-entry strategy creating `I_a` on turn `a`.
  - Section 7.3 (Table 1, lines 1496–1520): minimum, maximum, and strategy move
    counts for `2 ≤ b ≤ 5`.

## Formalization Notes

- Section 7.3, Table 1 (`\label{T:range}`, line 1511) lists `"2a - 3 or 2a - 1"` for `b = 4`. Those
  are board-shading moves (`b4StrategyBoardTrace_moves_eq` in `FourStrategy`), whereas the
  corresponding permutation-game move count is `2a - 2` or `2a`
  (`gameEndTurn_permStrategyB4_eq_of_avoids`).
-/

public section

open Function

namespace Papers.arxiv_2411_17875

section MoveCountRange

/-- Every `(a, b)` permutation game (`0 < a`, `0 < b`) lasts at least `min a b` moves. -/
theorem min_ab_le_gameEndTurn {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (σ τ : PermStrategy) :
    min a b ≤ gameEndTurn a b ha hb σ τ := by
  by_contra hlt; set T := gameEndTurn a b ha hb σ τ
  have hforb := hasForbiddenMonotone_gameEndTurn ha hb σ τ
  rcases hpt : playTrace σ τ T with ⟨n, π⟩
  have hn : n = T := by rw [← fst_playTrace σ τ T, hpt]
  rw [hpt] at hforb; dsimp only at hforb; rw [hasForbiddenMonotone_iff ha hb] at hforb
  rcases hforb with hI | hJ
  · have hsz := Equiv.Perm.size_le_of_containsPattern hI
    rw [PatternPerm.size_increasingPerm, hn] at hsz; omega
  · have hsz := Equiv.Perm.size_le_of_containsPattern hJ
    rw [PatternPerm.size_decreasingPerm, hn] at hsz; omega

/-- When `b ≤ a` and `0 < b`, every `(a, b)` permutation game lasts at least `b` moves. -/
theorem b_le_gameEndTurn {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (σ τ : PermStrategy) :
    b ≤ gameEndTurn a b (by omega) hb σ τ := by
  have h := min_ab_le_gameEndTurn (by omega : 0 < a) hb σ τ; rwa [Nat.min_eq_right hba] at h

/-- When `1 ≤ b` and `b ≤ a`, the minimum move bound `b` is attained (both players play `0`). -/
theorem exists_strategies_gameEndTurn_eq_b {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ∃ σ τ : PermStrategy, gameEndTurn a b (by omega) (by omega) σ τ = b := by
  let σ₀ : PermStrategy := fun _ _ ↦ 0
  refine ⟨σ₀, σ₀, le_antisymm ?_ (b_le_gameEndTurn (by omega) hba σ₀ σ₀)⟩
  have hdec_ge : ∀ t : ℕ, 1 ≤ t → ∀ {n : ℕ} {π : Equiv.Perm (Fin n)},
      playTrace σ₀ σ₀ t = ⟨n, π⟩ → ∃ i : Fin n, t ≤ decEndLen π i := fun t ↦ by
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro _ n₂ π₂ hpt₂; cases t with
      | zero =>
        have hn₂ : n₂ = 1 := by have := congrArg Sigma.fst hpt₂; simpa using this.symm
        subst hn₂; exact ⟨0, one_le_decEndLen π₂ 0⟩
      | succ t =>
        rcases hpt₁ : playTrace σ₀ σ₀ (t + 1) with ⟨n₁, π₁⟩
        obtain ⟨i, hi⟩ := ih (by omega) hpt₁
        have hstep : playTrace σ₀ σ₀ (t + 2) = ⟨n₁ + 1, extendPerm π₁ 0⟩ := by
          rw [playTrace_succ, hpt₁]; dsimp [σ₀]; split_ifs <;> rfl
        cases hpt₂.symm.trans hstep; refine ⟨Fin.last n₁, ?_⟩; rw [decEndLen_extendPerm_last]
        have := Finset.le_sup
          (s := Finset.univ.filter fun j : Fin n₁ ↦ (0 : Fin (n₁ + 1)).val ≤ (π₁ j).val)
          (f := decEndLen π₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.zero_le _⟩); omega
  apply gameEndTurn_le_of_hasForbiddenMonotone (by omega) (by omega)
  rcases hpt : playTrace σ₀ σ₀ b with ⟨n, π⟩; obtain ⟨i, hi⟩ := hdec_ge b hb hpt
  exact (hasForbiddenMonotone_iff_exists_endLen (by omega) (by omega) π).mpr ⟨i, .inr hi⟩

/-- The Erdős–Szekeres upper bound `(a - 1) * (b - 1) + 1` on `gameEndTurn` is attained for all
`0 < a`, `0 < b` via an explicit block-decreasing strategy. -/
theorem exists_strategies_gameEndTurn_eq_max {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ σ τ : PermStrategy, gameEndTurn a b ha hb σ τ = (a - 1) * (b - 1) + 1 := by
  set M := a - 1; set R := b - 1
  by_cases hMR : M * R = 0
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, le_antisymm ?_
      (by have := one_le_gameEndTurn ha hb (fun _ _ ↦ 0) (fun _ _ ↦ 0); omega)⟩
    have := gameEndTurn_le ha hb (fun _ _ ↦ 0) (fun _ _ ↦ 0); omega
  · have hR : 0 < R := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hMR
    let σ_max : PermStrategy := fun n _ ↦
      ⟨(n / R) * R, Nat.lt_succ_of_le (Nat.div_mul_le_self n R)⟩
    have hinv : ∀ t : ℕ, ∃ π : Equiv.Perm (Fin t), playTrace σ_max σ_max t = ⟨t, π⟩ ∧
        ∀ i : Fin t, (i.val / R) * R ≤ (π i).val ∧ (π i).val < (i.val / R + 1) * R ∧
          incEndLen π i ≤ i.val / R + 1 ∧ decEndLen π i ≤ i.val % R + 1 := fun t ↦ by
      induction t with
      | zero => exact ⟨1, rfl, fun i ↦ Fin.elim0 i⟩
      | succ t ih =>
        obtain ⟨π, hpt, hbd⟩ := ih
        let v : Fin (t + 1) := ⟨(t / R) * R, Nat.lt_succ_of_le (Nat.div_mul_le_self t R)⟩
        have hstep : playTrace σ_max σ_max (t + 1) = ⟨t + 1, extendPerm π v⟩ := by
          rw [playTrace_succ, hpt]; dsimp [σ_max]; rw [ite_self]
        refine ⟨extendPerm π v, hstep, fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
        · simp only [Fin.val_last, extendPerm_last, v]
          refine ⟨le_rfl, by rw [Nat.add_one_mul]; omega, ?_, ?_⟩
          · rw [incEndLen_extendPerm_last]; dsimp only [v]
            have hsup : (Finset.univ.filter fun i : Fin t ↦ (π i).val < (t / R) * R).sup
                (incEndLen π) ≤ t / R := Finset.sup_le fun i hi ↦ by
              obtain ⟨hlo, _, hinc, _⟩ := hbd i
              have := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hlo (Finset.mem_filter.mp hi).2)
              omega
            omega
          · rw [decEndLen_extendPerm_last]; dsimp only [v]
            have hsup : (Finset.univ.filter fun i : Fin t ↦ (t / R) * R ≤ (π i).val).sup
                (decEndLen π) ≤ t % R := Finset.sup_le fun i hi ↦ by
              obtain ⟨_, hhi, _, hdec⟩ := hbd i
              have hdiv_ge := Nat.lt_of_mul_lt_mul_right
                (lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hhi)
              have hdiv_eq : i.val / R = t / R :=
                le_antisymm (Nat.div_le_div_right i.isLt.le) (by omega)
              have h1 := Nat.div_add_mod i.val R; have h2 := Nat.div_add_mod t R
              have := i.isLt; rw [hdiv_eq] at h1; omega
            omega
        · obtain ⟨hlo, hhi, hinc, hdec⟩ := hbd i
          simp only [Fin.val_castSucc, extendPerm_castSucc, incEndLen_extendPerm_castSucc,
            decEndLen_extendPerm_castSucc]
          refine ⟨?_, ?_, hinc, hdec⟩
          · by_cases hlt : (π i).val < v.val
            · rwa [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hlt), Fin.val_castSucc]
            · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp hlt)), Fin.val_succ]
              omega
          · by_cases hlt : (π i).val < v.val
            · rwa [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hlt), Fin.val_castSucc]
            · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp hlt)), Fin.val_succ]
              have hdiv_ge := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (not_lt.mp hlt) hhi)
              have hdiv_eq : i.val / R = t / R :=
                le_antisymm (Nat.div_le_div_right i.isLt.le) (by omega)
              have ht_eq := Nat.div_add_mod t R; have hmod_lt := Nat.mod_lt t hR
              have hpi_lt := (π i).isLt
              rw [Nat.mul_comm, ← hdiv_eq] at ht_eq; rw [Nat.add_one_mul]; omega
    refine ⟨σ_max, σ_max, le_antisymm (gameEndTurn_le ha hb σ_max σ_max) ?_⟩
    by_contra hlt; set T := gameEndTurn a b ha hb σ_max σ_max
    obtain ⟨π, hpt, hbd⟩ := hinv T
    have hforb := hasForbiddenMonotone_gameEndTurn ha hb σ_max σ_max
    rw [hpt] at hforb; obtain ⟨i, hi⟩ := (hasForbiddenMonotone_iff_exists_endLen ha hb π).mp hforb
    have hi_lt : i.val < M * R := Nat.lt_of_lt_of_le i.isLt (by omega)
    have hdiv_lt : i.val / R < M := Nat.div_lt_of_lt_mul (Nat.mul_comm M R ▸ hi_lt)
    have hmod_lt : i.val % R < R := Nat.mod_lt i.val hR
    obtain ⟨_, _, hinc, hdec⟩ := hbd i; omega

/-- Canonical `b = 2` permutation strategy: always play a new largest entry `Fin.last n`. -/
def permStrategyB2 : PermStrategy := fun n _ ↦ Fin.last n

private lemma extendPerm_one_last (n : ℕ) :
    extendPerm (1 : Equiv.Perm (Fin n)) (Fin.last n) = (1 : Equiv.Perm (Fin (n + 1))) := by
  ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.succAbove_last]) i

private lemma not_hasForbidden_one_lt {a m : ℕ} (hm : m < a) :
    ¬ HasForbiddenMonotone a 2 (1 : Equiv.Perm (Fin m)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · omega
  · rw [hasForbiddenMonotone_iff_exists_endLen ha0 (by omega)]; push Not; intro i
    rw [incEndLen_one_eq, (decEndLen_eq_one_iff_isLeftToRightMaxAt 1 i).mpr fun _ hji ↦ hji]
    have := i.isLt; omega

/-- When both players play `permStrategyB2` (`2 ≤ a`), the `(a, 2)`-game lasts `a` moves. -/
theorem gameEndTurn_permStrategyB2_self {a : ℕ} (ha : 2 ≤ a) :
    gameEndTurn a 2 (by omega) (by omega) permStrategyB2 permStrategyB2 = a := by
  have htrace_one : ∀ t : ℕ, playTrace permStrategyB2 permStrategyB2 t = ⟨t, 1⟩ := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [playTrace_succ, ih]; dsimp [permStrategyB2]; rw [ite_self]
      exact congrArg (Sigma.mk (t + 1)) (extendPerm_one_last t)
  refine (gameEndTurn_eq_iff (by omega) (by omega)).mpr ⟨?_, fun s hs ↦ ?_⟩
  · rw [htrace_one a]; dsimp only
    exact (hasForbiddenMonotone_iff_exists_endLen (by omega) (by omega) _).mpr
      ⟨⟨a - 1, by omega⟩, .inl (by rw [incEndLen_one_eq]; dsimp; omega)⟩
  · rw [htrace_one s]; exact not_hasForbidden_one_lt hs

/-- Every play of `permStrategyB2` as Player 1 in `(a, 2)` (`2 ≤ a`) ends in `≤ a` moves, and when
`Even a`, `permStrategyB2` is an explicit winning misère strategy for Player 1. -/
theorem permStrategyB2_moves_and_win {a : ℕ} (ha : 2 ≤ a) :
    (∀ τ : PermStrategy, gameEndTurn a 2 (by omega) (by omega) permStrategyB2 τ ≤ a) ∧
    (Even a → IsWinningMisereStrategyP1 a 2 permStrategyB2) := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < 2 := by omega
  have hle : ∀ τ : PermStrategy, gameEndTurn a 2 ha0 hb0 permStrategyB2 τ ≤ a :=
    fun τ ↦ by have := gameEndTurn_le ha0 hb0 permStrategyB2 τ; omega
  refine ⟨hle, fun ⟨k, hk⟩ ↦ ?_⟩
  rw [isWinningMisereStrategyP1_iff_gameEndTurn ha0 hb0]; intro τ
  set T := gameEndTurn a 2 ha0 hb0 permStrategyB2 τ
  have htrace_id : ∀ s < T, playTrace permStrategyB2 τ s = ⟨s, 1⟩ := fun s hs ↦ by
    rcases hpt : playTrace permStrategyB2 τ s with ⟨n, π⟩
    have hn : n = s := by rw [← fst_playTrace permStrategyB2 τ s, hpt]
    subst hn
    have hav : ¬ HasForbiddenMonotone a 2 π := by
      have := not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 hs; rwa [hpt] at this
    rw [eq_one_of_not_hasForbiddenMonotone_two ha0 hav]
  by_contra hnotEven; obtain ⟨m, hTm⟩ := Nat.not_even_iff_odd.mp hnotEven
  have hm_lt : 2 * m + 1 < a := by have := hle τ; omega
  have hpt_odd : playTrace permStrategyB2 τ (2 * m + 1) = ⟨2 * m + 1, 1⟩ := by
    rw [playTrace_succ_of_even ⟨m, by omega⟩, htrace_id (2 * m) (by omega)]
    exact congrArg (Sigma.mk (2 * m + 1)) (extendPerm_one_last (2 * m))
  have hforb : HasForbiddenMonotone a 2 (playTrace permStrategyB2 τ T).2 :=
    hasForbiddenMonotone_gameEndTurn ha0 hb0 permStrategyB2 τ
  rw [hTm, hpt_odd] at hforb
  exact not_hasForbidden_one_lt hm_lt hforb

/-- Every play of `permStrategyB2` as Player 2 in `(a, 2)` (`2 ≤ a`) ends in `≤ a` moves, and when
`Odd a`, `permStrategyB2` is an explicit winning misère strategy for Player 2. -/
theorem permStrategyB2_p2_moves_and_win {a : ℕ} (ha : 2 ≤ a) :
    (∀ σ : PermStrategy, gameEndTurn a 2 (by omega) (by omega) σ permStrategyB2 ≤ a) ∧
    (Odd a → IsWinningMisereStrategyP2 a 2 permStrategyB2) := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < 2 := by omega
  have hle : ∀ σ : PermStrategy, gameEndTurn a 2 ha0 hb0 σ permStrategyB2 ≤ a :=
    fun σ ↦ by have := gameEndTurn_le ha0 hb0 σ permStrategyB2; omega
  refine ⟨hle, fun hodd ↦ ?_⟩
  rw [isWinningMisereStrategyP2_iff_gameEndTurn ha0 hb0]; intro σ
  set T := gameEndTurn a 2 ha0 hb0 σ permStrategyB2
  have htrace_id : ∀ s < T, playTrace σ permStrategyB2 s = ⟨s, 1⟩ := fun s hs ↦ by
    rcases hpt : playTrace σ permStrategyB2 s with ⟨n, π⟩
    have hn : n = s := by rw [← fst_playTrace σ permStrategyB2 s, hpt]
    subst hn
    have hav : ¬ HasForbiddenMonotone a 2 π := by
      have := not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 hs; rwa [hpt] at this
    rw [eq_one_of_not_hasForbiddenMonotone_two ha0 hav]
  by_contra hnotOdd; obtain ⟨m, hTm⟩ := Nat.not_odd_iff_even.mp hnotOdd
  have h1 : 1 ≤ T := one_le_gameEndTurn ha0 hb0 σ permStrategyB2
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hTev : Even T := ⟨r + 1, by omega⟩
  have hlt_a : 2 * r + 2 < a := by
    refine lt_of_le_of_ne (by have := hle σ; omega) fun heq ↦ ?_
    obtain ⟨k, hk⟩ := hodd; omega
  have hpt_even : playTrace σ permStrategyB2 (2 * r + 2) = ⟨2 * r + 2, 1⟩ := by
    rw [playTrace_succ_of_odd (t := 2 * r + 1) ⟨r, rfl⟩,
      show 2 * r + 1 + 1 = 2 * r + 2 by omega, htrace_id (2 * r + 1) (by omega)]
    exact congrArg (Sigma.mk (2 * r + 2)) (extendPerm_one_last (2 * r + 1))
  have hforb : HasForbiddenMonotone a 2 (playTrace σ permStrategyB2 T).2 :=
    hasForbiddenMonotone_gameEndTurn ha0 hb0 σ permStrategyB2
  rw [show T = 2 * r + 2 by omega, hpt_even] at hforb
  exact not_hasForbidden_one_lt hlt_a hforb

/-- If Player 2 avoids premature losing moves while open cells remain, `permStrategyB2` finishes
the `(a, 2)`-game (`2 ≤ a`) in `a` moves. -/
theorem gameEndTurn_permStrategyB2_eq_a_of_avoids {a : ℕ} (ha : 2 ≤ a) {τ : PermStrategy}
    (hτ : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), Odd n → ¬ HasForbiddenMonotone a 2 π →
      seidenbergElimSet π ≠ boardGrid a 2 → ¬ HasForbiddenMonotone a 2 (extendPerm π (τ n π))) :
    gameEndTurn a 2 (by omega) (by omega) permStrategyB2 τ = a := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < 2 := by omega
  set T := gameEndTurn a 2 ha0 hb0 permStrategyB2 τ
  refine le_antisymm ((permStrategyB2_moves_and_win ha).1 τ) ?_
  by_contra hlt; obtain ⟨m, hm⟩ : ∃ m, T = m + 1 := ⟨T - 1, by
    have := one_le_gameEndTurn ha0 hb0 permStrategyB2 τ; omega⟩
  have hm_lt : m < T := by omega
  rcases hpt : playTrace permStrategyB2 τ m with ⟨n, π⟩
  have hn : n = m := by rw [← fst_playTrace permStrategyB2 τ m, hpt]
  subst hn
  have hav : ¬ HasForbiddenMonotone a 2 π := by
    have := not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 hm_lt; rwa [hpt] at this
  have hπ1 : π = 1 := eq_one_of_not_hasForbiddenMonotone_two ha0 hav
  have hforb : HasForbiddenMonotone a 2 (playTrace permStrategyB2 τ T).2 :=
    hasForbiddenMonotone_gameEndTurn ha0 hb0 permStrategyB2 τ
  rcases Nat.even_or_odd n with hev | hodd
  · rw [hm, playTrace_succ_of_even hev, hpt] at hforb
    dsimp only [permStrategyB2] at hforb
    rw [hπ1, extendPerm_one_last] at hforb
    exact not_hasForbidden_one_lt (by omega : n + 1 < a) hforb
  · have hne : seidenbergElimSet π ≠ boardGrid a 2 := fun heq ↦ by
      have hm_sub : n ≤ a - 2 := by omega
      have hmem : (a - 1, 1) ∈ seidenbergElimSet π :=
        heq ▸ mem_boardGrid.mpr ⟨by omega, le_rfl, le_rfl, by omega⟩
      obtain ⟨_, _, i, hi, _⟩ := mem_seidenbergElimSet.mp hmem
      rw [hπ1, incEndLen_one_eq] at hi; have := i.isLt; omega
    rw [hm, playTrace_succ_of_odd hodd, hpt] at hforb
    exact hτ n π hodd hav hne hforb

/-- If Player 2 never creates a forbidden `(a, 3)` pattern while open board cells remain, then
`permStrategyB3 a` (`3 ≤ a`) finishes the `(a, 3)`-game in `2 * a - 2` moves. -/
theorem gameEndTurn_permStrategyB3_eq_of_open_avoiding {a : ℕ} (ha : 3 ≤ a) {τ : PermStrategy}
    (hτ : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), Odd n → ¬ HasForbiddenMonotone a 3 π →
      seidenbergElimSet π ≠ boardGrid a 3 → ¬ HasForbiddenMonotone a 3 (extendPerm π (τ n π))) :
    gameEndTurn a 3 (by omega) (by omega) (permStrategyB3 a) τ = 2 * a - 2 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < 3 := by omega
  let σ := permStrategyB3 a
  have hwin := isWinningMisereStrategyP1_permStrategyB3 ha
  set T := gameEndTurn a 3 ha0 hb0 σ τ
  have hTev : Even T := (isWinningMisereStrategyP1_iff_gameEndTurn ha0 hb0 σ).mp hwin τ
  have hle : T ≤ 2 * a - 2 := by
    obtain ⟨m, hm⟩ := hTev; have := gameEndTurn_le ha0 hb0 σ τ; omega
  have hstep_even : ∀ {m n₁ : ℕ} {π₁ : Equiv.Perm (Fin n₁)}, m ≤ a - 3 →
      2 * m + 1 < T → playTrace σ τ (2 * m + 1) = ⟨n₁, π₁⟩ →
      (∀ i : Fin n₁, incEndLen π₁ i + decEndLen π₁ i ≤ m + 2) → 2 * (m + 1) < T := by
    intro m n₁ π₁ hm hlt1 hpt1 hsum
    have hn₁ : n₁ = 2 * m + 1 := by rw [← fst_playTrace σ τ (2 * m + 1), hpt1]
    have hav₁ : ¬ HasForbiddenMonotone a 3 π₁ := by
      have := not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 hlt1; rwa [hpt1] at this
    have hne_grid : seidenbergElimSet π₁ ≠ boardGrid a 3 := fun heq ↦ by
      have hmem : (a - 1, 2) ∈ seidenbergElimSet π₁ :=
        heq ▸ mem_boardGrid.mpr ⟨by omega, le_rfl, by omega, le_rfl⟩
      obtain ⟨_, _, i, _, _⟩ := mem_seidenbergElimSet.mp hmem; have := hsum i; omega
    have hav₂ := hτ n₁ π₁ ⟨m, hn₁⟩ hav₁ hne_grid
    have hpt2 : playTrace σ τ (2 * (m + 1)) = ⟨n₁ + 1, extendPerm π₁ (τ n₁ π₁)⟩ := by
      have hs := playTrace_succ_of_odd (σ := σ) (τ := τ) (t := 2 * m + 1) ⟨m, rfl⟩
      rwa [hpt1] at hs
    refine lt_of_le_of_ne (by omega) fun heq ↦ hav₂ ?_
    have hf : HasForbiddenMonotone a 3 (playTrace σ τ T).2 :=
      hasForbiddenMonotone_gameEndTurn ha0 hb0 σ τ
    rwa [← heq, hpt2] at hf
  have hinv : ∀ m ≤ a - 3, 2 * m + 1 < T ∧
      ∀ {n₁ : ℕ} {π₁ : Equiv.Perm (Fin n₁)}, playTrace σ τ (2 * m + 1) = ⟨n₁, π₁⟩ →
        ∀ i : Fin n₁, incEndLen π₁ i + decEndLen π₁ i ≤ m + 2 ∧
          (incEndLen π₁ i = m + 1 → (π₁ i).val = n₁ - 1) := fun m ↦ by
    induction m with
    | zero =>
      intro _
      have h1lt : 1 < T := by
        obtain ⟨r, hr⟩ := hTev; have := one_le_gameEndTurn ha0 hb0 σ τ; omega
      refine ⟨h1lt, @fun n₁ π₁ hpt i ↦ ?_⟩
      have hpt1 : playTrace σ τ 1 = ⟨1, extendPerm 1 0⟩ := rfl
      have heq := hpt.symm.trans hpt1; cases heq
      obtain rfl : i = Fin.last 0 := Fin.ext (by have := i.isLt; omega)
      obtain ⟨hp1, hp2⟩ := Prod.mk.inj (seidenbergPair_extendPerm_zero 1 0)
      change incEndLen _ _ = 1 at hp1; change decEndLen _ _ = 1 at hp2
      exact ⟨by omega, fun _ ↦ by simp⟩
    | succ m ih =>
      intro hm_le; obtain ⟨hlt1, hbd₁⟩ := ih (by omega)
      rcases hpt1 : playTrace σ τ (2 * m + 1) with ⟨n₁, π₁⟩
      have hn₁ : n₁ = 2 * m + 1 := by rw [← fst_playTrace σ τ (2 * m + 1), hpt1]
      have hbd₁' := hbd₁ hpt1
      have h2m2_lt := hstep_even (by omega) hlt1 hpt1 (fun i ↦ (hbd₁' i).1)
      have hlt3 : 2 * (m + 1) + 1 < T := by obtain ⟨r, hr⟩ := hTev; omega
      refine ⟨hlt3, @fun n₃ π₃ hpt3_eq j ↦ ?_⟩
      let v₂ := τ n₁ π₁; set π₂ := extendPerm π₁ v₂; let v₃ := σ (n₁ + 1) π₂
      have hpt2 : playTrace σ τ (2 * (m + 1)) = ⟨n₁ + 1, π₂⟩ := by
        have hs := playTrace_succ_of_odd (σ := σ) (τ := τ) (t := 2 * m + 1) ⟨m, rfl⟩
        rwa [hpt1] at hs
      have hpt3 : playTrace σ τ (2 * (m + 1) + 1) = ⟨n₁ + 2, extendPerm π₂ v₃⟩ := by
        have hs := playTrace_succ_of_even (σ := σ) (τ := τ) (t := 2 * (m + 1)) ⟨m + 1, by omega⟩
        rwa [hpt2] at hs
      have hav₂ : ¬ HasForbiddenMonotone a 3 π₂ := by
        have := not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 h2m2_lt; rwa [hpt2] at this
      have hav₃ : ¬ HasForbiddenMonotone a 3 (extendPerm π₂ v₃) := by
        have := not_hasForbiddenMonotone_of_lt_gameEndTurn ha0 hb0 hlt3; rwa [hpt3] at this
      have hdec₂ : ∀ x : Fin (n₁ + 1), decEndLen π₂ x ≤ 2 := fun x ↦ by
        have h := (hasForbiddenMonotone_iff_exists_endLen ha0 hb0 π₂).not.mp hav₂
        push Not at h; have := (h x).2; omega
      have hdec₃ : ∀ x : Fin (n₁ + 2), decEndLen (extendPerm π₂ v₃) x ≤ 2 := fun x ↦ by
        have h := (hasForbiddenMonotone_iff_exists_endLen ha0 hb0 _).not.mp hav₃
        push Not at h; have := (h x).2; omega
      have hinc₁_le : ∀ y : Fin n₁, incEndLen π₁ y ≤ m + 1 := fun y ↦ by
        have := (hbd₁' y).1; have := one_le_decEndLen π₁ y; omega
      have hinc₁_lt : ∀ y : Fin n₁, (π₁ y).val < n₁ - 1 → incEndLen π₁ y ≤ m := fun y hy ↦ by
        have := hinc₁_le y; have := (hbd₁' y).2; omega
      have hv₃_def :
          v₃ = if (π₂ ⟨n₁ + 1 - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩).val < n₁
            then Fin.last (n₁ + 1)
            else ⟨min (secondLargestLMaxOneIndexed π₂ - 1) (n₁ + 1), by omega⟩ := by
        change (if hn0 : n₁ + 1 = 0 then 0
          else if n₁ + 1 = 2 * a - 4 then ⟨min (2 * a - 5) (n₁ + 1), _⟩
          else if (π₂ ⟨n₁ + 1 - 1, _⟩).val < n₁ + 1 - 1 then Fin.last (n₁ + 1)
          else ⟨min (secondLargestLMaxOneIndexed π₂ - 1) (n₁ + 1), _⟩) = _
        rw [dite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      cases hpt3_eq.symm.trans hpt3
      by_cases hv₂_last : v₂ = Fin.last n₁
      · have hlast_val : (π₂ ⟨n₁, Nat.lt_succ_self n₁⟩).val = n₁ := by
          change (extendPerm π₁ v₂ (Fin.last n₁)).val = n₁; simp [hv₂_last]
        have hv₃_lt : v₃.val ≤ n₁ - 1 := by
          have hv₃_eq : v₃ = ⟨min (secondLargestLMaxOneIndexed π₂ - 1) (n₁ + 1), by omega⟩ := by
            rw [hv₃_def, ite_eq_right (by simpa using not_lt.mpr hlast_val.ge)]
          have hsec_le : secondLargestLMaxOneIndexed π₂ ≤ n₁ := Finset.sup_le fun x hx ↦ by
            obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hx
            have := (Finset.mem_filter.mp hidx).2; dsimp; omega
          rw [hv₃_eq]; dsimp; omega
        refine Fin.lastCases ?_ (fun x ↦ Fin.lastCases ?_ (fun y ↦ ?_) x) j
        · have hinc_l : incEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) ≤ m + 1 := by
            rw [incEndLen_extendPerm_last]
            have hsup : (Finset.univ.filter fun x : Fin (n₁ + 1) ↦ (π₂ x).val < v₃.val).sup
                (incEndLen π₂) ≤ m := Finset.sup_le fun x hx ↦ by
              refine Fin.lastCases (fun hl ↦ by simp [π₂, hv₂_last] at hl; omega) (fun y hy ↦ ?_)
                x (Finset.mem_filter.mp hx).2
              rw [incEndLen_extendPerm_castSucc]
              simp only [π₂, hv₂_last, extendPerm_castSucc, Fin.succAbove_last,
                Fin.val_castSucc] at hy
              exact hinc₁_lt y (by omega)
            omega
          have := hdec₃ (Fin.last (n₁ + 1)); exact ⟨by omega, fun _ ↦ by omega⟩
        · simp only [incEndLen_extendPerm_castSucc, decEndLen_extendPerm_castSucc]
          have hinc_p2 : incEndLen π₂ (Fin.last n₁) ≤ m + 2 := by
            rw [incEndLen_extendPerm_last]
            have := Finset.sup_le (s := Finset.univ.filter fun y : Fin n₁ ↦ (π₁ y).val < v₂.val)
              (f := incEndLen π₁) fun y _ ↦ hinc₁_le y
            omega
          have hdec_p2 : decEndLen π₂ (Fin.last n₁) = 1 :=
            (decEndLen_eq_one_iff_isLeftToRightMaxAt _ _).mpr
              ((isLeftToRightMaxAt_extendPerm_last π₁ v₂).mpr hv₂_last)
          refine ⟨by omega, fun _ ↦ ?_⟩
          simp only [extendPerm_castSucc]
          have hle_v : v₃ ≤ (π₂ (Fin.last n₁)).castSucc := by
            rw [Fin.le_def]; simp [π₂, hv₂_last]; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle_v]; simp [π₂, hv₂_last]
        · dsimp only [π₂]
          simp only [incEndLen_extendPerm_castSucc, decEndLen_extendPerm_castSucc]
          have := (hbd₁' y).1; have := hinc₁_le y; exact ⟨by omega, fun _ ↦ by omega⟩
      · have hv₂_lt : v₂.val < n₁ :=
          lt_of_le_of_ne (Nat.le_of_lt_succ v₂.isLt) fun h ↦ hv₂_last (Fin.ext h)
        have hlast_lt : (π₂ ⟨n₁, Nat.lt_succ_self n₁⟩).val < n₁ := by
          change (extendPerm π₁ v₂ (Fin.last n₁)).val < n₁; simp [hv₂_lt]
        have hv₃_eq : v₃ = Fin.last (n₁ + 1) := by
          rw [hv₃_def, ite_eq_left (by simpa using hlast_lt)]
        have hinc₂_le : ∀ x : Fin (n₁ + 1), incEndLen π₂ x ≤ m + 1 :=
          fun x ↦ Fin.lastCases (by
            rw [incEndLen_extendPerm_last]
            have := Finset.sup_le (s := Finset.univ.filter fun y : Fin n₁ ↦ (π₁ y).val < v₂.val)
              (f := incEndLen π₁) fun y hy ↦
                hinc₁_lt y (by have := (Finset.mem_filter.mp hy).2; omega)
            omega) (fun y ↦ by rw [incEndLen_extendPerm_castSucc]; exact hinc₁_le y) x
        refine Fin.lastCases ?_ (fun x ↦ ?_) j
        · have hinc_l : incEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) ≤ m + 2 := by
            rw [incEndLen_extendPerm_last]
            have := Finset.sup_le
              (s := Finset.univ.filter fun x : Fin (n₁ + 1) ↦ (π₂ x).val < v₃.val)
              (f := incEndLen π₂) fun x _ ↦ hinc₂_le x
            omega
          have hdec_l : decEndLen (extendPerm π₂ v₃) (Fin.last (n₁ + 1)) = 1 :=
            (decEndLen_eq_one_iff_isLeftToRightMaxAt _ _).mpr
              ((isLeftToRightMaxAt_extendPerm_last π₂ v₃).mpr hv₃_eq)
          exact ⟨by omega, fun _ ↦ by simp [hv₃_eq]⟩
        · simp only [incEndLen_extendPerm_castSucc, decEndLen_extendPerm_castSucc]
          have := hinc₂_le x; have := hdec₂ x; exact ⟨by omega, fun _ ↦ by omega⟩
  obtain ⟨hlt_end, hbd_end⟩ := hinv (a - 3) le_rfl
  rcases hpt_end : playTrace σ τ (2 * (a - 3) + 1) with ⟨n_e, π_e⟩
  have := hstep_even le_rfl hlt_end hpt_end (fun i ↦ (hbd_end hpt_end i).1)
  obtain ⟨r, hr⟩ := hTev; omega

/-- Against any opponent `τ`, `permStrategyB3 a` (`3 ≤ a`) finishes `(a, 3)` in `≤ 2 * a - 2` moves,
and there exists an opponent `τ` against which the game lasts `2 * a - 2` moves. -/
theorem gameEndTurn_permStrategyB3_le_and_attained {a : ℕ} (ha : 3 ≤ a) :
    (∀ τ : PermStrategy,
      gameEndTurn a 3 (by omega) (by omega) (permStrategyB3 a) τ ≤ 2 * a - 2) ∧
    (∃ τ : PermStrategy,
      gameEndTurn a 3 (by omega) (by omega) (permStrategyB3 a) τ = 2 * a - 2) := by
  classical
  have ha0 : 0 < a := by omega
  have hb0 : 0 < 3 := by omega
  have hwin := isWinningMisereStrategyP1_permStrategyB3 ha
  refine ⟨fun τ ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (isWinningMisereStrategyP1_iff_gameEndTurn ha0 hb0 _).mp hwin τ
    have := gameEndTurn_le ha0 hb0 (permStrategyB3 a) τ; omega
  · let τ_open : PermStrategy := fun n π ↦
      if h : ∃ v : Fin (n + 1), ¬ HasForbiddenMonotone a 3 (extendPerm π v) then h.choose else 0
    refine ⟨τ_open, gameEndTurn_permStrategyB3_eq_of_open_avoiding ha fun n π _ hav hne ↦ ?_⟩
    let p : AvoidsPerm a 3 := ⟨⟨n, π⟩, hav⟩
    set S := avoidsPermToBoard ha0 hb0 p
    obtain ⟨w, hw, _, hS_eq⟩ := eq_ofRowLengths a 2 S
    have hnot_full : ¬ (w 0 = a - 1 ∧ w 1 = a - 1) := fun ⟨h0, h1⟩ ↦ hne <| by
      have hfull : S = fullBoard a 3 := (hS_eq.trans (ofRowLengths_eq_iff.mpr
        (funext fun idx ↦ by fin_cases idx <;> dsimp <;> omega))).trans
        (ofRowLengths_const_eq_fullBoard a 2)
      exact congrArg Subtype.val hfull
    have hadj_b : ∃ T_b : BoardState a 3, (boardDigraph a 3).Adj S T_b := by
      rw [hS_eq]
      by_cases hw0 : w 0 = 0
      · have h01 := hw.2 (by decide : (0 : Fin 2) ≤ 1)
        have hemp : ofRowLengths a 2 w hw = emptyBoard a 3 :=
          (ofRowLengths_eq_iff.mpr (funext fun idx ↦ by fin_cases idx <;> dsimp <;> omega)).trans
            (ofRowLengths_zero_eq_empty a 2)
        have hpgrid : (1, 1) ∈ boardGrid a 3 :=
          mem_boardGrid.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
        exact ⟨elimCell _ (1, 1) hpgrid, (1, 1),
          by rw [hemp, coe_emptyBoard, isBoardLegalMove_empty]; exact ⟨hpgrid, rfl⟩, rfl⟩
      · have hw0_pos : 1 ≤ w ⟨0, by omega⟩ := by change 1 ≤ w 0; omega
        by_cases hw0_top : w 0 < a - 1
        · have hm := (isBoardLegalMove_ofRowLengths_iff (by omega : 0 < 2) w hw hw0_pos
            (w 0 + 1) 0).mpr ⟨by omega, by omega, Nat.lt_succ_self _, .inl ⟨rfl, hw0_pos⟩⟩
          exact ⟨elimCell _ _ hm.1, _, hm, rfl⟩
        · have hw0_eq : w 0 = a - 1 := by have := hw.1 0; omega
          have hw1_lt : w 1 < a - 1 := by have := hw.1 1; omega
          have hm := (isBoardLegalMove_ofRowLengths_iff (by omega : 0 < 2) w hw hw0_pos
            (a - 1) 1).mpr ⟨by omega, le_rfl, hw1_lt, .inr ⟨le_rfl, by change a - 1 ≤ w 0; omega⟩⟩
          exact ⟨elimCell _ _ hm.1, _, hm, rfl⟩
    obtain ⟨T_b, hST⟩ := hadj_b
    obtain ⟨q, hpq, _⟩ := (perm_board_bisimulation ha0 hb0 p).2 T_b hST
    obtain ⟨v, hv_eq⟩ := miserePermDigraph_adj_iff.mp hpq
    rcases q with ⟨⟨m, ω⟩, hq_forb⟩; dsimp only at hv_eq; cases hv_eq
    have hex : ∃ v : Fin (n + 1), ¬ HasForbiddenMonotone a 3 (extendPerm π v) := ⟨v, hq_forb⟩
    dsimp [τ_open]; rw [dite_eq_left hex]; exact hex.choose_spec

end MoveCountRange

end Papers.arxiv_2411_17875
