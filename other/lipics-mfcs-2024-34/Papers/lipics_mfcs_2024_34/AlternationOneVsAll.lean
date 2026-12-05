module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil Immerman,
   Phokion G. Kolaitis, Jonathan Lenchner, and Rik Sengupta, "On the Number of Quantifiers Needed
   to Define Boolean Functions", lipics-mfcs-2024-34, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.34. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2024_34.IntervalGames
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# One-vs-All Alternating Interval Multi-Structural Games

This module formalizes the general ordered-interval version of Theorem 13
(`interval_one_vs_all_alt`), used both for linear orders (`tauOrd`, Theorem 13) and binary strings
(`tauString`, Proposition 14 and Theorem 16).
-/

public section

open FirstOrder Language Structure

universe u v w

namespace Papers.lipics_mfcs_2024_34

/-- Predicate describing a one-vs-all interval instance of exact length `ℓ` on `𝒜` vs length `≠ ℓ`
on `ℬ` over `[lo, hi]`. -/
@[expose] def IsExactIntervalInstance {L : Language.{u, v}} (ltR : L.Relations 2) {k : ℕ}
    (ℓ : ℕ) (lo hi : L.Constants ⊕ Fin k)
    (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) : Prop :=
  (∀ A ∈ 𝒜, IsFinOrdBoard ltR A.Carrier) ∧
  (∀ B ∈ ℬ, IsFinOrdBoard ltR B.Carrier) ∧
  (∀ A ∈ 𝒜,
    boardPos ltR (A.eval lo) < boardPos ltR (A.eval hi) ∧
    boardPos ltR (A.eval hi) - boardPos ltR (A.eval lo) = ℓ) ∧
  (∀ B ∈ ℬ,
    boardPos ltR (B.eval lo) < boardPos ltR (B.eval hi) ∧
    boardPos ltR (B.eval hi) - boardPos ltR (B.eval lo) ≠ ℓ)

/-- **Interval Version of Theorem 13**: For any `ℓ ≥ 1`, Spoiler wins every exact-length-`ℓ` vs
`≠ ℓ` interval instance using `altPat (qStar ℓ + 2)`. -/
theorem interval_one_vs_all_alt {L : Language.{u, v}} (ltR : L.Relations 2)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {k : ℕ} {lo hi : L.Constants ⊕ Fin k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hinst : IsExactIntervalInstance ltR ℓ lo hi 𝒜 ℬ) :
    SpoilerWinsPattern (altPat (qStar ℓ + 2)) 𝒜 ℬ := by
  obtain ⟨h𝒜, hℬ, hAexact, hBne⟩ := hinst
  let m := qStar ℓ
  have hm : 1 ≤ m := qStar_pos hℓ
  have hmax : ℓ ≤ maxAlt m := le_maxAlt_qStar ℓ hℓ
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · -- `m` is even, so `m ≥ 2` and `altPat (m + 2) = .ex :: .all :: altPat m`
    have hm2 : 2 ≤ m := by rcases hm_even with ⟨t, ht⟩; omega
    have hpat1 : altPat (m + 2) = .ex :: altPat (m + 1) :=
      altPat_even_cons (by omega) (by rcases hm_even with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩)
    have hpat2 : altPat (m + 1) = .all :: altPat m :=
      altPat_odd_cons hm (by rcases hm_even with ⟨t, ht⟩; exact ⟨t, by omega⟩)
    rw [hpat1, hpat2]
    by_cases hℓ2 : ℓ ≤ 2
    · -- For `ℓ = 1` or `ℓ = 2`, play `lo` in Round 1 (`.ex`), then split `len < ℓ` vs `len > ℓ`
      let move1 : ∀ A ∈ 𝒜, A.Carrier := fun A _ => A.eval lo
      refine spoilerWinsPattern_ex_cons move1 ?_
      have hm_sub : (altPat 2).Sublist (altPat m) := altPat_sublist_of_le hm2
      refine SpoilerWinsPattern.of_sublist (List.Sublist.cons_cons .all hm_sub) ?_
      rw [altPat_two]
      let 𝒜' := stepSpoiler 𝒜 move1
      let ℬ' := stepDuplicator ℬ
      let lo' : L.Constants ⊕ Fin (k + 1) := liftIdx lo
      let hi' : L.Constants ⊕ Fin (k + 1) := liftIdx hi
      have h𝒜' : ∀ X ∈ 𝒜', IsFinOrdBoard ltR X.Carrier := by
        rintro _ ⟨A, hA, rfl⟩; exact h𝒜 A hA
      have hℬ' : ∀ Y ∈ ℬ', IsFinOrdBoard ltR Y.Carrier := by
        rintro _ ⟨B, hB, _, rfl⟩; exact hℬ B hB
      let ℬ_lt : Set (PebbledStructure L (k + 1)) :=
        { Y | Y ∈ ℬ' ∧ boardPos ltR (Y.eval hi') - boardPos ltR (Y.eval lo') < ℓ }
      let ℬ_gt : Set (PebbledStructure L (k + 1)) :=
        { Y | Y ∈ ℬ' ∧ ℓ < boardPos ltR (Y.eval hi') - boardPos ltR (Y.eval lo') }
      have hℬ_eq : ℬ' = ℬ_lt ∪ ℬ_gt := by
        ext Y; constructor
        · intro hY
          rcases hY with ⟨B, hB, _, hBeq⟩
          have hne := (hBne B hB).2
          have hdiff : boardPos ltR (Y.eval hi') - boardPos ltR (Y.eval lo') ≠ ℓ := by
            subst hBeq; simp only [lo', hi', boardPos_addPebble_eval]; exact hne
          rcases Nat.lt_or_gt_of_ne hdiff with h | h
          · exact Or.inl ⟨⟨B, hB, _, hBeq⟩, h⟩
          · exact Or.inr ⟨⟨B, hB, _, hBeq⟩, h⟩
        · rintro (⟨hY, _⟩ | ⟨hY, _⟩) <;> exact hY
      have hℬ_disj : Disjoint ℬ_lt ℬ_gt := by
        rw [Set.disjoint_left]; rintro Y ⟨_, h1⟩ ⟨_, h2⟩; omega
      classical
      let move2 : ∀ Y ∈ ℬ', Y.Carrier := fun Y hY =>
        if h : Y ∈ ℬ_lt then Y.eval lo'
        else
          have hBpos : boardPos ltR (Y.eval lo') < boardPos ltR (Y.eval hi') := by
            rcases hY with ⟨B, hB, _, rfl⟩
            simp only [lo', hi', boardPos_addPebble_eval]; exact (hBne B hB).1
          have hsz := boardPos_lt_size ltR (hℬ' Y hY) (Y.eval hi')
          boardAt ltR (hℬ' Y hY) (boardPos ltR (Y.eval lo') + 1) (by omega)
      refine spoilerWinsPattern_all_cons move2 ?_
      let ℬ₁' := stepSpoiler ℬ_lt (fun Y hY => move2 Y hY.1)
      let ℬ₂' := stepSpoiler ℬ_gt (fun Y hY => move2 Y hY.1)
      have hℬ'_eq : stepSpoiler ℬ' move2 = ℬ₁' ∪ ℬ₂' := by
        ext W; constructor
        · rintro ⟨Y, hY, rfl⟩
          rcases (hℬ_eq ▸ hY : Y ∈ ℬ_lt ∪ ℬ_gt) with h1 | h2
          · exact Or.inl ⟨Y, h1, rfl⟩
          · exact Or.inr ⟨Y, h2, rfl⟩
        · rintro (⟨Y, h1, rfl⟩ | ⟨Y, h2, rfl⟩) <;> exact ⟨Y, hℬ_eq ▸ (by tauto), rfl⟩
      rw [hℬ'_eq]
      let lo'' : L.Constants ⊕ Fin (k + 2) := liftIdx lo'
      let hi'' : L.Constants ⊕ Fin (k + 2) := liftIdx hi'
      let p'' : L.Constants ⊕ Fin (k + 2) := .inr (Fin.last (k + 1))
      have h𝒜''_ord : ∀ Z ∈ stepDuplicator 𝒜', IsFinOrdBoard ltR Z.Carrier := by
        rintro _ ⟨X, hX, _, rfl⟩; exact h𝒜' X hX
      let 𝒜₁ : Set (PebbledStructure L (k + 2)) :=
        { Z | Z ∈ stepDuplicator 𝒜' ∧ Z.eval p'' = Z.eval lo'' }
      let 𝒜₂ : Set (PebbledStructure L (k + 2)) :=
        { Z | Z ∈ stepDuplicator 𝒜' ∧
          boardPos ltR (Z.eval lo'') < boardPos ltR (Z.eval p'') ∧
          boardPos ltR (Z.eval p'') < boardPos ltR (Z.eval hi'') }
      have h𝒜_sub : 𝒜₁ ∪ 𝒜₂ ⊆ stepDuplicator 𝒜' := fun _ h => by rcases h with h | h <;> exact h.1
      rw [observation2_discard_left h𝒜_sub (fun Z hZ W hW hmatch => by
        have hZ' : Z ∈ stepDuplicator 𝒜' := hZ.1
        rcases hW with ⟨Y, h1, rfl⟩ | ⟨Y, h2, rfl⟩
        · have heq : (Y.addPebble (move2 Y h1.1)).eval p'' =
              (Y.addPebble (move2 Y h1.1)).eval lo'' := by
            simp only [p'', lo'', eval_addPebble_last, eval_addPebble_liftIdx, move2, h1,
              reduceDIte]
            rfl
          exact hZ.2 (Or.inl ⟨hZ', (hmatch.eq_iff p'' lo'').2 heq⟩)
        · have hnot : Y ∉ ℬ_lt := fun h => Set.disjoint_left.1 hℬ_disj h h2
          have hYgt : ℓ < boardPos ltR (Y.eval hi') - boardPos ltR (Y.eval lo') := h2.2
          have hlt1 : boardPos ltR (Z.eval lo'') < boardPos ltR (Z.eval p'') := by
            refine (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ') (hℬ' Y h2.1)
              lo'' p'').2 ?_
            simp only [lo'', p'', boardPos_addPebble_eval, boardPos_addPebble_last, move2, hnot,
              reduceDIte, boardPos_boardAt]
            omega
          have hlt2 : boardPos ltR (Z.eval p'') < boardPos ltR (Z.eval hi'') := by
            refine (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ') (hℬ' Y h2.1)
              p'' hi'').2 ?_
            simp only [hi'', p'', boardPos_addPebble_eval, boardPos_addPebble_last, move2, hnot,
              reduceDIte, boardPos_boardAt]
            omega
          exact hZ.2 (Or.inr ⟨hZ', hlt1, hlt2⟩))]
      have hA_disj : Disjoint 𝒜₁ 𝒜₂ := by
        rw [Set.disjoint_left]
        rintro Z ⟨_, heq⟩ ⟨_, hlt, _⟩
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      have hB_disj' : Disjoint ℬ₁' ℬ₂' := stepSpoiler_disjoint hℬ_disj _ _
      have h𝒜₁_ord : ∀ Z ∈ 𝒜₁, IsFinOrdBoard ltR Z.Carrier := fun Z hZ => h𝒜''_ord Z hZ.1
      have h𝒜₂_ord : ∀ Z ∈ 𝒜₂, IsFinOrdBoard ltR Z.Carrier := fun Z hZ => h𝒜''_ord Z hZ.1
      have hℬ₁_ord : ∀ W ∈ ℬ₁', IsFinOrdBoard ltR W.Carrier := by
        rintro _ ⟨Y, hY, rfl⟩; exact hℬ' Y hY.1
      have hℬ₂_ord : ∀ W ∈ ℬ₂', IsFinOrdBoard ltR W.Carrier := by
        rintro _ ⟨Y, hY, rfl⟩; exact hℬ' Y hY.1
      have hS₁ : SpoilerWinsPattern [.ex, .all] 𝒜₁ ℬ₁' := by
        rcases eq_or_lt_of_le hℓ with rfl | hℓeq
        · refine SpoilerWinsPattern.of_no_matching [.ex, .all] ?_
          rintro Z hZ W ⟨Y, h1, rfl⟩ hmatch
          have hA_lt : boardPos ltR (Z.eval lo'') < boardPos ltR (Z.eval hi'') := by
            obtain ⟨_, ⟨A, hA, rfl⟩, _, rfl⟩ := hZ.1
            simp only [lo'', hi'', lo', hi', boardPos_addPebble_eval]
            exact (hAexact A hA).1
          have hB_lt :=
            (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ.1) (hℬ' Y h1.1) lo'' hi'').1 hA_lt
          simp only [lo'', hi'', boardPos_addPebble_eval] at hB_lt
          have hY1 := h1.2
          omega
        · have hℓv : ℓ = 2 := by omega
          subst hℓv
          have hswap : SpoilerWinsPattern [.all] ℬ₁' 𝒜₁ := by
            refine (interval_forall_1 ltR (lo := lo'') (hi := hi'') ⟨hℬ₁_ord, h𝒜₁_ord, ?_, ?_⟩
              ).toWinsPattern ltR
            · rintro _ ⟨Y, h1, rfl⟩
              simp only [lo'', hi'', boardPos_addPebble_eval]
              obtain ⟨B, hB, _, hBeq⟩ := h1.1
              have hltB := (hBne B hB).1
              have h1' := h1.2
              subst hBeq
              simp only [lo', hi', boardPos_addPebble_eval] at hltB h1' ⊢
              omega
            · intro Z hZ
              obtain ⟨_, ⟨A, hA, rfl⟩, _, rfl⟩ := hZ.1
              simp only [lo'', hi'', lo', hi', boardPos_addPebble_eval]
              have hAe := (hAexact A hA).2
              omega
          exact hswap.swap.of_sublist
            (by rw [show flipPat [.all] = [.ex] by rfl]
                exact List.Sublist.cons_cons Quantifier.ex (List.nil_sublist _))
      have hS₂ : SpoilerWinsPattern [.ex, .all] 𝒜₂ ℬ₂' := by
        rcases eq_or_lt_of_le hℓ with rfl | hℓeq
        · have hforall : SpoilerWinsPattern [.all] 𝒜₂ ℬ₂' := by
            refine (interval_forall_1 ltR (lo := lo'') (hi := hi'') ⟨h𝒜₂_ord, hℬ₂_ord, ?_, ?_⟩
              ).toWinsPattern ltR
            · intro Z hZ
              obtain ⟨_, ⟨A, hA, rfl⟩, _, rfl⟩ := hZ.1
              simp only [lo'', hi'', lo', hi', boardPos_addPebble_eval]
              have hA1 := (hAexact A hA).1
              have hA2 := (hAexact A hA).2
              omega
            · rintro _ ⟨Y, h2, rfl⟩
              simp only [lo'', hi'', boardPos_addPebble_eval]
              have h2' := h2.2
              omega
          exact hforall.of_sublist (List.sublist_cons_self Quantifier.ex [.all])
        · have hℓv : ℓ = 2 := by omega
          subst hℓv
          have hforall : SpoilerWinsPattern [.all] 𝒜₂ ℬ₂' := by
            refine (interval_forall_1 ltR (lo := p'') (hi := hi'') ⟨h𝒜₂_ord, hℬ₂_ord, ?_, ?_⟩
              ).toWinsPattern ltR
            · intro Z hZ
              have hlt1 := hZ.2.1
              have hlt2 := hZ.2.2
              obtain ⟨_, ⟨A, hA, rfl⟩, _, rfl⟩ := hZ.1
              simp only [lo'', hi'', lo', hi', boardPos_addPebble_eval] at hlt1 hlt2 ⊢
              have hA2 := (hAexact A hA).2
              omega
            · rintro _ ⟨Y, h2, rfl⟩
              have hnot : Y ∉ ℬ_lt := fun h => Set.disjoint_left.1 hℬ_disj h h2
              have h2' := h2.2
              simp only [p'', hi'', boardPos_addPebble_last, boardPos_addPebble_eval, move2, hnot,
                reduceDIte, boardPos_boardAt]
              omega
          exact hforall.of_sublist (List.sublist_cons_self Quantifier.ex [.all])
      obtain ⟨S₁, hwin₁⟩ := hS₁
      obtain ⟨S₂, hwin₂⟩ := hS₂
      refine lemma5_parallel_play hA_disj hB_disj' S₁ S₂ hwin₁ hwin₂ ?_ ?_
      · intro W1 hW1 W2 hW2 hmatch
        have h1 := SpoilerStrategy.finalLeft_restrict_mem S₁ hW1
        have h2 := SpoilerStrategy.finalRight_restrict_mem S₂ hW2
        have hm := hmatch.restrict (castAddLen (k + 2) [.ex, .all])
        rcases h2 with ⟨Y, h2, hW2eq⟩
        have hnot : Y ∉ ℬ_lt := fun h => Set.disjoint_left.1 hℬ_disj h h2
        have hBpos : boardPos ltR (Y.eval lo') < boardPos ltR (move2 Y h2.1) := by
          have hYgt := h2.2
          simp only [move2, hnot, reduceDIte, boardPos_boardAt]
          omega
        have hAeq := (boardPos_eq_iff_of_match ltR hm (h𝒜''_ord _ h1.1)
          (by rw [hW2eq]; exact hℬ' Y h2.1) p'' lo'').1 (by rw [h1.2])
        rw [hW2eq] at hAeq
        simp only [p'', lo'', boardPos_addPebble_last, boardPos_addPebble_eval] at hAeq
        omega
      · intro W1 hW1 W2 hW2 hmatch
        have h1 := SpoilerStrategy.finalLeft_restrict_mem S₂ hW1
        have h2 := SpoilerStrategy.finalRight_restrict_mem S₁ hW2
        have hm := hmatch.restrict (castAddLen (k + 2) [.ex, .all])
        rcases h2 with ⟨Y, h1', hW2eq⟩
        have hBeq : (Y.addPebble (move2 Y h1'.1)).eval p'' =
            (Y.addPebble (move2 Y h1'.1)).eval lo'' := by
          simp only [p'', lo'', eval_addPebble_last, eval_addPebble_liftIdx, move2, h1', reduceDIte]
          rfl
        rw [← hW2eq] at hBeq
        have hAeq := (hm.eq_iff p'' lo'').2 hBeq
        have hAlt := h1.2.1
        rw [hAeq] at hAlt
        exact lt_irrefl _ hAlt
    · -- `ℓ ≥ 3` and `m` is even (`m ≥ 4` since `maxAlt 2 = 2 < ℓ`!)
      have hm4 : 4 ≤ m := by
        by_contra hlt4
        have hm2' : m = 2 := by rcases hm_even with ⟨t, ht⟩; omega
        rw [hm2', maxAlt_two] at hmax
        omega
      have hm_odd_prev : Odd (m - 1) := by
        rcases hm_even with ⟨t, ht⟩
        exact ⟨t - 1, by omega⟩
      have hpat3 : altPat (m - 1) = .all :: altPat (m - 2) := by
        have hm_odd_succ : Odd (m - 2 + 1) := by rwa [show m - 2 + 1 = m - 1 by omega]
        have h := altPat_odd_cons (n := m - 2) (by omega) hm_odd_succ
        rwa [show m - 2 + 1 = m - 1 by omega] at h
      have hmax_prev : 2 * maxAlt (m - 1) = maxAlt m := by
        have hm_even_succ : Even (m - 1 + 1) := by rwa [show m - 1 + 1 = m by omega]
        have h := maxAlt_even_succ (m := m - 1) (by omega) hm_even_succ
        rw [show m - 1 + 1 = m by omega] at h
        exact h.symm
      let b := (ℓ + 1) / 2
      let a := ℓ / 2
      have ha2 : 1 ≤ a := by omega
      have hb2 : 1 ≤ b := by omega
      have ha_le : a ≤ maxAlt (m - 1) := by omega
      have hb_le : b ≤ maxAlt (m - 1) := by omega
      have hsum : a + b = ℓ := by omega
      -- Round 1 (`∃`): play midpoint `lo + a` on `𝒜`
      let move1 : ∀ A ∈ 𝒜, A.Carrier := fun A hA =>
        have hlt := (hAexact A hA).1
        have heq := (hAexact A hA).2
        have hsz := boardPos_lt_size ltR (h𝒜 A hA) (A.eval hi)
        boardAt ltR (h𝒜 A hA) (boardPos ltR (A.eval lo) + a) (by omega)
      refine spoilerWinsPattern_ex_cons move1 ?_
      let 𝒜' := stepSpoiler 𝒜 move1
      let ℬ' := stepDuplicator ℬ
      let lo' : L.Constants ⊕ Fin (k + 1) := liftIdx lo
      let hi' : L.Constants ⊕ Fin (k + 1) := liftIdx hi
      let rIdx : L.Constants ⊕ Fin (k + 1) := .inr (Fin.last k)
      have h𝒜' : ∀ X ∈ 𝒜', IsFinOrdBoard ltR X.Carrier := by
        rintro _ ⟨A, hA, rfl⟩; exact h𝒜 A hA
      have hℬ' : ∀ Y ∈ ℬ', IsFinOrdBoard ltR Y.Carrier := by
        rintro _ ⟨B, hB, _, rfl⟩; exact hℬ B hB
      have hA'_pos : ∀ X ∈ 𝒜',
          boardPos ltR (X.eval lo') < boardPos ltR (X.eval rIdx) ∧
          boardPos ltR (X.eval rIdx) < boardPos ltR (X.eval hi') ∧
          boardPos ltR (X.eval rIdx) - boardPos ltR (X.eval lo') = a ∧
          boardPos ltR (X.eval hi') - boardPos ltR (X.eval rIdx) = b := by
        rintro _ ⟨A, hA, rfl⟩
        have hA1 := (hAexact A hA).1; have hA2 := (hAexact A hA).2
        simp only [lo', hi', rIdx, boardPos_addPebble_eval, boardPos_addPebble_last, move1,
          boardPos_boardAt]
        omega
      let ℬ_valid : Set (PebbledStructure L (k + 1)) :=
        { Y | Y ∈ ℬ' ∧
          boardPos ltR (Y.eval lo') < boardPos ltR (Y.eval rIdx) ∧
          boardPos ltR (Y.eval rIdx) < boardPos ltR (Y.eval hi') }
      have hℬ_sub : ℬ_valid ⊆ ℬ' := fun _ h => h.1
      rw [observation2_discard_right hℬ_sub (fun X hX Y hY hmatch => by
        have hXp := hA'_pos X hX
        have hY' := hY.1
        have h1 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜' X hX) (hℬ' Y hY') lo' rIdx).1 hXp.1
        have h2 := (boardPos_lt_iff_of_match ltR hmatch (h𝒜' X hX) (hℬ' Y hY') rIdx hi').1 hXp.2.1
        exact hY.2 ⟨hY', h1, h2⟩)]
      let dL (Y : PebbledStructure L (k + 1)) : ℕ :=
        boardPos ltR (Y.eval rIdx) - boardPos ltR (Y.eval lo')
      let dT (Y : PebbledStructure L (k + 1)) : ℕ :=
        boardPos ltR (Y.eval hi') - boardPos ltR (Y.eval lo')
      let partIdx (Y : PebbledStructure L (k + 1)) : Fin 4 :=
        if ℓ < dT Y then
          if a < dL Y then 0 else 1
        else
          if dL Y < a then 2 else 3
      let ℬ_p : Fin 4 → Set (PebbledStructure L (k + 1)) := fun i =>
        { Y | Y ∈ ℬ_valid ∧ partIdx Y = i }
      have hℬ_union : ℬ_valid = ⋃ i : Fin 4, ℬ_p i := by
        ext Y; constructor
        · intro hY; exact Set.mem_iUnion.2 ⟨partIdx Y, hY, rfl⟩
        · intro hmem; obtain ⟨_, hY, _⟩ := Set.mem_iUnion.1 hmem; exact hY
      have hℬ_pw : Pairwise (fun i j => Disjoint (ℬ_p i) (ℬ_p j)) := by
        intro i j hij
        rw [Set.disjoint_left]
        rintro Y ⟨_, hi⟩ ⟨_, hj⟩
        exact hij (hi.symm.trans hj)
      have hℬ_ord : ∀ i, ∀ Y ∈ ℬ_p i, IsFinOrdBoard ltR Y.Carrier := fun _ Y hY => hℬ' Y hY.1.1
      -- Build the 4 interval sub-strategies of length `m - 1` (head `.all`, tail `altPat (m - 2)`)
      have hW_gt_left : WinsIntervalStrict ltR .all (altPat (m - 2)) lo' rIdx 𝒜' (ℬ_p 0) := by
        have hinst0 : IsIntervalInstance ltR a lo' rIdx 𝒜' (ℬ_p 0) := by
          refine ⟨h𝒜', hℬ_ord 0,
            fun X hX => ⟨(hA'_pos X hX).1, (hA'_pos X hX).2.2.1.le⟩, fun Y hY => ?_⟩
          have hp := hY.2
          dsimp only [partIdx, dT, dL] at hp
          split_ifs at hp with hT hL
          · omega
          all_goals exact absurd hp (by decide)
        obtain ⟨q', tail', hpat', hwin'⟩ :=
          alt_interval_wins ltR (m - 1) (by omega) ha2 ha_le hinst0
        rw [hpat3] at hpat'; injection hpat' with hq htail; subst hq htail; exact hwin'
      have hW_gt_right : WinsIntervalStrict ltR .all (altPat (m - 2)) rIdx hi' 𝒜' (ℬ_p 1) := by
        have hinst1 : IsIntervalInstance ltR b rIdx hi' 𝒜' (ℬ_p 1) := by
          refine ⟨h𝒜', hℬ_ord 1,
            fun X hX => ⟨(hA'_pos X hX).2.1, (hA'_pos X hX).2.2.2.le⟩, fun Y hY => ?_⟩
          have hp := hY.2
          dsimp only [partIdx, dT, dL] at hp
          split_ifs at hp with hT hL
          · exact absurd hp (by decide)
          · have h1 := hY.1.2.1; have h2 := hY.1.2.2
            omega
          all_goals exact absurd hp (by decide)
        obtain ⟨q', tail', hpat', hwin'⟩ :=
          alt_interval_wins ltR (m - 1) (by omega) hb2 hb_le hinst1
        rw [hpat3] at hpat'; injection hpat' with hq htail; subst hq htail; exact hwin'
      have h_dT_ne : ∀ Y ∈ ℬ_valid, dT Y ≠ ℓ := by
        intro Y hY
        rcases hY.1 with ⟨B, hB, _, hBeq⟩
        have hne := (hBne B hB).2
        dsimp only [dT]; subst hBeq; simp only [lo', hi', boardPos_addPebble_eval]; exact hne
      have hW_lt_left : SpoilerWinsPattern (altPat m)
          { Z | Z ∈ stepDuplicator 𝒜' ∧ Z.eval (.inr (Fin.last (k + 1))) = Z.eval (liftIdx lo') }
          (stepSpoiler (ℬ_p 2) (fun Y _ => Y.eval lo')) := by
        by_cases ha_gt1 : 2 ≤ a
        · let 𝒜_2l : Set (PebbledStructure L (k + 2)) :=
            { Z | Z ∈ stepDuplicator 𝒜' ∧
              Z.eval (.inr (Fin.last (k + 1))) = Z.eval (liftIdx lo') }
          let ℬ_2r := stepSpoiler (ℬ_p 2) (fun Y _ => Y.eval lo')
          have h𝒜2_ord : ∀ Z ∈ 𝒜_2l, IsFinOrdBoard ltR Z.Carrier := by
            rintro Z ⟨⟨X, hX, _, rfl⟩, _⟩; exact h𝒜' X hX
          have hℬ2_ord : ∀ W ∈ ℬ_2r, IsFinOrdBoard ltR W.Carrier := by
            rintro _ ⟨Y, hY, rfl⟩; exact hℬ_ord 2 Y hY
          have hinst2 :
              IsIntervalInstance ltR (a - 1) (liftIdx lo') (liftIdx rIdx) ℬ_2r 𝒜_2l := by
            refine ⟨hℬ2_ord, h𝒜2_ord, ?_, ?_⟩
            · rintro _ ⟨Y, hY, rfl⟩
              simp only [boardPos_addPebble_eval]
              refine ⟨hY.1.2.1, ?_⟩
              have hp := hY.2; dsimp only [partIdx, dT, dL] at hp
              split_ifs at hp with hT hL
              · exact absurd hp (by decide)
              · exact absurd hp (by decide)
              · omega
              · exact absurd hp (by decide)
            · rintro Z hZ
              obtain ⟨X, hX, _, rfl⟩ := hZ.1
              simp only [boardPos_addPebble_eval]
              have hAp := hA'_pos X hX
              omega
          have hswap := (interval_smaller_vs_larger_alt ltR (m := m - 1) (by omega)
            (by omega) (by omega) hinst2).swap
          have hsub : (flipPat (altPat (m - 1))).Sublist (altPat m) := by
            have := flipPat_altPat_sublist_succ (m - 1)
            rwa [show m - 1 + 1 = m by omega] at this
          exact hswap.of_sublist hsub
        · refine SpoilerWinsPattern.of_no_matching (altPat m) ?_
          rintro _ _ _ ⟨Y, hY, rfl⟩ _
          have h1 := hY.1.2.1
          have hp := hY.2; dsimp only [partIdx, dT, dL] at hp
          split_ifs at hp with hT hL
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · omega
          · exact absurd hp (by decide)
      have hW_lt_right : SpoilerWinsPattern (altPat m)
          { Z | Z ∈ stepDuplicator 𝒜' ∧ Z.eval (.inr (Fin.last (k + 1))) = Z.eval (liftIdx hi') }
          (stepSpoiler (ℬ_p 3) (fun Y _ => Y.eval hi')) := by
        have hb_gt1 : 2 ≤ b := by omega
        let 𝒜_3l : Set (PebbledStructure L (k + 2)) :=
          { Z | Z ∈ stepDuplicator 𝒜' ∧ Z.eval (.inr (Fin.last (k + 1))) = Z.eval (liftIdx hi') }
        let ℬ_3r := stepSpoiler (ℬ_p 3) (fun Y _ => Y.eval hi')
        have h𝒜3_ord : ∀ Z ∈ 𝒜_3l, IsFinOrdBoard ltR Z.Carrier := by
          rintro Z ⟨⟨X, hX, _, rfl⟩, _⟩; exact h𝒜' X hX
        have hℬ3_ord : ∀ W ∈ ℬ_3r, IsFinOrdBoard ltR W.Carrier := by
          rintro _ ⟨Y, hY, rfl⟩; exact hℬ_ord 3 Y hY
        have hinst3 : IsIntervalInstance ltR (b - 1) (liftIdx rIdx) (liftIdx hi') ℬ_3r 𝒜_3l := by
          refine ⟨hℬ3_ord, h𝒜3_ord, ?_, ?_⟩
          · rintro _ ⟨Y, hY, rfl⟩
            simp only [boardPos_addPebble_eval]
            refine ⟨hY.1.2.2, ?_⟩
            have hp := hY.2; dsimp only [partIdx, dT, dL] at hp
            split_ifs at hp with hT hL1 hL2
            · exact absurd hp (by decide)
            · exact absurd hp (by decide)
            · exact absurd hp (by decide)
            · have h1 := hY.1.2.1; have h2 := hY.1.2.2
              have hne := h_dT_ne Y hY.1
              dsimp only [dT, dL] at hT hL2 hne
              omega
          · rintro Z hZ
            obtain ⟨X, hX, _, rfl⟩ := hZ.1
            simp only [boardPos_addPebble_eval]
            have hAp := hA'_pos X hX
            omega
        have hswap := (interval_smaller_vs_larger_alt ltR (m := m - 1) (by omega)
          (by omega) (by omega) hinst3).swap
        have hsub : (flipPat (altPat (m - 1))).Sublist (altPat m) := by
          have := flipPat_altPat_sublist_succ (m - 1)
          rwa [show m - 1 + 1 = m by omega] at this
        exact hswap.of_sublist hsub
      obtain ⟨m₀, hm₀_bd, hwin₀⟩ := hW_gt_left
      obtain ⟨m₁, hm₁_bd, hwin₁⟩ := hW_gt_right
      classical
      let move2 : ∀ Y ∈ ℬ_valid, Y.Carrier := fun Y hY =>
        match hp : partIdx Y with
        | 0 => m₀ Y ⟨hY, hp⟩
        | 1 => m₁ Y ⟨hY, hp⟩
        | 2 => Y.eval lo'
        | 3 => Y.eval hi'
      refine spoilerWinsPattern_all_cons move2 ?_
      let ℬ_fin : Fin 4 → Set (PebbledStructure L (k + 2)) :=
        fun i => stepSpoiler (ℬ_p i) (fun Y hY => move2 Y hY.1)
      have hℬ'_eq : stepSpoiler ℬ_valid move2 = ⋃ i : Fin 4, ℬ_fin i := by
        ext W; constructor
        · rintro ⟨Y, hY, rfl⟩
          exact Set.mem_iUnion.2 ⟨partIdx Y, Y, ⟨hY, rfl⟩, rfl⟩
        · intro hW
          obtain ⟨i, Y, hY, rfl⟩ := Set.mem_iUnion.1 hW
          exact ⟨Y, hY.1, rfl⟩
      have hℬ_fin_pw : Pairwise (fun i j => Disjoint (ℬ_fin i) (ℬ_fin j)) := fun i j hij =>
        stepSpoiler_disjoint (hℬ_pw hij) _ _
      rw [hℬ'_eq]
      let lo'' : L.Constants ⊕ Fin (k + 2) := liftIdx lo'
      let hi'' : L.Constants ⊕ Fin (k + 2) := liftIdx hi'
      let r'' : L.Constants ⊕ Fin (k + 2) := liftIdx rIdx
      let p'' : L.Constants ⊕ Fin (k + 2) := .inr (Fin.last (k + 1))
      have h𝒜''_ord : ∀ Z ∈ stepDuplicator 𝒜', IsFinOrdBoard ltR Z.Carrier := by
        rintro _ ⟨X, hX, _, rfl⟩; exact h𝒜' X hX
      let 𝒜_p : Fin 4 → Set (PebbledStructure L (k + 2)) := fun i =>
        { Z | Z ∈ stepDuplicator 𝒜' ∧
          (match i with
          | 0 => boardPos ltR (Z.eval lo'') < boardPos ltR (Z.eval p'') ∧
                 boardPos ltR (Z.eval p'') < boardPos ltR (Z.eval r'')
          | 1 => boardPos ltR (Z.eval r'') < boardPos ltR (Z.eval p'') ∧
                 boardPos ltR (Z.eval p'') < boardPos ltR (Z.eval hi'')
          | 2 => Z.eval p'' = Z.eval lo''
          | 3 => Z.eval p'' = Z.eval hi'') }
      have h𝒜_pw : Pairwise (fun i j => Disjoint (𝒜_p i) (𝒜_p j)) := by
        intro i j hij
        rw [Set.disjoint_left]
        rintro Z ⟨hZ1, hi⟩ ⟨hZ2, hj⟩
        have hlo_r : boardPos ltR (Z.eval lo'') < boardPos ltR (Z.eval r'') := by
          rcases hZ1 with ⟨X, hX, _, rfl⟩
          simp only [lo'', r'', boardPos_addPebble_eval]
          exact (hA'_pos X hX).1
        have hr_hi : boardPos ltR (Z.eval r'') < boardPos ltR (Z.eval hi'') := by
          rcases hZ1 with ⟨X, hX, _, rfl⟩
          simp only [r'', hi'', boardPos_addPebble_eval]
          exact (hA'_pos X hX).2.1
        fin_cases i <;> fin_cases j <;> simp_all
        all_goals omega
      have h𝒜_sub : (⋃ i : Fin 4, 𝒜_p i) ⊆ stepDuplicator 𝒜' := by
        intro Z hZ
        obtain ⟨i, hZi⟩ := Set.mem_iUnion.1 hZ
        exact hZi.1
      have hmove2_0 : ∀ (Y : PebbledStructure L (k + 1)) (hY : Y ∈ ℬ_p 0),
          move2 Y hY.1 = m₀ Y hY := by
        intro Y hY
        have hp : partIdx Y = 0 := hY.2
        dsimp only [move2]
        split
        next h0 => exact congrArg (fun p => m₀ Y ⟨hY.1, p⟩) (Subsingleton.elim h0 hp)
        all_goals exfalso; simp_all
      have hmove2_1 : ∀ (Y : PebbledStructure L (k + 1)) (hY : Y ∈ ℬ_p 1),
          move2 Y hY.1 = m₁ Y hY := by
        intro Y hY
        have hp : partIdx Y = 1 := hY.2
        dsimp only [move2]
        split
        · exfalso; simp_all
        · next h1 => exact congrArg (fun p => m₁ Y ⟨hY.1, p⟩) (Subsingleton.elim h1 hp)
        · exfalso; simp_all
        · exfalso; simp_all
      have hmove2_2 : ∀ (Y : PebbledStructure L (k + 1)) (hY : Y ∈ ℬ_p 2),
          move2 Y hY.1 = Y.eval lo' := by
        intro Y hY
        have hp : partIdx Y = 2 := hY.2
        dsimp only [move2]
        split <;> simp_all
      have hmove2_3 : ∀ (Y : PebbledStructure L (k + 1)) (hY : Y ∈ ℬ_p 3),
          move2 Y hY.1 = Y.eval hi' := by
        intro Y hY
        have hp : partIdx Y = 3 := hY.2
        dsimp only [move2]
        split <;> simp_all
      have hℬ_fin0 : ℬ_fin 0 = stepSpoiler (ℬ_p 0) m₀ := by
        ext W; simp only [ℬ_fin, mem_stepSpoiler]
        constructor <;> rintro ⟨Y, hY, rfl⟩
        · exact ⟨Y, hY, congrArg Y.addPebble (hmove2_0 Y hY)⟩
        · exact ⟨Y, hY, congrArg Y.addPebble (hmove2_0 Y hY).symm⟩
      have hℬ_fin1 : ℬ_fin 1 = stepSpoiler (ℬ_p 1) m₁ := by
        ext W; simp only [ℬ_fin, mem_stepSpoiler]
        constructor <;> rintro ⟨Y, hY, rfl⟩
        · exact ⟨Y, hY, congrArg Y.addPebble (hmove2_1 Y hY)⟩
        · exact ⟨Y, hY, congrArg Y.addPebble (hmove2_1 Y hY).symm⟩
      have hℬ_fin2 : ℬ_fin 2 = stepSpoiler (ℬ_p 2) (fun Y _ => Y.eval lo') := by
        ext W; simp only [ℬ_fin, mem_stepSpoiler]
        constructor <;> rintro ⟨Y, hY, rfl⟩
        · exact ⟨Y, hY, congrArg Y.addPebble (hmove2_2 Y hY)⟩
        · exact ⟨Y, hY, congrArg Y.addPebble (hmove2_2 Y hY).symm⟩
      have hℬ_fin3 : ℬ_fin 3 = stepSpoiler (ℬ_p 3) (fun Y _ => Y.eval hi') := by
        ext W; simp only [ℬ_fin, mem_stepSpoiler]
        constructor <;> rintro ⟨Y, hY, rfl⟩
        · exact ⟨Y, hY, congrArg Y.addPebble (hmove2_3 Y hY)⟩
        · exact ⟨Y, hY, congrArg Y.addPebble (hmove2_3 Y hY).symm⟩
      have hcond_B : ∀ i (W : PebbledStructure L (k + 2)), W ∈ ℬ_fin i →
          IsFinOrdBoard ltR W.Carrier ∧
          (match i with
          | 0 => boardPos ltR (W.eval lo'') < boardPos ltR (W.eval p'') ∧
                 boardPos ltR (W.eval p'') < boardPos ltR (W.eval r'')
          | 1 => boardPos ltR (W.eval r'') < boardPos ltR (W.eval p'') ∧
                 boardPos ltR (W.eval p'') < boardPos ltR (W.eval hi'')
          | 2 => W.eval p'' = W.eval lo''
          | 3 => W.eval p'' = W.eval hi'') := by
        intro i W hW
        fin_cases i <;> dsimp at hW ⊢
        · rw [hℬ_fin0] at hW; obtain ⟨Y, hY, rfl⟩ := hW
          refine ⟨hℬ_ord 0 Y hY, ?_⟩
          simp only [lo'', p'', r'', boardPos_addPebble_eval, boardPos_addPebble_last]
          exact hm₀_bd Y hY
        · rw [hℬ_fin1] at hW; obtain ⟨Y, hY, rfl⟩ := hW
          refine ⟨hℬ_ord 1 Y hY, ?_⟩
          simp only [hi'', p'', r'', boardPos_addPebble_eval, boardPos_addPebble_last]
          exact hm₁_bd Y hY
        · rw [hℬ_fin2] at hW; obtain ⟨Y, hY, rfl⟩ := hW
          refine ⟨hℬ_ord 2 Y hY, ?_⟩
          simp only [lo'', p'', eval_addPebble_liftIdx, eval_addPebble_last]; rfl
        · rw [hℬ_fin3] at hW; obtain ⟨Y, hY, rfl⟩ := hW
          refine ⟨hℬ_ord 3 Y hY, ?_⟩
          simp only [hi'', p'', eval_addPebble_liftIdx, eval_addPebble_last]; rfl
      rw [observation2_discard_left h𝒜_sub (fun Z hZ W hW hmatch => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hW
        obtain ⟨hWord, hcondW⟩ := hcond_B i W hi
        have hZ' := hZ.1
        refine hZ.2 (Set.mem_iUnion.2 ⟨i, hZ', ?_⟩)
        fin_cases i <;> dsimp at hcondW ⊢
        · exact ⟨(boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ') hWord lo'' p'').2 hcondW.1,
                 (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ') hWord p'' r'').2 hcondW.2⟩
        · exact ⟨(boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ') hWord r'' p'').2 hcondW.1,
                 (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord Z hZ') hWord p'' hi'').2 hcondW.2⟩
        · exact (hmatch.eq_iff p'' lo'').2 hcondW
        · exact (hmatch.eq_iff p'' hi'').2 hcondW)]
      have hm_sub : (altPat (m - 2)).Sublist (altPat m) := altPat_sublist_of_le (by omega)
      have hS_i : ∀ i : Fin 4, SpoilerWinsPattern (altPat m) (𝒜_p i) (ℬ_fin i) := by
        intro i
        fin_cases i <;> dsimp
        · rw [hℬ_fin0]
          have hA0 : 𝒜_p 0 ⊆ stepDuplicator 𝒜' := fun _ hZ => hZ.1
          exact (hwin₀.mono hA0 Set.Subset.rfl).of_sublist hm_sub
        · rw [hℬ_fin1]
          have hA1 : 𝒜_p 1 ⊆ stepDuplicator 𝒜' := fun _ hZ => hZ.1
          exact (hwin₁.mono hA1 Set.Subset.rfl).of_sublist hm_sub
        · rw [hℬ_fin2]
          exact hW_lt_left
        · rw [hℬ_fin3]
          exact hW_lt_right
      refine generalized_parallel_play_of_disjoint_classes h𝒜_pw hℬ_fin_pw
        (P_i := fun _ => altPat m) (fun _ => List.Sublist.refl _) hS_i ?_
      intro i j hij Z hZ W hW hmatch
      obtain ⟨hWord, hcondW⟩ := hcond_B j W hW
      have hmem_j : Z ∈ 𝒜_p j := by
        refine ⟨hZ.1, ?_⟩
        fin_cases j <;> dsimp at hcondW ⊢
        · exact ⟨(boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord _ hZ.1) hWord lo'' p'').2 hcondW.1,
                 (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord _ hZ.1) hWord p'' r'').2 hcondW.2⟩
        · exact ⟨(boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord _ hZ.1) hWord r'' p'').2 hcondW.1,
                 (boardPos_lt_iff_of_match ltR hmatch (h𝒜''_ord _ hZ.1) hWord p'' hi'').2 hcondW.2⟩
        · exact (hmatch.eq_iff p'' lo'').2 hcondW
        · exact (hmatch.eq_iff p'' hi'').2 hcondW
      exact Set.disjoint_left.1 (h𝒜_pw hij) hZ hmem_j
  · -- `m` is odd, so `altPat (m + 2) = .all :: altPat (m + 1)`
    have hpat1 : altPat (m + 2) = .all :: altPat (m + 1) :=
      altPat_odd_cons (by omega) (by rcases hm_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩)
    rw [hpat1]
    let ℬ_lt : Set (PebbledStructure L k) :=
      { B | B ∈ ℬ ∧ boardPos ltR (B.eval hi) - boardPos ltR (B.eval lo) < ℓ }
    let ℬ_gt : Set (PebbledStructure L k) :=
      { B | B ∈ ℬ ∧ ℓ < boardPos ltR (B.eval hi) - boardPos ltR (B.eval lo) }
    have hℬ_eq : ℬ = ℬ_lt ∪ ℬ_gt := by
      ext B; constructor
      · intro hB
        rcases Nat.lt_or_gt_of_ne (hBne B hB).2 with h | h
        · exact Or.inl ⟨hB, h⟩
        · exact Or.inr ⟨hB, h⟩
      · rintro (⟨hB, _⟩ | ⟨hB, _⟩) <;> exact hB
    have hℬ_disj : Disjoint ℬ_lt ℬ_gt := by
      rw [Set.disjoint_left]; rintro B ⟨_, h1⟩ ⟨_, h2⟩; omega
    classical
    let move1 : ∀ B ∈ ℬ, B.Carrier := fun B _ => if B ∈ ℬ_lt then B.eval lo else B.eval hi
    refine spoilerWinsPattern_all_cons move1 ?_
    let ℬ₁' := stepSpoiler ℬ_lt (fun B _ => B.eval lo)
    let ℬ₂' := stepSpoiler ℬ_gt (fun B _ => B.eval hi)
    have hℬ'_eq : stepSpoiler ℬ move1 = ℬ₁' ∪ ℬ₂' := by
      ext Y; constructor
      · rintro ⟨B, hB, rfl⟩
        rcases (hℬ_eq ▸ hB : B ∈ ℬ_lt ∪ ℬ_gt) with h1 | h2
        · exact Or.inl ⟨B, h1, by simp [move1, h1]⟩
        · have hnot : B ∉ ℬ_lt := fun h => Set.disjoint_left.1 hℬ_disj h h2
          exact Or.inr ⟨B, h2, by simp [move1, hnot]⟩
      · rintro (⟨B, h1, rfl⟩ | ⟨B, h2, rfl⟩)
        · exact ⟨B, hℬ_eq ▸ Or.inl h1, by simp [move1, h1]⟩
        · have hnot : B ∉ ℬ_lt := fun h => Set.disjoint_left.1 hℬ_disj h h2
          exact ⟨B, hℬ_eq ▸ Or.inr h2, by simp [move1, hnot]⟩
    rw [hℬ'_eq]
    let lo' : L.Constants ⊕ Fin (k + 1) := liftIdx lo
    let hi' : L.Constants ⊕ Fin (k + 1) := liftIdx hi
    let p' : L.Constants ⊕ Fin (k + 1) := .inr (Fin.last k)
    have h𝒜'_ord : ∀ X ∈ stepDuplicator 𝒜, IsFinOrdBoard ltR X.Carrier := by
      rintro _ ⟨A, hA, _, rfl⟩; exact h𝒜 A hA
    let 𝒜₁ : Set (PebbledStructure L (k + 1)) :=
      { X | X ∈ stepDuplicator 𝒜 ∧ X.eval p' = X.eval lo' }
    let 𝒜₂ : Set (PebbledStructure L (k + 1)) :=
      { X | X ∈ stepDuplicator 𝒜 ∧ X.eval p' = X.eval hi' }
    have h𝒜_sub : 𝒜₁ ∪ 𝒜₂ ⊆ stepDuplicator 𝒜 := fun _ h => by rcases h with h | h <;> exact h.1
    rw [observation2_discard_left h𝒜_sub (fun X hX Y hY hmatch => by
      have hX' := hX.1
      rcases hY with ⟨B, h1, rfl⟩ | ⟨B, h2, rfl⟩
      · have heq : (B.addPebble (B.eval lo)).eval p' = (B.addPebble (B.eval lo)).eval lo' := by
          simp only [p', lo', eval_addPebble_last, eval_addPebble_liftIdx]; rfl
        exact hX.2 (Or.inl ⟨hX', (hmatch.eq_iff p' lo').2 heq⟩)
      · have heq : (B.addPebble (B.eval hi)).eval p' = (B.addPebble (B.eval hi)).eval hi' := by
          simp only [p', hi', eval_addPebble_last, eval_addPebble_liftIdx]; rfl
        exact hX.2 (Or.inr ⟨hX', (hmatch.eq_iff p' hi').2 heq⟩))]
    have hA_disj : Disjoint 𝒜₁ 𝒜₂ := by
      rw [Set.disjoint_left]
      rintro X ⟨⟨A, hA, _, rfl⟩, h1⟩ ⟨_, h2⟩
      have heq := h1.symm.trans h2
      simp only [lo', hi', eval_addPebble_liftIdx] at heq
      have hlt := (hAexact A hA).1
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    have hB_disj' : Disjoint ℬ₁' ℬ₂' := stepSpoiler_disjoint hℬ_disj _ _
    have h𝒜₁_ord : ∀ X ∈ 𝒜₁, IsFinOrdBoard ltR X.Carrier := fun X hX => h𝒜'_ord X hX.1
    have h𝒜₂_ord : ∀ X ∈ 𝒜₂, IsFinOrdBoard ltR X.Carrier := fun X hX => h𝒜'_ord X hX.1
    have hℬ₁_ord : ∀ Y ∈ ℬ₁', IsFinOrdBoard ltR Y.Carrier := by
      rintro _ ⟨B, h1, rfl⟩; exact hℬ B h1.1
    have hℬ₂_ord : ∀ Y ∈ ℬ₂', IsFinOrdBoard ltR Y.Carrier := by
      rintro _ ⟨B, h2, rfl⟩; exact hℬ B h2.1
    have hS₁ : SpoilerWinsPattern (altPat (m + 1)) 𝒜₁ ℬ₁' := by
      rcases eq_or_lt_of_le hℓ with rfl | hℓ2
      · refine SpoilerWinsPattern.of_no_matching (altPat (m + 1)) ?_
        rintro X hX Y ⟨B, h1, rfl⟩ hmatch
        obtain ⟨⟨A, hA, c, rfl⟩, _⟩ := hX
        have hA_lt : boardPos ltR ((A.addPebble c).eval lo') <
            boardPos ltR ((A.addPebble c).eval hi') := by
          simp only [lo', hi', boardPos_addPebble_eval]; exact (hAexact A hA).1
        have hB_lt := (boardPos_lt_iff_of_match ltR hmatch (h𝒜 A hA) (hℬ B h1.1) lo' hi').1 hA_lt
        simp only [lo', hi', boardPos_addPebble_eval] at hB_lt
        have h1' := h1.2
        omega
      · have hinst1 : IsIntervalInstance ltR (ℓ - 1) lo' hi' ℬ₁' 𝒜₁ := by
          refine ⟨hℬ₁_ord, h𝒜₁_ord, ?_, ?_⟩
          · rintro _ ⟨B, h1, rfl⟩
            simp only [lo', hi', boardPos_addPebble_eval]
            have h1' := h1.2
            exact ⟨(hBne B h1.1).1, by omega⟩
          · intro X hX
            obtain ⟨A, hA, _, rfl⟩ := hX.1
            simp only [lo', hi', boardPos_addPebble_eval]
            have hA2 := (hAexact A hA).2
            omega
        have hswap := (interval_smaller_vs_larger_alt ltR (m := m) hm (by omega)
          (by omega) hinst1).swap
        exact hswap.of_sublist (flipPat_altPat_sublist_succ m)
    have hS₂ : SpoilerWinsPattern (altPat (m + 1)) 𝒜₂ ℬ₂' := by
      have hinst2 : IsIntervalInstance ltR ℓ lo' hi' 𝒜₂ ℬ₂' := by
        refine ⟨h𝒜₂_ord, hℬ₂_ord, ?_, ?_⟩
        · intro X hX
          obtain ⟨A, hA, _, rfl⟩ := hX.1
          simp only [lo', hi', boardPos_addPebble_eval]
          exact ⟨(hAexact A hA).1, (hAexact A hA).2.le⟩
        · rintro _ ⟨B, h2, rfl⟩
          simp only [lo', hi', boardPos_addPebble_eval]
          have h2' := h2.2
          omega
      exact (interval_smaller_vs_larger_alt ltR (m := m) hm hℓ hmax hinst2).of_sublist
        (altPat_sublist_of_le (Nat.le_succ m))
    obtain ⟨S₁, hwin₁⟩ := hS₁
    obtain ⟨S₂, hwin₂⟩ := hS₂
    refine lemma5_parallel_play hA_disj hB_disj' S₁ S₂ hwin₁ hwin₂ ?_ ?_
    · intro Z hZ W hW hmatch
      have hZ0 := SpoilerStrategy.finalLeft_restrict_mem S₁ hZ
      have hW0 := SpoilerStrategy.finalRight_restrict_mem S₂ hW
      have hm0 := hmatch.restrict (castAddLen (k + 1) (altPat (m + 1)))
      rcases hW0 with ⟨B, h2, hWeq⟩
      have heq_B : (B.addPebble (B.eval hi)).eval p' = (B.addPebble (B.eval hi)).eval hi' := by
        simp only [p', hi', eval_addPebble_last, eval_addPebble_liftIdx]; rfl
      rw [← hWeq] at heq_B
      have heq_hi := (hm0.eq_iff p' hi').2 heq_B
      have heq_lh := hZ0.2.symm.trans heq_hi
      obtain ⟨A, hA, _, hXeq⟩ := hZ0.1
      rw [hXeq] at heq_lh
      simp only [lo', hi', eval_addPebble_liftIdx] at heq_lh
      have hlt := (hAexact A hA).1
      rw [heq_lh] at hlt
      exact lt_irrefl _ hlt
    · intro Z hZ W hW hmatch
      have hZ0 := SpoilerStrategy.finalLeft_restrict_mem S₂ hZ
      have hW0 := SpoilerStrategy.finalRight_restrict_mem S₁ hW
      have hm0 := hmatch.restrict (castAddLen (k + 1) (altPat (m + 1)))
      rcases hW0 with ⟨B, h1, hWeq⟩
      have heq_B : (B.addPebble (B.eval lo)).eval p' = (B.addPebble (B.eval lo)).eval lo' := by
        simp only [p', lo', eval_addPebble_last, eval_addPebble_liftIdx]; rfl
      rw [← hWeq] at heq_B
      have heq_lo := (hm0.eq_iff p' lo').2 heq_B
      have heq_lh := hZ0.2.symm.trans heq_lo
      obtain ⟨A, hA, _, hXeq⟩ := hZ0.1
      rw [hXeq] at heq_lh
      simp only [lo', hi', eval_addPebble_liftIdx] at heq_lh
      have hlt := (hAexact A hA).1
      rw [← heq_lh] at hlt
      exact lt_irrefl _ hlt

end Papers.lipics_mfcs_2024_34
