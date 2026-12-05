module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsófia Dornai, Miklós Pintér, "TU-games
   with utilities: the prenucleolus and its characterization set", arXiv:2407.15372 (v1),
   https://arxiv.org/abs/2407.15372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15372.Huberman

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Utility Examples, Section 8 Game, and Characterization Sets

Formalization of Sections 3, 8, and 9 of Dornai and Pintér (`arXiv:2407.15372v1`):
- Section 3 (`main.tex:262–273`): `idUtility`, `percapitaUtility`, `shiftUtility`, `arctanUtility`.
- Section 8 (`main.tex:747–812`): 4-player game `sec8Game` (`Fin 4` indices `0, 1, 2, 3` for
  players `1, 2, 3, 4`) with `percapitaUtility`: `uCore`, lexicographic steps (`t₁, X₁, W₁` and
  `t₂, X₂, W₂`), `uPrenucleolus`, `essentialCoalitions`, `uEssentialCoalitions`, and restricted
  `uPrenucleolus` values.
- Section 9 (`main.tex:1245–1265`, `1292–1306`): characterization sets via `shiftUtility (-ε*)`
  and `percapitaUtility` (with erratum hypothesis `IsBalancedSystem (nontrivialCoalitions 𝒜)`).
  In `main.tex:763, 783, 808`, `W_2` denotes `lexiFixed ... 2 \ lexiFixed ... 1`, while
  `main.tex:507` defines `lexiFixed ... 2`; both are proved explicitly. All results use standard
  Lean axioms.
-/

public section

namespace Papers.arxiv_2407_15372

open scoped BigOperators

section Section3UtilityExamples

/-- For the identity utility function, the `u`-prenucleolus equals the classical prenucleolus. -/
theorem uPrenucleolus_idUtility {N : Type*} [Fintype N] [DecidableEq N]
    (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) :
    uPrenucleolus 𝒜 v idUtility = prenucleolus 𝒜 v := by
  rw [idUtility_def, prenucleolus_def]

/-- Explicit formula for the percapita `u`-excess of a coalition. -/
theorem uExcess_percapitaUtility {N : Type*} (v : Finset N → ℝ) (S : Finset N) (x : N → ℝ) :
    uExcess v percapitaUtility S x = excess v S x / (S.card : ℝ) := by
  rw [uExcess_apply, percapitaUtility_apply]

/-- Characterization of the percapita `u`-prenucleolus via percapita excess vectors. -/
theorem percapitaUtility_eq {N : Type*} [Fintype N] [DecidableEq N]
    (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) :
    uPrenucleolus 𝒜 v percapitaUtility =
      {x ∈ preimputations v | ∀ y ∈ preimputations v,
        lexLE (uExcessVec 𝒜 v percapitaUtility x) (uExcessVec 𝒜 v percapitaUtility y)} := by
  rw [uPrenucleolus_def]

/-- Shifting every nontrivial coalitional utility by `c` gives the classical prenucleolus of
the shifted game `v'(S) = v(S) + c` on `𝒜*` (`v'(N) = v(N)`). -/
theorem uPrenucleolus_shiftUtility_eq_shifted_game {N : Type*} [Fintype N] [DecidableEq N]
    (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (c : ℝ) :
    uPrenucleolus 𝒜 v (shiftUtility c) =
      prenucleolus 𝒜 (fun S ↦ if S ∈ nontrivialCoalitions 𝒜 then v S + c else v S) := by
  let v' : Finset N → ℝ := fun S ↦ if S ∈ nontrivialCoalitions 𝒜 then v S + c else v S
  have hpre : preimputations v' = preimputations v := by ext x; simp [mem_preimputations_iff, v']
  have hvec (x : N → ℝ) : uExcessVec 𝒜 v (shiftUtility c) x = uExcessVec 𝒜 v' (fun _ t ↦ t) x := by
    funext k; simp only [uExcessVec_def]; congr 1; ext S
    simp only [uExcess_apply, shiftUtility_apply, excess_apply, v', S.2, ↓reduceIte]; ring
  ext x; rw [mem_uPrenucleolus_iff, prenucleolus_def, mem_uPrenucleolus_iff, hpre]
  exact and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ by rw [hvec x, hvec y]

/-- For a constant shift utility, the `u`-prenucleolus coincides with the classical prenucleolus
of the original game. -/
theorem uPrenucleolus_shiftUtility_eq_prenucleolus {N : Type*} [Fintype N] [DecidableEq N]
    (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (c : ℝ) :
    uPrenucleolus 𝒜 v (shiftUtility c) = prenucleolus 𝒜 v :=
  uPrenucleolus_eq_prenucleolus_of_common_fn (shiftUtility_isUtilityFn 𝒜 c)
    fun _ _ _ _ ↦ funext fun _ ↦ by simp [shiftUtility_apply]

/-- When `𝒜*` is nonempty, the common range of `arctanUtility` is `(-π/2, π/2)`. -/
theorem utilityRange_arctanUtility {N : Type*} [Fintype N] [DecidableEq N]
    {𝒜 : Finset (Finset N)} (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) :
    utilityRange 𝒜 (arctanUtility (N := N)) = Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨S, hS⟩ := h𝒜ne; rw [utilityRange_eq_range (arctanUtility_isUtilityFn 𝒜) hS]
  ext y; simp only [Set.mem_range, arctanUtility_apply, Set.mem_Ioo]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Real.tan y, Real.arctan_tan h1 h2⟩⟩

/-- For `arctanUtility`, the `u`-core coincides with the classical core. -/
theorem uCore_arctanUtility {N : Type*} [Fintype N] [DecidableEq N]
    (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) :
    uCore 𝒜 v arctanUtility = uCore 𝒜 v idUtility :=
  uCore_eq_classical_of_map_zero (arctanUtility_isUtilityFn 𝒜)
    fun _ _ ↦ by simp [arctanUtility_apply, Real.arctan_zero]

/-- For `arctanUtility`, the `u`-prenucleolus coincides with the classical prenucleolus. -/
theorem uPrenucleolus_arctanUtility {N : Type*} [Fintype N] [DecidableEq N]
    (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) :
    uPrenucleolus 𝒜 v arctanUtility = prenucleolus 𝒜 v :=
  uPrenucleolus_eq_prenucleolus_of_common_fn (arctanUtility_isUtilityFn 𝒜)
    fun _ _ _ _ ↦ funext fun _ ↦ by simp [arctanUtility_apply]

end Section3UtilityExamples

section Section8Example

/-- The 4-player TU-game used to compare classical essential coalitions and `u`-essential
coalitions under the percapita utility function. -/
def sec8Game (S : Finset (Fin 4)) : ℝ :=
  if S = Finset.univ then 12 else if S = {0, 1, 2} then 9
  else if S = {0, 1} ∨ S = {2, 3} ∨ S = {1, 2, 3} then 6
  else if S = {0, 3} then 4 else if S = {3} then 3 else 0

theorem sec8Game_def : sec8Game = fun S : Finset (Fin 4) ↦
    if S = Finset.univ then 12 else if S = {0, 1, 2} then 9
    else if S = {0, 1} ∨ S = {2, 3} ∨ S = {1, 2, 3} then 6
    else if S = {0, 3} then 4 else if S = {3} then 3 else 0 := by rfl

@[simp]
theorem sec8Game_apply (S : Finset (Fin 4)) : sec8Game S =
    if S = Finset.univ then 12 else if S = {0, 1, 2} then 9
    else if S = {0, 1} ∨ S = {2, 3} ∨ S = {1, 2, 3} then 6
    else if S = {0, 3} then 4 else if S = {3} then 3 else 0 := by rfl

private def sec8Int (S : Finset (Fin 4)) : ℤ :=
  if S = Finset.univ then 12 else if S = {0, 1, 2} then 9
  else if S = {0, 1} ∨ S = {2, 3} ∨ S = {1, 2, 3} then 6
  else if S = {0, 3} then 4 else if S = {3} then 3 else 0

private def sec8NumA (S : Finset (Fin 4)) : ℤ :=
  sec8Int S - ((if (1 : Fin 4) ∈ S then 6 else 0) +
    (if (2 : Fin 4) ∈ S then 3 else 0) + (if (3 : Fin 4) ∈ S then 3 else 0))

private def sec8NumB (S : Finset (Fin 4)) : ℤ :=
  (if (1 : Fin 4) ∈ S then 1 else 0) - (if (0 : Fin 4) ∈ S then 1 else 0)

private lemma sec8Game_eq_int (S : Finset (Fin 4)) : sec8Game S = (sec8Int S : ℝ) := by
  rw [sec8Game_apply, sec8Int]; split_ifs <;> norm_num

private lemma sec8Game_eval (S : Finset (Fin 4)) {n : ℤ} (h : sec8Int S = n := by decide) :
    sec8Game S = (n : ℝ) := by rw [sec8Game_eq_int, h]

private lemma fin4_sum (S : Finset (Fin 4)) (x : Fin 4 → ℝ) :
    ∑ i ∈ S, x i = (if (0 : Fin 4) ∈ S then x 0 else 0) + (if (1 : Fin 4) ∈ S then x 1 else 0) +
      (if (2 : Fin 4) ∈ S then x 2 else 0) + (if (3 : Fin 4) ∈ S then x 3 else 0) := by
  conv_lhs => rw [← Finset.univ_inter S, ← Finset.sum_ite_mem Finset.univ S, Fin.sum_univ_four]

/-- `sec8Game` is a TU-game (`sec8Game ∅ = 0`). -/
theorem sec8Game_isTUGame : IsTUGame sec8Game := by
  rw [isTUGame_iff, sec8Game_eval ∅ (n := 0)]; norm_num

private lemma sec8_uExcess_at (S : Finset (Fin 4)) (t : ℝ) :
    uExcess sec8Game percapitaUtility S ![t, 6 - t, 3, 3] =
      ((sec8NumA S : ℝ) + (sec8NumB S : ℝ) * t) / (S.card : ℝ) := by
  rw [uExcess_percapitaUtility, excess_apply, coalitionSum_apply, sec8Game_eq_int, fin4_sum]
  simp only [sec8NumA, sec8NumB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; split_ifs <;> ring

private lemma sec8_uExcess_eval (S : Finset (Fin 4)) (t : ℝ) {a b c : ℤ}
    (ha : sec8NumA S = a := by decide) (hb : sec8NumB S = b := by decide)
    (hc : (S.card : ℤ) = c := by decide) :
    uExcess sec8Game percapitaUtility S ![t, 6 - t, 3, 3] = ((a : ℝ) + (b : ℝ) * t) / (c : ℝ) := by
  rw [sec8_uExcess_at, ha, hb, show (S.card : ℝ) = (c : ℝ) by exact_mod_cast hc]

private lemma sec8_uExcess_at_le_zero {S : Finset (Fin 4)} {t : ℝ}
    (ht1 : 1 ≤ t) (ht6 : t ≤ 6) (hS : S ≠ ∅ ∧ S ≠ Finset.univ) :
    uExcess sec8Game percapitaUtility S ![t, 6 - t, 3, 3] ≤ 0 := by
  obtain ⟨h1, h6⟩ := (by decide : ∀ T : Finset (Fin 4), T ≠ ∅ → T ≠ Finset.univ →
    sec8NumA T + sec8NumB T * 1 ≤ 0 ∧ sec8NumA T + sec8NumB T * 6 ≤ 0) S hS.1 hS.2
  have h1' : (sec8NumA S : ℝ) + (sec8NumB S : ℝ) * 1 ≤ 0 := by exact_mod_cast h1
  have h6' : (sec8NumA S : ℝ) + (sec8NumB S : ℝ) * 6 ≤ 0 := by exact_mod_cast h6
  rw [sec8_uExcess_at]; refine div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
  by_cases hB : 0 ≤ (sec8NumB S : ℝ) <;> nlinarith

private lemma nontrivialCoalitions_univ_fin4 :
    nontrivialCoalitions (Finset.univ : Finset (Finset (Fin 4))) =
      {{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
        {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by rw [nontrivialCoalitions_def]; decide

private lemma lexiStep_eq_of_isOptimal {N : Type*} [Fintype N] [DecidableEq N]
    {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    {k : ℕ} {x₀ : N → ℝ} {t₀ : ℝ} (hrem : (lexiRem 𝒜 v u k).Nonempty)
    (hopt : IsOptimalMinMaxUExcess (lexiRem 𝒜 v u k) v u (lexiSet 𝒜 v u k) x₀ t₀) :
    lexiOptVal 𝒜 v u (k + 1) = t₀ ∧
      lexiSet 𝒜 v u (k + 1) =
        {x ∈ lexiSet 𝒜 v u k | ∀ S ∈ lexiRem 𝒜 v u k, uExcess v u S x ≤ t₀} ∧
      lexiFixed 𝒜 v u (k + 1) = fixedCoalitionsAt 𝒜 v u (lexiSet 𝒜 v u (k + 1)) := by
  obtain ⟨hset, hval, hfix⟩ :=
    lexiSet_succ_eq_of_hasMinMax hrem (hasMinMaxUExcess_iff.mpr ⟨x₀, t₀, hopt⟩)
  have ht : lexiOptVal 𝒜 v u (k + 1) = t₀ := by rw [hval, minMaxUExcessVal_eq_of_isOptimal hopt]
  rw [ht] at hset; exact ⟨ht, hset, hfix⟩

private lemma uPrenucleolus_eq_singleton_of_lexiSet_two {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜))
    (hrem1 : (lexiRem 𝒜 v u 1).Nonempty) {x₀ : N → ℝ} (hX2 : lexiSet 𝒜 v u 2 = {x₀}) :
    lexiFixed 𝒜 v u 2 = nontrivialCoalitions 𝒜 ∧
      lexiRem 𝒜 v u 2 = ∅ ∧ uPrenucleolus 𝒜 v u = {x₀} := by
  have hfix_nt : lexiFixed 𝒜 v u 2 = nontrivialCoalitions 𝒜 := by
    rw [(lexiSet_succ_eq_of_hasMinMax hrem1
      (hasMinMaxUExcess_lexiStep hu hbal 1 hrem1)).2.2, hX2]; ext S
    simp only [mem_fixedCoalitionsAt_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact fun _ ↦ ⟨uExcess v u S x₀, fun x hx ↦ hx ▸ rfl⟩
  have hrem2 : lexiRem 𝒜 v u 2 = ∅ := by
    rw [lexiRem_def, lexiCumFixed_succ_eq_union, hfix_nt,
      Finset.union_eq_right.mpr (lexiCumFixed_subset 𝒜 v u 1), Finset.sdiff_self]
  exact ⟨hfix_nt, hrem2, by rw [uPrenucleolus_eq_lexiSet_of_stabilizes hu hbal hrem2, hX2]⟩

private lemma sec8_sum_eval (x : Fin 4 → ℝ) :
    coalitionSum x Finset.univ = x 0 + x 1 + x 2 + x 3 := by
  simp only [coalitionSum_apply, Fin.sum_univ_four]

/-- The percapita `u`-core of `sec8Game` coincides with its classical core. -/
theorem uCore_sec8Game_eq_classical :
    uCore Finset.univ sec8Game percapitaUtility = uCore Finset.univ sec8Game idUtility :=
  uCore_eq_classical_of_map_zero (percapitaUtility_isUtilityFn _)
    fun _ _ ↦ by simp [percapitaUtility_apply]

private lemma sec8_sublevel_zero_eq_uCore {𝒜 : Finset (Finset (Fin 4))}
    (hsub : ({ {1}, {3}, {0, 1}, {2, 3}, {0, 3}, {0, 1, 2} } : Finset (Finset (Fin 4))) ⊆
      nontrivialCoalitions 𝒜) :
    {x ∈ preimputations sec8Game |
        ∀ S ∈ nontrivialCoalitions 𝒜, uExcess sec8Game percapitaUtility S x ≤ 0} =
      {x : Fin 4 → ℝ | ∃ t : ℝ, 1 ≤ t ∧ t ≤ 6 ∧ x = ![t, 6 - t, 3, 3]} := by
  ext x; simp only [Set.mem_ofPred_eq, mem_preimputations_iff, sec8_sum_eval,
    sec8Game_eval Finset.univ (n := 12)]
  constructor
  · rintro ⟨hxN, hxle⟩
    have hc (S : Finset (Fin 4)) (hS : S ∈ nontrivialCoalitions 𝒜) {n : ℤ}
        (hn : sec8Int S = n := by decide) : (n : ℝ) ≤ ∑ i ∈ S, x i := by
      have h := hxle S hS
      rw [uExcess_percapitaUtility, excess_apply, coalitionSum_apply, div_nonpos_iff] at h
      have hcpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp hS).2.1).card_pos
      have hle : sec8Game S ≤ ∑ i ∈ S, x i := by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      rwa [sec8Game_eq_int, hn] at hle
    have c1 := hc {1} (hsub (by simp)) (n := 0); have c3 := hc {3} (hsub (by simp)) (n := 3)
    have c01 := hc {0, 1} (hsub (by simp)) (n := 6)
    have c23 := hc {2, 3} (hsub (by simp)) (n := 6)
    have c03 := hc {0, 3} (hsub (by simp)) (n := 4)
    have c012 := hc {0, 1, 2} (hsub (by simp)) (n := 9)
    simp only [fin4_sum] at c1 c3 c01 c23 c03 c012
    norm_num at hxN c1 c3 c01 c23 c03 c012; refine ⟨x 0, by linarith, by linarith, ?_⟩
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨t, ht1, ht6, rfl⟩
    exact ⟨by simp; ring, fun S hS ↦
      sec8_uExcess_at_le_zero ht1 ht6 (mem_nontrivialCoalitions_iff.mp hS).2⟩

/-- Explicit characterization of the percapita `u`-core of `sec8Game`:
`uCore = { ![t, 6 - t, 3, 3] | 1 ≤ t ≤ 6 }`. -/
theorem mem_uCore_sec8Game_iff {x : Fin 4 → ℝ} :
    x ∈ uCore Finset.univ sec8Game percapitaUtility ↔
      ∃ t : ℝ, 1 ≤ t ∧ t ≤ 6 ∧ x = ![t, 6 - t, 3, 3] := by
  have hsub := sec8_sublevel_zero_eq_uCore (by rw [nontrivialCoalitions_univ_fin4]; decide)
  rw [uCore_def]; exact Set.ext_iff.mp hsub x

private lemma sec8_t_mem_uCore {t : ℝ} (ht1 : 1 ≤ t := by norm_num) (ht6 : t ≤ 6 := by norm_num) :
    ![t, 6 - t, 3, 3] ∈ uCore Finset.univ sec8Game percapitaUtility :=
  mem_uCore_sec8Game_iff.mpr ⟨t, ht1, ht6, rfl⟩

/-- `sec8Game` is `percapitaUtility`-balanced. -/
theorem isUBalanced_sec8Game_percapita :
    IsUBalanced Finset.univ sec8Game percapitaUtility :=
  (uCore_nonempty_iff_isUBalanced (percapitaUtility_isUtilityFn _)).mp
    ⟨_, sec8_t_mem_uCore (t := 3)⟩

private lemma sec8Game_lexiStep1_of {𝒜 : Finset (Finset (Fin 4))}
    (hsub : ({ {1}, {3}, {0, 1}, {2, 3}, {0, 3}, {0, 1, 2} } : Finset (Finset (Fin 4))) ⊆
      nontrivialCoalitions 𝒜) :
    lexiOptVal 𝒜 sec8Game percapitaUtility 1 = 0 ∧
      lexiSet 𝒜 sec8Game percapitaUtility 1 = uCore Finset.univ sec8Game percapitaUtility ∧
      lexiFixed 𝒜 sec8Game percapitaUtility 1 = (nontrivialCoalitions 𝒜).filter
        (fun S ↦ S ∈ ({{2}, {3}, {0, 1}, {2, 3}, {0, 1, 2}, {0, 1, 3}} :
          Finset (Finset (Fin 4)))) := by
  have hrem0 : (lexiRem 𝒜 sec8Game percapitaUtility 0).Nonempty :=
    ⟨{1}, lexiRem_zero 𝒜 sec8Game percapitaUtility ▸ hsub (by simp)⟩
  have hsub0 := sec8_sublevel_zero_eq_uCore hsub
  have h3mem : (![3, 3, 3, 3] : Fin 4 → ℝ) ∈ {x ∈ preimputations sec8Game |
      ∀ S ∈ nontrivialCoalitions 𝒜, uExcess sec8Game percapitaUtility S x ≤ 0} := by
    rw [hsub0]; exact ⟨3, by norm_num, by norm_num, by ext i; fin_cases i <;> norm_num⟩
  have hopt1 : IsOptimalMinMaxUExcess (lexiRem 𝒜 sec8Game percapitaUtility 0)
      sec8Game percapitaUtility (lexiSet 𝒜 sec8Game percapitaUtility 0) ![3, 3, 3, 3] 0 := by
    rw [lexiSet_zero, isOptimalMinMaxUExcess_iff,
      nontrivialCoalitions_eq_self (lexiRem_subset _ _ _ 0), lexiRem_zero]
    refine ⟨h3mem.1, h3mem.2, fun x hx t ht ↦ ?_⟩
    have ht01 := ht {0, 1} (hsub (by simp)); have ht23 := ht {2, 3} (hsub (by simp))
    simp only [uExcess_percapitaUtility, excess_apply, coalitionSum_apply, fin4_sum] at ht01 ht23
    rw [sec8Game_eval {0, 1} (n := 6), show ({0, 1} : Finset (Fin 4)).card = 2 by decide] at ht01
    rw [sec8Game_eval {2, 3} (n := 6), show ({2, 3} : Finset (Fin 4)).card = 2 by decide] at ht23
    rw [mem_preimputations_iff, sec8_sum_eval, sec8Game_eval Finset.univ (n := 12)] at hx
    norm_num at ht01 ht23 hx; linarith
  obtain ⟨ht1, hX1, hW1⟩ := lexiStep_eq_of_isOptimal hrem0 hopt1
  have hX1_eq : lexiSet 𝒜 sec8Game percapitaUtility 1 =
      uCore Finset.univ sec8Game percapitaUtility := by
    rw [hX1, lexiSet_zero, lexiRem_zero, hsub0]; ext x; exact mem_uCore_sec8Game_iff.symm
  have hW1_eq : lexiFixed 𝒜 sec8Game percapitaUtility 1 = (nontrivialCoalitions 𝒜).filter
      (fun S ↦ S ∈ ({{2}, {3}, {0, 1}, {2, 3}, {0, 1, 2}, {0, 1, 3}} :
        Finset (Finset (Fin 4)))) := by
    rw [hW1, hX1_eq]; ext S; rw [mem_fixedCoalitionsAt_iff, Finset.mem_filter]; constructor
    · rintro ⟨hSA, c, hc⟩
      have heq := (hc _ (sec8_t_mem_uCore (t := 1))).trans (hc _ (sec8_t_mem_uCore (t := 6))).symm
      rw [sec8_uExcess_at, sec8_uExcess_at] at heq
      have hSne := (mem_nontrivialCoalitions_iff.mp hSA).2
      have hc_pos : (0 : ℝ) < (S.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne.1).card_pos
      have hB : sec8NumB S = 0 := by
        exact_mod_cast (by linarith [(div_left_inj₀ hc_pos.ne').mp heq] : (sec8NumB S : ℝ) = 0)
      exact ⟨hSA, (by decide : ∀ T : Finset (Fin 4), T ≠ ∅ → T ≠ Finset.univ → sec8NumB T = 0 →
        T ∈ ({{2}, {3}, {0, 1}, {2, 3}, {0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))))
        S hSne.1 hSne.2 hB⟩
    · rintro ⟨hSA, hS⟩
      have hZ : sec8NumB S = 0 := (by decide : ∀ T ∈ ({{2}, {3}, {0, 1}, {2, 3}, {0, 1, 2},
        {0, 1, 3}} : Finset (Finset (Fin 4))), sec8NumB T = 0) S hS
      refine ⟨hSA, (sec8NumA S : ℝ) / (S.card : ℝ), fun x hx ↦ ?_⟩
      obtain ⟨t, _, _, rfl⟩ := mem_uCore_sec8Game_iff.mp hx; rw [sec8_uExcess_at, hZ]; simp
  exact ⟨ht1, hX1_eq, hW1_eq⟩

private lemma sec8_lexiStep2_of {𝒜 : Finset (Finset (Fin 4))}
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜))
    (hX1 : lexiSet 𝒜 sec8Game percapitaUtility 1 = uCore Finset.univ sec8Game percapitaUtility)
    {R : Finset (Finset (Fin 4))} (hrem1_eq : lexiRem 𝒜 sec8Game percapitaUtility 1 = R)
    (hRne : R.Nonempty) {tStar opt : ℝ} (ht1 : 1 ≤ tStar) (ht6 : tStar ≤ 6)
    (hle : ∀ S ∈ R, uExcess sec8Game percapitaUtility S ![tStar, 6 - tStar, 3, 3] ≤ opt)
    (h2pt : ∀ t s : ℝ, (∀ S ∈ R, uExcess sec8Game percapitaUtility S ![t, 6 - t, 3, 3] ≤ s) →
      opt ≤ s ∧ (s = opt → t = tStar)) :
    lexiOptVal 𝒜 sec8Game percapitaUtility 2 = opt ∧
      lexiSet 𝒜 sec8Game percapitaUtility 2 = {![tStar, 6 - tStar, 3, 3]} ∧
      lexiFixed 𝒜 sec8Game percapitaUtility 2 = nontrivialCoalitions 𝒜 ∧
      lexiRem 𝒜 sec8Game percapitaUtility 2 = ∅ ∧
      uPrenucleolus 𝒜 sec8Game percapitaUtility = {![tStar, 6 - tStar, 3, 3]} := by
  have hrem1 : (lexiRem 𝒜 sec8Game percapitaUtility 1).Nonempty := hrem1_eq ▸ hRne
  have hxStar := sec8_t_mem_uCore ht1 ht6
  have hopt2 : IsOptimalMinMaxUExcess (lexiRem 𝒜 sec8Game percapitaUtility 1) sec8Game
      percapitaUtility (lexiSet 𝒜 sec8Game percapitaUtility 1) ![tStar, 6 - tStar, 3, 3] opt := by
    rw [hX1, isOptimalMinMaxUExcess_iff, nontrivialCoalitions_eq_self (lexiRem_subset _ _ _ 1),
      hrem1_eq]
    refine ⟨hxStar, hle, fun x hx s hs ↦ ?_⟩
    obtain ⟨t, _, _, rfl⟩ := mem_uCore_sec8Game_iff.mp hx; exact (h2pt t s hs).1
  obtain ⟨ht2, hX2, _⟩ := lexiStep_eq_of_isOptimal hrem1 hopt2
  have hX2_eq : lexiSet 𝒜 sec8Game percapitaUtility 2 = {![tStar, 6 - tStar, 3, 3]} := by
    rw [hX2, hX1]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hxle⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨hxStar, fun S hS ↦ hle S (hrem1_eq ▸ hS)⟩⟩
    obtain ⟨t, _, _, rfl⟩ := mem_uCore_sec8Game_iff.mp hx
    rw [(h2pt t opt fun S hS ↦ hxle S (hrem1_eq ▸ hS)).2 rfl]
  exact ⟨ht2, hX2_eq, uPrenucleolus_eq_singleton_of_lexiSet_two
    (percapitaUtility_isUtilityFn _) hbal hrem1 hX2_eq⟩

private lemma sec8Game_lexiStep2_of_rem1 {𝒜 : Finset (Finset (Fin 4))}
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜))
    (hX1 : lexiSet 𝒜 sec8Game percapitaUtility 1 = uCore Finset.univ sec8Game percapitaUtility)
    (hrem1_eq : lexiRem 𝒜 sec8Game percapitaUtility 1 =
      {{0}, {1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {0, 2, 3}, {1, 2, 3}}) :
    lexiOptVal 𝒜 sec8Game percapitaUtility 2 = -1 ∧
      lexiSet 𝒜 sec8Game percapitaUtility 2 = {![3, 3, 3, 3]} ∧
      lexiFixed 𝒜 sec8Game percapitaUtility 2 = nontrivialCoalitions 𝒜 ∧
      lexiRem 𝒜 sec8Game percapitaUtility 2 = ∅ ∧
      uPrenucleolus 𝒜 sec8Game percapitaUtility = {![3, 3, 3, 3]} := by
  have h3_eq : (![3, 3, 3, 3] : Fin 4 → ℝ) = ![3, 6 - 3, 3, 3] := by ext i; fin_cases i <;> norm_num
  have hle : ∀ S ∈ ({{0}, {1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {0, 2, 3}, {1, 2, 3}} :
      Finset (Finset (Fin 4))), uExcess sec8Game percapitaUtility S ![3, 6 - 3, 3, 3] ≤ -1 := by
    intro S hS
    obtain ⟨hSne, hq⟩ := (by decide : ∀ T ∈ ({{0}, {1}, {0, 2}, {0, 3}, {1, 2}, {1, 3},
      {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))),
      T.Nonempty ∧ sec8NumA T + sec8NumB T * 3 ≤ -(T.card : ℤ)) S hS
    have hq' : (sec8NumA S : ℝ) + (sec8NumB S : ℝ) * 3 ≤ -(S.card : ℝ) := by exact_mod_cast hq
    rw [sec8_uExcess_at, div_le_iff₀ (Nat.cast_pos.mpr hSne.card_pos)]; linarith
  rw [h3_eq]
  refine sec8_lexiStep2_of hbal hX1 hrem1_eq ⟨{0}, by simp⟩ (tStar := 3) (opt := -1)
    (by norm_num) (by norm_num) hle fun t s hs ↦ ?_
  have h03 := hs {0, 3} (by simp); have h123 := hs {1, 2, 3} (by simp)
  rw [sec8_uExcess_eval {0, 3} t (a := 1) (b := -1) (c := 2)] at h03
  rw [sec8_uExcess_eval {1, 2, 3} t (a := -6) (b := 1) (c := 3)] at h123
  norm_num at h03 h123; exact ⟨by linarith, fun hs1 ↦ by linarith⟩

/-- First lexicographic center step for `sec8Game` with `percapitaUtility` on `Finset.univ`:
`t₁ = 0`, `X₁ = uCore`, and `W₁ = {{2}, {3}, {0, 1}, {2, 3}, {0, 1, 2}, {0, 1, 3}}`. -/
theorem sec8Game_lexiStep1 :
    lexiOptVal Finset.univ sec8Game percapitaUtility 1 = 0 ∧
      lexiSet Finset.univ sec8Game percapitaUtility 1 =
        uCore Finset.univ sec8Game percapitaUtility ∧
      lexiFixed Finset.univ sec8Game percapitaUtility 1 =
        {{2}, {3}, {0, 1}, {2, 3}, {0, 1, 2}, {0, 1, 3}} := by
  have h := sec8Game_lexiStep1_of (𝒜 := (Finset.univ : Finset (Finset (Fin 4))))
    (by rw [nontrivialCoalitions_univ_fin4]; decide)
  exact ⟨h.1, h.2.1, by rw [h.2.2, nontrivialCoalitions_univ_fin4]; decide⟩

private lemma sec8_bal_univ :
    IsBalancedSystem (nontrivialCoalitions (Finset.univ : Finset (Finset (Fin 4)))) :=
  isBalancedSystem_univ_nontrivial (by decide : 2 ≤ Fintype.card (Fin 4))

/-- Second lexicographic center step for `sec8Game` with `percapitaUtility` on `Finset.univ`. -/
theorem sec8Game_lexiStep2 :
    lexiOptVal Finset.univ sec8Game percapitaUtility 2 = -1 ∧
      lexiSet Finset.univ sec8Game percapitaUtility 2 = {![3, 3, 3, 3]} ∧
      lexiFixed Finset.univ sec8Game percapitaUtility 2 =
        nontrivialCoalitions (Finset.univ : Finset (Finset (Fin 4))) ∧
      lexiFixed Finset.univ sec8Game percapitaUtility 2 \
          lexiFixed Finset.univ sec8Game percapitaUtility 1 =
        {{0}, {1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {0, 2, 3}, {1, 2, 3}} ∧
      lexiRem Finset.univ sec8Game percapitaUtility 2 = ∅ := by
  have hrem1 : lexiRem Finset.univ sec8Game percapitaUtility 1 =
      {{0}, {1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {0, 2, 3}, {1, 2, 3}} := by
    rw [lexiRem_def, lexiCumFixed_succ_eq_union, lexiCumFixed_zero, Finset.empty_union,
      sec8Game_lexiStep1.2.2, nontrivialCoalitions_univ_fin4]; decide
  obtain ⟨ht2, hX2, hW2, hrem2, _⟩ :=
    sec8Game_lexiStep2_of_rem1 sec8_bal_univ sec8Game_lexiStep1.2.1 hrem1
  exact ⟨ht2, hX2, hW2, by rw [hW2, sec8Game_lexiStep1.2.2, nontrivialCoalitions_univ_fin4]; decide,
    hrem2⟩

/-- The percapita `u`-prenucleolus of `sec8Game` is the singleton `{![3, 3, 3, 3]}`. -/
theorem uPrenucleolus_sec8Game_eq :
    uPrenucleolus Finset.univ sec8Game percapitaUtility = {![3, 3, 3, 3]} := by
  rw [uPrenucleolus_eq_lexiSet_of_stabilizes (percapitaUtility_isUtilityFn _) sec8_bal_univ
    sec8Game_lexiStep2.2.2.2.2, sec8Game_lexiStep2.2.1]

private lemma twoPartFinpartition {N : Type*} [DecidableEq N] {A B S : Finset N}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) (hunion : A ∪ B = S) :
    ∃ P : Finpartition S, P.parts = {A, B} ∧ A ≠ B ∧ P.parts ≠ {S} := by
  have hAneB : A ≠ B := fun e ↦ let ⟨_, hx⟩ := hA; Finset.disjoint_left.mp hdisj hx (e ▸ hx)
  let P : Finpartition S := Finpartition.ofExistsUnique {A, B}
    (fun p hp ↦ (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ hunion ▸ Finset.subset_union_left)
      fun h ↦ (Finset.mem_singleton.mp h) ▸ hunion ▸ Finset.subset_union_right)
    (fun b hb ↦ (Finset.mem_union.mp (hunion.symm ▸ hb)).elim
      (fun hbA ↦ ⟨A, ⟨by simp, hbA⟩, fun t ⟨ht, hbt⟩ ↦ (Finset.mem_insert.mp ht).elim id
        fun h ↦ False.elim (Finset.disjoint_left.mp hdisj hbA (Finset.mem_singleton.mp h ▸ hbt))⟩)
      (fun hbB ↦ ⟨B, ⟨by simp, hbB⟩, fun t ⟨ht, hbt⟩ ↦ (Finset.mem_insert.mp ht).elim
        (fun h ↦ False.elim (Finset.disjoint_left.mp hdisj (h ▸ hbt) hbB))
        Finset.mem_singleton.mp⟩))
    (by simp [hA.ne_empty.symm, hB.ne_empty.symm])
  refine ⟨P, rfl, hAneB, fun heq ↦ ?_⟩
  have hcard := congrArg Finset.card heq
  rw [show P.parts = {A, B} from rfl, Finset.card_pair hAneB, Finset.card_singleton] at hcard; omega

private lemma finpartition_ne_of_mem {N : Type*} [DecidableEq N] {S T : Finset N}
    {P : Finpartition S} (hP : P.parts ≠ {S}) (hT : T ∈ P.parts) : T ≠ S := by
  rintro rfl; apply hP; ext U
  refine ⟨fun hU ↦ Finset.mem_singleton.mpr (by_contra fun hne ↦ P.ne_empty hU
    (Finset.eq_empty_of_forall_notMem fun x hx ↦
      Finset.disjoint_left.mp (P.disjoint hU hT hne) hx (P.le hU hx))),
    fun hU ↦ by rwa [Finset.mem_singleton.mp hU]⟩

private lemma finpartition_pair_parts {N : Type*} [DecidableEq N] {a b : N} (hab : a ≠ b)
    {P : Finpartition ({a, b} : Finset N)} (hP : P.parts ≠ {{a, b}}) : P.parts = {{a}, {b}} := by
  have hmem : ∀ T ∈ P.parts, T = {a} ∨ T = {b} := fun T hT ↦ by
    have hlt := Finset.card_lt_card
      (ssubset_iff_subset_ne.mpr ⟨P.le hT, finpartition_ne_of_mem hP hT⟩)
    have hpos := (Finset.nonempty_iff_ne_empty.mpr (P.ne_empty hT)).card_pos
    rw [Finset.card_pair hab] at hlt
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
    rcases Finset.mem_insert.mp (P.le hT (hx ▸ Finset.mem_singleton_self x)) with rfl | hxb <;>
      [exact Or.inl hx; exact Or.inr (Finset.mem_singleton.mp hxb ▸ hx)]
  obtain ⟨Ta, hTa, haTa⟩ := P.exists_mem (Finset.mem_insert_self a {b})
  have hTa_eq : Ta = {a} :=
    (hmem Ta hTa).resolve_right fun e ↦ hab (Finset.mem_singleton.mp (e ▸ haTa))
  obtain ⟨Tb, hTb, hbTb⟩ := P.exists_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hTb_eq : Tb = {b} :=
    (hmem Tb hTb).resolve_left fun e ↦ hab.symm (Finset.mem_singleton.mp (e ▸ hbTb))
  ext T; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨hmem T, fun h ↦ h.elim (fun h1 ↦ by rw [hTa_eq] at hTa; rwa [h1])
    (fun h2 ↦ by rw [hTb_eq] at hTb; rwa [h2])⟩

private lemma sec8_not_ess {S : Finset (Fin 4)} (A B : Finset (Fin 4))
    (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) (hunion : A ∪ B = S)
    (hEss : IsEssential sec8Game S)
    (hle : sec8Int (A ∪ B) ≤ sec8Int A + sec8Int B := by decide) : False := by
  rw [isEssential_def] at hEss
  rcases hEss.2 with hcard | hall
  · have h2 : 2 ≤ S.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
      exact Nat.add_le_add hA.card_pos hB.card_pos
    omega
  · obtain ⟨P, hPparts, hAneB, hPne⟩ := twoPartFinpartition hA hB hdisj hunion
    have hlt := hall P hPne
    rw [hPparts, Finset.sum_pair hAneB, sec8Game_eq_int, sec8Game_eq_int, sec8Game_eq_int] at hlt
    rw [hunion] at hle
    have hle' : (sec8Int S : ℝ) ≤ (sec8Int A : ℝ) + (sec8Int B : ℝ) := by exact_mod_cast hle
    linarith

private lemma sec8_pair_ess {a b : Fin 4} (hab : a ≠ b)
    (hmem : {a, b} ∈ nontrivialCoalitions Finset.univ)
    (hlt : sec8Int {a} + sec8Int {b} < sec8Int {a, b} := by decide) :
    IsEssential sec8Game {a, b} := by
  rw [isEssential_def]; refine ⟨hmem, Or.inr fun P hP ↦ ?_⟩
  rw [finpartition_pair_parts hab hP,
    Finset.sum_pair (by intro h; exact hab (Finset.singleton_injective h)),
    sec8Game_eq_int, sec8Game_eq_int, sec8Game_eq_int]; exact_mod_cast hlt

/-- Exact characterization of the classical essential coalitions of `sec8Game`:
`ℰ_v = {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, {0, 3}, {0, 1, 2}}`. -/
theorem essentialCoalitions_sec8Game_eq :
    essentialCoalitions sec8Game = {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, {0, 3}, {0, 1, 2}} := by
  ext S; rw [mem_essentialCoalitions_iff]; constructor
  · intro hEss
    have hSA : S ∈ nontrivialCoalitions Finset.univ := by rw [isEssential_def] at hEss; exact hEss.1
    rw [nontrivialCoalitions_univ_fin4] at hSA; by_contra hnot
    have hcases : S = {0, 2} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {0, 1, 3} ∨
        S = {0, 2, 3} ∨ S = {1, 2, 3} := by clear hEss; revert S hSA hnot; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sec8_not_ess {0} {2} ⟨0, by simp⟩ ⟨2, by simp⟩ (by decide) (by decide) hEss
    · exact sec8_not_ess {1} {2} ⟨1, by simp⟩ ⟨2, by simp⟩ (by decide) (by decide) hEss
    · exact sec8_not_ess {1} {3} ⟨1, by simp⟩ ⟨3, by simp⟩ (by decide) (by decide) hEss
    · exact sec8_not_ess {0, 1} {3} ⟨0, by simp⟩ ⟨3, by simp⟩ (by decide) (by decide) hEss
    · exact sec8_not_ess {0} {2, 3} ⟨0, by simp⟩ ⟨2, by simp⟩ (by decide) (by decide) hEss
    · exact sec8_not_ess {1} {2, 3} ⟨1, by simp⟩ ⟨2, by simp⟩ (by decide) (by decide) hEss
  · intro hS
    have hSA : S ∈ nontrivialCoalitions (Finset.univ : Finset (Finset (Fin 4))) := by
      rw [nontrivialCoalitions_univ_fin4]; revert S hS; decide
    by_cases hc1 : S.card = 1
    · rw [isEssential_def]; exact ⟨hSA, Or.inl hc1⟩
    · have hge : S = {0, 1} ∨ S = {2, 3} ∨ S = {0, 3} ∨ S = {0, 1, 2} := by
        clear hSA; revert S hS hc1; decide
      rcases hge with rfl | rfl | rfl | rfl
      iterate 3 exact sec8_pair_ess (by decide) hSA
      · rw [isEssential_def]; refine ⟨hSA, Or.inr fun P hP ↦ ?_⟩
        have hZ : ∀ T : Finset (Fin 4), T ⊆ {0, 1, 2} → T ≠ {0, 1, 2} → T ≠ ∅ →
            sec8Int T ≤ if T = {0, 1} then 6 else 0 := by decide
        have hsum_le : ∑ T ∈ P.parts, sec8Game T ≤
            ∑ T ∈ P.parts, if T = ({0, 1} : Finset (Fin 4)) then (6 : ℝ) else 0 :=
          Finset.sum_le_sum fun T hT ↦ by
            have hle := hZ T (P.le hT) (finpartition_ne_of_mem hP hT) (P.ne_empty hT)
            rw [sec8Game_eq_int]; split_ifs at hle ⊢ <;> exact_mod_cast hle
        rw [Finset.sum_ite_eq' P.parts ({0, 1} : Finset (Fin 4)) (fun _ ↦ (6 : ℝ))] at hsum_le
        rw [sec8Game_eval {0, 1, 2} (n := 9)]; split_ifs at hsum_le <;> norm_num at hsum_le ⊢ <;>
          linarith

/-- The coalition collection generated by the classical essential coalitions of `sec8Game`. -/
noncomputable def sec8EssCollection : Finset (Finset (Fin 4)) :=
  insert ∅ (insert Finset.univ (essentialCoalitions sec8Game))

theorem sec8EssCollection_def :
    sec8EssCollection = insert ∅ (insert Finset.univ (essentialCoalitions sec8Game)) := by rfl

private lemma sec8EssCollection_nontrivial : nontrivialCoalitions sec8EssCollection =
    {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, {0, 3}, {0, 1, 2}} := by
  rw [sec8EssCollection_def, nontrivialCoalitions_insert_empty_univ (fun S hS ↦ by
    rw [mem_essentialCoalitions_iff, isEssential_def] at hS; exact hS.1),
    essentialCoalitions_sec8Game_eq]

private lemma sec8EssCollection_isBalancedSystem :
    IsBalancedSystem (nontrivialCoalitions sec8EssCollection) := by
  have hcore : (uCore Finset.univ sec8Game idUtility).Nonempty := by
    rw [← uCore_sec8Game_eq_classical]; exact ⟨_, sec8_t_mem_uCore (t := 3)⟩
  have hbal_ess := isBalancedSystem_uEssentialCoalitions (idUtility_isUtilityFn _) sec8_bal_univ
    ((uCore_nonempty_iff_isUBalanced (idUtility_isUtilityFn _)).mp hcore)
  rwa [sec8EssCollection_nontrivial, ← essentialCoalitions_sec8Game_eq,
    ← uEssentialCoalitions_id_univ_eq_essentialCoalitions hcore]

/-- First lexicographic center step for `sec8Game` restricted to `essentialCoalitions sec8Game`:
`t₁ = 0`, `X₁ = uCore`, and `W₁ = {{2}, {3}, {0, 1}, {2, 3}, {0, 1, 2}}`. -/
theorem sec8Game_ess_lexiStep1 :
    lexiOptVal sec8EssCollection sec8Game percapitaUtility 1 = 0 ∧
      lexiSet sec8EssCollection sec8Game percapitaUtility 1 =
        uCore Finset.univ sec8Game percapitaUtility ∧
      lexiFixed sec8EssCollection sec8Game percapitaUtility 1 =
        {{2}, {3}, {0, 1}, {2, 3}, {0, 1, 2}} := by
  have h := sec8Game_lexiStep1_of (𝒜 := sec8EssCollection)
    (by rw [sec8EssCollection_nontrivial]; decide)
  exact ⟨h.1, h.2.1, by rw [h.2.2, sec8EssCollection_nontrivial]; decide⟩

private lemma sec8Game_ess_lexiRem1 :
    lexiRem sec8EssCollection sec8Game percapitaUtility 1 = {{0}, {1}, {0, 3}} := by
  rw [lexiRem_def, lexiCumFixed_succ_eq_union, lexiCumFixed_zero, Finset.empty_union,
    sec8Game_ess_lexiStep1.2.2, sec8EssCollection_nontrivial]; decide

/-- Second lexicographic center step for `sec8Game` restricted to
`essentialCoalitions sec8Game`. -/
theorem sec8Game_ess_lexiStep2 :
    lexiOptVal sec8EssCollection sec8Game percapitaUtility 2 = -(1 + 2 / 3) ∧
      lexiSet sec8EssCollection sec8Game percapitaUtility 2 = {![4 + 1 / 3, 1 + 2 / 3, 3, 3]} ∧
      lexiFixed sec8EssCollection sec8Game percapitaUtility 2 = essentialCoalitions sec8Game ∧
      lexiFixed sec8EssCollection sec8Game percapitaUtility 2 \
          lexiFixed sec8EssCollection sec8Game percapitaUtility 1 = {{0}, {1}, {0, 3}} ∧
      lexiRem sec8EssCollection sec8Game percapitaUtility 2 = ∅ := by
  have hvec_eq : (![4 + 1 / 3, 1 + 2 / 3, 3, 3] : Fin 4 → ℝ) =
      ![4 + 1 / 3, 6 - (4 + 1 / 3), 3, 3] := by ext i; fin_cases i <;> norm_num
  have hle : ∀ S ∈ ({{0}, {1}, {0, 3}} : Finset (Finset (Fin 4))),
      uExcess sec8Game percapitaUtility S ![4 + 1 / 3, 6 - (4 + 1 / 3), 3, 3] ≤ -(1 + 2 / 3) := by
    intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl <;>
      [rw [sec8_uExcess_eval {0} _ (a := 0) (b := -1) (c := 1)];
       rw [sec8_uExcess_eval {1} _ (a := -6) (b := 1) (c := 1)];
       rw [sec8_uExcess_eval {0, 3} _ (a := 1) (b := -1) (c := 2)]] <;> norm_num
  have h := sec8_lexiStep2_of sec8EssCollection_isBalancedSystem sec8Game_ess_lexiStep1.2.1
    sec8Game_ess_lexiRem1 ⟨{0}, by simp⟩ (tStar := 4 + 1 / 3) (opt := -(1 + 2 / 3))
    (by norm_num) (by norm_num) hle fun t s hs ↦ by
      have h1 := hs {1} (by simp); have h03 := hs {0, 3} (by simp)
      rw [sec8_uExcess_eval {1} t (a := -6) (b := 1) (c := 1)] at h1
      rw [sec8_uExcess_eval {0, 3} t (a := 1) (b := -1) (c := 2)] at h03
      norm_num at h1 h03; exact ⟨by linarith, fun _ ↦ by linarith⟩
  rw [← hvec_eq] at h
  have hW2_eq : lexiFixed sec8EssCollection sec8Game percapitaUtility 2 =
      essentialCoalitions sec8Game := by
    rw [h.2.2.1, sec8EssCollection_nontrivial, essentialCoalitions_sec8Game_eq]
  exact ⟨h.1, h.2.1, hW2_eq, by
    rw [hW2_eq, essentialCoalitions_sec8Game_eq, sec8Game_ess_lexiStep1.2.2]; decide, h.2.2.2.1⟩

/-- Restricting `sec8Game` to `essentialCoalitions sec8Game` changes the percapita
`u`-prenucleolus to `{![4 + 1 / 3, 1 + 2 / 3, 3, 3]}` (`≠ {![3, 3, 3, 3]}`). -/
theorem uPrenucleolus_sec8Game_essential_eq :
    uPrenucleolus (insert ∅ (insert Finset.univ (essentialCoalitions sec8Game)))
      sec8Game percapitaUtility = {![4 + 1 / 3, 1 + 2 / 3, 3, 3]} := by
  change uPrenucleolus sec8EssCollection sec8Game percapitaUtility = _
  rw [uPrenucleolus_eq_lexiSet_of_stabilizes (percapitaUtility_isUtilityFn _)
    sec8EssCollection_isBalancedSystem sec8Game_ess_lexiStep2.2.2.2.2, sec8Game_ess_lexiStep2.2.1]

/-- Coalition `{0, 1, 3}` (players `{1, 2, 4}`) is not `u`-essential for `sec8Game` with
`percapitaUtility`, witnessed by the partition `{{0, 1}, {3}}`. -/
theorem not_mem_uEssentialCoalitions_sec8Game :
    ({0, 1, 3} : Finset (Fin 4)) ∉ uEssentialCoalitions Finset.univ sec8Game percapitaUtility := by
  rw [mem_uEssentialCoalitions_iff, isUEssential_def]; rintro ⟨_, hdisj⟩
  obtain ⟨P, hPparts, hAneB, hPne⟩ := twoPartFinpartition (A := {0, 1}) (B := {3})
    (S := ({0, 1, 3} : Finset (Fin 4))) (by decide) (by decide) (by decide) (by decide)
  have hPfeas : P ∈ feasiblePartitions Finset.univ {0, 1, 3} :=
    mem_feasiblePartitions_iff.mpr ⟨hPne, fun T hT ↦ by
      rw [hPparts, Finset.mem_insert, Finset.mem_singleton] at hT
      rw [nontrivialCoalitions_univ_fin4]; rcases hT with rfl | rfl <;> simp⟩
  rcases hdisj with hempty | ⟨x, hx, hall⟩
  · rw [hempty] at hPfeas; exact Set.notMem_empty P hPfeas
  · obtain ⟨t, _, _, rfl⟩ := mem_uCore_sec8Game_iff.mp hx; have hlt := hall P hPfeas
    rw [hPparts, Finset.sum_pair hAneB, sec8_uExcess_eval {0, 1} t (a := 0) (b := 0) (c := 2),
      sec8_uExcess_eval {3} t (a := 0) (b := 0) (c := 1),
      sec8_uExcess_eval {0, 1, 3} t (a := -9) (b := 0) (c := 3)] at hlt; norm_num at hlt

private lemma sec8_pair_uEss {a b : Fin 4} (hab : a ≠ b)
    (hmem : {a, b} ∈ nontrivialCoalitions Finset.univ)
    (t : ℤ) (ht1 : 1 ≤ t := by norm_num) (ht6 : t ≤ 6 := by norm_num)
    (hlt : 2 * ((sec8NumA {a} + sec8NumB {a} * t) + (sec8NumA {b} + sec8NumB {b} * t)) <
      sec8NumA {a, b} + sec8NumB {a, b} * t := by decide) :
    IsUEssential Finset.univ sec8Game percapitaUtility {a, b} := by
  rw [isUEssential_def]; refine ⟨hmem, Or.inr ⟨![(t : ℝ), 6 - t, 3, 3],
    sec8_t_mem_uCore (by exact_mod_cast ht1) (by exact_mod_cast ht6), fun P hP ↦ ?_⟩⟩
  rw [finpartition_pair_parts hab (mem_feasiblePartitions_iff.mp hP).1,
    Finset.sum_pair (by intro h; exact hab (Finset.singleton_injective h)),
    sec8_uExcess_at, sec8_uExcess_at, sec8_uExcess_at]
  simp only [Finset.card_singleton, Finset.card_pair hab]
  have hlt' : 2 * (((sec8NumA {a} : ℝ) + (sec8NumB {a} : ℝ) * t) +
      ((sec8NumA {b} : ℝ) + (sec8NumB {b} : ℝ) * t)) <
      (sec8NumA {a, b} : ℝ) + (sec8NumB {a, b} : ℝ) * t := by exact_mod_cast hlt
  push_cast; linarith

private lemma sec8_uCore_sum_erase {x : Fin 4 → ℝ}
    (hx : x ∈ uCore Finset.univ sec8Game percapitaUtility)
    {T₀ : Finset (Fin 4)} {U : Finset (Finset (Fin 4))}
    (hU : ∀ T ∈ U, T ∈ nontrivialCoalitions Finset.univ) (hT₀ : T₀ ∈ U) :
    ∑ T ∈ U, uExcess sec8Game percapitaUtility T x ≤ uExcess sec8Game percapitaUtility T₀ x := by
  rw [← Finset.add_sum_erase U (fun T ↦ uExcess sec8Game percapitaUtility T x) hT₀]
  have hrest : ∑ T ∈ U.erase T₀, uExcess sec8Game percapitaUtility T x ≤ 0 :=
    Finset.sum_nonpos fun T hT ↦ (mem_uCore_iff.mp hx).2 T (hU T (Finset.mem_of_mem_erase hT))
  linarith

private lemma sec8_uExcess_lt_of_int {T S : Finset (Fin 4)} (hT : T.Nonempty) (hS : S.Nonempty)
    (t : ℤ) (hlt : (S.card : ℤ) * (sec8NumA T + sec8NumB T * t) <
      (T.card : ℤ) * (sec8NumA S + sec8NumB S * t)) :
    uExcess sec8Game percapitaUtility T ![(t : ℝ), 6 - t, 3, 3] <
      uExcess sec8Game percapitaUtility S ![(t : ℝ), 6 - t, 3, 3] := by
  rw [sec8_uExcess_at, sec8_uExcess_at,
    div_lt_div_iff₀ (Nat.cast_pos.mpr hT.card_pos) (Nat.cast_pos.mpr hS.card_pos)]
  exact_mod_cast (by linarith : (sec8NumA T + sec8NumB T * t) * (S.card : ℤ) <
    (sec8NumA S + sec8NumB S * t) * (T.card : ℤ))

private lemma sec8_uEss_of_elem_int {S : Finset (Fin 4)}
    (hSA : S ∈ nontrivialCoalitions Finset.univ) {t : ℤ} {i : Fin 4} (hi : i ∈ S)
    (hZ : ∀ T : Finset (Fin 4), i ∈ T → T ⊆ S → T ≠ S →
      (S.card : ℤ) * (sec8NumA T + sec8NumB T * t) <
        (T.card : ℤ) * (sec8NumA S + sec8NumB S * t))
    (ht : 1 ≤ t ∧ t ≤ 6 := by decide) :
    IsUEssential Finset.univ sec8Game percapitaUtility S := by
  rw [isUEssential_def]
  have hcore := sec8_t_mem_uCore (t := (t : ℝ)) (by exact_mod_cast ht.1) (by exact_mod_cast ht.2)
  refine ⟨hSA, Or.inr ⟨![(t : ℝ), 6 - t, 3, 3], hcore, fun P hP ↦ ?_⟩⟩
  obtain ⟨T, hT, hiT⟩ := P.exists_mem hi
  exact lt_of_le_of_lt (sec8_uCore_sum_erase hcore (mem_feasiblePartitions_iff.mp hP).2 hT)
    (sec8_uExcess_lt_of_int ⟨i, hiT⟩ ⟨i, hi⟩ t
      (hZ T hiT (P.le hT) (finpartition_ne_of_mem (mem_feasiblePartitions_iff.mp hP).1 hT)))

/-- Exact characterization of the `u`-essential coalitions of `sec8Game` with `percapitaUtility`:
all nontrivial coalitions except `{0, 1, 3}`. -/
theorem uEssentialCoalitions_sec8Game_eq :
    uEssentialCoalitions Finset.univ sec8Game percapitaUtility =
      (nontrivialCoalitions (Finset.univ : Finset (Finset (Fin 4)))).erase {0, 1, 3} := by
  ext S; constructor
  · exact fun hS ↦ Finset.mem_erase.mpr
      ⟨fun e ↦ not_mem_uEssentialCoalitions_sec8Game (e ▸ hS), uEssentialCoalitions_subset _ _ _ hS⟩
  · intro hS; obtain ⟨hne013, hSA⟩ := Finset.mem_erase.mp hS
    rw [mem_uEssentialCoalitions_iff]
    by_cases hc1 : S.card = 1
    · rw [isUEssential_def]
      exact ⟨hSA, Or.inl ((feasiblePartitions_univ_eq_empty_iff hSA).mpr hc1)⟩
    · have hSA' := hSA; rw [nontrivialCoalitions_univ_fin4] at hSA'
      have hge : S = {0, 1} ∨ S = {0, 3} ∨ S = {2, 3} ∨ S = {0, 2} ∨ S = {1, 3} ∨ S = {1, 2} ∨
          S = {0, 1, 2} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} := by
        clear hS hSA; revert S hne013 hSA' hc1; decide
      rcases hge with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 3 exact sec8_pair_uEss (by decide) hSA 3
      iterate 2 exact sec8_pair_uEss (by decide) hSA 1
      · exact sec8_pair_uEss (by decide) hSA 6
      · exact sec8_uEss_of_elem_int hSA (t := 3) (i := 2) (by decide) (by decide)
      · rw [isUEssential_def]; refine ⟨hSA, Or.inr ⟨![(6 : ℝ), 6 - 6, 3, 3],
          sec8_t_mem_uCore (t := 6), fun P hP ↦ ?_⟩⟩
        obtain ⟨T₀, hT₀, h0T⟩ := P.exists_mem (by decide : (0 : Fin 4) ∈ ({0, 2, 3} : Finset _))
        have hZ1 : ∀ T : Finset (Fin 4), (0 : Fin 4) ∈ T → T ⊆ {0, 2, 3} → T ≠ {0, 2, 3} →
            T = {0, 3} ∨ (({0, 2, 3} : Finset (Fin 4)).card : ℤ) * (sec8NumA T + sec8NumB T * 6) <
              (T.card : ℤ) * (sec8NumA {0, 2, 3} + sec8NumB {0, 2, 3} * 6) := by decide
        rcases hZ1 T₀ h0T (P.le hT₀)
            (finpartition_ne_of_mem (mem_feasiblePartitions_iff.mp hP).1 hT₀) with rfl | hltZ
        · obtain ⟨T₂, hT₂, h2T⟩ :=
            P.exists_mem (by decide : (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)))
          have hT2_eq : T₂ = {2} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h2T, fun y hy ↦ by
            have hdisj : y ∉ ({0, 3} : Finset (Fin 4)) := fun h ↦ Finset.disjoint_left.mp
              (P.disjoint hT₂ hT₀ fun e ↦ by simp [e] at h2T) hy h
            have hle := P.le hT₂ hy; clear hy; revert y hdisj hle; decide⟩
          have hrem := sec8_uCore_sum_erase (sec8_t_mem_uCore (t := 6))
            (fun U hU ↦ (mem_feasiblePartitions_iff.mp hP).2 U (Finset.mem_of_mem_erase hU))
            (Finset.mem_erase.mpr ⟨by decide, hT2_eq ▸ hT₂⟩ :
              ({2} : Finset (Fin 4)) ∈ P.parts.erase {0, 3})
          rw [← Finset.add_sum_erase P.parts
            (fun U ↦ uExcess sec8Game percapitaUtility U ![6, 6 - 6, 3, 3]) hT₀,
            sec8_uExcess_eval {0, 3} _ (a := 1) (b := -1) (c := 2),
            sec8_uExcess_eval {0, 2, 3} _ (a := -6) (b := -1) (c := 3)]
          rw [sec8_uExcess_eval {2} _ (a := -3) (b := 0) (c := 1)] at hrem
          norm_num at hrem ⊢; linarith
        · exact lt_of_le_of_lt (sec8_uCore_sum_erase (sec8_t_mem_uCore (t := 6))
              (mem_feasiblePartitions_iff.mp hP).2 hT₀)
            (by simpa using sec8_uExcess_lt_of_int ⟨0, h0T⟩ ⟨0, by decide⟩ 6 hltZ)
      · exact sec8_uEss_of_elem_int hSA (t := 5) (i := 1) (by decide) (by decide)

/-- The feasible coalition collection generated by the `u`-essential coalitions of `sec8Game`
with `percapitaUtility`. -/
noncomputable def sec8UEssCollection : Finset (Finset (Fin 4)) :=
  insert ∅ (insert Finset.univ (uEssentialCoalitions Finset.univ sec8Game percapitaUtility))

theorem sec8UEssCollection_def : sec8UEssCollection = insert ∅
    (insert Finset.univ (uEssentialCoalitions Finset.univ sec8Game percapitaUtility)) := by rfl

private lemma sec8UEssCollection_nontrivial : nontrivialCoalitions sec8UEssCollection =
    {{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {0, 1, 2}, {0, 2, 3}, {1, 2, 3}} := by
  rw [sec8UEssCollection_def,
    nontrivialCoalitions_insert_empty_univ (uEssentialCoalitions_subset _ _ _),
    uEssentialCoalitions_sec8Game_eq, nontrivialCoalitions_univ_fin4]; decide

private lemma sec8UEssCollection_isBalancedSystem :
    IsBalancedSystem (nontrivialCoalitions sec8UEssCollection) := by
  rw [sec8UEssCollection_def,
    nontrivialCoalitions_insert_empty_univ (uEssentialCoalitions_subset _ _ _)]
  exact isBalancedSystem_uEssentialCoalitions (percapitaUtility_isUtilityFn _) sec8_bal_univ
    isUBalanced_sec8Game_percapita

/-- First lexicographic center step for `sec8Game` restricted to `uEssentialCoalitions`. -/
theorem sec8Game_uEss_lexiStep1 :
    lexiOptVal sec8UEssCollection sec8Game percapitaUtility 1 = 0 ∧
      lexiSet sec8UEssCollection sec8Game percapitaUtility 1 =
        uCore Finset.univ sec8Game percapitaUtility ∧
      lexiFixed sec8UEssCollection sec8Game percapitaUtility 1 =
        {{2}, {3}, {0, 1}, {2, 3}, {0, 1, 2}} := by
  have h := sec8Game_lexiStep1_of (𝒜 := sec8UEssCollection)
    (by rw [sec8UEssCollection_nontrivial]; decide)
  exact ⟨h.1, h.2.1, by rw [h.2.2, sec8UEssCollection_nontrivial]; decide⟩

/-- Second lexicographic center step for `sec8Game` restricted to `uEssentialCoalitions`. -/
theorem sec8Game_uEss_lexiStep2 :
    lexiOptVal sec8UEssCollection sec8Game percapitaUtility 2 = -1 ∧
      lexiSet sec8UEssCollection sec8Game percapitaUtility 2 = {![3, 3, 3, 3]} ∧
      lexiFixed sec8UEssCollection sec8Game percapitaUtility 2 =
        uEssentialCoalitions Finset.univ sec8Game percapitaUtility ∧
      lexiFixed sec8UEssCollection sec8Game percapitaUtility 2 \
          lexiFixed sec8UEssCollection sec8Game percapitaUtility 1 =
        {{0}, {1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {0, 2, 3}, {1, 2, 3}} ∧
      lexiRem sec8UEssCollection sec8Game percapitaUtility 2 = ∅ := by
  have hrem1 : lexiRem sec8UEssCollection sec8Game percapitaUtility 1 =
      {{0}, {1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {0, 2, 3}, {1, 2, 3}} := by
    rw [lexiRem_def, lexiCumFixed_succ_eq_union, lexiCumFixed_zero, Finset.empty_union,
      sec8Game_uEss_lexiStep1.2.2, sec8UEssCollection_nontrivial]; decide
  obtain ⟨ht2, hX2, hW2, hrem2, _⟩ := sec8Game_lexiStep2_of_rem1
    sec8UEssCollection_isBalancedSystem sec8Game_uEss_lexiStep1.2.1 hrem1
  have hW2_eq : lexiFixed sec8UEssCollection sec8Game percapitaUtility 2 =
      uEssentialCoalitions Finset.univ sec8Game percapitaUtility := by
    rw [hW2, sec8UEssCollection_def,
      nontrivialCoalitions_insert_empty_univ (uEssentialCoalitions_subset _ _ _)]
  exact ⟨ht2, hX2, hW2_eq,
    by rw [hW2, sec8UEssCollection_nontrivial, sec8Game_uEss_lexiStep1.2.2]; decide, hrem2⟩

/-- Restricting `sec8Game` to its `u`-essential coalitions leaves the percapita
`u`-prenucleolus unchanged (`{![3, 3, 3, 3]}`). -/
theorem uPrenucleolus_sec8Game_uEssential_eq :
    uPrenucleolus (insert ∅ (insert Finset.univ
      (uEssentialCoalitions Finset.univ sec8Game percapitaUtility)))
      sec8Game percapitaUtility = {![3, 3, 3, 3]} := by
  rw [uPrenucleolus_uEssentialCoalitions_eq (percapitaUtility_isUtilityFn _) sec8_bal_univ
    isUBalanced_sec8Game_percapita, uPrenucleolus_sec8Game_eq]

end Section8Example

section Section9Examples

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- For an arbitrary game on a balanced coalition system, shifting utilities by `-ε*` turns
the `u`-core into the classical least core `lexiSet 𝒜 v idUtility 1`. -/
theorem uCore_shift_neg_lexiOptVal_eq_leastCore [Nonempty N] {𝒜 : Finset (Finset N)}
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (v : Finset N → ℝ) :
    uCore 𝒜 v (shiftUtility (-lexiOptVal 𝒜 v idUtility 1)) = lexiSet 𝒜 v idUtility 1 := by
  rw [lexiSet_one_eq_sublevelSet (idUtility_isUtilityFn 𝒜) hbal]
  ext x; simp only [mem_uCore_iff, mem_sublevelSet_iff, uExcess_apply, shiftUtility_apply,
    idUtility_apply]
  exact and_congr_right fun _ ↦ forall₂_congr fun S _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The shifted `u`-core (the least core) is nonempty when `𝒜*` is balanced. -/
theorem uCore_shift_neg_lexiOptVal_nonempty [Nonempty N] {𝒜 : Finset (Finset N)}
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (v : Finset N → ℝ) :
    (uCore 𝒜 v (shiftUtility (-lexiOptVal 𝒜 v idUtility 1))).Nonempty := by
  rw [uCore_shift_neg_lexiOptVal_eq_leastCore hbal v]
  exact lexiSet_nonempty (idUtility_isUtilityFn 𝒜) hbal 1

/-- Every game on a balanced coalition system is `u`-balanced for `shiftUtility (-ε*)`. -/
theorem isUBalanced_shift_neg_lexiOptVal [Nonempty N] {𝒜 : Finset (Finset N)}
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (v : Finset N → ℝ) :
    IsUBalanced 𝒜 v (shiftUtility (-lexiOptVal 𝒜 v idUtility 1)) :=
  (uCore_nonempty_iff_isUBalanced (shiftUtility_isUtilityFn 𝒜 _)).mp
    (uCore_shift_neg_lexiOptVal_nonempty hbal v)

/-- For `u = shiftUtility (-ε*)`, the `u`-prenucleolus coincides with the classical
prenucleolus. -/
theorem uPrenucleolus_shift_neg_lexiOptVal_eq {𝒜 : Finset (Finset N)} (v : Finset N → ℝ) :
    uPrenucleolus 𝒜 v (shiftUtility (-lexiOptVal 𝒜 v idUtility 1)) = prenucleolus 𝒜 v :=
  uPrenucleolus_shiftUtility_eq_prenucleolus 𝒜 v (-lexiOptVal 𝒜 v idUtility 1)

/-- The `u`-essential coalitions of `shiftUtility (-ε*)` form a characterization set for the
`u`-prenucleolus of any game on a balanced coalition system. -/
theorem uPrenucleolus_uEssentialCoalitions_shift_neg_lexiOptVal [Nonempty N]
    {𝒜 : Finset (Finset N)} (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜))
    (v : Finset N → ℝ) :
    uPrenucleolus (insert ∅ (insert Finset.univ
      (uEssentialCoalitions 𝒜 v (shiftUtility (-lexiOptVal 𝒜 v idUtility 1)))))
      v (shiftUtility (-lexiOptVal 𝒜 v idUtility 1)) = prenucleolus 𝒜 v := by
  rw [uPrenucleolus_uEssentialCoalitions_eq (shiftUtility_isUtilityFn 𝒜 _) hbal
    (isUBalanced_shift_neg_lexiOptVal hbal v), uPrenucleolus_shift_neg_lexiOptVal_eq]

/-- The `u`-essential coalitions of `shiftUtility (-ε*)` form a characterization set for the
classical prenucleolus of any game on a balanced coalition system. -/
theorem prenucleolus_uEssentialCoalitions_shift_neg_lexiOptVal [Nonempty N]
    {𝒜 : Finset (Finset N)} (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜))
    (v : Finset N → ℝ) :
    prenucleolus (insert ∅ (insert Finset.univ
      (uEssentialCoalitions 𝒜 v (shiftUtility (-lexiOptVal 𝒜 v idUtility 1))))) v =
      prenucleolus 𝒜 v := by
  rw [← uPrenucleolus_shiftUtility_eq_prenucleolus _ v (-lexiOptVal 𝒜 v idUtility 1)]
  exact uPrenucleolus_uEssentialCoalitions_shift_neg_lexiOptVal hbal v

/-- For `percapitaUtility`, the `u`-core coincides with the classical core. -/
theorem uCore_percapita_eq_classical (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) :
    uCore 𝒜 v percapitaUtility = uCore 𝒜 v idUtility :=
  uCore_eq_classical_of_map_zero (percapitaUtility_isUtilityFn 𝒜)
    fun _ _ ↦ by simp [percapitaUtility_apply]

/-- A game is `percapitaUtility`-balanced if and only if it is classically balanced. -/
theorem isUBalanced_percapita_iff (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) :
    IsUBalanced 𝒜 v percapitaUtility ↔ IsUBalanced 𝒜 v idUtility :=
  isUBalanced_iff_classical_of_map_zero (percapitaUtility_isUtilityFn 𝒜)
    fun _ _ ↦ by simp [percapitaUtility_apply]

/-- Explicit characterization of `percapitaUtility`-essentiality on a coalition collection `𝒜`. -/
theorem isUEssential_percapita_iff (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (S : Finset N) :
    IsUEssential 𝒜 v percapitaUtility S ↔
      S ∈ nontrivialCoalitions 𝒜 ∧ (feasiblePartitions 𝒜 S = ∅ ∨
        ∃ x ∈ uCore 𝒜 v idUtility, ∀ P ∈ feasiblePartitions 𝒜 S,
          ∑ T ∈ P.parts, excess v T x / (T.card : ℝ) < excess v S x / (S.card : ℝ)) := by
  rw [isUEssential_def, uCore_percapita_eq_classical]; simp only [uExcess_percapitaUtility]

/-- Explicit characterization of `percapitaUtility`-essentiality on `Finset.univ`. -/
theorem isUEssential_percapita_univ_iff (v : Finset N → ℝ) (S : Finset N) :
    IsUEssential (Finset.univ : Finset (Finset N)) v percapitaUtility S ↔
      S ∈ nontrivialCoalitions (Finset.univ : Finset (Finset N)) ∧ (S.card = 1 ∨
        ∃ x ∈ uCore (Finset.univ : Finset (Finset N)) v idUtility,
          ∀ P ∈ feasiblePartitions (Finset.univ : Finset (Finset N)) S,
            ∑ T ∈ P.parts, excess v T x / (T.card : ℝ) < excess v S x / (S.card : ℝ)) := by
  rw [isUEssential_percapita_iff]
  exact and_congr_right fun hS ↦ by rw [feasiblePartitions_univ_eq_empty_iff hS]

/-- For a classically balanced game on a balanced coalition system, the `percapitaUtility`-essential
coalitions form a characterization set for the percapita `u`-prenucleolus. -/
theorem uPrenucleolus_uEssentialCoalitions_percapita [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜))
    (hclass : IsUBalanced 𝒜 v idUtility) :
    uPrenucleolus (insert ∅ (insert Finset.univ (uEssentialCoalitions 𝒜 v percapitaUtility)))
      v percapitaUtility = uPrenucleolus 𝒜 v percapitaUtility :=
  uPrenucleolus_uEssentialCoalitions_eq (percapitaUtility_isUtilityFn 𝒜) hbal
    ((isUBalanced_percapita_iff 𝒜 v).mpr hclass)

end Section9Examples

end Papers.arxiv_2407_15372
