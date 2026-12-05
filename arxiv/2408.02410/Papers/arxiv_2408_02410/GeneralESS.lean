module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hana Krakovská, Rudolf Hanel, and Mark Broom,
"Fairness in Multi-Proposer-Multi-Responder Ultimatum Game", arXiv:2408.02410 (v1, 2024-08-05),
https://arxiv.org/abs/2408.02410. Original paper copyright (c) 2024 Hana Krakovská, Rudolf Hanel,
and Mark Broom, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import Papers.arxiv_2408_02410.ResponderComplementarity

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General $(K, L)$ Multiplayer Evolutionary Stability and Level-$1$ Boundary Characterization

Formalization of Supplementary Information Section "General Case — Evolutionarily Stable Strategy"
(`arXiv:2408.02410v1`, `supplementary.tex` lines 211–302):
- opponent-permutation invariance (`isOpponentPermInvariant_multiResponderSubgamePayoff`) and exact
  $j = 0, 1$ mutant payoff expansions (`multiResponderSubgamePayoff_const`);
- SI Theorem 2 (`existsUnique_isMultiplayerESSOn_general`) proving that the unique complementarity
  profile $p^*$ (`IsResponderESSProfile K L s p*`) is the unique constrained multiplayer
  evolutionarily stable strategy (`IsMultiplayerESSOn`) on `simplexSet K` in the $L$-player
  responder subgame (with invasion transition index $j \le 1$ against every $Y \ne p^*$);
- sharp level-$1$ threshold theorem (`isMultiplayerESSAtLevelOn_one_general_iff`) proving that the
  unique multiplayer ESS attains exact level $J = 1$ (`IsMultiplayerESSAtLevelOn ... 1`) if and
  only if $s_{K-1} \le L \cdot s_{K-2}$, while for $s_{K-1} > L \cdot s_{K-2}$ the pure strategy
  $e_{K-1}$ is a strict Nash equilibrium at exact level $J = 0$ (verified explicitly on
  $K = 2, L = 2, s = (1/4, 1)$ in `twoByTwo_strictLevelZero_counterexample`).

## Main declarations

- `Papers.arxiv_2408_02410.multiResponderSubgamePayoff`,
  `Papers.arxiv_2408_02410.isOpponentPermInvariant_multiResponderSubgamePayoff`,
  `Papers.arxiv_2408_02410.multiResponderSubgamePayoff_const`: symmetric $L$-player responder
  subgame payoff and $j = 0$ expansion.
- `Papers.arxiv_2408_02410.isResponderESSProfile_of_isMultiplayerESSOn`: necessity of the
  complementarity conditions (`IsResponderESSProfile`) for any constrained multiplayer ESS.
- `Papers.arxiv_2408_02410.existsUnique_isMultiplayerESSOn_general`: SI Theorem 2 existence and
  uniqueness of the constrained multiplayer ESS in the $L$-player responder subgame.
- `Papers.arxiv_2408_02410.isMultiplayerESSAtLevelOn_one_general_iff`,
  `Papers.arxiv_2408_02410.twoByTwo_strictLevelZero_counterexample`: sharp exact level-$1$
  equivalence $s_{K-1} \le L \cdot s_{K-2}$ and concrete level-$0$ boundary counterexample.
- `Papers.arxiv_2408_02410.existsUnique_isMultiplayerESSOn_offerSet`,
  `Papers.arxiv_2408_02410.isMultiplayerESSOn_offerSet_iff`,
  `Papers.arxiv_2408_02410.responderESSVector`,
  `Papers.arxiv_2408_02410.responderESSConstant`,
  `Papers.arxiv_2408_02410.responderESSContingentStrategy`,
  `Papers.arxiv_2408_02410.isResponderSubgameNashWithReject_responderESSContingentStrategy`:
  permutation-equivariant lift of SI Theorem 2 to arbitrary unsorted offer profiles
  $s \in [0, 1]^K \setminus \{0\}$ and contingent responder ESS strategy $\sigma_{\mathrm{ESS}}$.

## Source correspondence

Anchored to `supplementary.tex` (`\label{thm:ESS}`, lines 211–302).

## Formalization Notes

- In `supplementary.tex` line 213 (Theorem 2), the statement asserts
  that the unique responder ESS is an evolutionarily stable strategy at exact level $1$ for every
  offer vector with $s_K \in (0, 1]$. Under Definition 2 (`supplementary.tex` line 174), exact level
  $J = 1$ requires at least one mutant $Y \ne A$ to tie against $A^{L-1}$ at $j = 0$, which holds
  iff $s_K \le L s_{K-1}$; when $s_K > L s_{K-1}$, every $Y \ne A$ strictly loses at $j = 0$, so
  $A$ is a strict Nash equilibrium (exact level $J = 0$, hence level $\le 1$). Both the general
  level-$\le 1$ uniqueness (`existsUnique_isMultiplayerESSOn_general`) and the sharp level-$1$
  equivalence (`isMultiplayerESSAtLevelOn_one_general_iff`) are proved here.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

section MultiplayerESSTheorem

/-- Focal-opponent payoff $\Pi(X; w_0, \dots, w_{L-2})$ of a responder in the symmetric $L$-player
responder subgame under offer profile $s$. -/
noncomputable def multiResponderSubgamePayoff (K L : ℕ) (s : Fin K → ℝ) (X : Fin K → ℝ)
    (opp : Fin (L - 1) → Fin K → ℝ) : ℝ :=
  responderPayoff s (Fin.cons X opp) 0

private lemma responderWeight_finCons_perm {K n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Fin K → ℝ)
    (opp : Fin n → Fin K → ℝ) (i : Fin K) :
    responderWeight (Fin.cons X (opp ∘ σ)) 0 i = responderWeight (Fin.cons X opp) 0 i := by
  let f : Fin (n + 1) ↪ Fin (n + 1) :=
    ⟨Fin.cases 0 (fun m ↦ Fin.succ (σ m)), fun a b h ↦ by
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ j => exact absurd h (Fin.succ_ne_zero _).symm
      | succ j₁ =>
        induction b using Fin.cases with
        | zero => exact absurd h (Fin.succ_ne_zero _)
        | succ j₂ =>
          simp only [Fin.cases_succ] at h
          exact congrArg Fin.succ (σ.injective (Fin.succ_injective n h))⟩
  have hf_succ : ∀ m : Fin n, f (Fin.succ m) = Fin.succ (σ m) := fun _ ↦ rfl
  rw [responderWeight_def, responderWeight_def]
  refine Finset.sum_bij (fun S _ ↦ S.map f)
    (fun S hS ↦ ?_) (fun S₁ _ S₂ _ h ↦ Finset.map_injective f h) (fun T hT ↦ ?_) (fun S hS ↦ ?_)
  · rw [Finset.mem_powerset] at hS ⊢
    intro k hk; rcases Finset.mem_map.mp hk with ⟨a, haS, rfl⟩
    obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp (hS haS)).1
    exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, Finset.mem_univ _⟩
  · rw [Finset.mem_powerset] at hT
    let S : Finset (Fin (n + 1)) :=
      ((Finset.univ : Finset (Fin (n + 1))).erase 0).filter fun a ↦ f a ∈ T
    refine ⟨S, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    dsimp only [S]
    ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true]
    refine ⟨fun ⟨a, ha, hk⟩ ↦ hk ▸ ha.2, fun hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp (hT hk)).1
    refine ⟨Fin.succ (σ.symm j), ⟨Fin.succ_ne_zero _, ?_⟩, ?_⟩
    · rw [hf_succ, Equiv.apply_symm_apply]; exact hk
    · simp only [hf_succ, Equiv.apply_symm_apply]
  · rw [Finset.card_map]; congr 1
    · congr 1
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have ha0 : a ≠ 0 :=
        (Finset.mem_erase.mp (Finset.mem_powerset.mp hS ha)).1
      obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero ha0
      simp [hf_succ, Fin.cons_succ]
    · refine Finset.prod_bij (fun a _ ↦ f a)
        (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
        (fun k hk ↦ ?_) (fun a ha ↦ ?_)
      · rw [Finset.mem_sdiff] at ha ⊢
        obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp ha.1).1
        refine ⟨Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, Finset.mem_univ _⟩, ?_⟩
        rw [Finset.mem_map]; rintro ⟨a', ha'S, heq⟩
        exact ha.2 (f.injective heq ▸ ha'S)
      · rw [Finset.mem_sdiff] at hk
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp hk.1).1
        refine ⟨Fin.succ (σ.symm j), Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
          ⟨Fin.succ_ne_zero _, Finset.mem_univ _⟩, fun hm ↦ hk.2 ?_⟩, ?_⟩
        · exact Finset.mem_map.mpr ⟨Fin.succ (σ.symm j), hm, by simp [hf_succ]⟩
        · simp [hf_succ]
      · rw [Finset.mem_sdiff] at ha
        obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp ha.1).1
        simp [hf_succ, Fin.cons_succ]

/-- Opponent-permutation invariance of `multiResponderSubgamePayoff K L s`. -/
theorem isOpponentPermInvariant_multiResponderSubgamePayoff {K L : ℕ} (s : Fin K → ℝ) :
    GameTheory.IsOpponentPermInvariant (multiResponderSubgamePayoff K L s) := by
  intro σ X opp
  simp only [multiResponderSubgamePayoff, responderPayoff_apply, Fin.cons_zero,
    responderWeight_finCons_perm]

private lemma responderWeight_const_opp {K n : ℕ} (X A : Fin K → ℝ) (i : Fin K) :
    ((n + 1 : ℕ) : ℝ) * responderWeight (Fin.cons X (fun _ : Fin n ↦ A)) 0 i =
      symmWeightFn (n + 1) (A i) := by
  have heq : responderWeight (Fin.cons X (fun _ : Fin n ↦ A)) 0 i =
      responderWeight (fun _ : Fin (n + 1) ↦ A) 0 i := by
    rw [← responderWeight_update_self (fun _ : Fin (n + 1) ↦ A) 0 X i]
    congr 1; ext k; refine Fin.cases ?_ ?_ k <;> simp
  rw [heq, responderWeight_const_eq A 0 i]

/-- Exact $j = 0$ mutant payoff formula in the $L$-player responder subgame. -/
theorem multiResponderSubgamePayoff_const {K L : ℕ} (hL : 2 ≤ L) (s X A : Fin K → ℝ) :
    multiResponderSubgamePayoff K L s X (fun _ ↦ A) =
      (1 / (L : ℝ)) * ∑ i : Fin K, X i * s i * symmWeightFn L (A i) := by
  have hL_succ : (L - 1) + 1 = L := Nat.sub_add_cancel (by omega : 1 ≤ L)
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  simp only [multiResponderSubgamePayoff, responderPayoff_apply, Fin.cons_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwL : (L : ℝ) * responderWeight (Fin.cons X (fun _ : Fin (L - 1) ↦ A)) 0 i =
      symmWeightFn L (A i) := by
    rw [← hL_succ]
    exact responderWeight_const_opp (n := L - 1) X A i
  calc
    s i * responderWeight (Fin.cons X fun _ ↦ A) 0 i * X i
      = (1 / (L : ℝ)) *
          (X i * s i * ((L : ℝ) * responderWeight (Fin.cons X fun _ ↦ A) 0 i)) := by
        field_simp [hL_ne]
    _ = (1 / (L : ℝ)) * (X i * s i * symmWeightFn L (A i)) := by rw [hwL]

private noncomputable def invaderWeightA1 (L : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (L - 1),
    (Nat.choose (L - 2) m : ℝ) * (1 / ((m : ℝ) + 2)) * x ^ m * (1 - x) ^ (L - 2 - m)

private noncomputable def invaderWeightB1 (L : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (L - 1),
    (Nat.choose (L - 2) m : ℝ) * (1 / ((m : ℝ) + 1)) * x ^ m * (1 - x) ^ (L - 2 - m)

private lemma invaderWeightB1_sub_A1_pos {L : ℕ} (hL : 2 ≤ L) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < invaderWeightB1 L x - invaderWeightA1 L x := by
  dsimp only [invaderWeightB1, invaderWeightA1]
  rw [← Finset.sum_sub_distrib]
  have hterm_nn : ∀ m ∈ Finset.range (L - 1),
      0 ≤ (Nat.choose (L - 2) m : ℝ) * (1 / ((m : ℝ) + 1)) * x ^ m * (1 - x) ^ (L - 2 - m) -
        (Nat.choose (L - 2) m : ℝ) * (1 / ((m : ℝ) + 2)) * x ^ m * (1 - x) ^ (L - 2 - m) := by
    intro m _
    have hdiff : 0 < 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
      rw [sub_pos]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hfac :
        (Nat.choose (L - 2) m : ℝ) * (1 / ((m : ℝ) + 1)) * x ^ m * (1 - x) ^ (L - 2 - m) -
          (Nat.choose (L - 2) m : ℝ) * (1 / ((m : ℝ) + 2)) * x ^ m * (1 - x) ^ (L - 2 - m) =
        (Nat.choose (L - 2) m : ℝ) * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) *
          x ^ m * (1 - x) ^ (L - 2 - m) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hdiff.le)
      (pow_nonneg hx.1 m)) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  by_cases hx1 : x = 1
  · subst hx1
    refine Finset.sum_pos' hterm_nn ⟨L - 2, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Nat.choose_self, Nat.cast_one, one_mul, one_pow, Nat.sub_self, pow_zero, mul_one,
      sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · refine Finset.sum_pos' hterm_nn ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero,
      Nat.cast_zero, zero_add, div_one, sub_pos]
    have h1x : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
    have hpow : 0 < (1 - x) ^ (L - 2) := pow_pos h1x _
    nlinarith

private lemma responderWeight_mutant_one {K L : ℕ} (hL : 2 ≤ L) (X A Y : Fin K → ℝ) (i : Fin K) :
    responderWeight (Fin.cons X (GameTheory.mutantOpponentProfile (L - 1) 1 A Y)) 0 i =
      Y i * invaderWeightA1 L (A i) + (1 - Y i) * invaderWeightB1 L (A i) := by
  set n : ℕ := L - 1
  have hn1 : 1 ≤ n := by omega
  let opp : Fin (n + 1) → Fin K → ℝ :=
    @Fin.cons n (fun _ ↦ Fin K → ℝ) X (GameTheory.mutantOpponentProfile n 1 A Y)
  let kLast : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hkLast_mem : kLast ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [kLast]; omega), Finset.mem_univ _⟩
  let E := ((Finset.univ : Finset (Fin (n + 1))).erase 0).erase kLast
  have hE_card : E.card = L - 2 := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ (0 : Fin (n + 1)))
    have h2 := Finset.card_erase_add_one hkLast_mem
    rw [Finset.card_univ, Fintype.card_fin] at h1
    dsimp only [E, n] at h1 h2 ⊢
    omega
  have hopp_kLast : opp kLast i = Y i := by
    have hk : kLast = Fin.succ ⟨n - 1, by omega⟩ := Fin.ext (by simp [kLast]; omega)
    dsimp only [opp]
    rw [hk, Fin.cons_succ, GameTheory.mutantOpponentProfile_apply]
    simp
  have hopp_other : ∀ m ∈ E, opp m i = A i := by
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    have hmk : m ≠ kLast := (Finset.mem_erase.mp hm).1
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hm0
    dsimp only [opp]
    rw [Fin.cons_succ, GameTheory.mutantOpponentProfile_apply]
    have hj : j.1 < n - 1 := by
      have hj1 : j.1 + 1 ≠ n := fun h ↦ hmk (Fin.ext h)
      have hj2 : j.1 < n := j.isLt
      omega
    simp [hj]
  change responderWeight opp 0 i = _
  rw [responderWeight_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.univ.erase (0 : Fin (n + 1))).powerset) (fun S ↦ kLast ∈ S)
    (fun S ↦ (1 / ((S.card : ℝ) + 1)) * (∏ m ∈ S, opp m i) *
      ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))) \ S, (1 - opp m i))
  rw [← hsplit]
  have hpart1 :
      (∑ S ∈ (Finset.univ.erase (0 : Fin (n + 1))).powerset.filter (fun S ↦ kLast ∈ S),
        (1 / ((S.card : ℝ) + 1)) * (∏ m ∈ S, opp m i) *
          ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))) \ S, (1 - opp m i)) =
      Y i * invaderWeightA1 L (A i) := by
    rw [show (∑ S ∈ (Finset.univ.erase (0 : Fin (n + 1))).powerset.filter (fun S ↦ kLast ∈ S), _) =
        ∑ T ∈ E.powerset,
          Y i * ((1 / ((T.card : ℝ) + 2)) * (∏ _m ∈ T, A i) * ∏ _m ∈ E \ T, (1 - A i)) from
      Finset.sum_bij (fun S _ ↦ S.erase kLast)
        (fun S hS ↦ by
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          intro m hm
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1, hS.1 (Finset.mem_erase.mp hm).2⟩)
        (fun S₁ hS₁ S₂ hS₂ heq ↦ by
          simp only [Finset.mem_filter] at hS₁ hS₂
          rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq])
        (fun T hT ↦ by
          rw [Finset.mem_powerset] at hT
          have hkT : kLast ∉ T := fun hk ↦ (Finset.mem_erase.mp (hT hk)).1 rfl
          refine ⟨insert kLast T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset hkLast_mem (hT.trans (Finset.erase_subset _ _))),
            Finset.mem_insert_self _ _⟩, Finset.erase_insert hkT⟩)
        (fun S hS ↦ by
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS
          have hcard : (S.card : ℝ) + 1 = ((S.erase kLast).card : ℝ) + 2 := by
            have := Finset.card_erase_add_one hS.2; push_cast [← this]; ring
          have hprod1 : (∏ m ∈ S, opp m i) = Y i * ∏ _m ∈ S.erase kLast, A i := by
            rw [← Finset.mul_prod_erase S _ hS.2, hopp_kLast]
            congr 1; exact Finset.prod_congr rfl fun m hm ↦ hopp_other m
              (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1, hS.1 (Finset.mem_erase.mp hm).2⟩)
          have hdiff_eq : (Finset.univ.erase (0 : Fin (n + 1))) \ S = E \ S.erase kLast := by
            ext m; simp only [Finset.mem_sdiff, Finset.mem_erase, E]
            by_cases hmk : m = kLast
            · subst hmk; simp [hS.2]
            · simp [hmk]
          have hprod2 : (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))) \ S, (1 - opp m i)) =
              ∏ _m ∈ E \ S.erase kLast, (1 - A i) := by
            rw [hdiff_eq]; exact Finset.prod_congr rfl fun m hm ↦ by
              rw [hopp_other m (Finset.mem_sdiff.mp hm).1]
          rw [hcard, hprod1, hprod2]; ring), ← Finset.mul_sum]
    congr 1
    dsimp only [invaderWeightA1]
    have hmaps : ∀ T ∈ E.powerset, T.card ∈ Finset.range (L - 1) := fun T hT ↦ by
      rw [Finset.mem_range]; have := Finset.card_le_card (Finset.mem_powerset.mp hT); omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfilt : (E.powerset.filter fun T ↦ T.card = m) = E.powersetCard m := by
      ext T; simp [Finset.mem_powersetCard, Finset.mem_powerset]
    rw [hfilt]
    have hconst : ∀ T ∈ E.powersetCard m,
        (1 / ((T.card : ℝ) + 2)) * (∏ _k ∈ T, A i) * (∏ _k ∈ E \ T, (1 - A i)) =
        (1 / ((m : ℝ) + 2)) * A i ^ m * (1 - A i) ^ (L - 2 - m) := by
      intro T hT; rw [Finset.mem_powersetCard] at hT
      rw [Finset.prod_const, Finset.prod_const, hT.2, Finset.card_sdiff_of_subset hT.1,
        hE_card, hT.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hE_card,
      nsmul_eq_mul]
    ring
  have hpart2 :
      (∑ S ∈ (Finset.univ.erase (0 : Fin (n + 1))).powerset.filter (fun S ↦ kLast ∉ S),
        (1 / ((S.card : ℝ) + 1)) * (∏ m ∈ S, opp m i) *
          ∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))) \ S, (1 - opp m i)) =
      (1 - Y i) * invaderWeightB1 L (A i) := by
    rw [show (∑ S ∈ (Finset.univ.erase (0 : Fin (n + 1))).powerset.filter (fun S ↦ kLast ∉ S), _) =
        ∑ T ∈ E.powerset,
          (1 - Y i) * ((1 / ((T.card : ℝ) + 1)) * (∏ _m ∈ T, A i) * ∏ _m ∈ E \ T, (1 - A i)) from
      Finset.sum_bij (fun S _ ↦ S)
        (fun S hS ↦ by
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          intro m hm; exact Finset.mem_erase.mpr ⟨fun hmk ↦ hS.2 (hmk ▸ hm), hS.1 hm⟩)
        (fun _ _ _ _ h ↦ h)
        (fun T hT ↦ by
          rw [Finset.mem_powerset] at hT
          exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (hT.trans (Finset.erase_subset _ _)), fun hk ↦ (Finset.mem_erase.mp (hT hk)).1 rfl⟩,
            rfl⟩)
        (fun S hS ↦ by
          simp only [Finset.mem_filter, Finset.mem_powerset] at hS
          have hS_E : S ⊆ E := fun m hm ↦ Finset.mem_erase.mpr ⟨fun hmk ↦ hS.2 (hmk ▸ hm), hS.1 hm⟩
          have hprod1 : (∏ m ∈ S, opp m i) = ∏ _m ∈ S, A i :=
            Finset.prod_congr rfl fun m hm ↦ hopp_other m (hS_E hm)
          have hdiff_eq : (Finset.univ.erase (0 : Fin (n + 1))) \ S = insert kLast (E \ S) := by
            ext m; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, E]
            by_cases hmk : m = kLast
            · subst hmk
              have hk0 : kLast ≠ 0 := Fin.ne_of_val_ne (show (n : ℕ) ≠ 0 by omega)
              simp [hS.2, hk0]
            · simp [hmk]
          have hk_not : kLast ∉ E \ S :=
            fun hk ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).1 rfl
          have hprod2 : (∏ m ∈ (Finset.univ.erase (0 : Fin (n + 1))) \ S, (1 - opp m i)) =
              (1 - Y i) * ∏ _m ∈ E \ S, (1 - A i) := by
            rw [hdiff_eq, Finset.prod_insert hk_not, hopp_kLast]
            congr 1; exact Finset.prod_congr rfl fun m hm ↦ by
              rw [hopp_other m (Finset.mem_sdiff.mp hm).1]
          rw [hprod1, hprod2]; ring), ← Finset.mul_sum]
    congr 1
    dsimp only [invaderWeightB1]
    have hmaps : ∀ T ∈ E.powerset, T.card ∈ Finset.range (L - 1) := fun T hT ↦ by
      rw [Finset.mem_range]; have := Finset.card_le_card (Finset.mem_powerset.mp hT); omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfilt : (E.powerset.filter fun T ↦ T.card = m) = E.powersetCard m := by
      ext T; simp [Finset.mem_powersetCard, Finset.mem_powerset]
    rw [hfilt]
    have hconst : ∀ T ∈ E.powersetCard m,
        (1 / ((T.card : ℝ) + 1)) * (∏ _k ∈ T, A i) * (∏ _k ∈ E \ T, (1 - A i)) =
        (1 / ((m : ℝ) + 1)) * A i ^ m * (1 - A i) ^ (L - 2 - m) := by
      intro T hT; rw [Finset.mem_powersetCard] at hT
      rw [Finset.prod_const, Finset.prod_const, hT.2, Finset.card_sdiff_of_subset hT.1,
        hE_card, hT.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hE_card,
      nsmul_eq_mul]
    ring
  rw [hpart1, hpart2]

private lemma invaderWeight_self_combo {K L : ℕ} (hL : 2 ≤ L) (A : Fin K → ℝ) (i : Fin K) :
    A i * invaderWeightA1 L (A i) + (1 - A i) * invaderWeightB1 L (A i) =
      symmWeightFn L (A i) / (L : ℝ) := by
  have h := responderWeight_mutant_one (L := L) hL A A A i
  have hm : GameTheory.mutantOpponentProfile (L - 1) 1 A A = fun _ ↦ A := by
    ext k; simp
  rw [hm] at h
  have hL_succ : (L - 1) + 1 = L := Nat.sub_add_cancel (by omega : 1 ≤ L)
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hcL : (L : ℝ) * responderWeight (Fin.cons A (fun _ : Fin (L - 1) ↦ A)) 0 i =
      symmWeightFn L (A i) := by
    rw [← hL_succ]
    exact responderWeight_const_opp (n := L - 1) A A i
  rw [← h, ← hcL]
  field_simp [hL_ne]

/-- Every constrained multiplayer ESS `Z` on `simplexSet K` in the $L$-player responder subgame
satisfies the complementarity equilibrium conditions `IsResponderESSProfile K L s Z`. -/
theorem isResponderESSProfile_of_isMultiplayerESSOn {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hmono : Monotone s) (hsK : 0 < s ⟨K - 1, by omega⟩) {Z : Fin K → ℝ}
    (hZ : GameTheory.IsMultiplayerESSOn (simplexSet K) (multiResponderSubgamePayoff K L s) Z) :
    IsResponderESSProfile K L s Z := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set iK : Fin K := ⟨K - 1, by omega⟩
  have hZ_nash : ∀ Y ∈ simplexSet K,
      multiResponderSubgamePayoff K L s Y (fun _ ↦ Z) ≤
        multiResponderSubgamePayoff K L s Z (fun _ ↦ Z) := fun _ hY ↦ hZ.payoff_le_zero hY
  have hZ_iK_pos : 0 < Z iK := by
    by_contra hle0
    have hZiK0 : Z iK = 0 := le_antisymm (not_lt.mp hle0) (hZ.mem.1 iK)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin K, 0 < Z j₀ := by
      by_contra hall; push Not at hall
      linarith [hZ.mem.2, Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦
        le_antisymm (hall i) (hZ.mem.1 i)]
    have hle := hZ_nash (Pi.single iK 1) (single_mem_simplexSet iK)
    rw [multiResponderSubgamePayoff_const hL, multiResponderSubgamePayoff_const hL] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hL_pos)
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hL_pos.ne', one_mul, one_mul] at hmul
    have hlhs : ∑ i : Fin K, (Pi.single iK (1 : ℝ) : Fin K → ℝ) i * s i * symmWeightFn L (Z i) =
        s iK * (L : ℝ) := by
      rw [Finset.sum_eq_single iK]
      · simp [hZiK0]
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hm; exact (hm (Finset.mem_univ iK)).elim
    have hstrict_j₀ : Z j₀ * s j₀ * symmWeightFn L (Z j₀) < Z j₀ * (s iK * (L : ℝ)) := by
      have hZj₀_mem : Z j₀ ∈ Set.Icc 0 1 := ⟨hZ.mem.1 j₀, apply_le_one_of_mem_subSimplex
        (simplexSet_subset_subSimplex K hZ.mem) j₀⟩
      have hf_lt : symmWeightFn L (Z j₀) < (L : ℝ) := by
        rw [← symmWeightFn_zero (L := L)]
        exact symmWeightFn_strictAntiOn hL ⟨le_rfl, zero_le_one⟩ hZj₀_mem hj₀
      have hle_s : s j₀ * symmWeightFn L (Z j₀) < s iK * (L : ℝ) := by
        calc
          s j₀ * symmWeightFn L (Z j₀) ≤ s iK * symmWeightFn L (Z j₀) :=
            mul_le_mul_of_nonneg_right (hmono (Nat.le_sub_one_of_lt j₀.isLt))
              (symmWeightFn_bounds hL hZj₀_mem).2.2.le
          _ < s iK * (L : ℝ) := mul_lt_mul_of_pos_left hf_lt hsK
      calc
        Z j₀ * s j₀ * symmWeightFn L (Z j₀) = Z j₀ * (s j₀ * symmWeightFn L (Z j₀)) := by ring
        _ < Z j₀ * (s iK * (L : ℝ)) := mul_lt_mul_of_pos_left hle_s hj₀
    have hrhs_strict : ∑ i : Fin K, Z i * s i * symmWeightFn L (Z i) < s iK * (L : ℝ) := by
      calc
        ∑ i : Fin K, Z i * s i * symmWeightFn L (Z i)
          < ∑ i : Fin K, Z i * (s iK * (L : ℝ)) :=
            Finset.sum_lt_sum (fun i _ ↦ by
              have hZi_mem : Z i ∈ Set.Icc 0 1 := ⟨hZ.mem.1 i, apply_le_one_of_mem_subSimplex
                (simplexSet_subset_subSimplex K hZ.mem) i⟩
              have hle_s : s i * symmWeightFn L (Z i) ≤ s iK * (L : ℝ) :=
                mul_le_mul (hmono (Nat.le_sub_one_of_lt i.isLt))
                  (symmWeightFn_bounds hL hZi_mem).2.1 (symmWeightFn_bounds hL hZi_mem).2.2.le
                  hsK.le
              calc
                Z i * s i * symmWeightFn L (Z i) = Z i * (s i * symmWeightFn L (Z i)) := by ring
                _ ≤ Z i * (s iK * (L : ℝ)) := mul_le_mul_of_nonneg_left hle_s (hZ.mem.1 i))
              ⟨j₀, Finset.mem_univ j₀, hstrict_j₀⟩
        _ = s iK * (L : ℝ) := by rw [← Finset.sum_mul, hZ.mem.2, one_mul]
    linarith
  have hsupp_le_iK : ∀ j : Fin K, 0 < Z j →
      s j * symmWeightFn L (Z j) ≤ s iK * symmWeightFn L (Z iK) := by
    intro j hZj_pos
    by_cases hjiK : j = iK
    · subst hjiK; exact le_rfl
    · set ε : ℝ := Z iK / 2
      have hε : 0 < ε := half_pos hZ_iK_pos
      let Y : Fin K → ℝ := Function.update (Function.update Z iK (Z iK - ε)) j (Z j + ε)
      have hY_mem : Y ∈ simplexSet K := by
        refine ⟨fun k ↦ ?_, ?_⟩
        · dsimp only [Y]
          by_cases hkj : k = j
          · subst hkj; simp; linarith
          · by_cases hkiK : k = iK
            · subst hkiK; simp [Ne.symm hjiK]; dsimp only [ε]; linarith
            · simp [hkj, hkiK, hZ.mem.1 k]
        · have h1 : ∑ x : Fin K, Function.update Z iK (Z iK - ε) x = (∑ x : Fin K, Z x) - ε := by
            rw [Finset.sum_update_of_mem (Finset.mem_univ iK),
              Finset.sdiff_singleton_eq_erase,
              ← Finset.add_sum_erase Finset.univ Z (Finset.mem_univ iK)]
            ring
          have h2 : ∑ x : Fin K, Y x =
              (∑ x : Fin K, Function.update Z iK (Z iK - ε) x) + ε := by
            dsimp only [Y]
            rw [Finset.sum_update_of_mem (Finset.mem_univ j),
              Finset.sdiff_singleton_eq_erase,
              ← Finset.add_sum_erase Finset.univ (Function.update Z iK (Z iK - ε))
                (Finset.mem_univ j)]
            simp only [Function.update_of_ne hjiK]
            ring
          linarith [hZ.mem.2]
      have hle := hZ_nash Y hY_mem
      rw [multiResponderSubgamePayoff_const hL, multiResponderSubgamePayoff_const hL] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hL_pos)
      rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hL_pos.ne', one_mul, one_mul] at hmul
      have hdiff : ∑ k : Fin K, (Y k - Z k) * (s k * symmWeightFn L (Z k)) ≤ 0 := by
        have hsum_eq : ∑ k : Fin K, (Y k - Z k) * (s k * symmWeightFn L (Z k)) =
            (∑ k : Fin K, Y k * s k * symmWeightFn L (Z k)) -
              ∑ k : Fin K, Z k * s k * symmWeightFn L (Z k) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        linarith
      have htwo : ∑ k : Fin K, (Y k - Z k) * (s k * symmWeightFn L (Z k)) =
          ε * (s j * symmWeightFn L (Z j) - s iK * symmWeightFn L (Z iK)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iK),
          ← Finset.add_sum_erase (Finset.univ.erase iK) _
            (Finset.mem_erase.mpr ⟨hjiK, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase iK).erase j,
            (Y k - Z k) * (s k * symmWeightFn L (Z k)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hkiK : k ≠ iK := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [Y, hkj, hkiK]
        rw [hrest]
        simp [Y, Ne.symm hjiK]
        ring
      rw [htwo] at hdiff
      nlinarith
  refine ⟨hZ.mem, fun _ ↦ hZ_iK_pos, fun _ i _ ↦ ?_⟩
  have hle_iK : s i * symmWeightFn L (Z i) ≤ s iK * symmWeightFn L (Z iK) := by
    have hle := hZ_nash (Pi.single i 1) (single_mem_simplexSet i)
    rw [multiResponderSubgamePayoff_const hL, multiResponderSubgamePayoff_const hL] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hL_pos)
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hL_pos.ne', one_mul, one_mul] at hmul
    rw [Finset.sum_eq_single i] at hmul
    · simp only [Pi.single_eq_same, one_mul] at hmul
      have hub : ∑ j : Fin K, Z j * s j * symmWeightFn L (Z j) ≤
          s iK * symmWeightFn L (Z iK) := by
        calc
          ∑ j : Fin K, Z j * s j * symmWeightFn L (Z j)
            ≤ ∑ j : Fin K, Z j * (s iK * symmWeightFn L (Z iK)) :=
              Finset.sum_le_sum fun j _ ↦ by
                by_cases hZj0 : Z j = 0
                · simp [hZj0]
                · have hZj_pos := lt_of_le_of_ne (hZ.mem.1 j) (Ne.symm hZj0)
                  calc
                    Z j * s j * symmWeightFn L (Z j) = Z j * (s j * symmWeightFn L (Z j)) := by ring
                    _ ≤ Z j * (s iK * symmWeightFn L (Z iK)) :=
                      mul_le_mul_of_nonneg_left (hsupp_le_iK j hZj_pos) (hZ.mem.1 j)
          _ = (∑ j : Fin K, Z j) * (s iK * symmWeightFn L (Z iK)) := (Finset.sum_mul _ _ _).symm
          _ = s iK * symmWeightFn L (Z iK) := by rw [hZ.mem.2, one_mul]
      exact hmul.trans hub
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  rcases eq_or_lt_of_le (hZ.mem.1 i) with hZi0 | hZi_pos
  · exact Or.inl ⟨hZi0.symm, hle_iK⟩
  · refine Or.inr ⟨hZi_pos, le_antisymm hle_iK ?_⟩
    by_contra hlt_iK
    have hlt_strict : s i * symmWeightFn L (Z i) < s iK * symmWeightFn L (Z iK) := not_le.mp hlt_iK
    have hsum_strict :
        ∑ j : Fin K, Z j * s j * symmWeightFn L (Z j) <
          ∑ j : Fin K, Z j * (s iK * symmWeightFn L (Z iK)) := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases hZj0 : Z j = 0
        · simp [hZj0]
        · have hZj_pos := lt_of_le_of_ne (hZ.mem.1 j) (Ne.symm hZj0)
          calc
            Z j * s j * symmWeightFn L (Z j) = Z j * (s j * symmWeightFn L (Z j)) := by ring
            _ ≤ Z j * (s iK * symmWeightFn L (Z iK)) :=
              mul_le_mul_of_nonneg_left (hsupp_le_iK j hZj_pos) (hZ.mem.1 j)
      · calc
          Z i * s i * symmWeightFn L (Z i) = Z i * (s i * symmWeightFn L (Z i)) := by ring
          _ < Z i * (s iK * symmWeightFn L (Z iK)) := mul_lt_mul_of_pos_left hlt_strict hZi_pos
    rw [← Finset.sum_mul, hZ.mem.2, one_mul] at hsum_strict
    have hle_iK2 := hZ_nash (Pi.single iK 1) (single_mem_simplexSet iK)
    rw [multiResponderSubgamePayoff_const hL, multiResponderSubgamePayoff_const hL] at hle_iK2
    have hmul_iK2 := mul_le_mul_of_nonneg_left hle_iK2 (le_of_lt hL_pos)
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hL_pos.ne', one_mul, one_mul] at hmul_iK2
    rw [Finset.sum_eq_single iK] at hmul_iK2
    · simp only [Pi.single_eq_same, one_mul] at hmul_iK2; linarith
    · intro k _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hm; exact (hm (Finset.mem_univ iK)).elim

private lemma responderESSProfile_level1_property {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s pStar : Fin K → ℝ} (hs0 : 0 ≤ s ⟨0, by omega⟩) (hmono : Monotone s)
    (hsK : 0 < s ⟨K - 1, by omega⟩) (hpStar : IsResponderESSProfile K L s pStar) :
    ∀ Y ∈ simplexSet K, Y ≠ pStar →
      multiResponderSubgamePayoff K L s Y (fun _ ↦ pStar) <
        multiResponderSubgamePayoff K L s pStar (fun _ ↦ pStar) ∨
      (multiResponderSubgamePayoff K L s Y (fun _ ↦ pStar) =
        multiResponderSubgamePayoff K L s pStar (fun _ ↦ pStar) ∧
       multiResponderSubgamePayoff K L s Y (GameTheory.mutantOpponentProfile (L - 1) 1 pStar Y) <
        multiResponderSubgamePayoff K L s pStar
          (GameTheory.mutantOpponentProfile (L - 1) 1 pStar Y)) := by
  have hK1 : 1 ≤ K := by omega
  set iK : Fin K := ⟨K - 1, by omega⟩
  have hsi_nn : ∀ i : Fin K, 0 ≤ s i := fun i ↦ hs0.trans (hmono (Nat.zero_le i.1))
  set C₀ := s iK * symmWeightFn L (pStar iK)
  have hpStar_iK_mem : pStar iK ∈ Set.Icc 0 1 := ⟨hpStar.1.1 iK, apply_le_one_of_mem_subSimplex
    (simplexSet_subset_subSimplex K hpStar.1) iK⟩
  have hC₀_pos : 0 < C₀ := mul_pos hsK (symmWeightFn_bounds hL hpStar_iK_mem).2.2
  have hpStar_val_le : ∀ i : Fin K, s i * symmWeightFn L (pStar i) ≤ C₀ := by
    intro i
    by_cases hlt : i.1 < K - 1
    · rcases hpStar.2.2 hK1 i hlt with ⟨_, hle⟩ | ⟨_, heq⟩
      · exact hle
      · exact heq.le
    · have hi : i = iK := Fin.ext (by have := i.isLt; dsimp only [iK]; omega)
      rw [hi]
  have hpStar_val_eq_of_pos : ∀ i : Fin K, 0 < pStar i → s i * symmWeightFn L (pStar i) = C₀ := by
    intro i hpi
    by_cases hlt : i.1 < K - 1
    · rcases hpStar.2.2 hK1 i hlt with ⟨h0, _⟩ | ⟨_, heq⟩
      · linarith
      · exact heq
    · have hi : i = iK := Fin.ext (by have := i.isLt; dsimp only [iK]; omega)
      rw [hi]
  have hpay0_le : ∀ Y ∈ simplexSet K,
      multiResponderSubgamePayoff K L s Y (fun _ ↦ pStar) ≤
        multiResponderSubgamePayoff K L s pStar (fun _ ↦ pStar) := by
    intro Y hY
    rw [multiResponderSubgamePayoff_const hL, multiResponderSubgamePayoff_const hL]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ∑ i : Fin K, Y i * s i * symmWeightFn L (pStar i)
        = ∑ i : Fin K, Y i * (s i * symmWeightFn L (pStar i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin K, Y i * C₀ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpStar_val_le i) (hY.1 i)
      _ = (∑ i : Fin K, Y i) * C₀ := (Finset.sum_mul _ _ _).symm
      _ = C₀ := by rw [hY.2, one_mul]
      _ = (∑ i : Fin K, pStar i) * C₀ := by rw [hpStar.1.2, one_mul]
      _ = ∑ i : Fin K, pStar i * C₀ := Finset.sum_mul _ _ _
      _ = ∑ i : Fin K, pStar i * s i * symmWeightFn L (pStar i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hpi : pStar i = 0
            · simp [hpi]
            · rw [mul_assoc, hpStar_val_eq_of_pos i (lt_of_le_of_ne (hpStar.1.1 i) (Ne.symm hpi))]
  intro Y hY hne
  rcases lt_or_eq_of_le (hpay0_le Y hY) with hlt0 | heq0
  · exact Or.inl hlt0
  · refine Or.inr ⟨heq0, ?_⟩
    have hsupp_Y : ∀ i : Fin K, 0 < Y i → s i * symmWeightFn L (pStar i) = C₀ := by
      intro i hYi
      by_contra hne_C
      have hlt_C : s i * symmWeightFn L (pStar i) < C₀ :=
        lt_of_le_of_ne (hpStar_val_le i) hne_C
      have hstrict :
          ∑ j : Fin K, Y j * (s j * symmWeightFn L (pStar j)) < ∑ j : Fin K, Y j * C₀ :=
        Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hpStar_val_le j) (hY.1 j))
          ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt_C hYi⟩
      rw [← Finset.sum_mul, hY.2, one_mul] at hstrict
      rw [multiResponderSubgamePayoff_const hL, multiResponderSubgamePayoff_const hL] at heq0
      have heq_sum : ∑ j : Fin K, Y j * (s j * symmWeightFn L (pStar j)) = C₀ := by
        have hp_sum : ∑ j : Fin K, pStar j * s j * symmWeightFn L (pStar j) = C₀ := by
          calc
            ∑ j : Fin K, pStar j * s j * symmWeightFn L (pStar j)
              = ∑ j : Fin K, pStar j * C₀ := Finset.sum_congr rfl fun j _ ↦ by
                  by_cases hpj : pStar j = 0
                  · simp [hpj]
                  · rw [mul_assoc,
                      hpStar_val_eq_of_pos j (lt_of_le_of_ne (hpStar.1.1 j) (Ne.symm hpj))]
            _ = (∑ j : Fin K, pStar j) * C₀ := (Finset.sum_mul _ _ _).symm
            _ = C₀ := by rw [hpStar.1.2, one_mul]
        have hmul_eq := mul_left_cancel₀ (by positivity : (1 / (L : ℝ)) ≠ 0) heq0
        rw [← hp_sum]
        convert hmul_eq using 2 with j
        ring
      linarith
    rw [← sub_pos]
    simp only [multiResponderSubgamePayoff, responderPayoff_apply, Fin.cons_zero,
      responderWeight_mutant_one hL]
    rw [← Finset.sum_sub_distrib]
    have hzero_comb :
        ∑ i : Fin K, s i * (pStar i - Y i) *
          (pStar i * invaderWeightA1 L (pStar i) +
            (1 - pStar i) * invaderWeightB1 L (pStar i)) = 0 := by
      calc
        ∑ i : Fin K, s i * (pStar i - Y i) *
            (pStar i * invaderWeightA1 L (pStar i) +
              (1 - pStar i) * invaderWeightB1 L (pStar i))
          = ∑ i : Fin K, (pStar i - Y i) * (C₀ / (L : ℝ)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [invaderWeight_self_combo hL]
              by_cases hpi : pStar i = 0
              · by_cases hYi : Y i = 0
                · simp [hpi, hYi]
                · have hC_eq := hsupp_Y i (lt_of_le_of_ne (hY.1 i) (Ne.symm hYi))
                  calc
                    s i * (pStar i - Y i) * (symmWeightFn L (pStar i) / (L : ℝ))
                      = (pStar i - Y i) * ((s i * symmWeightFn L (pStar i)) / (L : ℝ)) := by ring
                    _ = (pStar i - Y i) * (C₀ / (L : ℝ)) := by rw [hC_eq]
              · have hC_eq := hpStar_val_eq_of_pos i (lt_of_le_of_ne (hpStar.1.1 i) (Ne.symm hpi))
                calc
                  s i * (pStar i - Y i) * (symmWeightFn L (pStar i) / (L : ℝ))
                    = (pStar i - Y i) * ((s i * symmWeightFn L (pStar i)) / (L : ℝ)) := by ring
                  _ = (pStar i - Y i) * (C₀ / (L : ℝ)) := by rw [hC_eq]
        _ = ((∑ i : Fin K, pStar i) - ∑ i : Fin K, Y i) * (C₀ / (L : ℝ)) := by
            simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = 0 := by rw [hpStar.1.2, hY.2, sub_self, zero_mul]
    have hquad_eq :
        (∑ i : Fin K, (s i * (Y i * invaderWeightA1 L (pStar i) +
          (1 - Y i) * invaderWeightB1 L (pStar i)) * pStar i -
          s i * (Y i * invaderWeightA1 L (pStar i) +
          (1 - Y i) * invaderWeightB1 L (pStar i)) * Y i)) =
        ∑ i : Fin K, s i * (pStar i - Y i) ^ 2 *
          (invaderWeightB1 L (pStar i) - invaderWeightA1 L (pStar i)) := by
      rw [← sub_zero (∑ i : Fin K, _), ← hzero_comb, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad_eq]
    obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin K, pStar i₀ ≠ Y i₀ := by
      by_contra hall; push Not at hall; exact hne (funext fun i ↦ (hall i).symm)
    have hsi₀_pos : 0 < s i₀ := by
      by_cases hpi₀ : 0 < pStar i₀
      · have hC := hpStar_val_eq_of_pos i₀ hpi₀
        by_contra hle0
        have hs0_eq : s i₀ = 0 := le_antisymm (not_lt.mp hle0) (hsi_nn i₀)
        rw [hs0_eq, zero_mul] at hC; linarith
      · have hpi₀_eq : pStar i₀ = 0 := le_antisymm (not_lt.mp hpi₀) (hpStar.1.1 i₀)
        have hYi₀_pos : 0 < Y i₀ := lt_of_le_of_ne (hY.1 i₀) (fun h ↦ hi₀_ne (hpi₀_eq.trans h))
        have hC := hsupp_Y i₀ hYi₀_pos
        by_contra hle0
        have hs0_eq : s i₀ = 0 := le_antisymm (not_lt.mp hle0) (hsi_nn i₀)
        rw [hs0_eq, zero_mul] at hC; linarith
    have hp_i₀_mem : pStar i₀ ∈ Set.Icc 0 1 := ⟨hpStar.1.1 i₀, apply_le_one_of_mem_subSimplex
      (simplexSet_subset_subSimplex K hpStar.1) i₀⟩
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hp_i_mem : pStar i ∈ Set.Icc 0 1 := ⟨hpStar.1.1 i, apply_le_one_of_mem_subSimplex
        (simplexSet_subset_subSimplex K hpStar.1) i⟩
      exact mul_nonneg (mul_nonneg (hsi_nn i) (sq_nonneg _))
        (invaderWeightB1_sub_A1_pos hL hp_i_mem).le
    · exact mul_pos (mul_pos hsi₀_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀_ne)))
        (invaderWeightB1_sub_A1_pos hL hp_i₀_mem)

/-- **SI Theorem 2**: for $K \ge 2$, $L \ge 2$, and sorted offers
$0 \le s_0 \le \dots \le s_{K-1}$ with $s_{K-1} > 0$, the unique complementarity profile $p^*$
(`IsResponderESSProfile K L s p*`) is the **unique** constrained multiplayer evolutionarily stable
strategy on `simplexSet K` in the $L$-player responder subgame (with invasion transition index
$j \le 1$ against every alternative strategy $Y \ne p^*$). -/
theorem existsUnique_isMultiplayerESSOn_general {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs0 : 0 ≤ s ⟨0, by omega⟩) (hmono : Monotone s)
    (hsK : 0 < s ⟨K - 1, by omega⟩) :
    ∃! A : Fin K → ℝ,
      GameTheory.IsMultiplayerESSOn (simplexSet K) (multiResponderSubgamePayoff K L s) A := by
  have hL1 : 1 ≤ L - 1 := by omega
  obtain ⟨⟨pStar, hpStar, hpStar_uniq⟩, _⟩ :=
    existsUnique_isResponderESSProfile hK hL hs0 hmono hsK
  have hess_pStar : GameTheory.IsMultiplayerESSOn (simplexSet K)
      (multiResponderSubgamePayoff K L s) pStar :=
    GameTheory.isMultiplayerESSOn_of_level_le_one hL1 hpStar.1
      (responderESSProfile_level1_property hK hL hs0 hmono hsK hpStar)
  refine ⟨pStar, hess_pStar, fun Z hZ ↦ hpStar_uniq Z ?_⟩
  exact isResponderESSProfile_of_isMultiplayerESSOn hK hL hmono hsK hZ

/-- **Sharp level-$1$ characterization (`supplementary.tex` Theorem 2 boundary refinement)**:
for $K \ge 2$, $L \ge 2$, and sorted offers $0 \le s_0 \le \dots \le s_{K-1}$ with $s_{K-1} > 0$,
the unique multiplayer ESS $A$ attains **exact level $J = 1$** (`IsMultiplayerESSAtLevelOn ... 1`)
if and only if $s_{K-1} \le L \cdot s_{K-2}$ (when $s_{K-1} > L \cdot s_{K-2}$, $A = e_{K-1}$ is a
strict Nash equilibrium at exact level $J = 0$). -/
theorem isMultiplayerESSAtLevelOn_one_general_iff {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs0 : 0 ≤ s ⟨0, by omega⟩) (hmono : Monotone s)
    (hsK : 0 < s ⟨K - 1, by omega⟩) {A : Fin K → ℝ}
    (hA : GameTheory.IsMultiplayerESSOn (simplexSet K) (multiResponderSubgamePayoff K L s) A) :
    GameTheory.IsMultiplayerESSAtLevelOn (simplexSet K) (multiResponderSubgamePayoff K L s) 1 A ↔
      s ⟨K - 1, by omega⟩ ≤ (L : ℝ) * s ⟨K - 2, by omega⟩ := by
  have hK1 : 1 ≤ K := by omega
  have hL1 : 1 ≤ L - 1 := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set iK : Fin K := ⟨K - 1, by omega⟩
  set iK2 : Fin K := ⟨K - 2, by omega⟩
  have hA_prof : IsResponderESSProfile K L s A :=
    isResponderESSProfile_of_isMultiplayerESSOn hK hL hmono hsK hA
  have hA_iK_iff : A iK = 1 ↔ (L : ℝ) * s iK2 ≤ s iK :=
    (existsUnique_isResponderESSProfile hK hL hs0 hmono hsK).2 A hA_prof
  have hlevel1 := responderESSProfile_level1_property hK hL hs0 hmono hsK hA_prof
  constructor
  · intro hlvl1
    obtain ⟨Y, hY, hne, _, _, heq0⟩ := hlvl1.2.2
    have heq_const : multiResponderSubgamePayoff K L s Y (fun _ ↦ A) =
        multiResponderSubgamePayoff K L s A (fun _ ↦ A) := by
      simpa only [GameTheory.mutantOpponentProfile_zero] using heq0 0 zero_lt_one
    by_contra hgt
    push Not at hgt
    have hAiK1 : A iK = 1 := hA_iK_iff.mpr hgt.le
    have hA_other0 : ∀ i : Fin K, i ≠ iK → A i = 0 := by
      intro i hne_i
      by_contra hAi0
      have hAi_pos : 0 < A i := lt_of_le_of_ne (hA_prof.1.1 i) (Ne.symm hAi0)
      have hpair : A i + A iK ≤ ∑ j, A j := by
        rw [← Finset.sum_pair hne_i]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ ↦ hA_prof.1.1 j
      linarith [hA_prof.1.2]
    have hYiK_lt : Y iK < 1 := by
      by_contra hge1
      have hYiK1 : Y iK = 1 := le_antisymm (apply_le_one_of_mem_subSimplex
        (simplexSet_subset_subSimplex K hY) iK) (not_lt.mp hge1)
      apply hne; ext i
      by_cases hi : i = iK
      · rw [hi, hYiK1, hAiK1]
      · rw [hA_other0 i hi]
        by_contra hYi0
        have hYi_pos : 0 < Y i := lt_of_le_of_ne (hY.1 i) (Ne.symm hYi0)
        have hpair : Y i + Y iK ≤ ∑ j, Y j := by
          rw [← Finset.sum_pair hi]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hY.1 j
        linarith [hY.2]
    obtain ⟨j₀, hj₀_pos⟩ : ∃ j₀ : Fin K, j₀ ≠ iK ∧ 0 < Y j₀ := by
      by_contra hall; push Not at hall
      have hsum_eq : ∑ j : Fin K, Y j = Y iK := by
        rw [Finset.sum_eq_single iK]
        · intro j _ hne_j; exact le_antisymm (hall j hne_j) (hY.1 j)
        · intro hm; exact (hm (Finset.mem_univ iK)).elim
      linarith [hY.2]
    have hstrict : multiResponderSubgamePayoff K L s Y (fun _ ↦ A) <
        multiResponderSubgamePayoff K L s A (fun _ ↦ A) := by
      rw [multiResponderSubgamePayoff_const hL, multiResponderSubgamePayoff_const hL]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      have hrhs : ∑ i : Fin K, A i * s i * symmWeightFn L (A i) = s iK := by
        rw [Finset.sum_eq_single iK]
        · rw [hAiK1, symmWeightFn_one (by omega)]; ring
        · intro i _ hne_i; rw [hA_other0 i hne_i]; ring
        · intro hm; exact (hm (Finset.mem_univ iK)).elim
      rw [hrhs]
      calc
        ∑ i : Fin K, Y i * s i * symmWeightFn L (A i)
          < ∑ i : Fin K, Y i * s iK :=
            Finset.sum_lt_sum (fun i _ ↦ by
              by_cases hi : i = iK
              · rw [hi, hAiK1, symmWeightFn_one (by omega)]; ring_nf; exact le_rfl
              · rw [hA_other0 i hi, symmWeightFn_zero]
                have hsi_le2 : s i ≤ s iK2 := hmono (by
                  have hne_val : i.1 ≠ K - 1 := fun hv ↦ hi (Fin.ext hv)
                  change i.1 ≤ K - 2
                  have := i.isLt
                  omega)
                have hle_s : s i * (L : ℝ) ≤ s iK := by nlinarith
                calc
                  Y i * s i * (L : ℝ) = Y i * (s i * (L : ℝ)) := by ring
                  _ ≤ Y i * s iK := mul_le_mul_of_nonneg_left hle_s (hY.1 i))
              ⟨j₀, Finset.mem_univ j₀, by
                rw [hA_other0 j₀ hj₀_pos.1, symmWeightFn_zero]
                have hsi_le2 : s j₀ ≤ s iK2 := hmono (by
                  have hne_val : j₀.1 ≠ K - 1 := fun hv ↦ hj₀_pos.1 (Fin.ext hv)
                  change j₀.1 ≤ K - 2
                  have := j₀.isLt
                  omega)
                have hlt_s : s j₀ * (L : ℝ) < s iK := by nlinarith
                calc
                  Y j₀ * s j₀ * (L : ℝ) = Y j₀ * (s j₀ * (L : ℝ)) := by ring
                  _ < Y j₀ * s iK := mul_lt_mul_of_pos_left hlt_s hj₀_pos.2⟩
        _ = (∑ i : Fin K, Y i) * s iK := (Finset.sum_mul _ _ _).symm
        _ = s iK := by rw [hY.2, one_mul]
    linarith
  · intro hle
    let Y₀ : Fin K → ℝ := Pi.single iK2 1
    have hY₀_mem : Y₀ ∈ simplexSet K := single_mem_simplexSet iK2
    have hne_iK : iK2 ≠ iK := Fin.ne_of_val_ne (by dsimp [iK2, iK]; omega)
    have hY₀_ne : Y₀ ≠ A := by
      intro heq
      have h0 : Y₀ iK = 0 := by simp [Y₀, Pi.single_eq_of_ne hne_iK.symm]
      have hpos : 0 < A iK := hA_prof.2.1 hK1
      linarith [congr_fun heq iK]
    have htie_val : s iK2 * symmWeightFn L (A iK2) = s iK * symmWeightFn L (A iK) := by
      rcases hA_prof.2.2 hK1 iK2 (by dsimp [iK2]; omega) with ⟨h0, hle_iK⟩ | ⟨_, heq_iK⟩
      · rw [h0, symmWeightFn_zero] at hle_iK ⊢
        change s iK ≤ (L : ℝ) * s iK2 at hle
        by_cases heq_s : s iK = (L : ℝ) * s iK2
        · have hAiK1 : A iK = 1 := hA_iK_iff.mpr heq_s.ge
          rw [hAiK1, symmWeightFn_one (by omega)]
          nlinarith
        · have hlt_s : s iK < (L : ℝ) * s iK2 := lt_of_le_of_ne hle heq_s
          have hAiK_ne1 : A iK ≠ 1 := fun h1 ↦ not_le.mpr hlt_s (hA_iK_iff.mp h1)
          obtain ⟨j, hj_ne, hj_pos⟩ : ∃ j : Fin K, j ≠ iK ∧ 0 < A j := by
            by_contra hall; push Not at hall
            have hsum_eq : ∑ j : Fin K, A j = A iK := by
              rw [Finset.sum_eq_single iK]
              · intro j _ hne_j; exact le_antisymm (hall j hne_j) (hA_prof.1.1 j)
              · intro hm; exact (hm (Finset.mem_univ iK)).elim
            exact hAiK_ne1 (hsum_eq.symm.trans hA_prof.1.2)
          have hj_lt : j.1 < K - 1 := by
            have hne_val : j.1 ≠ K - 1 := fun hv ↦ hj_ne (Fin.ext hv)
            have := j.isLt
            omega
          rcases hA_prof.2.2 hK1 j hj_lt with ⟨hj0, _⟩ | ⟨_, heq_j⟩
          · exact absurd hj0 hj_pos.ne'
          · have hAj_mem : A j ∈ Set.Icc 0 1 := ⟨hA_prof.1.1 j, apply_le_one_of_mem_subSimplex
              (simplexSet_subset_subSimplex K hA_prof.1) j⟩
            have hfj_le : symmWeightFn L (A j) ≤ (L : ℝ) := (symmWeightFn_bounds hL hAj_mem).2.1
            have hsj_nn : 0 ≤ s j := le_trans hs0 (hmono (Nat.zero_le _))
            have hsj_le2 : s j ≤ s iK2 := hmono (by change j.1 ≤ K - 2; omega)
            have hprod_le : s j * symmWeightFn L (A j) ≤ s iK2 * (L : ℝ) :=
              mul_le_mul hsj_le2 hfj_le (symmWeightFn_bounds hL hAj_mem).2.2.le
                (le_trans hsj_nn hsj_le2)
            linarith
      · exact heq_iK
    have htie0 : multiResponderSubgamePayoff K L s Y₀ (fun _ ↦ A) =
        multiResponderSubgamePayoff K L s A (fun _ ↦ A) := by
      rw [multiResponderSubgamePayoff_const hL, multiResponderSubgamePayoff_const hL]
      congr 1
      have hlhs : ∑ i : Fin K, Y₀ i * s i * symmWeightFn L (A i) =
          s iK2 * symmWeightFn L (A iK2) := by
        rw [Finset.sum_eq_single iK2]
        · simp [Y₀]
        · intro i _ hne_i; simp [Y₀, Pi.single_eq_of_ne hne_i]
        · intro hm; exact (hm (Finset.mem_univ iK2)).elim
      have hrhs : ∑ i : Fin K, A i * s i * symmWeightFn L (A i) =
          s iK * symmWeightFn L (A iK) := by
        calc
          ∑ i : Fin K, A i * s i * symmWeightFn L (A i)
            = ∑ i : Fin K, A i * (s iK * symmWeightFn L (A iK)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                by_cases hAi0 : A i = 0
                · simp [hAi0]
                · by_cases hlt : i.1 < K - 1
                  · rcases hA_prof.2.2 hK1 i hlt with ⟨h0, _⟩ | ⟨_, heq⟩
                    · exact absurd h0 hAi0
                    · rw [← heq]; ring
                  · have hi : i = iK := Fin.ext (by dsimp [iK]; omega)
                    rw [hi]; ring
          _ = (∑ i : Fin K, A i) * (s iK * symmWeightFn L (A iK)) := (Finset.sum_mul _ _ _).symm
          _ = s iK * symmWeightFn L (A iK) := by rw [hA_prof.1.2, one_mul]
      rw [hlhs, hrhs, htie_val]
    have hlt1 : multiResponderSubgamePayoff K L s Y₀
        (GameTheory.mutantOpponentProfile (L - 1) 1 A Y₀) <
        multiResponderSubgamePayoff K L s A
          (GameTheory.mutantOpponentProfile (L - 1) 1 A Y₀) := by
      rcases hlevel1 Y₀ hY₀_mem hY₀_ne with hlt0 | ⟨_, hlt1⟩
      · linarith
      · exact hlt1
    refine ⟨hA_prof.1, fun Y hY hne ↦ ?_, Y₀, hY₀_mem, hY₀_ne, hL1, hlt1, fun i hi ↦ ?_⟩
    · rcases hlevel1 Y hY hne with hlt0 | ⟨heq0, hlt1'⟩
      · exact ⟨0, Nat.zero_le _, by simpa only [GameTheory.mutantOpponentProfile_zero] using hlt0,
          fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
      · exact ⟨1, le_min le_rfl hL1, hlt1', fun i hi ↦ by
          obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
          simpa only [GameTheory.mutantOpponentProfile_zero] using heq0⟩
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      simpa only [GameTheory.mutantOpponentProfile_zero] using htie0

/-- **Boundary counterexample to exact level $J = 1$ in SI Theorem 2 (`supplementary.tex` line
213)**: for $K = 2, L = 2$ and sorted offers $s = (1/4, 1) \in \mathrm{offerSet}\,2$ (where
$s_1 = 1 > 2 \cdot (1/4) = L \cdot s_0$), the unique multiplayer ESS $A = (0, 1)$ is a strict Nash
equilibrium at exact level $J = 0$, so `IsMultiplayerESSAtLevelOn ... 1 A` is false. -/
theorem twoByTwo_strictLevelZero_counterexample :
    let s : Fin 2 → ℝ := ![(1 / 4 : ℝ), 1]
    let A : Fin 2 → ℝ := ![0, 1]
    s ∈ offerSet 2 ∧
      GameTheory.IsMultiplayerESSAtLevelOn (simplexSet 2)
        (multiResponderSubgamePayoff 2 2 s) 0 A ∧
      ¬ GameTheory.IsMultiplayerESSAtLevelOn (simplexSet 2)
        (multiResponderSubgamePayoff 2 2 s) 1 A := by
  dsimp only
  set s : Fin 2 → ℝ := ![(1 / 4 : ℝ), 1]
  set A : Fin 2 → ℝ := ![0, 1]
  have hs_mem : s ∈ offerSet 2 := by
    rw [mem_offerSet_iff]; intro i; fin_cases i <;> norm_num [s]
  have hA_mem : A ∈ simplexSet 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [A], by rw [Fin.sum_univ_two]; norm_num [A]⟩
  have hY0_mem : (![1, 0] : Fin 2 → ℝ) ∈ simplexSet 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  have hstrict0 : ∀ Y ∈ simplexSet 2, Y ≠ A →
      multiResponderSubgamePayoff 2 2 s Y (fun _ ↦ A) <
        multiResponderSubgamePayoff 2 2 s A (fun _ ↦ A) := by
    intro Y hY hne
    rw [multiResponderSubgamePayoff_const (by omega), multiResponderSubgamePayoff_const (by omega),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [s, A, Matrix.cons_val_zero, Matrix.cons_val_one, symmWeightFn_zero,
      symmWeightFn_one (by omega : 1 ≤ 2), Nat.cast_ofNat]
    have hY0_pos : 0 < Y 0 := by
      by_contra hle0
      have hY0 : Y 0 = 0 := le_antisymm (not_lt.mp hle0) (hY.1 0)
      have hY1 : Y 1 = 1 := by
        have hsum := hY.2; rw [Fin.sum_univ_two] at hsum; linarith
      apply hne; ext i
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, A, Matrix.cons_val_zero, Matrix.cons_val_one, hY0, hY1]
    have hsum := hY.2; rw [Fin.sum_univ_two] at hsum
    linarith
  have hlevel0 : GameTheory.IsMultiplayerESSAtLevelOn (simplexSet 2)
      (multiResponderSubgamePayoff 2 2 s) 0 A := by
    refine ⟨hA_mem, fun Y hY hne ↦ ⟨0, le_rfl,
      by simpa only [GameTheory.mutantOpponentProfile_zero] using hstrict0 Y hY hne,
      fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩,
      ![1, 0], hY0_mem, fun h ↦ by have := congr_fun h 0; simp [A] at this, Nat.zero_le _,
      by simpa only [GameTheory.mutantOpponentProfile_zero] using
        hstrict0 _ hY0_mem (fun h ↦ by have := congr_fun h 0; simp [A] at this),
      fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  have hnot1 : ¬ GameTheory.IsMultiplayerESSAtLevelOn (simplexSet 2)
      (multiResponderSubgamePayoff 2 2 s) 1 A := by
    intro hlevel1
    have h01 := hlevel0.level_unique hlevel1
    omega
  exact ⟨hs_mem, hlevel0, hnot1⟩

end MultiplayerESSTheorem

/-! ### Permutation-Equivariant Lift to Unsorted Offer Profiles and Contingent ESS Strategy -/

section UnsortedMultiplayerESS

private lemma simplexSet_comp_perm_iff {K : ℕ} (π : Equiv.Perm (Fin K)) (A : Fin K → ℝ) :
    (A ∘ π) ∈ simplexSet K ↔ A ∈ simplexSet K := by
  simp only [mem_simplexSet_iff, Function.comp_apply]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ ⟨fun i ↦ ?_, ?_⟩, fun ⟨hnn, hsum⟩ ↦ ⟨fun j ↦ hnn (π j), ?_⟩⟩
  · simpa only [Equiv.apply_symm_apply] using hnn (π.symm i)
  · rwa [← Equiv.sum_comp π A]
  · rwa [Equiv.sum_comp π A]

private lemma multiResponderSubgamePayoff_comp_perm {K L : ℕ} (π : Equiv.Perm (Fin K))
    (s X : Fin K → ℝ) (opp : Fin (L - 1) → Fin K → ℝ) :
    multiResponderSubgamePayoff K L (s ∘ π) (X ∘ π) (fun m ↦ opp m ∘ π) =
      multiResponderSubgamePayoff K L s X opp := by
  have hcons :
      @Fin.cons (L - 1) (fun _ ↦ Fin K → ℝ) (X ∘ π) (fun m ↦ opp m ∘ π) =
        fun l : Fin (L - 1 + 1) ↦ (@Fin.cons (L - 1) (fun _ ↦ Fin K → ℝ) X opp l) ∘ π := by
    ext l j; refine Fin.cases ?_ ?_ l <;> simp
  have hw : ∀ j : Fin K,
      responderWeight (Fin.cons (X ∘ π) (fun m ↦ opp m ∘ π)) 0 j =
        responderWeight (Fin.cons X opp) 0 (π j) := fun j ↦ by
    change responderWeight (@Fin.cons (L - 1) (fun _ ↦ Fin K → ℝ) (X ∘ π) (fun m ↦ opp m ∘ π)) 0 j =
      responderWeight (@Fin.cons (L - 1) (fun _ ↦ Fin K → ℝ) X opp) 0 (π j)
    rw [hcons, responderWeight_def, responderWeight_def]
    rfl
  simp only [multiResponderSubgamePayoff, responderPayoff_apply, Fin.cons_zero, hw,
    Function.comp_apply]
  exact Equiv.sum_comp π fun i ↦ s i * responderWeight (Fin.cons X opp) 0 i * X i

private lemma isMultiplayerESSOn_comp_perm_iff {K L : ℕ} (π : Equiv.Perm (Fin K))
    (s A : Fin K → ℝ) :
    GameTheory.IsMultiplayerESSOn (simplexSet K)
      (multiResponderSubgamePayoff K L (s ∘ π)) (A ∘ π) ↔
    GameTheory.IsMultiplayerESSOn (simplexSet K)
      (multiResponderSubgamePayoff K L s) A := by
  have hmut : ∀ (j : ℕ) (Y : Fin K → ℝ),
      GameTheory.mutantOpponentProfile (L - 1) j (A ∘ π) (Y ∘ π) =
        fun m ↦ GameTheory.mutantOpponentProfile (L - 1) j A Y m ∘ π := by
    intro j Y; ext m k; simp only [GameTheory.mutantOpponentProfile_apply, Function.comp_apply]
    split_ifs <;> rfl
  have hagainst : ∀ Y : Fin K → ℝ,
      GameTheory.IsMultiplayerESSAgainst (multiResponderSubgamePayoff K L (s ∘ π))
        (A ∘ π) (Y ∘ π) ↔
      GameTheory.IsMultiplayerESSAgainst (multiResponderSubgamePayoff K L s) A Y := by
    intro Y
    simp only [GameTheory.isMultiplayerESSAgainst_iff, hmut, multiResponderSubgamePayoff_comp_perm]
  rw [GameTheory.isMultiplayerESSOn_iff, GameTheory.isMultiplayerESSOn_iff,
    simplexSet_comp_perm_iff]
  refine ⟨fun ⟨hmem, hall⟩ ↦ ⟨hmem, fun Y hY hne ↦ ?_⟩,
    fun ⟨hmem, hall⟩ ↦ ⟨hmem, fun Z hZ hne ↦ ?_⟩⟩
  · refine (hagainst Y).mp (hall (Y ∘ π) ((simplexSet_comp_perm_iff π Y).mpr hY) ?_)
    intro heq; apply hne; ext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congr_fun heq (π.symm i)
  · have hZ_eq : Z = (Z ∘ π.symm) ∘ π := by
      ext j; simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hZ_eq]
    refine (hagainst (Z ∘ π.symm)).mpr (hall (Z ∘ π.symm)
      ((simplexSet_comp_perm_iff π.symm Z).mpr hZ) ?_)
    intro heq; apply hne; rw [hZ_eq, heq]

/-- **Unsorted SI Theorem 2**: for $K \ge 2$, $L \ge 2$, and any (not necessarily sorted) offer
profile $s \in [0, 1]^K$ with $s \ne 0$, there exists a **unique** constrained multiplayer
evolutionarily stable strategy on `simplexSet K` in the $L$-player responder subgame. -/
theorem existsUnique_isMultiplayerESSOn_offerSet {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs : s ∈ offerSet K) (hne : s ≠ 0) :
    ∃! A : Fin K → ℝ,
      GameTheory.IsMultiplayerESSOn (simplexSet K) (multiResponderSubgamePayoff K L s) A := by
  set π := Tuple.sort s
  have hmono : Monotone (s ∘ π) := Tuple.monotone_sort s
  have hs0 : 0 ≤ (s ∘ π) ⟨0, by omega⟩ := (mem_offerSet_iff.mp hs _).1
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin K, s i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hi₀_pos : 0 < s i₀ := lt_of_le_of_ne (mem_offerSet_iff.mp hs i₀).1 hi₀_ne.symm
  have hsK : 0 < (s ∘ π) ⟨K - 1, by omega⟩ := by
    have hle : (s ∘ π) (π.symm i₀) ≤ (s ∘ π) ⟨K - 1, by omega⟩ :=
      hmono (Nat.le_sub_one_of_lt (π.symm i₀).isLt)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hle ⊢
    exact hi₀_pos.trans_le hle
  obtain ⟨B, hB, hB_uniq⟩ := existsUnique_isMultiplayerESSOn_general hK hL hs0 hmono hsK
  have hcomp_symm : (B ∘ π.symm) ∘ π = B := by
    ext j; simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hB' : GameTheory.IsMultiplayerESSOn (simplexSet K)
      (multiResponderSubgamePayoff K L (s ∘ π)) ((B ∘ π.symm) ∘ π) := by
    rwa [hcomp_symm]
  refine ⟨B ∘ π.symm, (isMultiplayerESSOn_comp_perm_iff π s (B ∘ π.symm)).mp hB', fun Z hZ ↦ ?_⟩
  have hZπ : Z ∘ π = B := hB_uniq (Z ∘ π) ((isMultiplayerESSOn_comp_perm_iff π s Z).mpr hZ)
  ext i
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congr_fun hZπ (π.symm i)

/-- **Complementarity characterization of the unsorted multiplayer ESS**: for $K \ge 2$, $L \ge 2$,
and $s \in [0, 1]^K$ with $s \ne 0$, a strategy $A : \mathrm{Fin}\,K \to \mathbb{R}$ is a
constrained multiplayer ESS on `simplexSet K` if and only if $A \in \mathrm{simplexSet}\,K$ and
there exists $C > 0$ such that for every $i$, either $A_i = 0$ and $s_i f(0) \le C$, or $A_i > 0$
and $s_i f(A_i) = C$. -/
theorem isMultiplayerESSOn_offerSet_iff {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs : s ∈ offerSet K) (hne : s ≠ 0) {A : Fin K → ℝ} :
    GameTheory.IsMultiplayerESSOn (simplexSet K) (multiResponderSubgamePayoff K L s) A ↔
      A ∈ simplexSet K ∧
        ∃ C : ℝ, 0 < C ∧ ∀ i : Fin K,
          (A i = 0 ∧ s i * symmWeightFn L 0 ≤ C) ∨
          (0 < A i ∧ s i * symmWeightFn L (A i) = C) := by
  have hK1 : 1 ≤ K := by omega
  have hL1 : 1 ≤ L - 1 := by omega
  set π := Tuple.sort s
  have hmono : Monotone (s ∘ π) := Tuple.monotone_sort s
  have hs0 : 0 ≤ (s ∘ π) ⟨0, by omega⟩ := (mem_offerSet_iff.mp hs _).1
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin K, s i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hi₀_pos : 0 < s i₀ := lt_of_le_of_ne (mem_offerSet_iff.mp hs i₀).1 hi₀_ne.symm
  set jK : Fin K := ⟨K - 1, by omega⟩
  have hsK : 0 < (s ∘ π) jK := by
    have hle : (s ∘ π) (π.symm i₀) ≤ (s ∘ π) jK :=
      hmono (Nat.le_sub_one_of_lt (π.symm i₀).isLt)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hle ⊢
    exact hi₀_pos.trans_le hle
  rw [← isMultiplayerESSOn_comp_perm_iff π s A]
  constructor
  · intro hAπ
    have hprof : IsResponderESSProfile K L (s ∘ π) (A ∘ π) :=
      isResponderESSProfile_of_isMultiplayerESSOn hK hL hmono hsK hAπ
    have hAjK_mem : (A ∘ π) jK ∈ Set.Icc 0 1 :=
      ⟨hprof.1.1 jK, apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex K hprof.1) jK⟩
    set C := (s ∘ π) jK * symmWeightFn L ((A ∘ π) jK)
    have hC_pos : 0 < C := mul_pos hsK (symmWeightFn_bounds hL hAjK_mem).2.2
    refine ⟨(simplexSet_comp_perm_iff π A).mp hprof.1, C, hC_pos, fun i ↦ ?_⟩
    set j := π.symm i
    have hπj : π j = i := Equiv.apply_symm_apply π i
    by_cases hlt : j.1 < K - 1
    · rcases hprof.2.2 hK1 j hlt with ⟨h0, hle⟩ | ⟨hpos, heq⟩
      · simp only [Function.comp_apply, hπj] at h0 hle
        rw [h0] at hle
        exact Or.inl ⟨h0, hle⟩
      · simp only [Function.comp_apply, hπj] at hpos heq
        exact Or.inr ⟨hpos, heq⟩
    · have hj_eq : j = jK := Fin.ext (by have := j.isLt; dsimp [jK]; omega)
      have hpos : 0 < (A ∘ π) jK := hprof.2.1 hK1
      have heq : (s ∘ π) jK * symmWeightFn L ((A ∘ π) jK) = C := rfl
      rw [← hj_eq] at hpos heq
      simp only [Function.comp_apply, hπj] at hpos heq
      exact Or.inr ⟨hpos, heq⟩
  · rintro ⟨hA_mem, C, hC_pos, hcond⟩
    have hAπ_mem : (A ∘ π) ∈ simplexSet K := (simplexSet_comp_perm_iff π A).mpr hA_mem
    have hAjK_pos : 0 < (A ∘ π) jK := by
      rcases hcond (π jK) with ⟨h0, hle_C⟩ | ⟨hpos, _⟩
      · exfalso
        obtain ⟨j₁, hj₁_pos⟩ : ∃ j₁ : Fin K, 0 < (A ∘ π) j₁ := by
          by_contra hall; push Not at hall
          linarith [hAπ_mem.2, Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦
            le_antisymm (hall j) (hAπ_mem.1 j)]
        rcases hcond (π j₁) with ⟨h0_1, _⟩ | ⟨_, heq_1⟩
        · exact absurd h0_1 hj₁_pos.ne'
        · have hj₁_mem : (A ∘ π) j₁ ∈ Set.Icc 0 1 :=
            ⟨hAπ_mem.1 j₁,
              apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex K hAπ_mem) j₁⟩
          have hf_pos := (symmWeightFn_bounds hL hj₁_mem).2.2
          have hsj₁_pos : 0 < s (π j₁) := by
            by_contra hle0
            have hs0_eq : s (π j₁) = 0 := le_antisymm (not_lt.mp hle0) (mem_offerSet_iff.mp hs _).1
            rw [hs0_eq, zero_mul] at heq_1; linarith
          have hf_lt : symmWeightFn L ((A ∘ π) j₁) < symmWeightFn L 0 :=
            symmWeightFn_strictAntiOn hL ⟨le_rfl, zero_le_one⟩ hj₁_mem hj₁_pos
          have hs_le : s (π j₁) ≤ s (π jK) := hmono (Nat.le_sub_one_of_lt j₁.isLt)
          have h1 : C < s (π j₁) * symmWeightFn L 0 := by
            rw [← heq_1]; exact mul_lt_mul_of_pos_left hf_lt hsj₁_pos
          have h2 : s (π j₁) * symmWeightFn L 0 ≤ s (π jK) * symmWeightFn L 0 :=
            mul_le_mul_of_nonneg_right hs_le (by rw [symmWeightFn_zero]; positivity)
          linarith
      · exact hpos
    have hC_eq : C = (s ∘ π) jK * symmWeightFn L ((A ∘ π) jK) := by
      rcases hcond (π jK) with ⟨h0, _⟩ | ⟨_, heq⟩
      · exact absurd h0 hAjK_pos.ne'
      · exact heq.symm
    have hprof : IsResponderESSProfile K L (s ∘ π) (A ∘ π) := by
      refine ⟨hAπ_mem, fun _ ↦ hAjK_pos, fun _ j _ ↦ ?_⟩
      change ((A ∘ π) j = 0 ∧ (s ∘ π) j * symmWeightFn L ((A ∘ π) j) ≤
          (s ∘ π) jK * symmWeightFn L ((A ∘ π) jK)) ∨
        (0 < (A ∘ π) j ∧ (s ∘ π) j * symmWeightFn L ((A ∘ π) j) =
          (s ∘ π) jK * symmWeightFn L ((A ∘ π) jK))
      rw [← hC_eq]
      rcases hcond (π j) with ⟨h0, hle⟩ | ⟨hpos, heq⟩
      · refine Or.inl ⟨h0, ?_⟩
        simpa only [Function.comp_apply, h0] using hle
      · exact Or.inr ⟨hpos, heq⟩
    exact GameTheory.isMultiplayerESSOn_of_level_le_one hL1 hAπ_mem
      (responderESSProfile_level1_property hK hL hs0 hmono hsK hprof)

/-- Unique responder multiplayer ESS probability vector $p^*(s) \in \Delta_K$ for $K \ge 2$,
$L \ge 2$, and $s \in [0, 1]^K \setminus \{0\}$ (defaulting to pure rejection `0` when $s = 0$ or
outside the multi-player domain). -/
noncomputable def responderESSVector (K L : ℕ) (s : Fin K → ℝ) : Fin K → ℝ :=
  @dite (Fin K → ℝ) (2 ≤ K ∧ 2 ≤ L ∧ s ∈ offerSet K ∧ s ≠ 0) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_isMultiplayerESSOn_offerSet h.1 h.2.1 h.2.2.1 h.2.2.2))
    (fun _ ↦ 0)

/-- Definitional equality for `responderESSVector`. -/
theorem responderESSVector_def (K L : ℕ) (s : Fin K → ℝ) :
    responderESSVector K L s =
      @dite (Fin K → ℝ) (2 ≤ K ∧ 2 ≤ L ∧ s ∈ offerSet K ∧ s ≠ 0) (Classical.propDecidable _)
        (fun h ↦
          Classical.choose (existsUnique_isMultiplayerESSOn_offerSet h.1 h.2.1 h.2.2.1 h.2.2.2))
        (fun _ ↦ 0) := rfl

@[simp]
theorem responderESSVector_zero (K L : ℕ) : responderESSVector K L 0 = 0 := by
  rw [responderESSVector_def]
  split_ifs with h
  · exact (h.2.2.2 rfl).elim
  · rfl

/-- For $K \ge 2$, $L \ge 2$, and $s \in [0, 1]^K \setminus \{0\}$, `responderESSVector K L s` is a
constrained multiplayer ESS on `simplexSet K`. -/
theorem isMultiplayerESSOn_responderESSVector {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs : s ∈ offerSet K) (hne : s ≠ 0) :
    GameTheory.IsMultiplayerESSOn (simplexSet K) (multiResponderSubgamePayoff K L s)
      (responderESSVector K L s) := by
  rw [responderESSVector_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_isMultiplayerESSOn_offerSet hK hL hs hne)).1
  · exact (h ⟨hK, hL, hs, hne⟩).elim

/-- Uniqueness characterization: for $K \ge 2$, $L \ge 2$, and $s \in [0, 1]^K \setminus \{0\}$,
any multiplayer ESS $A$ on `simplexSet K` equals `responderESSVector K L s`. -/
theorem eq_responderESSVector_of_isMultiplayerESSOn {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs : s ∈ offerSet K) (hne : s ≠ 0) {A : Fin K → ℝ}
    (hA : GameTheory.IsMultiplayerESSOn (simplexSet K) (multiResponderSubgamePayoff K L s) A) :
    A = responderESSVector K L s := by
  rw [responderESSVector_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_isMultiplayerESSOn_offerSet hK hL hs hne)).2 A hA
  · exact (h ⟨hK, hL, hs, hne⟩).elim

/-- Membership of `responderESSVector K L s` in `simplexSet K` for nonzero $s \in [0, 1]^K$. -/
theorem responderESSVector_mem_simplexSet {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs : s ∈ offerSet K) (hne : s ≠ 0) :
    responderESSVector K L s ∈ simplexSet K :=
  (isMultiplayerESSOn_responderESSVector hK hL hs hne).mem

/-- Common marginal responder weight $C(s) = \sum_i p_i^*(s)\, s_i\, f(p_i^*(s))$ at the responder
multiplayer ESS `responderESSVector K L s`. -/
noncomputable def responderESSConstant (K L : ℕ) (s : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K,
    responderESSVector K L s i * (s i * symmWeightFn L (responderESSVector K L s i))

/-- Definitional equality for `responderESSConstant`. -/
theorem responderESSConstant_def (K L : ℕ) (s : Fin K → ℝ) :
    responderESSConstant K L s =
      ∑ i : Fin K,
        responderESSVector K L s i * (s i * symmWeightFn L (responderESSVector K L s i)) := rfl

/-- Exact complementarity equations for `responderESSVector K L s` and `responderESSConstant K L s`
on any nonzero offer profile $s \in [0, 1]^K$. -/
theorem responderESSVector_complementarity {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs : s ∈ offerSet K) (hne : s ≠ 0) :
    0 < responderESSConstant K L s ∧
      ∀ i : Fin K,
        (responderESSVector K L s i = 0 ∧ s i * symmWeightFn L 0 ≤ responderESSConstant K L s) ∨
        (0 < responderESSVector K L s i ∧
          s i * symmWeightFn L (responderESSVector K L s i) = responderESSConstant K L s) := by
  obtain ⟨hp_mem, C, hC_pos, hcond⟩ :=
    (isMultiplayerESSOn_offerSet_iff hK hL hs hne).mp
      (isMultiplayerESSOn_responderESSVector hK hL hs hne)
  have hC_eq : responderESSConstant K L s = C := by
    rw [responderESSConstant_def,
      show (∑ i : Fin K,
          responderESSVector K L s i * (s i * symmWeightFn L (responderESSVector K L s i))) =
        ∑ i : Fin K, responderESSVector K L s i * C from
        Finset.sum_congr rfl fun i _ ↦ by
          rcases hcond i with ⟨h0, _⟩ | ⟨_, heq⟩
          · simp [h0]
          · rw [heq],
      ← Finset.sum_mul, hp_mem.2, one_mul]
  rw [hC_eq]
  exact ⟨hC_pos, hcond⟩

/-- Under any symmetric positive offer profile `fun _ ↦ c` ($c \in (0, 1]$), the unique responder
multiplayer ESS assigns uniform probability $1 / K$ to every proposer. -/
theorem responderESSVector_const {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    responderESSVector K L (fun _ ↦ c) = fun _ ↦ 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hs_mem : (fun _ : Fin K ↦ c) ∈ offerSet K :=
    mem_offerSet_iff.mpr fun _ ↦ ⟨hc0.le, hc1⟩
  have hs_ne : (fun _ : Fin K ↦ c) ≠ 0 := by
    intro h0; exact hc0.ne' (congr_fun h0 ⟨0, by omega⟩)
  have hunif_mem : (fun _ : Fin K ↦ 1 / (K : ℝ)) ∈ simplexSet K := by
    refine ⟨fun _ ↦ by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hK_pos.ne']
  have h1K_Icc : 1 / (K : ℝ) ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast (by omega : 1 ≤ K))⟩
  have hC_pos : 0 < c * symmWeightFn L (1 / (K : ℝ)) :=
    mul_pos hc0 (symmWeightFn_bounds hL h1K_Icc).2.2
  have hess : GameTheory.IsMultiplayerESSOn (simplexSet K)
      (multiResponderSubgamePayoff K L (fun _ ↦ c)) (fun _ ↦ 1 / (K : ℝ)) :=
    (isMultiplayerESSOn_offerSet_iff hK hL hs_mem hs_ne).mpr
      ⟨hunif_mem, c * symmWeightFn L (1 / (K : ℝ)), hC_pos,
        fun _ ↦ Or.inr ⟨by positivity, rfl⟩⟩
  exact (eq_responderESSVector_of_isMultiplayerESSOn hK hL hs_mem hs_ne hess).symm

/-- Contingent responder strategy $\sigma_{\mathrm{ESS}}(s)$ in which all $L$ responders play
`responderESSVector K L s` on every subgame $s \in [0, 1]^K$. -/
noncomputable def responderESSContingentStrategy (K L : ℕ) (s : Fin K → ℝ) :
    Fin L → Fin K → ℝ :=
  fun _ ↦ responderESSVector K L s

/-- Definitional equality for `responderESSContingentStrategy`. -/
theorem responderESSContingentStrategy_def (K L : ℕ) (s : Fin K → ℝ) :
    responderESSContingentStrategy K L s = fun _ ↦ responderESSVector K L s := rfl

@[simp, grind =]
theorem responderESSContingentStrategy_apply (K L : ℕ) (s : Fin K → ℝ) (l : Fin L) :
    responderESSContingentStrategy K L s l = responderESSVector K L s := rfl

/-- For $K \ge 2$, $L \ge 2$, and every $s \in [0, 1]^K$, all $L$ responders playing
`responderESSVector K L s` forms a responder subgame Nash equilibrium (allowing rejection). -/
theorem isResponderSubgameNashWithReject_responderESSContingentStrategy {K L : ℕ}
    (hK : 2 ≤ K) (hL : 2 ≤ L) {s : Fin K → ℝ} (hs : s ∈ offerSet K) :
    IsResponderSubgameNashWithReject s (responderESSContingentStrategy K L s) := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [isResponderSubgameNashWithReject_zero_iff, mem_responderSubStrategySet_iff]
    intro l
    simp only [responderESSContingentStrategy_apply, responderESSVector_zero]
    exact zero_mem_subSimplex K
  · obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : Fin K, s i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hs0 (funext hall)
    have hi₀_pos : 0 < s i₀ := lt_of_le_of_ne (mem_offerSet_iff.mp hs i₀).1 hi₀_ne.symm
    rw [isResponderSubgameNashWithReject_iff_isResponderSubgameNash hs ⟨i₀, hi₀_pos⟩,
      isResponderSubgameNash_def, GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
    intro l
    rw [isBestResponseOn_responderPayoff_simplex_iff]
    have hp_mem := responderESSVector_mem_simplexSet hK hL hs hs0
    obtain ⟨_, hcond⟩ := responderESSVector_complementarity hK hL hs hs0
    refine ⟨hp_mem, fun i hpi j ↦ ?_⟩
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hw : ∀ k : Fin K,
        responderWeight (responderESSContingentStrategy K L s) l k =
          symmWeightFn L (responderESSVector K L s k) / (L : ℝ) := fun k ↦ by
      rw [eq_div_iff hL_pos.ne', mul_comm]
      exact responderWeight_const_eq (responderESSVector K L s) l k
    rw [hw i, hw j]
    have hi_eq : s i * symmWeightFn L (responderESSVector K L s i) =
        responderESSConstant K L s := by
      simp only [responderESSContingentStrategy_apply] at hpi
      rcases hcond i with ⟨h0, _⟩ | ⟨_, heq⟩
      · linarith
      · exact heq
    have hj_le : s j * symmWeightFn L (responderESSVector K L s j) ≤
        responderESSConstant K L s := by
      rcases hcond j with ⟨h0, hle⟩ | ⟨_, heq⟩
      · rwa [h0]
      · exact heq.le
    calc
      s j * (symmWeightFn L (responderESSVector K L s j) / (L : ℝ))
        = (s j * symmWeightFn L (responderESSVector K L s j)) / (L : ℝ) := by ring
      _ ≤ responderESSConstant K L s / (L : ℝ) := div_le_div_of_nonneg_right hj_le hL_pos.le
      _ = (s i * symmWeightFn L (responderESSVector K L s i)) / (L : ℝ) := by rw [hi_eq]
      _ = s i * (symmWeightFn L (responderESSVector K L s i) / (L : ℝ)) := by ring

end UnsortedMultiplayerESS

end Papers.arxiv_2408_02410
