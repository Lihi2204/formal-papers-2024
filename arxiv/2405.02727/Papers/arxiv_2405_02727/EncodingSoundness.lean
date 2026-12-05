module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_02727.Defs
public import Papers.arxiv_2405_02727.GoldenRatioConcrete
public import Papers.arxiv_2405_02727.PellRepresentation
import all Papers.arxiv_2405_02727.Defs

/-!
# Section 5.1–5.2: General SAT Encoding Soundness and Metallic-Mean Dictionaries

Formalizes the general Section 5.1 metallic-mean SAT encoding soundness, Section 5.2 Ostrowski
base-DFA simulation and factorization/minimality theorem, concrete verification for `fd2`, `fd3`,
`fd10`, and `sd2`, generic canonical power dictionaries, and non-vacuity of
`IsMinimalMetallicDFAO` from Aaron Barnoff, Curtis Bright, and Jeffrey Shallit,
*"Using finite automata to compute the base-`b` representation of the golden ratio and other
quadratic irrationals"* (`arXiv:2405.02727v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_02727

/-! ### Part 1: Section 5.1 Metallic-Mean Ostrowski SAT Encoding -/

private def checkMetallicEncoding {d₁ N : ℕ} {Δ : Type*}
    (M : PartialDFAO (Fin (d₁ + 1)) (Fin N) Δ) : Bool :=
  (List.finRange N).all fun i ↦
    (M.step i (Fin.last d₁) != some i) &&
    match M.step i (Fin.last d₁) with
    | none => true
    | some j => (List.finRange (d₁ + 1)).all fun l ↦ l.val == 0 || (M.step j l).isNone

private theorem checkMetallicEncoding_sound {d₁ N : ℕ} {Δ : Type*}
    {M : PartialDFAO (Fin (d₁ + 1)) (Fin N) Δ}
    (hchk : checkMetallicEncoding M = true) :
    SatisfiesMetallicEncoding M := by
  have hall := List.all_eq_true.mp hchk
  refine ⟨fun i hi ↦ ?_, fun i j k _ l hl hij hjk ↦ ?_⟩
  · have hi_chk := ((Bool.and_eq_true _ _).mp (hall i (List.mem_finRange i))).1
    rw [PartialDFAO.hasTrans_iff] at hi
    simp [hi] at hi_chk
  · have hj_chk := ((Bool.and_eq_true _ _).mp (hall i (List.mem_finRange i))).2
    rw [PartialDFAO.hasTrans_iff] at hij hjk
    rw [hij] at hj_chk
    have hl_chk := List.all_eq_true.mp hj_chk l (List.mem_finRange l)
    simp only [Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hl_chk
    rcases hl_chk with hl0 | hnone
    · omega
    · rw [hjk] at hnone; cases hnone

namespace PartialDFAO

/-- Under `SatisfiesMetallicEncoding`, any state `j` reached on the maximum digit `Fin.last d₁`
has no outgoing transition on any nonzero digit `l` (`1 ≤ l.val`). -/
theorem step_after_last_eq_none_of_satisfiesMetallicEncoding {d₁ : ℕ} {Q Δ : Type*}
    {M : PartialDFAO (Fin (d₁ + 1)) Q Δ} (hM : SatisfiesMetallicEncoding M)
    {i j : Q} (hij : M.step i (Fin.last d₁) = some j)
    {l : Fin (d₁ + 1)} (hl : 1 ≤ l.val) :
    M.step j l = none := by
  by_cases h_eq : i = j
  · subst h_eq
    exact (hM.1 i hij).elim
  · cases hstep : M.step j l with
    | none => rfl
    | some k => exact (hM.2 i j k h_eq l hl hij hstep).elim

/-- Soundness of the metallic-mean Ostrowski SAT encoding: from any optional state `q`, reading
`Fin.last d₁` followed by any nonzero digit `l` (`1 ≤ l.val`) reaches the dead state `none`. -/
theorem evalFrom_last_cons_of_satisfiesMetallicEncoding {d₁ : ℕ} {Q Δ : Type*}
    {M : PartialDFAO (Fin (d₁ + 1)) Q Δ} (hM : SatisfiesMetallicEncoding M)
    (q : Option Q) {l : Fin (d₁ + 1)} (hl : 1 ≤ l.val) (rest : List (Fin (d₁ + 1))) :
    M.evalFrom q (Fin.last d₁ :: l :: rest) = none := by
  cases q with
  | none => simp
  | some i =>
    rw [evalFrom_some_cons]
    cases hstep : M.step i (Fin.last d₁) with
    | none => simp
    | some j =>
      rw [evalFrom_some_cons,
        step_after_last_eq_none_of_satisfiesMetallicEncoding hM hstep hl, evalFrom_none]

/-- Any word containing the forbidden metallic-mean factor `[d₁, l]` with `1 ≤ l.val` evaluates
to `none`. -/
theorem eval_append_last_cons_of_satisfiesMetallicEncoding {d₁ : ℕ} {Q Δ : Type*}
    {M : PartialDFAO (Fin (d₁ + 1)) Q Δ} (hM : SatisfiesMetallicEncoding M)
    (w₁ : List (Fin (d₁ + 1))) {l : Fin (d₁ + 1)} (hl : 1 ≤ l.val)
    (w₂ : List (Fin (d₁ + 1))) :
    M.eval (w₁ ++ Fin.last d₁ :: l :: w₂) = none := by
  rw [eval_append, evalFrom_last_cons_of_satisfiesMetallicEncoding hM _ hl]

/-- Any word containing the forbidden metallic-mean factor `[d₁, l]` with `1 ≤ l.val` produces
no output (`compute = none`). -/
theorem compute_append_last_cons_of_satisfiesMetallicEncoding {d₁ : ℕ} {Q Δ : Type*}
    {M : PartialDFAO (Fin (d₁ + 1)) Q Δ} (hM : SatisfiesMetallicEncoding M)
    (w₁ : List (Fin (d₁ + 1))) {l : Fin (d₁ + 1)} (hl : 1 ≤ l.val)
    (w₂ : List (Fin (d₁ + 1))) :
    M.compute (w₁ ++ Fin.last d₁ :: l :: w₂) = none :=
  M.compute_eq_none_of_eval_eq_none
    (eval_append_last_cons_of_satisfiesMetallicEncoding hM w₁ hl w₂)

end PartialDFAO

/-- The 8-state base-2 golden-ratio DFAO `fd2PartialDFAO` (`d₁ = 1`) satisfies
`SatisfiesMetallicEncoding` and start-state leading-zero invariance. -/
theorem satisfiesMetallicEncoding_fd2PartialDFAO :
    SatisfiesMetallicEncoding fd2PartialDFAO ∧ fd2PartialDFAO.HasLeadingZeroLoop 0 :=
  ⟨checkMetallicEncoding_sound (by decide), by decide⟩

/-- The 13-state base-3 golden-ratio DFAO `fd3PartialDFAO` (`d₁ = 1`) satisfies
`SatisfiesMetallicEncoding` and start-state leading-zero invariance. -/
theorem satisfiesMetallicEncoding_fd3PartialDFAO :
    SatisfiesMetallicEncoding fd3PartialDFAO ∧ fd3PartialDFAO.HasLeadingZeroLoop 0 :=
  ⟨checkMetallicEncoding_sound (by decide), by decide⟩

/-- The repaired 97-state base-10 golden-ratio DFAO `fd10PartialDFAO` (`d₁ = 1`) satisfies
`SatisfiesMetallicEncoding` and start-state leading-zero invariance. -/
theorem satisfiesMetallicEncoding_fd10PartialDFAO :
    SatisfiesMetallicEncoding fd10PartialDFAO ∧ fd10PartialDFAO.HasLeadingZeroLoop 0 :=
  ⟨checkMetallicEncoding_sound (by decide +kernel), by decide +kernel⟩

/-- The 6-state Pell DFAO `sd2DFAO` (`d₁ = 2`) satisfies `SatisfiesMetallicEncoding` and
start-state leading-zero invariance. -/
theorem satisfiesMetallicEncoding_sd2DFAO :
    SatisfiesMetallicEncoding sd2DFAO ∧ sd2DFAO.HasLeadingZeroLoop 0 :=
  ⟨checkMetallicEncoding_sound (by decide), sd2DFAO_hasLeadingZeroLoop⟩

/-! ### Part 2: Section 5.2 Purely Periodic Ostrowski Base DFA Encoding -/

private theorem partialDFA_eval_append {α σ : Type*}
    (B : PartialDFA α σ) (w₁ w₂ : List α) :
    B.eval (w₁ ++ w₂) = B.evalFrom (B.eval w₁) w₂ := by
  rw [B.eval_def, B.evalFrom_append, ← B.eval_def]

namespace SatisfiesOstrowskiBaseEncoding

variable {c : ℕ} {Q S Δ : Type*} {M : PartialDFAO (Fin (c + 1)) Q Δ}
  {B : PartialDFA (Fin (c + 1)) S} {bRel : Q → S → Prop}

/-- Combining rows 1 and 2 of Table 3, no state of `M` has a self-loop on any nonzero label
`1 ≤ k.val`. -/
theorem no_nonzero_self_loop (h : SatisfiesOstrowskiBaseEncoding M B bRel)
    (i : Q) {k : Fin (c + 1)} (hk : 1 ≤ k.val) : ¬ M.hasTrans k i i := by
  by_cases hi : i = M.start
  · subst hi; exact h.no_start_nonzero_self_loop k hk
  · exact h.no_nonstart_self_loop i hi k

/-- Functional uniqueness of `bRel`: if `bRel i s` and `bRel i t`, then `s = t`. -/
theorem base_eq_of_bRel (h : SatisfiesOstrowskiBaseEncoding M B bRel)
    {i : Q} {s t : S} (hs : bRel i s) (ht : bRel i t) : s = t := by
  by_contra hne; exact h.at_most_one_base i s t hne hs ht

/-- Every DFAO state `i : Q` is related by `bRel` to a unique base state `s : S`. -/
theorem existsUnique_base (h : SatisfiesOstrowskiBaseEncoding M B bRel) (i : Q) :
    ∃! s : S, bRel i s := by
  rcases h.at_least_one_base i with ⟨s, hs⟩
  exact ⟨s, hs, fun t ht ↦ h.base_eq_of_bRel ht hs⟩

/-- Every transition `i --k--> j` in `M` projects under `bRel` to a transition `s --k--> t`
in the Ostrowski base DFA `B`. -/
theorem base_step_eq_some_of_hasTrans (h : SatisfiesOstrowskiBaseEncoding M B bRel)
    {i j : Q} {s t : S} {k : Fin (c + 1)}
    (his : bRel i s) (hjt : bRel j t) (htrans : M.hasTrans k i j) :
    B.step s k = some t := by
  by_contra hne; exact h.transition_compat i j s t k hne ⟨his, hjt⟩ htrans

/-- If `bRel i s` and `M.step i k = some j`, then there exists `t : S` with `bRel j t` and
`B.step s k = some t`. -/
theorem exists_bRel_and_base_step_of_step_eq_some (h : SatisfiesOstrowskiBaseEncoding M B bRel)
    {i j : Q} {s : S} {k : Fin (c + 1)} (his : bRel i s) (hstep : M.step i k = some j) :
    ∃ t : S, bRel j t ∧ B.step s k = some t := by
  rcases h.at_least_one_base j with ⟨t, hjt⟩
  exact ⟨t, hjt, h.base_step_eq_some_of_hasTrans his hjt hstep⟩

/-- Multi-step homomorphism simulation theorem for the Section 5.2 Ostrowski base encoding. -/
theorem evalFrom_simulation (h : SatisfiesOstrowskiBaseEncoding M B bRel)
    (w : List (Fin (c + 1))) :
    ∀ {i j : Q} {s t : S},
      bRel i s → bRel j t → M.evalFrom (some i) w = some j →
        B.evalFrom (some s) w = some t := by
  induction w with
  | nil =>
    intro i j s t his hjt heval
    simp only [PartialDFAO.evalFrom_nil, Option.some.injEq] at heval
    subst heval
    simp only [PartialDFA.evalFrom_nil, Option.some.injEq]
    exact h.base_eq_of_bRel his hjt
  | cons k rest ih =>
    intro i j s t his hjt heval
    rw [PartialDFAO.evalFrom_some_cons] at heval
    cases hstep : M.step i k with
    | none => rw [hstep, PartialDFAO.evalFrom_none] at heval; cases heval
    | some i' =>
      rw [hstep] at heval
      rcases h.exists_bRel_and_base_step_of_step_eq_some his hstep with ⟨s', his', hBstep⟩
      rw [B.evalFrom_some_cons, hBstep]
      exact ih his' hjt heval

/-- Initial-state simulation theorem: if `M.eval w = some q`, then there exists `t : S` such
that `bRel q t` and `B.eval w = some t`. -/
theorem eval_simulation (h : SatisfiesOstrowskiBaseEncoding M B bRel)
    {w : List (Fin (c + 1))} {q : Q} (heval : M.eval w = some q) :
    ∃ t : S, bRel q t ∧ B.eval w = some t := by
  rcases h.at_least_one_base q with ⟨t, hqt⟩
  exact ⟨t, hqt, h.evalFrom_simulation w h.start_related hqt heval⟩

/-- Soundness of the Section 5.2 Ostrowski base DFA encoding: if `B.eval w = none`, then
`M.eval w = none`. -/
theorem eval_eq_none_of_base_eval_eq_none (h : SatisfiesOstrowskiBaseEncoding M B bRel)
    {w : List (Fin (c + 1))} (hB : B.eval w = none) :
    M.eval w = none := by
  cases hM : M.eval w with
  | none => rfl
  | some q =>
    rcases h.eval_simulation hM with ⟨t, _, hBt⟩
    rw [hB] at hBt; cases hBt

/-- If `B.eval w = none`, then `M.compute w = none`. -/
theorem compute_eq_none_of_base_eval_eq_none (h : SatisfiesOstrowskiBaseEncoding M B bRel)
    {w : List (Fin (c + 1))} (hB : B.eval w = none) :
    M.compute w = none :=
  M.compute_eq_none_of_eval_eq_none (h.eval_eq_none_of_base_eval_eq_none hB)

end SatisfiesOstrowskiBaseEncoding

/-! #### Section 5.2 Base-DFA Factorization and Minimality Theorem (line 755) -/

private theorem base_state_eq_of_same_reach {c : ℕ} {Q S Δ : Type*}
    {M : PartialDFAO (Fin (c + 1)) Q Δ}
    {B : PartialDFA (Fin (c + 1)) S}
    (hB_dist : ∀ s₁ s₂ : S,
      (∀ u : List (Fin (c + 1)),
        B.evalFrom (some s₁) u ≠ none ↔ B.evalFrom (some s₂) u ≠ none) → s₁ = s₂)
    (hM_dom : ∀ w : List (Fin (c + 1)), M.eval w ≠ none ↔ B.eval w ≠ none)
    {w₁ w₂ : List (Fin (c + 1))} {q : Q} {s₁ s₂ : S}
    (hM1 : M.eval w₁ = some q) (hB1 : B.eval w₁ = some s₁)
    (hM2 : M.eval w₂ = some q) (hB2 : B.eval w₂ = some s₂) :
    s₁ = s₂ := by
  refine hB_dist s₁ s₂ fun u ↦ ?_
  calc
    B.evalFrom (some s₁) u ≠ none ↔ B.eval (w₁ ++ u) ≠ none := by
      rw [partialDFA_eval_append, hB1]
    _ ↔ M.eval (w₁ ++ u) ≠ none := (hM_dom (w₁ ++ u)).symm
    _ ↔ M.evalFrom (some q) u ≠ none := by
      rw [PartialDFAO.eval_append, hM1]
    _ ↔ M.eval (w₂ ++ u) ≠ none := by
      rw [PartialDFAO.eval_append, hM2]
    _ ↔ B.eval (w₂ ++ u) ≠ none := hM_dom (w₂ ++ u)
    _ ↔ B.evalFrom (some s₂) u ≠ none := by
      rw [partialDFA_eval_append, hB2]

/-- **Section 5.2 Base-DFA Factorization & Minimality Theorem (`arxiv2.tex`, line 755)**:
if `B` has no nonzero self-loops and is domain prefix-distinguishable, and `M` is reachable,
has no `0`-self-loop on non-start states (Table 3 Row 2 Meaning), and is transition-domain-exact
for `B`, then:
1. There exists a unique relation `bRel : Q → S → Prop` satisfying
   `SatisfiesOstrowskiBaseEncoding M B bRel`, namely `bRel q s ↔ ∃ w, M.eval w = some q ∧
   B.eval w = some s`;
2. If every state of `B` is reachable (`∀ s : S, ∃ w, B.eval w = some s`), then
   `Fintype.card S ≤ Fintype.card Q`. -/
theorem ostrowskiBaseDFA_factorization_and_minimality {c : ℕ} {Q S Δ : Type*}
    [Fintype S] [Fintype Q]
    {M : PartialDFAO (Fin (c + 1)) Q Δ}
    {B : PartialDFA (Fin (c + 1)) S}
    (hB_loop : ∀ s : S, ∀ k : Fin (c + 1), 1 ≤ k.val → B.step s k ≠ some s)
    (hB_dist : ∀ s₁ s₂ : S,
      (∀ u : List (Fin (c + 1)),
        B.evalFrom (some s₁) u ≠ none ↔ B.evalFrom (some s₂) u ≠ none) → s₁ = s₂)
    (hM_reach : ∀ q : Q, ∃ w : List (Fin (c + 1)), M.eval w = some q)
    (hM_dom : ∀ w : List (Fin (c + 1)), M.eval w ≠ none ↔ B.eval w ≠ none)
    (hM_no_zero_loop : ∀ q : Q, q ≠ M.start → ¬ M.hasTrans 0 q q) :
    (SatisfiesOstrowskiBaseEncoding M B fun q s ↦ ∃ w, M.eval w = some q ∧ B.eval w = some s) ∧
      (∃! bRel : Q → S → Prop, SatisfiesOstrowskiBaseEncoding M B bRel) ∧
      (∀ bRel, SatisfiesOstrowskiBaseEncoding M B bRel →
        ∀ q s, bRel q s ↔ ∃ w, M.eval w = some q ∧ B.eval w = some s) ∧
      ((∀ s : S, ∃ w : List (Fin (c + 1)), B.eval w = some s) →
        Fintype.card S ≤ Fintype.card Q) := by
  classical
  let bRel₀ : Q → S → Prop := fun q s ↦ ∃ w, M.eval w = some q ∧ B.eval w = some s
  have hb_at_most : ∀ i : Q, ∀ s t : S, s ≠ t → bRel₀ i s → ¬ bRel₀ i t := by
    rintro i s t hne ⟨w₁, hM1, hB1⟩ ⟨w₂, hM2, hB2⟩
    exact hne (base_state_eq_of_same_reach hB_dist hM_dom hM1 hB1 hM2 hB2)
  have hb_at_least : ∀ i : Q, ∃ s : S, bRel₀ i s := by
    intro i
    rcases hM_reach i with ⟨w, hw⟩
    have hBw : B.eval w ≠ none := (hM_dom w).mp (by simp [hw])
    cases hB : B.eval w with
    | none => exact absurd hB hBw
    | some s => exact ⟨s, w, hw, hB⟩
  have hb_compat : ∀ (i j : Q) (s t : S) (k : Fin (c + 1)),
      B.step s k ≠ some t → bRel₀ i s ∧ bRel₀ j t → ¬ M.hasTrans k i j := by
    rintro i j s t k hBne ⟨⟨w₁, hM1, hB1⟩, ⟨w₂, hM2, hB2⟩⟩ htrans
    have hM' : M.eval (w₁ ++ [k]) = some j := by
      rw [PartialDFAO.eval_append_singleton, hM1, Option.bind_some]; exact htrans
    have hBne' : B.eval (w₁ ++ [k]) ≠ none := (hM_dom (w₁ ++ [k])).mp (by simp [hM'])
    have hB_eq : B.eval (w₁ ++ [k]) = B.step s k := by
      rw [partialDFA_eval_append, hB1, B.evalFrom_some_cons, B.evalFrom_nil]
    rw [hB_eq] at hBne'
    cases hBk : B.step s k with
    | none => exact hBne' hBk
    | some t' =>
      have ht : t' = t := base_state_eq_of_same_reach hB_dist hM_dom hM' (hB_eq.trans hBk) hM2 hB2
      exact hBne (ht ▸ hBk)
  have hb_noloop : ∀ (i : Q) (k : Fin (c + 1)), 1 ≤ k.val → ¬ M.hasTrans k i i := by
    intro i k hk htrans
    rcases hb_at_least i with ⟨s, his⟩
    by_cases hB : B.step s k = some s
    · exact hB_loop s k hk hB
    · exact hb_compat i i s s k hB ⟨his, his⟩ htrans
  have hcan : SatisfiesOstrowskiBaseEncoding M B bRel₀ :=
    { no_start_nonzero_self_loop := fun k hk ↦ hb_noloop M.start k hk
      no_nonstart_self_loop := fun i hi k ↦ by
        rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
        · have hk' : k = 0 := Fin.ext hk0
          simpa [hk'] using hM_no_zero_loop i hi
        · exact hb_noloop i k hkpos
      start_related := ⟨[], M.eval_nil, B.eval_nil⟩
      at_most_one_base := hb_at_most
      at_least_one_base := hb_at_least
      transition_compat := hb_compat }
  have huniq : ∀ bRel, SatisfiesOstrowskiBaseEncoding M B bRel →
      ∀ q s, bRel q s ↔ bRel₀ q s := by
    intro bRel hb q s
    constructor
    · intro hqs
      rcases hM_reach q with ⟨w, hw⟩
      rcases hb.eval_simulation hw with ⟨t, hqt, hBt⟩
      have hst : s = t := hb.base_eq_of_bRel hqs hqt
      exact ⟨w, hw, hst ▸ hBt⟩
    · rintro ⟨w, hMw, hBw⟩
      rcases hb.eval_simulation hMw with ⟨t, hqt, hBt⟩
      have hts : t = s := Option.some.inj (hBt.symm.trans hBw)
      exact hts ▸ hqt
  have hexuniq : ∃! bRel : Q → S → Prop, SatisfiesOstrowskiBaseEncoding M B bRel := by
    refine ⟨bRel₀, hcan, fun bRel hb ↦ ?_⟩
    funext q s
    exact propext (huniq bRel hb q s)
  refine ⟨hcan, hexuniq, huniq, fun hB_reach ↦ ?_⟩
  have hexQ : ∀ s : S,
      ∃ q : Q, ∃ w : List (Fin (c + 1)), B.eval w = some s ∧ M.eval w = some q :=
    fun s ↦ by
      rcases hB_reach s with ⟨w, hBw⟩
      have hMw : M.eval w ≠ none := (hM_dom w).mpr (by simp [hBw])
      cases hM : M.eval w with
      | none => exact absurd hM hMw
      | some q => exact ⟨q, w, hBw, hM⟩
  choose f hf using hexQ
  refine Fintype.card_le_of_injective f fun s₁ s₂ hfeq ↦ ?_
  rcases hf s₁ with ⟨w₁, hB1, hM1⟩
  rcases hf s₂ with ⟨w₂, hB2, hM2⟩
  rw [hfeq] at hM1
  exact base_state_eq_of_same_reach hB_dist hM_dom hM1 hB1 hM2 hB2


/-- Initial power-of-`2` digit dictionary for `φ` in base `2` (Table 1 and Figure 2), including
`([0], 0)`. -/
def fd2Dict : List (List (Fin 2) × Fin 2) :=
  [([0], 0), ([1], 1), ([1, 0], 0), ([1, 0, 1], 0), ([1, 0, 0, 0, 0], 1),
    ([1, 0, 0, 1, 0, 0], 1), ([1, 0, 1, 0, 1, 0, 0], 1)]

/-- Explicit formula for `fd2Dict`. -/
theorem fd2Dict_def : fd2Dict =
    [([0], 0), ([1], 1), ([1, 0], 0), ([1, 0, 1], 0), ([1, 0, 0, 0, 0], 1),
      ([1, 0, 0, 1, 0, 0], 1), ([1, 0, 1, 0, 1, 0, 0], 1)] := by rfl

/-- Initial power-of-`3` digit dictionary for `φ` in base `3` (Table 1 and Figure 3), including
`([0], 0)`. -/
def fd3Dict : List (List (Fin 2) × Fin 3) :=
  [([0], 0), ([1], 1), ([1, 0, 0], 2), ([1, 0, 0, 0, 1], 1), ([1, 0, 0, 1, 0, 0, 1], 2),
    ([1, 0, 1, 0, 0, 1, 0, 0, 0], 0), ([1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], 0)]

/-- Explicit formula for `fd3Dict`. -/
theorem fd3Dict_def : fd3Dict =
    [([0], 0), ([1], 1), ([1, 0, 0], 2), ([1, 0, 0, 0, 1], 1), ([1, 0, 0, 1, 0, 0, 1], 2),
      ([1, 0, 1, 0, 0, 1, 0, 0, 0], 0), ([1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], 0)] := by rfl

/-- Initial power-of-`2` digit dictionary for `√2` in base `2` (Table 2 and Figure 4), including
`([0], 0)`. -/
def sd2Dict : List (List (Fin 3) × Fin 2) :=
  [([0], 0), ([1], 0), ([1, 0], 1), ([2, 0], 1), ([1, 1, 1], 0),
    ([1, 0, 2, 0], 1), ([1, 0, 0, 1, 1], 0)]

/-- Explicit formula for `sd2Dict`. -/
theorem sd2Dict_def : sd2Dict =
    [([0], 0), ([1], 0), ([1, 0], 1), ([2, 0], 1), ([1, 1, 1], 0),
      ([1, 0, 2, 0], 1), ([1, 0, 0, 1, 1], 0)] := by rfl


/-- `fd2PartialDFAO` matches `fd2Dict` and is a compliant 8-state metallic-mean DFAO. -/
theorem fd2PartialDFAO_matchesDictionary :
    MatchesDictionary fd2PartialDFAO fd2Dict ∧ IsCompliantMetallicDFAO fd2PartialDFAO fd2Dict := by
  have hdict : MatchesDictionary fd2PartialDFAO fd2Dict := by decide
  exact ⟨hdict, satisfiesMetallicEncoding_fd2PartialDFAO.2,
    satisfiesMetallicEncoding_fd2PartialDFAO.1, hdict⟩

/-- `fd3PartialDFAO` matches `fd3Dict` and is a compliant 13-state metallic-mean DFAO. -/
theorem fd3PartialDFAO_matchesDictionary :
    MatchesDictionary fd3PartialDFAO fd3Dict ∧ IsCompliantMetallicDFAO fd3PartialDFAO fd3Dict := by
  have hdict : MatchesDictionary fd3PartialDFAO fd3Dict := by decide
  exact ⟨hdict, satisfiesMetallicEncoding_fd3PartialDFAO.2,
    satisfiesMetallicEncoding_fd3PartialDFAO.1, hdict⟩

/-- `sd2DFAO` matches `sd2Dict` and is a compliant 6-state metallic-mean DFAO. -/
theorem sd2DFAO_matchesDictionary :
    MatchesDictionary sd2DFAO sd2Dict ∧ IsCompliantMetallicDFAO sd2DFAO sd2Dict := by
  have hdict : MatchesDictionary sd2DFAO sd2Dict := by decide
  exact ⟨hdict, satisfiesMetallicEncoding_sd2DFAO.2, satisfiesMetallicEncoding_sd2DFAO.1, hdict⟩


/-! #### Arbitrary-Size Canonical Power Dictionaries and Exact Table 4 Compliance -/

/-- Canonical power dictionary of size `N` without the `([zero], 0)` base entry: the list of
pairs `(word i, ⟨digit i, hdig i⟩)` for `0 ≤ i < N`. -/
def canonPowerDictNoZero {α : Type*} (word : ℕ → List α) {b : ℕ}
    (digit : ℕ → ℕ) (hdig : ∀ n, digit n < b) (N : ℕ) :
    List (List α × Fin b) :=
  (List.range N).map fun i ↦ (word i, ⟨digit i, hdig i⟩)

/-- Definitional unfolding of `canonPowerDictNoZero`. -/
theorem canonPowerDictNoZero_def {α : Type*} (word : ℕ → List α) {b : ℕ}
    (digit : ℕ → ℕ) (hdig : ∀ n, digit n < b) (N : ℕ) :
    canonPowerDictNoZero word digit hdig N =
      (List.range N).map fun i ↦ (word i, ⟨digit i, hdig i⟩) := by rfl

/-- Length of `canonPowerDictNoZero` is `N`. -/
@[simp]
theorem canonPowerDictNoZero_length {α : Type*} (word : ℕ → List α) {b : ℕ}
    (digit : ℕ → ℕ) (hdig : ∀ n, digit n < b) (N : ℕ) :
    (canonPowerDictNoZero word digit hdig N).length = N := by
  simp [canonPowerDictNoZero_def]

/-- Canonical power dictionary of size `N` with the `([zero], 0)` base entry enforcing the
start-state leading-zero output convention, followed by `(word i, ⟨digit i, hdig i⟩)` for
`0 ≤ i < N`. -/
def canonPowerDict {α : Type*} (word : ℕ → List α) {b : ℕ} (hb : 1 ≤ b)
    (digit : ℕ → ℕ) (hdig : ∀ n, digit n < b) (zero : α) (N : ℕ) :
    List (List α × Fin b) :=
  ([zero], ⟨0, hb⟩) :: canonPowerDictNoZero word digit hdig N

/-- Definitional unfolding of `canonPowerDict`. -/
theorem canonPowerDict_def {α : Type*} (word : ℕ → List α) {b : ℕ} (hb : 1 ≤ b)
    (digit : ℕ → ℕ) (hdig : ∀ n, digit n < b) (zero : α) (N : ℕ) :
    canonPowerDict word hb digit hdig zero N =
      ([zero], ⟨0, hb⟩) :: (List.range N).map fun i ↦ (word i, ⟨digit i, hdig i⟩) := by rfl

/-- Length of `canonPowerDict` is `N + 1` (the `([zero], 0)` entry plus `N` power entries). -/
@[simp]
theorem canonPowerDict_length {α : Type*} (word : ℕ → List α) {b : ℕ} (hb : 1 ≤ b)
    (digit : ℕ → ℕ) (hdig : ∀ n, digit n < b) (zero : α) (N : ℕ) :
    (canonPowerDict word hb digit hdig zero N).length = N + 1 := by
  simp [canonPowerDict_def]

/-- Dropping the leading `([zero], 0)` entry from `canonPowerDict` yields
`canonPowerDictNoZero`. -/
@[simp]
theorem canonPowerDict_tail {α : Type*} (word : ℕ → List α) {b : ℕ} (hb : 1 ≤ b)
    (digit : ℕ → ℕ) (hdig : ∀ n, digit n < b) (zero : α) (N : ℕ) :
    (canonPowerDict word hb digit hdig zero N).tail =
      canonPowerDictNoZero word digit hdig N := by
  rw [canonPowerDict_def, canonPowerDictNoZero_def, List.tail_cons]

/-- Any partial DFAO computing `⟨digit i, hdig i⟩` on `word i` for every `i < N` matches
`canonPowerDictNoZero word digit hdig N`. -/
theorem matchesDictionary_canonPowerDictNoZero {α Q : Type*} {b : ℕ}
    (M : PartialDFAO α Q (Fin b)) (word : ℕ → List α) (digit : ℕ → ℕ)
    (hdig : ∀ n, digit n < b) (N : ℕ)
    (hpow : ∀ i < N, M.compute (word i) = some ⟨digit i, hdig i⟩) :
    MatchesDictionary M (canonPowerDictNoZero word digit hdig N) := by
  intro entry hentry
  rw [canonPowerDictNoZero_def] at hentry
  rcases List.mem_map.mp hentry with ⟨i, hi, rfl⟩
  exact hpow i (List.mem_range.mp hi)

/-- Any partial DFAO computing `0` on `[zero]` and `⟨digit i, hdig i⟩` on `word i` for every
`i < N` matches `canonPowerDict word hb digit hdig zero N`. -/
theorem matchesDictionary_canonPowerDict {α Q : Type*} {b : ℕ} (hb : 1 ≤ b)
    (M : PartialDFAO α Q (Fin b)) (word : ℕ → List α) (digit : ℕ → ℕ)
    (hdig : ∀ n, digit n < b) (zero : α) (N : ℕ)
    (h0 : M.compute [zero] = some ⟨0, hb⟩)
    (hpow : ∀ i < N, M.compute (word i) = some ⟨digit i, hdig i⟩) :
    MatchesDictionary M (canonPowerDict word hb digit hdig zero N) := by
  intro entry hentry
  rw [canonPowerDict_def, List.mem_cons] at hentry
  rcases hentry with rfl | hentry
  · exact h0
  · rcases List.mem_map.mp hentry with ⟨i, hi, rfl⟩
    exact hpow i (List.mem_range.mp hi)

/-- If `M` matches a dictionary `dict`, then `M` also matches `dict.tail`. -/
theorem matchesDictionary_tail {α Q Δ : Type*} {M : PartialDFAO α Q Δ}
    {dict : List (List α × Δ)} (h : MatchesDictionary M dict) :
    MatchesDictionary M dict.tail :=
  fun entry hentry ↦ h entry (List.mem_of_mem_tail hentry)

/-- If `M` is a compliant metallic-mean DFAO for `dict`, then `M` is also compliant for
`dict.tail`. -/
theorem IsCompliantMetallicDFAO.tail {d₁ : ℕ} {Q Δ : Type*}
    {M : PartialDFAO (Fin (d₁ + 1)) Q Δ} {dict : List (List (Fin (d₁ + 1)) × Δ)}
    (h : IsCompliantMetallicDFAO M dict) :
    IsCompliantMetallicDFAO M dict.tail :=
  ⟨h.1, h.2.1, matchesDictionary_tail h.2.2⟩

/-- If `M` is a compliant Ostrowski-base DFAO for `dict`, then `M` is also compliant for
`dict.tail`. -/
theorem IsCompliantOstrowskiBaseDFAO.tail {c : ℕ} {Q S Δ : Type*}
    {M : PartialDFAO (Fin (c + 1)) Q Δ} {B : PartialDFA (Fin (c + 1)) S}
    {dict : List (List (Fin (c + 1)) × Δ)}
    (h : IsCompliantOstrowskiBaseDFAO M B dict) :
    IsCompliantOstrowskiBaseDFAO M B dict.tail :=
  ⟨h.1, h.2.1, matchesDictionary_tail h.2.2⟩

private theorem option_eq_some_fin_of_map_val {b : ℕ} {o : Option (Fin b)} {d : ℕ} (hd : d < b)
    (h : Option.map Fin.val o = some d) :
    o = some ⟨d, hd⟩ := by
  cases o with
  | none => cases h
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at h
    exact congrArg some (Fin.ext h)

/-- Canonical `N`-digit power-of-`2` dictionary for `φ` in base `2` (including `([0], 0)`). -/
noncomputable def fd2CanonPowerDict (N : ℕ) : List (List (Fin 2) × Fin 2) :=
  canonPowerDict (fun i ↦ zeckWord (2 ^ i)) (by decide)
    (baseBDigit 2 Real.goldenRatio) (baseBDigit_lt (by decide) Real.goldenRatio) 0 N

/-- Definitional unfolding of `fd2CanonPowerDict`. -/
theorem fd2CanonPowerDict_def (N : ℕ) :
    fd2CanonPowerDict N =
      canonPowerDict (fun i ↦ zeckWord (2 ^ i)) (by decide)
        (baseBDigit 2 Real.goldenRatio) (baseBDigit_lt (by decide) Real.goldenRatio) 0 N := by
  rfl

/-- Canonical `N`-digit power-of-`3` dictionary for `φ` in base `3` (including `([0], 0)`). -/
noncomputable def fd3CanonPowerDict (N : ℕ) : List (List (Fin 2) × Fin 3) :=
  canonPowerDict (fun i ↦ zeckWord (3 ^ i)) (by decide)
    (baseBDigit 3 Real.goldenRatio) (baseBDigit_lt (by decide) Real.goldenRatio) 0 N

/-- Definitional unfolding of `fd3CanonPowerDict`. -/
theorem fd3CanonPowerDict_def (N : ℕ) :
    fd3CanonPowerDict N =
      canonPowerDict (fun i ↦ zeckWord (3 ^ i)) (by decide)
        (baseBDigit 3 Real.goldenRatio) (baseBDigit_lt (by decide) Real.goldenRatio) 0 N := by
  rfl

/-- Canonical `N`-digit power-of-`2` dictionary for `√2` in base `2` (including `([0], 0)`). -/
noncomputable def sd2CanonPowerDict (N : ℕ) : List (List (Fin 3) × Fin 2) :=
  canonPowerDict (fun i ↦ pellWord (2 ^ i)) (by decide)
    (baseBDigit 2 (Real.sqrt 2)) (baseBDigit_lt (by decide) (Real.sqrt 2)) 0 N

/-- Definitional unfolding of `sd2CanonPowerDict`. -/
theorem sd2CanonPowerDict_def (N : ℕ) :
    sd2CanonPowerDict N =
      canonPowerDict (fun i ↦ pellWord (2 ^ i)) (by decide)
        (baseBDigit 2 (Real.sqrt 2)) (baseBDigit_lt (by decide) (Real.sqrt 2)) 0 N := by
  rfl


/-- `fd2PartialDFAO` is a compliant metallic-mean DFAO for the canonical power-of-`2` dictionary
of arbitrary size `N`. -/
theorem fd2PartialDFAO_compliant_canonPowerDict (N : ℕ) :
    IsCompliantMetallicDFAO fd2PartialDFAO (fd2CanonPowerDict N) := by
  refine ⟨satisfiesMetallicEncoding_fd2PartialDFAO.2, satisfiesMetallicEncoding_fd2PartialDFAO.1,
    ?_⟩
  rw [fd2CanonPowerDict_def]
  refine matchesDictionary_canonPowerDict (by decide) fd2PartialDFAO _ _ _ 0 N (by decide) ?_
  intro i _
  have h := fd2PartialDFAO_computes_phiDigitDiff (zeckWord (2 ^ i)) (isValidZeckWord_zeckWord _)
  rw [zeckWordEval_zeckWord, phiDigitDiff_pow, phiBaseBDigit_def] at h
  exact option_eq_some_fin_of_map_val (baseBDigit_lt (by decide) Real.goldenRatio i) h

/-- `fd3PartialDFAO` is a compliant metallic-mean DFAO for the canonical power-of-`3` dictionary
of arbitrary size `N`. -/
theorem fd3PartialDFAO_compliant_canonPowerDict (N : ℕ) :
    IsCompliantMetallicDFAO fd3PartialDFAO (fd3CanonPowerDict N) := by
  refine ⟨satisfiesMetallicEncoding_fd3PartialDFAO.2, satisfiesMetallicEncoding_fd3PartialDFAO.1,
    ?_⟩
  rw [fd3CanonPowerDict_def]
  refine matchesDictionary_canonPowerDict (by decide) fd3PartialDFAO _ _ _ 0 N (by decide) ?_
  intro i _
  have h := fd3PartialDFAO_computes_phiDigitDiff (zeckWord (3 ^ i)) (isValidZeckWord_zeckWord _)
  rw [zeckWordEval_zeckWord, phiDigitDiff_pow, phiBaseBDigit_def] at h
  exact option_eq_some_fin_of_map_val (baseBDigit_lt (by decide) Real.goldenRatio i) h

/-- `sd2DFAO` is a compliant metallic-mean DFAO for the canonical power-of-`2` dictionary of
arbitrary size `N`. -/
theorem sd2DFAO_compliant_canonPowerDict (N : ℕ) :
    IsCompliantMetallicDFAO sd2DFAO (sd2CanonPowerDict N) := by
  refine ⟨satisfiesMetallicEncoding_sd2DFAO.2, satisfiesMetallicEncoding_sd2DFAO.1, ?_⟩
  rw [sd2CanonPowerDict_def]
  refine matchesDictionary_canonPowerDict (by decide) sd2DFAO _ _ _ 0 N (by decide) ?_
  intro i _
  exact sd2DFAO_computes_sqrt_two_base2 i



private def nonvacMetallicDFAO : PartialDFAO (Fin 2) (Fin 2) (Fin 2) where
  step q a := match q.val, a.val with
    | 0, 0 => some 0
    | 0, 1 => some 1
    | _, _ => none
  start := 0
  output q := some q

/-- Unconditional, non-degenerate non-vacuity of `IsMinimalMetallicDFAO`: a concrete 2-state
compliant metallic-mean DFAO over `Fin 2` (`d₁ = 1`) is minimal for `[([0], 0), ([1], 1)]`,
since no 0-state or 1-state compliant DFAO exists. -/
theorem exists_isMinimalMetallicDFAO_nonvacuous :
    ∃ M : PartialDFAO (Fin 2) (Fin 2) (Fin 2),
      IsMinimalMetallicDFAO M [([0], (0 : Fin 2)), ([1], 1)] := by
  refine ⟨nonvacMetallicDFAO, ⟨by decide, checkMetallicEncoding_sound (by decide), by decide⟩,
    ?_⟩
  rintro n hn ⟨M', hloop, hsat, hdict⟩
  simp only [Fintype.card_fin] at hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Fin.elim0 M'.start
  · have hn1 : n = 1 := by omega
    have h0 : M'.compute [0] = some 0 := hdict ([0], 0) (by simp)
    have h1 : M'.compute [1] = some 1 := hdict ([1], 1) (by simp)
    have hloop' : M'.step M'.start 0 = some M'.start :=
      (PartialDFAO.hasLeadingZeroLoop_iff M' 0).mp hloop
    have hout0 : M'.output M'.start = some 0 := by
      simpa [PartialDFAO.compute_def, PartialDFAO.eval_cons, hloop'] using h0
    simp only [PartialDFAO.compute_def, PartialDFAO.eval_cons, PartialDFAO.evalFrom_nil] at h1
    cases hst : M'.step M'.start 1 with
    | none => rw [hst] at h1; simp at h1
    | some q =>
      rw [hst, Option.bind_some] at h1
      have hq : q = M'.start := Fin.ext (by omega)
      rw [hq, hout0] at h1
      cases h1

end Papers.arxiv_2405_02727
