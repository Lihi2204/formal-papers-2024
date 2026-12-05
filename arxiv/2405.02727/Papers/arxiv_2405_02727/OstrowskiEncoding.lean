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


public import Papers.arxiv_2405_02727.EncodingSoundness
public import Papers.arxiv_2405_02727.PeriodicOstrowskiAutomata
import all Papers.arxiv_2405_02727.Defs
import Mathlib.Tactic.FinCases

/-!
# Section 5.2: Purely Periodic Ostrowski SAT Encoding Verification

Formalizes the Section 5.2 Table 3 Ostrowski base-DFA verification for `wal21DFAO` and
`cf0311DFAO`, the base-state `B4` encoding formulas (`arxiv2.tex:776–779`), the canonical power
dictionaries `wal21CanonPowerDict` and `cf0311CanonPowerDict`, their compliance theorems, and
non-vacuity of `IsMinimalOstrowskiBaseDFAO` from Aaron Barnoff, Curtis Bright, and Jeffrey Shallit,
*"Using finite automata to compute the base-`b` representation of the golden ratio and other
quadratic irrationals"* (`arXiv:2405.02727v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_02727

/-- Verification that `wal21OstBaseDFA` satisfies all three base-DFA hypotheses of the Section 5.2
minimality theorem: no nonzero self-loops, full reachability,
  and domain prefix-distinguishability. -/
theorem wal21OstBaseDFA_base_hypotheses :
    (∀ s : Fin 6, ∀ k : Fin 3, 1 ≤ k.val → wal21OstBaseDFA.step s k ≠ some s) ∧
      (∀ s : Fin 6, ∃ w : List (Fin 3), wal21OstBaseDFA.eval w = some s) ∧
      (∀ s₁ s₂ : Fin 6,
        (∀ u : List (Fin 3),
          wal21OstBaseDFA.evalFrom (some s₁) u ≠ none ↔
            wal21OstBaseDFA.evalFrom (some s₂) u ≠ none) → s₁ = s₂) := by
  refine ⟨by decide +kernel, fun s ↦ ⟨![[], [1], [2], [1, 1], [2, 0], [1, 1, 0]] s, ?_⟩, ?_⟩
  · fin_cases s <;> decide +kernel
  · intro s₁ s₂ heq
    have hdist : ∀ s₁ s₂ : Fin 6, s₁ ≠ s₂ →
        ∃ u ∈ ([[1], [2], [0, 2], [0, 0, 2]] : List (List (Fin 3))),
          (wal21OstBaseDFA.evalFrom (some s₁) u).isSome ≠
            (wal21OstBaseDFA.evalFrom (some s₂) u).isSome := by decide +kernel
    by_contra hne
    rcases hdist s₁ s₂ hne with ⟨u, _, hu⟩
    have hiff := heq u
    simp only [← Option.isSome_iff_ne_none] at hiff
    exact hu (Bool.eq_iff_iff.mpr hiff)

/-- Verification that `cf0311OstBaseDFA` satisfies all three base-DFA hypotheses of the Section 5.2
minimality theorem: no nonzero self-loops, full reachability,
  and domain prefix-distinguishability. -/
theorem cf0311OstBaseDFA_base_hypotheses :
    (∀ s : Fin 8, ∀ k : Fin 4, 1 ≤ k.val → cf0311OstBaseDFA.step s k ≠ some s) ∧
      (∀ s : Fin 8, ∃ w : List (Fin 4), cf0311OstBaseDFA.eval w = some s) ∧
      (∀ s₁ s₂ : Fin 8,
        (∀ u : List (Fin 4),
          cf0311OstBaseDFA.evalFrom (some s₁) u ≠ none ↔
            cf0311OstBaseDFA.evalFrom (some s₂) u ≠ none) → s₁ = s₂) := by
  refine ⟨by decide +kernel,
    fun s ↦ ⟨![[], [1], [2], [3], [1, 1], [2, 0], [1, 1, 0], [2, 0, 1]] s, ?_⟩, ?_⟩
  · fin_cases s <;> decide +kernel
  · intro s₁ s₂ heq
    have hdist : ∀ s₁ s₂ : Fin 8, s₁ ≠ s₂ →
        ∃ u ∈ ([[3], [1], [0, 3], [0, 0, 3]] : List (List (Fin 4))),
          (cf0311OstBaseDFA.evalFrom (some s₁) u).isSome ≠
            (cf0311OstBaseDFA.evalFrom (some s₂) u).isSome := by decide +kernel
    by_contra hne
    rcases hdist s₁ s₂ hne with ⟨u, _, hu⟩
    have hiff := heq u
    simp only [← Option.isSome_iff_ne_none] at hiff
    exact hu (Bool.eq_iff_iff.mpr hiff)

/-! #### Specialization to Base State `B4` in Figure 9 (Equations 776–779) -/

/-- Equation (776) for base state `B4` (`4 : Fin 6`) of `wal21OstBaseDFA`:
for all `i ≠ j` in `Q`, if `i` is related to `B4`, then `i` cannot transition to a `B2`-state on
labels `0` or `1`, and cannot transition to a `B5`-state on label `2`. -/
def SatisfiesWal21B4Encoding_a {Q Δ : Type*}
    (M : PartialDFAO (Fin 3) Q Δ) (bRel : Q → Fin 6 → Prop) : Prop :=
  ∀ i j : Q, i ≠ j →
    ((bRel i 4 ∧ bRel j 2 → ¬ M.hasTrans 0 i j) ∧
      (bRel i 4 ∧ bRel j 2 → ¬ M.hasTrans 1 i j) ∧
      (bRel i 4 ∧ bRel j 5 → ¬ M.hasTrans 2 i j))

/-- Definitional unfolding of `SatisfiesWal21B4Encoding_a`. -/
theorem satisfiesWal21B4Encoding_a_def {Q Δ : Type*}
    (M : PartialDFAO (Fin 3) Q Δ) (bRel : Q → Fin 6 → Prop) :
    SatisfiesWal21B4Encoding_a M bRel =
      (∀ i j : Q, i ≠ j →
        ((bRel i 4 ∧ bRel j 2 → ¬ M.hasTrans 0 i j) ∧
          (bRel i 4 ∧ bRel j 2 → ¬ M.hasTrans 1 i j) ∧
          (bRel i 4 ∧ bRel j 5 → ¬ M.hasTrans 2 i j))) := by rfl

/-- Equation (779) for base state `B4` (`4 : Fin 6`) of `wal21OstBaseDFA`:
for all `i ≠ j` in `Q`, any `k ∉ {2, 5}`, and any label `0 ≤ l ≤ 2`, if `i` is related to `B4`
and `j` is related to `k`, then `i` has no transition to `j` on `l`. -/
def SatisfiesWal21B4Encoding_b {Q Δ : Type*}
    (M : PartialDFAO (Fin 3) Q Δ) (bRel : Q → Fin 6 → Prop) : Prop :=
  ∀ i j : Q, i ≠ j →
    ∀ k : Fin 6, k ≠ 2 ∧ k ≠ 5 →
      ∀ l : Fin 3, bRel i 4 ∧ bRel j k → ¬ M.hasTrans l i j

/-- Definitional unfolding of `SatisfiesWal21B4Encoding_b`. -/
theorem satisfiesWal21B4Encoding_b_def {Q Δ : Type*}
    (M : PartialDFAO (Fin 3) Q Δ) (bRel : Q → Fin 6 → Prop) :
    SatisfiesWal21B4Encoding_b M bRel =
      (∀ i j : Q, i ≠ j →
        ∀ k : Fin 6, k ≠ 2 ∧ k ≠ 5 →
          ∀ l : Fin 3, bRel i 4 ∧ bRel j k → ¬ M.hasTrans l i j) := by rfl

/-- Every `(M, wal21OstBaseDFA, bRel)` satisfying `SatisfiesOstrowskiBaseEncoding` automatically
satisfies Equation (776) (`SatisfiesWal21B4Encoding_a`). -/
theorem SatisfiesOstrowskiBaseEncoding.satisfiesWal21B4Encoding_a {Q Δ : Type*}
    {M : PartialDFAO (Fin 3) Q Δ} {bRel : Q → Fin 6 → Prop}
    (h : SatisfiesOstrowskiBaseEncoding M wal21OstBaseDFA bRel) :
    SatisfiesWal21B4Encoding_a M bRel := by
  intro i j _
  refine ⟨h.transition_compat i j 4 2 0 (by decide +kernel),
    h.transition_compat i j 4 2 1 (by decide +kernel),
    h.transition_compat i j 4 5 2 (by decide +kernel)⟩

/-- Every `(M, wal21OstBaseDFA, bRel)` satisfying `SatisfiesOstrowskiBaseEncoding` automatically
satisfies Equation (779) (`SatisfiesWal21B4Encoding_b`). -/
theorem SatisfiesOstrowskiBaseEncoding.satisfiesWal21B4Encoding_b {Q Δ : Type*}
    {M : PartialDFAO (Fin 3) Q Δ} {bRel : Q → Fin 6 → Prop}
    (h : SatisfiesOstrowskiBaseEncoding M wal21OstBaseDFA bRel) :
    SatisfiesWal21B4Encoding_b M bRel := by
  intro i j _ k ⟨hk2, hk5⟩ l
  apply h.transition_compat i j 4 k l
  fin_cases k <;> fin_cases l <;>
    first | exact (hk2 rfl).elim | exact (hk5 rfl).elim | decide

private def checkOstrowskiBaseEncoding {c N M : ℕ} {Δ : Type*}
    (A : PartialDFAO (Fin (c + 1)) (Fin N) Δ)
    (B : PartialDFA (Fin (c + 1)) (Fin M))
    (bmap : Fin N → Fin M) : Bool :=
  (bmap A.start == B.start) &&
  (List.finRange N).all fun i ↦
    (List.finRange (c + 1)).all fun k ↦
      (if i != A.start || 1 ≤ k.val then A.step i k != some i else true) &&
      match A.step i k with
      | none => true
      | some j => B.step (bmap i) k == some (bmap j)

private theorem checkOstrowskiBaseEncoding_sound {c N M : ℕ} {Δ : Type*}
    {A : PartialDFAO (Fin (c + 1)) (Fin N) Δ}
    {B : PartialDFA (Fin (c + 1)) (Fin M)}
    {bmap : Fin N → Fin M} {bRel : Fin N → Fin M → Prop}
    (hb : ∀ i s, bRel i s ↔ bmap i = s)
    (hchk : checkOstrowskiBaseEncoding A B bmap = true) :
    SatisfiesOstrowskiBaseEncoding A B bRel := by
  rcases (Bool.and_eq_true _ _).mp hchk with ⟨hstart, hall⟩
  have hst : bmap A.start = B.start := beq_iff_eq.mp hstart
  have hcell : ∀ i k, (if i != A.start || 1 ≤ k.val then A.step i k != some i else true) = true ∧
      (match A.step i k with
        | none => true
        | some j => B.step (bmap i) k == some (bmap j)) = true := fun i k ↦
    (Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp hall i (List.mem_finRange i)) k
        (List.mem_finRange k))
  refine
    { no_start_nonzero_self_loop := fun k hk htrans ↦ by
        have h1 := (hcell A.start k).1
        rw [PartialDFAO.hasTrans_iff] at htrans
        simp [hk, htrans] at h1
      no_nonstart_self_loop := fun i hi k htrans ↦ by
        have h1 := (hcell i k).1
        rw [PartialDFAO.hasTrans_iff] at htrans
        simp [hi, htrans] at h1
      start_related := (hb A.start B.start).mpr hst
      at_most_one_base := fun i s t hne his hit ↦ by
        exact hne (((hb i s).mp his).symm.trans ((hb i t).mp hit))
      at_least_one_base := fun i ↦ ⟨bmap i, (hb i (bmap i)).mpr rfl⟩
      transition_compat := fun i j s t k hB ⟨his, hjt⟩ htrans ↦ by
        have h2 := (hcell i k).2
        rw [PartialDFAO.hasTrans_iff] at htrans
        rw [htrans] at h2
        have heq := beq_iff_eq.mp h2
        rw [(hb i s).mp his, (hb j t).mp hjt] at heq
        exact hB heq }

/-- The 12-state DFAO `wal21DFAO` and 6-state Ostrowski base DFA `wal21OstBaseDFA` from Figure 9
satisfy Table 3 (`SatisfiesOstrowskiBaseEncoding`) under `wal21BaseRel` and leading-zero
invariance. -/
theorem satisfiesOstrowskiBaseEncoding_wal21 :
    SatisfiesOstrowskiBaseEncoding wal21DFAO wal21OstBaseDFA wal21BaseRel ∧
      wal21DFAO.HasLeadingZeroLoop 0 :=
  ⟨checkOstrowskiBaseEncoding_sound (fun _ _ ↦ Iff.rfl) (by decide +kernel),
    wal21DFAO_hasLeadingZeroLoop⟩

/-- Verification that `wal21DFAO` and `wal21BaseRel` satisfy Equations (776) and (779) for base
state `B4`. -/
theorem wal21DFAO_satisfiesWal21B4Encoding :
    SatisfiesWal21B4Encoding_a wal21DFAO wal21BaseRel ∧
      SatisfiesWal21B4Encoding_b wal21DFAO wal21BaseRel :=
  ⟨satisfiesOstrowskiBaseEncoding_wal21.1.satisfiesWal21B4Encoding_a,
    satisfiesOstrowskiBaseEncoding_wal21.1.satisfiesWal21B4Encoding_b⟩

/-- The 16-state DFAO `cf0311DFAO` (Figure 8) satisfies `SatisfiesOstrowskiBaseEncoding` with
respect to `cf0311OstBaseDFA` and `cf0311BaseRel`, as well as leading-zero invariance. -/
theorem satisfiesOstrowskiBaseEncoding_cf0311 :
    SatisfiesOstrowskiBaseEncoding cf0311DFAO cf0311OstBaseDFA cf0311BaseRel ∧
      cf0311DFAO.HasLeadingZeroLoop 0 :=
  ⟨checkOstrowskiBaseEncoding_sound (fun _ _ ↦ Iff.rfl) (by decide +kernel),
    cf0311DFAO_hasLeadingZeroLoop⟩


/-- Initial power-of-`2` digit dictionary for `(√3 - 1)/2` in base `2` (Figure 9), including
`([0], 0)`. -/
def wal21Dict : List (List (Fin 3) × Fin 2) :=
  [([0], 0), ([1], 0), ([1, 0], 1), ([1, 0, 1], 0), ([1, 0, 0, 0], 1), ([1, 0, 1, 1, 0], 1)]

/-- Explicit formula for `wal21Dict`. -/
theorem wal21Dict_def : wal21Dict =
    [([0], 0), ([1], 0), ([1, 0], 1), ([1, 0, 1], 0), ([1, 0, 0, 0], 1), ([1, 0, 1, 1, 0], 1)] :=
  by rfl

/-- Initial power-of-`2` digit dictionary for `(√17 - 3)/4` in base `2` (Figure 8), including
`([0], 0)`. -/
def cf0311Dict : List (List (Fin 4) × Fin 2) :=
  [([0], 0), ([1], 0), ([2], 1), ([1, 0, 0], 0), ([1, 0, 0, 1], 0),
    ([2, 0, 0, 2], 0), ([1, 0, 0, 0, 0, 0], 1)]

/-- Explicit formula for `cf0311Dict`. -/
theorem cf0311Dict_def : cf0311Dict =
    [([0], 0), ([1], 0), ([2], 1), ([1, 0, 0], 0), ([1, 0, 0, 1], 0),
      ([2, 0, 0, 2], 0), ([1, 0, 0, 0, 0, 0], 1)] := by rfl



/-- `wal21DFAO` matches `wal21Dict` and is a compliant 12-state Ostrowski-base DFAO with respect
to `wal21OstBaseDFA`. -/
theorem wal21DFAO_matchesDictionary :
    MatchesDictionary wal21DFAO wal21Dict ∧
      IsCompliantOstrowskiBaseDFAO wal21DFAO wal21OstBaseDFA wal21Dict := by
  have hdict : MatchesDictionary wal21DFAO wal21Dict := by decide +kernel
  exact ⟨hdict, satisfiesOstrowskiBaseEncoding_wal21.2,
    ⟨wal21BaseRel, satisfiesOstrowskiBaseEncoding_wal21.1⟩, hdict⟩

/-- `cf0311DFAO` matches `cf0311Dict` and is a compliant 16-state Ostrowski-base DFAO with respect
to `cf0311OstBaseDFA`. -/
theorem cf0311DFAO_matchesDictionary :
    MatchesDictionary cf0311DFAO cf0311Dict ∧
      IsCompliantOstrowskiBaseDFAO cf0311DFAO cf0311OstBaseDFA cf0311Dict := by
  have hdict : MatchesDictionary cf0311DFAO cf0311Dict := by decide +kernel
  exact ⟨hdict, satisfiesOstrowskiBaseEncoding_cf0311.2,
    ⟨cf0311BaseRel, satisfiesOstrowskiBaseEncoding_cf0311.1⟩, hdict⟩


private theorem option_eq_some_fin_of_map_val {b : ℕ} {o : Option (Fin b)} {d : ℕ} (hd : d < b)
    (h : Option.map Fin.val o = some d) :
    o = some ⟨d, hd⟩ := by
  cases o with
  | none => cases h
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at h
    exact congrArg some (Fin.ext h)



/-- Canonical `N`-digit power-of-`2` dictionary for `(√3 - 1)/2` in base `2` (including
`([0], 0)`). -/
noncomputable def wal21CanonPowerDict (N : ℕ) : List (List (Fin 3) × Fin 2) :=
  canonPowerDict (fun i ↦ wal21Word (2 ^ i)) (by decide +kernel)
    (baseBDigit 2 ((Real.sqrt 3 - 1) / 2))
    (baseBDigit_lt (by decide +kernel) ((Real.sqrt 3 - 1) / 2)) 0 N

/-- Definitional unfolding of `wal21CanonPowerDict`. -/
theorem wal21CanonPowerDict_def (N : ℕ) :
    wal21CanonPowerDict N =
      canonPowerDict (fun i ↦ wal21Word (2 ^ i)) (by decide +kernel)
        (baseBDigit 2 ((Real.sqrt 3 - 1) / 2))
        (baseBDigit_lt (by decide +kernel) ((Real.sqrt 3 - 1) / 2)) 0 N := by
  rfl

/-- Canonical `N`-digit power-of-`2` dictionary for `(√17 - 3)/4` in base `2` (including
`([0], 0)`). -/
noncomputable def cf0311CanonPowerDict (N : ℕ) : List (List (Fin 4) × Fin 2) :=
  canonPowerDict (fun i ↦ cf0311Word (2 ^ i)) (by decide +kernel)
    (baseBDigit 2 ((Real.sqrt 17 - 3) / 4))
    (baseBDigit_lt (by decide +kernel) ((Real.sqrt 17 - 3) / 4)) 0 N

/-- Definitional unfolding of `cf0311CanonPowerDict`. -/
theorem cf0311CanonPowerDict_def (N : ℕ) :
    cf0311CanonPowerDict N =
      canonPowerDict (fun i ↦ cf0311Word (2 ^ i)) (by decide +kernel)
        (baseBDigit 2 ((Real.sqrt 17 - 3) / 4))
        (baseBDigit_lt (by decide +kernel) ((Real.sqrt 17 - 3) / 4)) 0 N := by
  rfl



/-- `wal21DFAO` is a compliant Ostrowski-base DFAO with respect to `wal21OstBaseDFA` for the
canonical power-of-`2` dictionary of arbitrary size `N`. -/
theorem wal21DFAO_compliant_canonPowerDict (N : ℕ) :
    IsCompliantOstrowskiBaseDFAO wal21DFAO wal21OstBaseDFA (wal21CanonPowerDict N) := by
  refine ⟨satisfiesOstrowskiBaseEncoding_wal21.2,
    ⟨wal21BaseRel, satisfiesOstrowskiBaseEncoding_wal21.1⟩, ?_⟩
  rw [wal21CanonPowerDict_def]
  refine matchesDictionary_canonPowerDict (by decide +kernel) wal21DFAO _ _ _ 0 N
    (by decide +kernel) ?_
  intro i _
  exact option_eq_some_fin_of_map_val (baseBDigit_lt (by decide +kernel) _ i)
    (wal21DFAO_computes_sqrtThreeSubOneDivTwo_base2 i)

/-- `cf0311DFAO` is a compliant Ostrowski-base DFAO with respect to `cf0311OstBaseDFA` for the
canonical power-of-`2` dictionary of arbitrary size `N`. -/
theorem cf0311DFAO_compliant_canonPowerDict (N : ℕ) :
    IsCompliantOstrowskiBaseDFAO cf0311DFAO cf0311OstBaseDFA (cf0311CanonPowerDict N) := by
  refine ⟨satisfiesOstrowskiBaseEncoding_cf0311.2,
    ⟨cf0311BaseRel, satisfiesOstrowskiBaseEncoding_cf0311.1⟩, ?_⟩
  rw [cf0311CanonPowerDict_def]
  refine matchesDictionary_canonPowerDict (by decide +kernel) cf0311DFAO _ _ _ 0 N
    (by decide +kernel) ?_
  intro i _
  exact option_eq_some_fin_of_map_val (baseBDigit_lt (by decide +kernel) _ i)
    (cf0311DFAO_computes_cf0311_base2 i)



private def nonvacOstrowskiBaseDFAO : PartialDFAO (Fin 3) (Fin 3) (Fin 2) where
  step q a := match q.val, a.val with
    | 0, 0 => some 0
    | 0, 1 => some 1
    | 1, 0 => some 2
    | _, _ => none
  start := 0
  output q := if q = 2 then some 1 else some 0

private def nonvacOstrowskiBaseMap : Fin 3 → Fin 6 := ![0, 1, 0]

/-- Unconditional, non-degenerate non-vacuity of `IsMinimalOstrowskiBaseDFAO`: a concrete 3-state
compliant Ostrowski-base DFAO with respect to `wal21OstBaseDFA` is minimal for
`[([0], 0), ([1, 0], 1)]`, since no `< 3`-state compliant DFAO exists. -/
theorem exists_isMinimalOstrowskiBaseDFAO_nonvacuous :
    ∃ M : PartialDFAO (Fin 3) (Fin 3) (Fin 2),
      IsMinimalOstrowskiBaseDFAO M wal21OstBaseDFA [([0], (0 : Fin 2)), ([1, 0], 1)] := by
  refine ⟨nonvacOstrowskiBaseDFAO, ⟨by decide +kernel, ⟨fun i s ↦ nonvacOstrowskiBaseMap i = s,
    checkOstrowskiBaseEncoding_sound (fun _ _ ↦ Iff.rfl) (by decide +kernel)⟩, by decide⟩, ?_⟩
  rintro n hn ⟨M', hloop, ⟨bRel, hb⟩, hdict⟩
  simp only [Fintype.card_fin] at hn
  have h0 : M'.compute [0] = some 0 := hdict ([0], 0) (by simp)
  have h10 : M'.compute [1, 0] = some 1 := hdict ([1, 0], 1) (by simp)
  have hloop' : M'.step M'.start 0 = some M'.start :=
    (PartialDFAO.hasLeadingZeroLoop_iff M' 0).mp hloop
  have hout0 : M'.output M'.start = some 0 := by
    simpa [PartialDFAO.compute_def, PartialDFAO.eval_cons, hloop'] using h0
  simp only [PartialDFAO.compute_def, PartialDFAO.eval_cons,
    PartialDFAO.evalFrom_cons] at h10
  cases hst1 : M'.step M'.start 1 with
  | none => rw [hst1] at h10; simp at h10
  | some q₁ =>
    rw [hst1, Option.bind_some] at h10
    cases hst0 : M'.step q₁ 0 with
    | none => rw [hst0] at h10; simp at h10
    | some q₂ =>
      rw [hst0, PartialDFAO.evalFrom_nil, Option.bind_some] at h10
      have hb0 : bRel M'.start 0 := hb.start_related
      rcases hb.at_least_one_base q₁ with ⟨s₁, hq1s1⟩
      have hB01 := hb.base_step_eq_some_of_hasTrans hb0 hq1s1 hst1
      have hs1 : s₁ = 1 := Option.some.inj (hB01.symm.trans (by decide +kernel))
      rw [hs1] at hq1s1
      rcases hb.at_least_one_base q₂ with ⟨s₂, hq2s2⟩
      have hB10 := hb.base_step_eq_some_of_hasTrans hq1s1 hq2s2 hst0
      have hs2 : s₂ = 0 := Option.some.inj (hB10.symm.trans (by decide +kernel))
      rw [hs2] at hq2s2
      have hne_01 : M'.start ≠ q₁ := fun h ↦ by
        rw [← h] at hq1s1
        exact hb.at_most_one_base M'.start 0 1 (by decide +kernel) hb0 hq1s1
      have hne_12 : q₁ ≠ q₂ := fun h ↦ by
        rw [← h] at hq2s2
        exact hb.at_most_one_base q₁ 1 0 (by decide +kernel) hq1s1 hq2s2
      have hne_02 : M'.start ≠ q₂ := fun h ↦ by
        rw [← h, hout0] at h10
        cases h10
      have hv0 : M'.start.val ≠ q₁.val := fun h ↦ hne_01 (Fin.ext h)
      have hv1 : q₁.val ≠ q₂.val := fun h ↦ hne_12 (Fin.ext h)
      have hv2 : M'.start.val ≠ q₂.val := fun h ↦ hne_02 (Fin.ext h)
      omega

end Papers.arxiv_2405_02727
