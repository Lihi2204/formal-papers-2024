module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A binary version of the
   Mahler-Popken complexity function", arXiv:2403.20073, https://arxiv.org/abs/2403.20073.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20073.Bounds

/-!
# Verified Dynamic Programming, Concrete Evaluations, and Counterexamples

This module formalizes the computational examples, tables, addition-chain comparisons, and
explicit counterexamples from Sections 2 and 3 of John M. Campbell, *"A binary version of the
Mahler–Popken complexity function"* (`arXiv:2403.20073`): verified bottom-up dynamic
programming (`binaryComplexityTable`, `binaryComplexityDP`), the `n = 20` correspondence example,
the first disagreement at `n = 23` and table `n = 2..23`, the sequence
`23, 43, 46, 59, 77, 83`, the table `n = 5..47` and `n = 47` example/erratum (`‖47‖ ≠ 8`), the
counterexample `n = 59` disproving Conjecture 1 (`\label{conjectureBraueranalogue}`,
`not_brauerAnalogueConjecture`), and Figure 1 separation at `n = 6` and `128`. Every declaration
is proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_20073

open _root_.Nat

/-! ### 1. Verified Bottom-Up Dynamic Programming -/

private def minPairSumN : ℕ → List ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, acc | _, [], _, acc | _, _, [], acc => acc
  | k + 1, a :: as, b :: bs, acc =>
    match min acc (a + b) with
    | 0 => minPairSumN k as bs 0
    | v + 1 => minPairSumN k as bs (v + 1)

private lemma minPairSumN_step (k a b : ℕ) (as bs : List ℕ) (acc : ℕ) :
    minPairSumN (k + 1) (a :: as) (b :: bs) acc = minPairSumN k as bs (min acc (a + b)) := by
  dsimp [minPairSumN]; cases min acc (a + b) <;> rfl

private lemma minPairSumN_le_acc : ∀ (k : ℕ) (l₁ l₂ : List ℕ) (acc : ℕ),
    minPairSumN k l₁ l₂ acc ≤ acc
  | 0, _, _, _ | _ + 1, [], _, _ | _ + 1, _ :: _, [], _ => le_rfl
  | k + 1, a :: as, b :: bs, acc => by
    rw [minPairSumN_step]
    exact (minPairSumN_le_acc k as bs _).trans (min_le_left _ _)

private lemma minPairSumN_le_getElem :
    ∀ (k : ℕ) (l₁ l₂ : List ℕ) (acc i : ℕ) (_hik : i < k)
      (h₁ : i < l₁.length) (h₂ : i < l₂.length),
      minPairSumN k l₁ l₂ acc ≤ l₁[i] + l₂[i]
  | 0, _, _, _, _, hik, _, _ => absurd hik (Nat.not_lt_zero _)
  | _ + 1, [], _, _, _, _, h₁, _ => absurd h₁ (Nat.not_lt_zero _)
  | _ + 1, _ :: _, [], _, _, _, _, h₂ => absurd h₂ (Nat.not_lt_zero _)
  | k + 1, a :: as, b :: bs, acc, 0, _, _, _ => by
    rw [minPairSumN_step]
    exact (minPairSumN_le_acc k as bs _).trans (min_le_right _ _)
  | k + 1, a :: as, b :: bs, acc, i + 1, hik, h₁, h₂ => by
    rw [minPairSumN_step]
    exact minPairSumN_le_getElem k as bs _ i (Nat.lt_of_succ_lt_succ hik)
      (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

private lemma minPairSumN_eq_or_exists :
    ∀ (k : ℕ) (l₁ l₂ : List ℕ) (acc : ℕ),
      minPairSumN k l₁ l₂ acc = acc ∨
        ∃ i : ℕ, i < k ∧ ∃ h₁ : i < l₁.length, ∃ h₂ : i < l₂.length,
          minPairSumN k l₁ l₂ acc = l₁[i] + l₂[i]
  | 0, _, _, _ | _ + 1, [], _, _ | _ + 1, _ :: _, [], _ => Or.inl rfl
  | k + 1, a :: as, b :: bs, acc => by
    rw [minPairSumN_step]
    rcases minPairSumN_eq_or_exists k as bs (min acc (a + b)) with h | ⟨i, hik, h₁, h₂, hi⟩
    · rcases min_choice acc (a + b) with hm | hm
      · exact Or.inl (h.trans hm)
      · exact Or.inr ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _, h.trans hm⟩
    · exact Or.inr ⟨i + 1, Nat.succ_lt_succ hik, Nat.succ_lt_succ h₁, Nat.succ_lt_succ h₂, hi⟩

private def minDivAux (fwd rev : List ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, d, acc =>
    if n < d * d then acc
    else
      let acc' := if n % d = 0 then min acc (fwd.getD d n + rev.getD (n - 1 - n / d) n) else acc
      minDivAux fwd rev n fuel (d + 1) acc'

private lemma minDivAux_le_acc (fwd rev : List ℕ) (n : ℕ) :
    ∀ (fuel d acc : ℕ), minDivAux fwd rev n fuel d acc ≤ acc
  | 0, _, _ => le_rfl
  | fuel + 1, d, acc => by
    dsimp [minDivAux]; split_ifs
    exacts [le_rfl, (minDivAux_le_acc fwd rev n fuel _ _).trans (min_le_left _ _),
      minDivAux_le_acc fwd rev n fuel _ _]

private lemma minDivAux_le_divisor (fwd rev : List ℕ) (n : ℕ) :
    ∀ (fuel d₀ acc d : ℕ), d₀ ≤ d → d < d₀ + fuel → d * d ≤ n → n % d = 0 →
      minDivAux fwd rev n fuel d₀ acc ≤ fwd.getD d n + rev.getD (n - 1 - n / d) n
  | 0, _, _, _, hd0, hdf, _, _ => by omega
  | fuel + 1, d₀, acc, d, hd0, hdf, hsq, hmod => by
    dsimp [minDivAux]
    have hnot : ¬ (n < d₀ * d₀) := by have := Nat.mul_le_mul hd0 hd0; omega
    simp only [hnot, ↓reduceIte]
    rcases eq_or_lt_of_le hd0 with rfl | hlt
    · simp only [hmod, ↓reduceIte]
      exact (minDivAux_le_acc fwd rev n fuel (d₀ + 1) _).trans (min_le_right _ _)
    · exact minDivAux_le_divisor fwd rev n fuel (d₀ + 1) _ d (by omega) (by omega) hsq hmod

private lemma minDivAux_eq_or_exists (fwd rev : List ℕ) (n : ℕ) :
    ∀ (fuel d₀ acc : ℕ),
      minDivAux fwd rev n fuel d₀ acc = acc ∨
        ∃ d : ℕ, d₀ ≤ d ∧ d * d ≤ n ∧ n % d = 0 ∧
          minDivAux fwd rev n fuel d₀ acc = fwd.getD d n + rev.getD (n - 1 - n / d) n
  | 0, _, _ => Or.inl rfl
  | fuel + 1, d₀, acc => by
    dsimp [minDivAux]; split_ifs with hlt hmod
    · exact Or.inl rfl
    · rcases minDivAux_eq_or_exists fwd rev n fuel (d₀ + 1)
          (min acc (fwd.getD d₀ n + rev.getD (n - 1 - n / d₀) n)) with
        h | ⟨d, hd, hsq, hm, he⟩
      · rcases min_choice acc (fwd.getD d₀ n + rev.getD (n - 1 - n / d₀) n) with hm | hm
        · exact Or.inl (h.trans hm)
        · exact Or.inr ⟨d₀, le_rfl, by omega, hmod, h.trans hm⟩
      · exact Or.inr ⟨d, by omega, hsq, hm, he⟩
    · rcases minDivAux_eq_or_exists fwd rev n fuel (d₀ + 1) acc with
        h | ⟨d, hd, hsq, hm, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, by omega, hsq, hm, he⟩

private def binaryComplexityStepRev (rev : List ℕ) : ℕ :=
  let n := rev.length
  if n = 0 then 0
  else if n ≤ 2 then 1
  else
    let fwd := rev.reverse
    minDivAux fwd rev n n 2 (minPairSumN (n / 2) fwd.tail rev n)

private def binaryComplexityLoop : ℕ → List ℕ → List ℕ
  | 0, rev => rev
  | rem + 1, rev =>
    match binaryComplexityStepRev rev with
    | 0 => binaryComplexityLoop rem (0 :: rev)
    | k + 1 => binaryComplexityLoop rem ((k + 1) :: rev)

private lemma binaryComplexityLoop_add (a b : ℕ) (rev : List ℕ) :
    binaryComplexityLoop (a + b) rev = binaryComplexityLoop a (binaryComplexityLoop b rev) := by
  induction b generalizing rev with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]; dsimp [binaryComplexityLoop]
    cases binaryComplexityStepRev rev <;> exact ih _

private def binaryComplexityRev (N : ℕ) : List ℕ := binaryComplexityLoop N [0]

private lemma binaryComplexityRev_zero : binaryComplexityRev 0 = [0] := rfl

private lemma binaryComplexityRev_succ (n : ℕ) :
    binaryComplexityRev (n + 1) =
      binaryComplexityStepRev (binaryComplexityRev n) :: binaryComplexityRev n := by
  have h : binaryComplexityRev (n + 1) = binaryComplexityLoop (1 + n) [0] := by
    rw [binaryComplexityRev, Nat.add_comm]
  rw [h, binaryComplexityLoop_add]; dsimp [binaryComplexityLoop]
  change (match binaryComplexityStepRev (binaryComplexityRev n) with
    | 0 => 0 :: binaryComplexityRev n | k + 1 => (k + 1) :: binaryComplexityRev n) = _
  cases binaryComplexityStepRev (binaryComplexityRev n) <;> rfl

/-- Bottom-up dynamic-programming table `[‖0‖₂, ‖1‖₂, ..., ‖N‖₂]` of length `N + 1`. -/
def binaryComplexityTable (N : ℕ) : List ℕ := (binaryComplexityRev N).reverse

/-- Computable dynamic-programming evaluator for binary complexity. -/
def binaryComplexityDP (n : ℕ) : ℕ := (binaryComplexityTable n)[n]?.getD 0

/-- Definitional equality for `binaryComplexityDP`. -/
theorem binaryComplexityDP_def (n : ℕ) :
    binaryComplexityDP n = (binaryComplexityTable n)[n]?.getD 0 := by rfl

private lemma binaryComplexityRev_length (N : ℕ) : (binaryComplexityRev N).length = N + 1 := by
  induction N with | zero => rfl | succ n ih => simp [binaryComplexityRev_succ, ih]

/-- `binaryComplexityTable N` always has length `N + 1`. -/
theorem binaryComplexityTable_length (N : ℕ) :
    (binaryComplexityTable N).length = N + 1 := by
  simp [binaryComplexityTable, binaryComplexityRev_length]

private lemma list_getD_eq_of_lt {l : List ℕ} {k d : ℕ} (hk : k < l.length) :
    l.getD k d = l[k] := by simp [List.getD_eq_getElem?_getD, hk]

private lemma binaryComplexityStepRev_eq {rev : List ℕ} {n : ℕ} (hlen : rev.length = n)
    (hspec : ∀ k : ℕ, k < n → rev.reverse[k]? = some (binaryComplexity k)) :
    binaryComplexityStepRev rev = binaryComplexity n := by
  have hrev_len : rev.reverse.length = n := by simp [hlen]
  have hget : ∀ k : ℕ, (hk : k < n) → rev.reverse[k]'(hrev_len ▸ hk) = binaryComplexity k := by
    intro k hk; have := hspec k hk
    rw [List.getElem?_eq_getElem (hrev_len ▸ hk)] at this; exact Option.some.inj this
  have hrev_idx : ∀ k : ℕ, (hk : k < n) → rev[n - 1 - k]'(by omega) = binaryComplexity k := by
    intro k hk
    have hidx : rev[n - 1 - k]'(by omega) = rev.reverse[k]'(hrev_len ▸ hk) := by
      simp only [List.getElem_reverse, hlen]
    exact hidx.trans (hget k hk)
  have hfgetD : ∀ k : ℕ, k < n → rev.reverse.getD k n = binaryComplexity k := by
    intro k hk; rw [list_getD_eq_of_lt (by omega), hget k hk]
  have hrgetD : ∀ k : ℕ, k < n → rev.getD (n - 1 - k) n = binaryComplexity k := by
    intro k hk; rw [list_getD_eq_of_lt (by omega), hrev_idx k hk]
  dsimp [binaryComplexityStepRev]; rw [hlen]
  split_ifs with h0 h2
  · subst h0; simp
  · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> simp
  · have hn3 : 3 ≤ n := by omega
    set addMin := minPairSumN (n / 2) rev.reverse.tail rev n
    set res := minDivAux rev.reverse rev n n 2 addMin
    set S := {k : ℕ | ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
        k = binaryComplexity d + binaryComplexity (n / d)} ∪
      {k : ℕ | ∃ η : ℕ, 1 ≤ η ∧ η < n ∧ k = binaryComplexity η + binaryComplexity (n - η)}
    have hS_ne : S.Nonempty :=
      ⟨binaryComplexity 1 + binaryComplexity (n - 1), Or.inr ⟨1, le_rfl, by omega, rfl⟩⟩
    have hpair_val : ∀ (i : ℕ) (_hik : i < n / 2)
        (h1 : i < rev.reverse.tail.length) (h2 : i < rev.length),
        rev.reverse.tail[i]'h1 + rev[i]'h2 =
          binaryComplexity (i + 1) + binaryComplexity (n - (i + 1)) := by
      intro i _ h1 h2
      have h1' : rev.reverse.tail[i]'h1 = rev.reverse[i + 1]'(by omega) := by rw [List.getElem_tail]
      have h2' : rev[i]'h2 = rev[n - 1 - (n - (i + 1))]'(by omega) := by congr 1; omega
      rw [h1', h2', hget (i + 1) (by omega), hrev_idx (n - (i + 1)) (by omega)]
    have hadd_mem : addMin ∈ S := by
      rcases minPairSumN_eq_or_exists (n / 2) rev.reverse.tail rev n with
        heq | ⟨i, hik, h1, h2, hi⟩
      · have hle := minPairSumN_le_getElem (n / 2) rev.reverse.tail rev n 0
          (by omega) (by simp [hlen]; omega) (by omega)
        rw [hpair_val 0 (by omega) (by simp [hlen]; omega) (by omega),
          show (0 + 1 : ℕ) = 1 from rfl, binaryComplexity_one] at hle
        have := binaryComplexity_le_self (n - 1)
        exact Or.inr ⟨1, le_rfl, by omega, by rw [binaryComplexity_one]; omega⟩
      · rw [hpair_val i hik h1 h2] at hi; exact Or.inr ⟨i + 1, by omega, by omega, hi⟩
    have hres_mem : res ∈ S := by
      rcases minDivAux_eq_or_exists rev.reverse rev n n 2 addMin with
        h | ⟨d, hd2, hsq, hmod, he⟩
      · dsimp only [res]; rwa [h]
      · have hdn : d < n := by
          have : d < d * d := by nlinarith
          omega
        rw [hfgetD d hdn, hrgetD (n / d) (Nat.div_lt_self (by omega) (by omega))] at he
        exact Or.inl ⟨d, Nat.dvd_of_mod_eq_zero hmod, by omega, hdn, he⟩
    have hle_sInf : res ≤ binaryComplexity n := by
      rw [binaryComplexity_eq_sInf_proper hn3]
      rcases Nat.sInf_mem hS_ne with ⟨d, hd, hd1, hdn, hk⟩ | ⟨η, hη1, hηn, hk⟩
      · wlog hsq : d * d ≤ n generalizing d hk
        · have hq1 : 1 < n / d := by have := Nat.mul_div_cancel' hd; nlinarith
          have hqsq : (n / d) * (n / d) ≤ n := by have := Nat.mul_div_cancel' hd; nlinarith
          exact this (n / d) (Nat.div_dvd_of_dvd hd) hq1 (Nat.div_lt_self (by omega) hd1)
            (by rw [hk, Nat.div_div_self hd (by omega), Nat.add_comm]) hqsq
        have hstep := minDivAux_le_divisor rev.reverse rev n n 2 addMin d hd1 (by omega) hsq
          (Nat.mod_eq_zero_of_dvd hd)
        rwa [hfgetD d hdn, hrgetD (n / d) (Nat.div_lt_self (by omega) hd1), ← hk] at hstep
      · wlog hη : η ≤ n / 2 generalizing η hk
        · exact this (n - η) (by omega) (by omega)
            (by rw [hk, show n - (n - η) = η by omega, Nat.add_comm]) (by omega)
        have hp := minPairSumN_le_getElem (n / 2) rev.reverse.tail rev n (η - 1)
          (by omega) (by simp [hlen]; omega) (by omega)
        rw [hpair_val (η - 1) (by omega) (by simp [hlen]; omega) (by omega),
          show η - 1 + 1 = η by omega] at hp
        exact (minDivAux_le_acc rev.reverse rev n n 2 addMin).trans (hk ▸ hp)
    exact le_antisymm hle_sInf
      (by rw [binaryComplexity_eq_sInf_proper hn3]; exact Nat.sInf_le hres_mem)

/-- Every entry `k ≤ N` of `binaryComplexityTable N` equals `some (binaryComplexity k)`. -/
theorem binaryComplexityTable_getElem_eq {N k : ℕ} (hk : k ≤ N) :
    (binaryComplexityTable N)[k]? = some (binaryComplexity k) := by
  induction N generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [binaryComplexityTable, binaryComplexityRev_zero]
  | succ n ih =>
    simp only [binaryComplexityTable, binaryComplexityRev_succ, List.reverse_cons]
    have hlen_rev : (binaryComplexityRev n).length = n + 1 := binaryComplexityRev_length n
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [List.getElem?_append_right (by simp [hlen_rev]),
        show (binaryComplexityRev n).reverse.length = n + 1 by simp [hlen_rev],
        Nat.sub_self, List.getElem?_cons_zero]
      exact congrArg some (binaryComplexityStepRev_eq hlen_rev (fun j hj ↦ ih (by omega)))
    · rw [List.getElem?_append_left (by simp [hlen_rev]; omega)]; exact ih (by omega)

/-- Correctness of the dynamic-programming evaluator: `binaryComplexityDP n = binaryComplexity n`
for every `n : ℕ`. -/
theorem binaryComplexityDP_eq (n : ℕ) : binaryComplexityDP n = binaryComplexity n := by
  rw [binaryComplexityDP_def, binaryComplexityTable_getElem_eq le_rfl]; rfl

/-! ### 2. Evaluable Helpers and Verified DP Table (`n ≤ 83`) -/

private def bitWeightAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + bitWeightAux fuel (n / 2)

private lemma bitWeightAux_eq_popcount :
    ∀ (fuel n : ℕ), n ≤ fuel → bitWeightAux fuel n = n.popcount
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this
    simp [bitWeightAux]
  | fuel + 1, n, hn => by
    dsimp [bitWeightAux]; split_ifs with h0
    · subst h0; simp
    · rw [bitWeightAux_eq_popcount fuel (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have heq : n = 2 * (n / 2) := by omega
        conv_rhs => rw [heq, popcount_two_mul]
        omega
      · have heq : n = 2 * (n / 2) + 1 := by omega
        conv_rhs => rw [heq, popcount_two_mul_add_one]
        omega

private def bitWeight (n : ℕ) : ℕ := bitWeightAux n n

private lemma bitWeight_eq_popcount (n : ℕ) : bitWeight n = n.popcount :=
  bitWeightAux_eq_popcount n n le_rfl

private def checkChainSteps (l : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkChainSteps l k &&
    (List.range (k + 1)).any fun i ↦
      (List.range (k + 1)).any fun j ↦ l.getD i 0 + l.getD j 0 == l.getD (k + 1) 0

private def isAdditionChainBool (l : List ℕ) (n : ℕ) : Bool :=
  !l.isEmpty && (l.getD 0 0 == 1) && (l.getLastD 0 == n) && checkChainSteps l (l.length - 1)

private lemma checkChainSteps_spec {l : List ℕ} :
    ∀ (m : ℕ), m < l.length → checkChainSteps l m = true →
      ∀ (k : ℕ) (hk : k < l.length), 1 ≤ k → k ≤ m →
        ∃ (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k),
          l[k]'hk = l[i]'(Nat.lt_trans hi hk) + l[j]'(Nat.lt_trans hj hk)
  | 0, _, _, _, _, _, hk0 => by omega
  | m + 1, hm, hchk, k, hk, hk1, hkm => by
    simp only [checkChainSteps, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      beq_iff_eq] at hchk
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · obtain ⟨i, hi, j, hj, heq⟩ := hchk.2
      rw [list_getD_eq_of_lt (Nat.lt_trans hi hk), list_getD_eq_of_lt (Nat.lt_trans hj hk),
        list_getD_eq_of_lt hk] at heq
      exact ⟨i, hi, j, hj, heq.symm⟩
    · exact checkChainSteps_spec m (by omega) hchk.1 k hk hk1 (by omega)

private lemma isAdditionChain_of_bool {l : List ℕ} {n : ℕ}
    (h : isAdditionChainBool l n = true) : IsAdditionChain l n := by
  cases l with
  | nil => simp [isAdditionChainBool] at h
  | cons a t =>
    simp only [isAdditionChainBool, List.isEmpty_cons, Bool.not_false, Bool.true_and,
      Bool.and_eq_true, beq_iff_eq] at h
    have hne : a :: t ≠ [] := List.cons_ne_nil a t
    rw [isAdditionChain_iff]
    refine ⟨hne, h.1.1, ?_, fun k hk hk1 ↦
      checkChainSteps_spec ((a :: t).length - 1) (by omega) h.2 k hk hk1 (by omega)⟩
    have hlastD : (a :: t).getLastD 0 = (a :: t).getLast hne := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]
      rfl
    exact hlastD ▸ h.1.2

private def table83Data : List ℕ :=
  [0, 1, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 6, 5, 6, 6, 7, 5, 6, 6, 6, 6, 7,
   6, 7, 5, 6, 6, 7, 6, 7, 7, 7, 6, 7, 7, 8, 7, 7, 8, 8, 6, 7, 7, 7, 7, 8, 7, 8, 7, 8, 8, 9,
   7, 8, 8, 8, 6, 7, 7, 8, 7, 8, 8, 9, 7, 8, 8, 8, 8, 9, 8, 9, 7, 8, 8, 9]

private theorem binaryComplexityTable_83 : binaryComplexityTable 83 = table83Data := by decide

private lemma bc83 (k v : ℕ) (hk : k ≤ 83 := by decide)
    (hv : table83Data[k]? = some v := by decide) : binaryComplexity k = v :=
  Option.some.inj
    ((binaryComplexityTable_getElem_eq hk).symm.trans (binaryComplexityTable_83 ▸ hv))

private lemma map_bc_range (off len : ℕ) (hle : off + len ≤ 84) :
    (List.range len).map (fun i ↦ binaryComplexity (i + off)) =
      (List.range len).map (fun i ↦ table83Data[i + off]?.getD 0) := by
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [← binaryComplexityTable_83, binaryComplexityTable_getElem_eq (N := 83) (by omega)]; rfl

private lemma acl2 (n l : ℕ) (hp : bitWeight n = 2 := by decide)
    (hl : 2 ^ l ≤ n ∧ n < 2 ^ (l + 1) := by decide) : additionChainLength n = l + 1 := by
  have := Nat.one_le_pow l 2 (by decide)
  rw [bitWeight_eq_popcount] at hp
  rw [additionChainLength_of_popcount_eq_two hp,
    (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr hl]

private lemma acl3 (n l : ℕ) (hp : bitWeight n = 3 := by decide)
    (hl : 2 ^ l ≤ n ∧ n < 2 ^ (l + 1) := by decide) : additionChainLength n = l + 2 := by
  have := Nat.one_le_pow l 2 (by decide)
  rw [bitWeight_eq_popcount] at hp
  rw [additionChainLength_of_popcount_eq_three hp,
    (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr hl]

private lemma aclGe3 (n l : ℕ) (c : List ℕ) (hp : 3 ≤ bitWeight n := by decide)
    (hl : 2 ^ l ≤ n ∧ n < 2 ^ (l + 1) := by decide)
    (hc : isAdditionChainBool c n = true := by decide)
    (_hlen : c.length - 1 = l + 2 := by rfl) : additionChainLength n = l + 2 := by
  have := Nat.one_le_pow l 2 (by decide)
  rw [bitWeight_eq_popcount] at hp
  have hlog : Nat.log 2 n = l := (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr hl
  have hlo := natLog_two_add_two_le_additionChainLength_of_three_le_popcount hp
  have hup := additionChainLength_le_of_isAdditionChain (isAdditionChain_of_bool hc)
  omega

/-! ### 3. Correspondence Example for `n = 20` -/

/-- Explicit shortest addition chain `[1, 2, 4, 5, 10, 20]` for `20`. -/
def chain20 : List ℕ := [1, 2, 4, 5, 10, 20]

/-- Definitional equality for `chain20`. -/
theorem chain20_def : chain20 = [1, 2, 4, 5, 10, 20] := by rfl

/-- `chain20` is a valid addition chain for `20`. -/
theorem isAdditionChain_chain20 : IsAdditionChain chain20 20 := isAdditionChain_of_bool (by decide)

/-- The addition chain `chain20` has length `5`. -/
theorem chain20_length : chain20.length - 1 = 5 := by rfl

/-- The shortest addition chain length of `20` equals `5`. -/
theorem additionChainLength_20 : additionChainLength 20 = 5 := acl2 20 4

/-- Witness `2`-ary expression tree `(2 * 2 + 1) * 2 * 2` for `20`. -/
def tree20 : Nat.AddMulExpr :=
  .mul (.mul (.add (.mul (.leaf 2) (.leaf 2)) (.leaf 1)) (.leaf 2)) (.leaf 2)

/-- Definitional equality for `tree20`. -/
theorem tree20_def :
    tree20 = .mul (.mul (.add (.mul (.leaf 2) (.leaf 2)) (.leaf 1)) (.leaf 2)) (.leaf 2) := by
  rfl

/-- `tree20` uses only leaf constants in `{1, 2}`. -/
theorem tree20_isMAry : IsMAry 2 tree20 := by rw [tree20_def]; decide

/-- `tree20` evaluates to `20`. -/
theorem tree20_eval : tree20.eval = 20 := by rw [tree20_def]; decide

/-- `tree20` has five leaves. -/
theorem tree20_leafCount : tree20.leafCount = 5 := by rw [tree20_def]; decide

/-- The binary complexity of `20` equals `5`. -/
theorem binaryComplexity_20 : binaryComplexity 20 = 5 := bc83 20 5

/-- For `n = 20`, binary complexity agrees with shortest addition chain length (`5`). -/
theorem binaryComplexity_20_eq_additionChainLength_20 :
    binaryComplexity 20 = additionChainLength 20 := by
  rw [binaryComplexity_20, additionChainLength_20]

/-! ### 4. First Disagreement at `n = 23` and Agreement Table (`n = 2..23`) -/

/-- First `2`-ary expression tree `((2 * 2 + 1) * 2 + 1) * 2 + 1` for `23`. -/
def tree23_1 : Nat.AddMulExpr :=
  .add (.mul (.add (.mul (.add (.mul (.leaf 2) (.leaf 2)) (.leaf 1)) (.leaf 2)) (.leaf 1))
    (.leaf 2)) (.leaf 1)

/-- Second `2`-ary expression tree `(2 * 2 + 1) * 2 * 2 + 1 + 2` for `23`. -/
def tree23_2 : Nat.AddMulExpr :=
  .add (.add (.mul (.mul (.add (.mul (.leaf 2) (.leaf 2)) (.leaf 1)) (.leaf 2)) (.leaf 2))
    (.leaf 1)) (.leaf 2)

/-- Third `2`-ary expression tree `((2 + 2 + 1) * 2 + 1) * 2 + 1` for `23`. -/
def tree23_3 : Nat.AddMulExpr :=
  .add (.mul (.add (.mul (.add (.add (.leaf 2) (.leaf 2)) (.leaf 1)) (.leaf 2)) (.leaf 1))
    (.leaf 2)) (.leaf 1)

/-- Fourth `2`-ary expression tree `(2 + 2 + 1) * 2 * 2 + (1 + 2)` for `23`. -/
def tree23_4 : Nat.AddMulExpr :=
  .add (.mul (.mul (.add (.add (.leaf 2) (.leaf 2)) (.leaf 1)) (.leaf 2)) (.leaf 2))
    (.add (.leaf 1) (.leaf 2))

/-- Definitional equality for `tree23_1`. -/
theorem tree23_1_def :
    tree23_1 = .add (.mul (.add (.mul (.add (.mul (.leaf 2) (.leaf 2)) (.leaf 1)) (.leaf 2))
      (.leaf 1)) (.leaf 2)) (.leaf 1) := by rfl

/-- Definitional equality for `tree23_2`. -/
theorem tree23_2_def :
    tree23_2 = .add (.add (.mul (.mul (.add (.mul (.leaf 2) (.leaf 2)) (.leaf 1)) (.leaf 2))
      (.leaf 2)) (.leaf 1)) (.leaf 2) := by rfl

/-- Definitional equality for `tree23_3`. -/
theorem tree23_3_def :
    tree23_3 = .add (.mul (.add (.mul (.add (.add (.leaf 2) (.leaf 2)) (.leaf 1)) (.leaf 2))
      (.leaf 1)) (.leaf 2)) (.leaf 1) := by rfl

/-- Definitional equality for `tree23_4`. -/
theorem tree23_4_def :
    tree23_4 = .add (.mul (.mul (.add (.add (.leaf 2) (.leaf 2)) (.leaf 1)) (.leaf 2)) (.leaf 2))
      (.add (.leaf 1) (.leaf 2)) := by rfl

/-- `tree23_1` is `2`-ary, evaluates to `23`, and has `7` leaves. -/
theorem tree23_1_spec : IsMAry 2 tree23_1 ∧ tree23_1.eval = 23 ∧ tree23_1.leafCount = 7 := by
  rw [tree23_1_def]; decide

/-- `tree23_2` is `2`-ary, evaluates to `23`, and has `7` leaves. -/
theorem tree23_2_spec : IsMAry 2 tree23_2 ∧ tree23_2.eval = 23 ∧ tree23_2.leafCount = 7 := by
  rw [tree23_2_def]; decide

/-- `tree23_3` is `2`-ary, evaluates to `23`, and has `7` leaves. -/
theorem tree23_3_spec : IsMAry 2 tree23_3 ∧ tree23_3.eval = 23 ∧ tree23_3.leafCount = 7 := by
  rw [tree23_3_def]; decide

/-- `tree23_4` is `2`-ary, evaluates to `23`, and has `7` leaves. -/
theorem tree23_4_spec : IsMAry 2 tree23_4 ∧ tree23_4.eval = 23 ∧ tree23_4.leafCount = 7 := by
  rw [tree23_4_def]; decide

/-- The binary complexity of `23` equals `7`. -/
theorem binaryComplexity_23 : binaryComplexity 23 = 7 := bc83 23 7

/-- Explicit shortest addition chain `[1, 2, 3, 5, 10, 20, 23]` for `23`. -/
def chain23 : List ℕ := [1, 2, 3, 5, 10, 20, 23]

/-- Definitional equality for `chain23`. -/
theorem chain23_def : chain23 = [1, 2, 3, 5, 10, 20, 23] := by rfl

/-- `chain23` is a valid addition chain for `23`. -/
theorem isAdditionChain_chain23 : IsAdditionChain chain23 23 := isAdditionChain_of_bool (by decide)

/-- The shortest addition chain length of `23` equals `6`. -/
theorem additionChainLength_23 : additionChainLength 23 = 6 := aclGe3 23 4 chain23

/-- Verified binary complexity values `‖n‖₂` for `2 ≤ n ≤ 23`. -/
theorem binaryComplexity_range_2_23 :
    (List.range 22).map (fun i ↦ binaryComplexity (i + 2)) =
      [1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 6, 5, 6, 6, 7] := by
  rw [map_bc_range 2 22 (by decide)]; decide

/-- Verified shortest addition chain lengths `ℓ(n)` for `2 ≤ n ≤ 23`. -/
theorem additionChainLength_range_2_23 :
    (List.range 22).map (fun i ↦ additionChainLength (i + 2)) =
      [1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 6, 5, 6, 6, 6] := by
  have h8 : additionChainLength 8 = 3 := additionChainLength_two_pow 3
  have h16 : additionChainLength 16 = 4 := additionChainLength_two_pow 4
  simp [List.range_succ, additionChainLength_two, additionChainLength_three,
    additionChainLength_four, acl2 5 2, acl2 6 2, additionChainLength_seven, h8, acl2 9 3,
    acl2 10 3, acl3 11 3, acl2 12 3, acl3 13 3, acl3 14 3, additionChainLength_fifteen, h16,
    acl2 17 4, acl2 18 4, acl3 19 4, additionChainLength_20, acl3 21 4, acl3 22 4,
    additionChainLength_23]

/-- Binary complexity and shortest addition chain length agree for all `2 ≤ n ≤ 22`. -/
theorem binaryComplexity_eq_additionChainLength_of_le_22 {n : ℕ} (hn2 : 2 ≤ n) (hn22 : n ≤ 22) :
    binaryComplexity n = additionChainLength n := by
  have hi : n - 2 < 21 := by omega
  have htake : ((List.range 22).map (fun i ↦ binaryComplexity (i + 2))).take 21 =
      ((List.range 22).map (fun i ↦ additionChainLength (i + 2))).take 21 := by
    rw [binaryComplexity_range_2_23, additionChainLength_range_2_23]
    decide
  have h := congrArg (fun l : List ℕ ↦ l[n - 2]?) htake
  simp only [List.getElem?_take, hi, ↓reduceIte, List.getElem?_map,
    List.getElem?_range (by omega : n - 2 < 22), Option.map_some,
    show n - 2 + 2 = n by omega] at h
  exact Option.some.inj h

/-- `n = 23` is the smallest integer `n ≥ 2` at which `‖n‖₂ ≠ ℓ(n)`. -/
theorem first_disagreement_23 :
    (∀ n : ℕ, 2 ≤ n → n < 23 → binaryComplexity n = additionChainLength n) ∧
      binaryComplexity 23 ≠ additionChainLength 23 :=
  ⟨fun _ hn2 hn23 ↦ binaryComplexity_eq_additionChainLength_of_le_22 hn2 (by omega), by
    rw [binaryComplexity_23, additionChainLength_23]; decide⟩

/-! ### 5. Non-Equality Sequence `23, 43, 46, 59, 77, 83` -/

/-- Explicit shortest addition chain `[1, 2, 3, 5, 10, 20, 40, 43]` for `43`. -/
def chain43 : List ℕ := [1, 2, 3, 5, 10, 20, 40, 43]

/-- Definitional equality for `chain43`. -/
theorem chain43_def : chain43 = [1, 2, 3, 5, 10, 20, 40, 43] := by rfl

/-- `chain43` is a valid addition chain for `43`. -/
theorem isAdditionChain_chain43 : IsAdditionChain chain43 43 := isAdditionChain_of_bool (by decide)

/-- The shortest addition chain length of `43` equals `7`. -/
theorem additionChainLength_43 : additionChainLength 43 = 7 := aclGe3 43 5 chain43

/-- Explicit shortest addition chain `[1, 2, 3, 5, 10, 20, 23, 46]` for `46`. -/
def chain46 : List ℕ := [1, 2, 3, 5, 10, 20, 23, 46]

/-- Definitional equality for `chain46`. -/
theorem chain46_def : chain46 = [1, 2, 3, 5, 10, 20, 23, 46] := by rfl

/-- `chain46` is a valid addition chain for `46`. -/
theorem isAdditionChain_chain46 : IsAdditionChain chain46 46 := isAdditionChain_of_bool (by decide)

/-- The shortest addition chain length of `46` equals `7`. -/
theorem additionChainLength_46 : additionChainLength 46 = 7 := aclGe3 46 5 chain46

/-- Explicit addition chain `[1, 2, 3, 6, 7, 13, 26, 52, 59]` for `59` of length `8`. -/
def chain59 : List ℕ := [1, 2, 3, 6, 7, 13, 26, 52, 59]

/-- Definitional equality for `chain59`. -/
theorem chain59_def : chain59 = [1, 2, 3, 6, 7, 13, 26, 52, 59] := by rfl

/-- `chain59` is a valid addition chain for `59`. -/
theorem isAdditionChain_chain59 : IsAdditionChain chain59 59 := isAdditionChain_of_bool (by decide)

/-- Upper bound `additionChainLength 59 ≤ 8`. -/
theorem additionChainLength_59_le : additionChainLength 59 ≤ 8 :=
  additionChainLength_le_of_isAdditionChain isAdditionChain_chain59

/-- Explicit shortest addition chain `[1, 2, 4, 8, 9, 17, 34, 68, 77]` for `77`. -/
def chain77 : List ℕ := [1, 2, 4, 8, 9, 17, 34, 68, 77]

/-- Definitional equality for `chain77`. -/
theorem chain77_def : chain77 = [1, 2, 4, 8, 9, 17, 34, 68, 77] := by rfl

/-- `chain77` is a valid addition chain for `77`. -/
theorem isAdditionChain_chain77 : IsAdditionChain chain77 77 := isAdditionChain_of_bool (by decide)

/-- The shortest addition chain length of `77` equals `8`. -/
theorem additionChainLength_77 : additionChainLength 77 = 8 := aclGe3 77 6 chain77

/-- Explicit shortest addition chain `[1, 2, 3, 5, 10, 20, 40, 80, 83]` for `83`. -/
def chain83 : List ℕ := [1, 2, 3, 5, 10, 20, 40, 80, 83]

/-- Definitional equality for `chain83`. -/
theorem chain83_def : chain83 = [1, 2, 3, 5, 10, 20, 40, 80, 83] := by rfl

/-- `chain83` is a valid addition chain for `83`. -/
theorem isAdditionChain_chain83 : IsAdditionChain chain83 83 := isAdditionChain_of_bool (by decide)

/-- The shortest addition chain length of `83` equals `8`. -/
theorem additionChainLength_83 : additionChainLength 83 = 8 := aclGe3 83 6 chain83

/-- Exact binary complexity `binaryComplexity 43 = 8`. -/
theorem binaryComplexity_43 : binaryComplexity 43 = 8 := bc83 43 8

/-- Exact binary complexity `binaryComplexity 46 = 8`. -/
theorem binaryComplexity_46 : binaryComplexity 46 = 8 := bc83 46 8

/-- Exact binary complexity `binaryComplexity 59 = 9`. -/
theorem binaryComplexity_59 : binaryComplexity 59 = 9 := bc83 59 9

/-- Exact binary complexity `binaryComplexity 77 = 9`. -/
theorem binaryComplexity_77 : binaryComplexity 77 = 9 := bc83 77 9

/-- Exact binary complexity `binaryComplexity 83 = 9`. -/
theorem binaryComplexity_83 : binaryComplexity 83 = 9 := bc83 83 9

/-- Every integer in `[23, 43, 46, 59, 77, 83]` satisfies `ℓ(n) < ‖n‖₂` and `‖n‖₂ ≠ ℓ(n)`. -/
theorem binaryComplexity_ne_additionChainLength_seq :
    ∀ n ∈ ([23, 43, 46, 59, 77, 83] : List ℕ),
      additionChainLength n < binaryComplexity n ∧
        binaryComplexity n ≠ additionChainLength n := by
  intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [additionChainLength_23, binaryComplexity_23]; decide
  · rw [additionChainLength_43, binaryComplexity_43]; decide
  · rw [additionChainLength_46, binaryComplexity_46]; decide
  · have := additionChainLength_59_le; rw [binaryComplexity_59]; omega
  · rw [additionChainLength_77, binaryComplexity_77]; decide
  · rw [additionChainLength_83, binaryComplexity_83]; decide

/-! ### 6. Table (`n = 5..47`) and `n = 47` Example and Erratum -/

/-- Verified binary complexity values `‖n‖₂` for `5 ≤ n ≤ 47`. -/
theorem binaryComplexity_range_5_47 :
    (List.range 43).map (fun i ↦ binaryComplexity (i + 5)) =
      [3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 6, 5, 6, 6, 7, 5, 6, 6, 6, 6, 7, 6, 7, 5, 6, 6,
       7, 6, 7, 7, 7, 6, 7, 7, 8, 7, 7, 8, 8] := by
  rw [map_bc_range 5 43 (by decide)]; decide

/-- First minimal `2`-ary expression tree `(2 * 2 + 1) * (2 + 1) * (2 + 1) + 2` for `47`. -/
def tree47_1 : Nat.AddMulExpr :=
  .add (.mul (.mul (.add (.mul (.leaf 2) (.leaf 2)) (.leaf 1)) (.add (.leaf 2) (.leaf 1)))
    (.add (.leaf 2) (.leaf 1))) (.leaf 2)

/-- Second minimal `2`-ary expression tree `(2 + 2 + 1) * (2 + 1) * (2 + 1) + 2` for `47`. -/
def tree47_2 : Nat.AddMulExpr :=
  .add (.mul (.mul (.add (.add (.leaf 2) (.leaf 2)) (.leaf 1)) (.add (.leaf 2) (.leaf 1)))
    (.add (.leaf 2) (.leaf 1))) (.leaf 2)

/-- Definitional equality for `tree47_1`. -/
theorem tree47_1_def :
    tree47_1 = .add (.mul (.mul (.add (.mul (.leaf 2) (.leaf 2)) (.leaf 1))
      (.add (.leaf 2) (.leaf 1))) (.add (.leaf 2) (.leaf 1))) (.leaf 2) := by rfl

/-- Definitional equality for `tree47_2`. -/
theorem tree47_2_def :
    tree47_2 = .add (.mul (.mul (.add (.add (.leaf 2) (.leaf 2)) (.leaf 1))
      (.add (.leaf 2) (.leaf 1))) (.add (.leaf 2) (.leaf 1))) (.leaf 2) := by rfl

/-- `tree47_1` is `2`-ary, evaluates to `47`, and has `8` leaves. -/
theorem tree47_1_spec : IsMAry 2 tree47_1 ∧ tree47_1.eval = 47 ∧ tree47_1.leafCount = 8 := by
  rw [tree47_1_def]; decide

/-- `tree47_2` is `2`-ary, evaluates to `47`, and has `8` leaves. -/
theorem tree47_2_spec : IsMAry 2 tree47_2 ∧ tree47_2.eval = 47 ∧ tree47_2.leafCount = 8 := by
  rw [tree47_2_def]; decide

/-- Exact binary complexity `binaryComplexity 47 = 8`. -/
theorem binaryComplexity_47 : binaryComplexity 47 = 8 := bc83 47 8

private lemma le_integerComplexity_of_pow_lt {n k : ℕ} (hn : 1 ≤ n) (h : 3 ^ (k - 1) < n ^ 3) :
    k ≤ Nat.integerComplexity n := by
  have hpow := Nat.pow_three_le_three_pow_integerComplexity (n := n) hn
  by_contra hlt
  have h3 : 3 ^ Nat.integerComplexity n ≤ 3 ^ (k - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Lower bound `11 ≤ Nat.integerComplexity 47` (`47 ^ 3 > 3 ^ 10`). -/
theorem eleven_le_integerComplexity_47 : 11 ≤ Nat.integerComplexity 47 :=
  le_integerComplexity_of_pow_lt (by decide) (by decide)

/-- The Mahler–Popken integer complexity of `47` is not `8` (contrary to the typographical
omission of subscript `2` at `‖47‖ = 8` in the source example). -/
theorem integerComplexity_47_ne_eight : Nat.integerComplexity 47 ≠ 8 := by
  have := eleven_le_integerComplexity_47; omega

/-! ### 7. Counterexample `n = 59` and Figure 1 Separation (`n = 6`, `n = 128`) -/

/-- Counterexample witness at `r = 2, s = 2, n = 59` (`16 ≤ 59 < 64` and `8 < ‖59‖₂ = 9`). -/
theorem brauer_analogue_counterexample_59 :
    2 ^ (2 * 2) ≤ 59 ∧ 59 < 2 ^ (2 * (2 + 1)) ∧
      (2 + 1) * 2 + 2 ^ 2 - 2 < binaryComplexity 59 := by
  rw [binaryComplexity_59]; decide

/-- Formal disproof of Conjecture 1: `BrauerAnalogueConjecture`
is false at `(r, s, n) = (2, 2, 59)` (`16 ≤ 59 < 64` and `‖59‖₂ = 9 > 8`). -/
theorem not_brauerAnalogueConjecture : ¬ BrauerAnalogueConjecture := by
  intro h
  rw [brauerAnalogueConjecture_iff] at h
  have h59 := brauer_analogue_counterexample_59
  have hbound := h 2 2 59 (by decide) (by decide) h59.1 h59.2.1
  omega

/-- Exact binary complexity `binaryComplexity 6 = 3`. -/
theorem binaryComplexity_6 : binaryComplexity 6 = 3 := bc83 6 3

/-- Figure 1 separation at `n = 6`: `‖6‖₂ = 3 < 5 = ‖6‖`. -/
theorem figure1_separation_6 :
    binaryComplexity 6 = 3 ∧ Nat.integerComplexity 6 = 5 ∧
      binaryComplexity 6 < Nat.integerComplexity 6 := by
  rw [binaryComplexity_6, Nat.integerComplexity_six]; decide

private lemma isMAry_two_eval_le_two_pow_leafCount {e : Nat.AddMulExpr} (he : IsMAry 2 e) :
    e.eval ≤ 2 ^ e.leafCount := by
  induction e with
  | leaf val =>
    rw [isMAry_leaf] at he
    simp only [Nat.AddMulExpr.eval_leaf, Nat.AddMulExpr.leafCount_leaf, pow_one]; omega
  | add e₁ e₂ ih₁ ih₂ =>
    obtain ⟨he₁, he₂⟩ := (isMAry_add 2 e₁ e₂).mp he
    have h1 := ih₁ he₁; have h2 := ih₂ he₂
    have hm1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_left e₁.leafCount e₂.leafCount)
    have hm2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right e₁.leafCount e₂.leafCount)
    have hpow : 2 ^ (max e₁.leafCount e₂.leafCount + 1) ≤ 2 ^ (e₁.leafCount + e₂.leafCount) :=
      Nat.pow_le_pow_right (by decide)
        (by have := e₁.one_le_leafCount; have := e₂.one_le_leafCount; omega)
    simp only [Nat.AddMulExpr.eval_add, Nat.AddMulExpr.leafCount_add]
    rw [pow_succ'] at hpow; omega
  | mul e₁ e₂ ih₁ ih₂ =>
    obtain ⟨he₁, he₂⟩ := (isMAry_mul 2 e₁ e₂).mp he
    simp only [Nat.AddMulExpr.eval_mul, Nat.AddMulExpr.leafCount_mul, pow_add]
    exact Nat.mul_le_mul (ih₁ he₁) (ih₂ he₂)

/-- Upper bound `binaryComplexity 128 ≤ 7`. -/
theorem binaryComplexity_128_le : binaryComplexity 128 ≤ 7 := by
  simpa using binaryComplexity_two_pow_le (k := 7) (by decide)

/-- Exact binary complexity `binaryComplexity 128 = 7`. -/
theorem binaryComplexity_128 : binaryComplexity 128 = 7 := by
  have hup := binaryComplexity_128_le
  obtain ⟨e, he, heval, hleaf⟩ := exists_binary_eval_eq_and_leafCount_eq (n := 128) (by decide)
  have hpow := isMAry_two_eval_le_two_pow_leafCount he; rw [heval, hleaf] at hpow
  have hlo : 7 ≤ binaryComplexity 128 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa using hpow)
  omega

/-- Lower bound `14 ≤ Nat.integerComplexity 128` (`128 ^ 3 > 3 ^ 13`). -/
theorem fourteen_le_integerComplexity_128 : 14 ≤ Nat.integerComplexity 128 :=
  le_integerComplexity_of_pow_lt (by decide) (by decide)

/-- Figure 1 separation at `n = 128`: `‖128‖₂ = 7 < 14 ≤ ‖128‖`. -/
theorem figure1_separation_128 :
    binaryComplexity 128 = 7 ∧ 14 ≤ Nat.integerComplexity 128 ∧
      binaryComplexity 128 < Nat.integerComplexity 128 := by
  have h1 := binaryComplexity_128
  have h2 := fourteen_le_integerComplexity_128
  exact ⟨h1, h2, by omega⟩

end Papers.arxiv_2403_20073

end
