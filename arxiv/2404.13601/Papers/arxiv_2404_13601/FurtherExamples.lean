module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -P. Allouche, J. -Y. Yao, "Opacity
   complexity of automatic sequences. The general case", arXiv:2404.13601 (v1),
   https://arxiv.org/abs/2404.13601. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2404_13601.Computation

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Further Automatic Sequence Examples and Errata Witnesses (`arXiv:2404.13601`)

Intrinsic finite automata, inhomogeneous state sets, shortest inhomogeneous paths, prefix opacity
$\Omega(u)$, and prefix opacity complexity $\varpi(u)$ for the paperfolding, Baum–Sweet, Tower of
Hanoi, and ternary digit-sum modulo $3$ sequences, plus genuine-carrier counterexamples for
`README.md#formalization-notes`, under standard Lean axioms (`arXiv:2404.13601v1`, Section 4).

## Main declarations

- `Papers.arxiv_2404_13601.paperfoldingSeq`, `paperfoldingDFAO`, `baumSweetSeq`,
  `baumSweetDFAO`, `hanoiSeq`, `hanoiDFAO`, `ternaryDigitSumMod3`, `ternaryDFAO`.
- `Papers.arxiv_2404_13601.errata_prefixDist_proper_prefix`, `errata_prop1_nonempty_word_equiv`,
  `errata_accessible_no_incoming_to_start`, `errata_remark_non_internal_no_output`,
  `errata_paperfolding_zero_neg_one`, `errata_ternary_typo`.

## Source correspondence

- Section 4 (`\label{paperfolding}`, Figure `\label{pf}`, p. 11, lines 722–758):
  `paperfoldingSeq`, `paperfoldingSeq_two_pow_mul_odd`, `PaperfoldingState`, `paperfoldingDFAO`,
  `isInternal_paperfoldingDFAO`, `isMinimal_paperfoldingDFAO`, `dfaoIso_intrinsic_paperfolding`,
  `isHomogeneousAutomaton_paperfoldingDFAO`, `seqPrefixOpacityComplexity_paperfoldingSeq`.
- Section 4 (`\label{baum-sweet}`, Figure `\label{bs}`, pp. 11–12, lines 760–808):
  `baumSweetSeq`, `BaumSweetState`, `baumSweetDFAO`, `isInternal_baumSweetDFAO`,
  `isMinimal_baumSweetDFAO`, `dfaoIso_intrinsic_baumSweet`,
  `isInhomogeneousState_baumSweetDFAO_iff`, `isInhomogeneousPath_baumSweet_100`,
  `isHomogeneousPath_baumSweet_of_length_lt_three`, `seqPrefixOpacityComplexity_baumSweetSeq`.
- Section 4 (`\label{hanoi}`, Figure `\label{han}`, pp. 12–13, lines 810–858):
  `HanoiMove`, `HanoiState`, `hanoiSeq`, `hanoiSeq_two_pow_mul_odd`, `hanoiDFAO`,
  `isInternal_hanoiDFAO`, `isMinimal_hanoiDFAO`, `dfaoIso_intrinsic_hanoi`,
  `isInhomogeneousState_hanoiDFAO_iff`, `isInhomogeneousPath_hanoi_011`,
  `isHomogeneousPath_hanoi_of_length_lt_three`, `seqPrefixOpacityComplexity_hanoiSeq`.
- Section 4 (`\label{3-automaton}`, Figure `\label{ter}`, pp. 13–14, lines 860–897):
  `ternaryDigitSumMod3`, `TernaryState`, `ternaryDFAO`, `isInternal_ternaryDFAO`,
  `isMinimal_ternaryDFAO`, `dfaoIso_intrinsic_ternary`, `isPrefixOpaqueAutomaton_ternaryDFAO`,
  `isPrefixOpaqueSeq_ternaryDigitSumMod3`, `seqPrefixOpacityComplexity_ternaryDigitSumMod3`.

## Formalization Notes

- Section 4 (`\label{paperfolding}`, p. 11, line 725): $u(2^n) = 1$ and $u(2^n(2m+1)) = (-1)^m$
  omit $u(0)$; Figure `\label{pf}` fixes $u(0) = o(A) = 1$ (`errata_paperfolding_zero_neg_one`).
- Section 4 (`\label{3-automaton}`, p. 14, line 896): $t(B, 10) = C \neq B$ and $z(1) \neq z(2)$;
  valid witnesses are $t(A, 1) = B = t(A, 10)$ and $z(1) = z(3)$ (`errata_ternary_typo`).
- Section 1–3 discrepancies in `README.md#formalization-notes`:
  `errata_prefixDist_proper_prefix`, `errata_prop1_nonempty_word_equiv`,
  `errata_accessible_no_incoming_to_start`, and `errata_remark_non_internal_no_output`.
-/

public section

namespace Papers.arxiv_2404_13601

private theorem exists_eq_two_pow_mul_odd_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ r m : ℕ, n = 2 ^ r * (2 * m + 1) := by
  have hmul : n.divMaxPow 2 * 2 ^ padicValNat 2 n = n := Nat.divMaxPow_mul_pow_padicValNat 2 n
  have hndvd : ¬ 2 ∣ n.divMaxPow 2 := Nat.not_dvd_divMaxPow (by decide) (Nat.ne_of_gt hn)
  refine ⟨padicValNat 2 n, n.divMaxPow 2 / 2, ?_⟩
  have hq : n.divMaxPow 2 = 2 * (n.divMaxPow 2 / 2) + 1 := by omega
  conv_lhs => rw [← hmul, hq, Nat.mul_comm]

private theorem generates_of_stateInvariant {k : ℕ} [NeZero k] (hk : 2 ≤ k) {S Y : Type*}
    {M : TauCeti.DFAO (Fin k) S Y} {u : ℕ → Y} (st : ℕ → S) (hst0 : st 0 = M.start)
    (hstep : ∀ (n : ℕ) (a : Fin k), M.step (st n) a = st (k * n + a.val))
    (hout : ∀ n : ℕ, M.output (st n) = u n) : Generates M u := by
  have heval : ∀ w : List (Fin k), M.eval w = st (fromDigitsMSB k w) := fun w ↦ by
    induction w using List.reverseRecOn with
    | nil => simp [hst0]
    | append_singleton w a ih =>
      rw [M.eval_append_singleton, ih, fromDigitsMSB_append_singleton, hstep]
  rw [generates_iff_forall]; intro n
  rw [TauCeti.DFAO.compute_def, heval, hout, fromDigitsMSB_digits_reverse hk]

private theorem isMinimal_of_sep {k : ℕ} {S Y : Type*} {M : TauCeti.DFAO (Fin k) S Y}
    (w : List (Fin k)) (h : ∀ r s, M.output (M.evalFrom r []) = M.output (M.evalFrom s []) →
      M.output (M.evalFrom r w) = M.output (M.evalFrom s w) → r = s) : IsMinimal M :=
  (isMinimal_iff M).mpr fun r s hrs ↦ h r s ((indistinguishable_iff _ _ _).mp hrs [])
    ((indistinguishable_iff _ _ _).mp hrs w)

private theorem isHomogeneousPath_of_length_lt_three_of_step_ne {S Δ : Type*}
    (M : TauCeti.DFAO (Fin 2) S Δ)
    (hne : ∀ a b : Fin 2, a ≠ b → M.step M.start a ≠ M.step (M.step M.start a) b)
    {η : List (Fin 2)} (h : η.length < 3) : IsHomogeneousPath (pathFin M η) := by
  rcases η with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · exact isHomogeneousPath_pathFin_of_length_le_one M (by simp)
  · exact isHomogeneousPath_pathFin_of_length_le_one M (by simp)
  · rw [isHomogeneousPath_pathFin_iff]; intro i j hi hj heval
    rcases (by simp at hi; omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by simp at hj; omega : j = 0 ∨ j = 1) with rfl | rfl <;> try rfl
    · by_contra hab
      exact hne a b (by simpa using hab) (by simpa [TauCeti.DFAO.eval_eq_evalFrom] using heval)
    · by_contra hba; exact hne a b (fun h' ↦ hba (by simpa using h'.symm))
        (by simpa [TauCeti.DFAO.eval_eq_evalFrom] using heval.symm)
  · simp only [List.length_cons] at h; omega

/-! ### Paperfolding sequence and automaton $\mathscr{A}_{pf}$ -/
section Paperfolding

/-- The $\pm 1$-valued paperfolding sequence with $u(0) = 1$ via `TauCeti.paperfolding`. -/
def paperfoldingSeq : ℕ → ℤ | 0 => 1 | n + 1 => if TauCeti.paperfolding n then -1 else 1
/-- Initial value $u(0) = 1$ of `paperfoldingSeq`. -/
@[simp, grind =] theorem paperfoldingSeq_zero : paperfoldingSeq 0 = 1 := by rfl
/-- Shift equation relating `paperfoldingSeq (n + 1)` to `TauCeti.paperfolding n`. -/
theorem paperfoldingSeq_succ (n : ℕ) :
    paperfoldingSeq (n + 1) = if TauCeti.paperfolding n then -1 else 1 := by rfl
private theorem paperfoldingSeq_eq_one_or_neg_one :
    ∀ n : ℕ, paperfoldingSeq n = 1 ∨ paperfoldingSeq n = -1
  | 0 => Or.inl rfl
  | n + 1 => by rw [paperfoldingSeq_succ]; cases TauCeti.paperfolding n <;> simp
/-- Closed dyadic-odd formula $u(2^r(2m + 1)) = (-1)^m$ for all $r, m \in \mathbb{N}$. -/
theorem paperfoldingSeq_two_pow_mul_odd (r m : ℕ) :
    paperfoldingSeq (2 ^ r * (2 * m + 1)) = (-1 : ℤ) ^ m := by
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hmul : 2 ^ r * (2 * m + 1) = 2 ^ r * (2 * m) + 2 ^ r := by ring
  rw [show 2 ^ r * (2 * m + 1) = (2 ^ r * (2 * m) + (2 ^ r - 1)) + 1 by omega,
    paperfoldingSeq_succ, TauCeti.paperfolding_two_pow_mul_add_pred, TauCeti.paperfolding_two_mul]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · simp [hm, (Nat.even_iff.mpr hm).neg_one_pow]
  · simp [hm, (Nat.odd_iff.mpr hm).neg_one_pow]
/-- At every power of two, $u(2^r) = 1$. -/
@[simp, grind =] theorem paperfoldingSeq_two_pow (r : ℕ) : paperfoldingSeq (2 ^ r) = 1 := by
  simpa using paperfoldingSeq_two_pow_mul_odd r 0
/-- Scale invariance $u(2n) = u(n)$ for every positive index $n > 0$. -/
theorem paperfoldingSeq_two_mul_pos {n : ℕ} (hn : 0 < n) :
    paperfoldingSeq (2 * n) = paperfoldingSeq n := by
  obtain ⟨r, m, rfl⟩ := exists_eq_two_pow_mul_odd_of_pos hn
  rw [show 2 * (2 ^ r * (2 * m + 1)) = 2 ^ (r + 1) * (2 * m + 1) by ring,
    paperfoldingSeq_two_pow_mul_odd, paperfoldingSeq_two_pow_mul_odd]
/-- Modulo-$4$ identity $u(4n + 1) = 1$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem paperfoldingSeq_four_mul_add_one (n : ℕ) :
    paperfoldingSeq (4 * n + 1) = 1 := by
  rw [paperfoldingSeq_succ, TauCeti.paperfolding_four_mul]; rfl
/-- Modulo-$4$ identity $u(4n + 3) = -1$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem paperfoldingSeq_four_mul_add_three (n : ℕ) :
    paperfoldingSeq (4 * n + 3) = -1 := by
  rw [show 4 * n + 3 = (4 * n + 2) + 1 by ring, paperfoldingSeq_succ,
    TauCeti.paperfolding_four_mul_add_two]; rfl

/-- State set $\{A, B, C, D\}$ of the paperfolding $2$-automaton $\mathscr{A}_{pf}$. -/
inductive PaperfoldingState : Type
  /-- Initial state $A$ with output $1$. -/ | A
  /-- State $B$ with output $1$. -/ | B
  /-- State $C$ with output $-1$. -/ | C
  /-- State $D$ with output $-1$. -/ | D
  deriving DecidableEq
/-- Fintype structure on `PaperfoldingState`. -/
instance instFintypePaperfoldingState : Fintype PaperfoldingState :=
  Fintype.ofEquiv (Fin 4) ⟨fun | 0 => .A | 1 => .B | 2 => .C | _ => .D,
    fun | .A => 0 | .B => 1 | .C => 2 | .D => 3,
    fun i ↦ by fin_cases i <;> rfl, fun x ↦ by cases x <;> rfl⟩
/-- The $4$-state finite $2$-automaton $\mathscr{A}_{pf}$ for `paperfoldingSeq`. -/
def paperfoldingDFAO : TauCeti.DFAO (Fin 2) PaperfoldingState ℤ :=
  ⟨fun | .A, a => if a = 0 then .A else .B | .B, a => if a = 0 then .A else .C
       | .C, a => if a = 0 then .D else .C | .D, a => if a = 0 then .D else .B,
    .A, fun | .A | .B => 1 | .C | .D => -1⟩
private def pfStateOfNat (n : ℕ) : PaperfoldingState :=
  if n % 2 = 0 then if paperfoldingSeq n = 1 then .A else .D
  else if paperfoldingSeq n = 1 then .B else .C
private theorem pfStateOfNat_step (n : ℕ) (a : Fin 2) :
    paperfoldingDFAO.step (pfStateOfNat n) a = pfStateOfNat (2 * n + a.val) := by
  fin_cases a
  · rcases Nat.eq_zero_or_pos n with rfl | hn; · rfl
    have h := paperfoldingSeq_two_mul_pos hn; have hev : (2 * n) % 2 = 0 := by omega
    unfold pfStateOfNat; split_ifs <;> simp_all [paperfoldingDFAO]
  · have hodd : (2 * n + 1) % 2 = 1 := by omega
    rcases Nat.mod_two_eq_zero_or_one n with hp | hp
    · have h : paperfoldingSeq (2 * n + 1) = 1 := by
        rw [show 2 * n + 1 = 4 * (n / 2) + 1 by omega, paperfoldingSeq_four_mul_add_one]
      unfold pfStateOfNat; split_ifs <;> simp_all [paperfoldingDFAO]
    · have h : paperfoldingSeq (2 * n + 1) = -1 := by
        rw [show 2 * n + 1 = 4 * (n / 2) + 3 by omega, paperfoldingSeq_four_mul_add_three]
      unfold pfStateOfNat; split_ifs <;> simp_all [paperfoldingDFAO]

/-- `paperfoldingDFAO` is an internal finite $2$-automaton generating `paperfoldingSeq`. -/
theorem isInternal_paperfoldingDFAO : IsInternal paperfoldingDFAO paperfoldingSeq := by
  rw [isInternal_iff]; refine ⟨inferInstance, ?_, rfl, generates_of_stateInvariant (by decide)
    pfStateOfNat rfl pfStateOfNat_step fun n ↦ ?_⟩
  · rw [isAccessible_iff]; rintro (_ | _ | _ | _)
    exacts [⟨[], by simp [paperfoldingDFAO]⟩, ⟨[1], by simp [paperfoldingDFAO]⟩,
      ⟨[1, 1], by simp [paperfoldingDFAO]⟩, ⟨[1, 1, 0], by simp [paperfoldingDFAO]⟩]
  · unfold pfStateOfNat; rcases paperfoldingSeq_eq_one_or_neg_one n with h | h <;>
      split_ifs <;> simp_all [paperfoldingDFAO]
/-- `paperfoldingDFAO` is a minimal $2$-automaton with output. -/
theorem isMinimal_paperfoldingDFAO : IsMinimal paperfoldingDFAO :=
  isMinimal_of_sep [1] fun r s h0 h1 ↦ by
    cases r <;> cases s <;> simp [paperfoldingDFAO] at h0 h1 ⊢
/-- `paperfoldingDFAO` is isomorphic to `intrinsicDFAO 2 paperfoldingSeq`. -/
theorem dfaoIso_intrinsic_paperfolding :
    Nonempty (DFAOIso paperfoldingDFAO (intrinsicDFAO 2 paperfoldingSeq)) :=
  dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal (by decide) isInternal_paperfoldingDFAO
    isMinimal_paperfoldingDFAO
/-- Every state of `paperfoldingDFAO` is homogeneous ($A, D$ of type $0$; $B, C$ of type $1$). -/
theorem isHomogeneousAutomaton_paperfoldingDFAO : IsHomogeneousAutomaton paperfoldingDFAO := by
  rw [isHomogeneousAutomaton_iff]; intro s; rw [isHomogeneousState_iff]; cases s <;> decide
/-- `paperfoldingDFAO` is prefix-transparent ($\Omega(\mathscr{A}_{pf}) = 0$). -/
theorem isPrefixTransparentAutomaton_paperfoldingDFAO :
    IsPrefixTransparentAutomaton paperfoldingDFAO :=
  isHomogeneousAutomaton_paperfoldingDFAO.isPrefixTransparentAutomaton
/-- The paperfolding sequence is prefix-transparent in base $2$. -/
theorem isPrefixTransparentSeq_paperfoldingSeq : IsPrefixTransparentSeq 2 paperfoldingSeq :=
  (isPrefixTransparentSeq_iff_of_isInternal_isMinimal (by decide) isInternal_paperfoldingDFAO
    isMinimal_paperfoldingDFAO).mpr isPrefixTransparentAutomaton_paperfoldingDFAO
/-- The prefix opacity of `paperfoldingSeq` in base $2$ is $0$. -/
theorem seqPrefixOpacity_paperfoldingSeq : seqPrefixOpacity 2 paperfoldingSeq = 0 :=
  (isPrefixTransparentSeq_iff 2 paperfoldingSeq).mp isPrefixTransparentSeq_paperfoldingSeq
/-- The prefix opacity complexity of `paperfoldingSeq` in base $2$ is $0$. -/
theorem seqPrefixOpacityComplexity_paperfoldingSeq :
    seqPrefixOpacityComplexity 2 paperfoldingSeq = 0 :=
  (isPrefixTransparentSeq_iff_complexity_eq_zero (by decide) paperfoldingSeq).mp
    isPrefixTransparentSeq_paperfoldingSeq
end Paperfolding

/-! ### Baum–Sweet sequence and automaton $\mathscr{A}_{bs}$ -/
section BaumSweet

/-- Baum–Sweet sequence: $u(0) = 1$, $u(2n + 1) = u(n)$, $u(4n) = u(n)$, and $u(4n + 2) = 0$. -/
def baumSweetSeq (n : ℕ) : ℕ :=
  if n = 0 then 1 else if n % 2 = 1 then baumSweetSeq (n / 2)
  else if n % 4 = 0 then baumSweetSeq (n / 4) else 0
/-- Initial value $u(0) = 1$ of `baumSweetSeq`. -/
@[simp, grind =] theorem baumSweetSeq_zero : baumSweetSeq 0 = 1 := by
  rw [baumSweetSeq.eq_def]; simp
/-- Odd-index recurrence $u(2n + 1) = u(n)$ for `baumSweetSeq`. -/
@[simp, grind =] theorem baumSweetSeq_two_mul_add_one (n : ℕ) :
    baumSweetSeq (2 * n + 1) = baumSweetSeq n := by
  conv_lhs => rw [baumSweetSeq.eq_def]
  simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
/-- Divisible-by-$4$ recurrence $u(4n) = u(n)$ for `baumSweetSeq`. -/
@[simp, grind =] theorem baumSweetSeq_four_mul (n : ℕ) :
    baumSweetSeq (4 * n) = baumSweetSeq n := by
  rcases eq_or_ne n 0 with rfl | hn; · rfl
  conv_lhs => rw [baumSweetSeq.eq_def]
  simp [hn, show (4 * n) % 2 = 0 by omega, show (4 * n) % 4 = 0 by omega,
    show (4 * n) / 4 = n by omega]
/-- Vanishing identity $u(4n + 2) = 0$ for `baumSweetSeq`. -/
@[simp, grind =] theorem baumSweetSeq_four_mul_add_two (n : ℕ) :
    baumSweetSeq (4 * n + 2) = 0 := by
  conv_lhs => rw [baumSweetSeq.eq_def]
  simp [show (4 * n + 2) % 2 = 0 by omega, show (4 * n + 2) % 4 = 2 by omega]
private theorem baumSweetSeq_spec (n : ℕ) :
    (baumSweetSeq n = 0 ∨ baumSweetSeq n = 1) ∧
      (0 < n → baumSweetSeq n = 1 → baumSweetSeq (2 * n) = 0) := by
  induction n using Nat.strongRecOn with | ind n ih => ?_
  rcases eq_or_ne n 0 with rfl | hn; · exact ⟨Or.inr baumSweetSeq_zero, fun h ↦ by omega⟩
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · by_cases h4 : n % 4 = 0
    · obtain ⟨h01, h20⟩ := ih (n / 4) (by omega)
      rw [show n = 4 * (n / 4) by omega, show 2 * (4 * (n / 4)) = 4 * (2 * (n / 4)) by ring,
        baumSweetSeq_four_mul, baumSweetSeq_four_mul]
      exact ⟨h01, fun _ ↦ h20 (by omega)⟩
    · rw [show n = 4 * (n / 4) + 2 by omega, baumSweetSeq_four_mul_add_two]
      exact ⟨Or.inl rfl, fun _ h1 ↦ by cases h1⟩
  · rw [show 2 * n = 4 * (n / 2) + 2 by omega, baumSweetSeq_four_mul_add_two,
      show n = 2 * (n / 2) + 1 by omega, baumSweetSeq_two_mul_add_one]
    exact ⟨(ih (n / 2) (by omega)).1, fun _ _ ↦ rfl⟩
/-- State set $\{A, B, C, D\}$ of the Baum–Sweet $2$-automaton $\mathscr{A}_{bs}$. -/
inductive BaumSweetState : Type
  /-- Initial state $A$ with output $1$. -/ | A
  /-- State $B$ with output $1$. -/ | B
  /-- State $C$ with output $0$. -/ | C
  /-- Absorbing state $D$ with output $0$. -/ | D
  deriving DecidableEq
/-- Fintype structure on `BaumSweetState`. -/
instance instFintypeBaumSweetState : Fintype BaumSweetState :=
  Fintype.ofEquiv (Fin 4) ⟨fun | 0 => .A | 1 => .B | 2 => .C | _ => .D,
    fun | .A => 0 | .B => 1 | .C => 2 | .D => 3,
    fun i ↦ by fin_cases i <;> rfl, fun x ↦ by cases x <;> rfl⟩
/-- The $4$-state finite $2$-automaton $\mathscr{A}_{bs}$ for `baumSweetSeq`. -/
def baumSweetDFAO : TauCeti.DFAO (Fin 2) BaumSweetState ℕ :=
  ⟨fun | .A, a => if a = 0 then .A else .B | .B, a => if a = 0 then .C else .B
       | .C, a => if a = 0 then .B else .D | .D, _ => .D,
    .A, fun | .A | .B => 1 | .C | .D => 0⟩
private def bsStateOfNat (n : ℕ) : BaumSweetState :=
  if n = 0 then .A else if baumSweetSeq n = 1 then .B
  else if baumSweetSeq (2 * n) = 1 then .C else .D
private theorem bsStateOfNat_step (n : ℕ) (a : Fin 2) :
    baumSweetDFAO.step (bsStateOfNat n) a = bsStateOfNat (2 * n + a.val) := by
  fin_cases a <;> rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · have h4 : baumSweetSeq (2 * (2 * n)) = baumSweetSeq n := by
      rw [show 2 * (2 * n) = 4 * n by ring, baumSweetSeq_four_mul]
    have h10 := (baumSweetSeq_spec n).2 hn
    unfold bsStateOfNat; split_ifs <;> simp_all [baumSweetDFAO, show 2 * n ≠ 0 by omega]
  · simp [bsStateOfNat, baumSweetDFAO, show baumSweetSeq 1 = 1 by
      simpa using baumSweetSeq_two_mul_add_one 0]
  · have h2odd : baumSweetSeq (2 * (2 * n + 1)) = 0 := by
      rw [show 2 * (2 * n + 1) = 4 * n + 2 by ring, baumSweetSeq_four_mul_add_two]
    unfold bsStateOfNat; split_ifs <;> simp_all [baumSweetDFAO]

/-- `baumSweetDFAO` is an internal finite $2$-automaton generating `baumSweetSeq`. -/
theorem isInternal_baumSweetDFAO : IsInternal baumSweetDFAO baumSweetSeq := by
  rw [isInternal_iff]; refine ⟨inferInstance, ?_, rfl, generates_of_stateInvariant (by decide)
    bsStateOfNat rfl bsStateOfNat_step fun n ↦ ?_⟩
  · rw [isAccessible_iff]; rintro (_ | _ | _ | _)
    exacts [⟨[], by simp [baumSweetDFAO]⟩, ⟨[1], by simp [baumSweetDFAO]⟩,
      ⟨[1, 0], by simp [baumSweetDFAO]⟩, ⟨[1, 0, 1], by simp [baumSweetDFAO]⟩]
  · unfold bsStateOfNat; rcases eq_or_ne n 0 with rfl | hn; · simp [baumSweetDFAO]
    rcases (baumSweetSeq_spec n).1 with h | h <;> split_ifs <;> simp_all [baumSweetDFAO]
/-- `baumSweetDFAO` is a minimal $2$-automaton with output. -/
theorem isMinimal_baumSweetDFAO : IsMinimal baumSweetDFAO :=
  isMinimal_of_sep [0] fun r s h0 h1 ↦ by cases r <;> cases s <;> simp [baumSweetDFAO] at h0 h1 ⊢
/-- `baumSweetDFAO` is isomorphic to `intrinsicDFAO 2 baumSweetSeq`. -/
theorem dfaoIso_intrinsic_baumSweet :
    Nonempty (DFAOIso baumSweetDFAO (intrinsicDFAO 2 baumSweetSeq)) :=
  dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal (by decide) isInternal_baumSweetDFAO
    isMinimal_baumSweetDFAO
/-- The inhomogeneous states of `baumSweetDFAO` are precisely `B` and `D`. -/
theorem isInhomogeneousState_baumSweetDFAO_iff (s : BaumSweetState) :
    IsInhomogeneousState baumSweetDFAO s ↔ s = .B ∨ s = .D := by
  rw [isInhomogeneousState_iff, isHomogeneousState_iff]; cases s <;> decide
/-- The word `100` (`[1, 0, 0]`) induces an inhomogeneous path in `baumSweetDFAO`. -/
theorem isInhomogeneousPath_baumSweet_100 :
    IsInhomogeneousPath (pathFin baumSweetDFAO [1, 0, 0]) := by
  rw [isInhomogeneousPath_iff, isHomogeneousPath_pathFin_iff]
  exact fun hhom ↦ absurd (hhom 0 2 (by decide) (by decide) (by simp [baumSweetDFAO])) (by decide)
/-- Every word of length strictly less than $3$ induces a homogeneous path in `baumSweetDFAO`. -/
theorem isHomogeneousPath_baumSweet_of_length_lt_three {η : List (Fin 2)} (h : η.length < 3) :
    IsHomogeneousPath (pathFin baumSweetDFAO η) :=
  isHomogeneousPath_of_length_lt_three_of_step_ne baumSweetDFAO
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [baumSweetDFAO] at hab ⊢) h
/-- The prefix opacity of `baumSweetDFAO` is $\Omega(\mathscr{A}_{bs}) = 1 / 4$. -/
theorem prefixOpacity_baumSweetDFAO : prefixOpacity baumSweetDFAO = 1 / 4 := by
  have h := prefixOpacity_eq_of_shortest_witness baumSweetDFAO (l := 3)
    (fun _ hlt ↦ isHomogeneousPath_baumSweet_of_length_lt_three hlt)
    (η₀ := [1, 0, 0]) rfl isInhomogeneousPath_baumSweet_100
  norm_num at h ⊢; exact h
/-- The prefix opacity of `baumSweetSeq` in base $2$ is $1 / 4$. -/
theorem seqPrefixOpacity_baumSweetSeq : seqPrefixOpacity 2 baumSweetSeq = 1 / 4 := by
  rw [seqPrefixOpacity_eq_of_isInternal_isMinimal (by decide) isInternal_baumSweetDFAO
    isMinimal_baumSweetDFAO, prefixOpacity_baumSweetDFAO]
/-- The prefix opacity complexity of `baumSweetSeq` in base $2$ is $1 / 2$. -/
theorem seqPrefixOpacityComplexity_baumSweetSeq :
    seqPrefixOpacityComplexity 2 baumSweetSeq = 1 / 2 := by
  rw [seqPrefixOpacityComplexity_eq_of_isInternal_isMinimal (by decide) isInternal_baumSweetDFAO
    isMinimal_baumSweetDFAO, prefixOpacity_baumSweetDFAO]; norm_num
end BaumSweet

/-! ### Tower of Hanoi sequence and automaton $\mathscr{A}_{th}$ -/
section TowerOfHanoi

/-- Directed peg-to-peg moves $\{a, \overline{a}, b, \overline{b}, c, \overline{c}\}$ of $3$-peg
Tower of Hanoi. -/
inductive HanoiMove : Type
  /-- Cyclic move $a$. -/ | a
  /-- Reverse move $\overline{a}$. -/ | aBar
  /-- Cyclic move $b$. -/ | b
  /-- Reverse move $\overline{b}$. -/ | bBar
  /-- Cyclic move $c$. -/ | c
  /-- Reverse move $\overline{c}$. -/ | cBar
  deriving DecidableEq
/-- Fintype structure on `HanoiMove`. -/
instance instFintypeHanoiMove : Fintype HanoiMove :=
  Fintype.ofEquiv (Fin 6)
    ⟨fun | 0 => .a | 1 => .aBar | 2 => .b | 3 => .bBar | 4 => .c | _ => .cBar,
      fun | .a => 0 | .aBar => 1 | .b => 2 | .bBar => 3 | .c => 4 | .cBar => 5,
      fun i ↦ by fin_cases i <;> rfl, fun x ↦ by cases x <;> rfl⟩
/-- State set $\{A, B, C, D, E, F\}$ of the Tower of Hanoi $2$-automaton $\mathscr{A}_{th}$. -/
inductive HanoiState : Type
  /-- Initial state $A$ with output $a$. -/ | A
  /-- State $B$ with output $\overline{a}$. -/ | B
  /-- State $C$ with output $c$. -/ | C
  /-- State $D$ with output $\overline{c}$. -/ | D
  /-- State $E$ with output $b$. -/ | E
  /-- State $F$ with output $\overline{b}$. -/ | F
  deriving DecidableEq
/-- Fintype structure on `HanoiState`. -/
instance instFintypeHanoiState : Fintype HanoiState :=
  Fintype.ofEquiv (Fin 6)
    ⟨fun | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F,
      fun | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5,
      fun i ↦ by fin_cases i <;> rfl, fun x ↦ by cases x <;> rfl⟩

/-- Zero-indexed Tower of Hanoi sequence recording move $n + 1 = 2^r(2m + 1)$ on `HanoiMove`. -/
def hanoiSeq (n : ℕ) : HanoiMove :=
  let r := padicValNat 2 (n + 1); let m := ((n + 1) / 2 ^ r) / 2
  if r % 2 = 0 then if m % 3 = 0 then .a else if m % 3 = 1 then .b else .c
  else if m % 3 = 0 then .cBar else if m % 3 = 1 then .bBar else .aBar
/-- Explicit dyadic-odd formula for `hanoiSeq` at $n = 2^r(2m + 1) - 1$. -/
theorem hanoiSeq_two_pow_mul_odd (r m : ℕ) :
    hanoiSeq (2 ^ r * (2 * m + 1) - 1) =
      if r % 2 = 0 then if m % 3 = 0 then .a else if m % 3 = 1 then .b else .c
      else if m % 3 = 0 then .cBar else if m % 3 = 1 then .bBar else .aBar := by
  have hpos : 0 < 2 ^ r * (2 * m + 1) := by positivity
  have hmax : Nat.maxPowDvdDiv 2 (2 ^ r * (2 * m + 1)) = (r, 2 * m + 1) :=
    Nat.maxPowDvdDiv_of_pow_mul_eq (Nat.ne_of_gt hpos) rfl (by omega)
  have hr : padicValNat 2 (2 ^ r * (2 * m + 1)) = r := congrArg Prod.fst hmax
  have hm : (2 ^ r * (2 * m + 1)) / 2 ^ r / 2 = m := by
    rw [Nat.mul_div_cancel_left _ (by positivity)]; omega
  simp only [hanoiSeq, show 2 ^ r * (2 * m + 1) - 1 + 1 = 2 ^ r * (2 * m + 1) by omega, hr, hm]

/-- The $6$-state finite $2$-automaton $\mathscr{A}_{th}$ for `hanoiSeq`. -/
def hanoiDFAO : TauCeti.DFAO (Fin 2) HanoiState HanoiMove :=
  ⟨fun | .A, a => if a = 0 then .A else .D | .B, a => if a = 0 then .A else .C
       | .C, a => if a = 0 then .E else .B | .D, a => if a = 0 then .E else .A
       | .E, a => if a = 0 then .C else .F | .F, a => if a = 0 then .C else .E,
    .A, fun | .A => .a | .B => .aBar | .C => .c | .D => .cBar | .E => .b | .F => .bBar⟩
private def hanoiStateOfMove : HanoiMove → HanoiState
  | .a => .A | .aBar => .B | .c => .C | .cBar => .D | .b => .E | .bBar => .F
private theorem injective_output_hanoiDFAO : Function.Injective hanoiDFAO.output := by
  intro r s h; cases r <;> cases s <;> cases h <;> rfl
private theorem two_pow_mod_three : ∀ r : ℕ, 2 ^ r % 3 = if r % 2 = 0 then 1 else 2
  | 0 => rfl
  | r + 1 => by
    rw [pow_succ, Nat.mul_mod, two_pow_mod_three r]
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;>
      simp [h, show (r + 1) % 2 = (r % 2 + 1) % 2 by omega]
private theorem hanoiSeq_step (n : ℕ) (a : Fin 2) :
    hanoiDFAO.step (hanoiStateOfMove (hanoiSeq n)) a =
      hanoiStateOfMove (hanoiSeq (2 * n + a.val)) := by
  obtain ⟨r, m, hnm⟩ := exists_eq_two_pow_mul_odd_of_pos (by omega : 0 < n + 1)
  have hn : n = 2 ^ r * (2 * m + 1) - 1 := by omega
  fin_cases a
  · have h2n : hanoiSeq (2 * n + 0) =
        if n % 3 = 0 then .a else if n % 3 = 1 then .b else .c := by
      simpa using hanoiSeq_two_pow_mul_odd 0 n
    have hn_mod : (n + 1) % 3 = (2 ^ r % 3) * ((2 * m + 1) % 3) % 3 := by rw [hnm, Nat.mul_mod]
    rw [two_pow_mod_three] at hn_mod; conv_lhs => rw [hn, hanoiSeq_two_pow_mul_odd]
    have hn3 : n % 3 = if r % 2 = 0 then (2 * m) % 3 else (m + 1) % 3 := by
      rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
        simp only [hr, Nat.reduceEqDiff, ↓reduceIte] at hn_mod ⊢ <;> omega
    rw [h2n]; rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm | hm | hm <;>
      simp [hr, hm, hn3, Nat.mul_mod, Nat.add_mod, hanoiStateOfMove, hanoiDFAO]
  · have h2n1 : 2 * n + 1 = 2 ^ (r + 1) * (2 * m + 1) - 1 := by
      have : 2 * (n + 1) = 2 ^ (r + 1) * (2 * m + 1) := by rw [hnm, pow_succ']; ring
      omega
    change hanoiDFAO.step (hanoiStateOfMove (hanoiSeq n)) 1 =
      hanoiStateOfMove (hanoiSeq (2 * n + 1))
    rw [h2n1, hn, hanoiSeq_two_pow_mul_odd, hanoiSeq_two_pow_mul_odd]
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
      rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm | hm | hm <;>
      simp [hr, show ((r + 1) % 2 = 0) ↔ r % 2 = 1 by omega, hm, hanoiStateOfMove, hanoiDFAO]

/-- `hanoiDFAO` is an internal finite $2$-automaton generating `hanoiSeq`. -/
theorem isInternal_hanoiDFAO : IsInternal hanoiDFAO hanoiSeq := by
  rw [isInternal_iff]
  refine ⟨inferInstance, ?_, rfl, generates_of_stateInvariant (by decide)
    (fun n ↦ hanoiStateOfMove (hanoiSeq n)) ?_ hanoiSeq_step fun n ↦ by cases hanoiSeq n <;> rfl⟩
  · rw [isAccessible_iff]; rintro (_ | _ | _ | _ | _ | _)
    exacts [⟨[], by simp [hanoiDFAO]⟩, ⟨[1, 0, 0, 1], by simp [hanoiDFAO]⟩,
      ⟨[1, 0, 0], by simp [hanoiDFAO]⟩, ⟨[1], by simp [hanoiDFAO]⟩,
      ⟨[1, 0], by simp [hanoiDFAO]⟩, ⟨[1, 0, 1], by simp [hanoiDFAO]⟩]
  · have h0 : hanoiSeq 0 = .a := by simpa using hanoiSeq_two_pow_mul_odd 0 0
    simp [h0, hanoiStateOfMove, hanoiDFAO]
/-- `hanoiDFAO` is a minimal $2$-automaton with output. -/
theorem isMinimal_hanoiDFAO : IsMinimal hanoiDFAO :=
  isMinimal_of_injective_output injective_output_hanoiDFAO
/-- `hanoiDFAO` is isomorphic to `intrinsicDFAO 2 hanoiSeq`. -/
theorem dfaoIso_intrinsic_hanoi : Nonempty (DFAOIso hanoiDFAO (intrinsicDFAO 2 hanoiSeq)) :=
  dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal (by decide) isInternal_hanoiDFAO
    isMinimal_hanoiDFAO
/-- The inhomogeneous states of `hanoiDFAO` are precisely `A`, `C`, and `E`. -/
theorem isInhomogeneousState_hanoiDFAO_iff (s : HanoiState) :
    IsInhomogeneousState hanoiDFAO s ↔ s = .A ∨ s = .C ∨ s = .E := by
  rw [isInhomogeneousState_iff, isHomogeneousState_iff]; cases s <;> decide
/-- The word `011` (`[0, 1, 1]`) induces an inhomogeneous path in `hanoiDFAO`. -/
theorem isInhomogeneousPath_hanoi_011 : IsInhomogeneousPath (pathFin hanoiDFAO [0, 1, 1]) := by
  rw [isInhomogeneousPath_iff, isHomogeneousPath_pathFin_iff]
  exact fun hhom ↦ absurd (hhom 0 2 (by decide) (by decide) (by simp [hanoiDFAO])) (by decide)
/-- Every word of length strictly less than $3$ induces a homogeneous path in `hanoiDFAO`. -/
theorem isHomogeneousPath_hanoi_of_length_lt_three {η : List (Fin 2)} (h : η.length < 3) :
    IsHomogeneousPath (pathFin hanoiDFAO η) :=
  isHomogeneousPath_of_length_lt_three_of_step_ne hanoiDFAO
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [hanoiDFAO] at hab ⊢) h
/-- The prefix opacity of `hanoiDFAO` is $\Omega(\mathscr{A}_{th}) = 1 / 4$. -/
theorem prefixOpacity_hanoiDFAO : prefixOpacity hanoiDFAO = 1 / 4 := by
  have h := prefixOpacity_eq_of_shortest_witness hanoiDFAO (l := 3)
    (fun _ hlt ↦ isHomogeneousPath_hanoi_of_length_lt_three hlt)
    (η₀ := [0, 1, 1]) rfl isInhomogeneousPath_hanoi_011
  norm_num at h ⊢; exact h
/-- The prefix opacity of `hanoiSeq` in base $2$ is $1 / 4$. -/
theorem seqPrefixOpacity_hanoiSeq : seqPrefixOpacity 2 hanoiSeq = 1 / 4 := by
  rw [seqPrefixOpacity_eq_of_isInternal_isMinimal (by decide) isInternal_hanoiDFAO
    isMinimal_hanoiDFAO, prefixOpacity_hanoiDFAO]
/-- The prefix opacity complexity of `hanoiSeq` in base $2$ is $1 / 2$. -/
theorem seqPrefixOpacityComplexity_hanoiSeq : seqPrefixOpacityComplexity 2 hanoiSeq = 1 / 2 := by
  rw [seqPrefixOpacityComplexity_eq_of_isInternal_isMinimal (by decide) isInternal_hanoiDFAO
    isMinimal_hanoiDFAO, prefixOpacity_hanoiDFAO]; norm_num
end TowerOfHanoi

/-! ### Ternary sum of digits modulo $3$ and automaton $\mathscr{A}_{ter}$ -/
section TernaryDigitSum

/-- The $3$-automatic sequence $z(n)$ equal to the sum mod $3$ of base-$3$ digits of $n$. -/
def ternaryDigitSumMod3 (n : ℕ) : Fin 3 := ⟨(Nat.digits 3 n).sum % 3, Nat.mod_lt _ (by decide)⟩
/-- Unfolded definition of `ternaryDigitSumMod3`. -/
theorem ternaryDigitSumMod3_def (n : ℕ) :
    ternaryDigitSumMod3 n = ⟨(Nat.digits 3 n).sum % 3, Nat.mod_lt _ (by decide)⟩ := by rfl
/-- Initial value $z(0) = 0$ of `ternaryDigitSumMod3`. -/
@[simp, grind =] theorem ternaryDigitSumMod3_zero : ternaryDigitSumMod3 0 = 0 := by decide
/-- Ternary digit recurrence $z(3n + a) = z(n) + a$ in `Fin 3`. -/
theorem ternaryDigitSumMod3_three_mul_add (n : ℕ) (a : Fin 3) :
    ternaryDigitSumMod3 (3 * n + a.val) = ternaryDigitSumMod3 n + a := by
  rcases eq_or_ne (3 * n + a.val) 0 with h0 | hne
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ a = 0 := ⟨by omega, Fin.ext (by omega)⟩; rfl
  · have hdig : Nat.digits 3 (3 * n + a.val) = a.val :: Nat.digits 3 n := by
      rw [Nat.add_comm]; exact Nat.digits_add 3 (by decide) a.val n a.isLt (by omega)
    apply Fin.ext; simp only [ternaryDigitSumMod3_def, hdig, List.sum_cons, Fin.val_add]; omega
/-- State set $\{A, B, C\}$ of the ternary digit-sum $3$-automaton $\mathscr{A}_{ter}$. -/
inductive TernaryState : Type
  /-- Initial state $A$ with output $0$. -/ | A
  /-- State $B$ with output $1$. -/ | B
  /-- State $C$ with output $2$. -/ | C
  deriving DecidableEq
/-- Fintype structure on `TernaryState`. -/
instance instFintypeTernaryState : Fintype TernaryState :=
  Fintype.ofEquiv (Fin 3) ⟨fun | 0 => .A | 1 => .B | _ => .C, fun | .A => 0 | .B => 1 | .C => 2,
    fun i ↦ by fin_cases i <;> rfl, fun x ↦ by cases x <;> rfl⟩
/-- The $3$-state finite $3$-automaton $\mathscr{A}_{ter}$ for `ternaryDigitSumMod3`. -/
def ternaryDFAO : TauCeti.DFAO (Fin 3) TernaryState (Fin 3) :=
  ⟨fun | .A, a => if a = 0 then .A else if a = 1 then .B else .C
       | .B, a => if a = 0 then .B else if a = 1 then .C else .A
       | .C, a => if a = 0 then .C else if a = 1 then .A else .B,
    .A, fun | .A => 0 | .B => 1 | .C => 2⟩
private def ternaryStateOfFin : Fin 3 → TernaryState | 0 => .A | 1 => .B | _ => .C
private theorem injective_output_ternaryDFAO : Function.Injective ternaryDFAO.output := by
  intro r s h; cases r <;> cases s <;> cases h <;> rfl
/-- `ternaryDFAO` is an internal finite $3$-automaton generating `ternaryDigitSumMod3`. -/
theorem isInternal_ternaryDFAO : IsInternal ternaryDFAO ternaryDigitSumMod3 := by
  rw [isInternal_iff]; refine ⟨inferInstance, ?_, rfl, generates_of_stateInvariant (by decide)
    (fun n ↦ ternaryStateOfFin (ternaryDigitSumMod3 n)) rfl (fun n a ↦ ?_) fun n ↦ ?_⟩
  · rw [isAccessible_iff]; rintro (_ | _ | _)
    exacts [⟨[], by simp [ternaryDFAO]⟩, ⟨[1], by simp [ternaryDFAO]⟩,
      ⟨[2], by simp [ternaryDFAO]⟩]
  · rw [ternaryDigitSumMod3_three_mul_add]
    generalize ternaryDigitSumMod3 n = c; fin_cases c <;> fin_cases a <;> rfl
  · generalize ternaryDigitSumMod3 n = c; fin_cases c <;> rfl
/-- `ternaryDFAO` is a minimal $3$-automaton with output. -/
theorem isMinimal_ternaryDFAO : IsMinimal ternaryDFAO :=
  isMinimal_of_injective_output injective_output_ternaryDFAO
/-- `ternaryDFAO` is isomorphic to `intrinsicDFAO 3 ternaryDigitSumMod3`. -/
theorem dfaoIso_intrinsic_ternary :
    Nonempty (DFAOIso ternaryDFAO (intrinsicDFAO 3 ternaryDigitSumMod3)) :=
  dfaoIso_intrinsicDFAO_of_isInternal_of_isMinimal (by decide) isInternal_ternaryDFAO
    isMinimal_ternaryDFAO
/-- In `ternaryDFAO`, $t(A, 1) = B = t(A, 10)$, witnessing prefix opaqueness. -/
theorem isPrefixOpaqueAutomaton_ternaryDFAO : IsPrefixOpaqueAutomaton ternaryDFAO :=
  (isPrefixOpaqueAutomaton_iff_exists_step_eq (by decide) ternaryDFAO).mpr
    ⟨1, 0, by decide, by simp [ternaryDFAO]⟩
/-- `ternaryDigitSumMod3` is prefix-opaque in base $3$ via $z(1) = z(1 \cdot 3 + 0)$. -/
theorem isPrefixOpaqueSeq_ternaryDigitSumMod3 : IsPrefixOpaqueSeq 3 ternaryDigitSumMod3 :=
  (isPrefixOpaqueSeq_iff_exists_ne_eq_of_injective_output (by decide) isInternal_ternaryDFAO
    injective_output_ternaryDFAO).mpr ⟨1, 0, by decide, by decide⟩
/-- The prefix opacity of `ternaryDFAO` is $\Omega(\mathscr{A}_{ter}) = 1 / 2$. -/
theorem prefixOpacity_ternaryDFAO : prefixOpacity ternaryDFAO = 1 / 2 :=
  (isPrefixOpaqueAutomaton_iff_eq_half (by decide) ternaryDFAO).mp
    isPrefixOpaqueAutomaton_ternaryDFAO
/-- The prefix opacity of `ternaryDigitSumMod3` in base $3$ is $1 / 2$. -/
theorem seqPrefixOpacity_ternaryDigitSumMod3 :
    seqPrefixOpacity 3 ternaryDigitSumMod3 = 1 / 2 := by
  rw [seqPrefixOpacity_eq_of_isInternal_isMinimal (by decide) isInternal_ternaryDFAO
    isMinimal_ternaryDFAO, prefixOpacity_ternaryDFAO]
/-- The prefix opacity complexity of `ternaryDigitSumMod3` in base $3$ is $1$. -/
theorem seqPrefixOpacityComplexity_ternaryDigitSumMod3 :
    seqPrefixOpacityComplexity 3 ternaryDigitSumMod3 = 1 :=
  (isPrefixOpaqueSeq_iff_complexity_eq_one (by decide) ternaryDigitSumMod3).mp
    isPrefixOpaqueSeq_ternaryDigitSumMod3
end TernaryDigitSum

/-! ### Genuine-carrier counterexamples for source statement discrepancies -/
section SourceErrataWitnesses

/-- For $w = \varepsilon, v = 0$, $\{n < \min(|w|, |v|)\} = \emptyset$; `prefixDist w v = 1`. -/
theorem errata_prefixDist_proper_prefix :
    Word.fin ([] : List (Fin 2)) ≠ Word.fin [0] ∧
      {n : ℕ | n < min ([] : List (Fin 2)).length ([0] : List (Fin 2)).length} = ∅ ∧
      Word.prefixDist (Word.fin ([] : List (Fin 2))) (Word.fin [0]) = 1 :=
  ⟨by simp, by simp, by
    simpa using Word.prefixDist_eq_inv_two_pow (w := Word.fin ([] : List (Fin 2)))
      (v := Word.fin [0]) (h := 0) (fun _ hm ↦ by omega) (by simp)⟩

private def prop1CounterexampleM1 : TauCeti.DFAO (Fin 2) (Fin 3) Bool :=
  ⟨fun | 0, a => if a = 0 then 1 else 2 | 1, a => if a = 0 then 1 else 2 | _, _ => 2,
    0, fun | 0 => true | 1 => false | _ => true⟩
private def prop1CounterexampleM2 : TauCeti.DFAO (Fin 2) Bool Bool :=
  ⟨fun | false, a => a == 1 | true, _ => true, false, id⟩
private def prop1Collapse : Fin 3 → Bool | 0 | 1 => false | _ => true
private theorem prop1_output_eval_eq {w : List (Fin 2)} (hw : w ≠ []) :
    prop1CounterexampleM1.output (prop1CounterexampleM1.eval w) =
      prop1CounterexampleM2.output (prop1CounterexampleM2.eval w) := by
  have hcol : ∀ u : List (Fin 2),
      prop1Collapse (prop1CounterexampleM1.eval u) = prop1CounterexampleM2.eval u := fun u ↦ by
    induction u using List.reverseRecOn with
    | nil => simp [prop1Collapse, prop1CounterexampleM1, prop1CounterexampleM2]
    | append_singleton u a ih =>
      rw [prop1CounterexampleM1.eval_append_singleton,
        prop1CounterexampleM2.eval_append_singleton, ← ih]
      generalize prop1CounterexampleM1.eval u = s; fin_cases s <;> fin_cases a <;> rfl
  have hnz : prop1CounterexampleM1.eval w ≠ 0 := by
    induction w using List.reverseRecOn with
    | nil => exact False.elim (hw rfl)
    | append_singleton u a _ =>
      rw [prop1CounterexampleM1.eval_append_singleton]
      generalize prop1CounterexampleM1.eval u = s; fin_cases s <;> fin_cases a <;> decide
  rw [show prop1CounterexampleM2.output = id from rfl, id_eq, ← hcol w]
  generalize prop1CounterexampleM1.eval w = s at hnz ⊢
  fin_cases s <;> [exact False.elim (hnz rfl); rfl; rfl]
private theorem isAccessible_prop1CounterexampleM1 : IsAccessible prop1CounterexampleM1 := by
  rw [isAccessible_iff]; intro s; fin_cases s
  exacts [⟨[], by simp [prop1CounterexampleM1]⟩, ⟨[0], by simp [prop1CounterexampleM1]⟩,
    ⟨[1], by simp [prop1CounterexampleM1]⟩]

/-- Two finite accessible minimal $2$-automata ($3$ states vs $2$ states) induce identical output
words on all $w \in \widehat{\Sigma}_2$, yet disagree on `[]` and are not automaton-isomorphic. -/
theorem errata_prop1_nonempty_word_equiv :
    ∃ (M₁ : TauCeti.DFAO (Fin 2) (Fin 3) Bool) (M₂ : TauCeti.DFAO (Fin 2) Bool Bool),
      IsAccessible M₁ ∧ IsMinimal M₁ ∧ IsAccessible M₂ ∧ IsMinimal M₂ ∧
        (∀ η : List (Fin 2), prefixOutputWord M₁ η = prefixOutputWord M₂ η) ∧
        (∀ w : Word (Fin 2), computeWord M₁ w = computeWord M₂ w) ∧
        ¬ DFAOEquiv M₁ M₂ ∧ IsEmpty (AutomatonIso M₁ M₂) := by
  have hpref : ∀ η : List (Fin 2),
      prefixOutputWord prop1CounterexampleM1 η = prefixOutputWord prop1CounterexampleM2 η := by
    intro η; refine List.ext_getElem? fun m ↦ ?_
    rw [getElem?_prefixOutputWord, getElem?_prefixOutputWord]; split_ifs with hm
    · exact congrArg some (prop1_output_eval_eq (by rcases η with _ | _ <;> [simp at hm; simp]))
    · rfl
  refine ⟨prop1CounterexampleM1, prop1CounterexampleM2, isAccessible_prop1CounterexampleM1,
    isMinimal_of_sep [0] fun r s h0 h1 ↦ by
      fin_cases r <;> fin_cases s <;> simp [prop1CounterexampleM1] at h0 h1 ⊢,
    ?_, isMinimal_of_injective_output Function.injective_id, hpref, ?_, ?_, ⟨fun e ↦ ?_⟩⟩
  · rw [isAccessible_iff]; rintro (_ | _)
    exacts [⟨[], by simp [prop1CounterexampleM2]⟩, ⟨[1], by simp [prop1CounterexampleM2]⟩]
  · rintro (η | σ); · simp [hpref η]
    rw [computeWord_inf, computeWord_inf]; refine congrArg Word.inf (funext fun m ↦ ?_)
    simp only [Function.comp_apply, runInf_apply]; exact prop1_output_eval_eq (by simp)
  · intro heq; have hc := (dfaoEquiv_iff _ _).mp heq []
    simp [TauCeti.DFAO.compute_def, prop1CounterexampleM1, prop1CounterexampleM2] at hc
  · have hcard := Fintype.card_congr e.toEquiv; norm_num at hcard

/-- An accessible finite $2$-automaton exists whose initial state has no incoming transitions. -/
theorem errata_accessible_no_incoming_to_start :
    ∃ M : TauCeti.DFAO (Fin 2) (Fin 3) Bool,
      IsAccessible M ∧ ∀ (r : Fin 3) (a : Fin 2), M.step r a ≠ M.start :=
  ⟨prop1CounterexampleM1, isAccessible_prop1CounterexampleM1,
    fun r a ↦ by fin_cases r <;> fin_cases a <;> decide⟩

private def nonInternalNoOutputDFAO : TauCeti.DFAO (Fin 2) Bool Bool :=
  ⟨fun _ a ↦ a == 0, false, id⟩
private def nonInternalSeq (n : ℕ) : Bool := if n = 0 then false else decide (n % 2 = 0)
private def nonInternalModel : TauCeti.DFAO (Fin 2) (Fin 3) Bool :=
  ⟨fun | 0, a => if a = 0 then 0 else 2 | _, a => if a = 0 then 1 else 2,
    0, fun | 1 => true | _ => false⟩
private def nonInternalStateOfNat (n : ℕ) : Fin 3 :=
  if n = 0 then 0 else if n % 2 = 0 then 1 else 2
/-- A non-internal finite accessible $2$-automaton without output (`output = id`) generates a
prefix-transparent sequence $u$ satisfying $u(0) = u(2 \cdot 0 + 1)$ ($\sigma_1 = 0 \neq 1$). -/
theorem errata_remark_non_internal_no_output :
    ∃ (M : TauCeti.DFAO (Fin 2) Bool Bool) (u : ℕ → Bool),
      IsAccessible M ∧ M.output = id ∧ Generates M u ∧
        (∃ σ₁ σ₂ : Fin 2, σ₁ ≠ σ₂ ∧ u (σ₁ : ℕ) = u ((σ₁ : ℕ) * 2 + (σ₂ : ℕ))) ∧
        IsPrefixTransparentSeq 2 u ∧ ¬ IsPrefixOpaqueSeq 2 u := by
  have hgen : Generates nonInternalNoOutputDFAO nonInternalSeq := by
    rw [generates_def]; refine ⟨rfl, fun n hn ↦ ?_⟩; rw [Nat.digits_def' (by decide : 1 < 2) hn]
    simp only [List.map_cons, List.reverse_cons, TauCeti.DFAO.eval_append_singleton,
      nonInternalNoOutputDFAO, id_eq, nonInternalSeq, Nat.ne_of_gt hn, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have hint : IsInternal nonInternalModel nonInternalSeq := by
    rw [isInternal_iff]; refine ⟨inferInstance, ?_, rfl, generates_of_stateInvariant (by decide)
      nonInternalStateOfNat rfl (fun n a ↦ ?_) fun n ↦ ?_⟩
    · rw [isAccessible_iff]; intro s; fin_cases s
      exacts [⟨[], by simp [nonInternalModel]⟩, ⟨[1, 0], by simp [nonInternalModel]⟩,
        ⟨[1], by simp [nonInternalModel]⟩]
    · fin_cases a <;> rcases eq_or_ne n 0 with rfl | hn <;> try rfl
      · unfold nonInternalStateOfNat
        split_ifs <;> simp_all [nonInternalModel, show (2 * n) % 2 = 0 by omega]
      · unfold nonInternalStateOfNat
        split_ifs <;> simp_all [nonInternalModel, show (2 * n + 1) % 2 = 1 by omega]
    · unfold nonInternalStateOfNat nonInternalSeq; split_ifs <;> simp_all [nonInternalModel]
  have hmin : IsMinimal nonInternalModel :=
    isMinimal_of_sep [0] fun r s h0 h1 ↦ by
      fin_cases r <;> fin_cases s <;> simp [nonInternalModel] at h0 h1 ⊢
  have hhom : IsHomogeneousAutomaton nonInternalModel := by
    rw [isHomogeneousAutomaton_iff]; intro s; rw [isHomogeneousState_iff]; fin_cases s <;> decide
  have htrans : IsPrefixTransparentSeq 2 nonInternalSeq :=
    (isPrefixTransparentSeq_iff_of_isInternal_isMinimal (by decide) hint hmin).mpr
      hhom.isPrefixTransparentAutomaton
  refine ⟨nonInternalNoOutputDFAO, nonInternalSeq, ?_, rfl, hgen, ⟨0, 1, by decide, rfl⟩,
    htrans, fun hop ↦ ?_⟩
  · rw [isAccessible_iff]; rintro (_ | _)
    exacts [⟨[], by simp [nonInternalNoOutputDFAO]⟩, ⟨[0], by simp [nonInternalNoOutputDFAO]⟩]
  · have h0 := (isPrefixTransparentSeq_iff 2 nonInternalSeq).mp htrans
    have hhalf : seqPrefixOpacity 2 nonInternalSeq = 1 / 2 := by
      rw [(isPrefixOpaqueSeq_iff 2 nonInternalSeq).mp hop, maxOpacity_infPrefixDist (by decide)]
    linarith

/-- Variant of `paperfoldingSeq` setting $u(0) = -1$ while preserving $u(n)$ for $n \ge 1$. -/
def paperfoldingAlt : ℕ → ℤ | 0 => -1 | n + 1 => if TauCeti.paperfolding n then -1 else 1
/-- `paperfoldingAlt` satisfies $u(2^n) = 1$ and $u(2^n(2m + 1)) = (-1)^m$ for all $n, m \ge 0$,
yet is neither generated by nor isomorphic to `paperfoldingDFAO`. -/
theorem errata_paperfolding_zero_neg_one :
    (∀ n : ℕ, paperfoldingAlt (2 ^ n) = 1) ∧
      (∀ n m : ℕ, paperfoldingAlt (2 ^ n * (2 * m + 1)) = (-1 : ℤ) ^ m) ∧
      ¬ Generates paperfoldingDFAO paperfoldingAlt ∧
      IsEmpty (DFAOIso paperfoldingDFAO (intrinsicDFAO 2 paperfoldingAlt)) ∧
      IsEmpty (AutomatonIso paperfoldingDFAO (intrinsicAutomaton 2 paperfoldingAlt)) := by
  have heq : ∀ k > 0, paperfoldingAlt k = paperfoldingSeq k := by
    rintro (_ | k) hk <;> [omega; rfl]
  have hpow : ∀ n : ℕ, paperfoldingAlt (2 ^ n) = 1 := fun n ↦ by
    rw [heq _ (by positivity), paperfoldingSeq_two_pow]
  refine ⟨hpow, fun n m ↦ by rw [heq _ (by positivity), paperfoldingSeq_two_pow_mul_odd], ?_,
    ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · rw [generates_def]; rintro ⟨h0, _⟩; exact absurd h0 (by decide)
  · have hc := (dfaoEquiv_iff _ _).mp e.dfaoEquiv []
    rw [compute_intrinsicDFAO, TauCeti.DFAO.compute_def] at hc
    simp [paperfoldingDFAO, paperfoldingAlt] at hc
  · have hpf : paperfoldingDFAO.eval [1, 0] = paperfoldingDFAO.eval [] := by
      simp [paperfoldingDFAO]
    have heval := (e.map_eval [1, 0]).symm.trans ((congrArg e hpf).trans (e.map_eval []))
    rw [intrinsicAutomaton_def, TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.eval_mapOutput] at heval
    have hc : (intrinsicDFAO 2 paperfoldingAlt).compute [1, 0] =
        (intrinsicDFAO 2 paperfoldingAlt).compute [] := by simp [TauCeti.DFAO.compute_def, heval]
    rw [compute_intrinsicDFAO, compute_intrinsicDFAO,
      show fromDigitsMSB 2 ([1, 0] : List (Fin 2)) = 2 ^ 1 by
        simpa using fromDigitsMSB_append_singleton 2 [1] 0, fromDigitsMSB_nil, hpow 1] at hc
    exact absurd hc (by decide)

/-- In `ternaryDFAO`, $t(B, 10) = C \neq B$ and $z(1) \neq z(2)$, whereas $t(A, 1) = B = t(A, 10)$
and $z(1) = z(3)$ hold. -/
theorem errata_ternary_typo :
    (ternaryDFAO.evalFrom .B [1, 0] = .C ∧ TernaryState.C ≠ .B) ∧
      ternaryDigitSumMod3 1 ≠ ternaryDigitSumMod3 2 ∧
      (ternaryDFAO.eval [1] = .B ∧ ternaryDFAO.eval [1, 0] = .B) ∧
      ternaryDigitSumMod3 1 = ternaryDigitSumMod3 3 :=
  ⟨⟨by simp [ternaryDFAO], by decide⟩, by decide,
    ⟨by simp [ternaryDFAO], by simp [ternaryDFAO]⟩, by decide⟩
end SourceErrataWitnesses

end Papers.arxiv_2404_13601
