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

public import Papers.arxiv_2404_13601.Defs
public import TauCeti.Computability.AutomaticSequence.ReadingDirection

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Data.Nat.Digits

/-!
# Radix Generation, Internal Automata, and General Opacity (`arXiv:2404.13601`)

Most-significant-first base-$k$ sequence generation, internal finite $k$-automata
$\mathrm{AUT}_k(u)$, the one-state and identity automata, and general opacity
$\Omega_{\mathbf{d}}(\mathscr{A})$, $\Omega_{\mathbf{d}}(u)$, and opacity complexity
$\varpi_{\mathbf{d}}(u)$ under standard Lean axioms for J. -P. Allouche and J. -Y. Yao, *Opacity
complexity of automatic sequences. The general case* (`arXiv:2404.13601v1`, Sections 1–2).

## Main declarations

- `Papers.arxiv_2404_13601.fromDigitsMSB`, `Generates`, `IsInternal`, `IsInternalAutomaton`,
  `internalizePreDFAO`, `exists_isInternalAutomaton_of_isAutomatic`: most-significant-first base-$k$
  generation, internal $k$-automata $\mathrm{AUT}_k(u)$, and nonemptiness
  $\mathrm{AUT}_k(u) \neq \emptyset$ for $k$-automatic sequences.
- `Papers.arxiv_2404_13601.oneStateAutomaton`, `oneStateDFAO`, `identityAutomaton`,
  `identityAutomatonNoOutput`: the one-state $k$-automaton $\mathscr{I}_k$ and identity
  $2$-automaton $\mathscr{A}_{id}$.
- `Papers.arxiv_2404_13601.opacity`, `opacity_le_of_isFactor`, `maxOpacity`,
  `maxOpacity_eq_oneState`, `IsTransparentAutomaton`, `IsOpaqueAutomaton`, `sequenceOpacity`,
  `opacityComplexity`, `IsTransparentSeq`, `IsOpaqueSeq`: opacity of automata and automatic
  sequences attached to a comparison function $\mathbf{d}$.

## Source correspondence

- Section 1 (`\label{ex1}`, Figure `\label{iden}`, pp. 3–4, lines 199–299):
  `fromDigitsMSB`, `Generates`, `IsInternal`, `IsInternalAutomaton`, `internalizePreDFAO`,
  `exists_isInternalAutomaton_of_isAutomatic`, `oneStateAutomaton`, `oneStateDFAO`,
  `generates_oneStateDFAO`, `identityAutomaton`, `identityAutomatonNoOutput`,
  `computeWord_identityAutomaton`, `generates_identityAutomatonNoOutput`.
- Section 2 (`\label{def1}`, pp. 4–5, lines 307–392): `opacity`,
  `opacity_le_of_automatonHom`, `opacity_le_of_isFactor`, `opacity_eq_of_automatonIso`,
  `maxOpacity`, `maxOpacity_eq_oneState`, `IsTransparentAutomaton`, `IsOpaqueAutomaton`,
  `sequenceOpacity`, `opacityComplexity`, `IsTransparentSeq`, `IsOpaqueSeq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_13601

/-! ### Most-significant-first radix evaluation and internal $k$-automata -/

section RadixAndInternal

/-- The natural number represented by `w : List (Fin k)` in base `k` read most significant digit
first. -/
def fromDigitsMSB (k : ℕ) (w : List (Fin k)) : ℕ :=
  Nat.ofDigits k (w.map Fin.val).reverse

/-- Unfolded definition of `fromDigitsMSB`. -/
theorem fromDigitsMSB_def (k : ℕ) (w : List (Fin k)) :
    fromDigitsMSB k w = Nat.ofDigits k (w.map Fin.val).reverse := by rfl

@[simp, grind =]
theorem fromDigitsMSB_nil (k : ℕ) : fromDigitsMSB k [] = 0 := by
  simp [fromDigitsMSB_def]

@[simp, grind =]
theorem fromDigitsMSB_cons_zero (k : ℕ) [NeZero k] (w : List (Fin k)) :
    fromDigitsMSB k (0 :: w) = fromDigitsMSB k w := by
  simp [fromDigitsMSB_def, Nat.ofDigits_append]

@[simp, grind =]
theorem fromDigitsMSB_append_singleton (k : ℕ) (w : List (Fin k)) (a : Fin k) :
    fromDigitsMSB k (w ++ [a]) = k * fromDigitsMSB k w + a.val := by
  simp only [fromDigitsMSB_def, List.map_append, List.map_singleton, List.reverse_append,
    List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
  ring

@[simp, grind =]
theorem fromDigitsMSB_singleton (k : ℕ) (a : Fin k) :
    fromDigitsMSB k [a] = a.val := by
  simpa using fromDigitsMSB_append_singleton k [] a

/-- Concatenation formula for `fromDigitsMSB`. -/
theorem fromDigitsMSB_append (k : ℕ) (w z : List (Fin k)) :
    fromDigitsMSB k (w ++ z) = k ^ z.length * fromDigitsMSB k w + fromDigitsMSB k z := by
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z a ih =>
    rw [← List.append_assoc, fromDigitsMSB_append_singleton, ih, fromDigitsMSB_append_singleton,
      List.length_append, List.length_singleton, pow_succ]
    ring

/-- Base-`k` evaluation of `r` zeros is `0`. -/
theorem fromDigitsMSB_replicate_zero (k : ℕ) [NeZero k] (r : ℕ) :
    fromDigitsMSB k (List.replicate r 0) = 0 := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.replicate_succ, fromDigitsMSB_cons_zero, ih]

/-- Prepending `r` leading zeros does not change `fromDigitsMSB`. -/
theorem fromDigitsMSB_replicate_zero_append (k : ℕ) [NeZero k] (r : ℕ) (w : List (Fin k)) :
    fromDigitsMSB k (List.replicate r 0 ++ w) = fromDigitsMSB k w := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.replicate_succ, List.cons_append, fromDigitsMSB_cons_zero, ih]

@[simp, grind =]
theorem fromDigitsMSB_digits_reverse {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    fromDigitsMSB k ((Nat.digits k n).map (Fin.ofNat k)).reverse = n := by
  rw [fromDigitsMSB_def, List.map_reverse, List.reverse_reverse,
    Nat.map_val_map_ofNat_digits hk, Nat.ofDigits_digits]

/-- Every base-`k` word decomposes as leading zeros followed by the standard reversed `Nat.digits`
expansion of `fromDigitsMSB k w`. -/
theorem exists_replicate_zero_append_digits_reverse {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (w : List (Fin k)) :
    ∃ r : ℕ, w = List.replicate r 0 ++
      ((Nat.digits k (fromDigitsMSB k w)).map (Fin.ofNat k)).reverse := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons a w ih =>
    by_cases ha : a = 0
    · subst ha
      obtain ⟨r, hr⟩ := ih
      refine ⟨r + 1, ?_⟩
      rw [List.replicate_succ, List.cons_append, fromDigitsMSB_cons_zero, ← hr]
    · refine ⟨0, ?_⟩
      simp only [List.replicate_zero, List.nil_append]
      have hdigits : Nat.digits k (fromDigitsMSB k (a :: w)) = ((a :: w).map Fin.val).reverse := by
        rw [fromDigitsMSB_def]
        refine Nat.digits_ofDigits k (by omega) _ (fun d hd ↦ ?_) (fun _ ↦ ?_)
        · rw [List.mem_reverse, List.mem_map] at hd
          obtain ⟨x, _, rfl⟩ := hd
          exact x.2
        · simp only [List.map_cons, List.reverse_cons, List.getLast_append_of_ne_nil _
            (List.cons_ne_nil _ _), List.getLast_singleton]
          exact fun hval ↦ ha (Fin.ext hval)
      rw [hdigits, ← List.map_reverse, List.reverse_reverse, List.map_map]
      symm
      refine List.map_id'' ?_ (a :: w)
      intro x
      exact Fin.ext (Nat.mod_eq_of_lt x.2)

/-- Automaton with output `M` generates `u : ℕ → Y` if $u(0) = o(i_0)$ and for every $n \ge 1$ with
standard $k$-ary expansion $n_m \cdots n_0$, $u(n) = o(t(i_0, n_m \cdots n_0))$. -/
def Generates {k : ℕ} [NeZero k] {S Y : Type*}
    (M : TauCeti.DFAO (Fin k) S Y) (u : ℕ → Y) : Prop :=
  u 0 = M.output M.start ∧
    ∀ n : ℕ, 0 < n → u n = M.output (M.eval ((Nat.digits k n).map (Fin.ofNat k)).reverse)

/-- Unfolded definition of `Generates`. -/
theorem generates_def {k : ℕ} [NeZero k] {S Y : Type*}
    (M : TauCeti.DFAO (Fin k) S Y) (u : ℕ → Y) :
    Generates M u = (u 0 = M.output M.start ∧
      ∀ n : ℕ, 0 < n → u n = M.output (M.eval ((Nat.digits k n).map (Fin.ofNat k)).reverse)) := by
  rfl

/-- `M` generates `u` if and only if
`u n = M.compute ((Nat.digits k n).map (Fin.ofNat k)).reverse` for all `n : ℕ`. -/
theorem generates_iff_forall {k : ℕ} [NeZero k] {S Y : Type*}
    (M : TauCeti.DFAO (Fin k) S Y) (u : ℕ → Y) :
    Generates M u ↔
      ∀ n : ℕ, u n = M.compute ((Nat.digits k n).map (Fin.ofNat k)).reverse := by
  rw [generates_def]
  constructor
  · rintro ⟨h0, hpos⟩ n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [TauCeti.DFAO.compute_def] using h0
    · exact hpos n hn
  · intro h
    refine ⟨?_, fun n _ ↦ h n⟩
    simpa [TauCeti.DFAO.compute_def] using h 0

/-- If `M` generates `u` and satisfies $t(i_0, 0) = i_0$, then `M.compute w = u (fromDigitsMSB k w)`
for every word `w : List (Fin k)`. -/
theorem compute_eq_of_generates_of_step_start_zero {k : ℕ} [NeZero k] (hk : 2 ≤ k) {S Y : Type*}
    {M : TauCeti.DFAO (Fin k) S Y} {u : ℕ → Y} (hgen : Generates M u)
    (h0 : M.step M.start 0 = M.start) (w : List (Fin k)) :
    M.compute w = u (fromDigitsMSB k w) := by
  obtain ⟨r, hw⟩ := exists_replicate_zero_append_digits_reverse hk w
  conv_lhs => rw [hw]
  rw [M.compute_replicate_append_of_step_start_eq h0, ← (generates_iff_forall M u).mp hgen]

/-- An automaton with output `M` is an internal finite $k$-automaton for `u` if `M` has finitely
many states, is accessible, satisfies $t(i_0, 0) = i_0$, and generates `u`. -/
def IsInternal {k : ℕ} [NeZero k] {S Y : Type*}
    (M : TauCeti.DFAO (Fin k) S Y) (u : ℕ → Y) : Prop :=
  Finite S ∧ IsAccessible M ∧ M.step M.start 0 = M.start ∧ Generates M u

/-- Unfolded definition of `IsInternal`. -/
theorem isInternal_def {k : ℕ} [NeZero k] {S Y : Type*}
    (M : TauCeti.DFAO (Fin k) S Y) (u : ℕ → Y) :
    IsInternal M u = (Finite S ∧ IsAccessible M ∧ M.step M.start 0 = M.start ∧ Generates M u) := by
  rfl

@[simp, grind =]
theorem isInternal_iff {k : ℕ} [NeZero k] {S Y : Type*}
    (M : TauCeti.DFAO (Fin k) S Y) (u : ℕ → Y) :
    IsInternal M u ↔
      Finite S ∧ IsAccessible M ∧ M.step M.start 0 = M.start ∧ Generates M u := by
  rfl

/-- Any internal finite $k$-automaton for `u` evaluates every word `w` to `u (fromDigitsMSB k w)`.
-/
theorem IsInternal.compute_eq {k : ℕ} [NeZero k] (hk : 2 ≤ k) {S Y : Type*}
    {M : TauCeti.DFAO (Fin k) S Y} {u : ℕ → Y} (hM : IsInternal M u) (w : List (Fin k)) :
    M.compute w = u (fromDigitsMSB k w) := by
  rcases (isInternal_iff M u).mp hM with ⟨_, _, h0, hgen⟩
  exact compute_eq_of_generates_of_step_start_zero hk hgen h0 w

/-- Every sequence admitting a finite generating $k$-automaton is `TauCeti.IsAutomatic k`. -/
theorem Generates.isAutomatic {k : ℕ} [NeZero k] {S Y : Type*} [Finite S]
    {M : TauCeti.DFAO (Fin k) S Y} {u : ℕ → Y} (hgen : Generates M u) :
    TauCeti.IsAutomatic k u := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  rw [TauCeti.isAutomatic_iff_exists_dfao_reverse]
  refine ⟨Fin n, inferInstance, TauCeti.DFAO.reindex e M, fun n ↦ ?_⟩
  rw [TauCeti.DFAO.output_eval_reindex]
  exact (generates_iff_forall M u).mp hgen n

/-- Any sequence admitting an internal finite $k$-automaton is `TauCeti.IsAutomatic k`. -/
theorem IsInternal.isAutomatic {k : ℕ} [NeZero k] {S Y : Type*}
    {M : TauCeti.DFAO (Fin k) S Y} {u : ℕ → Y} (hM : IsInternal M u) :
    TauCeti.IsAutomatic k u := by
  rcases (isInternal_iff M u).mp hM with ⟨hfin, _, _, hgen⟩
  exact hgen.isAutomatic

/-- An unlabelled automaton `A` belongs to $\mathrm{AUT}_k(u)$ if `A` has finitely many states, is
accessible, satisfies $t(i_0, 0) = i_0$, and admits an output map $o$ such that `(A, o)` generates
`u`. -/
def IsInternalAutomaton {k : ℕ} [NeZero k] {S Y : Type*}
    (A : TauCeti.DFAO (Fin k) S Unit) (u : ℕ → Y) : Prop :=
  Finite S ∧ IsAccessible A ∧ A.step A.start 0 = A.start ∧
    ∃ o : S → Y, Generates ⟨A.step, A.start, o⟩ u

/-- Unfolded definition of `IsInternalAutomaton`. -/
theorem isInternalAutomaton_def {k : ℕ} [NeZero k] {S Y : Type*}
    (A : TauCeti.DFAO (Fin k) S Unit) (u : ℕ → Y) :
    IsInternalAutomaton A u = (Finite S ∧ IsAccessible A ∧ A.step A.start 0 = A.start ∧
      ∃ o : S → Y, Generates ⟨A.step, A.start, o⟩ u) := by
  rfl

@[simp, grind =]
theorem isInternalAutomaton_iff {k : ℕ} [NeZero k] {S Y : Type*}
    (A : TauCeti.DFAO (Fin k) S Unit) (u : ℕ → Y) :
    IsInternalAutomaton A u ↔
      Finite S ∧ IsAccessible A ∧ A.step A.start 0 = A.start ∧
        ∃ o : S → Y, Generates ⟨A.step, A.start, o⟩ u := by
  rfl

/-- Forgetting outputs turns an internal DFAO for `u` into an automaton in $\mathrm{AUT}_k(u)$. -/
theorem IsInternal.isInternalAutomaton {k : ℕ} [NeZero k] {S Y : Type*}
    {M : TauCeti.DFAO (Fin k) S Y} {u : ℕ → Y} (hM : IsInternal M u) :
    IsInternalAutomaton (M.mapOutput fun _ ↦ ()) u := by
  rcases (isInternal_iff M u).mp hM with ⟨hfin, hacc, h0, hgen⟩
  rw [isInternalAutomaton_iff]
  have hmk : (⟨(M.mapOutput fun _ ↦ ()).step, (M.mapOutput fun _ ↦ ()).start, M.output⟩ :
      TauCeti.DFAO (Fin k) S Y) = M := by
    rw [TauCeti.DFAO.mapOutput_step, TauCeti.DFAO.mapOutput_start]
  refine ⟨hfin, ?_, by simpa using h0, M.output, hmk.symm ▸ hgen⟩
  rw [isAccessible_iff] at hacc ⊢
  intro s
  obtain ⟨w, hw⟩ := hacc s
  exact ⟨w, by simpa using hw⟩

/-- Adjoining a fresh initial state `none` ($i'_0$) to `M` so that $t'(i'_0, 0) = i'_0$ while
preserving the generated sequence. -/
def internalizePreDFAO {k : ℕ} [NeZero k] {S Y : Type*}
    (M : TauCeti.DFAO (Fin k) S Y) : TauCeti.DFAO (Fin k) (Option S) Y where
  step
    | none, a => if a = 0 then none else some (M.step M.start a)
    | some s, a => some (M.step s a)
  start := none
  output
    | none => M.output M.start
    | some s => M.output s

private theorem internalizePreDFAO_evalFrom_some {k : ℕ} [NeZero k] {S Y : Type*}
    (M : TauCeti.DFAO (Fin k) S Y) (s : S) (w : List (Fin k)) :
    (internalizePreDFAO M).evalFrom (some s) w = some (M.evalFrom s w) := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    rw [TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons]
    exact ih (M.step s a)

/-- `internalizePreDFAO M` satisfies $t'(i'_0, 0) = i'_0$ and generates every sequence generated by
`M`. -/
theorem generates_internalizePreDFAO {k : ℕ} [NeZero k] (hk : 2 ≤ k) {S Y : Type*}
    {M : TauCeti.DFAO (Fin k) S Y} {u : ℕ → Y} (hgen : Generates M u) :
    (internalizePreDFAO M).step (internalizePreDFAO M).start 0 = (internalizePreDFAO M).start ∧
      Generates (internalizePreDFAO M) u := by
  rcases (generates_def M u) ▸ hgen with ⟨h0, hpos⟩
  refine ⟨rfl, ?_⟩
  rw [generates_def]
  refine ⟨h0, fun n hn ↦ ?_⟩
  rw [hpos n hn]
  have hne : Nat.digits k n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)
  have hlast_ne : (Nat.digits k n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero k (Nat.ne_of_gt hn)
  have hlast_lt : (Nat.digits k n).getLast hne < k :=
    Nat.digits_lt_base (by omega) (List.getLast_mem hne)
  have hrev_ne : ((Nat.digits k n).map (Fin.ofNat k)).reverse ≠ [] := by
    simpa using hne
  obtain ⟨init, d, hd_eq⟩ := List.exists_cons_of_ne_nil hrev_ne
  have hinit_ne : init ≠ 0 := by
    have hhead :
        (((Nat.digits k n).map (Fin.ofNat k)).reverse).head? = some init := by
      simp [hd_eq]
    rw [List.head?_reverse, List.getLast?_map, List.getLast?_eq_some_getLast hne] at hhead
    have hinit : Fin.ofNat k ((Nat.digits k n).getLast hne) = init :=
      Option.some.inj (by simpa using hhead)
    intro hzero
    rw [hzero] at hinit
    have hval := congrArg Fin.val hinit
    simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt hlast_lt] at hval
    exact hlast_ne hval
  rw [hd_eq, TauCeti.DFAO.eval_cons, TauCeti.DFAO.eval_cons]
  have hstep : (internalizePreDFAO M).step (internalizePreDFAO M).start init =
      some (M.step M.start init) := by
    change (if init = 0 then none else some (M.step M.start init)) = _
    simp [hinit_ne]
  rw [hstep, internalizePreDFAO_evalFrom_some]
  rfl

/-- Nonemptiness of $\mathrm{AUT}_k(u)$: every `TauCeti.IsAutomatic k` sequence admits an internal
finite $k$-automaton with output (`IsInternal`) and hence an element of $\mathrm{AUT}_k(u)$. -/
theorem exists_isInternal_of_isAutomatic {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Y : Type*}
    {u : ℕ → Y} (hu : TauCeti.IsAutomatic k u) :
    ∃ (S : Type) (M : TauCeti.DFAO (Fin k) S Y), IsInternal M u := by
  obtain ⟨Q, hQ, M₀, hM₀⟩ := (TauCeti.isAutomatic_iff_exists_dfao_reverse).mp hu
  have hgen₀ : Generates M₀ u := (generates_iff_forall M₀ u).mpr hM₀
  obtain ⟨hstep0, hgen'⟩ := generates_internalizePreDFAO hk hgen₀
  let M₁ := (internalizePreDFAO M₀).restrictReachable
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (internalizePreDFAO M₀).reachable
  refine ⟨Fin n, TauCeti.DFAO.reindex e M₁, ?_⟩
  rw [isInternal_iff]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [isAccessible_iff]
    intro s
    obtain ⟨w, hw⟩ := (isAccessible_iff M₁).mp (isAccessible_restrictReachable _) (e.symm s)
    exact ⟨w, by simp [hw]⟩
  · rw [TauCeti.DFAO.reindex_apply_step, TauCeti.DFAO.reindex_apply_start, e.symm_apply_apply]
    congr 1
    exact Subtype.ext (by simpa [M₁] using hstep0)
  · rw [generates_iff_forall]
    intro m
    rw [TauCeti.DFAO.compute_reindex, TauCeti.DFAO.compute_def,
      (internalizePreDFAO M₀).output_eval_restrictReachable]
    exact (generates_iff_forall (internalizePreDFAO M₀) u).mp hgen' m

/-- For every $k$-automatic sequence $u$, $\mathrm{AUT}_k(u) \neq \emptyset$. -/
theorem exists_isInternalAutomaton_of_isAutomatic {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Y : Type*}
    {u : ℕ → Y} (hu : TauCeti.IsAutomatic k u) :
    ∃ (S : Type) (A : TauCeti.DFAO (Fin k) S Unit), IsInternalAutomaton A u := by
  obtain ⟨S, M, hM⟩ := exists_isInternal_of_isAutomatic hk hu
  exact ⟨S, M.mapOutput fun _ ↦ (), hM.isInternalAutomaton⟩

end RadixAndInternal

/-! ### The one-state $k$-automaton $\mathscr{I}_k$ and identity $2$-automaton $\mathscr{A}_{id}$ -/

section ConcreteAutomata

/-- The one-state $k$-automaton $\mathscr{I}_k$ on `Unit`. -/
def oneStateAutomaton (k : ℕ) : TauCeti.DFAO (Fin k) Unit Unit where
  step _ _ := ()
  start := ()
  output _ := ()

/-- Unfolded definition of `oneStateAutomaton`. -/
theorem oneStateAutomaton_def (k : ℕ) :
    oneStateAutomaton k = ⟨fun _ _ ↦ (), (), fun _ ↦ ()⟩ := by rfl

@[simp, grind =]
theorem oneStateAutomaton_step (k : ℕ) (s : Unit) (a : Fin k) :
    (oneStateAutomaton k).step s a = () := by rfl

@[simp, grind =]
theorem oneStateAutomaton_start (k : ℕ) : (oneStateAutomaton k).start = () := by rfl

/-- $\mathscr{I}_k$ is strictly accessible. -/
theorem isStrictlyAccessible_oneStateAutomaton (k : ℕ) :
    IsStrictlyAccessible (oneStateAutomaton k) := by
  rw [isStrictlyAccessible_iff]
  intro ⟨⟩ ⟨⟩
  exact ⟨[], rfl⟩

/-- $\mathscr{I}_k$ is accessible. -/
theorem isAccessible_oneStateAutomaton (k : ℕ) : IsAccessible (oneStateAutomaton k) :=
  (isStrictlyAccessible_oneStateAutomaton k).isAccessible

/-- $\mathscr{I}_k$ is a factor of every finite $k$-automaton `M`. -/
theorem isFactor_oneStateAutomaton {k : ℕ} {S Δ : Type*} (M : TauCeti.DFAO (Fin k) S Δ) :
    IsFactor (oneStateAutomaton k) M := by
  rw [isFactor_iff]
  refine ⟨⟨fun _ ↦ (), rfl, fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨⟩
  exact ⟨M.start, rfl⟩

/-- Up to isomorphism, $\mathscr{I}_k$ is the unique one-state $k$-automaton. -/
def automatonIso_oneStateAutomaton_of_unique {k : ℕ} {S Δ : Type*} [Unique S]
    (M : TauCeti.DFAO (Fin k) S Δ) : AutomatonIso M (oneStateAutomaton k) where
  toEquiv := Equiv.ofUnique S Unit
  map_start' := rfl
  map_step' _ _ := rfl

/-- The one-state $k$-automaton with constant output `y₀`. -/
def oneStateDFAO (k : ℕ) {Y : Type*} (y₀ : Y) : TauCeti.DFAO (Fin k) Unit Y where
  step _ _ := ()
  start := ()
  output _ := y₀

/-- Unfolded definition of `oneStateDFAO`. -/
theorem oneStateDFAO_def (k : ℕ) {Y : Type*} (y₀ : Y) :
    oneStateDFAO k y₀ = ⟨fun _ _ ↦ (), (), fun _ ↦ y₀⟩ := by rfl

@[simp, grind =]
theorem oneStateDFAO_step (k : ℕ) {Y : Type*} (y₀ : Y) (s : Unit) (a : Fin k) :
    (oneStateDFAO k y₀).step s a = () := by rfl

@[simp, grind =]
theorem oneStateDFAO_start (k : ℕ) {Y : Type*} (y₀ : Y) :
    (oneStateDFAO k y₀).start = () := by rfl

@[simp, grind =]
theorem oneStateDFAO_output (k : ℕ) {Y : Type*} (y₀ : Y) (s : Unit) :
    (oneStateDFAO k y₀).output s = y₀ := by rfl

/-- `oneStateDFAO k y₀` generates the constant sequence `fun _ ↦ y₀`. -/
theorem generates_oneStateDFAO (k : ℕ) [NeZero k] {Y : Type*} (y₀ : Y) :
    Generates (oneStateDFAO k y₀) (fun _ ↦ y₀) := by
  rw [generates_iff_forall]
  intro n
  simp [TauCeti.DFAO.compute_def]

/-- The identity $2$-automaton $\mathscr{A}_{id}$ with states $A = \mathrm{false}$,
$B = \mathrm{true}$ and output $o(A) = 0$, $o(B) = 1$. -/
def identityAutomaton : TauCeti.DFAO (Fin 2) Bool (Fin 2) where
  step _ a := a == 1
  start := false
  output b := if b then 1 else 0

/-- Unfolded definition of `identityAutomaton`. -/
theorem identityAutomaton_def :
    identityAutomaton =
      ⟨fun _ (a : Fin 2) ↦ a == 1, false, fun b ↦ if b then (1 : Fin 2) else 0⟩ := by rfl

@[simp, grind =]
theorem identityAutomaton_step (s : Bool) (a : Fin 2) :
    identityAutomaton.step s a = (a == 1) := by rfl

@[simp, grind =]
theorem identityAutomaton_start : identityAutomaton.start = false := by rfl

@[simp, grind =]
theorem identityAutomaton_output (b : Bool) :
    identityAutomaton.output b = if b then (1 : Fin 2) else 0 := by rfl

/-- The identity $2$-automaton $\mathscr{A}_{id}$ without output (identity output on states
`Bool`). -/
def identityAutomatonNoOutput : TauCeti.DFAO (Fin 2) Bool Bool where
  step _ a := a == 1
  start := false
  output b := b

@[simp, grind =]
theorem identityAutomatonNoOutput_step (s : Bool) (a : Fin 2) :
    identityAutomatonNoOutput.step s a = (a == 1) := by rfl

@[simp, grind =]
theorem identityAutomatonNoOutput_start : identityAutomatonNoOutput.start = false := by rfl

@[simp, grind =]
theorem identityAutomatonNoOutput_output (b : Bool) :
    identityAutomatonNoOutput.output b = b := by rfl

/-- $\mathscr{A}_{id}$ is strictly accessible. -/
theorem isStrictlyAccessible_identityAutomaton : IsStrictlyAccessible identityAutomaton := by
  rw [isStrictlyAccessible_iff]
  intro r s
  cases s with
  | false => exact ⟨[0], by simp⟩
  | true => exact ⟨[1], by simp⟩

private theorem identityAutomaton_output_step (s : Bool) (a : Fin 2) :
    identityAutomaton.output (identityAutomaton.step s a) = a := by
  fin_cases a <;> rfl

/-- On every non-empty word `w ++ [a]`, `identityAutomaton` outputs `a`. -/
theorem identityAutomaton_output_eval_append_singleton (w : List (Fin 2)) (a : Fin 2) :
    identityAutomaton.output (identityAutomaton.eval (w ++ [a])) = a := by
  rw [identityAutomaton.eval_append_singleton]
  exact identityAutomaton_output_step (identityAutomaton.eval w) a

/-- $(\mathscr{A}_{id}, o)(\eta) = \eta$ for all $\eta \in \widehat{\Sigma}_2$. -/
theorem computeWord_identityAutomaton (η : Word (Fin 2)) :
    computeWord identityAutomaton η = η := by
  refine Word.ext_get? fun m ↦ ?_
  cases η with
  | fin l =>
    rw [computeWord_fin, Word.get?_fin, Word.get?_fin, getElem?_prefixOutputWord]
    split_ifs with hm
    · rw [List.getElem?_eq_getElem hm, List.take_succ_eq_append_getElem hm,
        identityAutomaton_output_eval_append_singleton]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hm)]
  | inf σ =>
    rw [computeWord_inf, Word.get?_inf, Word.get?_inf]
    congr 1
    cases m with
    | zero =>
      change identityAutomaton.output (runInf identityAutomaton σ 0) = σ 0
      rw [runInf_zero, identityAutomaton_start]
      exact identityAutomaton_output_step false (σ 0)
    | succ m =>
      change identityAutomaton.output (runInf identityAutomaton σ (m + 1)) = σ (m + 1)
      rw [runInf_succ]
      exact identityAutomaton_output_step _ (σ (m + 1))

/-- Without output, $\mathscr{A}_{id}$ generates the periodic sequence $ABAB\cdots$
(`fun n ↦ decide (n % 2 = 1)`). -/
theorem generates_identityAutomatonNoOutput :
    Generates identityAutomatonNoOutput (fun n ↦ decide (n % 2 = 1)) := by
  rw [generates_def]
  refine ⟨rfl, fun n hn ↦ ?_⟩
  rw [Nat.digits_def' (by decide : 1 < 2) hn]
  simp only [List.map_cons, List.reverse_cons, TauCeti.DFAO.eval_append_singleton,
    identityAutomatonNoOutput_output, identityAutomatonNoOutput_step]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

end ConcreteAutomata

/-! ### Opacity and opacity complexity -/

section Opacity

/-- The opacity $\Omega_{\mathbf{d}}(\mathscr{A}) =
\sup_{\sigma \in \Sigma_k^{\mathbb{N}}} \inf_{o \in Y^S} \mathbf{d}(o(\mathscr{A}\sigma), \sigma)$
of a $k$-automaton `M` attached to a comparison function `d`. -/
noncomputable def opacity {k : ℕ} {S Δ Y : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ)
    (M : TauCeti.DFAO (Fin k) S Δ) : ℝ :=
  ⨆ σ : ℕ → Fin k, ⨅ o : S → Y, d (o ∘ runInf M σ) σ

/-- Unfolded definition of `opacity`. -/
theorem opacity_def {k : ℕ} {S Δ Y : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ)
    (M : TauCeti.DFAO (Fin k) S Δ) :
    opacity d M = ⨆ σ : ℕ → Fin k, ⨅ o : S → Y, d (o ∘ runInf M σ) σ := by rfl

@[simp, grind =]
theorem opacity_mk {k : ℕ} {S Δ Δ' Y : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ)
    (M : TauCeti.DFAO (Fin k) S Δ) (o₀ : S → Δ') :
    opacity d (⟨M.step, M.start, o₀⟩ : TauCeti.DFAO (Fin k) S Δ') = opacity d M := by
  simp [opacity_def]

@[simp, grind =]
theorem opacity_mapOutput {k : ℕ} {S Δ Δ' Y : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ)
    (M : TauCeti.DFAO (Fin k) S Δ) (f : Δ → Δ') :
    opacity d (M.mapOutput f) = opacity d M := by
  have hrun : ∀ σ : ℕ → Fin k, runInf (M.mapOutput f) σ = runInf M σ := fun σ ↦ by
    funext m
    rw [runInf_apply, runInf_apply, M.eval_mapOutput]
  simp [opacity_def, hrun]

private theorem bddBelow_inner_opacity {k : ℕ} {S Δ Y : Type*} {d : (ℕ → Y) → (ℕ → Fin k) → ℝ}
    (hd₀ : ∀ v σ, 0 ≤ d v σ) (M : TauCeti.DFAO (Fin k) S Δ) (σ : ℕ → Fin k) :
    BddBelow (Set.range fun o : S → Y ↦ d (o ∘ runInf M σ) σ) :=
  ⟨0, by rintro _ ⟨o, rfl⟩; exact hd₀ _ _⟩

private theorem bddAbove_outer_opacity {k : ℕ} {S Δ Y : Type*} {d : (ℕ → Y) → (ℕ → Fin k) → ℝ}
    (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    (M : TauCeti.DFAO (Fin k) S Δ) :
    BddAbove (Set.range fun σ : ℕ → Fin k ↦ ⨅ o : S → Y, d (o ∘ runInf M σ) σ) := by
  obtain ⟨C, hC⟩ := hd_bdd
  refine ⟨C, ?_⟩
  rintro _ ⟨σ, rfl⟩
  obtain ⟨y, hy⟩ := hC σ
  exact (ciInf_le (bddBelow_inner_opacity hd₀ M σ) (fun _ ↦ y)).trans hy

/-- Nonnegativity of $\Omega_{\mathbf{d}}(\mathscr{A})$ for nonnegative comparison functions. -/
theorem opacity_nonneg {k : ℕ} [NeZero k] {S Δ Y : Type*} [Nonempty Y]
    {d : (ℕ → Y) → (ℕ → Fin k) → ℝ} (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    (M : TauCeti.DFAO (Fin k) S Δ) : 0 ≤ opacity d M := by
  rw [opacity_def]
  have h0 : 0 ≤ ⨅ o : S → Y, d (o ∘ runInf M (fun _ ↦ 0)) (fun _ ↦ 0) :=
    le_ciInf fun o ↦ hd₀ _ _
  exact h0.trans (le_ciSup (bddAbove_outer_opacity hd₀ hd_bdd M) (fun _ ↦ 0))

/-- Monotonicity of opacity along any $k$-automaton homomorphism:
$\Omega_{\mathbf{d}}(\mathscr{A}) \le \Omega_{\mathbf{d}}(\lambda(\mathscr{A}))$. -/
theorem opacity_le_of_automatonHom {k : ℕ} {S S' Δ Δ' Y : Type*} [Nonempty Y]
    {d : (ℕ → Y) → (ℕ → Fin k) → ℝ} (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    {M : TauCeti.DFAO (Fin k) S Δ} {M' : TauCeti.DFAO (Fin k) S' Δ'}
    (φ : AutomatonHom M M') : opacity d M ≤ opacity d M' := by
  rw [opacity_def, opacity_def]
  refine ciSup_mono (bddAbove_outer_opacity hd₀ hd_bdd M') fun σ ↦ ?_
  refine le_ciInf fun o' ↦ ?_
  have hcomp : (o' ∘ φ) ∘ runInf M σ = o' ∘ runInf M' σ := by
    funext m
    simp [Function.comp]
  rw [← hcomp]
  exact ciInf_le (bddBelow_inner_opacity hd₀ M σ) (o' ∘ φ)

/-- Factor monotonicity: if `M'` is a factor of `M`, then
$\Omega_{\mathbf{d}}(M) \le \Omega_{\mathbf{d}}(M')$. -/
theorem opacity_le_of_isFactor {k : ℕ} {S S' Δ Δ' Y : Type*} [Nonempty Y]
    {d : (ℕ → Y) → (ℕ → Fin k) → ℝ} (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    {M : TauCeti.DFAO (Fin k) S Δ} {M' : TauCeti.DFAO (Fin k) S' Δ'}
    (hfac : IsFactor M' M) : opacity d M ≤ opacity d M' := by
  obtain ⟨φ, _⟩ := (isFactor_iff M' M).mp hfac
  exact opacity_le_of_automatonHom hd₀ hd_bdd φ

/-- Isomorphism invariance of opacity: $\mathscr{A} \simeq \mathscr{A}' \implies
\Omega_{\mathbf{d}}(\mathscr{A}) = \Omega_{\mathbf{d}}(\mathscr{A}')$. -/
theorem opacity_eq_of_automatonIso {k : ℕ} {S S' Δ Δ' Y : Type*}
    (d : (ℕ → Y) → (ℕ → Fin k) → ℝ)
    {M : TauCeti.DFAO (Fin k) S Δ} {M' : TauCeti.DFAO (Fin k) S' Δ'}
    (e : AutomatonIso M M') : opacity d M = opacity d M' := by
  rw [opacity_def, opacity_def]
  refine iSup_congr fun σ ↦ ?_
  refine Equiv.iInf_congr (Equiv.arrowCongr e.toEquiv (Equiv.refl Y)) fun o ↦ ?_
  have hcomp : Equiv.arrowCongr e.toEquiv (Equiv.refl Y) o ∘ runInf M' σ = o ∘ runInf M σ := by
    funext m
    simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, ← e.runInf_comp σ m]
    exact congrArg o (e.toEquiv.symm_apply_apply (runInf M σ m))
  rw [hcomp]

/-- Maximum opacity $M_k = \sup_{\mathscr{A} \in \mathrm{AUT}_k} \Omega_{\mathbf{d}}(\mathscr{A})$
over all finite accessible $k$-automata. -/
noncomputable def maxOpacity (k : ℕ) {Y : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ (S : Type) (A : TauCeti.DFAO (Fin k) S Unit),
    Finite S ∧ IsAccessible A ∧ x = opacity d A}

/-- Unfolded definition of `maxOpacity`. -/
theorem maxOpacity_def (k : ℕ) {Y : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ) :
    maxOpacity k d = sSup {x : ℝ | ∃ (S : Type) (A : TauCeti.DFAO (Fin k) S Unit),
      Finite S ∧ IsAccessible A ∧ x = opacity d A} := by rfl

/-- $M_k = \Omega_{\mathbf{d}}(\mathscr{I}_k)$: the one-state $k$-automaton achieves the supremum
of $\Omega_{\mathbf{d}}$ over $\mathrm{AUT}_k$. -/
theorem maxOpacity_eq_oneState {k : ℕ} {Y : Type*} [Nonempty Y]
    {d : (ℕ → Y) → (ℕ → Fin k) → ℝ} (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C) :
    maxOpacity k d = opacity d (oneStateAutomaton k) := by
  rw [maxOpacity_def]
  refine IsGreatest.csSup_eq ⟨⟨Unit, oneStateAutomaton k, inferInstance,
    isAccessible_oneStateAutomaton k, rfl⟩, ?_⟩
  rintro _ ⟨S, A, _, _, rfl⟩
  exact opacity_le_of_isFactor hd₀ hd_bdd (isFactor_oneStateAutomaton A)

/-- For every $k$-automaton `M`, $\Omega_{\mathbf{d}}(M) \le M_k$. -/
theorem opacity_le_maxOpacity {k : ℕ} {S Δ Y : Type*} [Nonempty Y]
    {d : (ℕ → Y) → (ℕ → Fin k) → ℝ} (hd₀ : ∀ v σ, 0 ≤ d v σ)
    (hd_bdd : ∃ C : ℝ, ∀ σ : ℕ → Fin k, ∃ y : Y, d (fun _ ↦ y) σ ≤ C)
    (M : TauCeti.DFAO (Fin k) S Δ) : opacity d M ≤ maxOpacity k d := by
  rw [maxOpacity_eq_oneState hd₀ hd_bdd]
  exact opacity_le_of_isFactor hd₀ hd_bdd (isFactor_oneStateAutomaton M)

/-- A $k$-automaton `M` is transparent attached to `d` if $\Omega_{\mathbf{d}}(M) = 0$. -/
def IsTransparentAutomaton {k : ℕ} {S Δ Y : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ)
    (M : TauCeti.DFAO (Fin k) S Δ) : Prop :=
  opacity d M = 0

@[simp, grind =]
theorem isTransparentAutomaton_iff {k : ℕ} {S Δ Y : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ)
    (M : TauCeti.DFAO (Fin k) S Δ) :
    IsTransparentAutomaton d M ↔ opacity d M = 0 := by rfl

/-- A $k$-automaton `M` is opaque attached to `d` if $\Omega_{\mathbf{d}}(M) = M_k$. -/
def IsOpaqueAutomaton {k : ℕ} {S Δ Y : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ)
    (M : TauCeti.DFAO (Fin k) S Δ) : Prop :=
  opacity d M = maxOpacity k d

@[simp, grind =]
theorem isOpaqueAutomaton_iff {k : ℕ} {S Δ Y : Type*} (d : (ℕ → Y) → (ℕ → Fin k) → ℝ)
    (M : TauCeti.DFAO (Fin k) S Δ) :
    IsOpaqueAutomaton d M ↔ opacity d M = maxOpacity k d := by rfl

/-- The opacity $\Omega_{\mathbf{d}}(u) = \sup_{\mathscr{A} \in \mathrm{AUT}_k(u)}
\Omega_{\mathbf{d}}(\mathscr{A})$ of a $k$-automatic sequence `u : ℕ → Z`. -/
noncomputable def sequenceOpacity {k : ℕ} [NeZero k] {Y Z : Type*}
    (d : (ℕ → Y) → (ℕ → Fin k) → ℝ) (u : ℕ → Z) : ℝ :=
  sSup {x : ℝ | ∃ (S : Type) (A : TauCeti.DFAO (Fin k) S Unit),
    IsInternalAutomaton A u ∧ x = opacity d A}

/-- Unfolded definition of `sequenceOpacity`. -/
theorem sequenceOpacity_def {k : ℕ} [NeZero k] {Y Z : Type*}
    (d : (ℕ → Y) → (ℕ → Fin k) → ℝ) (u : ℕ → Z) :
    sequenceOpacity d u = sSup {x : ℝ | ∃ (S : Type) (A : TauCeti.DFAO (Fin k) S Unit),
      IsInternalAutomaton A u ∧ x = opacity d A} := by rfl

/-- The opacity complexity $\varpi_{\mathbf{d}}(u) = \Omega_{\mathbf{d}}(u) / M_k$ of a
$k$-automatic sequence `u : ℕ → Z`. -/
noncomputable def opacityComplexity {k : ℕ} [NeZero k] {Y Z : Type*}
    (d : (ℕ → Y) → (ℕ → Fin k) → ℝ) (u : ℕ → Z) : ℝ :=
  sequenceOpacity d u / maxOpacity k d

/-- Unfolded definition of `opacityComplexity`. -/
theorem opacityComplexity_def {k : ℕ} [NeZero k] {Y Z : Type*}
    (d : (ℕ → Y) → (ℕ → Fin k) → ℝ) (u : ℕ → Z) :
    opacityComplexity d u = sequenceOpacity d u / maxOpacity k d := by rfl

/-- Sequence `u` is transparent attached to `d` if $\Omega_{\mathbf{d}}(u) = 0$. -/
def IsTransparentSeq {k : ℕ} [NeZero k] {Y Z : Type*}
    (d : (ℕ → Y) → (ℕ → Fin k) → ℝ) (u : ℕ → Z) : Prop :=
  sequenceOpacity d u = 0

@[simp, grind =]
theorem isTransparentSeq_iff {k : ℕ} [NeZero k] {Y Z : Type*}
    (d : (ℕ → Y) → (ℕ → Fin k) → ℝ) (u : ℕ → Z) :
    IsTransparentSeq d u ↔ sequenceOpacity d u = 0 := by rfl

/-- When $M_k \neq 0$, `u` is transparent if and only if $\varpi_{\mathbf{d}}(u) = 0$. -/
theorem isTransparentSeq_iff_opacityComplexity_eq_zero {k : ℕ} [NeZero k] {Y Z : Type*}
    {d : (ℕ → Y) → (ℕ → Fin k) → ℝ} (hMk : maxOpacity k d ≠ 0) (u : ℕ → Z) :
    IsTransparentSeq d u ↔ opacityComplexity d u = 0 := by
  rw [isTransparentSeq_iff, opacityComplexity_def, div_eq_zero_iff]
  exact ⟨Or.inl, fun h ↦ h.resolve_right hMk⟩

/-- Sequence `u` is opaque attached to `d` if $\Omega_{\mathbf{d}}(u) = M_k$. -/
def IsOpaqueSeq {k : ℕ} [NeZero k] {Y Z : Type*}
    (d : (ℕ → Y) → (ℕ → Fin k) → ℝ) (u : ℕ → Z) : Prop :=
  sequenceOpacity d u = maxOpacity k d

@[simp, grind =]
theorem isOpaqueSeq_iff {k : ℕ} [NeZero k] {Y Z : Type*}
    (d : (ℕ → Y) → (ℕ → Fin k) → ℝ) (u : ℕ → Z) :
    IsOpaqueSeq d u ↔ sequenceOpacity d u = maxOpacity k d := by rfl

/-- When $M_k \neq 0$, `u` is opaque if and only if $\varpi_{\mathbf{d}}(u) = 1$. -/
theorem isOpaqueSeq_iff_opacityComplexity_eq_one {k : ℕ} [NeZero k] {Y Z : Type*}
    {d : (ℕ → Y) → (ℕ → Fin k) → ℝ} (hMk : maxOpacity k d ≠ 0) (u : ℕ → Z) :
    IsOpaqueSeq d u ↔ opacityComplexity d u = 1 := by
  rw [isOpaqueSeq_iff, opacityComplexity_def, div_eq_one_iff_eq hMk]

end Opacity

end Papers.arxiv_2404_13601
