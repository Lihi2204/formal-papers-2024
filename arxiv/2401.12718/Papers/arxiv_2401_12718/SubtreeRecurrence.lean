module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Kornev, "$n$-valued Coset Groups
   and Dynamics", arXiv:2401.12718v1, https://arxiv.org/abs/2401.12718v1, DOI:
   https://doi.org/10.1134/S000143462407006X. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2401_12718.SymbolicDynamics

/-!
# Lexicographic Order and Subtree Fibonacci Recurrences on $\Gamma$ (`arxiv-2401.12718`)

This module formalizes the lexicographic ordering and Fibonacci tail-counting theorems on the
oriented cubeless word tree $\Gamma$ of
$\mathbb{G}_\varphi(\mathbb{Z}/3\mathbb{Z} * \mathbb{Z}/3\mathbb{Z})$:

* strict lexicographic ordering across every level of $\Gamma$ (`gammaChildren_lt_of_lt`,
  `gammaLevel_pairwise_lt`);
* Fibonacci level counts (`Nat.fib (d + 2)` vs `Nat.fib (d + 1)`) and the two-step recurrence
  `length_subtreeLevel_add_two` for every vertex subtree $\Gamma_v$;
* the Fibonacci recurrence $Q_{k+2} = Q_{k+1} + Q_k$ along $\Theta_k = \Psi(aab)_k$ both within
  $\Gamma$ (`countGeTheta_recurrence`) and across all cubeless binary words of length
  $|\Psi| + k$ (`countCubelessGeTheta_recurrence`, `countCubelessGeTheta_recurrence_nil`), for any
  cubeless word $\Psi$ whose last letter is not $a$ (`false`).

Uses standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2401_12718.gammaChildren_lt_of_lt`,
  `Papers.arxiv_2401_12718.gammaLevel_pairwise_lt`
* `Papers.arxiv_2401_12718.length_subtreeLevel_of_endsSingle`,
  `Papers.arxiv_2401_12718.length_subtreeLevel_of_endsDouble`,
  `Papers.arxiv_2401_12718.length_subtreeLevel_add_two`
* `Papers.arxiv_2401_12718.periodicAAB`, `Papers.arxiv_2401_12718.thetaWord`,
  `Papers.arxiv_2401_12718.countGeTheta`, `Papers.arxiv_2401_12718.countGeTheta_recurrence`,
  `Papers.arxiv_2401_12718.cubelessLevel`, `Papers.arxiv_2401_12718.countCubelessGeTheta`,
  `Papers.arxiv_2401_12718.countCubelessGeTheta_recurrence`,
  `Papers.arxiv_2401_12718.countCubelessGeTheta_recurrence_nil`

## Source correspondence

* Mikhail Kornev, *"$n$-valued Coset Groups and Dynamics"* (`arXiv:2401.12718v1`),
  Section 3: Lemma 1 (`nval_eng.tex`, L461--467), Lemma 2 (`\label{lemma4}`,
  L469--475), and Proposition 6 (`\label{observation}`, L479--485).

## Formalization Notes

None in Section 3; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_12718

/-! ### Lexicographic ordering of levels of $\Gamma$ -/

private theorem append_lt_append_of_length_eq :
    ∀ {v₁ v₂ : List Bool} (s₁ s₂ : List Bool),
      v₁.length = v₂.length → v₁ < v₂ → v₁ ++ s₁ < v₂ ++ s₂
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _, [], _, _, _, hlt => by cases hlt
  | a :: t₁, b :: t₂, s₁, s₂, hlen, hlt => by
    cases hlt with
    | rel hab => exact List.Lex.rel hab
    | cons ht =>
      exact List.Lex.cons (append_lt_append_of_length_eq s₁ s₂ (Nat.succ.inj hlen) ht)

/-- Child-order monotonicity: if `v₁` and `v₂` have equal length and `v₁ < v₂` in standard
lexicographic order, then every child of `v₁` is strictly less than every child of `v₂`. -/
theorem gammaChildren_lt_of_lt {v₁ v₂ u₁ u₂ : List Bool} (hlen : v₁.length = v₂.length)
    (hlt : v₁ < v₂) (hu₁ : u₁ ∈ gammaChildren v₁) (hu₂ : u₂ ∈ gammaChildren v₂) :
    u₁ < u₂ := by
  obtain ⟨b₁, rfl⟩ := exists_append_singleton_of_mem_gammaChildren hu₁
  obtain ⟨b₂, rfl⟩ := exists_append_singleton_of_mem_gammaChildren hu₂
  exact append_lt_append_of_length_eq [b₁] [b₂] hlen hlt

/-- For every vertex `v`, the children `gammaChildren v` are ordered in strictly increasing
lexicographic order. -/
theorem gammaChildren_pairwise_lt (v : List Bool) : (gammaChildren v).Pairwise (· < ·) := by
  have hpair : (v ++ [false] : List Bool) < v ++ [true] :=
    List.Lex.append_left (· < ·) (List.Lex.rel Bool.false_lt_true) v
  rw [gammaChildren_def]
  rcases v.reverse with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp
  · simp [hpair]
  · by_cases hxy : x == y <;> simp [hxy, hpair]

private theorem pairwise_flatMap_gammaChildren :
    ∀ (L : List (List Bool)) (n : ℕ),
      (∀ v ∈ L, v.length = n) →
      L.Pairwise (· < ·) →
      (L.flatMap gammaChildren).Pairwise (· < ·)
  | [], _, _, _ => by simp
  | v :: vs, n, hlen, hp => by
    rw [List.pairwise_cons] at hp
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨gammaChildren_pairwise_lt v,
      pairwise_flatMap_gammaChildren vs n (fun u hu ↦ hlen u (List.mem_cons_of_mem _ hu)) hp.2,
      ?_⟩
    intro u₁ hu₁ u₂ hu₂
    rw [List.mem_flatMap] at hu₂
    rcases hu₂ with ⟨v₂, hv₂, hu₂⟩
    have hlen_eq : v.length = v₂.length := by
      rw [hlen v List.mem_cons_self, hlen v₂ (List.mem_cons_of_mem _ hv₂)]
    exact gammaChildren_lt_of_lt hlen_eq (hp.1 v₂ hv₂) hu₁ hu₂

/-- Every depth `d` of any subtree $\Gamma_v$ is ordered in strictly increasing lexicographic
order. -/
theorem subtreeLevel_pairwise_lt (v : List Bool) (d : ℕ) :
    (subtreeLevel v d).Pairwise (· < ·) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [subtreeLevel_succ]
    exact pairwise_flatMap_gammaChildren (subtreeLevel v d) (v.length + d)
      (fun u hu ↦ (length_and_prefix_of_mem_subtreeLevel hu).1) ih

/-- At level `k` of the tree $\Gamma$, all cubeless words of length `k` starting with `false` ($a$)
(or `[]` at `k = 0`) appear from top to bottom in strictly increasing lexicographic order. -/
theorem gammaLevel_pairwise_lt (k : ℕ) : (gammaLevel k).Pairwise (· < ·) := by
  rw [gammaLevel_eq_subtreeLevel_nil]
  exact subtreeLevel_pairwise_lt [] k

/-! ### Fibonacci level counts of subtrees $\Gamma_v$ -/

private theorem subtreeLevel_one_add (v : List Bool) (d : ℕ) :
    subtreeLevel v (d + 1) = (gammaChildren v).flatMap fun u ↦ subtreeLevel u d := by
  rw [Nat.add_comm d 1, subtreeLevel_add v 1 d, subtreeLevel_succ, subtreeLevel_zero,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem length_subtreeLevel_single_and_double :
    ∀ d : ℕ,
      (∀ v : List Bool, endsSingle v = true → (subtreeLevel v d).length = Nat.fib (d + 2)) ∧
      (∀ v : List Bool, endsDouble v = true → (subtreeLevel v d).length = Nat.fib (d + 1))
  | 0 => ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  | d + 1 => by
    obtain ⟨ih1, ih2⟩ := length_subtreeLevel_single_and_double d
    have hfib : Nat.fib (d + 3) = Nat.fib (d + 1) + Nat.fib (d + 2) := Nat.fib_add_two
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [endsSingle_iff] at hv
      rcases hv with ⟨hvne, hvd⟩
      have hch : gammaChildren v = [v ++ [false], v ++ [true]] := by
        rw [gammaChildren_def]
        rcases hrev : v.reverse with _ | ⟨x, _ | ⟨y, rest⟩⟩
        · exact absurd (List.reverse_eq_nil_iff.1 hrev) hvne
        · rfl
        · rw [endsDouble_def, hrev] at hvd
          simp [hvd]
      obtain ⟨x, rev_rest, hrev⟩ := List.exists_cons_of_ne_nil (mt List.reverse_eq_nil_iff.1 hvne)
      have hend_d : ∀ b : Bool, endsDouble (v ++ [b]) = (b == x) := by
        intro b
        have hrb : (v ++ [b]).reverse = b :: x :: rev_rest := by simp [hrev]
        rw [endsDouble_def, hrb]
      have hend_s : ∀ b : Bool, endsSingle (v ++ [b]) = !(b == x) := by
        intro b
        rw [endsSingle_def, hend_d]
        simp
      rw [subtreeLevel_one_add, hch]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
      change (subtreeLevel (v ++ [false]) d).length + (subtreeLevel (v ++ [true]) d).length =
        Nat.fib (d + 3)
      cases x
      · rw [ih2 _ (by simpa using hend_d false), ih1 _ (by simpa using hend_s true), hfib]
      · rw [ih1 _ (by simpa using hend_s false), ih2 _ (by simpa using hend_d true), hfib,
          Nat.add_comm]
    · rw [endsDouble_def] at hv
      rcases hrev : v.reverse with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · simp [hrev] at hv
      · simp [hrev] at hv
      · simp only [hrev] at hv
        have hch : gammaChildren v = [v ++ [!x]] := by simp [gammaChildren_def, hrev, hv]
        have hrb : (v ++ [!x]).reverse = (!x) :: x :: y :: rest := by simp [hrev]
        have hs : endsSingle (v ++ [!x]) = true := by
          rw [endsSingle_def, endsDouble_def, hrb]
          cases x <;> simp
        rw [subtreeLevel_one_add, hch, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ih1 (v ++ [!x]) hs

/-- If a vertex `v` ends with the first power of a letter, the vertex counts across levels of the
subtree $\Gamma_v$ form the Fibonacci sequence starting at $F_2 = 1$: `Nat.fib (d + 2)`. -/
theorem length_subtreeLevel_of_endsSingle {v : List Bool} (hv : endsSingle v = true) (d : ℕ) :
    (subtreeLevel v d).length = Nat.fib (d + 2) :=
  (length_subtreeLevel_single_and_double d).1 v hv

/-- If a vertex `v` ends with the square of a letter, the vertex counts across levels of the
subtree $\Gamma_v$ form the Fibonacci sequence starting at $F_1 = 1$: `Nat.fib (d + 1)`. -/
theorem length_subtreeLevel_of_endsDouble {v : List Bool} (hv : endsDouble v = true) (d : ℕ) :
    (subtreeLevel v d).length = Nat.fib (d + 1) :=
  (length_subtreeLevel_single_and_double d).2 v hv

/-- The root subtree $\Gamma_\Lambda$ has `Nat.fib (d + 1)` vertices at depth `d`. -/
theorem length_subtreeLevel_nil (d : ℕ) : (subtreeLevel [] d).length = Nat.fib (d + 1) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [subtreeLevel_one_add, gammaChildren_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact length_subtreeLevel_of_endsSingle (endsSingle_singleton false) d

/-- Level `k` of the oriented tree $\Gamma$ has `Nat.fib (k + 1)` ($F_{k+1}$) vertices. -/
theorem length_gammaLevel (k : ℕ) : (gammaLevel k).length = Nat.fib (k + 1) := by
  rw [gammaLevel_eq_subtreeLevel_nil, length_subtreeLevel_nil]

/-- Unified Fibonacci recurrence for every subtree $\Gamma_v$: for every binary word `v` and depth
`d`, the level sizes satisfy `|L_{d+2}(\Gamma_v)| = |L_{d+1}(\Gamma_v)| + |L_d(\Gamma_v)|`. -/
theorem length_subtreeLevel_add_two (v : List Bool) (d : ℕ) :
    (subtreeLevel v (d + 2)).length =
      (subtreeLevel v (d + 1)).length + (subtreeLevel v d).length := by
  by_cases hvnil : v = []
  · subst hvnil
    simp only [length_subtreeLevel_nil]
    change Nat.fib (d + 3) = Nat.fib (d + 2) + Nat.fib (d + 1)
    rw [Nat.fib_add_two, Nat.add_comm]
  · by_cases hvd : endsDouble v = true
    · simp only [length_subtreeLevel_of_endsDouble hvd]
      change Nat.fib (d + 3) = Nat.fib (d + 2) + Nat.fib (d + 1)
      rw [Nat.fib_add_two, Nat.add_comm]
    · have hvs : endsSingle v = true :=
        endsSingle_iff.2 ⟨hvnil, Bool.eq_false_iff.2 hvd⟩
      simp only [length_subtreeLevel_of_endsSingle hvs]
      change Nat.fib (d + 4) = Nat.fib (d + 3) + Nat.fib (d + 2)
      rw [Nat.fib_add_two, Nat.add_comm]

/-! ### Fibonacci recurrence for lexicographic tail counts above $\Theta_k = \Psi(aab)_k$ -/

/-- Length-`k` prefix of the periodic cubeless word $(aab)^\infty = aabaabaab\dots$ over `Bool`
(`false, false, true, ...`). -/
def periodicAAB (k : ℕ) : List Bool :=
  List.ofFn fun i : Fin k ↦ (i.val % 3 == 2)

/-- Unfolding formula for `periodicAAB`. -/
theorem periodicAAB_def (k : ℕ) :
    periodicAAB k = List.ofFn fun i : Fin k ↦ (i.val % 3 == 2) := by
  rfl

/-- `periodicAAB 0` is the empty word. -/
@[simp]
theorem periodicAAB_zero : periodicAAB 0 = [] := by
  rfl

/-- `periodicAAB k` has length `k`. -/
@[simp]
theorem length_periodicAAB (k : ℕ) : (periodicAAB k).length = k := by
  simp [periodicAAB_def]

/-- Extending `periodicAAB` from `k` to `k + 1` appends `(k % 3 == 2)`. -/
theorem periodicAAB_succ (k : ℕ) :
    periodicAAB (k + 1) = periodicAAB k ++ [k % 3 == 2] := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    by_cases hj : j < k
    · rw [List.getElem_append_left (by simpa using hj)]
      simp only [periodicAAB_def, List.getElem_ofFn]
    · have hjk : j = k := by simp at hj1; omega
      subst hjk
      rw [List.getElem_append_right (by simp)]
      simp only [periodicAAB_def, List.getElem_ofFn, List.getElem_singleton]

/-- Prefix word $\Theta_k(\Psi) = \Psi \cdot (aab)_k$ of the infinite word $\Psi aabaabaab\dots$. -/
def thetaWord (ψ : List Bool) (k : ℕ) : List Bool :=
  ψ ++ periodicAAB k

/-- Unfolding formula for `thetaWord`. -/
theorem thetaWord_def (ψ : List Bool) (k : ℕ) :
    thetaWord ψ k = ψ ++ periodicAAB k := by
  rfl

/-- `thetaWord ψ 0` is `ψ`. -/
@[simp]
theorem thetaWord_zero (ψ : List Bool) : thetaWord ψ 0 = ψ := by
  simp [thetaWord_def]

/-- Stepping `thetaWord ψ` from `k` to `k + 1` appends `(k % 3 == 2)`. -/
theorem thetaWord_succ (ψ : List Bool) (k : ℕ) :
    thetaWord ψ (k + 1) = thetaWord ψ k ++ [k % 3 == 2] := by
  rw [thetaWord_def, thetaWord_def, periodicAAB_succ, List.append_assoc]

/-- `thetaWord ψ k` has length `ψ.length + k`. -/
@[simp]
theorem length_thetaWord (ψ : List Bool) (k : ℕ) : (thetaWord ψ k).length = ψ.length + k := by
  simp [thetaWord_def]

/-- Number $Q_k(\Psi)$ of cubeless words in `gammaLevel (ψ.length + k)` that are not smaller than
`thetaWord ψ k` in the standard lexicographic order. -/
def countGeTheta (ψ : List Bool) (k : ℕ) : ℕ :=
  ((gammaLevel (ψ.length + k)).filter (fun w ↦ decide (thetaWord ψ k ≤ w))).length

/-- Unfolding formula for `countGeTheta`. -/
theorem countGeTheta_def (ψ : List Bool) (k : ℕ) :
    countGeTheta ψ k =
      ((gammaLevel (ψ.length + k)).filter (fun w ↦ decide (thetaWord ψ k ≤ w))).length := by
  rfl

private theorem reverse_cons_true_of_getLast_ne_false {ψ : List Bool} (hψne : ψ ≠ [])
    (hlast : ψ.getLast? ≠ some false) : ∃ rest : List Bool, ψ.reverse = true :: rest := by
  obtain ⟨x, rest, hrev⟩ := List.exists_cons_of_ne_nil (mt List.reverse_eq_nil_iff.1 hψne)
  have hget : ψ.getLast? = some x := by
    rw [← List.head?_reverse, hrev]
    rfl
  rw [hget] at hlast
  cases x
  · exact absurd rfl hlast
  · exact ⟨rest, hrev⟩

/-- When `ψ` is cubeless and its last letter is not `false` ($a$), every word `thetaWord ψ k` is
cubeless. -/
theorem isCubeless_thetaWord {ψ : List Bool} (hψ : IsCubeless ψ)
    (hlast : ψ.getLast? ≠ some false) (k : ℕ) : IsCubeless (thetaWord ψ k) := by
  induction k with
  | zero => simpa using hψ
  | succ m ih =>
    rw [← isCubeless_reverse_iff, thetaWord_succ]
    have hrb : (thetaWord ψ m ++ [m % 3 == 2]).reverse =
        (m % 3 == 2) :: (thetaWord ψ m).reverse := by simp
    rw [hrb]
    have ih_rev : IsCubeless (thetaWord ψ m).reverse := isCubeless_reverse_iff.2 ih
    rcases m with _ | _ | n
    · by_cases hψne : ψ = []
      · subst hψne; simp
      · obtain ⟨rest, hrev⟩ := reverse_cons_true_of_getLast_ne_false hψne hlast
        have hrev0 : (thetaWord ψ 0).reverse = true :: rest := by simpa using hrev
        rw [hrev0] at ih_rev ⊢
        cases rest with
        | nil => exact isCubeless_pair _ _
        | cons c r => rw [isCubeless_cons_cons_cons]; exact ⟨by simp, ih_rev⟩
    · by_cases hψne : ψ = []
      · subst hψne; simp [thetaWord_succ]
      · obtain ⟨rest, hrev⟩ := reverse_cons_true_of_getLast_ne_false hψne hlast
        have hrev1 : (thetaWord ψ 1).reverse = false :: true :: rest := by
          simp [thetaWord_succ, hrev]
        rw [hrev1] at ih_rev ⊢
        rw [isCubeless_cons_cons_cons]
        exact ⟨by simp, ih_rev⟩
    · have hrev2 : (thetaWord ψ (n + 2)).reverse =
          ((n + 1) % 3 == 2) :: (n % 3 == 2) :: (thetaWord ψ n).reverse := by
        simp [thetaWord_succ]
      rw [hrev2] at ih_rev ⊢
      rw [isCubeless_cons_cons_cons]
      refine ⟨?_, ih_rev⟩
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with hm | hm | hm <;> simp [Nat.add_mod, hm]

/-- When `ψ` belongs to $\Gamma$ and its last letter is not `false` ($a$), every word
`thetaWord ψ k` belongs to $\Gamma$. -/
theorem isGammaWord_thetaWord {ψ : List Bool} (hψ : IsGammaWord ψ)
    (hlast : ψ.getLast? ≠ some false) (k : ℕ) : IsGammaWord (thetaWord ψ k) := by
  rw [isGammaWord_iff] at hψ ⊢
  refine ⟨isCubeless_thetaWord hψ.1 hlast k, ?_⟩
  by_cases hψnil : ψ = []
  · subst hψnil
    cases k with
    | zero => exact Or.inl (by simp)
    | succ k =>
      right
      simp [thetaWord_def, periodicAAB_def, List.ofFn_succ]
  · right
    rcases hψ_eq : ψ with _ | ⟨c, t⟩
    · exact absurd hψ_eq hψnil
    · have hc : c = false := by simpa [hψ_eq] using hψ.2.resolve_left hψnil
      simp [thetaWord_def, hc]

private theorem mem_gammaChildren_append_of_ne_nil {v : List Bool} (hvne : v ≠ [])
    (hv : IsCubeless v) (b : Bool) :
    v ++ [b] ∈ gammaChildren v ↔ IsCubeless (v ++ [b]) := by
  rcases hrev : v.reverse with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact absurd (List.reverse_eq_nil_iff.1 hrev) hvne
  · have hcube : IsCubeless (v ++ [b]) := by
      rw [← isCubeless_reverse_iff]
      have hrb : (v ++ [b]).reverse = [b, x] := by simp [hrev]
      rw [hrb]; exact isCubeless_pair b x
    rw [gammaChildren_def, hrev]
    cases b <;> simp [hcube]
  · have hrev_cube : IsCubeless (x :: y :: rest) := by
      rw [← hrev, isCubeless_reverse_iff]; exact hv
    have hrb : (v ++ [b]).reverse = b :: x :: y :: rest := by simp [hrev]
    have hcube_iff : IsCubeless (v ++ [b]) ↔ ¬ (b = x ∧ x = y) := by
      rw [← isCubeless_reverse_iff, hrb, isCubeless_cons_cons_cons]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hrev_cube⟩⟩
    rw [gammaChildren_def, hrev, hcube_iff]
    by_cases hxy : x = y
    · subst hxy; cases b <;> cases x <;> simp
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      cases b <;> simp [hbeq, hxy]

/-- Along the path $\Psi(aab)^\infty$, `thetaWord ψ (k + 1)` is a child of `thetaWord ψ k` for
every cubeless word `ψ` whose last letter is not `false` ($a$). -/
theorem thetaWord_succ_mem_gammaChildren {ψ : List Bool} (hψ : IsCubeless ψ)
    (hlast : ψ.getLast? ≠ some false) (k : ℕ) :
    thetaWord ψ (k + 1) ∈ gammaChildren (thetaWord ψ k) := by
  by_cases hne : thetaWord ψ k = []
  · have hlen0 := length_thetaWord ψ k
    rw [hne, List.length_nil] at hlen0
    have hk0 : k = 0 := by omega
    have hψ0 : ψ = [] := List.length_eq_zero_iff.1 (by omega)
    subst hk0; subst hψ0; simp [thetaWord_succ]
  · rw [thetaWord_succ, mem_gammaChildren_append_of_ne_nil hne (isCubeless_thetaWord hψ hlast k),
      ← thetaWord_succ]
    exact isCubeless_thetaWord hψ hlast (k + 1)

/-- `thetaWord ψ (k + 1)` is the lexicographically smallest child in
`gammaChildren (thetaWord ψ k)`. -/
theorem thetaWord_succ_le_of_mem_gammaChildren (ψ : List Bool) (k : ℕ) {u : List Bool}
    (hu : u ∈ gammaChildren (thetaWord ψ k)) : thetaWord ψ (k + 1) ≤ u := by
  rw [thetaWord_succ]
  by_cases hk2 : (k % 3 == 2) = true
  · have hmod : k % 3 = 2 := of_decide_eq_true (by simpa using hk2)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    have hm0 : m % 3 = 0 := by omega
    have hb0 : (m % 3 == 2) = false := by simp [hm0]
    have hb1 : ((m + 1) % 3 == 2) = false := by
      have : (m + 1) % 3 = 1 := by omega
      simp [this]
    have hrev : (thetaWord ψ (m + 2)).reverse = false :: false :: (thetaWord ψ m).reverse := by
      simp [thetaWord_succ, hb0, hb1]
    rw [gammaChildren_def, hrev] at hu
    simp only [BEq.rfl, ↓reduceIte, List.mem_singleton] at hu
    rw [hk2, hu]
    exact le_rfl
  · have hk_false : (k % 3 == 2) = false := Bool.eq_false_iff.2 hk2
    rw [hk_false]
    obtain ⟨b, rfl⟩ := exists_append_singleton_of_mem_gammaChildren hu
    cases b with
    | false => exact le_rfl
    | true =>
      exact le_of_lt
        (List.Lex.append_left (· < ·) (List.Lex.rel Bool.false_lt_true) (thetaWord ψ k))

/-- When `ψ` is cubeless and does not end with `false` ($a$), `thetaWord ψ k` lies at depth `k` of
the subtree $\Gamma_\psi$. -/
theorem thetaWord_mem_subtreeLevel {ψ : List Bool} (hψ : IsCubeless ψ)
    (hlast : ψ.getLast? ≠ some false) (k : ℕ) : thetaWord ψ k ∈ subtreeLevel ψ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [subtreeLevel_succ, List.mem_flatMap]
    exact ⟨thetaWord ψ k, ih, thetaWord_succ_mem_gammaChildren hψ hlast k⟩

/-- Every vertex `w` at depth `k` of $\Gamma_\psi$ satisfies `thetaWord ψ k ≤ w` in lexicographic
order whenever `ψ` is cubeless and does not end with `false` ($a$). -/
theorem thetaWord_le_of_mem_subtreeLevel {ψ : List Bool} (hψ : IsCubeless ψ)
    (hlast : ψ.getLast? ≠ some false) (k : ℕ) {w : List Bool} (hw : w ∈ subtreeLevel ψ k) :
    thetaWord ψ k ≤ w := by
  induction k generalizing w with
  | zero =>
    simp only [subtreeLevel_zero, List.mem_singleton, thetaWord_zero] at hw ⊢
    rw [hw]
  | succ k ih =>
    rw [subtreeLevel_succ, List.mem_flatMap] at hw
    rcases hw with ⟨v, hv, hw⟩
    rcases lt_or_eq_of_le (ih hv) with hlt | rfl
    · have hlen : (thetaWord ψ k).length = v.length := by
        rw [length_thetaWord, (length_and_prefix_of_mem_subtreeLevel hv).1]
      exact le_of_lt
        (gammaChildren_lt_of_lt hlen hlt (thetaWord_succ_mem_gammaChildren hψ hlast k) hw)
    · exact thetaWord_succ_le_of_mem_gammaChildren ψ k hw

private theorem filter_flatMap_const {α β : Type*} (L : List α) (f : α → List β)
    (p : α → Bool) (q : β → Bool) (h : ∀ a ∈ L, ∀ b ∈ f a, q b = p a) :
    (L.flatMap f).filter q = (L.filter p).flatMap f := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.filter_append, List.filter_cons,
      ih (fun x hx b hb ↦ h x (List.mem_cons_of_mem _ hx) b hb)]
    by_cases hp : p a = true
    · have h_all : (f a).filter q = f a :=
        List.filter_eq_self.2 fun b hb ↦ by rw [h a List.mem_cons_self b hb, hp]
      simp [hp, h_all]
    · have h_nil : (f a).filter q = [] :=
        List.filter_eq_nil_iff.2 fun b hb ↦ by rw [h a List.mem_cons_self b hb]; exact hp
      simp [hp, h_nil]

/-- Subtree-sum decomposition of $Q_k(\Psi)$ in $\Gamma$: for any cubeless word `ψ` not ending
with `false` ($a$), the number of vertices in `gammaLevel (ψ.length + k)` not smaller than
`thetaWord ψ k` equals the sum of depth-`k` subtree sizes over all vertices `v` in
`gammaLevel ψ.length` satisfying `ψ ≤ v`. -/
theorem countGeTheta_eq_sum_subtreeLevel {ψ : List Bool} (hψ : IsCubeless ψ)
    (hlast : ψ.getLast? ≠ some false) (k : ℕ) :
    countGeTheta ψ k =
      (((gammaLevel ψ.length).filter (fun v ↦ decide (ψ ≤ v))).map
        (fun v ↦ (subtreeLevel v k).length)).sum := by
  rw [countGeTheta_def, gammaLevel_add]
  have hconst : ∀ v ∈ gammaLevel ψ.length, ∀ w ∈ subtreeLevel v k,
      decide (thetaWord ψ k ≤ w) = decide (ψ ≤ v) := by
    intro v hv w hw
    have hvlen : v.length = ψ.length := (mem_gammaLevel_iff.1 hv).2
    obtain ⟨s, rfl⟩ := (length_and_prefix_of_mem_subtreeLevel hw).2
    rcases lt_trichotomy ψ v with hlt | rfl | hgt
    · have hlt' : thetaWord ψ k < v ++ s :=
        append_lt_append_of_length_eq (periodicAAB k) s hvlen.symm hlt
      simp [le_of_lt hlt, le_of_lt hlt']
    · simp [thetaWord_le_of_mem_subtreeLevel hψ hlast k hw]
    · have hgt' : v ++ s < thetaWord ψ k :=
        append_lt_append_of_length_eq s (periodicAAB k) hvlen hgt
      simp [not_le_of_gt hgt, not_le_of_gt hgt']
  rw [filter_flatMap_const _ _ _ _ hconst, List.length_flatMap]

/-- Fibonacci recurrence for lexicographic tail counts in $\Gamma$: for any cubeless word `ψ`
whose last letter is different from `false` ($a$), the counts $Q_k = \mathrm{countGeTheta}(\psi, k)$
satisfy $Q_{k+2} = Q_{k+1} + Q_k$. -/
theorem countGeTheta_recurrence {ψ : List Bool} (hψ : IsCubeless ψ)
    (hlast : ψ.getLast? ≠ some false) (k : ℕ) :
    countGeTheta ψ (k + 2) = countGeTheta ψ (k + 1) + countGeTheta ψ k := by
  rw [countGeTheta_eq_sum_subtreeLevel hψ hlast (k + 2),
    countGeTheta_eq_sum_subtreeLevel hψ hlast (k + 1),
    countGeTheta_eq_sum_subtreeLevel hψ hlast k]
  set S := (gammaLevel ψ.length).filter (fun v ↦ decide (ψ ≤ v))
  clear_value S
  induction S with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, length_subtreeLevel_add_two v k, ih]
    omega

/-- Ordered list of all cubeless binary words of length `k` across `{false, true}`. -/
def cubelessLevel : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => subtreeLevel [false] k ++ subtreeLevel [true] k

/-- Level `0` of `cubelessLevel` is `[[]]`. -/
@[simp]
theorem cubelessLevel_zero : cubelessLevel 0 = [[]] := by
  rfl

/-- Level `k + 1` of `cubelessLevel` concatenates the `[false]` and `[true]` subtrees at
depth `k`. -/
@[simp]
theorem cubelessLevel_succ (k : ℕ) :
    cubelessLevel (k + 1) = subtreeLevel [false] k ++ subtreeLevel [true] k := by
  rfl

private theorem mem_subtreeLevel_of_ne_nil {v : List Bool} (hvne : v ≠ []) (hv : IsCubeless v) :
    ∀ {d : ℕ} {w : List Bool},
      w ∈ subtreeLevel v d ↔ IsCubeless w ∧ w.length = v.length + d ∧ v <+: w
  | 0, w => by
    simp only [subtreeLevel_zero, List.mem_singleton, Nat.add_zero]
    refine ⟨fun h ↦ ⟨h ▸ hv, by simp [h], h ▸ List.prefix_refl v⟩, ?_⟩
    rintro ⟨_, hlen, u, rfl⟩
    have hlen' : v.length + u.length = v.length := by simpa using hlen
    have hu0 : u = [] := List.length_eq_zero_iff.1 (by omega)
    subst hu0; simp
  | d + 1, w => by
    rw [subtreeLevel_succ, List.mem_flatMap]
    constructor
    · rintro ⟨u, hu, hw⟩
      obtain ⟨huc, hulen, hupref⟩ := (mem_subtreeLevel_of_ne_nil hvne hv).1 hu
      have hune : u ≠ [] := fun h0 ↦ hvne (by simpa [h0] using hupref)
      obtain ⟨b, rfl⟩ := exists_append_singleton_of_mem_gammaChildren hw
      exact ⟨(mem_gammaChildren_append_of_ne_nil hune huc b).1 hw,
        by simp [hulen, Nat.add_assoc], hupref.trans ⟨[b], rfl⟩⟩
    · rintro ⟨hwc, hwlen, hpref⟩
      have hwne : w ≠ [] := fun h0 ↦ by simp [h0] at hwlen
      obtain ⟨b, rev_u, hrev⟩ := List.exists_cons_of_ne_nil (mt List.reverse_eq_nil_iff.1 hwne)
      let u : List Bool := rev_u.reverse
      have hw_eq : w = u ++ [b] := by
        simpa [u, List.reverse_append] using congrArg List.reverse hrev
      rw [hw_eq] at hwlen hwc hpref ⊢
      have hulen : u.length = v.length + d := by simp at hwlen; omega
      have huc : IsCubeless u := hwc.of_prefix ⟨[b], rfl⟩
      have hv_pos : 0 < v.length := List.length_pos_iff.2 hvne
      have hupref : v <+: u := by
        rcases hpref with ⟨t, ht⟩
        cases t using List.reverseRecOn with
        | nil =>
          rw [List.append_nil] at ht
          have hlen_bad : v.length = v.length + d + 1 := by
            simpa [ht, Nat.add_assoc] using hwlen.symm
          omega
        | append_singleton t' c =>
          rw [← List.append_assoc] at ht
          exact ⟨t', List.append_inj_left' ht rfl⟩
      have hune : u ≠ [] := fun h0 ↦ by simp [h0] at hulen; omega
      exact ⟨u, (mem_subtreeLevel_of_ne_nil hvne hv).2 ⟨huc, hulen, hupref⟩,
        (mem_gammaChildren_append_of_ne_nil hune huc b).2 hwc⟩

/-- `cubelessLevel k` contains precisely the cubeless binary words of length `k`. -/
theorem mem_cubelessLevel_iff {k : ℕ} {w : List Bool} :
    w ∈ cubelessLevel k ↔ IsCubeless w ∧ w.length = k := by
  cases k with
  | zero =>
    simp only [cubelessLevel_zero, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h ▸ isCubeless_nil, h⟩, fun h ↦ h.2⟩
  | succ k =>
    simp only [cubelessLevel_succ, List.mem_append,
      mem_subtreeLevel_of_ne_nil (by simp) (isCubeless_singleton false),
      mem_subtreeLevel_of_ne_nil (by simp) (isCubeless_singleton true),
      List.length_singleton]
    constructor
    · rintro (⟨hc, hlen, _⟩ | ⟨hc, hlen, _⟩) <;> exact ⟨hc, by omega⟩
    · rintro ⟨hc, hlen⟩
      rcases w with _ | ⟨b, t⟩
      · simp at hlen
      · cases b
        · exact Or.inl ⟨hc, by omega, ⟨t, rfl⟩⟩
        · exact Or.inr ⟨hc, by omega, ⟨t, rfl⟩⟩

/-- `cubelessLevel k` has no duplicate words. -/
theorem nodup_cubelessLevel (k : ℕ) : (cubelessLevel k).Nodup := by
  cases k with
  | zero => simp
  | succ k =>
    have hp : (cubelessLevel (k + 1)).Pairwise (· < ·) := by
      simp only [cubelessLevel_succ, List.pairwise_append]
      refine ⟨subtreeLevel_pairwise_lt [false] k, subtreeLevel_pairwise_lt [true] k, ?_⟩
      intro u₁ hu₁ u₂ hu₂
      obtain ⟨_, rfl⟩ := (length_and_prefix_of_mem_subtreeLevel hu₁).2
      obtain ⟨_, rfl⟩ := (length_and_prefix_of_mem_subtreeLevel hu₂).2
      exact List.Lex.rel Bool.false_lt_true
    rw [List.nodup_iff_pairwise_ne]
    exact List.Pairwise.imp (fun {a b} (hlt : a < b) (heq : a = b) ↦ lt_irrefl a (heq ▸ hlt)) hp

/-- Number $Q_k(\Psi)$ of all cubeless binary words of length `ψ.length + k` (over `{false, true}`)
that are not smaller than `thetaWord ψ k` in the standard lexicographic order. -/
def countCubelessGeTheta (ψ : List Bool) (k : ℕ) : ℕ :=
  ((cubelessLevel (ψ.length + k)).filter (fun w ↦ decide (thetaWord ψ k ≤ w))).length

/-- Unfolding formula for `countCubelessGeTheta`. -/
theorem countCubelessGeTheta_def (ψ : List Bool) (k : ℕ) :
    countCubelessGeTheta ψ k =
      ((cubelessLevel (ψ.length + k)).filter (fun w ↦ decide (thetaWord ψ k ≤ w))).length := by
  rfl

/-- For any nonempty length `m` (`1 ≤ m`), `cubelessLevel (m + d)` decomposes into depth-`d`
subtrees over `cubelessLevel m`. -/
theorem cubelessLevel_add {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    cubelessLevel (m + d) = (cubelessLevel m).flatMap fun u ↦ subtreeLevel u d := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have hlen : n + 1 + d = (n + d) + 1 := by omega
  rw [hlen]
  simp only [cubelessLevel_succ, subtreeLevel_add, List.flatMap_append]

/-- Full-alphabet Fibonacci recurrence of Proposition 6: for any nonempty
cubeless binary word `ψ` whose last letter is not `false` ($a$), the counts
$Q_k = \mathrm{countCubelessGeTheta}(\psi, k)$ satisfy $Q_{k+2} = Q_{k+1} + Q_k$ for all
$k \ge 0$. -/
theorem countCubelessGeTheta_recurrence {ψ : List Bool} (hψ : IsCubeless ψ) (hψne : ψ ≠ [])
    (hlast : ψ.getLast? ≠ some false) (k : ℕ) :
    countCubelessGeTheta ψ (k + 2) =
      countCubelessGeTheta ψ (k + 1) + countCubelessGeTheta ψ k := by
  have hm : 1 ≤ ψ.length := List.length_pos_iff.2 hψne
  have hsum : ∀ d : ℕ, countCubelessGeTheta ψ d =
      (((cubelessLevel ψ.length).filter (fun v ↦ decide (ψ ≤ v))).map
        (fun v ↦ (subtreeLevel v d).length)).sum := by
    intro d
    rw [countCubelessGeTheta_def, cubelessLevel_add hm d]
    have hconst : ∀ v ∈ cubelessLevel ψ.length, ∀ w ∈ subtreeLevel v d,
        decide (thetaWord ψ d ≤ w) = decide (ψ ≤ v) := by
      intro v hv w hw
      have hvlen : v.length = ψ.length := (mem_cubelessLevel_iff.1 hv).2
      obtain ⟨s, rfl⟩ := (length_and_prefix_of_mem_subtreeLevel hw).2
      rcases lt_trichotomy ψ v with hlt | rfl | hgt
      · have hlt' : thetaWord ψ d < v ++ s :=
          append_lt_append_of_length_eq (periodicAAB d) s hvlen.symm hlt
        simp [le_of_lt hlt, le_of_lt hlt']
      · simp [thetaWord_le_of_mem_subtreeLevel hψ hlast d hw]
      · have hgt' : v ++ s < thetaWord ψ d :=
          append_lt_append_of_length_eq s (periodicAAB d) hvlen hgt
        simp [not_le_of_gt hgt, not_le_of_gt hgt']
    rw [filter_flatMap_const _ _ _ _ hconst, List.length_flatMap]
  rw [hsum (k + 2), hsum (k + 1), hsum k]
  clear hsum
  set S := (cubelessLevel ψ.length).filter (fun v ↦ decide (ψ ≤ v))
  clear_value S
  induction S with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, length_subtreeLevel_add_two v k, ih]
    omega

/-- At the empty word $\Psi = \Lambda$, `countCubelessGeTheta []` satisfies the Fibonacci
recurrence for all $k \ge 1$. -/
theorem countCubelessGeTheta_recurrence_nil {k : ℕ} (hk : 1 ≤ k) :
    countCubelessGeTheta [] (k + 2) =
      countCubelessGeTheta [] (k + 1) + countCubelessGeTheta [] k := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hnil_eq : ∀ d : ℕ, countCubelessGeTheta [] (d + 1) =
      countGeTheta [] (d + 1) + Nat.fib (d + 2) := by
    intro d
    have hfilt2 : (subtreeLevel [true] d).filter (fun w ↦ decide (thetaWord [] (d + 1) ≤ w)) =
        subtreeLevel [true] d := by
      refine List.filter_eq_self.2 fun w hw ↦ ?_
      obtain ⟨s, rfl⟩ := (length_and_prefix_of_mem_subtreeLevel hw).2
      have hth : thetaWord [] (d + 1) =
          [false] ++ List.ofFn (fun i : Fin d ↦ ((i.val + 1) % 3 == 2)) := by
        simp [thetaWord_def, periodicAAB_def, List.ofFn_succ]
      rw [hth, decide_eq_true_eq]
      exact le_of_lt (List.Lex.rel Bool.false_lt_true)
    rw [countCubelessGeTheta_def, countGeTheta_def]
    simp only [List.length_nil, Nat.zero_add, cubelessLevel_succ, List.filter_append,
      List.length_append, hfilt2, length_subtreeLevel_of_endsSingle (endsSingle_singleton true) d]
    congr 2
    rw [gammaLevel_eq_subtreeLevel_nil, subtreeLevel_one_add, gammaChildren_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hnil_eq (m + 2), hnil_eq (m + 1), hnil_eq m,
    countGeTheta_recurrence isCubeless_nil (by simp) (m + 1)]
  change countGeTheta [] (m + 2) + countGeTheta [] (m + 1) + Nat.fib ((m + 2) + 2) =
    (countGeTheta [] (m + 2) + Nat.fib ((m + 2) + 1)) + (countGeTheta [] (m + 1) + Nat.fib (m + 2))
  rw [Nat.fib_add_two]
  omega

/-- Non-vacuity witness at $\Psi = ab = [\mathrm{false}, \mathrm{true}]$ in $\Gamma$:
$Q_0, Q_1, Q_2, Q_3$ evaluate to $1, 2, 3, 5$. -/
theorem countGeTheta_ab_values :
    IsGammaWord [false, true] ∧
      ([false, true] : List Bool).getLast? ≠ some false ∧
      countGeTheta [false, true] 0 = 1 ∧
      countGeTheta [false, true] 1 = 2 ∧
      countGeTheta [false, true] 2 = 3 ∧
      countGeTheta [false, true] 3 = 5 := by
  have hgw : IsGammaWord [false, true] := by simp
  have hlast : ([false, true] : List Bool).getLast? ≠ some false := by decide
  have hlev : gammaLevel 2 = [[false, false], [false, true]] := by
    simp [gammaLevel_succ, gammaLevel_zero, gammaChildren_nil, gammaChildren_singleton]
  have hfilt : (gammaLevel 2).filter (fun v ↦ decide ([false, true] ≤ v)) = [[false, true]] := by
    rw [hlev]
    decide
  have hends : endsSingle [false, true] = true := by
    simp [endsSingle_def, endsDouble_def]
  have hval : ∀ k : ℕ, countGeTheta [false, true] k = Nat.fib (k + 2) := by
    intro k
    rw [countGeTheta_eq_sum_subtreeLevel (isCubeless_pair false true) hlast k]
    change (((gammaLevel 2).filter (fun v ↦ decide ([false, true] ≤ v))).map
        (fun v ↦ (subtreeLevel v k).length)).sum = Nat.fib (k + 2)
    rw [hfilt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      length_subtreeLevel_of_endsSingle hends k]
  exact ⟨hgw, hlast, by rw [hval]; rfl, by rw [hval]; rfl, by rw [hval]; rfl, by rw [hval]; rfl⟩

/-- Non-vacuity witness at $\Psi = b = [\mathrm{true}]$ (outside $\Gamma$): $\Psi$ is cubeless with
last letter $b \neq a$, and `countCubelessGeTheta [true]` evaluates to $1, 2, 3, 5$ for
$k = 0, 1, 2, 3$. -/
theorem countCubelessGeTheta_b_values :
    IsCubeless [true] ∧
      ¬ IsGammaWord [true] ∧
      ([true] : List Bool).getLast? ≠ some false ∧
      countCubelessGeTheta [true] 0 = 1 ∧
      countCubelessGeTheta [true] 1 = 2 ∧
      countCubelessGeTheta [true] 2 = 3 ∧
      countCubelessGeTheta [true] 3 = 5 := by
  have hc : IsCubeless [true] := isCubeless_singleton true
  have hngw : ¬ IsGammaWord [true] := by simp
  have hlast : ([true] : List Bool).getLast? ≠ some false := by decide
  have h0 : countCubelessGeTheta [true] 0 = 1 := by
    rw [countCubelessGeTheta_def]
    have h1 : cubelessLevel 1 = [[false], [true]] := by simp
    change ((cubelessLevel 1).filter (fun w ↦ decide (thetaWord [true] 0 ≤ w))).length = 1
    rw [h1, thetaWord_zero]
    decide
  have h1 : countCubelessGeTheta [true] 1 = 2 := by
    rw [countCubelessGeTheta_def]
    have h2 : cubelessLevel 2 = [[false, false], [false, true], [true, false], [true, true]] := by
      simp [cubelessLevel_succ, subtreeLevel_succ, subtreeLevel_zero, gammaChildren_singleton]
    have hth : thetaWord [true] 1 = [true, false] := by
      rw [thetaWord_succ, thetaWord_zero]
      rfl
    change ((cubelessLevel 2).filter (fun w ↦ decide (thetaWord [true] 1 ≤ w))).length = 2
    rw [h2, hth]
    decide
  have h2 : countCubelessGeTheta [true] 2 = 3 := by
    rw [countCubelessGeTheta_recurrence hc (by simp) hlast 0, h1, h0]
  have h3 : countCubelessGeTheta [true] 3 = 5 := by
    rw [countCubelessGeTheta_recurrence hc (by simp) hlast 1, h2, h1]
  exact ⟨hc, hngw, hlast, h0, h1, h2, h3⟩

end Papers.arxiv_2401_12718
