module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, Andrew Li,
   Tiffany Zhu, "On the set partitions that require maximum sorts through the $aba-$avoiding
   stack", arXiv:2403.05113, https://arxiv.org/abs/2403.05113. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05113.Preliminaries

/-!
# Xia's Deterministic $aba$-Avoiding Stack-Sorting Machine and Lemma 2.1

This module formalizes Xia's deterministic pattern-avoiding stack-sorting map $\phi_\sigma$ and
its $aba$-avoiding specialization $\phi_{aba}$ (`introduction.tex`, line 68 and Figure 2), together
with **Lemma 2.1** (`lemma_2_1`, `nutsandbolts.tex`, line 4):

* `phiSigma σ p`: Xia's general right-greedy deterministic stack-sorting map avoiding subsequences
  equivalent to `σ`.
* `phiAba p` and `phiAbaIter t p`: the kernel-computable $aba$-avoiding stack-sorting operator
  $\phi_{aba}$ and its $t$-fold iterate $\phi_{aba}^t$, proved equal to `phiSigma [a, b, a] p`
  whenever `a ≠ b`.
* **Lemma 2.1** (`lemma_2_1`, `nutsandbolts.tex`, line 4): block decomposition of $\phi_{aba}(p)$
  along occurrences of its first alphabet $p_1$, proved directly from the stack machine.
-/

@[expose] public section

namespace Papers.arxiv_2403_05113

section PureListHelpers

variable {A : Type*}

/-- Splits a list containing `a` at the leftmost occurrence of `a`. -/
theorem exists_first_split_of_mem {a : A} {u : List A} (ha : a ∈ u) :
    ∃ s₁ tail : List A, a ∉ s₁ ∧ u = s₁ ++ a :: tail := by
  classical
  induction u with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      exact ⟨[], xs, by simp, rfl⟩
    · have ha_xs : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      obtain ⟨s₁, tail, hs₁, rfl⟩ := ih ha_xs
      refine ⟨x :: s₁, tail, ?_, rfl⟩
      rw [List.mem_cons, not_or]
      exact ⟨Ne.symm hxa, hs₁⟩

/-- Factors `a :: rest` into its maximal leading run `List.replicate l₁ a` (`l₁ > 0`) and
remaining suffix `rest₁` (`rest₁.head? ≠ some a`). -/
theorem exists_leading_replicate {a : A} (rest : List A) :
    ∃ l₁ : ℕ, ∃ rest₁ : List A,
      0 < l₁ ∧ rest₁.head? ≠ some a ∧ a :: rest = List.replicate l₁ a ++ rest₁ := by
  classical
  induction rest with
  | nil =>
    exact ⟨1, [], Nat.one_pos, by simp, rfl⟩
  | cons b ys ih =>
    by_cases hab : b = a
    · subst hab
      obtain ⟨l₁, rest₁, _, hhd, heq⟩ := ih
      refine ⟨l₁ + 1, rest₁, by omega, hhd, ?_⟩
      rw [List.replicate_succ, List.cons_append, heq]
    · exact ⟨1, b :: ys, Nat.one_pos, by simp [hab], rfl⟩

end PureListHelpers

section StackMachine

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Right-greedy single-input step of Xia's deterministic `σ`-avoiding stack machine: pops from the
top of `stack` until pushing `x` avoids subsequences equivalent to `σ`, returning
`(popped, new_stack)`. -/
def pushSigma (σ : List A) (x : A) : List A → List A × List A
  | [] =>
    if [x].sublists.any (fun sub ↦ decide (toRGW sub = toRGW σ)) then ([x], []) else ([], [x])
  | top :: rest =>
    if (x :: top :: rest).sublists.any (fun sub ↦ decide (toRGW sub = toRGW σ)) then
      let res := pushSigma σ x rest
      (top :: res.1, res.2)
    else
      ([], x :: top :: rest)

/-- Structural-recursion execution of Xia's deterministic `σ`-avoiding stack machine. -/
def runSigma (σ : List A) : List A → List A → List A
  | [], stack => stack
  | x :: xs, stack =>
    let res := pushSigma σ x stack
    res.1 ++ runSigma σ xs res.2

/-- Xia's deterministic `σ`-avoiding stack-sorting map $\phi_\sigma$ (`introduction.tex`,
line 68). -/
def phiSigma (σ p : List A) : List A :=
  runSigma σ p []

/-- `HasAbaSubseq stk` holds iff `stk` contains a 3-letter subsequence `[u, v, u]` with `u ≠ v`. -/
def HasAbaSubseq (stk : List A) : Prop :=
  ∃ u v : A, u ≠ v ∧ [u, v, u].Sublist stk

/-- Computable test for whether `stk` contains an `aba` subsequence (`[u, v, u]` with `u ≠ v`). -/
def hasAbaBool : List A → Bool
  | [] => false
  | u :: rest => decide (u ∈ rest.dropWhile (· == u)) || hasAbaBool rest

@[simp]
theorem hasAbaBool_nil : hasAbaBool ([] : List A) = false := rfl

@[simp]
theorem hasAbaBool_singleton (a : A) : hasAbaBool [a] = false := by
  simp [hasAbaBool]

private theorem dropWhile_eq_iff_mem_sublist (u : A) (rest : List A) :
    u ∈ rest.dropWhile (· == u) ↔ ∃ v : A, v ≠ u ∧ [v, u].Sublist rest := by
  induction rest with
  | nil =>
    simp
  | cons y ys ih =>
    by_cases hyu : y = u
    · subst hyu
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, ih]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, hvu, hsub⟩
        exact ⟨v, hvu, List.Sublist.cons y hsub⟩
      · rintro ⟨v, hvu, hsub⟩
        cases hsub with
        | cons _ hsub' => exact ⟨v, hvu, hsub'⟩
        | cons_cons _ _ => exact absurd rfl hvu
    · have hbeq : (y == u) = false := beq_false_of_ne hyu
      simp only [List.dropWhile_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      refine ⟨?_, ?_⟩
      · rintro (huy | hu_ys)
        · exact absurd huy.symm hyu
        · refine ⟨y, hyu, List.Sublist.cons_cons y ?_⟩
          simpa using hu_ys
      · rintro ⟨v, hvu, hsub⟩
        right
        cases hsub with
        | cons _ hsub' =>
          exact hsub'.subset (List.mem_cons_of_mem v List.mem_cons_self)
        | cons_cons _ hsub' =>
          simpa using hsub'

theorem hasAbaBool_eq_true_iff (stk : List A) :
    hasAbaBool stk = true ↔ HasAbaSubseq stk := by
  induction stk with
  | nil =>
    simp [HasAbaSubseq]
  | cons x xs ih =>
    simp only [hasAbaBool, Bool.or_eq_true, decide_eq_true_eq, dropWhile_eq_iff_mem_sublist, ih,
      HasAbaSubseq]
    refine ⟨?_, ?_⟩
    · rintro (⟨v, hvx, hsub⟩ | ⟨u, v, huv, hsub⟩)
      · exact ⟨x, v, hvx.symm, List.Sublist.cons_cons x hsub⟩
      · exact ⟨u, v, huv, List.Sublist.cons x hsub⟩
    · rintro ⟨u, v, huv, hsub⟩
      cases hsub with
      | cons _ hsub' =>
        exact Or.inr ⟨u, v, huv, hsub'⟩
      | cons_cons _ hsub' =>
        exact Or.inl ⟨v, huv.symm, hsub'⟩

private theorem toRGW_aba {a b : A} (hab : a ≠ b) : toRGW [a, b, a] = [0, 1, 0] := by
  have hba : b ≠ a := hab.symm
  simp [toRGW_def, hab, hba]

private theorem sub_toRGW_eq_aba_iff {sub : List A} :
    toRGW sub = [0, 1, 0] ↔ ∃ u v : A, u ≠ v ∧ sub = [u, v, u] := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hlen : sub.length = 3 := by
      have hl := congrArg List.length h
      simpa using hl
    rcases sub with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have h0_lt : 0 < [x, y, z].length := by simp
      have h1_lt : 1 < [x, y, z].length := by simp
      have h2_lt : 2 < [x, y, z].length := by simp
      have hxy : x ≠ y := by
        intro heq
        have hidx := (toRGW_getElem_eq_iff [x, y, z] h0_lt h1_lt).mpr heq
        have h0 : (toRGW [x, y, z])[0]'(by simp) = 0 := by simp [h]
        have h1 : (toRGW [x, y, z])[1]'(by simp) = 1 := by simp [h]
        omega
      have hxz : x = z := by
        apply (toRGW_getElem_eq_iff [x, y, z] h0_lt h2_lt).mp
        have h0 : (toRGW [x, y, z])[0]'(by simp) = 0 := by simp [h]
        have h2 : (toRGW [x, y, z])[2]'(by simp) = 0 := by simp [h]
        omega
      subst hxz
      exact ⟨x, y, hxy, rfl⟩
    · simp at hlen
  · rintro ⟨u, v, huv, rfl⟩
    exact toRGW_aba huv

/-- Right-greedy single-input step of Xia's deterministic $aba$-avoiding stack machine: pops from
`stack` (ordered top-to-bottom) until pushing `x` avoids `aba`. -/
def pushAba (x : A) : List A → List A × List A
  | [] => ([], [x])
  | top :: rest =>
    if hasAbaBool (x :: top :: rest) then
      let res := pushAba x rest
      (top :: res.1, res.2)
    else
      ([], x :: top :: rest)

/-- Structural-recursion execution of Xia's deterministic $aba$-avoiding stack machine. -/
def runAba : List A → List A → List A
  | [], stack => stack
  | x :: xs, stack =>
    let res := pushAba x stack
    res.1 ++ runAba xs res.2

/-- Xia's deterministic $aba$-avoiding stack-sorting map $\phi_{aba}$ (`introduction.tex`,
line 68 and Figure 2). -/
def phiAba (p : List A) : List A :=
  runAba p []

/-- Iterated $aba$-avoiding stack-sorting map $\phi_{aba}^t$ (`main.tex`, line 119). -/
def phiAbaIter (t : ℕ) (p : List A) : List A :=
  phiAba^[t] p

@[simp]
theorem phiAba_nil : phiAba ([] : List A) = [] := rfl

@[simp]
theorem phiAbaIter_zero (p : List A) : phiAbaIter 0 p = p := rfl

@[simp]
theorem phiAbaIter_one (p : List A) : phiAbaIter 1 p = phiAba p := rfl

theorem phiAbaIter_succ (t : ℕ) (p : List A) :
    phiAbaIter (t + 1) p = phiAbaIter t (phiAba p) :=
  Function.iterate_succ_apply phiAba t p

theorem phiAbaIter_succ' (t : ℕ) (p : List A) :
    phiAbaIter (t + 1) p = phiAba (phiAbaIter t p) :=
  Function.iterate_succ_apply' phiAba t p

theorem phiAbaIter_add (s t : ℕ) (p : List A) :
    phiAbaIter (s + t) p = phiAbaIter s (phiAbaIter t p) :=
  Function.iterate_add_apply phiAba s t p

private theorem hasAbaBool_eq_sublists_any {a b : A} (hab : a ≠ b) (stk : List A) :
    hasAbaBool stk =
      stk.sublists.any (fun sub ↦ decide (toRGW sub = toRGW [a, b, a])) := by
  rw [Bool.eq_iff_iff, hasAbaBool_eq_true_iff, List.any_eq_true]
  simp only [List.mem_sublists, decide_eq_true_eq, toRGW_aba hab, sub_toRGW_eq_aba_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, huv, hsub⟩
    exact ⟨[u, v, u], hsub, u, v, huv, rfl⟩
  · rintro ⟨sub, hsub, u, v, huv, rfl⟩
    exact ⟨u, v, huv, hsub⟩

private theorem pushAba_eq_pushSigma {a b : A} (hab : a ≠ b) (x : A) (stk : List A) :
    pushAba x stk = pushSigma [a, b, a] x stk := by
  induction stk with
  | nil =>
    rw [pushAba, pushSigma, ← hasAbaBool_eq_sublists_any hab [x]]
    simp
  | cons top rest ih =>
    rw [pushAba, pushSigma, ← hasAbaBool_eq_sublists_any hab (x :: top :: rest), ih]

private theorem runAba_eq_runSigma {a b : A} (hab : a ≠ b) (input stk : List A) :
    runAba input stk = runSigma [a, b, a] input stk := by
  induction input generalizing stk with
  | nil => rfl
  | cons x xs ih =>
    simp only [runAba, runSigma, pushAba_eq_pushSigma hab x stk, ih]

/-- `phiAba` agrees identically with Xia's general pattern-avoiding stack-sorting map `phiSigma`
at any pattern `[a, b, a]` with `a ≠ b`. -/
theorem phiAba_eq_phiSigma {a b : A} (hab : a ≠ b) (p : List A) :
    phiAba p = phiSigma [a, b, a] p :=
  runAba_eq_runSigma hab p []

/-- Concrete verification of Figure 2 (`introduction.tex`, line 160):
$\phi_{aba}(abcac) = cbcaa$. -/
theorem figure2_phiAba_example :
    phiAba [0, 1, 2, 0, 2] = [2, 1, 2, 0, 0] := by
  decide

private theorem pushAba_perm (x : A) (stk : List A) :
    ((pushAba x stk).1 ++ (pushAba x stk).2).Perm (x :: stk) := by
  induction stk with
  | nil =>
    simp [pushAba]
  | cons top rest ih =>
    simp only [pushAba]
    by_cases hcond : hasAbaBool (x :: top :: rest) = true
    · simp only [hcond, ↓reduceIte, List.cons_append]
      exact (ih.cons top).trans (List.Perm.swap x top rest)
    · simp [hcond]

private theorem runAba_perm (input stk : List A) :
    (runAba input stk).Perm (stk ++ input) := by
  induction input generalizing stk with
  | nil =>
    simp [runAba]
  | cons x xs ih =>
    simp only [runAba]
    have hp1 := (ih (pushAba x stk).2).append_left (pushAba x stk).1
    rw [← List.append_assoc] at hp1
    refine hp1.trans ?_
    refine ((pushAba_perm x stk).append_right xs).trans ?_
    rw [List.cons_append]
    exact List.perm_middle.symm

/-- `phiAba p` is always a permutation of `p`, preserving length, letter multiplicities, and
`numAlphabets`. -/
theorem phiAba_perm (p : List A) : (phiAba p).Perm p := by
  simpa [phiAba] using runAba_perm p []

@[simp]
theorem length_phiAba (p : List A) : (phiAba p).length = p.length :=
  (phiAba_perm p).length_eq

@[simp]
theorem length_phiAbaIter (t : ℕ) (p : List A) : (phiAbaIter t p).length = p.length := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp [phiAbaIter_succ, ih]

@[simp]
theorem count_phiAba (p : List A) (a : A) : (phiAba p).count a = p.count a :=
  (phiAba_perm p).count_eq a

@[simp]
theorem count_phiAbaIter (t : ℕ) (p : List A) (a : A) :
    (phiAbaIter t p).count a = p.count a := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp [phiAbaIter_succ, ih]

@[simp]
theorem mem_phiAba {p : List A} {a : A} : a ∈ phiAba p ↔ a ∈ p :=
  (phiAba_perm p).mem_iff

@[simp]
theorem mem_phiAbaIter {t : ℕ} {p : List A} {a : A} : a ∈ phiAbaIter t p ↔ a ∈ p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp [phiAbaIter_succ, ih]

@[simp]
theorem numAlphabets_phiAba (p : List A) : numAlphabets (phiAba p) = numAlphabets p :=
  numAlphabets_perm (phiAba_perm p)

@[simp]
theorem numAlphabets_phiAbaIter (t : ℕ) (p : List A) :
    numAlphabets (phiAbaIter t p) = numAlphabets p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp [phiAbaIter_succ, ih]

private theorem hasAbaBool_map_injective {f : A → B} (hf : Function.Injective f) (stk : List A) :
    hasAbaBool (stk.map f) = hasAbaBool stk := by
  rw [Bool.eq_iff_iff, hasAbaBool_eq_true_iff, hasAbaBool_eq_true_iff]
  simp only [HasAbaSubseq]
  refine ⟨?_, ?_⟩
  · rintro ⟨u', v', huv', hsub⟩
    obtain ⟨sub, hsub_stk, heq⟩ := List.sublist_map_iff.mp hsub
    rcases sub with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
    · simp at heq
    · simp at heq
    · simp at heq
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
      rcases heq with ⟨rfl, rfl, hxz⟩
      have hzx : x = z := hf hxz
      subst hzx
      exact ⟨x, y, fun h ↦ huv' (congrArg f h), hsub_stk⟩
    · simp at heq
  · rintro ⟨u, v, huv, hsub⟩
    exact ⟨f u, f v, hf.ne huv, hsub.map f⟩

private theorem pushAba_map_injective {f : A → B} (hf : Function.Injective f)
    (x : A) (stk : List A) :
    pushAba (f x) (stk.map f) = ((pushAba x stk).1.map f, (pushAba x stk).2.map f) := by
  induction stk with
  | nil => rfl
  | cons top rest ih =>
    simp only [List.map_cons, pushAba]
    have hcond : hasAbaBool (f x :: f top :: rest.map f) = hasAbaBool (x :: top :: rest) :=
      hasAbaBool_map_injective hf (x :: top :: rest)
    rw [hcond]
    by_cases h : hasAbaBool (x :: top :: rest) = true
    · simp [h, ih]
    · simp [h]

private theorem runAba_map_injective {f : A → B} (hf : Function.Injective f)
    (input stk : List A) :
    runAba (input.map f) (stk.map f) = (runAba input stk).map f := by
  induction input generalizing stk with
  | nil => rfl
  | cons x xs ih =>
    simp [runAba, pushAba_map_injective hf, ih]

theorem phiAba_map_injective {f : A → B} (hf : Function.Injective f) (p : List A) :
    phiAba (p.map f) = (phiAba p).map f :=
  runAba_map_injective hf p []

theorem phiAbaIter_map_injective {f : A → B} (hf : Function.Injective f) (t : ℕ) (p : List A) :
    phiAbaIter t (p.map f) = (phiAbaIter t p).map f := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [phiAbaIter_succ, phiAba_map_injective hf, ih, ← phiAbaIter_succ]

theorem wordEquiv_phiAbaIter {p q : List A} (h : WordEquiv p q) (t : ℕ) :
    WordEquiv (phiAbaIter t p) (phiAbaIter t q) := by
  rcases h with ⟨f, rfl⟩
  exact ⟨f, phiAbaIter_map_injective f.injective t p⟩

end StackMachine

section BlockDecomposition

variable {A : Type*} [DecidableEq A]

private theorem hasAbaBool_replicate (l : ℕ) (a : A) :
    hasAbaBool (List.replicate l a) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨u, v, huv, hsub⟩ := (hasAbaBool_eq_true_iff _).mp h
  have hu : u = a := List.eq_of_mem_replicate (hsub.subset List.mem_cons_self)
  have hv : v = a :=
    List.eq_of_mem_replicate (hsub.subset (List.mem_cons_of_mem u List.mem_cons_self))
  exact huv (hu.trans hv.symm)

private theorem hasAbaBool_append_replicate {a : A} (l : ℕ) {stk : List A} (ha : a ∉ stk) :
    hasAbaBool (stk ++ List.replicate l a) = hasAbaBool stk := by
  rw [Bool.eq_iff_iff, hasAbaBool_eq_true_iff, hasAbaBool_eq_true_iff]
  simp only [HasAbaSubseq]
  refine ⟨?_, fun ⟨u, v, huv, hsub⟩ ↦ ⟨u, v, huv, List.sublist_append_of_sublist_left hsub⟩⟩
  rintro ⟨u, v, huv, hsub⟩
  obtain ⟨l₁, l₂, heq, hl₁, hl₂⟩ := List.sublist_append_iff.mp hsub
  rcases l₁ with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩
  · simp only [List.nil_append] at heq
    subst heq
    have hu : u = a := List.eq_of_mem_replicate (hl₂.subset List.mem_cons_self)
    have hv : v = a :=
      List.eq_of_mem_replicate (hl₂.subset (List.mem_cons_of_mem u List.mem_cons_self))
    exact absurd (hu.trans hv.symm) huv
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hua : u = a :=
      List.eq_of_mem_replicate (hl₂.subset (List.mem_cons_of_mem v List.mem_cons_self))
    exact absurd (hua ▸ hl₁.subset List.mem_cons_self) ha
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have hua : u = a := List.eq_of_mem_replicate (hl₂.subset List.mem_cons_self)
    exact absurd (hua ▸ hl₁.subset List.mem_cons_self) ha
  · have hl2_nil : l₂ = [] := by
      have hlen := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hl2_nil
    simp only [List.append_nil] at heq
    rw [← heq] at hl₁
    exact ⟨u, v, huv, hl₁⟩
  · exfalso
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega

private theorem pushAba_self_replicate (a : A) (m : ℕ) :
    pushAba a (List.replicate m a) = ([], List.replicate (m + 1) a) := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [List.replicate_succ, pushAba]
    have hcond : hasAbaBool (a :: a :: List.replicate m a) = false := by
      simpa [List.replicate_succ] using hasAbaBool_replicate (m + 2) a
    simp [hcond]

private theorem runAba_push_replicate (k : ℕ) (a : A) (rest : List A) (m : ℕ) :
    runAba (List.replicate k a ++ rest) (List.replicate m a) =
      runAba rest (List.replicate (k + m) a) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, runAba, pushAba_self_replicate,
      List.nil_append, ih (m + 1)]
    have hadd : k + (m + 1) = k + 1 + m := by omega
    rw [hadd]

private theorem pushAba_append_replicate {a : A} (l : ℕ) {x : A} {stk : List A}
    (hx : x ≠ a) (hstk : a ∉ stk) :
    pushAba x (stk ++ List.replicate l a) =
      ((pushAba x stk).1, (pushAba x stk).2 ++ List.replicate l a) := by
  induction stk with
  | nil =>
    simp only [List.nil_append, pushAba]
    cases l with
    | zero => rfl
    | succ l' =>
      simp only [List.replicate_succ, pushAba]
      have hcond : hasAbaBool (x :: a :: List.replicate l' a) = false := by
        have hx1 : a ∉ [x] := by simp [hx.symm]
        simpa [List.replicate_succ] using hasAbaBool_append_replicate (l' + 1) hx1
      simp [hcond]
  | cons top rest ih =>
    have hrest : a ∉ rest := fun h ↦ hstk (List.mem_cons_of_mem top h)
    have hxstk : a ∉ x :: top :: rest := by
      rw [List.mem_cons, not_or]
      exact ⟨hx.symm, hstk⟩
    simp only [List.cons_append, pushAba]
    have hcond : hasAbaBool (x :: top :: (rest ++ List.replicate l a)) =
        hasAbaBool (x :: top :: rest) :=
      hasAbaBool_append_replicate l hxstk
    rw [hcond]
    by_cases h : hasAbaBool (x :: top :: rest) = true
    · simp [h, ih hrest]
    · simp [h]

private theorem pushAba_not_mem_snd {a x : A} {stk : List A} (hx : x ≠ a) (hstk : a ∉ stk) :
    a ∉ (pushAba x stk).2 := by
  intro hmem
  have hperm := pushAba_perm x stk
  have hin : a ∈ x :: stk := hperm.subset (List.mem_append_right _ hmem)
  rcases List.mem_cons.mp hin with hax | hastk
  · exact hx hax.symm
  · exact hstk hastk

private theorem runAba_append_replicate_end {a : A} (l : ℕ) (input stk : List A)
    (hin : a ∉ input) (hstk : a ∉ stk) :
    runAba input (stk ++ List.replicate l a) = runAba input stk ++ List.replicate l a := by
  induction input generalizing stk with
  | nil => rfl
  | cons x xs ih =>
    have hxa : x ≠ a := fun h ↦ hin (h ▸ List.mem_cons_self)
    have hxs : a ∉ xs := fun h ↦ hin (List.mem_cons_of_mem x h)
    have hstk' : a ∉ (pushAba x stk).2 := pushAba_not_mem_snd hxa hstk
    simp only [runAba, pushAba_append_replicate l hxa hstk, ih (pushAba x stk).2 hxs hstk',
      List.append_assoc]

/-- Special case of Lemma 2.1 when `a` appears only as a leading contiguous block:
$\phi_{aba}(a^l s) = \phi_{aba}(s) a^l$ whenever $a \notin s$. -/
theorem phiAba_replicate_append {a : A} (l : ℕ) {s : List A} (hs : a ∉ s) :
    phiAba (List.replicate l a ++ s) = phiAba s ++ List.replicate l a := by
  unfold phiAba
  have h1 : runAba (List.replicate l a ++ s) [] = runAba s (List.replicate l a) := by
    simpa using runAba_push_replicate l a s 0
  rw [h1]
  simpa using runAba_append_replicate_end l s [] hs (by simp)

@[simp]
theorem phiAba_replicate (l : ℕ) (a : A) :
    phiAba (List.replicate l a) = List.replicate l a := by
  simpa using phiAba_replicate_append l (s := ([] : List A)) (by simp)

private theorem pushAba_self_at_replicate {a : A} {l : ℕ} (hl : 0 < l)
    (stk : List A) (hstk : a ∉ stk) :
    pushAba a (stk ++ List.replicate l a) = (stk, List.replicate (l + 1) a) := by
  induction stk with
  | nil =>
    simpa using pushAba_self_replicate a l
  | cons top rest ih =>
    have htop : top ≠ a := fun h ↦ hstk (h ▸ List.mem_cons_self)
    have hrest : a ∉ rest := fun h ↦ hstk (List.mem_cons_of_mem top h)
    simp only [List.cons_append, pushAba]
    have hcond : hasAbaBool (a :: top :: (rest ++ List.replicate l a)) = true := by
      rw [hasAbaBool_eq_true_iff]
      refine ⟨a, top, htop.symm, ?_⟩
      apply List.Sublist.cons_cons a
      apply List.Sublist.cons_cons top
      rw [List.singleton_sublist]
      exact List.mem_append_right rest (List.mem_replicate.mpr ⟨Nat.ne_of_gt hl, rfl⟩)
    simp [hcond, ih hrest]

private theorem runAba_chunk_before_a {a : A} {l : ℕ} (hl : 0 < l)
    (s₁ tail stk : List A) (hs₁ : a ∉ s₁) (hstk : a ∉ stk) :
    runAba (s₁ ++ (a :: tail)) (stk ++ List.replicate l a) =
      runAba s₁ stk ++ phiAba (List.replicate (l + 1) a ++ tail) := by
  induction s₁ generalizing stk with
  | nil =>
    simp only [List.nil_append, runAba, pushAba_self_at_replicate hl stk hstk]
    congr 1
    unfold phiAba
    have h1 := runAba_push_replicate (l + 1) a tail 0
    simpa using h1.symm
  | cons x xs ih =>
    have hxa : x ≠ a := fun h ↦ hs₁ (h ▸ List.mem_cons_self)
    have hxs : a ∉ xs := fun h ↦ hs₁ (List.mem_cons_of_mem x h)
    have hstk' : a ∉ (pushAba x stk).2 := pushAba_not_mem_snd hxa hstk
    simp only [List.cons_append, runAba, pushAba_append_replicate l hxa hstk,
      ih (pushAba x stk).2 hxs hstk', List.append_assoc]

/-- Single-chunk peeling form of Lemma 2.1:
$\phi_{aba}(a^{l_1} s_1 a \,\mathrm{tail}) = \phi_{aba}(s_1) \, \phi_{aba}(a^{l_1+1} \mathrm{tail})$
whenever $l_1 > 0$ and $a \notin s_1$. -/
theorem phiAba_peel_chunk {a : A} {l₁ : ℕ} (hl₁ : 0 < l₁) {s₁ tail : List A} (hs₁ : a ∉ s₁) :
    phiAba (List.replicate l₁ a ++ s₁ ++ (a :: tail)) =
      phiAba s₁ ++ phiAba (List.replicate (l₁ + 1) a ++ tail) := by
  change runAba (List.replicate l₁ a ++ s₁ ++ (a :: tail)) [] =
    runAba s₁ [] ++ phiAba (List.replicate (l₁ + 1) a ++ tail)
  rw [List.append_assoc]
  have h1 : runAba (List.replicate l₁ a ++ (s₁ ++ a :: tail)) [] =
      runAba (s₁ ++ a :: tail) (List.replicate l₁ a) := by
    simpa using runAba_push_replicate l₁ a (s₁ ++ a :: tail) 0
  rw [h1]
  exact runAba_chunk_before_a hl₁ s₁ tail [] hs₁ (by simp)

/-- Concatenated block word $a^{\ell_1} s_1 a^{\ell_2} \cdots a^{\ell_m} s_m a^{\ell_{m+1}}$
used in the statement of Xia's Lemma 2.1 (`nutsandbolts.tex`, line 4). -/
def blockDecompWord (a : A) : List (ℕ × List A) → ℕ → List A
  | [], lLast => List.replicate lLast a
  | (l, s) :: rest, lLast => List.replicate l a ++ s ++ blockDecompWord a rest lLast

/-- **Lemma 2.1** (Xia, `nutsandbolts.tex`, lines 4–9):
Let $p = p_1^{\ell_1} s_1 p_1^{\ell_2} \cdots p_1^{\ell_m} s_m p_1^{\ell_{m+1}}$ with
$\ell_1, \dots, \ell_m > 0$, $\ell_{m+1} \ge 0$, and $p_1 \notin s_i$ for all $1 \le i \le m$.
Then $\phi_{aba}(p) = \phi_{aba}(s_1) \cdots \phi_{aba}(s_m) \, p_1^{\ell_1 + \cdots + \ell_{m+1}}$.
-/
theorem lemma_2_1 (p₁ : A) (chunks : List (ℕ × List A)) (lLast : ℕ)
    (hpos : ∀ c ∈ chunks, 0 < c.1) (hnotmem : ∀ c ∈ chunks, p₁ ∉ c.2) :
    phiAba (blockDecompWord p₁ chunks lLast) =
      (chunks.map fun c ↦ phiAba c.2).flatten ++
        List.replicate ((chunks.map Prod.fst).sum + lLast) p₁ := by
  induction hlen : chunks.length generalizing chunks lLast with
  | zero =>
    have hnil : chunks = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp [blockDecompWord]
  | succ m ih =>
    rcases chunks with _ | ⟨⟨l₁, s₁⟩, rest⟩
    · simp at hlen
    · have hl₁ : 0 < l₁ := hpos (l₁, s₁) List.mem_cons_self
      have hs₁ : p₁ ∉ s₁ := hnotmem (l₁, s₁) List.mem_cons_self
      rcases rest with _ | ⟨⟨l₂, s₂⟩, rest'⟩
      · simp only [blockDecompWord, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        cases lLast with
        | zero =>
          simp only [List.replicate_zero, List.append_nil, Nat.add_zero]
          exact phiAba_replicate_append l₁ hs₁
        | succ k =>
          rw [List.replicate_succ, phiAba_peel_chunk hl₁ hs₁]
          have hrep : List.replicate (l₁ + 1) p₁ ++ List.replicate k p₁ =
              List.replicate (l₁ + (k + 1)) p₁ := by
            rw [← List.replicate_add]
            congr 1
            omega
          rw [hrep, phiAba_replicate]
      · have hl₂ : 0 < l₂ := hpos (l₂, s₂) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hs₂ : p₁ ∉ s₂ := hnotmem (l₂, s₂) (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨l₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl₂)
        simp only [blockDecompWord]
        have hsplit :
            List.replicate (l₂' + 1) p₁ ++ s₂ ++ blockDecompWord p₁ rest' lLast =
              p₁ :: (List.replicate l₂' p₁ ++ s₂ ++ blockDecompWord p₁ rest' lLast) := by
          simp [List.replicate_succ]
        rw [hsplit, phiAba_peel_chunk hl₁ hs₁]
        have hmerge :
            List.replicate (l₁ + 1) p₁ ++
                (List.replicate l₂' p₁ ++ s₂ ++ blockDecompWord p₁ rest' lLast) =
              blockDecompWord p₁ ((l₁ + l₂' + 1, s₂) :: rest') lLast := by
          have hadd : l₁ + 1 + l₂' = l₁ + l₂' + 1 := by omega
          simp only [blockDecompWord, ← List.append_assoc, ← List.replicate_add, hadd]
        rw [hmerge]
        have hpos' : ∀ c ∈ (l₁ + l₂' + 1, s₂) :: rest', 0 < c.1 := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hmem
          · omega
          · exact hpos c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
        have hnotmem' : ∀ c ∈ (l₁ + l₂' + 1, s₂) :: rest', p₁ ∉ c.2 := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact hs₂
          · exact hnotmem c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
        have hlen' : ((l₁ + l₂' + 1, s₂) :: rest').length = m := by
          simp only [List.length_cons] at hlen ⊢
          omega
        rw [ih ((l₁ + l₂' + 1, s₂) :: rest') lLast hpos' hnotmem' hlen']
        have hsum :
            l₁ + l₂' + 1 + (rest'.map Prod.fst).sum + lLast =
              l₁ + (l₂' + 1 + (rest'.map Prod.fst).sum) + lLast := by
          omega
        simp only [List.map_cons, List.flatten_cons, List.sum_cons, List.append_assoc, hsum]

/-- Two-occurrence specialization of Lemma 2.1:
$\phi_{aba}(a s_1 a s_2) = \phi_{aba}(s_1) \phi_{aba}(s_2) a^2$ when $a \notin s_1, s_2$. -/
theorem phiAba_two_occ {a : A} {s₁ s₂ : List A} (h1 : a ∉ s₁) (h2 : a ∉ s₂) :
    phiAba ([a] ++ s₁ ++ [a] ++ s₂) = phiAba s₁ ++ phiAba s₂ ++ [a, a] := by
  have h := lemma_2_1 a [(1, s₁), (1, s₂)] 0
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc2
      · omega
      · rcases List.mem_cons.mp hc2 with rfl | hnil
        · omega
        · cases hnil)
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact h1
      · rcases List.mem_cons.mp hc2 with rfl | hnil
        · exact h2
        · cases hnil)
  simpa [blockDecompWord, List.append_assoc] using h

/-- Three-occurrence specialization of Lemma 2.1:
$\phi_{aba}(a s_1 a s_2 a s_3) = \phi_{aba}(s_1) \phi_{aba}(s_2) \phi_{aba}(s_3) a^3$
when $a \notin s_1, s_2, s_3$. -/
theorem phiAba_three_occ {a : A} {s₁ s₂ s₃ : List A}
    (h1 : a ∉ s₁) (h2 : a ∉ s₂) (h3 : a ∉ s₃) :
    phiAba ([a] ++ s₁ ++ [a] ++ s₂ ++ [a] ++ s₃) =
      phiAba s₁ ++ phiAba s₂ ++ phiAba s₃ ++ [a, a, a] := by
  have h := lemma_2_1 a [(1, s₁), (1, s₂), (1, s₃)] 0
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc2
      · omega
      · rcases List.mem_cons.mp hc2 with rfl | hc3
        · omega
        · rcases List.mem_cons.mp hc3 with rfl | hnil
          · omega
          · cases hnil)
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact h1
      · rcases List.mem_cons.mp hc2 with rfl | hc3
        · exact h2
        · rcases List.mem_cons.mp hc3 with rfl | hnil
          · exact h3
          · cases hnil)
  simpa [blockDecompWord, List.append_assoc] using h

/-- On a duplicate-free word `s`, $\phi_{aba}(s) = \mathrm{r}(s)$. -/
theorem phiAba_nodup {s : List A} (hs : s.Nodup) : phiAba s = rev s := by
  induction s with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hs
    have hrep : a :: xs = List.replicate 1 a ++ xs := rfl
    rw [rev_cons, hrep, phiAba_replicate_append 1 hs.1, ih hs.2]
    rfl

/-- Appending a contiguous block $x^\ell$ ($x \notin s$) to a duplicate-free word `s` yields
$\phi_{aba}(s x^\ell) = x^\ell \mathrm{r}(s)$. -/
theorem phiAba_nodup_append_replicate {s : List A} (hs : s.Nodup) {x : A} (hx : x ∉ s) (l : ℕ) :
    phiAba (s ++ List.replicate l x) = List.replicate l x ++ rev s := by
  induction s with
  | nil =>
    simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hs
    have hax : a ≠ x := fun h ↦ hx (h ▸ List.mem_cons_self)
    have hxs_x : x ∉ xs := fun h ↦ hx (List.mem_cons_of_mem a h)
    have ha_not : a ∉ xs ++ List.replicate l x := by
      rw [List.mem_append, not_or]
      refine ⟨hs.1, fun hrep ↦ hax (List.eq_of_mem_replicate hrep)⟩
    have hcons : (a :: xs) ++ List.replicate l x =
        List.replicate 1 a ++ (xs ++ List.replicate l x) := rfl
    rw [rev_cons, hcons, phiAba_replicate_append 1 ha_not, ih hs.2 hxs_x, List.append_assoc]
    rfl

/-- Uniform prefix decomposition of $\phi_{aba}(a^\ell u)$ across all $\ell \ge 1$. -/
theorem exists_phiAba_replicate_prefix (a : A) (u : List A) :
    ∃ pref : List A, a ∉ pref ∧
      ∀ l : ℕ, 0 < l →
        phiAba (List.replicate l a ++ u) = pref ++ List.replicate (l + u.count a) a := by
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hau : a ∈ u
    · obtain ⟨s₁, tail, hs₁, rfl⟩ := exists_first_split_of_mem hau
      have hlt : tail.length < n := by
        simp only [List.length_append, List.length_cons] at hlen
        omega
      obtain ⟨pref_t, hapref_t, hpref_t⟩ := ih tail.length hlt tail rfl
      refine ⟨phiAba s₁ ++ pref_t, ?_, fun l hl ↦ ?_⟩
      · rw [List.mem_append, not_or, mem_phiAba]
        exact ⟨hs₁, hapref_t⟩
      · rw [← List.append_assoc, phiAba_peel_chunk hl hs₁, hpref_t (l + 1) (by omega)]
        simp only [List.append_assoc, List.count_append, List.count_cons, beq_self_eq_true,
          ↓reduceIte, List.count_eq_zero_of_not_mem hs₁, Nat.zero_add]
        congr 2
        congr 1
        omega
    · refine ⟨phiAba u, ?_, fun l _ ↦ ?_⟩
      · rw [mem_phiAba]
        exact hau
      · rw [phiAba_replicate_append l hau, List.count_eq_zero_of_not_mem hau, Nat.add_zero]

end BlockDecomposition

end Papers.arxiv_2403_05113
