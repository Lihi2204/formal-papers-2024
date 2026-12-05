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

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Preliminaries on Set Partitions as Words and Canonical Partitions

This module formalizes the foundational definitions from Section 1 (`introduction.tex`) and
Section 2 (`nutsandbolts.tex`) of Choi, Gan, Li, and Zhu (`arXiv:2403.05113`):

* Word-model set partitions `List A` over an alphabet `A`, concatenation, length, word powers
  `wordPow p m` ($p^m$), 1-indexed inclusive slices `subword p i j` ($p_{[i:j]}$), and reversal
  `rev p` ($\mathrm{r}(p)$).
* Number of distinct alphabets `numAlphabets p` ($N(p)$), alphabet-permutation equivalence
  `WordEquiv p q` ($\exists f \in \mathrm{Perm}(A),\; q = p.\mathrm{map}\,f$), canonical
  first-appearance list `firstAppearances p`, and canonical restricted growth words `toRGW p`
  (`IsRGW`).
* Exact bijections connecting `WordEquiv`-classes of words of length `L` over an infinite alphabet,
  canonical restricted growth words of length `L`, `Setoid (Fin L)`, and Mathlib's
  `Finpartition (Finset.univ : Finset (Fin L))`.
* Positional statistics `indSet p S` ($\mathrm{ind}_p(S)$), `indSingleton p a`
  ($\mathrm{ind}_p(a)$), `indNth p S i` ($\mathrm{ind}_p^i(S)$), `mcount p` ($\mathrm{mcount}(p)$),
  `IsCrossing p aj ak`, `IsClumped p a`, `IsSorted p`, `clumpedCount p` ($C(p)$),
  `leftmostNonClumped p` ($\mathrm{nc}(p)$), and run-length truncation `trunc p`
  ($\mathrm{trunc}(p)$).
-/

@[expose] public section

namespace Papers.arxiv_2403_05113

section WordOperations

variable {A B : Type*}

/-- Repeated concatenation $p^m = p p \cdots p$ ($m$ times) of a set-partition word `p`
(`nutsandbolts.tex`, line 1). -/
def wordPow (p : List A) : ℕ → List A
  | 0 => []
  | m + 1 => p ++ wordPow p m

@[simp]
theorem wordPow_zero (p : List A) : wordPow p 0 = [] := rfl

theorem wordPow_succ (p : List A) (m : ℕ) : wordPow p (m + 1) = p ++ wordPow p m := rfl

@[simp]
theorem wordPow_one (p : List A) : wordPow p 1 = p := by
  simp [wordPow]

@[simp]
theorem wordPow_two (p : List A) : wordPow p 2 = p ++ p := by
  simp [wordPow]

@[simp]
theorem length_wordPow (p : List A) (m : ℕ) : (wordPow p m).length = m * p.length := by
  induction m with
  | zero => simp [wordPow]
  | succ m ih =>
    simp [wordPow, ih, Nat.succ_mul, Nat.add_comm]

@[simp]
theorem map_wordPow (f : A → B) (p : List A) (m : ℕ) :
    (wordPow p m).map f = wordPow (p.map f) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [wordPow, ih]

/-- 1-indexed inclusive subword $p_{[i:j]} = p_i p_{i+1} \cdots p_j$ (`nutsandbolts.tex`, line 1).
Returns `[]` when `i = 0` or `j < i`. -/
def subword (p : List A) (i j : ℕ) : List A :=
  if i = 0 ∨ j < i then [] else (p.drop (i - 1)).take (j + 1 - i)

@[simp]
theorem subword_one_left (p : List A) (j : ℕ) : subword p 1 j = p.take j := by
  by_cases hj : j = 0
  · subst hj
    simp [subword]
  · have hge : ¬ j < 1 := by omega
    have hlen : j + 1 - 1 = j := by omega
    simp [subword, hge, hlen]

theorem subword_to_end (p : List A) {i : ℕ} (hi : 1 ≤ i) (hle : i ≤ p.length) :
    subword p i p.length = p.drop (i - 1) := by
  have hi0 : i ≠ 0 := by omega
  have hlt : ¬ p.length < i := by omega
  simp only [subword, hi0, hlt, or_self, ↓reduceIte]
  rw [List.take_of_length_le]
  simp
  omega

theorem subword_to_end_of_gt (p : List A) {i : ℕ} (hgt : p.length < i) :
    subword p i p.length = [] := by
  simp [subword, hgt]

@[simp]
theorem map_subword (f : A → B) (p : List A) (i j : ℕ) :
    (subword p i j).map f = subword (p.map f) i j := by
  by_cases h : i = 0 ∨ j < i
  · simp [subword, h]
  · simp [subword, h, List.map_take, List.map_drop]

/-- Reverse $\mathrm{r}(p) = p_{|p|} p_{|p|-1} \cdots p_1$ of a set-partition word
(`nutsandbolts.tex`, line 1). -/
def rev (p : List A) : List A :=
  p.reverse

theorem rev_def (p : List A) : rev p = p.reverse := rfl

@[simp]
theorem rev_nil : rev ([] : List A) = [] := rfl

@[simp]
theorem rev_cons (a : A) (p : List A) : rev (a :: p) = rev p ++ [a] :=
  List.reverse_cons

@[simp]
theorem rev_append (p q : List A) : rev (p ++ q) = rev q ++ rev p :=
  List.reverse_append

@[simp]
theorem rev_rev (p : List A) : rev (rev p) = p :=
  List.reverse_reverse p

@[simp]
theorem length_rev (p : List A) : (rev p).length = p.length :=
  List.length_reverse

@[simp]
theorem map_rev (f : A → B) (p : List A) : (rev p).map f = rev (p.map f) := by
  simp [rev]

/-- Two set-partition words `p` and `q` over `A` are equivalent (`introduction.tex`, line 68) if
there exists a bijection $f : A \simeq A$ such that $q = f(p_1) \cdots f(p_n)$. -/
def WordEquiv (p q : List A) : Prop :=
  ∃ f : Equiv.Perm A, q = p.map f

theorem WordEquiv.refl (p : List A) : WordEquiv p p :=
  ⟨Equiv.refl A, by simp⟩

theorem WordEquiv.symm {p q : List A} (h : WordEquiv p q) : WordEquiv q p := by
  rcases h with ⟨f, rfl⟩
  refine ⟨f.symm, ?_⟩
  simp [List.map_map]

theorem WordEquiv.trans {p q r : List A} (hpq : WordEquiv p q) (hqr : WordEquiv q r) :
    WordEquiv p r := by
  rcases hpq with ⟨f, rfl⟩
  rcases hqr with ⟨g, rfl⟩
  refine ⟨f.trans g, ?_⟩
  simp [List.map_map]

/-- Equivalence of set-partition words as a `Setoid` on `List A`. -/
def wordEquivSetoid (A : Type*) : Setoid (List A) where
  r := WordEquiv
  iseqv := ⟨WordEquiv.refl, WordEquiv.symm, WordEquiv.trans⟩

private theorem exists_perm_map_eq_of_nodup :
    ∀ (u v : List A),
      u.Nodup → v.Nodup → u.length = v.length →
      ∀ (S : Set A), (∀ x ∈ u, x ∉ S) → (∀ y ∈ v, y ∉ S) →
      ∃ f : Equiv.Perm A, u.map f = v ∧ ∀ s ∈ S, f s = s
  | [], [], _, _, _, _, _, _ => ⟨Equiv.refl A, rfl, fun _ _ ↦ rfl⟩
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | a :: u', b :: v', hu, hv, hlen, S, huS, hvS => by
    classical
    rw [List.nodup_cons] at hu hv
    have hlen' : u'.length = v'.length := Nat.succ.inj hlen
    let σ : Equiv.Perm A := Equiv.swap a b
    have hσS : ∀ s ∈ S, σ s = s := by
      intro s hs
      have hsa : s ≠ a := fun h ↦ huS a List.mem_cons_self (h ▸ hs)
      have hsb : s ≠ b := fun h ↦ hvS b List.mem_cons_self (h ▸ hs)
      exact Equiv.swap_apply_of_ne_of_ne hsa hsb
    have hu1_nodup : (u'.map σ).Nodup := hu.2.map σ.injective
    have hu1_S : ∀ x ∈ u'.map σ, x ∉ insert b S := by
      intro x hx hmem
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      have hza : z ≠ a := fun h ↦ hu.1 (h ▸ hz)
      rcases Set.mem_insert_iff.mp hmem with hxb | hxS
      · have hzb : σ (σ z) = σ b := congrArg σ hxb
        simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_right] at hzb
        exact hza hzb
      · by_cases hzb : z = b
        · subst hzb
          have haS : a ∈ S := by simpa [σ] using hxS
          exact huS a List.mem_cons_self haS
        · have hzS : z ∈ S := by
            rwa [Equiv.swap_apply_of_ne_of_ne hza hzb] at hxS
          exact huS z (List.mem_cons_of_mem a hz) hzS
    have hv1_S : ∀ y ∈ v', y ∉ insert b S := by
      intro y hy hmem
      rcases Set.mem_insert_iff.mp hmem with rfl | hyS
      · exact hv.1 hy
      · exact hvS y (List.mem_cons_of_mem b hy) hyS
    obtain ⟨τ, hτ_map, hτ_fix⟩ :=
      exists_perm_map_eq_of_nodup (u'.map σ) v' hu1_nodup hv.2
        (by simp [hlen']) (insert b S) hu1_S hv1_S
    refine ⟨σ.trans τ, ?_, ?_⟩
    · simp only [List.map_cons, Equiv.trans_apply]
      have hσa : σ a = b := Equiv.swap_apply_left a b
      have hτb : τ b = b := hτ_fix b (Set.mem_insert b S)
      have hmap : u'.map (σ.trans τ) = v' := by
        simpa [List.map_map] using hτ_map
      rw [hσa, hτb, hmap]
    · intro s hs
      simp only [Equiv.trans_apply, hσS s hs]
      exact hτ_fix s (Set.mem_insert_of_mem b hs)

/-- The `Setoid (Fin L)` induced by a word of length `L`, identifying positions `i` and `j`
with equal entries. -/
def setoidOfWord {L : ℕ} (p : List A) (hp : p.length = L) : Setoid (Fin L) where
  r i j := p[i.1]'(i.2.trans_eq hp.symm) = p[j.1]'(j.2.trans_eq hp.symm)
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

end WordOperations

section AlphabetsAndRGW

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

private theorem toFinset_map_eq_image (f : A → B) (p : List A) :
    (p.map f).toFinset = p.toFinset.image f := by
  ext y
  simp

/-- Number of distinct alphabets $N(p)$ appearing in `p` (`main.tex`, line 119). -/
def numAlphabets (p : List A) : ℕ :=
  p.toFinset.card

theorem numAlphabets_def (p : List A) : numAlphabets p = p.toFinset.card := rfl

@[simp]
theorem numAlphabets_nil : numAlphabets ([] : List A) = 0 := rfl

@[simp]
theorem numAlphabets_singleton (a : A) : numAlphabets [a] = 1 := by
  simp [numAlphabets]

theorem numAlphabets_le_length (p : List A) : numAlphabets p ≤ p.length :=
  List.toFinset_card_le p

theorem numAlphabets_eq_length_of_nodup {p : List A} (hp : p.Nodup) :
    numAlphabets p = p.length := by
  simpa [numAlphabets] using List.toFinset_card_of_nodup hp

theorem numAlphabets_perm {p q : List A} (h : p.Perm q) :
    numAlphabets p = numAlphabets q := by
  simp only [numAlphabets]
  congr 1
  ext x
  exact ⟨fun hx ↦ List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hx)),
    fun hx ↦ List.mem_toFinset.mpr (h.symm.subset (List.mem_toFinset.mp hx))⟩

theorem numAlphabets_map_injOn {f : A → B} {p : List A} (hf : Set.InjOn f { x | x ∈ p }) :
    numAlphabets (p.map f) = numAlphabets p := by
  simp only [numAlphabets, toFinset_map_eq_image]
  refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
  exact hf (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy

theorem numAlphabets_map_injective {f : A → B} (hf : Function.Injective f) (p : List A) :
    numAlphabets (p.map f) = numAlphabets p :=
  numAlphabets_map_injOn hf.injOn

/-- Distinct alphabets of `p` ordered by their leftmost appearance in `p`. -/
def firstAppearances : List A → List A
  | [] => []
  | x :: xs => x :: (firstAppearances xs).filter (· ≠ x)

@[simp]
theorem firstAppearances_nil : firstAppearances ([] : List A) = [] := rfl

@[simp]
theorem firstAppearances_cons (x : A) (xs : List A) :
    firstAppearances (x :: xs) = x :: (firstAppearances xs).filter (· ≠ x) := rfl

@[simp]
theorem mem_firstAppearances {p : List A} {a : A} :
    a ∈ firstAppearances p ↔ a ∈ p := by
  induction p with
  | nil => simp [firstAppearances]
  | cons x xs ih =>
    simp only [firstAppearances, List.mem_cons, List.mem_filter, decide_eq_true_eq, ih]
    by_cases hax : a = x
    · simp [hax]
    · simp [hax]

theorem nodup_firstAppearances (p : List A) : (firstAppearances p).Nodup := by
  induction p with
  | nil => simp [firstAppearances]
  | cons x xs ih =>
    rw [firstAppearances, List.nodup_cons]
    refine ⟨?_, ih.filter _⟩
    intro hx
    have hne : x ≠ x := of_decide_eq_true (List.mem_filter.mp hx).2
    exact hne rfl

@[simp]
theorem toFinset_firstAppearances (p : List A) :
    (firstAppearances p).toFinset = p.toFinset := by
  ext a
  simp

@[simp]
theorem length_firstAppearances (p : List A) :
    (firstAppearances p).length = numAlphabets p := by
  rw [← numAlphabets_eq_length_of_nodup (nodup_firstAppearances p)]
  simp [numAlphabets]

theorem firstAppearances_map_injOn {f : A → B} {p : List A} (hf : Set.InjOn f { x | x ∈ p }) :
    firstAppearances (p.map f) = (firstAppearances p).map f := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    have hf_xs : Set.InjOn f { y | y ∈ xs } :=
      hf.mono fun y hy ↦ List.mem_cons_of_mem x hy
    simp only [List.map_cons, firstAppearances, ih hf_xs, List.filter_map]
    congr 2
    refine List.filter_congr fun y hy ↦ ?_
    have hy_mem : y ∈ xs := mem_firstAppearances.mp hy
    have heq : (f y = f x) ↔ (y = x) := by
      refine ⟨fun hfeq ↦ ?_, fun hyeq ↦ congrArg f hyeq⟩
      exact hf (List.mem_cons_of_mem x hy_mem) List.mem_cons_self hfeq
    simp [Function.comp_apply, heq]

/-- Canonical restricted growth word (`List ℕ`) associated to `p`, labeling distinct alphabets by
`0, 1, 2, ...` in order of their first appearance in `p`. -/
def toRGW (p : List A) : List ℕ :=
  p.map fun a ↦ (firstAppearances p).idxOf a

theorem toRGW_def (p : List A) :
    toRGW p = p.map (fun a ↦ (firstAppearances p).idxOf a) := rfl

@[simp]
theorem toRGW_nil : toRGW ([] : List A) = [] := rfl

@[simp]
theorem length_toRGW (p : List A) : (toRGW p).length = p.length := by
  simp [toRGW]

private theorem idxOf_map_injOn {f : A → B} {l : List A} (hf : Set.InjOn f { x | x ∈ l })
    {a : A} (ha : a ∈ l) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp
    · have ha_xs : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      have hfxa : f x ≠ f a := fun hfeq ↦
        hxa (hf List.mem_cons_self (List.mem_cons_of_mem x ha_xs) hfeq)
      have hf_xs : Set.InjOn f { y | y ∈ xs } :=
        hf.mono fun y hy ↦ List.mem_cons_of_mem x hy
      simp [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hfxa, ih hf_xs ha_xs]

theorem toRGW_map_injOn {f : A → B} {p : List A} (hf : Set.InjOn f { x | x ∈ p }) :
    toRGW (p.map f) = toRGW p := by
  simp only [toRGW, firstAppearances_map_injOn hf, List.map_map]
  refine List.map_congr_left fun a ha ↦ ?_
  have hf_fa : Set.InjOn f { x | x ∈ firstAppearances p } := by
    intro x hx y hy hxy
    exact hf (mem_firstAppearances.mp hx) (mem_firstAppearances.mp hy) hxy
  exact idxOf_map_injOn hf_fa (mem_firstAppearances.mpr ha)

theorem toRGW_map_injective {f : A → B} (hf : Function.Injective f) (p : List A) :
    toRGW (p.map f) = toRGW p :=
  toRGW_map_injOn hf.injOn

theorem toRGW_eq_of_wordEquiv {p q : List A} (h : WordEquiv p q) :
    toRGW p = toRGW q := by
  rcases h with ⟨f, rfl⟩
  exact (toRGW_map_injective f.injective p).symm

/-- A word `r : List ℕ` is a canonical restricted growth word (`RGW`) if `toRGW r = r`. -/
def IsRGW (r : List ℕ) : Prop :=
  toRGW r = r

theorem isRGW_iff {r : List ℕ} : IsRGW r ↔ toRGW r = r := Iff.rfl

theorem isRGW_toRGW (p : List A) : IsRGW (toRGW p) := by
  unfold IsRGW
  have hinj : Set.InjOn (fun a ↦ (firstAppearances p).idxOf a) { x | x ∈ p } := by
    intro x hx y hy hxy
    have hx' : (firstAppearances p).idxOf x < (firstAppearances p).length :=
      List.idxOf_lt_length_of_mem (mem_firstAppearances.mpr hx)
    have hy' : (firstAppearances p).idxOf y < (firstAppearances p).length :=
      List.idxOf_lt_length_of_mem (mem_firstAppearances.mpr hy)
    have h1 : (firstAppearances p)[(firstAppearances p).idxOf x] = x := List.getElem_idxOf hx'
    have h2 : (firstAppearances p)[(firstAppearances p).idxOf y] = y := List.getElem_idxOf hy'
    rw [← h1, ← h2]
    simp [hxy]
  exact toRGW_map_injOn hinj

@[simp]
theorem numAlphabets_toRGW (p : List A) : numAlphabets (toRGW p) = numAlphabets p := by
  have hinj : Set.InjOn (fun a ↦ (firstAppearances p).idxOf a) { x | x ∈ p } := by
    intro x hx y hy hxy
    have hx' : (firstAppearances p).idxOf x < (firstAppearances p).length :=
      List.idxOf_lt_length_of_mem (mem_firstAppearances.mpr hx)
    have hy' : (firstAppearances p).idxOf y < (firstAppearances p).length :=
      List.idxOf_lt_length_of_mem (mem_firstAppearances.mpr hy)
    have h1 : (firstAppearances p)[(firstAppearances p).idxOf x] = x := List.getElem_idxOf hx'
    have h2 : (firstAppearances p)[(firstAppearances p).idxOf y] = y := List.getElem_idxOf hy'
    rw [← h1, ← h2]
    simp [hxy]
  exact numAlphabets_map_injOn hinj

theorem map_some_eq_of_toRGW (p : List A) :
    (toRGW p).map (fun k ↦ (firstAppearances p)[k]?) = p.map Option.some := by
  simp only [toRGW, List.map_map]
  refine List.map_congr_left fun a ha ↦ ?_
  have hlt : (firstAppearances p).idxOf a < (firstAppearances p).length :=
    List.idxOf_lt_length_of_mem (mem_firstAppearances.mpr ha)
  simp only [Function.comp_apply, List.getElem?_eq_getElem hlt, List.getElem_idxOf]

/-- Two words over `A` are equivalent via `Equiv.Perm A` if and only if they have the same
canonical restricted growth word `toRGW`. -/
theorem wordEquiv_iff_toRGW_eq {p q : List A} :
    WordEquiv p q ↔ toRGW p = toRGW q := by
  refine ⟨toRGW_eq_of_wordEquiv, fun hrgw ↦ ?_⟩
  have hnum : numAlphabets p = numAlphabets q := by
    rw [← numAlphabets_toRGW p, hrgw, numAlphabets_toRGW q]
  have hlen_fa : (firstAppearances p).length = (firstAppearances q).length := by
    simp [hnum]
  obtain ⟨f, hf_fa, _⟩ :=
    exists_perm_map_eq_of_nodup (firstAppearances p) (firstAppearances q)
      (nodup_firstAppearances p) (nodup_firstAppearances q) hlen_fa ∅ (by simp) (by simp)
  refine ⟨f, ?_⟩
  have hfa_pf : firstAppearances (p.map f) = firstAppearances q := by
    rw [firstAppearances_map_injOn f.injective.injOn, hf_fa]
  have hrgw_pf : toRGW (p.map f) = toRGW q := by
    rw [toRGW_map_injective f.injective, hrgw]
  have hsome : (p.map f).map Option.some = q.map Option.some := by
    rw [← map_some_eq_of_toRGW (p.map f), hrgw_pf, hfa_pf, map_some_eq_of_toRGW q]
  exact (List.map_injective_iff.mpr (Option.some_injective A) hsome).symm

theorem toRGW_getElem_eq_iff (p : List A) {i j : ℕ} (hi : i < p.length) (hj : j < p.length) :
    (toRGW p)[i]'(by simpa using hi) = (toRGW p)[j]'(by simpa using hj) ↔ p[i] = p[j] := by
  simp only [toRGW, List.getElem_map]
  refine ⟨fun hidx ↦ ?_, fun h ↦ congrArg (fun a ↦ (firstAppearances p).idxOf a) h⟩
  have hmem_i : p[i] ∈ firstAppearances p := mem_firstAppearances.mpr (List.getElem_mem hi)
  have hmem_j : p[j] ∈ firstAppearances p := mem_firstAppearances.mpr (List.getElem_mem hj)
  have hlt_i : (firstAppearances p).idxOf p[i] < (firstAppearances p).length :=
    List.idxOf_lt_length_of_mem hmem_i
  have hlt_j : (firstAppearances p).idxOf p[j] < (firstAppearances p).length :=
    List.idxOf_lt_length_of_mem hmem_j
  have h1 : (firstAppearances p)[(firstAppearances p).idxOf p[i]] = p[i] :=
    List.getElem_idxOf hlt_i
  have h2 : (firstAppearances p)[(firstAppearances p).idxOf p[j]] = p[j] :=
    List.getElem_idxOf hlt_j
  rw [← h1, ← h2]
  simp [hidx]

theorem toRGW_eq_of_sameKernel {p : List A} {q : List B} (hlen : p.length = q.length)
    (hker : ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length),
      p[i] = p[j] ↔ q[i]'(hi.trans_eq hlen) = q[j]'(hj.trans_eq hlen)) :
    toRGW p = toRGW q := by
  by_cases hp : p = []
  · subst hp
    have hq : q = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hq
    rfl
  · have hpos : 0 < p.length := List.length_pos_of_ne_nil hp
    let g : A → B := fun a ↦
      if h : p.idxOf a < q.length then q[p.idxOf a] else q[0]'(hpos.trans_eq hlen)
    have hmap : p.map g = q := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_map]
      have hi : i < p.length := by simpa using hi1
      have hidx_lt : p.idxOf p[i] < p.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
      have hidx_q : p.idxOf p[i] < q.length := hidx_lt.trans_eq hlen
      have heq_p : p[p.idxOf p[i]] = p[i] := List.getElem_idxOf hidx_lt
      have heq_q : q[p.idxOf p[i]]'hidx_q = q[i]'hi2 :=
        (hker (p.idxOf p[i]) i hidx_lt hi).mp heq_p
      simpa [g, hidx_q] using heq_q
    have hinj : Set.InjOn g { x | x ∈ p } := by
      intro x hx y hy hgxy
      have hx_lt : p.idxOf x < p.length := List.idxOf_lt_length_of_mem hx
      have hy_lt : p.idxOf y < p.length := List.idxOf_lt_length_of_mem hy
      have hxq : p.idxOf x < q.length := hx_lt.trans_eq hlen
      have hyq : p.idxOf y < q.length := hy_lt.trans_eq hlen
      have hq_eq : q[p.idxOf x]'hxq = q[p.idxOf y]'hyq := by
        simpa [g, hxq, hyq] using hgxy
      have hp_eq : p[p.idxOf x] = p[p.idxOf y] :=
        (hker (p.idxOf x) (p.idxOf y) hx_lt hy_lt).mpr hq_eq
      rwa [List.getElem_idxOf hx_lt, List.getElem_idxOf hy_lt] at hp_eq
    rw [← hmap, toRGW_map_injOn hinj]

end AlphabetsAndRGW

section SetoidAndFinpartitionBridges

/-- Over an infinite alphabet `A`, equivalence classes of set-partition words `List A` modulo
`WordEquiv` are in canonical bijection with restricted growth words `{ r : List ℕ // IsRGW r }`. -/
noncomputable def quotientWordEquivRGW (A : Type*) [DecidableEq A] [Infinite A] :
    Quotient (wordEquivSetoid A) ≃ { r : List ℕ // IsRGW r } where
  toFun := Quotient.lift (fun p ↦ ⟨toRGW p, isRGW_toRGW p⟩) fun _ _ h ↦
    Subtype.ext (toRGW_eq_of_wordEquiv h)
  invFun r := Quotient.mk (wordEquivSetoid A) (r.1.map (Infinite.natEmbedding A))
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun p ↦ ?_
    apply Quotient.sound
    change WordEquiv (List.map (Infinite.natEmbedding A) (toRGW p)) p
    rw [wordEquiv_iff_toRGW_eq, toRGW_map_injective (Infinite.natEmbedding A).injective,
      isRGW_toRGW p]
  right_inv := by
    rintro ⟨r, hr⟩
    ext1
    change toRGW (r.map (Infinite.natEmbedding A)) = r
    rw [toRGW_map_injective (Infinite.natEmbedding A).injective, hr]

/-- Canonical bijection between restricted growth words of length `L` and `Setoid (Fin L)`. -/
noncomputable def rgwEquivSetoid (L : ℕ) :
    { r : List ℕ // IsRGW r ∧ r.length = L } ≃ Setoid (Fin L) where
  toFun r := setoidOfWord r.1 r.2.2
  invFun s :=
    let w : List (Quotient s) := List.ofFn fun i : Fin L ↦ Quotient.mk s i
    ⟨@toRGW (Quotient s) (Classical.decEq _) w,
      @isRGW_toRGW (Quotient s) (Classical.decEq _) w, by simp [w]⟩
  left_inv := by
    rintro ⟨r, hr_rgw, hr_len⟩
    ext1
    let s := setoidOfWord r hr_len
    let w : List (Quotient s) := List.ofFn fun i : Fin L ↦ Quotient.mk s i
    have hlen_wr : w.length = r.length := by simp [w, hr_len]
    have hker : @toRGW (Quotient s) (Classical.decEq _) w = toRGW r := by
      refine @toRGW_eq_of_sameKernel (Quotient s) ℕ (Classical.decEq _) inferInstance w r
        hlen_wr fun i j hi hj ↦ ?_
      have hiL : i < L := by simpa [w] using hi
      have hjL : j < L := by simpa [w] using hj
      simp only [w, List.getElem_ofFn, Quotient.eq]
      rfl
    exact hker.trans hr_rgw
  right_inv := by
    intro s
    let w : List (Quotient s) := List.ofFn fun i : Fin L ↦ Quotient.mk s i
    ext i j
    have hiw : i.1 < w.length := by simp [w]
    have hjw : j.1 < w.length := by simp [w]
    change (@toRGW (Quotient s) (Classical.decEq _) w)[i.1]'_ =
      (@toRGW (Quotient s) (Classical.decEq _) w)[j.1]'_ ↔ s.r i j
    have hw_eq :
        (@toRGW (Quotient s) (Classical.decEq _) w)[i.1]'(by simpa using hiw) =
          (@toRGW (Quotient s) (Classical.decEq _) w)[j.1]'(by simpa using hjw) ↔
        w[i.1]'hiw = w[j.1]'hjw :=
      @toRGW_getElem_eq_iff (Quotient s) (Classical.decEq _) w i.1 j.1 hiw hjw
    rw [hw_eq]
    simp [w, Quotient.eq]

/-- Helper converting a word of length `L` into its induced `Finpartition` of `Finset.univ`. -/
noncomputable def finpartitionOfWord {A : Type*} {L : ℕ} (p : List A) (hp : p.length = L) :
    Finpartition (Finset.univ : Finset (Fin L)) := by
  classical
  exact Finpartition.ofSetoid (setoidOfWord p hp)

/-- Canonical bijection between restricted growth words of length `L` and Mathlib's
`Finpartition (Finset.univ : Finset (Fin L))`. -/
noncomputable def rgwEquivFinpartition (L : ℕ) :
    { r : List ℕ // IsRGW r ∧ r.length = L } ≃ Finpartition (Finset.univ : Finset (Fin L)) where
  toFun r := finpartitionOfWord r.1 r.2.2
  invFun P :=
    let w : List (Finset (Fin L)) := List.ofFn fun i : Fin L ↦ P.part i
    ⟨toRGW w, isRGW_toRGW w, by simp [w]⟩
  left_inv := by
    classical
    rintro ⟨r, hr_rgw, hr_len⟩
    ext1
    let P := finpartitionOfWord r hr_len
    let w : List (Finset (Fin L)) := List.ofFn fun i : Fin L ↦ P.part i
    have hker : toRGW w = toRGW r := by
      refine toRGW_eq_of_sameKernel (by simp [w, hr_len]) fun i j hi hj ↦ ?_
      have hiL : i < L := by simpa [w] using hi
      have hjL : j < L := by simpa [w] using hj
      simp only [w, List.getElem_ofFn]
      let i' : Fin L := ⟨i, hiL⟩
      let j' : Fin L := ⟨j, hjL⟩
      refine ⟨fun hpart ↦ ?_, fun heq ↦ ?_⟩
      · have hj_mem : j' ∈ P.part i' := by
          rw [hpart]
          exact P.mem_part (Finset.mem_univ j')
        have hj_mem' :
            j' ∈ (Finpartition.ofSetoid (setoidOfWord r hr_len)).part i' := by
          simpa [P, finpartitionOfWord] using hj_mem
        exact Finpartition.mem_part_ofSetoid_iff_rel.mp hj_mem'
      · ext k
        change k ∈ P.part i' ↔ k ∈ P.part j'
        have hp_eq : P = Finpartition.ofSetoid (setoidOfWord r hr_len) := by
          simp [P, finpartitionOfWord]
        rw [hp_eq, Finpartition.mem_part_ofSetoid_iff_rel, Finpartition.mem_part_ofSetoid_iff_rel]
        change r[i]'(hiL.trans_eq hr_len.symm) = r[k.1]'(k.2.trans_eq hr_len.symm) ↔
          r[j]'(hjL.trans_eq hr_len.symm) = r[k.1]'(k.2.trans_eq hr_len.symm)
        rw [heq]
    exact hker.trans hr_rgw
  right_inv := by
    classical
    intro P
    let w : List (Finset (Fin L)) := List.ofFn fun i : Fin L ↦ P.part i
    let r := toRGW w
    have hr_len : r.length = L := by simp [r, w]
    let Q := finpartitionOfWord r hr_len
    change Q = P
    have hpart_eq : ∀ i : Fin L, Q.part i = P.part i := by
      intro i
      ext j
      have hq_eq : Q = Finpartition.ofSetoid (setoidOfWord r hr_len) := by
        simp [Q, finpartitionOfWord]
      rw [hq_eq, Finpartition.mem_part_ofSetoid_iff_rel]
      change r[i.1]'(i.2.trans_eq hr_len.symm) = r[j.1]'(j.2.trans_eq hr_len.symm) ↔
        j ∈ P.part i
      have hiw : i.1 < w.length := by simp [w]
      have hjw : j.1 < w.length := by simp [w]
      rw [toRGW_getElem_eq_iff w hiw hjw]
      simp only [w, List.getElem_ofFn]
      refine ⟨fun h ↦ ?_, fun hj ↦ ?_⟩
      · rw [h]
        exact P.mem_part (Finset.mem_univ j)
      · exact (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ i)) hj).symm
    ext t
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts ht
      have hQP : t = Q.part i := (Q.part_eq_of_mem ht hi).symm
      rw [hQP, hpart_eq i]
      exact P.part_mem.mpr (Finset.mem_univ i)
    · obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts ht
      have hPQ : t = P.part i := (P.part_eq_of_mem ht hi).symm
      rw [hPQ, ← hpart_eq i]
      exact Q.part_mem.mpr (Finset.mem_univ i)

end SetoidAndFinpartitionBridges

section GeneralClumpingAndIndices

variable {A B : Type*}

/-- 1-indexed occurrence set $\mathrm{ind}_p(S) = \{i \in \{1, \dots, |p|\} \mid p_i \in S\}$
(`nutsandbolts.tex`, line 1). -/
noncomputable def indSet (p : List A) (S : Set A) : Finset ℕ :=
  ((Finset.univ : Finset (Fin p.length)).filter
    fun i ↦ @decide (p[i.1] ∈ S) (Classical.propDecidable _)).map
    ⟨fun i : Fin p.length ↦ i.1 + 1, fun i j hij ↦ Fin.ext (Nat.succ.inj hij)⟩

theorem mem_indSet_iff (p : List A) (S : Set A) (k : ℕ) :
    k ∈ indSet p S ↔ ∃ (h1 : 1 ≤ k) (h2 : k ≤ p.length), p[k - 1]'(by omega) ∈ S := by
  simp only [indSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨idx, hidx⟩, hmem, heq⟩
    have hk_eq : idx + 1 = k := heq
    subst hk_eq
    exact ⟨by omega, by omega, hmem⟩
  · rintro ⟨h1, h2, hmem⟩
    refine ⟨⟨k - 1, by omega⟩, hmem, ?_⟩
    change (k - 1) + 1 = k
    omega

/-- The $i$-th smallest element $\mathrm{ind}_p^i(S)$ (1-indexed in `i`) of $\mathrm{ind}_p(S)$
(`nutsandbolts.tex`, line 1). Returns `0` when `i = 0` or `|ind_p(S)| < i`. -/
noncomputable def indNth (p : List A) (S : Set A) (i : ℕ) : ℕ :=
  if i = 0 then 0 else ((indSet p S).sort (· ≤ ·)).getD (i - 1) 0

/-- An alphabet `a` is *clumped* in `p` (`nutsandbolts.tex`, line 1) if all occurrences of `a`
appear consecutively in `p`. -/
def IsClumped (p : List A) (a : A) : Prop :=
  ∀ i j k : Fin p.length, i < j → j < k → p[i.1] = a → p[k.1] = a → p[j.1] = a

theorem isClumped_of_not_mem {p : List A} {a : A} (ha : a ∉ p) : IsClumped p a := by
  intro i _ _ _ _ hi _
  exact absurd (hi ▸ List.getElem_mem i.2) ha

theorem isClumped_iff_exists_replicate {p : List A} {a : A} :
    IsClumped p a ↔
      ∃ u v : List A, ∃ k : ℕ, a ∉ u ∧ a ∉ v ∧ p = u ++ List.replicate k a ++ v := by
  classical
  refine ⟨?_, ?_⟩
  · induction p with
    | nil =>
      intro _
      exact ⟨[], [], 0, by simp, by simp, rfl⟩
    | cons x xs ih =>
      intro hcl
      have hxs : IsClumped xs a := by
        intro i j k hij hjk hi hk
        exact hcl i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hij)
          (Fin.succ_lt_succ_iff.mpr hjk) hi hk
      obtain ⟨u, v, k, hau, hav, rfl⟩ := ih hxs
      by_cases hxa : x = a
      · subst hxa
        by_cases hk : k = 0
        · subst hk
          refine ⟨[], u ++ v, 1, by simp, by simp [hau, hav], ?_⟩
          simp
        · by_cases hu : u = []
          · subst hu
            refine ⟨[], v, k + 1, by simp, hav, ?_⟩
            simp [List.replicate_succ]
          · exfalso
            have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
            have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
            let xs := u ++ List.replicate k x ++ v
            have hi_lt : 0 < (x :: xs).length := by simp
            have hj_lt : 1 < (x :: xs).length := by
              simp only [xs, List.length_cons, List.length_append, List.length_replicate]
              omega
            have hk_lt : u.length + 1 < (x :: xs).length := by
              simp only [xs, List.length_cons, List.length_append, List.length_replicate]
              omega
            let i0 : Fin (x :: xs).length := ⟨0, hi_lt⟩
            let j0 : Fin (x :: xs).length := ⟨1, hj_lt⟩
            let k0 : Fin (x :: xs).length := ⟨u.length + 1, hk_lt⟩
            have hij : i0 < j0 := by
              change (0 : ℕ) < 1
              omega
            have hjk : j0 < k0 := by
              change (1 : ℕ) < u.length + 1
              omega
            have hk_eq : (x :: xs)[k0.1]'hk_lt = x := by
              have hlt1 : u.length < (u ++ List.replicate k x).length := by
                simp only [List.length_append, List.length_replicate]
                omega
              change ((u ++ List.replicate k x) ++ v)[u.length]'_ = x
              rw [List.getElem_append_left hlt1, List.getElem_append_right (le_refl u.length)]
              simp
            have hj_eq : (x :: xs)[j0.1]'hj_lt = x :=
              hcl i0 j0 k0 hij hjk rfl hk_eq
            have hj_mem : (x :: xs)[j0.1]'hj_lt ∈ u := by
              have hlt1 : 0 < (u ++ List.replicate k x).length := by
                simp only [List.length_append, List.length_replicate]
                omega
              change ((u ++ List.replicate k x) ++ v)[0]'_ ∈ u
              rw [List.getElem_append_left hlt1, List.getElem_append_left hu_pos]
              exact List.getElem_mem hu_pos
            exact hau (hj_eq ▸ hj_mem)
      · refine ⟨x :: u, v, k, ?_, hav, by simp⟩
        rw [List.mem_cons, not_or]
        exact ⟨Ne.symm hxa, hau⟩
  · rintro ⟨u, v, k, hau, hav, rfl⟩ i j r hij hjk hi hr
    have hi_ge : u.length ≤ i.1 := by
      by_contra hlt_not
      have hlt : i.1 < u.length := Nat.lt_of_not_ge hlt_not
      have hlt1 : i.1 < (u ++ List.replicate k a).length := by
        simp only [List.length_append, List.length_replicate]
        omega
      have hi' : ((u ++ List.replicate k a) ++ v)[i.1]'i.2 = a := hi
      rw [List.getElem_append_left hlt1, List.getElem_append_left hlt] at hi'
      exact hau (hi' ▸ List.getElem_mem hlt)
    have hr_lt : r.1 < u.length + k := by
      by_contra hge_not
      have hge : u.length + k ≤ r.1 := Nat.le_of_not_lt hge_not
      have hlen_rep : (u ++ List.replicate k a).length ≤ r.1 := by
        simp only [List.length_append, List.length_replicate]
        exact hge
      have hr' : ((u ++ List.replicate k a) ++ v)[r.1]'r.2 = a := hr
      rw [List.getElem_append_right hlen_rep] at hr'
      exact hav (hr' ▸ List.getElem_mem _)
    have hj_ge : u.length ≤ j.1 := le_trans hi_ge (le_of_lt hij)
    have hj_lt : j.1 < (u ++ List.replicate k a).length := by
      simp only [List.length_append, List.length_replicate]
      exact lt_trans hjk hr_lt
    rw [List.getElem_append_left hj_lt, List.getElem_append_right hj_ge]
    simp

/-- A set-partition word `p` is *sorted* (`introduction.tex`, line 68) if all occurrences of each
letter appear consecutively in `p`. -/
def IsSorted (p : List A) : Prop :=
  ∀ a ∈ p, IsClumped p a

@[simp]
theorem isSorted_nil : IsSorted ([] : List A) := by
  simp [IsSorted]

@[simp]
theorem isSorted_singleton (a : A) : IsSorted [a] := by
  intro x _ i j k hij hjk _ _
  have hij' : i.1 < j.1 := hij
  have hjk' : j.1 < k.1 := hjk
  have hk2 : k.1 < 1 := k.2
  omega

theorem IsSorted.filter {p : List A} (hp : IsSorted p) (q : A → Bool) :
    IsSorted (p.filter q) := by
  intro a ha
  rw [isClumped_iff_exists_replicate]
  have ha_p : a ∈ p := List.mem_of_mem_filter ha
  have hqa : q a = true := (List.mem_filter.mp ha).2
  obtain ⟨u, v, k, hau, hav, rfl⟩ := isClumped_iff_exists_replicate.mp (hp a ha_p)
  refine ⟨u.filter q, v.filter q, k, ?_, ?_, ?_⟩
  · intro h
    exact hau (List.mem_of_mem_filter h)
  · intro h
    exact hav (List.mem_of_mem_filter h)
  · simp [List.filter_append, hqa]

theorem isClumped_map_injective {f : A → B} (hf : Function.Injective f) (p : List A) (a : A) :
    IsClumped (p.map f) (f a) ↔ IsClumped p a := by
  simp only [IsClumped]
  refine ⟨fun h i j k hij hjk hi hk ↦ ?_, fun h i j k hij hjk hi hk ↦ ?_⟩
  · apply hf
    let i' : Fin (p.map f).length := ⟨i.1, by simp [i.2]⟩
    let j' : Fin (p.map f).length := ⟨j.1, by simp [j.2]⟩
    let k' : Fin (p.map f).length := ⟨k.1, by simp [k.2]⟩
    have hj := h i' j' k' hij hjk (by simpa [i'] using congrArg f hi)
      (by simpa [k'] using congrArg f hk)
    simpa [j'] using hj
  · let i' : Fin p.length := ⟨i.1, by simpa using i.2⟩
    let j' : Fin p.length := ⟨j.1, by simpa using j.2⟩
    let k' : Fin p.length := ⟨k.1, by simpa using k.2⟩
    have hi' : p[i'.1] = a := hf (by simpa [i'] using hi)
    have hk' : p[k'.1] = a := hf (by simpa [k'] using hk)
    have hj' : p[j'.1] = a := h i' j' k' hij hjk hi' hk'
    simpa [j'] using congrArg f hj'

theorem isSorted_map_injective {f : A → B} (hf : Function.Injective f) (p : List A) :
    IsSorted (p.map f) ↔ IsSorted p := by
  simp only [IsSorted, List.mem_map]
  refine ⟨fun h a ha ↦ (isClumped_map_injective hf p a).mp (h (f a) ⟨a, ha, rfl⟩), ?_⟩
  rintro h _ ⟨a, ha, rfl⟩
  exact (isClumped_map_injective hf p a).mpr (h a ha)

end GeneralClumpingAndIndices

section DecidableClumpingAndTruncation

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- 1-indexed occurrence set $\mathrm{ind}_p(a)$ of a single alphabet `a` (`nutsandbolts.tex`,
line 1), defined computably without classical choice. -/
def indSingleton (p : List A) (a : A) : Finset ℕ :=
  ((Finset.univ : Finset (Fin p.length)).filter fun i ↦ p[i.1] = a).map
    ⟨fun i : Fin p.length ↦ i.1 + 1, fun i j hij ↦ Fin.ext (Nat.succ.inj hij)⟩

@[simp]
theorem indSingleton_eq_indSet (p : List A) (a : A) :
    indSet p ({a} : Set A) = indSingleton p a := by
  ext k
  simp only [indSet, indSingleton, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_singleton_iff, decide_eq_true_eq]

theorem mem_indSingleton_iff (p : List A) (a : A) (k : ℕ) :
    k ∈ indSingleton p a ↔ ∃ (h1 : 1 ≤ k) (h2 : k ≤ p.length), p[k - 1]'(by omega) = a := by
  rw [← indSingleton_eq_indSet]
  simpa using mem_indSet_iff p ({a} : Set A) k

@[simp]
theorem card_indSingleton (p : List A) (a : A) :
    (indSingleton p a).card = p.count a := by
  induction p with
  | nil =>
    simp [indSingleton]
  | cons x xs ih =>
    rw [List.count_cons, ← ih]
    simp only [indSingleton, Finset.card_map]
    rw [Fin.univ_succ, Finset.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [Fin.val_zero, List.getElem_cons_zero, ↓reduceIte, Finset.card_cons,
        beq_self_eq_true]
      rw [Finset.filter_map, Finset.card_map]
      rfl
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [Fin.val_zero, List.getElem_cons_zero, hxa, ↓reduceIte, hbeq, Bool.false_eq_true,
        Nat.add_zero]
      rw [Finset.filter_map, Finset.card_map]
      rfl

/-- Computable specialization $\mathrm{ind}_p^i(a)$ for a singleton set $\{a\}$. -/
def indSingletonNth (p : List A) (a : A) (i : ℕ) : ℕ :=
  if i = 0 then 0 else ((indSingleton p a).sort (· ≤ ·)).getD (i - 1) 0

theorem indSingletonNth_def (p : List A) (a : A) (i : ℕ) :
    indSingletonNth p a i =
      if i = 0 then 0 else ((indSingleton p a).sort (· ≤ ·)).getD (i - 1) 0 := rfl

@[simp]
theorem indNth_singleton (p : List A) (a : A) (i : ℕ) :
    indNth p ({a} : Set A) i = indSingletonNth p a i := by
  simp [indNth, indSingletonNth]

/-- Maximum alphabet multiplicity $\mathrm{mcount}(p) = \max_{a \in A} |\mathrm{ind}_p(a)|$
(`nutsandbolts.tex`, line 1). -/
def mcount (p : List A) : ℕ :=
  p.toFinset.sup fun a ↦ (indSingleton p a).card

@[simp]
theorem mcount_nil : mcount ([] : List A) = 0 := rfl

theorem count_le_mcount (p : List A) (a : A) : p.count a ≤ mcount p := by
  by_cases ha : a ∈ p
  · have hmem : a ∈ p.toFinset := List.mem_toFinset.mpr ha
    have hsup := Finset.le_sup (f := fun x ↦ (indSingleton p x).card) hmem
    simpa [mcount] using hsup
  · simp [List.count_eq_zero_of_not_mem ha]

theorem mcount_le_iff (p : List A) (m : ℕ) :
    mcount p ≤ m ↔ ∀ a : A, (indSingleton p a).card ≤ m := by
  simp only [mcount, Finset.sup_le_iff, List.mem_toFinset]
  refine ⟨fun h a ↦ ?_, fun h a _ ↦ h a⟩
  by_cases ha : a ∈ p
  · exact h a ha
  · simp [List.count_eq_zero_of_not_mem ha]

theorem mcount_map_injective {f : A → B} (hf : Function.Injective f) (p : List A) :
    mcount (p.map f) = mcount p := by
  apply le_antisymm
  · rw [mcount_le_iff]
    intro b
    by_cases hb : b ∈ p.map f
    · rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
      rw [card_indSingleton, List.count_map_of_injective p f hf]
      exact count_le_mcount p a
    · rw [card_indSingleton, List.count_eq_zero_of_not_mem hb]
      exact Nat.zero_le _
  · rw [mcount_le_iff]
    intro a
    rw [card_indSingleton, ← List.count_map_of_injective p f hf]
    exact count_le_mcount (p.map f) (f a)

/-- Two distinct alphabets `aj, ak ∈ p` with multiplicity `2` each are *crossing* in `p`
(`nutsandbolts.tex`, line 1) if one of `ind_p(aj)` or `ind_p(ak)` equals
`{ind_p^1({aj, ak}), ind_p^3({aj, ak})}`. -/
def IsCrossing (p : List A) (aj ak : A) : Prop :=
  aj ∈ p ∧ ak ∈ p ∧ aj ≠ ak ∧
    (indSingleton p aj).card = 2 ∧ (indSingleton p ak).card = 2 ∧
    (indSingleton p aj = {indNth p ({aj, ak} : Set A) 1, indNth p ({aj, ak} : Set A) 3} ∨
     indSingleton p ak = {indNth p ({aj, ak} : Set A) 1, indNth p ({aj, ak} : Set A) 3})

instance instDecidableIsClumped (p : List A) (a : A) : Decidable (IsClumped p a) := by
  unfold IsClumped
  infer_instance

instance instDecidableIsSorted (p : List A) : Decidable (IsSorted p) := by
  unfold IsSorted
  infer_instance

theorem isClumped_of_count_le_one {p : List A} {a : A} (hc : p.count a ≤ 1) :
    IsClumped p a := by
  intro i j k hij hjk hi hk
  have hik : i.1 < k.1 := lt_trans hij hjk
  have hsub : ({i, k} : Finset (Fin p.length)) ⊆
      (Finset.univ : Finset (Fin p.length)).filter (fun idx ↦ p[idx.1] = a) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxk
    · simp [hi]
    · rw [Finset.mem_singleton.mp hxk]
      simp [hk]
  have hcard2 :
      2 ≤ ((Finset.univ : Finset (Fin p.length)).filter (fun idx ↦ p[idx.1] = a)).card := by
    have hne : i ≠ k := fun h ↦ Nat.ne_of_lt hik (congrArg Fin.val h)
    calc 2 = ({i, k} : Finset (Fin p.length)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have heq : ((Finset.univ : Finset (Fin p.length)).filter (fun idx ↦ p[idx.1] = a)).card =
      (indSingleton p a).card := by
    simp [indSingleton]
  rw [heq, card_indSingleton] at hcard2
  omega

/-- Number of clumped alphabets $C(p)$ in `p` (`nutsandbolts.tex`, line 3). -/
def clumpedCount (p : List A) : ℕ :=
  (p.toFinset.filter fun a ↦ IsClumped p a).card

theorem clumpedCount_def (p : List A) :
    clumpedCount p = (p.toFinset.filter fun a ↦ IsClumped p a).card := rfl

@[simp]
theorem clumpedCount_nil : clumpedCount ([] : List A) = 0 := rfl

theorem clumpedCount_le_numAlphabets (p : List A) : clumpedCount p ≤ numAlphabets p :=
  Finset.card_filter_le _ _

/-- `p` is sorted if and only if $C(p) = N(p)$ (`nutsandbolts.tex`, line 3). -/
theorem isSorted_iff_clumpedCount_eq_numAlphabets (p : List A) :
    IsSorted p ↔ clumpedCount p = numAlphabets p := by
  simp only [IsSorted, clumpedCount, numAlphabets]
  rw [Finset.card_filter_eq_iff]
  simp only [List.mem_toFinset]

/-- Leftmost alphabet $\mathrm{nc}(p)$ in `p` that is not clumped in `p` (`nutsandbolts.tex`,
line 3), returned as `Option A` (`none` iff `p` is sorted). -/
def leftmostNonClumped (p : List A) : Option A :=
  p.find? fun a ↦ !decide (IsClumped p a)

theorem leftmostNonClumped_def (p : List A) :
    leftmostNonClumped p = (p.find? fun a ↦ !decide (IsClumped p a)) := rfl

theorem leftmostNonClumped_eq_none_iff (p : List A) :
    leftmostNonClumped p = none ↔ IsSorted p := by
  simp [leftmostNonClumped, List.find?_eq_none, IsSorted]

theorem exists_leftmostNonClumped_of_not_isSorted {p : List A} (h : ¬ IsSorted p) :
    ∃ a : A, leftmostNonClumped p = some a ∧ a ∈ p ∧ ¬ IsClumped p a := by
  cases hfind : leftmostNonClumped p with
  | none =>
    exact absurd ((leftmostNonClumped_eq_none_iff p).mp hfind) h
  | some a =>
    have hfind' : (p.find? fun x ↦ !decide (IsClumped p x)) = some a := hfind
    have hmem : a ∈ p := List.mem_of_find?_eq_some hfind'
    have hprop : (!decide (IsClumped p a)) = true :=
      List.find?_some (p := fun x ↦ !decide (IsClumped p x)) hfind'
    exact ⟨a, rfl, hmem, by simpa using hprop⟩

theorem clumpedCount_map_injective {f : A → B} (hf : Function.Injective f) (p : List A) :
    clumpedCount (p.map f) = clumpedCount p := by
  simp only [clumpedCount, toFinset_map_eq_image]
  have hfilt :
      (p.toFinset.image f).filter (fun b ↦ IsClumped (p.map f) b) =
        (p.toFinset.filter (fun a ↦ IsClumped p a)).image f := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a, ha, rfl⟩, hcl⟩
      exact ⟨a, ⟨ha, (isClumped_map_injective hf p a).mp hcl⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hcl⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (isClumped_map_injective hf p a).mpr hcl⟩
  rw [hfilt, Finset.card_image_of_injective _ hf]

/-- Truncation $\mathrm{trunc}(p)$ (`nutsandbolts.tex`, line 3), replacing every maximal contiguous
run $a^\ell$ ($\ell > 0$) by a single letter $a$. -/
def trunc : List A → List A
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then trunc (b :: rest) else a :: trunc (b :: rest)

@[simp]
theorem trunc_nil : trunc ([] : List A) = [] := rfl

@[simp]
theorem trunc_singleton (a : A) : trunc [a] = [a] := rfl

theorem trunc_cons_cons (a b : A) (rest : List A) :
    trunc (a :: b :: rest) = if a = b then trunc (b :: rest) else a :: trunc (b :: rest) := rfl

@[simp]
theorem trunc_eq_nil_iff {p : List A} : trunc p = [] ↔ p = [] := by
  induction p with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b rest =>
      by_cases hab : a = b
      · simp [trunc_cons_cons, hab, ih]
      · simp [trunc_cons_cons, hab]

theorem head_trunc {a : A} {xs : List A} :
    (trunc (a :: xs)).head? = some a := by
  induction xs generalizing a with
  | nil => simp
  | cons b rest ih =>
    by_cases hab : a = b
    · subst hab
      simpa [trunc_cons_cons] using ih
    · simp [trunc_cons_cons, hab]

theorem getLast_trunc {p : List A} (hp : p ≠ []) :
    (trunc p).getLast? = p.getLast? := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b rest =>
      have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
      by_cases hab : a = b
      · simp only [trunc_cons_cons, hab, ↓reduceIte, ih hne, List.getLast?_cons_cons]
      · have htr_ne : trunc (b :: rest) ≠ [] := by simp
        cases htr : trunc (b :: rest) with
        | nil => exact absurd htr htr_ne
        | cons c cs =>
          have ih' := ih hne
          rw [htr] at ih'
          simp only [trunc_cons_cons, hab, ↓reduceIte, htr, List.getLast?_cons_cons]
          exact ih'

@[simp]
theorem mem_trunc {p : List A} {a : A} : a ∈ trunc p ↔ a ∈ p := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y rest =>
      by_cases hxy : x = y
      · subst hxy
        simp [trunc_cons_cons, ih]
      · simp [trunc_cons_cons, hxy, ih]

@[simp]
theorem trunc_replicate_pos {k : ℕ} (hk : 0 < k) (a : A) :
    trunc (List.replicate k a) = [a] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm : 0 < m + 1 := Nat.succ_pos m
    change trunc (a :: a :: List.replicate m a) = [a]
    simp only [trunc_cons_cons, ↓reduceIte]
    exact ih hm

theorem trunc_cons_eq_of_head {a : A} {p : List A} (hp : p.head? = some a) :
    trunc (a :: p) = trunc p := by
  cases p with
  | nil => simp at hp
  | cons b rest =>
    simp only [List.head?_cons, Option.some.injEq] at hp
    subst hp
    simp [trunc_cons_cons]

theorem trunc_cons_of_head_ne {a : A} {p : List A} (hp : p.head? ≠ some a) :
    trunc (a :: p) = a :: trunc p := by
  cases p with
  | nil => rfl
  | cons b rest =>
    have hab : a ≠ b := fun h ↦ hp (by simp [h])
    simp [trunc_cons_cons, hab]

@[simp]
theorem trunc_trunc (p : List A) : trunc (trunc p) = trunc p := by
  induction p with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      by_cases hab : a = b
      · simp [trunc_cons_cons, hab, ih]
      · simp only [trunc_cons_cons, hab, ↓reduceIte]
        have hhd : (trunc (b :: rest)).head? ≠ some a := by
          rw [head_trunc]
          exact fun h ↦ hab (Option.some.inj h).symm
        rw [trunc_cons_of_head_ne hhd, ih]

theorem trunc_append_of_disjoint_boundary (u v : List A)
    (h : ∀ a, u.getLast? = some a → v.head? ≠ some a) :
    trunc (u ++ v) = trunc u ++ trunc v := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [trunc_singleton, List.singleton_append]
      exact trunc_cons_of_head_ne (h x rfl)
    | cons y rest =>
      have h' : ∀ a, (y :: rest).getLast? = some a → v.head? ≠ some a := by
        intro a ha
        exact h a (by simpa using ha)
      by_cases hxy : x = y
      · simp only [List.cons_append, trunc_cons_cons, hxy, ↓reduceIte]
        exact ih h'
      · simp only [List.cons_append, trunc_cons_cons, hxy, ↓reduceIte]
        exact congrArg (x :: ·) (ih h')

theorem trunc_append_trunc_right (u v : List A) :
    trunc (u ++ trunc v) = trunc (u ++ v) := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases v with
      | nil => rfl
      | cons y ys =>
        by_cases hxy : x = y
        · subst hxy
          rw [List.singleton_append, List.singleton_append,
            trunc_cons_eq_of_head head_trunc, trunc_cons_cons]
          simp
        · have hhd : (trunc (y :: ys)).head? ≠ some x := by
            rw [head_trunc]
            exact fun h ↦ hxy (Option.some.inj h).symm
          rw [List.singleton_append, List.singleton_append,
            trunc_cons_of_head_ne hhd, trunc_cons_cons]
          simp [hxy]
    | cons y rest =>
      by_cases hxy : x = y
      · simp only [List.cons_append, trunc_cons_cons, hxy, ↓reduceIte]
        exact ih
      · simp only [List.cons_append, trunc_cons_cons, hxy, ↓reduceIte]
        exact congrArg (x :: ·) ih

theorem trunc_append_trunc_left (u v : List A) :
    trunc (trunc u ++ v) = trunc (u ++ v) := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y rest =>
      by_cases hxy : x = y
      · simp [trunc_cons_cons, hxy, ih]
      · have htr_ne : (trunc (y :: rest)).head? ≠ some x := by
          rw [head_trunc]
          exact fun h ↦ hxy (Option.some.inj h).symm
        have htr_app : (trunc (y :: rest) ++ v).head? ≠ some x := by
          cases htr : trunc (y :: rest) with
          | nil =>
            exact absurd (trunc_eq_nil_iff.mp htr) (List.cons_ne_nil y rest)
          | cons c cs =>
            rw [htr] at htr_ne
            simpa using htr_ne
        simp only [trunc_cons_cons, hxy, ↓reduceIte, List.cons_append]
        rw [trunc_cons_of_head_ne htr_app]
        exact congrArg (x :: ·) ih

theorem trunc_append_congr {u₁ u₂ v₁ v₂ : List A}
    (hu : trunc u₁ = trunc u₂) (hv : trunc v₁ = trunc v₂) :
    trunc (u₁ ++ v₁) = trunc (u₂ ++ v₂) := by
  rw [← trunc_append_trunc_left u₁ v₁, ← trunc_append_trunc_right (trunc u₁) v₁,
    hu, hv, trunc_append_trunc_right, trunc_append_trunc_left]

theorem adj_ne_trunc (p : List A) : (trunc p).IsChain (· ≠ ·) := by
  induction p with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b rest =>
      by_cases hab : a = b
      · simp [trunc_cons_cons, hab, ih]
      · simp only [trunc_cons_cons, hab, ↓reduceIte]
        cases htr : trunc (b :: rest) with
        | nil => simp
        | cons c cs =>
          have hhead : some c = some b := by
            have hh := head_trunc (a := b) (xs := rest)
            rwa [htr] at hh
          have hcb : c = b := Option.some.inj hhead
          rw [htr] at ih
          exact List.IsChain.cons_cons (hcb ▸ hab) ih

/-- A word `p` is sorted if and only if its truncation `trunc p` has no duplicate letters. -/
theorem isSorted_iff_nodup_trunc (p : List A) : IsSorted p ↔ (trunc p).Nodup := by
  induction p with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b rest =>
      by_cases hab : a = b
      · subst hab
        simp only [trunc_cons_cons, ↓reduceIte, ← ih]
        refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
        · have hx' : x ∈ a :: a :: rest := List.mem_cons_of_mem a hx
          have hcl := h x hx'
          intro i j k hij hjk hi hk
          exact hcl i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hij)
            (Fin.succ_lt_succ_iff.mpr hjk) hi hk
        · rw [isClumped_iff_exists_replicate]
          by_cases hxa : x = a
          · subst hxa
            obtain ⟨u, v, k, hau, hav, hrep⟩ :=
              isClumped_iff_exists_replicate.mp (h x List.mem_cons_self)
            cases u with
            | nil =>
              cases k with
              | zero =>
                simp only [List.nil_append, List.replicate_zero] at hrep
                exact absurd (hrep ▸ List.mem_cons_self) hav
              | succ m =>
                exact ⟨[], v, m + 2, by simp, hav, by simpa [List.replicate_succ] using hrep⟩
            | cons u0 us =>
              simp only [List.cons_append, List.cons.injEq] at hrep
              exact absurd (hrep.1 ▸ List.mem_cons_self) hau
          · have hx_sub : x ∈ a :: rest := by
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact absurd rfl hxa
              · exact hmem
            obtain ⟨u, v, k, hxu, hxv, hrep⟩ :=
              isClumped_iff_exists_replicate.mp (h x hx_sub)
            refine ⟨a :: u, v, k, ?_, hxv, by simp [hrep]⟩
            rw [List.mem_cons, not_or]
            exact ⟨hxa, hxu⟩
      · simp only [trunc_cons_cons, hab, ↓reduceIte]
        rw [List.nodup_cons, mem_trunc, ← ih]
        refine ⟨fun h ↦ ⟨?_, fun x hx ↦ ?_⟩, fun ⟨hanot, hxs⟩ x hx ↦ ?_⟩
        · intro ha_mem
          have hcl := h a List.mem_cons_self
          rcases List.mem_cons.mp ha_mem with rfl | ha_rest
          · exact hab rfl
          · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ha_rest
            let i0 : Fin (a :: b :: rest).length := ⟨0, by simp⟩
            let j0 : Fin (a :: b :: rest).length := ⟨1, by simp⟩
            let k0 : Fin (a :: b :: rest).length := ⟨idx + 2, by
              simp
              omega⟩
            have hlt1 : i0 < j0 := by
              change (0 : ℕ) < 1
              omega
            have hlt2 : j0 < k0 := by
              change (1 : ℕ) < idx + 2
              omega
            have hj_eq := hcl i0 j0 k0 hlt1 hlt2 rfl (by simpa [k0] using hget)
            exact hab hj_eq.symm
        · have hcl := h x (List.mem_cons_of_mem a hx)
          intro i j k hij hjk hi hk
          exact hcl i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hij)
            (Fin.succ_lt_succ_iff.mpr hjk) hi hk
        · rcases List.mem_cons.mp hx with rfl | hx_sub
          · rw [isClumped_iff_exists_replicate]
            exact ⟨[], b :: rest, 1, by simp, hanot, rfl⟩
          · have hxa : x ≠ a := fun h ↦ hanot (h ▸ hx_sub)
            rw [isClumped_iff_exists_replicate]
            obtain ⟨u, v, k, hxu, hxv, hrep⟩ :=
              isClumped_iff_exists_replicate.mp (hxs x hx_sub)
            refine ⟨a :: u, v, k, ?_, hxv, by simp [hrep]⟩
            rw [List.mem_cons, not_or]
            exact ⟨hxa, hxu⟩

end DecidableClumpingAndTruncation

section ConcretePrelimExamples

/-- Concrete verification of `nutsandbolts.tex` line 1:
for `p = [1, 2, 2, 3, 1, 1]`, `ind_p(1) = {1, 5, 6}` and `mcount [1, 2, 3, 1, 3] = 2`. -/
theorem prelim_example_ind_and_mcount :
    indSingleton [1, 2, 2, 3, 1, 1] 1 = ({1, 5, 6} : Finset ℕ) ∧
      mcount [1, 2, 3, 1, 3] = 2 := by
  decide

/-- Concrete verification of `nutsandbolts.tex` line 3:
for `p = [1, 1, 1, 2, 3, 4, 2, 4]`, `C(p) = 2`, `nc(p) = some 2`, and
`trunc [1, 1, 1, 2, 2, 1, 1, 3] = [1, 2, 1, 3]`. -/
theorem prelim_example_clumped_and_trunc :
    clumpedCount [1, 1, 1, 2, 3, 4, 2, 4] = 2 ∧
      leftmostNonClumped [1, 1, 1, 2, 3, 4, 2, 4] = some 2 ∧
      trunc [1, 1, 1, 2, 2, 1, 1, 3] = [1, 2, 1, 3] := by
  decide

end ConcretePrelimExamples

end Papers.arxiv_2403_05113
