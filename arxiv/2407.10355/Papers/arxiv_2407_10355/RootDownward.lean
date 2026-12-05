module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, "On state complexity for
   subword-closed languages", arXiv:2407.10355, https://arxiv.org/abs/2407.10355. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10355.Defs
public import Papers.arxiv_2407_10355.RootUpward
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Powerset

/-!
# Section 2.2 (Part 1): Downward-Closed Roots and `√(↓(W_n))`

Formalization of Section 2.2 (first half) of Jérôme Guyot, *On state complexity for
subword-closed languages* (`arXiv:2407.10355`, `main.tex:433-491`).

## Main definitions

- `IsConjugate`, `conjugateOf`, `cubeWord`: conjugates of a word and `W_n = V_n^3` (`main.tex:452`)
- `cyclicArc`: cyclic arcs of `V_n` parameterizing the proper quotients of `√(↓(W_n))`

## Main results

- `isDownwardClosed_rootLang`, `isDownwardClosed_starRootLang`: root operators preserve downward
  closedness (`main.tex:437`)
- `finite_quotientSet_sqrt_downClosure_singleton`: `√(↓(w))` has finitely many left quotients
- `mem_sqrt_downClosure_cubeWord_iff`: `x ∈ √(↓(W_n))` iff `x` is a subword of a conjugate of
  `V_n` (`main.tex:456`)
- `quotientComplexity_sqrt_downClosure_cubeWord`: `κ(√(↓(W_n))) = n^2 - n + 3` for `n ≥ 1`
  (`main.tex:471`)
-/

public section

namespace Papers.arxiv_2407_10355

open scoped List

variable {α : Type*}

/-! ### Downward closedness of root languages (`main.tex:437-450`) -/

/-- Proposition (`main.tex:437-450`), part 1: if `L` is downward closed, then `√[k]{L}` is
downward closed for every `k : ℕ` (in particular all `k > 0`). -/
theorem isDownwardClosed_rootLang {L : Language α} (hL : IsDownwardClosed L) (k : ℕ) :
    IsDownwardClosed (rootLang k L) := by
  rw [isDownwardClosed_iff]
  intro x y hxy hy
  rw [mem_rootLang] at hy ⊢
  exact isDownwardClosed_iff.mp hL (wordPow_sublist_of_sublist hxy k) hy

/-- Special case `k = 2`: if `L` is downward closed, then `√(L)` is downward closed. -/
theorem isDownwardClosed_sqrtLang {L : Language α} (hL : IsDownwardClosed L) :
    IsDownwardClosed (sqrtLang L) := by
  rw [isDownwardClosed_iff]
  intro x y hxy hy
  rw [mem_sqrtLang] at hy ⊢
  exact isDownwardClosed_iff.mp hL (hxy.append hxy) hy

/-- Proposition (`main.tex:437-450`), part 2: if `L` is downward closed, then `√[*]{L}` is
downward closed. -/
theorem isDownwardClosed_starRootLang {L : Language α} (hL : IsDownwardClosed L) :
    IsDownwardClosed (starRootLang L) := by
  rw [isDownwardClosed_iff]
  intro x y hxy hy
  rcases mem_starRootLang.mp hy with ⟨k, hk, hyk⟩
  exact mem_starRootLang.mpr
    ⟨k, hk, isDownwardClosed_iff.mp hL (wordPow_sublist_of_sublist hxy k) hyk⟩

/-- The downward closure of a single word is finite (being bounded by `w.sublists'`). -/
theorem finite_downClosure_singleton (w : List α) :
    (downClosure ({w} : Language α) : Set (List α)).Finite := by
  refine (List.finite_toSet w.sublists').subset ?_
  intro x hx
  exact List.mem_sublists'.mpr (mem_downClosure_singleton.mp hx)

/-- Every finite downward-closed language has finitely many left quotients. -/
theorem finite_quotientSet_of_isDownwardClosed_of_finite {L : Language α}
    (hL : IsDownwardClosed L) (hfin : (L : Set (List α)).Finite) :
    (quotientSet L).Finite := by
  refine hfin.powerset.subset ?_
  rintro Q hQ
  rcases mem_quotientSet.mp hQ with ⟨x, rfl⟩
  intro y hy
  have hy' : y ∈ L.leftQuotient x := hy
  rw [Language.mem_leftQuotient] at hy'
  exact isDownwardClosed_iff.mp hL (List.sublist_append_right x y) hy'

/-- `√(↓(w))` is finite for every word `w`. -/
theorem finite_sqrt_downClosure_singleton (w : List α) :
    (sqrtLang (downClosure ({w} : Language α)) : Set (List α)).Finite := by
  refine (finite_downClosure_singleton w).subset ?_
  intro x hx
  exact mem_downClosure_singleton.mpr
    ((List.sublist_append_left x x).trans (mem_downClosure_singleton.mp (mem_sqrtLang.mp hx)))

/-- `√(↓(w))` has finitely many left quotients for every word `w` (even over infinite alphabets). -/
theorem finite_quotientSet_sqrt_downClosure_singleton (w : List α) :
    (quotientSet (sqrtLang (downClosure ({w} : Language α)))).Finite :=
  finite_quotientSet_of_isDownwardClosed_of_finite
    (isDownwardClosed_sqrtLang (isDownwardClosed_downClosure _))
    (finite_sqrt_downClosure_singleton w)

/-! ### Conjugates and `W_n = V_n^3` (`main.tex:452-491`) -/

/-- `w` is a conjugate (cyclic shift) of `u` (`main.tex:454`). -/
def IsConjugate (u w : List α) : Prop :=
  ∃ v₁ v₂ : List α, v₁ ++ v₂ = u ∧ v₂ ++ v₁ = w

/-- Explicit characterization of `IsConjugate`. -/
theorem isConjugate_iff {u w : List α} :
    IsConjugate u w ↔ ∃ v₁ v₂ : List α, v₁ ++ v₂ = u ∧ v₂ ++ v₁ = w := by
  unfold IsConjugate
  rfl

/-- The `i`-th cyclic rotation of `V_n = distinctWord a`. -/
def conjugateOf {n : ℕ} (a : Fin n ↪ α) (i : ℕ) : List α :=
  (distinctWord a).drop i ++ (distinctWord a).take i

/-- `conjugateOf a i` is always a conjugate of `distinctWord a`. -/
theorem isConjugate_conjugateOf {n : ℕ} (a : Fin n ↪ α) (i : ℕ) :
    IsConjugate (distinctWord a) (conjugateOf a i) :=
  ⟨(distinctWord a).take i, (distinctWord a).drop i, List.take_append_drop i _, rfl⟩

/-- Length of a conjugate equals the length of the original word. -/
theorem IsConjugate.length_eq {u w : List α} (h : IsConjugate u w) : w.length = u.length := by
  rcases h with ⟨v₁, v₂, rfl, rfl⟩
  simp [Nat.add_comm]

/-- Example (`main.tex:454`): the five conjugates of `babar` (`[0, 1, 0, 1, 2]`). -/
theorem example_conjugate_babar :
    IsConjugate ([0, 1, 0, 1, 2] : List (Fin 3)) [1, 0, 1, 2, 0] ∧
      IsConjugate ([0, 1, 0, 1, 2] : List (Fin 3)) [0, 1, 2, 0, 1] ∧
      IsConjugate ([0, 1, 0, 1, 2] : List (Fin 3)) [1, 2, 0, 1, 0] ∧
      IsConjugate ([0, 1, 0, 1, 2] : List (Fin 3)) [2, 0, 1, 0, 1] := by
  refine ⟨⟨[0], [1, 0, 1, 2], rfl, rfl⟩, ⟨[0, 1], [0, 1, 2], rfl, rfl⟩,
    ⟨[0, 1, 0], [1, 2], rfl, rfl⟩, ⟨[0, 1, 0, 1], [2], rfl, rfl⟩⟩

/-- The word `W_n = V_n^3` (`main.tex:452`). -/
def cubeWord {n : ℕ} (a : Fin n ↪ α) : List α :=
  wordPow (distinctWord a) 3

/-- Helper: if `b :: y <+ v ++ b :: w` and `b ∉ v`, then `b :: y <+ b :: w`. -/
private theorem cons_sublist_append_of_not_mem {b : α} {y v w : List α}
    (h : b :: y <+ v ++ b :: w) (hb : b ∉ v) : b :: y <+ b :: w := by
  induction v with
  | nil => simpa using h
  | cons d v ih =>
    have hdb : d ≠ b := fun h' ↦ hb (h' ▸ List.mem_cons_self)
    have hbv : b ∉ v := fun h' ↦ hb (List.mem_cons_of_mem d h')
    rw [List.cons_append] at h
    cases h with
    | cons _ h' => exact ih h' hbv
    | cons_cons _ _ => exact absurd rfl hdb

/-- Helper: if `d :: t <+ b :: w`, then `t <+ w`. -/
private theorem tail_sublist_of_cons_sublist_cons {d b : α} {t w : List α}
    (h : d :: t <+ b :: w) : t <+ w := by
  cases h with
  | cons _ h' => exact (List.sublist_cons_self d t).trans h'
  | cons_cons _ h' => exact h'

/-- Proposition `subword_conjugate` (`main.tex:456-469`): `x ∈ √(↓(W_n))` iff `x` is a subword
of a conjugate of `V_n`. -/
theorem mem_sqrt_downClosure_cubeWord_iff {n : ℕ} (a : Fin n ↪ α) (x : List α) :
    x ∈ sqrtLang (downClosure ({cubeWord a} : Language α)) ↔
      ∃ c : List α, IsConjugate (distinctWord a) c ∧ x <+ c := by
  have hcube : cubeWord a = distinctWord a ++ distinctWord a ++ distinctWord a := by
    simp [cubeWord, wordPow_succ, wordPow_zero, List.append_assoc]
  rw [mem_sqrtLang, mem_downClosure_singleton, hcube]
  constructor
  · intro hxx
    cases x with
    | nil => exact ⟨distinctWord a, ⟨[], distinctWord a, rfl, by simp⟩, List.nil_sublist _⟩
    | cons b y =>
      have hbV : b ∈ distinctWord a := by
        have hb3 : b ∈ distinctWord a ++ distinctWord a ++ distinctWord a :=
          hxx.subset List.mem_cons_self
        simp only [List.mem_append] at hb3
        rcases hb3 with (h | h) | h <;> exact h
      rcases List.append_of_mem hbV with ⟨v, v', hVeq⟩
      have hnd : (v ++ b :: v').Nodup := hVeq ▸ nodup_distinctWord a
      have hbv : b ∉ v := fun h ↦
        (List.nodup_append.mp hnd).2.2 b h b List.mem_cons_self rfl
      have hbv' : b ∉ v' := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have hV3 : distinctWord a ++ distinctWord a ++ distinctWord a =
          (v ++ (b :: v' ++ v)) ++ (b :: (v' ++ v ++ b :: v')) := by
        rw [hVeq]
        simp [List.append_assoc]
      rw [hV3] at hxx
      rcases List.sublist_append_iff.mp hxx with ⟨p, q, hpq, hpA, hqB⟩
      by_cases hlen : (b :: y).length ≤ p.length
      · have hxp : b :: y <+ p := by
          have htake : (p ++ q).take (b :: y).length = b :: y := by
            rw [← hpq, List.take_left]
          have hptake : p.take (b :: y).length = b :: y := by
            rwa [List.take_append_of_le_length hlen] at htake
          rw [← hptake]
          exact List.take_sublist _ _
        have hxA : b :: y <+ v ++ (b :: (v' ++ v)) := hxp.trans (by simpa using hpA)
        have hconj : b :: y <+ (b :: v') ++ v := by
          simpa [List.cons_append] using cons_sublist_append_of_not_mem hxA hbv
        exact ⟨(b :: v') ++ v, ⟨v, b :: v', hVeq.symm, rfl⟩, hconj⟩
      · have hlt : p.length < (b :: y).length := Nat.lt_of_not_ge hlen
        have hqeq : q = (b :: y).drop p.length ++ (b :: y) := by
          have hdrop : (p ++ q).drop p.length = q := List.drop_left
          rw [← hdrop, ← hpq, List.drop_append_of_le_length (le_of_lt hlt)]
        have hdrop_ne : (b :: y).drop p.length ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [List.length_drop, List.length_nil] at this
          omega
        rcases List.exists_cons_of_ne_nil hdrop_ne with ⟨d, r', hdr⟩
        rw [hqeq, hdr, List.cons_append] at hqB
        have hxB : b :: y <+ (v' ++ v) ++ b :: v' :=
          (List.sublist_append_right r' (b :: y)).trans
            (tail_sublist_of_cons_sublist_cons hqB)
        have hbvv : b ∉ v' ++ v := by simp [List.mem_append, hbv', hbv]
        have hxbv' : b :: y <+ b :: v' := cons_sublist_append_of_not_mem hxB hbvv
        exact ⟨(b :: v') ++ v, ⟨v, b :: v', hVeq.symm, rfl⟩,
          hxbv'.trans (List.sublist_append_left _ _)⟩
  · rintro ⟨c, ⟨v₁, v₂, hVeq, rfl⟩, hxc⟩
    have hsub : v₂ ++ v₁ ++ (v₂ ++ v₁) <+
        distinctWord a ++ distinctWord a ++ distinctWord a := by
      rw [← hVeq]
      have hL : v₂ ++ v₁ <+ v₁ ++ v₂ ++ v₁ := by
        rw [List.append_assoc]
        exact List.sublist_append_right v₁ (v₂ ++ v₁)
      have hR : v₂ ++ v₁ <+ v₂ ++ v₁ ++ v₂ := List.sublist_append_left (v₂ ++ v₁) v₂
      have hLR := hL.append hR
      simpa only [List.append_assoc] using hLR
    exact (hxc.append hxc).trans hsub

/-! ### Exact state complexity of `√(↓(W_n))` (`main.tex:471-491`) -/

/-- Additive cancellation modulo `n` for residues `< n`. -/
private theorem eq_of_add_mod_eq {n a b c : ℕ} (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have hn : 0 < n := by omega
  have ha : a % n < n := Nat.mod_lt a hn
  have h' : (a % n + b) % n = (a % n + c) % n := by
    simpa [Nat.add_mod] using h
  have hmod : ∀ x < n, (a % n + x) % n = if a % n + x < n then a % n + x else a % n + x - n := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hdecomp : a % n + x = n + (a % n + x - n) := by omega
      have hlt' : a % n + x - n < n := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt']
  rw [hmod b hb, hmod c hc] at h'
  split_ifs at h' <;> omega

/-- The cyclic arc of length `ℓ` starting at index `s` in `V_n = distinctWord a`. -/
def cyclicArc {n : ℕ} (a : Fin n ↪ α) (hn : 0 < n) (s ℓ : ℕ) : List α :=
  (List.range ℓ).map fun k ↦ a ⟨(s + k) % n, Nat.mod_lt _ hn⟩

/-- Length of `cyclicArc`. -/
@[simp]
theorem length_cyclicArc {n : ℕ} (a : Fin n ↪ α) (hn : 0 < n) (s ℓ : ℕ) :
    (cyclicArc a hn s ℓ).length = ℓ := by
  simp [cyclicArc]

/-- Indexing into `cyclicArc`. -/
theorem getElem_cyclicArc {n : ℕ} (a : Fin n ↪ α) (hn : 0 < n) (s ℓ k : ℕ)
    (hk : k < (cyclicArc a hn s ℓ).length) :
    (cyclicArc a hn s ℓ)[k] = a ⟨(s + k) % n, Nat.mod_lt _ hn⟩ := by
  simp [cyclicArc]

/-- `cyclicArc a hn s 0 = []`. -/
@[simp]
theorem cyclicArc_zero {n : ℕ} (a : Fin n ↪ α) (hn : 0 < n) (s : ℕ) :
    cyclicArc a hn s 0 = [] := by
  simp [cyclicArc]

/-- Splitting `cyclicArc` of length `ℓ₁ + ℓ₂`. -/
private theorem cyclicArc_add {n : ℕ} (a : Fin n ↪ α) (hn : 0 < n) (s ℓ₁ ℓ₂ : ℕ) :
    cyclicArc a hn s (ℓ₁ + ℓ₂) =
      cyclicArc a hn s ℓ₁ ++ cyclicArc a hn ((s + ℓ₁) % n) ℓ₂ := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [length_cyclicArc] at hi₁
    by_cases hlt : i < ℓ₁
    · rw [getElem_cyclicArc, List.getElem_append_left (by simp [hlt]), getElem_cyclicArc]
    · have hge : ℓ₁ ≤ i := Nat.le_of_not_lt hlt
      rw [getElem_cyclicArc, List.getElem_append_right (by simp [hge]), getElem_cyclicArc]
      congr 1
      ext
      simp only [length_cyclicArc, Nat.mod_add_mod]
      congr 1
      omega

/-- Dropping the first `k` elements of `cyclicArc`. -/
private theorem drop_cyclicArc {n : ℕ} (a : Fin n ↪ α) (hn : 0 < n) (s ℓ k : ℕ) (hk : k ≤ ℓ) :
    (cyclicArc a hn s ℓ).drop k = cyclicArc a hn ((s + k) % n) (ℓ - k) := by
  have hsplit := cyclicArc_add a hn s k (ℓ - k)
  rw [Nat.add_sub_of_le hk] at hsplit
  rw [hsplit, List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp),
    List.nil_append]

/-- `cyclicArc a hn s n` equals `conjugateOf a s` for `s < n`. -/
private theorem cyclicArc_full_eq_conjugateOf {n : ℕ} (a : Fin n ↪ α) (hn : 0 < n)
    {s : ℕ} (hs : s < n) :
    cyclicArc a hn s n = conjugateOf a s := by
  unfold conjugateOf
  apply List.ext_getElem
  · simp [length_distinctWord]
    omega
  · intro i hi₁ hi₂
    simp only [length_cyclicArc] at hi₁
    rw [getElem_cyclicArc]
    have hdrop_len : ((distinctWord a).drop s).length = n - s := by
      simp [length_distinctWord]
    by_cases hlt : i < n - s
    · rw [List.getElem_append_left (by omega), List.getElem_drop, distinctWord_getElem]
      congr 1; ext
      exact Nat.mod_eq_of_lt (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_take, distinctWord_getElem]
      congr 1; ext; dsimp only
      have hsi : s + i = n + (i - (n - s)) := by omega
      rw [hsi, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hdrop_len]

/-- Every conjugate of `V_n` is `cyclicArc a hn r n` for some `r < n`. -/
private theorem exists_cyclicArc_of_isConjugate {n : ℕ} (a : Fin n ↪ α) (hn : 0 < n)
    {c : List α} (hc : IsConjugate (distinctWord a) c) :
    ∃ r < n, c = cyclicArc a hn r n := by
  rcases hc with ⟨v₁, v₂, hV, rfl⟩
  have hlen : v₁.length + v₂.length = n := by
    have := congrArg List.length hV
    simpa [length_distinctWord] using this
  by_cases hv₁ : v₁.length < n
  · refine ⟨v₁.length, hv₁, ?_⟩
    rw [cyclicArc_full_eq_conjugateOf a hn hv₁, conjugateOf, ← hV, List.drop_left, List.take_left]
  · have hv₂0 : v₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hv₂0
    refine ⟨0, hn, ?_⟩
    rw [cyclicArc_full_eq_conjugateOf a hn hn, conjugateOf]
    simp [← hV]

/-- `cyclicArc a hn s ℓ` has no duplicates when `ℓ ≤ n`. -/
private theorem nodup_cyclicArc {n : ℕ} (a : Fin n ↪ α) (hn : 0 < n) (s ℓ : ℕ) (hℓ : ℓ ≤ n) :
    (cyclicArc a hn s ℓ).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  rw [getElem_cyclicArc, getElem_cyclicArc] at hij
  have hmod : (s + i.1) % n = (s + j.1) % n := congrArg Fin.val (a.injective hij)
  have hi : i.1 < n := lt_of_lt_of_le (by simpa using i.2) hℓ
  have hj : j.1 < n := lt_of_lt_of_le (by simpa using j.2) hℓ
  exact Fin.ext (eq_of_add_mod_eq hi hj hmod)

/-- Exact position lemma for `Nodup` list `w`: if `u ++ [w[p]] ++ v <+ w`, then
`u <+ w.take p` and `v <+ w.drop (p + 1)`. -/
private theorem sublist_take_and_drop_of_nodup {w u v : List α} {p : ℕ}
    (hnd : w.Nodup) (hp : p < w.length) (hsub : u ++ [w[p]] ++ v <+ w) :
    u <+ w.take p ∧ v <+ w.drop (p + 1) := by
  set x := w[p] with hx_def
  have hsplit : w = w.take p ++ (x :: w.drop (p + 1)) := by
    rw [hx_def, ← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hnd' : (w.take p ++ (x :: w.drop (p + 1))).Nodup := hsplit ▸ hnd
  have hnotL : x ∉ w.take p := fun h ↦
    (List.nodup_append.mp hnd').2.2 x h x List.mem_cons_self rfl
  have hnotR : x ∉ w.drop (p + 1) := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
  have hsub' : u ++ [x] ++ v <+ w.take p ++ (x :: w.drop (p + 1)) := hsplit ▸ hsub
  rcases List.sublist_append_iff.mp hsub' with ⟨t₁, t₂, ht, ht₁, ht₂⟩
  have ht₁_le : t₁.length ≤ u.length := by
    by_contra hgt
    have hlt : u.length < t₁.length := Nat.lt_of_not_ge hgt
    have hmem : x ∈ t₁ := by
      have hlen_lt : u.length < (t₁ ++ t₂).length := by
        rw [← ht]; simp
      have hidx : (t₁ ++ t₂)[u.length]'hlen_lt = x := by
        simp [← ht]
      rw [List.getElem_append_left hlt] at hidx
      exact hidx ▸ List.getElem_mem hlt
    exact hnotL (ht₁.subset hmem)
  have ht₂_head : ∃ r, t₂ = r ++ x :: v ∧ t₁ ++ r = u := by
    refine ⟨u.drop t₁.length, ?_, ?_⟩
    · calc
        t₂ = (t₁ ++ t₂).drop t₁.length := List.drop_left.symm
        _ = (u ++ ([x] ++ v)).drop t₁.length := by rw [← ht, List.append_assoc]
        _ = u.drop t₁.length ++ (x :: v) := by
              rw [List.drop_append_of_le_length ht₁_le]; rfl
    · calc
        t₁ ++ u.drop t₁.length = (t₁ ++ t₂).take t₁.length ++ u.drop t₁.length := by
            rw [List.take_left]
        _ = (u ++ ([x] ++ v)).take t₁.length ++ u.drop t₁.length := by
            rw [← ht, List.append_assoc]
        _ = u.take t₁.length ++ u.drop t₁.length := by
            rw [List.take_append_of_le_length ht₁_le]
        _ = u := List.take_append_drop t₁.length u
  rcases ht₂_head with ⟨r, hr_eq, htr⟩
  rw [hr_eq] at ht₂
  have htr_nil : r = [] := by
    by_contra hne
    rcases List.exists_cons_of_ne_nil hne with ⟨d, r', rfl⟩
    rw [List.cons_append] at ht₂
    have hsubR : x :: v <+ w.drop (p + 1) :=
      (List.sublist_append_right r' (x :: v)).trans (tail_sublist_of_cons_sublist_cons ht₂)
    exact hnotR (hsubR.subset List.mem_cons_self)
  subst htr_nil
  have ht₁u : t₁ = u := by simpa using htr
  subst ht₁u
  rw [List.nil_append] at ht₂
  cases ht₂ with
  | cons _ hR => exact absurd (hR.subset List.mem_cons_self) hnotR
  | cons_cons _ hv => exact ⟨ht₁, hv⟩

/-- Modular cyclic distance helper: for `r, i₁, iₘ < n` with
`p₁ = (i₁ + n - r) % n ≤ pₘ = (iₘ + n - r) % n`, we have `pₘ - p₁ = (iₘ + n - i₁) % n`. -/
private theorem cyclic_sub_eq {n r i₁ iₘ : ℕ} (hr : r < n) (hi₁ : i₁ < n) (hiₘ : iₘ < n)
    (hle : (i₁ + n - r) % n ≤ (iₘ + n - r) % n) :
    (iₘ + n - r) % n - (i₁ + n - r) % n = (iₘ + n - i₁) % n := by
  have hn : 0 < n := by omega
  let p₁ := (i₁ + n - r) % n
  let pₘ := (iₘ + n - r) % n
  have hp₁_lt : p₁ < n := Nat.mod_lt _ hn
  have hpₘ_lt : pₘ < n := Nat.mod_lt _ hn
  have h1 : (r + p₁) % n = i₁ := by
    have : (r + (i₁ + n - r)) % n = i₁ := by
      have : r + (i₁ + n - r) = n + i₁ := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi₁]
    simpa [p₁, Nat.add_mod] using this
  have h2 : (r + pₘ) % n = iₘ := by
    have : (r + (iₘ + n - r)) % n = iₘ := by
      have : r + (iₘ + n - r) = n + iₘ := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hiₘ]
    simpa [pₘ, Nat.add_mod] using this
  apply eq_of_add_mod_eq (a := i₁) (by omega) (Nat.mod_lt _ hn)
  have hL : (i₁ + (pₘ - p₁)) % n = iₘ := by
    rw [← h1]
    have haux : ((r + p₁) % n + (pₘ - p₁)) % n = (r + p₁ + (pₘ - p₁)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : r + p₁ + (pₘ - p₁) = r + pₘ := by omega
    rw [haux, hsum, h2]
  have hR : (i₁ + (iₘ + n - i₁) % n) % n = iₘ := by
    have : (i₁ + (iₘ + n - i₁)) % n = iₘ := by
      have : i₁ + (iₘ + n - i₁) = n + iₘ := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hiₘ]
    simpa [Nat.add_mod] using this
  exact hL.trans hR.symm

/-- For a nonempty word `x ∈ √(↓(W_n))` starting with `a i₁` and ending with `a iₘ`,
the left quotient `(√(↓(W_n))) / x` is `↓(cyclicArc a hn s ℓ)` where `s = (iₘ + 1) % n` and
`ℓ = n - 1 - (iₘ + n - i₁) % n`. -/
private theorem leftQuotient_sqrt_downClosure_cubeWord_of_ne_nil {n : ℕ} (a : Fin n ↪ α)
    (hn : 0 < n) {x : List α} (hx : x ∈ sqrtLang (downClosure ({cubeWord a} : Language α)))
    (hxne : x ≠ []) {i₁ iₘ : Fin n} (hhead : x.head hxne = a i₁)
    (hlast : x.getLast hxne = a iₘ) :
    (sqrtLang (downClosure ({cubeWord a} : Language α))).leftQuotient x =
      downClosure ({cyclicArc a hn ((iₘ.1 + 1) % n) (n - 1 - (iₘ.1 + n - i₁.1) % n)} :
        Language α) := by
  let d := (iₘ.1 + n - i₁.1) % n
  let s := (iₘ.1 + 1) % n
  let ℓ := n - 1 - d
  have hd_lt : d < n := Nat.mod_lt _ hn
  have hpos : ∀ (r : ℕ) (_ : r < n) (i : Fin n),
      (cyclicArc a hn r n)[(i.1 + n - r) % n]'(by simp [Nat.mod_lt _ hn]) = a i := by
    intro r hr i
    rw [getElem_cyclicArc]
    congr 1; ext
    have h1 : (r + (i.1 + n - r)) % n = i.1 := by
      have : r + (i.1 + n - r) = n + i.1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i.2]
    simpa [Nat.add_mod] using h1
  have hx_arc : x <+ cyclicArc a hn i₁.1 (d + 1) := by
    rcases (mem_sqrt_downClosure_cubeWord_iff a x).mp hx with ⟨c, hconj, hxc⟩
    rcases exists_cyclicArc_of_isConjugate a hn hconj with ⟨r, hr, rfl⟩
    let p₁ := (i₁.1 + n - r) % n
    let pₘ := (iₘ.1 + n - r) % n
    have hp₁ : p₁ < (cyclicArc a hn r n).length := by simp [p₁, Nat.mod_lt _ hn]
    have hpₘ : pₘ < (cyclicArc a hn r n).length := by simp [pₘ, Nat.mod_lt _ hn]
    have hg₁ : (cyclicArc a hn r n)[p₁]'hp₁ = a i₁ := hpos r hr i₁
    have hgₘ : (cyclicArc a hn r n)[pₘ]'hpₘ = a iₘ := hpos r hr iₘ
    have hnd := nodup_cyclicArc a hn r n le_rfl
    have hx_split_head : ∃ t, x = a i₁ :: t := ⟨x.tail, by rw [← hhead, List.cons_head_tail]⟩
    have hx_split_last : ∃ u, x = u ++ [a iₘ] :=
      ⟨x.dropLast, by rw [← hlast, List.dropLast_append_getLast]⟩
    have htake2 : x <+ (cyclicArc a hn r n).take (pₘ + 1) := by
      rcases hx_split_last with ⟨u, rfl⟩
      have h1 : u ++ [(cyclicArc a hn r n)[pₘ]'hpₘ] ++ [] <+ cyclicArc a hn r n := by
        simpa [hgₘ] using hxc
      have h2 := (sublist_take_and_drop_of_nodup hnd hpₘ h1).1
      rw [List.take_succ_eq_append_getElem hpₘ, hgₘ]
      exact h2.append (List.Sublist.refl _)
    have hp₁_le : p₁ ≤ pₘ := by
      have ha₁_mem : a i₁ ∈ (cyclicArc a hn r n).take (pₘ + 1) :=
        htake2.subset (hhead ▸ List.head_mem hxne)
      rcases List.mem_iff_getElem.mp ha₁_mem with ⟨j, hj, hjeq⟩
      rw [List.getElem_take] at hjeq
      have hj_len : j < (cyclicArc a hn r n).length := by
        simp only [List.length_take, length_cyclicArc] at hj
        omega
      have hinj := List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨j, hj_len⟩) (a₂ := ⟨p₁, hp₁⟩) (hjeq.trans hg₁.symm)
      have hj_eq : j = p₁ := congrArg Fin.val hinj
      simp only [List.length_take, length_cyclicArc] at hj
      omega
    have hdiff : pₘ - p₁ = d := cyclic_sub_eq hr i₁.2 iₘ.2 hp₁_le
    have hsub_seg : x <+ ((cyclicArc a hn r n).take (pₘ + 1)).drop p₁ := by
      rcases hx_split_head with ⟨t, rfl⟩
      have hnd_t : ((cyclicArc a hn r n).take (pₘ + 1)).Nodup :=
        hnd.sublist (List.take_sublist _ _)
      have hp₁' : p₁ < ((cyclicArc a hn r n).take (pₘ + 1)).length := by
        simp only [List.length_take, length_cyclicArc]
        have : pₘ < n := Nat.mod_lt _ hn
        omega
      have hg₁' : ((cyclicArc a hn r n).take (pₘ + 1))[p₁]'hp₁' = a i₁ := by
        rw [List.getElem_take]; exact hg₁
      have h1 : [] ++ [((cyclicArc a hn r n).take (pₘ + 1))[p₁]'hp₁'] ++ t <+
          (cyclicArc a hn r n).take (pₘ + 1) := by
        simpa [hg₁'] using htake2
      have h2 := (sublist_take_and_drop_of_nodup hnd_t hp₁' h1).2
      rw [List.drop_eq_getElem_cons hp₁', hg₁']
      exact List.Sublist.cons_cons _ h2
    have hseg_eq : ((cyclicArc a hn r n).take (pₘ + 1)).drop p₁ = cyclicArc a hn i₁.1 (d + 1) := by
      apply List.ext_getElem
      · simp only [List.length_drop, List.length_take, length_cyclicArc]
        have : pₘ < n := Nat.mod_lt _ hn
        omega
      · intro k hk₁ hk₂
        rw [List.getElem_drop, List.getElem_take, getElem_cyclicArc, getElem_cyclicArc]
        congr 1; ext; dsimp only
        have h1 : (r + p₁) % n = i₁.1 := by
          have : (r + (i₁.1 + n - r)) % n = i₁.1 := by
            have : r + (i₁.1 + n - r) = n + i₁.1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt i₁.2]
          simpa [p₁, Nat.add_mod] using this
        have hsum : r + (p₁ + k) = (r + p₁) + k := by omega
        rw [hsum, Nat.add_mod, h1]
        simp [Nat.add_mod]
    exact hseg_eq ▸ hsub_seg
  ext y
  rw [Language.mem_leftQuotient, mem_downClosure_singleton, mem_sqrt_downClosure_cubeWord_iff]
  constructor
  · rintro ⟨c, hconj, hxyc⟩
    rcases exists_cyclicArc_of_isConjugate a hn hconj with ⟨r, hr, rfl⟩
    let p₁ := (i₁.1 + n - r) % n
    let pₘ := (iₘ.1 + n - r) % n
    have hp₁ : p₁ < (cyclicArc a hn r n).length := by simp [p₁, Nat.mod_lt _ hn]
    have hpₘ : pₘ < (cyclicArc a hn r n).length := by simp [pₘ, Nat.mod_lt _ hn]
    have hg₁ : (cyclicArc a hn r n)[p₁]'hp₁ = a i₁ := hpos r hr i₁
    have hgₘ : (cyclicArc a hn r n)[pₘ]'hpₘ = a iₘ := hpos r hr iₘ
    have hnd := nodup_cyclicArc a hn r n le_rfl
    have hx_split_last : ∃ u, x = u ++ [a iₘ] :=
      ⟨x.dropLast, by rw [← hlast, List.dropLast_append_getLast]⟩
    rcases hx_split_last with ⟨u, hxu⟩
    have hsub' : u ++ [(cyclicArc a hn r n)[pₘ]'hpₘ] ++ y <+ cyclicArc a hn r n := by
      simpa [hxu, hgₘ, List.append_assoc] using hxyc
    have ⟨hu_take, hy_drop⟩ := sublist_take_and_drop_of_nodup hnd hpₘ hsub'
    have hp₁_le : p₁ ≤ pₘ := by
      have ha₁_mem : a i₁ ∈ (cyclicArc a hn r n).take (pₘ + 1) := by
        have hxtake : x <+ (cyclicArc a hn r n).take (pₘ + 1) := by
          rw [hxu, List.take_succ_eq_append_getElem hpₘ, hgₘ]
          exact hu_take.append (List.Sublist.refl _)
        exact hxtake.subset (hhead ▸ List.head_mem hxne)
      rcases List.mem_iff_getElem.mp ha₁_mem with ⟨j, hj, hjeq⟩
      rw [List.getElem_take] at hjeq
      have hj_len : j < (cyclicArc a hn r n).length := by
        simp only [List.length_take, length_cyclicArc] at hj
        omega
      have hinj := List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨j, hj_len⟩) (a₂ := ⟨p₁, hp₁⟩) (hjeq.trans hg₁.symm)
      have hj_eq : j = p₁ := congrArg Fin.val hinj
      simp only [List.length_take, length_cyclicArc] at hj
      omega
    have hdiff : pₘ - p₁ = d := cyclic_sub_eq hr i₁.2 iₘ.2 hp₁_le
    have hdrop_eq : (cyclicArc a hn r n).drop (pₘ + 1) = cyclicArc a hn s (n - (pₘ + 1)) := by
      rw [drop_cyclicArc a hn r n (pₘ + 1) (by simp only [length_cyclicArc] at hpₘ; omega)]
      congr 1
      have h2 : (r + pₘ) % n = iₘ.1 := by
        have : (r + (iₘ.1 + n - r)) % n = iₘ.1 := by
          have : r + (iₘ.1 + n - r) = n + iₘ.1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt iₘ.2]
        simpa [pₘ, Nat.add_mod] using this
      have hsum : r + (pₘ + 1) = (r + pₘ) + 1 := by omega
      rw [hsum, Nat.add_mod, h2]
      simp [s, Nat.add_mod]
    rw [hdrop_eq] at hy_drop
    have hlen_le : n - (pₘ + 1) ≤ ℓ := by omega
    have hpref : cyclicArc a hn s (n - (pₘ + 1)) <+ cyclicArc a hn s ℓ := by
      have := cyclicArc_add a hn s (n - (pₘ + 1)) (ℓ - (n - (pₘ + 1)))
      rw [Nat.add_sub_of_le hlen_le] at this
      rw [this]
      exact List.sublist_append_left _ _
    exact hy_drop.trans hpref
  · intro hy
    refine ⟨cyclicArc a hn i₁.1 n, ?_, ?_⟩
    · rw [cyclicArc_full_eq_conjugateOf a hn i₁.2]
      exact isConjugate_conjugateOf a i₁.1
    · have hsum : (d + 1) + ℓ = n := by omega
      have hstart : (i₁.1 + (d + 1)) % n = s := by
        have h1 : (i₁.1 + d) % n = iₘ.1 := by
          have hsub : (i₁.1 + (iₘ.1 + n - i₁.1)) % n = iₘ.1 := by
            have : i₁.1 + (iₘ.1 + n - i₁.1) = n + iₘ.1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt iₘ.2]
          simpa [d, Nat.add_mod] using hsub
        have hadd : i₁.1 + (d + 1) = (i₁.1 + d) + 1 := by omega
        rw [hadd, Nat.add_mod, h1]
        simp [s, Nat.add_mod]
      have hcat := cyclicArc_add a hn i₁.1 (d + 1) ℓ
      rw [hsum, hstart] at hcat
      rw [hcat]
      exact hx_arc.append hy

/-- Proposition (`main.tex:471-491`): for `n ≥ 1` and `W_n = V_n^3`,
`κ(√(↓(W_n))) = n^2 - n + 3`. -/
theorem quotientComplexity_sqrt_downClosure_cubeWord {n : ℕ} (hn : 1 ≤ n) (a : Fin n ↪ α) :
    quotientComplexity (sqrtLang (downClosure ({cubeWord a} : Language α))) = n ^ 2 - n + 3 := by
  classical
  have hnpos : 0 < n := by omega
  let L := sqrtLang (downClosure ({cubeWord a} : Language α))
  let Q (p : Fin n × Fin (n - 1)) : Language α :=
    downClosure ({cyclicArc a hnpos p.1.1 (p.2.1 + 1)} : Language α)
  let proper : Finset (Language α) := Finset.univ.image Q
  let allQ : Finset (Language α) := insert L (insert 1 (insert 0 proper))
  have hlen_le : ∀ x ∈ L, x.length ≤ n := by
    intro x hx
    rcases (mem_sqrt_downClosure_cubeWord_iff a x).mp hx with ⟨c, hconj, hxc⟩
    exact (hconj.length_eq.trans (length_distinctWord a)) ▸ hxc.length_le
  have hV_mem : distinctWord a ∈ L :=
    (mem_sqrt_downClosure_cubeWord_iff a _).mpr
      ⟨distinctWord a, ⟨[], distinctWord a, rfl, by simp⟩, List.Sublist.refl _⟩
  have h0_mem : (0 : Language α) ∈ quotientSet L := by
    rw [mem_quotientSet]
    refine ⟨List.replicate (n + 1) (a ⟨0, hnpos⟩), ?_⟩
    ext y
    simp only [Language.mem_leftQuotient, Language.notMem_zero, iff_false]
    intro hmem
    have := hlen_le _ hmem
    simp at this
    omega
  have h1_mem : (1 : Language α) ∈ quotientSet L := by
    rw [mem_quotientSet]
    refine ⟨distinctWord a, ?_⟩
    ext y
    simp only [Language.mem_leftQuotient, Language.mem_one]
    constructor
    · intro hmem
      have hlen := hlen_le _ hmem
      rw [List.length_append, length_distinctWord] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    · rintro rfl
      simpa using hV_mem
  have hL_mem : L ∈ quotientSet L := mem_quotientSet.mpr ⟨[], by simp⟩
  have hQ_mem : ∀ p : Fin n × Fin (n - 1), Q p ∈ quotientSet L := by
    intro ⟨s, ℓ'⟩
    let ℓ := ℓ'.1 + 1
    have hℓ_lt : ℓ < n := by omega
    let i₁ : Fin n := ⟨(s.1 + ℓ) % n, Nat.mod_lt _ hnpos⟩
    let iₘ : Fin n := ⟨(s.1 + n - 1) % n, Nat.mod_lt _ hnpos⟩
    have hs_eq : (iₘ.1 + 1) % n = s.1 := by
      have h1 : (s.1 + n - 1) + 1 = s.1 + n := by omega
      calc
        ((s.1 + n - 1) % n + 1) % n = ((s.1 + n - 1) + 1) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (s.1 + n) % n := by rw [h1]
        _ = s.1 % n := Nat.add_mod_right s.1 n
        _ = s.1 := Nat.mod_eq_of_lt s.2
    have hd_eq : (iₘ.1 + n - i₁.1) % n = n - 1 - ℓ := by
      apply eq_of_add_mod_eq (a := i₁.1) (Nat.mod_lt _ hnpos) (by omega)
      have hL' : (i₁.1 + (iₘ.1 + n - i₁.1) % n) % n = iₘ.1 := by
        have : (i₁.1 + (iₘ.1 + n - i₁.1)) % n = iₘ.1 := by
          have : i₁.1 + (iₘ.1 + n - i₁.1) = n + iₘ.1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt iₘ.2]
        simpa [Nat.add_mod] using this
      have hR' : (i₁.1 + (n - 1 - ℓ)) % n = iₘ.1 := by
        calc
          ((s.1 + ℓ) % n + (n - 1 - ℓ)) % n = (s.1 + ℓ + (n - 1 - ℓ)) % n := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (s.1 + n - 1) % n := by congr 1; omega
      exact hL'.trans hR'.symm
    by_cases hℓ_max : ℓ = n - 1
    · have hi_eq : i₁ = iₘ := by
        ext; simp only [i₁, iₘ, hℓ_max]; congr 1; omega
      have hx_mem : [a i₁] ∈ L :=
        (mem_sqrt_downClosure_cubeWord_iff a _).mpr
          ⟨distinctWord a, ⟨[], distinctWord a, rfl, by simp⟩,
            List.singleton_sublist.mpr ((mem_distinctWord a).mpr ⟨i₁, rfl⟩)⟩
      have hq := leftQuotient_sqrt_downClosure_cubeWord_of_ne_nil a hnpos hx_mem
        (List.cons_ne_nil _ _) (i₁ := i₁) (iₘ := iₘ) rfl (by simp [hi_eq])
      rw [hs_eq, hd_eq] at hq
      have hsub_eq : n - 1 - (n - 1 - ℓ) = ℓ := by omega
      rw [hsub_eq] at hq
      exact mem_quotientSet.mpr ⟨[a i₁], hq⟩
    · have hx_mem : [a i₁, a iₘ] ∈ L := by
        rw [mem_sqrt_downClosure_cubeWord_iff]
        refine ⟨cyclicArc a hnpos i₁.1 n, ?_, ?_⟩
        · rw [cyclicArc_full_eq_conjugateOf a hnpos i₁.2]
          exact isConjugate_conjugateOf a i₁.1
        · have h0 : (cyclicArc a hnpos i₁.1 n)[0]'(by simp [hnpos]) = a i₁ := by
            rw [getElem_cyclicArc]; congr 1; ext; simp [Nat.mod_eq_of_lt i₁.2]
          have hd : (cyclicArc a hnpos i₁.1 n)[n - 1 - ℓ]'(by simp; omega) = a iₘ := by
            rw [getElem_cyclicArc]; congr 1; ext
            calc
              (i₁.1 + (n - 1 - ℓ)) % n = ((s.1 + ℓ) % n + (n - 1 - ℓ)) % n := rfl
              _ = (s.1 + ℓ + (n - 1 - ℓ)) % n := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (s.1 + n - 1) % n := by congr 1; omega
          have hsub : [a i₁, a iₘ] <+
              (cyclicArc a hnpos i₁.1 n)[0]'(by simp [hnpos]) ::
                (cyclicArc a hnpos i₁.1 n).drop 1 := by
            rw [h0]
            refine List.Sublist.cons_cons _ (List.singleton_sublist.mpr ?_)
            have hidx : n - 1 - ℓ - 1 < ((cyclicArc a hnpos i₁.1 n).drop 1).length := by
              simp; omega
            have hget : ((cyclicArc a hnpos i₁.1 n).drop 1)[n - 1 - ℓ - 1]'hidx = a iₘ := by
              rw [List.getElem_drop]
              have heq : 1 + (n - 1 - ℓ - 1) = n - 1 - ℓ := by omega
              simpa [heq] using hd
            rw [← hget]
            exact List.getElem_mem hidx
          rwa [← List.drop_eq_getElem_cons (by simp [hnpos]), List.drop_zero] at hsub
      have hq := leftQuotient_sqrt_downClosure_cubeWord_of_ne_nil a hnpos hx_mem
        (List.cons_ne_nil _ _) (i₁ := i₁) (iₘ := iₘ) rfl rfl
      rw [hs_eq, hd_eq] at hq
      have hsub_eq : n - 1 - (n - 1 - ℓ) = ℓ := by omega
      rw [hsub_eq] at hq
      exact mem_quotientSet.mpr ⟨[a i₁, a iₘ], hq⟩
  have hEq : quotientSet L = (allQ : Set (Language α)) := by
    ext R
    simp only [Finset.mem_coe, allQ, Finset.mem_insert, proper, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · intro hR
      rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
      by_cases hxnil : x = []
      · subst hxnil; left; simp
      · by_cases hxL : x ∈ L
        · have hx_sub : ∀ c ∈ x, c ∈ distinctWord a := by
            intro c hc
            rcases (mem_sqrt_downClosure_cubeWord_iff a x).mp hxL with ⟨w, ⟨v₁, v₂, hV, rfl⟩, hxw⟩
            have hcw : c ∈ v₂ ++ v₁ := hxw.subset hc
            rw [← hV]
            simp only [List.mem_append] at hcw ⊢
            exact hcw.symm
          rcases (mem_distinctWord a).mp (hx_sub _ (List.head_mem hxnil)) with ⟨i₁, hi₁⟩
          rcases (mem_distinctWord a).mp (hx_sub _ (List.getLast_mem hxnil)) with ⟨iₘ, hiₘ⟩
          have hq := leftQuotient_sqrt_downClosure_cubeWord_of_ne_nil a hnpos hxL hxnil
            hi₁.symm hiₘ.symm
          rw [hq]
          let d := (iₘ.1 + n - i₁.1) % n
          let s := (iₘ.1 + 1) % n
          let ℓ := n - 1 - d
          by_cases hℓ0 : ℓ = 0
          · right; left
            change downClosure ({cyclicArc a hnpos s ℓ} : Language α) = 1
            rw [hℓ0, cyclicArc_zero]
            ext y
            simp [Language.mem_one]
          · right; right; right
            refine ⟨(⟨s, Nat.mod_lt _ hnpos⟩, ⟨ℓ - 1, by omega⟩), ?_⟩
            change downClosure ({cyclicArc a hnpos s (ℓ - 1 + 1)} : Language α) =
              downClosure ({cyclicArc a hnpos s ℓ} : Language α)
            rw [Nat.sub_add_cancel (by omega)]
        · right; right; left
          ext y
          simp only [Language.mem_leftQuotient, Language.notMem_zero, iff_false]
          intro hxy
          exact hxL (isDownwardClosed_iff.mp
            (isDownwardClosed_sqrtLang (isDownwardClosed_downClosure _))
            (List.sublist_append_left x y) hxy)
    · rintro (rfl | rfl | rfl | ⟨p, rfl⟩)
      · exact hL_mem
      · exact h1_mem
      · exact h0_mem
      · exact hQ_mem p
  have hQ_inj : Function.Injective Q := by
    intro p₁ p₂ hEqQ
    have hw : cyclicArc a hnpos p₁.1.1 (p₁.2.1 + 1) = cyclicArc a hnpos p₂.1.1 (p₂.2.1 + 1) := by
      have h12 : cyclicArc a hnpos p₁.1.1 (p₁.2.1 + 1) <+
          cyclicArc a hnpos p₂.1.1 (p₂.2.1 + 1) := by
        have hmem : cyclicArc a hnpos p₁.1.1 (p₁.2.1 + 1) ∈ Q p₁ :=
          mem_downClosure_singleton.mpr (List.Sublist.refl _)
        rw [hEqQ] at hmem
        exact mem_downClosure_singleton.mp hmem
      have h21 : cyclicArc a hnpos p₂.1.1 (p₂.2.1 + 1) <+
          cyclicArc a hnpos p₁.1.1 (p₁.2.1 + 1) := by
        have hmem : cyclicArc a hnpos p₂.1.1 (p₂.2.1 + 1) ∈ Q p₂ :=
          mem_downClosure_singleton.mpr (List.Sublist.refl _)
        rw [← hEqQ] at hmem
        exact mem_downClosure_singleton.mp hmem
      exact h12.eq_of_length (le_antisymm h12.length_le h21.length_le)
    have hℓeq : p₁.2.1 = p₂.2.1 := by
      have := congrArg List.length hw
      simp only [length_cyclicArc] at this
      omega
    have hseq : p₁.1.1 = p₂.1.1 := by
      have h0 : (cyclicArc a hnpos p₁.1.1 (p₁.2.1 + 1))[0]'(by simp) =
          (cyclicArc a hnpos p₂.1.1 (p₂.2.1 + 1))[0]'(by simp) := by
        simp [hw]
      rw [getElem_cyclicArc, getElem_cyclicArc] at h0
      have := congrArg Fin.val (a.injective h0)
      simpa [Nat.mod_eq_of_lt p₁.1.2, Nat.mod_eq_of_lt p₂.1.2] using this
    exact Prod.ext (Fin.ext hseq) (Fin.ext hℓeq)
  have h0_not_proper : (0 : Language α) ∉ proper := by
    intro h
    rcases Finset.mem_image.mp h with ⟨p, -, hp⟩
    have hnil : ([] : List α) ∈ Q p := mem_downClosure_singleton.mpr (List.nil_sublist _)
    rw [hp] at hnil
    exact hnil
  have h1_not_0 : (1 : Language α) ≠ 0 := by
    intro h
    have : ([] : List α) ∈ (1 : Language α) := rfl
    rw [h] at this
    exact this
  have h1_not_proper : (1 : Language α) ∉ proper := by
    intro h
    rcases Finset.mem_image.mp h with ⟨p, -, hp⟩
    have hmem : cyclicArc a hnpos p.1.1 (p.2.1 + 1) ∈ Q p :=
      mem_downClosure_singleton.mpr (List.Sublist.refl _)
    rw [hp, Language.mem_one] at hmem
    have := congrArg List.length hmem
    simp at this
  have hL_not_1 : L ≠ 1 := by
    intro h
    have hV1 : distinctWord a ∈ (1 : Language α) := h ▸ hV_mem
    rw [Language.mem_one] at hV1
    have := congrArg List.length hV1
    simp only [length_distinctWord, List.length_nil] at this
    omega
  have hL_not_0 : L ≠ 0 := by
    intro h
    have : distinctWord a ∈ (0 : Language α) := h ▸ hV_mem
    exact this
  have hL_not_proper : L ∉ proper := by
    intro h
    rcases Finset.mem_image.mp h with ⟨p, -, hp⟩
    have hVQ : distinctWord a ∈ Q p := hp ▸ hV_mem
    have hlen := (mem_downClosure_singleton.mp hVQ).length_le
    rw [length_distinctWord, length_cyclicArc] at hlen
    omega
  rw [quotientComplexity_eq_ncard, hEq, Set.ncard_coe_finset]
  have hcard : allQ.card = proper.card + 3 := by
    simp only [allQ]
    rw [Finset.card_insert_of_notMem (by simp [hL_not_1, hL_not_0, hL_not_proper]),
      Finset.card_insert_of_notMem (by simp [h1_not_0, h1_not_proper]),
      Finset.card_insert_of_notMem h0_not_proper]
  have hproper : proper.card = n * (n - 1) := by
    rw [Finset.card_image_of_injective _ hQ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hnat : n * (n - 1) = n ^ 2 - n := by
    rw [Nat.mul_sub_left_distrib, mul_one, sq]
  omega

end Papers.arxiv_2407_10355

end
