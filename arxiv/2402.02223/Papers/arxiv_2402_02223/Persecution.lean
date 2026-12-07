module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński, "Largest bipartite sub-matchings of a random
ordered matching or a problem with socks", arXiv:2402.02223v2, https://arxiv.org/abs/2402.02223.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2402_02223.EdgeLength

/-!
# Word Persecution, Gauss Words, and Concrete Benchmarks

Formalization of word persecution `U / \mathcal{J}`, `y_{\mathcal{J}}(U)`, canonical `r`-fold
Gauss words `toGaussWord`, the `ABA` / `ABCADBCDA` benchmark, Gauss-word evaluations for the
benchmark matchings `ABBCAC`, `ABCBAC`, and `AABCDDDCBCBA`, and the coincidence with `sockuence`
and `sockNumber` for `2 ≤ r`, `\mathcal{J} = \{A^r\}` (including `r = 2`, `\mathcal{J} = \{AA\}`)
from Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński, *Largest bipartite sub-matchings of
a random ordered matching or a problem with socks* (`arXiv:2402.02223v2`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.IsOrderIsoWord`,
  `Papers.arxiv_2402_02223.OrderedMatching.lexLtNat`,
  `Papers.arxiv_2402_02223.OrderedMatching.minLexAt`,
  `Papers.arxiv_2402_02223.OrderedMatching.bestMatchForWord`,
  `Papers.arxiv_2402_02223.OrderedMatching.removeIndices`,
  `Papers.arxiv_2402_02223.OrderedMatching.stepPersecute`,
  `Papers.arxiv_2402_02223.OrderedMatching.persecuteWord`,
  `Papers.arxiv_2402_02223.OrderedMatching.persecutionMax`: left-to-right word persecution
  `U / \mathcal{J}` and maximum intermediate length `y_{\mathcal{J}}(U)`.
- `Papers.arxiv_2402_02223.OrderedMatching.persecuteWord_example`,
  `Papers.arxiv_2402_02223.OrderedMatching.persecutionMax_example`: the `ABA` / `ABCADBCDA`
  benchmarks `U / \{ABA\} = BDA` and `y_{\{ABA\}}(ABCADBCDA) = 3`.
- `Papers.arxiv_2402_02223.OrderedMatching.minOfPart`,
  `Papers.arxiv_2402_02223.OrderedMatching.edgeLabel`,
  `Papers.arxiv_2402_02223.OrderedMatching.toGaussWord`,
  `Papers.arxiv_2402_02223.OrderedMatching.length_persecuteWord_replicate_take_toGaussWord`,
  `Papers.arxiv_2402_02223.OrderedMatching.persecutionMax_replicate_toGaussWord`,
  `Papers.arxiv_2402_02223.OrderedMatching.length_persecuteWord_take_toGaussWord`,
  `Papers.arxiv_2402_02223.OrderedMatching.persecutionMax_toGaussWord`: canonical `r`-fold Gauss
  words and coincidence with `sockuence` and `sockNumber` for `2 ≤ r`, `\mathcal{J} = \{A^r\}`
  (and the `r = 2`, `\mathcal{J} = \{AA\}` specialization).
- `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingA_toGaussWord`,
  `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingB_toGaussWord`,
  `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingC_toGaussWord`: verified Gauss words
  for the concrete paper matchings `ABBCAC`, `ABCBAC`, and `AABCDDDCBCBA`.

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 317–320`, `line 353`): concrete matchings `ABBCAC`, `ABCBAC`, and
    `AABCDDDCBCBA`.
  - Section 4 (`lines 629–641`): word persecution `U / \mathcal{J}`, `y_{\mathcal{J}}(U)`,
    the `ABA` / `ABCADBCDA` benchmark, and coincidence with `sockuence` and `sockNumber` for
    `2 ≤ r`, `\mathcal{J} = \{A^r\}` (including `r = 2`, `\mathcal{J} = \{AA\}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset

namespace OrderedMatching

/-! ### 1. Word Persecution `U / \mathcal{J}`, `y_{\mathcal{J}}(U)`, and Gauss Words -/

section WordPersecution

/-- Two words `u : List α` and `v : List β` are **order-isomorphic** (isomorphic up to a
bijection of letters) if they have the same length and identical letter-equality patterns. -/
@[expose] def IsOrderIsoWord {α β : Type*} (u : List α) (v : List β) : Prop :=
  u.length = v.length ∧ ∀ (i j : Fin u.length), u[i.1]? = u[j.1]? ↔ v[i.1]? = v[j.1]?

lemma isOrderIsoWord_def {α β : Type*} (u : List α) (v : List β) :
    IsOrderIsoWord u v = (u.length = v.length ∧
      ∀ (i j : Fin u.length), u[i.1]? = u[j.1]? ↔ v[i.1]? = v[j.1]?) := rfl

/-- Decidability of `IsOrderIsoWord` on types with decidable equality. -/
instance instDecidableIsOrderIsoWord {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : List α) (v : List β) : Decidable (IsOrderIsoWord u v) :=
  inferInstanceAs (Decidable (u.length = v.length ∧
    ∀ (i j : Fin u.length), u[i.1]? = u[j.1]? ↔ v[i.1]? = v[j.1]?))

private lemma isOrderIsoWord_append_replicate_zero_iff {w : List ℕ} {a r : ℕ} (hr : 1 ≤ r) :
    IsOrderIsoWord (w ++ [a]) (List.replicate r 0) ↔
      w.length = r - 1 ∧ ∀ x ∈ w, x = a := by
  rw [isOrderIsoWord_def]
  constructor
  · rintro ⟨hlen, h⟩
    simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
    refine ⟨by omega, fun x hx ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    let i : Fin (w ++ [a]).length := ⟨k, by simp; omega⟩
    let j : Fin (w ++ [a]).length := ⟨w.length, by simp⟩
    have hi0 : (List.replicate r 0)[i.1]? = some 0 := by
      rw [List.getElem?_eq_getElem (by simp [i]; omega), List.getElem_replicate]
    have hj0 : (List.replicate r 0)[j.1]? = some 0 := by
      rw [List.getElem?_eq_getElem (by simp [j]; omega), List.getElem_replicate]
    have hij := (h i j).mpr (hi0.trans hj0.symm)
    have hiw : (w ++ [a])[i.1]? = some w[k] := by
      simp [i, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    have hjw : (w ++ [a])[j.1]? = some a := by
      rw [List.getElem?_eq_getElem j.isLt]; simp [j]
    exact Option.some.inj (hiw.symm.trans (hij.trans hjw))
  · rintro ⟨hw, hall⟩
    have hlen : (w ++ [a]).length = r := by simp; omega
    refine ⟨by simp [hlen], fun i j ↦ ?_⟩
    have hval : ∀ (m : Fin (w ++ [a]).length), (w ++ [a])[m.1]? = some a := fun m ↦ by
      rw [List.getElem?_eq_getElem m.isLt]
      rcases List.mem_append.mp (List.getElem_mem m.isLt) with hm | hm
      · exact congrArg some (hall _ hm)
      · exact congrArg some (List.mem_singleton.mp hm)
    have hrep : ∀ (m : Fin (w ++ [a]).length), (List.replicate r 0)[m.1]? = some 0 := fun m ↦ by
      rw [List.getElem?_eq_getElem (by simpa [hlen] using m.isLt), List.getElem_replicate]
    rw [hval i, hval j, hrep i, hrep j]; simp

/-- Computable strict lexicographic comparison on `List ℕ`. -/
@[expose] def lexLtNat : List ℕ → List ℕ → Bool
  | [], _ :: _ => true
  | _, [] => false
  | a :: xs, b :: ys => if a = b then lexLtNat xs ys else decide (a < b)

private lemma lexLtNat_asymm : ∀ {u v : List ℕ}, lexLtNat u v = true → lexLtNat v u = false
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [lexLtNat]
  | a :: xs, b :: ys => by
    simp only [lexLtNat]; by_cases hab : a = b
    · subst hab; simpa using @lexLtNat_asymm xs ys
    · simp only [hab, ↓reduceIte, Ne.symm hab, decide_eq_true_eq, decide_eq_false_iff_not]; omega

private lemma lexLtNat_irrefl (u : List ℕ) : lexLtNat u u = false :=
  Bool.eq_false_iff.mpr fun h ↦ by have := lexLtNat_asymm h; simp_all

private lemma lexLtNat_trich :
    ∀ (u v : List ℕ), lexLtNat u v = true ∨ u = v ∨ lexLtNat v u = true
  | [], [] => Or.inr (Or.inl rfl) | [], _ :: _ => Or.inl rfl | _ :: _, [] => Or.inr (Or.inr rfl)
  | a :: xs, b :: ys => by
    simp only [lexLtNat]; by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; rcases lexLtNat_trich xs ys with h | rfl | h
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
    · simp only [hab, ↓reduceIte, Ne.symm hab, decide_eq_true_eq]
      rcases lt_or_gt_of_ne hab with h | h <;> [exact Or.inl h; exact Or.inr (Or.inr h)]

private lemma lexLtNat_trans :
    ∀ {u v w : List ℕ}, lexLtNat u v = true → lexLtNat v w = true → lexLtNat u w = true
  | [], [], _ | [], _ :: _, [] | [], _ :: _, _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
    simp [lexLtNat]
  | a :: xs, b :: ys, c :: zs => by
    simp only [lexLtNat]; by_cases hab : a = b <;> by_cases hbc : b = c
    · subst hab hbc; simp only [↓reduceIte]; exact @lexLtNat_trans xs ys zs
    · subst hab; simp only [↓reduceIte, hbc, decide_eq_true_eq]; exact fun _ h ↦ h
    · subst hbc; simp only [↓reduceIte, hab, decide_eq_true_eq]; exact fun h _ ↦ h
    · by_cases hac : a = c
      · subst hac; simp only [hab, ↓reduceIte, Ne.symm hab, decide_eq_true_eq]; omega
      · simp only [hab, hbc, hac, ↓reduceIte, decide_eq_true_eq]; omega

private lemma lexLtNat_eq_false_iff {u v : List ℕ} :
    lexLtNat u v = false ↔ u = v ∨ lexLtNat v u = true :=
  ⟨fun h ↦ (lexLtNat_trich u v).resolve_left (by simp [h]),
   fun h ↦ h.elim (fun heq ↦ heq ▸ lexLtNat_irrefl u) lexLtNat_asymm⟩

/-- Lexicographic minimum on `Option (List ℕ)` comparing full index lists ending at `n`. -/
@[expose] def minLexAt (n : ℕ) (u v : Option (List ℕ)) : Option (List ℕ) :=
  match u, v with
  | none, w => w | w, none => w
  | some a, some b => some (if lexLtNat (a ++ [n]) (b ++ [n]) then a else b)

private lemma minLexAt_comm (n : ℕ) (u v : Option (List ℕ)) :
    minLexAt n u v = minLexAt n v u := by
  rcases u with _ | a <;> rcases v with _ | b <;> first | rfl | dsimp only [minLexAt]
  rcases lexLtNat_trich (a ++ [n]) (b ++ [n]) with h | h | h
  · rw [ite_eq_left h, ite_eq_right (by rw [lexLtNat_asymm h]; simp)]
  · have hab := List.append_cancel_right h; subst hab; rfl
  · rw [ite_eq_left h, ite_eq_right (by rw [lexLtNat_asymm h]; simp)]

private lemma minLexAt_assoc (n : ℕ) (u v w : Option (List ℕ)) :
    minLexAt n (minLexAt n u v) w = minLexAt n u (minLexAt n v w) := by
  rcases u with _ | a <;> rcases v with _ | b <;> rcases w with _ | c <;>
    first | rfl | dsimp only [minLexAt]
  by_cases hab : lexLtNat (a ++ [n]) (b ++ [n]) = true <;>
    by_cases hbc : lexLtNat (b ++ [n]) (c ++ [n]) = true
  · rw [ite_eq_left hab, ite_eq_left hbc, ite_eq_left (lexLtNat_trans hab hbc), ite_eq_left hab]
  · rw [ite_eq_left hab, ite_eq_right hbc]
  · rw [ite_eq_right hab, ite_eq_left hbc, ite_eq_right hab]
  · have hb := lexLtNat_eq_false_iff.mp (Bool.eq_false_iff.mpr hab)
    have hc := lexLtNat_eq_false_iff.mp (Bool.eq_false_iff.mpr hbc)
    have hac : lexLtNat (a ++ [n]) (c ++ [n]) = false := by
      rcases hb with hb | hb <;> rcases hc with hc | hc <;> first
        | rw [hb, hc, lexLtNat_irrefl]
        | (rw [hb]; exact lexLtNat_asymm hc)
        | (rw [← hc]; exact lexLtNat_asymm hb)
        | exact lexLtNat_asymm (lexLtNat_trans hc hb)
    rw [ite_eq_right hab, ite_eq_right hbc, ite_eq_right (by rw [hac]; simp)]

/-- Commutativity instance for `minLexAt`. -/
instance instCommutativeMinLexAt (n : ℕ) : Std.Commutative (minLexAt n) := ⟨minLexAt_comm n⟩

/-- Associativity instance for `minLexAt`. -/
instance instAssociativeMinLexAt (n : ℕ) : Std.Associative (minLexAt n) := ⟨minLexAt_assoc n⟩

/-- Leftmost index-list match in `buf` for a word `J` completed by scanning `a`. -/
@[expose] def bestMatchForWord (buf : List ℕ) (a : ℕ) (J : List ℕ) : Option (List ℕ) :=
  if 0 < J.length then
    (((List.range buf.length).sublistsLen (J.length - 1)).filter fun idxs ↦
      decide (IsOrderIsoWord (idxs.map (fun i ↦ buf[i]?.getD 0) ++ [a]) J)).foldl
      (fun acc idxs ↦ minLexAt buf.length acc (some idxs)) none
  else none

/-- Removes the positions in `idxs` from `buf`. -/
@[expose] def removeIndices (buf : List ℕ) (idxs : List ℕ) : List ℕ :=
  ((List.finRange buf.length).filter (fun i ↦ i.1 ∉ idxs)).map fun i ↦ buf[i]

/-- Single left-to-right persecution step on buffer `buf` upon scanning letter `a`. -/
@[expose] def stepPersecute (Js : Finset (List ℕ)) (buf : List ℕ) (a : ℕ) : List ℕ :=
  match Js.fold (minLexAt buf.length) none (bestMatchForWord buf a) with
  | none => buf ++ [a] | some idxs => removeIndices buf idxs

/-- Left-to-right word persecution `U / \mathcal{J}`: scanning letters from left to right,
deleting the leftmost copy of an element of `\mathcal{J}` whenever one emerges. -/
@[expose] def persecuteWord (Js : Finset (List ℕ)) (U : List ℕ) : List ℕ :=
  U.foldl (stepPersecute Js) []

/-- Maximum intermediate length `y_{\mathcal{J}}(U) = \max_i |U_i / \mathcal{J}|` over all
prefixes `U_i` of `U`. -/
@[expose] def persecutionMax (Js : Finset (List ℕ)) (U : List ℕ) : ℕ :=
  (Finset.range (U.length + 1)).sup fun i ↦ (persecuteWord Js (U.take i)).length

/-- Concrete persecution benchmark: for `\mathcal{J} = \{ABA\}` and `U = ABCADBCDA`,
`U / \mathcal{J} = BDA`. -/
theorem persecuteWord_example :
    persecuteWord {[0, 1, 0]} [0, 1, 2, 0, 3, 1, 2, 3, 0] = [1, 3, 0] := by decide

/-- Concrete persecution-max benchmark: `y_{\{ABA\}}(ABCADBCDA) = 3`. -/
theorem persecutionMax_example :
    persecutionMax {[0, 1, 0]} [0, 1, 2, 0, 3, 1, 2, 3, 0] = 3 := by decide

private lemma foldl_minLexAt_eq_of_mem (n : ℕ) (c : List ℕ) :
    ∀ (L : List (List ℕ)) (init : Option (List ℕ)),
      (init = none ∨ init = some c) → (c ∈ L ∨ init = some c) → (∀ x ∈ L, x = c) →
      L.foldl (fun acc x ↦ minLexAt n acc (some x)) init = some c
  | [], none, _, hmem, _ => by rcases hmem with h | h <;> simp at h
  | [], some _, hinit, _, _ => by rcases hinit with h | h <;> [simp at h; simpa using h]
  | x :: xs, init, hinit, _, hall => by
    have hxc : x = c := hall x (by simp); subst hxc
    have hstep : minLexAt n init (some x) = some x := by
      rcases hinit with rfl | rfl <;>
        first | rfl | (dsimp only [minLexAt]; simp [lexLtNat_irrefl])
    rw [List.foldl_cons, hstep]
    exact foldl_minLexAt_eq_of_mem n x xs (some x) (Or.inr rfl) (Or.inr rfl)
      fun y hy ↦ hall y (by simp [hy])

private lemma sublist_eq_of_length_eq {α : Type*} :
    ∀ {l₁ l₂ : List α}, List.Sublist l₁ l₂ → l₁.length = l₂.length → l₁ = l₂
  | _, _, .slnil, _ => rfl
  | _, _, .cons _ h, hlen => absurd h.length_le (by simp at hlen; omega)
  | _, _, .cons_cons _ h, hlen =>
    congrArg (_ :: ·) (sublist_eq_of_length_eq h (by simp at hlen; omega))

private lemma length_filter_range_getElem? (buf : List ℕ) (a : ℕ) :
    ((List.range buf.length).filter (fun i ↦ decide (buf[i]? = some a))).length =
      buf.count a := by
  have hrange : List.range buf.length = (List.finRange buf.length).map Fin.val :=
    List.ext_getElem (by simp) (fun _ _ _ ↦ by simp)
  have hbuf : buf = (List.finRange buf.length).map (fun i ↦ buf[i]) :=
    List.ext_getElem (by simp) (fun _ _ _ ↦ by simp)
  have hcnt : buf.count a = (buf.filter (· == a)).length := by
    rw [List.count, List.countP_eq_length_filter]
  rw [hrange, List.filter_map, List.length_map, hcnt]
  conv_rhs => rw [hbuf, List.filter_map, List.length_map]
  congr 1; apply List.filter_congr; intro i _
  rw [Bool.eq_iff_iff]; simp

private lemma removeIndices_filter_range_eq (buf : List ℕ) (a : ℕ) :
    removeIndices buf ((List.range buf.length).filter (fun i ↦ decide (buf[i]? = some a))) =
      buf.filter (fun x ↦ decide (x ≠ a)) := by
  have hbuf : (List.finRange buf.length).map (fun i ↦ buf[i]) = buf :=
    List.ext_getElem (by simp) (fun _ _ _ ↦ by simp)
  calc removeIndices buf
        ((List.range buf.length).filter (fun i ↦ decide (buf[i]? = some a)))
      = ((List.finRange buf.length).filter (fun i ↦ decide (buf[i] ≠ a))).map
          (fun i ↦ buf[i]) := by
          rw [removeIndices]; congr 1; apply List.filter_congr; intro i _; simp
    _ = ((List.finRange buf.length).map (fun i ↦ buf[i])).filter (fun x ↦ decide (x ≠ a)) := by
          rw [List.filter_map]; rfl
    _ = buf.filter (fun x ↦ decide (x ≠ a)) := by rw [hbuf]

private lemma sublist_filter_range_of_isOrderIsoWord {buf idxs : List ℕ} {a r : ℕ}
    (hr : 1 ≤ r) (hsub : List.Sublist idxs (List.range buf.length))
    (hiso : IsOrderIsoWord (idxs.map (fun i ↦ buf[i]?.getD 0) ++ [a]) (List.replicate r 0)) :
    List.Sublist idxs ((List.range buf.length).filter (fun i ↦ decide (buf[i]? = some a))) := by
  have hall := ((isOrderIsoWord_append_replicate_zero_iff hr).mp hiso).2
  have hself : idxs.filter (fun i ↦ decide (buf[i]? = some a)) = idxs :=
    List.filter_eq_self.mpr fun i hi ↦ by
      have hi_lt : i < buf.length := List.mem_range.mp (hsub.subset hi)
      have hval : buf[i]?.getD 0 = a := hall _ (List.mem_map_of_mem hi)
      rw [List.getElem?_eq_getElem hi_lt] at hval ⊢
      exact decide_eq_true (congrArg some hval)
  exact hself ▸ hsub.filter (fun i ↦ decide (buf[i]? = some a))

private lemma stepPersecute_replicate_of_count_lt {buf : List ℕ} {a r : ℕ} (hr : 1 ≤ r)
    (hcnt : buf.count a < r - 1) :
    stepPersecute {List.replicate r 0} buf a = buf ++ [a] := by
  rw [stepPersecute, Finset.fold_singleton]
  have hbm : bestMatchForWord buf a (List.replicate r 0) = none := by
    simp only [bestMatchForWord, List.length_replicate, show 0 < r by omega, ↓reduceIte]
    have hflt : (((List.range buf.length).sublistsLen (r - 1)).filter fun idxs ↦
        decide (IsOrderIsoWord (idxs.map (fun i ↦ buf[i]?.getD 0) ++ [a])
          (List.replicate r 0))) = [] := by
      rw [List.filter_eq_nil_iff]; intro idxs hidxs
      rcases List.mem_sublistsLen.mp hidxs with ⟨hsub, hlen⟩
      rw [decide_eq_true_eq]; intro hiso
      have hle := (sublist_filter_range_of_isOrderIsoWord hr hsub hiso).length_le
      rw [hlen, length_filter_range_getElem?] at hle; omega
    rw [hflt]; rfl
  rw [hbm]; rfl

private lemma stepPersecute_replicate_of_count_eq {buf : List ℕ} {a r : ℕ} (hr : 1 ≤ r)
    (hcnt : buf.count a = r - 1) :
    stepPersecute {List.replicate r 0} buf a = buf.filter (fun x ↦ decide (x ≠ a)) := by
  rw [stepPersecute, Finset.fold_singleton]
  let idxs₀ := (List.range buf.length).filter (fun i ↦ decide (buf[i]? = some a))
  let L := ((List.range buf.length).sublistsLen (r - 1)).filter fun idxs ↦
    decide (IsOrderIsoWord (idxs.map (fun i ↦ buf[i]?.getD 0) ++ [a]) (List.replicate r 0))
  have hlen₀ : idxs₀.length = r - 1 := (length_filter_range_getElem? buf a).trans hcnt
  have hmem₀ : idxs₀ ∈ L := by
    simp only [L, List.mem_filter, List.mem_sublistsLen, decide_eq_true_eq]
    refine ⟨⟨List.filter_sublist, hlen₀⟩,
      (isOrderIsoWord_append_replicate_zero_iff hr).mpr ⟨by simp [hlen₀], fun x hx ↦ ?_⟩⟩
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    rw [decide_eq_true_eq.mp (List.mem_filter.mp hi).2]; rfl
  have hall : ∀ idxs ∈ L, idxs = idxs₀ := fun idxs hidxs ↦ by
    simp only [L, List.mem_filter, List.mem_sublistsLen, decide_eq_true_eq] at hidxs
    exact sublist_eq_of_length_eq
      (sublist_filter_range_of_isOrderIsoWord hr hidxs.1.1 hidxs.2)
      (hidxs.1.2.trans hlen₀.symm)
  have hbm : bestMatchForWord buf a (List.replicate r 0) = some idxs₀ := by
    simp only [bestMatchForWord, List.length_replicate, show 0 < r by omega, ↓reduceIte]
    exact foldl_minLexAt_eq_of_mem buf.length idxs₀ L none (Or.inl rfl) (Or.inl hmem₀) hall
  rw [hbm]; exact removeIndices_filter_range_eq buf a

private lemma count_filter_ne (l : List ℕ) (a b : ℕ) :
    (l.filter (fun y ↦ decide (y ≠ a))).count b = if b = a then 0 else l.count b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      rw [List.filter_cons_of_neg (by simp), ih]
      by_cases hbx : b = x
      · subst hbx; simp
      · rw [ite_eq_right hbx, ite_eq_right hbx, List.count_cons_of_ne (Ne.symm hbx)]
    · rw [List.filter_cons_of_pos (by simp [hxa]), List.count_cons, List.count_cons, ih]
      by_cases hba : b = a
      · subst hba; simp [beq_eq_false_iff_ne.mpr hxa]
      · simp [hba]

private lemma list_length_eq_sum_count {L : List ℕ} {S : Finset ℕ} (hS : ∀ y ∈ L, y ∈ S) :
    L.length = ∑ y ∈ S, L.count y := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ S := hS x List.mem_cons_self
    have hxs : xs.length = ∑ y ∈ S, xs.count y :=
      ih fun y hy ↦ hS y (List.mem_cons_of_mem x hy)
    have hsum : ∑ y ∈ S, (x :: xs).count y =
        ∑ y ∈ S, xs.count y + ∑ y ∈ S, if y = x then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rcases eq_or_ne y x with rfl | hyx
      · simp
      · simp [hyx, hyx.symm]
    rw [List.length_cons, hxs, hsum, Finset.sum_ite_eq' S x (fun _ ↦ 1), ite_eq_left hx]

/-- Minimum vertex of the edge containing `i` in `M`. -/
@[expose] def minOfPart {r n : ℕ} (M : OrderedMatching r n) (i : Fin (r * n)) : Fin (r * n) :=
  (M.toFinpartition.part i).min' ⟨i, M.toFinpartition.mem_part (Finset.mem_univ i)⟩

/-- Canonical first-appearance label of an edge `e` in `M`. -/
@[expose] def edgeLabel {r n : ℕ} (M : OrderedMatching r n) (e : Finset (Fin (r * n))) : ℕ :=
  if he : e.Nonempty then ((Finset.univ.image (M.minOfPart)).filter (· < e.min' he)).card else 0

/-- The canonical `r`-fold Gauss word of `M : OrderedMatching r n` (of length `r * n`), assigning
distinct labels `0, ..., n - 1` (ordered by first appearance) to the edges of `M`. -/
@[expose] def toGaussWord {r n : ℕ} (M : OrderedMatching r n) : List ℕ :=
  (List.finRange (r * n)).map fun i ↦ M.edgeLabel (M.toFinpartition.part i)

private lemma edgeLabel_injOn {r n : ℕ} (M : OrderedMatching r n) :
    Set.InjOn M.edgeLabel M.parts := by
  intro e₁ he₁ e₂ he₂ heq
  have h1 := M.toFinpartition.nonempty_of_mem_parts he₁
  have h2 := M.toFinpartition.nonempty_of_mem_parts he₂
  let m₁ := e₁.min' h1; let m₂ := e₂.min' h2
  have hp1 : M.toFinpartition.part m₁ = e₁ := M.toFinpartition.part_eq_of_mem he₁ (e₁.min'_mem h1)
  have hp2 : M.toFinpartition.part m₂ = e₂ := M.toFinpartition.part_eq_of_mem he₂ (e₂.min'_mem h2)
  have hm1 : m₁ ∈ Finset.univ.image M.minOfPart :=
    Finset.mem_image.mpr ⟨m₁, Finset.mem_univ _, by dsimp only [minOfPart]; simp_rw [hp1]; rfl⟩
  have hm2 : m₂ ∈ Finset.univ.image M.minOfPart :=
    Finset.mem_image.mpr ⟨m₂, Finset.mem_univ _, by dsimp only [minOfPart]; simp_rw [hp2]; rfl⟩
  have hlt_absurd : ∀ {x y : Fin (r * n)}, x ∈ Finset.univ.image M.minOfPart → x < y →
      ((Finset.univ.image M.minOfPart).filter (· < x)).card <
        ((Finset.univ.image M.minOfPart).filter (· < y)).card := fun {x y} hx hxy ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        lt_trans (Finset.mem_filter.mp hz).2 hxy⟩, fun h ↦ by
        have hm : x ∈ (Finset.univ.image M.minOfPart).filter (· < x) := by
          rw [h]; exact Finset.mem_filter.mpr ⟨hx, hxy⟩
        exact lt_irrefl x (Finset.mem_filter.mp hm).2⟩)
  rw [edgeLabel, dite_eq_left h1, edgeLabel, dite_eq_left h2] at heq
  rcases lt_trichotomy m₁ m₂ with hlt | hmeq | hgt
  · exact absurd heq (ne_of_lt (hlt_absurd hm1 hlt))
  · exact M.toFinpartition.eq_of_mem_parts he₁ he₂ (e₁.min'_mem h1)
      (by change m₁ ∈ e₂; rw [hmeq]; exact e₂.min'_mem h2)
  · exact absurd heq.symm (ne_of_lt (hlt_absurd hm2 hgt))

private lemma list_take_succ {α : Type*} (L : List α) (k : ℕ) (hk : k < L.length) :
    L.take (k + 1) = L.take k ++ [L[k]] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a t ih => cases k with | zero => simp | succ k' => simp only [List.take_succ_cons,
      ih k' (Nat.lt_of_succ_lt_succ hk), List.cons_append, List.getElem_cons_succ]

private lemma prefixFinset_succ_eq_insert {N k : ℕ} (hk : k < N) :
    prefixFinset N (k + 1) = insert (⟨k, hk⟩ : Fin N) (prefixFinset N k) := by
  ext y; simp only [mem_prefixFinset, Finset.mem_insert, Fin.ext_iff]; omega

private lemma persecuteWord_replicate_inv {r n : ℕ} (hr : 2 ≤ r) (M : OrderedMatching r n)
    (k : ℕ) :
    (∀ y ∈ persecuteWord {List.replicate r 0} (M.toGaussWord.take k),
      y ∈ M.parts.image M.edgeLabel) ∧
    ∀ e ∈ M.parts,
      (persecuteWord {List.replicate r 0} (M.toGaussWord.take k)).count (M.edgeLabel e) =
        #(e ∩ prefixFinset (r * n) k) % r := by
  have hr1 : 1 ≤ r := by omega
  induction k with
  | zero => simp [persecuteWord]
  | succ k ih =>
    have hlen : M.toGaussWord.length = r * n := by simp [toGaussWord]
    by_cases hk : k < r * n
    · let x : Fin (r * n) := ⟨k, hk⟩
      let e := M.toFinpartition.part x
      let a := M.edgeLabel e
      let buf := persecuteWord {List.replicate r 0} (M.toGaussWord.take k)
      have hstep : persecuteWord {List.replicate r 0} (M.toGaussWord.take (k + 1)) =
          stepPersecute {List.replicate r 0} buf a := by
        rw [list_take_succ M.toGaussWord k (hlen ▸ hk),
          show M.toGaussWord[k]'(hlen ▸ hk) = a by simp [toGaussWord, a, e, x],
          persecuteWord, List.foldl_append]; rfl
      have heM : e ∈ M.parts := M.toFinpartition.part_mem.mpr (Finset.mem_univ x)
      have hxe : x ∈ e := M.toFinpartition.mem_part (Finset.mem_univ x)
      have hce_succ : #(e ∩ prefixFinset (r * n) (k + 1)) =
          #(e ∩ prefixFinset (r * n) k) + 1 := by
        have hx_not : x ∉ e ∩ prefixFinset (r * n) k := by simp [x]
        have hins : e ∩ prefixFinset (r * n) (k + 1) =
            insert x (e ∩ prefixFinset (r * n) k) := by
          rw [prefixFinset_succ_eq_insert hk]; ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hye, hyp⟩ ↦ hyp.elim Or.inl fun h ↦ Or.inr ⟨hye, h⟩,
            fun h ↦ h.elim (fun hyx ↦ ⟨hyx ▸ hxe, Or.inl hyx⟩) fun ⟨hye, hyp⟩ ↦ ⟨hye, Or.inr hyp⟩⟩
        rw [hins, Finset.card_insert_of_notMem hx_not]
      have hce_le : #(e ∩ prefixFinset (r * n) k) + 1 ≤ r := by
        rw [← hce_succ]
        exact (Finset.card_le_card Finset.inter_subset_left).trans_eq (M.card_part e heM)
      have hcnt_a : buf.count a = #(e ∩ prefixFinset (r * n) k) := by
        change (persecuteWord {List.replicate r 0} (M.toGaussWord.take k)).count
          (M.edgeLabel e) = _
        rw [ih.2 e heM, Nat.mod_eq_of_lt (by omega)]
      have hother : ∀ {e'}, e' ∈ M.parts → e' ≠ e →
          e' ∩ prefixFinset (r * n) (k + 1) = e' ∩ prefixFinset (r * n) k :=
        fun {e'} he' hee' ↦ by
        have hx_not : x ∉ e' := fun hxe' ↦
          hee' (M.toFinpartition.eq_of_mem_parts he' heM hxe' hxe)
        rw [prefixFinset_succ_eq_insert hk]; ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨hye', hyp⟩ ↦ ⟨hye', hyp.resolve_left fun hyx ↦ by
            change y = x at hyx; exact hx_not (hyx ▸ hye')⟩,
          fun ⟨hye', hyp⟩ ↦ ⟨hye', Or.inr hyp⟩⟩
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hce_le) with hlt | heq
      · rw [hstep, stepPersecute_replicate_of_count_lt hr1 (hcnt_a ▸ hlt)]
        refine ⟨fun y hy ↦ ?_, fun e' he' ↦ ?_⟩
        · rcases List.mem_append.mp hy with hy | hy
          · exact ih.1 y hy
          · rw [List.mem_singleton.mp hy]; exact Finset.mem_image_of_mem _ heM
        · by_cases hee' : e' = e
          · subst hee'
            change (buf ++ [a]).count a = _
            rw [List.count_append, List.count_singleton_self, hcnt_a, hce_succ,
              Nat.mod_eq_of_lt (by omega)]
          · have hne_lbl : M.edgeLabel e' ≠ a := fun h ↦ hee' (edgeLabel_injOn M he' heM h)
            have hc_sing : ([a] : List ℕ).count (M.edgeLabel e') = 0 := by
              simp [hne_lbl.symm]
            rw [List.count_append, hc_sing, add_zero, ih.2 e' he', hother he' hee']
      · rw [hstep, stepPersecute_replicate_of_count_eq hr1 (hcnt_a.trans heq)]
        refine ⟨fun y hy ↦ ih.1 y (List.mem_of_mem_filter hy), fun e' he' ↦ ?_⟩
        rw [count_filter_ne]
        by_cases hee' : e' = e
        · subst hee'
          rw [ite_eq_left rfl, hce_succ, heq, show r - 1 + 1 = r by omega, Nat.mod_self]
        · have hne_lbl : M.edgeLabel e' ≠ a := fun h ↦ hee' (edgeLabel_injOn M he' heM h)
          rw [ite_eq_right hne_lbl, ih.2 e' he', hother he' hee']
    · have hk_ge : r * n ≤ k := not_lt.mp hk
      have hk_len : M.toGaussWord.length ≤ k := hlen ▸ hk_ge
      rw [List.take_of_length_le (hk_len.trans (Nat.le_succ k)), ← List.take_of_length_le hk_len]
      refine ⟨ih.1, fun e he ↦ ?_⟩
      rw [ih.2 e he, prefixFinset_eq_univ_of_le hk_ge,
        prefixFinset_eq_univ_of_le (hk_ge.trans (Nat.le_succ k))]

/-- For `2 ≤ r` and `\mathcal{J} = \{A^r\}`, the length of
`(M.toGaussWord.take k) / \{A^r\}` equals the sockuence entry `M.sockuence k`. -/
theorem length_persecuteWord_replicate_take_toGaussWord {r n : ℕ} (hr : 2 ≤ r)
    (M : OrderedMatching r n) (k : ℕ) :
    (persecuteWord {List.replicate r 0} (M.toGaussWord.take k)).length = M.sockuence k := by
  have h := persecuteWord_replicate_inv hr M k
  rw [list_length_eq_sum_count h.1, Finset.sum_image (fun e₁ he₁ e₂ he₂ ↦
    edgeLabel_injOn M (Finset.mem_coe.mp he₁) (Finset.mem_coe.mp he₂))]
  have hmod : ∀ e ∈ M.parts,
      (persecuteWord {List.replicate r 0} (M.toGaussWord.take k)).count (M.edgeLabel e) =
        if e ∈ M.crossingEdges k then #(e ∩ prefixFinset (r * n) k) else 0 := fun e he ↦ by
    rw [h.2 e he]
    have hle : #(e ∩ prefixFinset (r * n) k) ≤ r :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (M.card_part e he)
    by_cases hc : e ∈ M.crossingEdges k
    · rw [ite_eq_left hc, Nat.mod_eq_of_lt (mem_crossingEdges_iff_card_inter.mp hc).2.2]
    · rw [ite_eq_right hc]
      have hc' : ¬ (0 < #(e ∩ prefixFinset (r * n) k) ∧ #(e ∩ prefixFinset (r * n) k) < r) :=
        fun h' ↦ hc (mem_crossingEdges_iff_card_inter.mpr ⟨he, h'⟩)
      rcases (by omega : #(e ∩ prefixFinset (r * n) k) = 0 ∨
          #(e ∩ prefixFinset (r * n) k) = r) with h0 | hr'
      · simp [h0]
      · simp [hr']
  have hflt : M.parts.filter (· ∈ M.crossingEdges k) = M.crossingEdges k := by
    ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h' ↦ (mem_crossingEdges_iff.mp h').1
  rw [Finset.sum_congr rfl hmod, ← Finset.sum_filter, hflt, sockuence_def]

/-- For `2 ≤ r` and `\mathcal{J} = \{A^r\}`,
`y_{\{A^r\}}(M.toGaussWord) = y(M)`. -/
theorem persecutionMax_replicate_toGaussWord {r n : ℕ} (hr : 2 ≤ r)
    (M : OrderedMatching r n) :
    persecutionMax {List.replicate r 0} M.toGaussWord = M.sockNumber := by
  rw [persecutionMax, sockNumber_def]
  have hlen : M.toGaussWord.length = r * n := by simp [toGaussWord]
  rw [hlen]; simp_rw [length_persecuteWord_replicate_take_toGaussWord hr M]
  exact le_antisymm
    (Finset.sup_le fun k _ ↦ (M.sockuence_le_sockNumber k).trans (by rw [sockNumber_def]))
    (Finset.sup_le fun k hk ↦
      Finset.le_sup (Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)))

/-- For `r = 2` and `\mathcal{J} = \{AA\}`, the length of `(M.toGaussWord.take k) / \{AA\}` equals
the sockuence entry `M.sockuence k`. -/
theorem length_persecuteWord_take_toGaussWord {n : ℕ} (M : OrderedMatching 2 n) (k : ℕ) :
    (persecuteWord {[0, 0]} (M.toGaussWord.take k)).length = M.sockuence k :=
  length_persecuteWord_replicate_take_toGaussWord (by decide) M k

/-- For `r = 2` and `\mathcal{J} = \{AA\}`, `y_{\{AA\}}(M.toGaussWord) = y(M)`. -/
theorem persecutionMax_toGaussWord {n : ℕ} (M : OrderedMatching 2 n) :
    persecutionMax {[0, 0]} M.toGaussWord = M.sockNumber :=
  persecutionMax_replicate_toGaussWord (by decide) M

/-- Gauss word of `exampleMatchingA` (`ABBCAC`). -/
theorem exampleMatchingA_toGaussWord :
    exampleMatchingA.toGaussWord = [0, 1, 1, 2, 0, 2] := by decide

/-- Gauss word of `exampleMatchingB` (`ABCBAC`). -/
theorem exampleMatchingB_toGaussWord :
    exampleMatchingB.toGaussWord = [0, 1, 2, 1, 0, 2] := by decide

/-- Gauss word of `exampleMatchingC` (`AABCDDDCBCBA`). -/
theorem exampleMatchingC_toGaussWord :
    exampleMatchingC.toGaussWord = [0, 0, 1, 2, 3, 3, 3, 2, 1, 2, 1, 0] := by decide

end WordPersecution

end OrderedMatching

end Papers.arxiv_2402_02223
