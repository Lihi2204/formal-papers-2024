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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Section 3 (Part 1a): Substitution Operator and Quotient Rules

Formalization of Section 3 (`main.tex:552-685`) of Jérôme Guyot, *On state complexity for
subword-closed languages* (`arXiv:2407.10355`).

## Main definitions

- `substWord`, `subst`, `singleSubst`, `wordSubst`: general, singular, and word substitutions
  (`main.tex:556`)
- `avoidLang`, `boundedCountLang`: `A_a = (Σ \ {a})^*` and `A[a, j] = A_a ⧢ ↓(a^j)`
  (`main.tex:603-615`)
- `epsPart`: the empty-word indicator `L^ε` (`main.tex:651`)

## Main results

- `isDownwardClosed_subst`, `isRegular_subst_of_isDownwardClosed`: downward-closed substitutions
  preserve downward closedness and regularity (`main.tex:575`)
- `downClosure_subst`: commutation `↓(ρ(L)) = (↓ ∘ ρ)(↓(L))` for nonempty `K_a` (`main.tex:593`)
- `quotientComplexity_exp_lower_bound_subst` and `example_exp_subst_easy`: exponential lower
  bounds `∏ (m_i + 2) = ∏ κ(K_i)` and `2^n` (`main.tex:603-630`)
- `quotientComplexity_singleSubst_downClosure_singleton`: `κ(↓(u)^{a ← ↓(v)}) ≤ κ(↓(u))κ(↓(v))`
  (`main.tex:638`)
- `leftQuotient_singleton_char`, `leftQuotient_add`, `leftQuotient_mul_char`,
  `leftQuotient_mul_char_of_isDownwardClosed`, `singleSubst_zero_eq_one_of_isDownwardClosed`
  (`main.tex:651-684`)
-/

public section

namespace Papers.arxiv_2407_10355

open scoped List

variable {α β : Type*}

/-! ### Substitution operator (`main.tex:556-599`) -/

/-- Definition `def_substitution` (`main.tex:556-562`), on a word:
`ρ(a₁ ⋯ aₘ) = K(a₁) ⋯ K(aₘ)` with `ρ([]) = {[]}`. -/
def substWord (K : α → Language β) : List α → Language β
  | [] => 1
  | a :: w => K a * substWord K w

/-- `substWord K [] = 1`. -/
@[simp]
theorem substWord_nil (K : α → Language β) : substWord K [] = 1 := by
  simp [substWord]

/-- `substWord K (a :: w) = K a * substWord K w`. -/
@[simp]
theorem substWord_cons (K : α → Language β) (a : α) (w : List α) :
    substWord K (a :: w) = K a * substWord K w := by
  simp [substWord]

/-- `substWord` is a monoid homomorphism on words: `ρ(u ++ v) = ρ(u) * ρ(v)`. -/
theorem substWord_append (K : α → Language β) (u v : List α) :
    substWord K (u ++ v) = substWord K u * substWord K v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, mul_assoc]

/-- `substWord` on a single-letter word `[a]`. -/
theorem substWord_singleton (K : α → Language β) (a : α) :
    substWord K [a] = K a := by
  simp

/-- Definition `def_substitution` (`main.tex:563-566`), lifted to languages:
`ρ(L) = ⋃_{w ∈ L} ρ(w)`. -/
def subst (K : α → Language β) (L : Language α) : Language β :=
  { z | ∃ w ∈ L, z ∈ substWord K w }

/-- Membership in `subst K L`. -/
@[simp]
theorem mem_subst {K : α → Language β} {L : Language α} {z : List β} :
    z ∈ subst K L ↔ ∃ w ∈ L, z ∈ substWord K w := by
  unfold subst; rfl

/-- Singular substitution `L^{a ← K}` replacing `a` by `K` and leaving other letters fixed
(`main.tex:568`). -/
def singleSubst [DecidableEq α] (a : α) (K : Language α) (L : Language α) : Language α :=
  subst (fun c ↦ if c = a then K else {[c]}) L

/-- Membership in `singleSubst a K L`. -/
theorem mem_singleSubst [DecidableEq α] {a : α} {K L : Language α} {z : List α} :
    z ∈ singleSubst a K L ↔
      ∃ w ∈ L, z ∈ substWord (fun c ↦ if c = a then K else {[c]}) w := by
  unfold singleSubst; exact mem_subst

/-- Word substitution `u^{a ← v}` replacing each occurrence of `a` in `u` by `v`
(`main.tex:568, 639`). -/
def wordSubst [DecidableEq α] (a : α) (v : List α) (u : List α) : List α :=
  u.flatMap fun c ↦ if c = a then v else [c]

/-- `subst K 0 = 0`. -/
@[simp]
theorem subst_zero (K : α → Language β) : subst K 0 = 0 := by
  ext z; simp

/-- `subst K 1 = 1`. -/
@[simp]
theorem subst_one (K : α → Language β) : subst K 1 = 1 := by
  ext z; simp [Language.mem_one]

/-- `subst K {w} = substWord K w`. -/
@[simp]
theorem subst_singleton (K : α → Language β) (w : List α) :
    subst K ({w} : Language α) = substWord K w := by
  ext z; simp

/-- `subst K (L₁ + L₂) = subst K L₁ + subst K L₂`. -/
theorem subst_add (K : α → Language β) (L₁ L₂ : Language α) :
    subst K (L₁ + L₂) = subst K L₁ + subst K L₂ := by
  ext z
  simp only [mem_subst, Language.mem_add]
  constructor
  · rintro ⟨w, hw | hw, hz⟩
    · exact Or.inl ⟨w, hw, hz⟩
    · exact Or.inr ⟨w, hw, hz⟩
  · rintro (⟨w, hw, hz⟩ | ⟨w, hw, hz⟩)
    · exact ⟨w, Or.inl hw, hz⟩
    · exact ⟨w, Or.inr hw, hz⟩

/-- `subst K (L₁ * L₂) = subst K L₁ * subst K L₂`. -/
theorem subst_mul (K : α → Language β) (L₁ L₂ : Language α) :
    subst K (L₁ * L₂) = subst K L₁ * subst K L₂ := by
  ext z
  simp only [mem_subst, Language.mem_mul]
  constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, hz⟩
    rw [substWord_append, Language.mem_mul] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, ⟨u, hu, hx⟩, y, ⟨v, hv, hy⟩, rfl⟩
  · rintro ⟨x, ⟨u, hu, hx⟩, y, ⟨v, hv, hy⟩, rfl⟩
    refine ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, ?_⟩
    rw [substWord_append, Language.mem_mul]
    exact ⟨x, hx, y, hy, rfl⟩

/-- `substWord` is monotone in `K`. -/
theorem substWord_mono {K₁ K₂ : α → Language β} (h : ∀ a, K₁ a ≤ K₂ a) (w : List α) :
    substWord K₁ w ≤ substWord K₂ w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [substWord_cons, substWord_cons]
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, h a hx, y, ih hy, rfl⟩

/-- `subst` is monotone in both `K` and `L`. -/
theorem subst_mono {K₁ K₂ : α → Language β} {L₁ L₂ : Language α}
    (hK : ∀ a, K₁ a ≤ K₂ a) (hL : L₁ ≤ L₂) : subst K₁ L₁ ≤ subst K₂ L₂ := by
  intro z hz
  rcases mem_subst.mp hz with ⟨w, hw, hzw⟩
  exact mem_subst.mpr ⟨w, hL hw, substWord_mono hK w hzw⟩

/-- `subst` commutes with `iSup`. -/
theorem subst_iSup {ι : Type*} (K : α → Language β) (f : ι → Language α) :
    subst K (⨆ i, f i) = ⨆ i, subst K (f i) := by
  ext z
  simp only [mem_subst, Language.mem_iSup]
  constructor
  · rintro ⟨w, ⟨i, hw⟩, hz⟩; exact ⟨i, w, hw, hz⟩
  · rintro ⟨i, w, hw, hz⟩; exact ⟨w, ⟨i, hw⟩, hz⟩

/-- `subst K (L∗) = (subst K L)∗`. -/
theorem subst_kstar (K : α → Language β) (L : Language α) :
    subst K (KStar.kstar L) = KStar.kstar (subst K L) := by
  have hpow : ∀ n : ℕ, subst K (L ^ n) = (subst K L) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, subst_mul, ih]
  rw [Language.kstar_eq_iSup_pow, Language.kstar_eq_iSup_pow, subst_iSup]
  congr 1; funext n; exact hpow n

/-- `substWord` of a letter-by-word substitution `{v}` is `{wordSubst a v u}`. -/
theorem substWord_wordSubst [DecidableEq α] (a : α) (v u : List α) :
    substWord (fun c ↦ if c = a then ({v} : Language α) else {[c]}) u = {wordSubst a v u} := by
  induction u with
  | nil =>
    ext z; simp [wordSubst, Language.mem_one]
  | cons c u ih =>
    ext z
    rw [substWord_cons, ih, Language.mem_mul]
    simp only [wordSubst, List.flatMap_cons]
    split_ifs with hca
    · constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        have hx' : x = v := hx
        have hy' : y = u.flatMap (fun c ↦ if c = a then v else [c]) := hy
        subst hx' hy'; rfl
      · intro hz
        have hz' : z = v ++ u.flatMap (fun c ↦ if c = a then v else [c]) := hz
        exact ⟨v, rfl, _, rfl, hz'.symm⟩
    · constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        have hx' : x = [c] := hx
        have hy' : y = u.flatMap (fun c ↦ if c = a then v else [c]) := hy
        subst hx' hy'; rfl
      · intro hz
        have hz' : z = [c] ++ u.flatMap (fun c ↦ if c = a then v else [c]) := hz
        exact ⟨[c], rfl, _, rfl, hz'.symm⟩

/-- Length of `wordSubst a v u`. -/
theorem length_wordSubst [DecidableEq α] (a : α) (v u : List α) :
    (wordSubst a v u).length = u.length - u.count a + u.count a * v.length := by
  induction u with
  | nil => simp [wordSubst]
  | cons c u ih =>
    have hcle : u.count a ≤ u.length := List.count_le_length
    unfold wordSubst at ih ⊢
    by_cases hca : c = a
    · subst hca
      simp only [List.flatMap_cons, ↓reduceIte, List.length_append, List.length_cons,
        List.count_cons_self]
      have hmul : (u.count c + 1) * v.length = u.count c * v.length + v.length := by ring
      omega
    · simp only [List.flatMap_cons, hca, ↓reduceIte, List.length_append, List.length_cons,
        List.length_nil, List.count_cons_of_ne hca, ih]
      omega

/-- Proposition `subts_closed` (`main.tex:575-591`), on words: downward-closed `K_a` implies
`substWord K w` is downward closed. -/
theorem isDownwardClosed_substWord {K : α → Language β} (hK : ∀ a, IsDownwardClosed (K a))
    (w : List α) : IsDownwardClosed (substWord K w) := by
  induction w with
  | nil =>
    rw [substWord_nil, isDownwardClosed_iff]
    intro x y hxy hy
    rw [Language.mem_one] at hy ⊢
    exact List.sublist_nil.mp (hy ▸ hxy)
  | cons a w ih =>
    rw [substWord_cons, isDownwardClosed_iff]
    intro x y hxy hy
    rw [Language.mem_mul] at hy ⊢
    rcases hy with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rcases List.sublist_append_iff.mp hxy with ⟨x₁, x₂, rfl, hx₁, hx₂⟩
    exact ⟨x₁, isDownwardClosed_iff.mp (hK a) hx₁ hz₁,
      x₂, isDownwardClosed_iff.mp ih hx₂ hz₂, rfl⟩

/-- Proposition `subts_closed` (`main.tex:575-591`): if every `K a` is downward closed, then
`subst K L` is downward closed (for any `L`). -/
theorem isDownwardClosed_subst {K : α → Language β} (hK : ∀ a, IsDownwardClosed (K a))
    (L : Language α) : IsDownwardClosed (subst K L) := by
  rw [isDownwardClosed_iff]
  intro x y hxy hy
  rcases mem_subst.mp hy with ⟨w, hw, hyw⟩
  exact mem_subst.mpr ⟨w, hw, isDownwardClosed_iff.mp (isDownwardClosed_substWord hK w) hxy hyw⟩

/-- Corollary of Proposition `subts_closed` (`main.tex:577`): over a finite alphabet `β`,
a downward-closed substitution yields a regular language (via Haines' theorem). -/
theorem isRegular_subst_of_isDownwardClosed [Finite β] {K : α → Language β}
    (hK : ∀ a, IsDownwardClosed (K a)) (L : Language α) :
    (subst K L).IsRegular :=
  isRegular_of_isDownwardClosed (isDownwardClosed_subst hK L)

/-- Remark `commutation dc` (`main.tex:593-598`): if every `K a` is nonempty, then
`↓(subst K L) = subst (↓ ∘ K) (↓(L))`. -/
theorem downClosure_subst {K : α → Language β} (hne : ∀ a, ∃ y, y ∈ K a) (L : Language α) :
    downClosure (subst K L) = subst (fun a ↦ downClosure (K a)) (downClosure L) := by
  apply le_antisymm
  · have hsub : subst K L ≤ subst (fun a ↦ downClosure (K a)) (downClosure L) :=
      subst_mono (fun a ↦ subset_downClosure (K a)) (subset_downClosure L)
    intro x hx
    rcases mem_downClosure.mp hx with ⟨y, hy, hxy⟩
    exact isDownwardClosed_iff.mp
      (isDownwardClosed_subst (fun a ↦ isDownwardClosed_downClosure (K a)) (downClosure L))
      hxy (hsub hy)
  · intro x hx
    rcases mem_subst.mp hx with ⟨w, hw, hxw⟩
    rcases mem_downClosure.mp hw with ⟨u, hu, hwu⟩
    suffices hlift : ∀ {w u : List α}, w <+ u →
        ∀ {x : List β}, x ∈ substWord (fun a ↦ downClosure (K a)) w →
          ∃ y ∈ substWord K u, x <+ y by
      rcases hlift hwu hxw with ⟨y, hy, hxy⟩
      exact mem_downClosure.mpr ⟨y, mem_subst.mpr ⟨u, hu, hy⟩, hxy⟩
    intro w' u' hsub
    induction hsub with
    | slnil =>
      intro x hx
      rw [substWord_nil, Language.mem_one] at hx
      subst hx
      exact ⟨[], by simp [Language.mem_one], .slnil⟩
    | @cons w₁ u₁ c _ ih =>
      intro x hx
      rcases ih hx with ⟨y, hy, hxy⟩
      rcases hne c with ⟨z, hz⟩
      refine ⟨z ++ y, ?_, hxy.trans (List.sublist_append_right z y)⟩
      rw [substWord_cons, Language.mem_mul]
      exact ⟨z, hz, y, hy, rfl⟩
    | @cons_cons w₁ u₁ c _ ih =>
      intro x hx
      rw [substWord_cons, Language.mem_mul] at hx
      rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rcases mem_downClosure.mp hx₁ with ⟨z₁, hz₁, hx₁z₁⟩
      rcases ih hx₂ with ⟨z₂, hz₂, hx₂z₂⟩
      refine ⟨z₁ ++ z₂, ?_, hx₁z₁.append hx₂z₂⟩
      rw [substWord_cons, Language.mem_mul]
      exact ⟨z₁, hz₁, z₂, hz₂, rfl⟩

/-! ### Exponential lower bound for general substitution (`main.tex:603-646`) -/

/-- The language `A_a = (Σ \ {a})^*` of words avoiding letter `a` (`main.tex:605, 614`). -/
def avoidLang (a : α) : Language α :=
  { w | a ∉ w }

/-- Membership in `avoidLang a`. -/
@[simp]
theorem mem_avoidLang {a : α} {w : List α} : w ∈ avoidLang a ↔ a ∉ w := by
  unfold avoidLang; rfl

/-- The language `A[a, j]` of words with at most `j` occurrences of `a` (`main.tex:614`). -/
def boundedCountLang [DecidableEq α] (a : α) (j : ℕ) : Language α :=
  { w | w.count a ≤ j }

/-- Membership in `boundedCountLang a j`. -/
@[simp]
theorem mem_boundedCountLang [DecidableEq α] {a : α} {j : ℕ} {w : List α} :
    w ∈ boundedCountLang a j ↔ w.count a ≤ j := by
  unfold boundedCountLang; rfl

/-- Every word is a shuffle of its `p`-filtered and `(!p)`-filtered subwords. -/
private theorem shuffleWord_filter_partition (p : α → Bool) (w : List α) :
    ShuffleWord (w.filter p) (w.filter (fun c ↦ !p c)) w := by
  induction w with
  | nil => exact .nil
  | cons c ws ih =>
    cases hpc : p c
    · simp only [List.filter_cons, hpc, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact .right c ih
    · simp only [List.filter_cons, hpc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact .left c ih

/-- `A[a, j] = A_a ⧢ ↓(a^j)` (`main.tex:614`). -/
theorem boundedCountLang_eq_shuffle [DecidableEq α] (a : α) (j : ℕ) :
    boundedCountLang a j =
      shuffle (avoidLang a) (downClosure ({List.replicate j a} : Language α)) := by
  ext w
  rw [mem_boundedCountLang, mem_shuffle]
  constructor
  · intro hcnt
    refine ⟨w.filter (fun c ↦ decide (c ≠ a)), ?_, w.filter (fun c ↦ decide (c = a)), ?_, ?_⟩
    · rw [mem_avoidLang]
      intro hmem
      have := (List.mem_filter.mp hmem).2
      simp at this
    · rw [mem_downClosure_singleton]
      have hfil : w.filter (fun c ↦ decide (c = a)) = List.replicate (w.count a) a := by
        apply List.eq_replicate_iff.mpr
        refine ⟨?_, fun b hb ↦ of_decide_eq_true (List.mem_filter.mp hb).2⟩
        rw [List.count_eq_length_filter]
        have hpred : (fun c : α ↦ decide (c = a)) = fun x ↦ x == a := by
          funext c; by_cases h : c = a <;> simp [h]
        rw [hpred]
      rw [hfil]
      exact (List.replicate_sublist_replicate a).mpr hcnt
    · have hp : (fun c ↦ !decide (c ≠ a)) = fun c ↦ decide (c = a) := by
        funext c; by_cases h : c = a <;> simp [h]
      simpa [hp] using shuffleWord_filter_partition (fun c ↦ decide (c ≠ a)) w
  · rintro ⟨t, ht, v, hv, hsh⟩
    have hperm : w.Perm (t ++ v) := hsh.perm
    have hcnt_eq : w.count a = t.count a + v.count a := by
      rw [hperm.count_eq, List.count_append]
    have ht0 : t.count a = 0 := List.count_eq_zero.mpr (mem_avoidLang.mp ht)
    have hv_le : v.count a ≤ j := by
      have hsub : v <+ List.replicate j a := mem_downClosure_singleton.mp hv
      have h := hsub.count_le a
      simpa using h
    omega

/-- `κ(A[a, k]) = k + 2` for every letter `a : α` and `k : ℕ` (`main.tex:620`). -/
theorem quotientComplexity_boundedCountLang [DecidableEq α] (a : α) (k : ℕ) :
    quotientComplexity (boundedCountLang a k) = k + 2 := by
  let L := boundedCountLang a k
  let f : Fin (k + 2) → Language α := fun j ↦ L.leftQuotient (List.replicate j.1 a)
  have hQeq : quotientSet L = Set.range f := by
    ext R
    constructor
    · intro hR
      rcases mem_quotientSet.mp hR with ⟨u, rfl⟩
      refine ⟨⟨min (u.count a) (k + 1), by omega⟩, ?_⟩
      ext y
      simp only [f, L, Language.mem_leftQuotient, mem_boundedCountLang, List.count_append,
        List.count_replicate_self]
      omega
    · rintro ⟨j, rfl⟩
      exact mem_quotientSet.mpr ⟨List.replicate j.1 a, rfl⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (Ne.symm hne') (by omega)
    let y := List.replicate (k - i.1) a
    have hy : y ∈ f i ↔ y ∈ f j := by rw [hij]
    simp only [f, L, Language.mem_leftQuotient, mem_boundedCountLang, y, List.count_append,
      List.count_replicate_self] at hy
    omega
  rw [quotientComplexity_eq_ncard, hQeq, ← Set.image_univ,
    Set.ncard_image_of_injective Set.univ hfinj, Set.ncard_univ, Nat.card_fin]

/-- Helper: building a word on `[Finite α]` with prescribed letter counts `c : α → ℕ`. -/
private theorem exists_word_with_counts [Finite α] [DecidableEq α] (c : α → ℕ) :
    ∃ u : List α, ∀ a : α, u.count a = c a := by
  let _ : Fintype α := Fintype.ofFinite α
  let L : List α := Finset.univ.toList
  have hnd : L.Nodup := Finset.nodup_toList Finset.univ
  have hmem : ∀ a : α, a ∈ L := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
  refine ⟨L.flatMap fun b ↦ List.replicate (c b) b, ?_⟩
  have hcount : ∀ (xs : List α), xs.Nodup → ∀ a : α,
      (xs.flatMap fun b ↦ List.replicate (c b) b).count a = if a ∈ xs then c a else 0 := by
    intro xs hxs a
    induction xs with
    | nil => simp
    | cons b xs ih =>
      rcases List.nodup_cons.mp hxs with ⟨hbxs, hxs'⟩
      rw [List.flatMap_cons, List.count_append, ih hxs']
      by_cases hab : a = b
      · subst hab; simp [hbxs]
      · simp [hab, List.count_replicate, Ne.symm hab]
  intro a
  rw [hcount L hnd a]
  simp [hmem a]

/-- The downward-closed alphabet language `↓(Σ) = {ε} ∪ {[a] | a ∈ Σ}` (`main.tex:605, 614`). -/
def alphabetLang (α : Type*) : Language α :=
  { w | w = [] ∨ ∃ a : α, w = [a] }

/-- Membership in `alphabetLang α`. -/
@[simp]
theorem mem_alphabetLang {w : List α} : w ∈ alphabetLang α ↔ w = [] ∨ ∃ a : α, w = [a] := by
  unfold alphabetLang; rfl

/-- Proposition `exp_lower_bound_subst` (`main.tex:612-623`): for `L = {ε} ∪ Σ` and
`K_a = A[a, m_a]` on a finite alphabet `α`,
`κ(subst K L) = ∏ a, (m a + 2) = ∏ a, κ(K a)`. -/
theorem quotientComplexity_exp_lower_bound_subst [Fintype α] [DecidableEq α] (m : α → ℕ) :
    let K : α → Language α := fun a ↦ boundedCountLang a (m a)
    quotientComplexity (subst K (alphabetLang α)) = ∏ a : α, (m a + 2) ∧
      ∏ a : α, (m a + 2) = ∏ a : α, quotientComplexity (K a) := by
  intro K
  refine ⟨?_, ?_⟩
  · by_cases hEmpty : IsEmpty α
    · have hR : subst K (alphabetLang α) = 1 := by
        ext z
        rw [mem_subst, Language.mem_one]
        constructor
        · rintro ⟨w, hw, hz⟩
          rcases mem_alphabetLang.mp hw with rfl | ⟨a, -⟩
          · simpa [Language.mem_one] using hz
          · exact (hEmpty.false a).elim
        · rintro rfl
          exact ⟨[], mem_alphabetLang.mpr (Or.inl rfl), by simp [Language.mem_one]⟩
      rw [hR, Finset.univ_eq_empty, Finset.prod_empty, quotientComplexity_eq_ncard]
      have hQ : quotientSet (1 : Language α) = {1} := by
        ext R
        simp only [mem_quotientSet, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, rfl⟩
          cases x with
          | nil => simp
          | cons a _ => exact (hEmpty.false a).elim
        · rintro rfl; exact ⟨[], by simp⟩
      rw [hQ, Set.ncard_singleton]
    · rw [not_isEmpty_iff] at hEmpty
      have hR_mem : ∀ w : List α, w ∈ subst K (alphabetLang α) ↔ ∃ a : α, w.count a ≤ m a := by
        intro w
        rw [mem_subst]
        constructor
        · rintro ⟨u, hu, hwu⟩
          rcases mem_alphabetLang.mp hu with rfl | ⟨a, rfl⟩
          · obtain ⟨a₀⟩ := hEmpty
            have hw : w = [] := by simpa [Language.mem_one] using hwu
            subst hw
            exact ⟨a₀, by simp⟩
          · rw [substWord_singleton, mem_boundedCountLang] at hwu
            exact ⟨a, hwu⟩
        · rintro ⟨a, ha⟩
          refine ⟨[a], mem_alphabetLang.mpr (Or.inr ⟨a, rfl⟩), ?_⟩
          rw [substWord_singleton, mem_boundedCountLang]
          exact ha
      let Vec := ∀ a : α, Fin (m a + 2)
      let f : Vec → Language α := fun v ↦
        { y | ∃ a : α, (v a).1 + y.count a ≤ m a }
      have hquot_eq : ∀ u : List α,
          (subst K (alphabetLang α)).leftQuotient u =
            f (fun a ↦ ⟨min (u.count a) (m a + 1), by omega⟩) := by
        intro u
        ext y
        rw [Language.mem_leftQuotient, hR_mem]
        change (∃ a, (u ++ y).count a ≤ m a) ↔ ∃ a, min (u.count a) (m a + 1) + y.count a ≤ m a
        simp only [List.count_append]
        constructor <;> (rintro ⟨a, ha⟩; exact ⟨a, by omega⟩)
      have hQeq : quotientSet (subst K (alphabetLang α)) = Set.range f := by
        ext R
        constructor
        · intro hR
          rcases mem_quotientSet.mp hR with ⟨u, rfl⟩
          exact ⟨fun a ↦ ⟨min (u.count a) (m a + 1), by omega⟩, (hquot_eq u).symm⟩
        · rintro ⟨v, rfl⟩
          rcases exists_word_with_counts (fun a ↦ (v a).1) with ⟨u, hu⟩
          refine mem_quotientSet.mpr ⟨u, ?_⟩
          rw [hquot_eq u]
          congr 1; funext a; ext; dsimp only; rw [hu a]; omega
      have hfinj : Function.Injective f := by
        intro v₁ v₂ hEq
        by_contra hne
        have hex : ∃ b : α, v₁ b ≠ v₂ b := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨b, hb⟩
        have hne' : (v₁ b).1 ≠ (v₂ b).1 := fun h ↦ hb (Fin.ext h)
        wlog hlt : (v₁ b).1 < (v₂ b).1 generalizing v₁ v₂
        · exact this hEq.symm (Ne.symm hne) (Ne.symm hb) (Ne.symm hne') (by omega)
        let c : α → ℕ := fun a ↦ if a = b then m b - (v₁ b).1 else m a + 1
        rcases exists_word_with_counts c with ⟨y, hy⟩
        have hy_iff : y ∈ f v₁ ↔ y ∈ f v₂ := by rw [hEq]
        have hy₁ : y ∈ f v₁ := by
          refine ⟨b, ?_⟩
          have h1 : y.count b = m b - (v₁ b).1 := by simp [hy b, c]
          omega
        rcases hy_iff.mp hy₁ with ⟨a, ha⟩
        by_cases hab : a = b
        · subst hab
          have h1 : y.count a = m a - (v₁ a).1 := by simp [hy a, c]
          omega
        · have h1 : y.count a = m a + 1 := by simp [hy a, c, hab]
          omega
      rw [quotientComplexity_eq_ncard, hQeq, ← Set.image_univ,
        Set.ncard_image_of_injective Set.univ hfinj, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_pi]
      simp
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    exact (quotientComplexity_boundedCountLang a (m a)).symm

/-- Example `exp_subst_easy` (`main.tex:603-610`, Remark `main.tex:625-630`):
taking `m_a = 0` (`K_a = (Σ \ {a})^*`) yields `κ(ρ(L)) = 2^{|Σ|}`. -/
theorem example_exp_subst_easy [Fintype α] :
    quotientComplexity (subst avoidLang (alphabetLang α)) = 2 ^ Fintype.card α := by
  classical
  have hKeq : avoidLang (α := α) = fun a ↦ boundedCountLang a 0 := by
    funext a; ext w
    simp [List.count_eq_zero]
  rw [hKeq]
  have h := (quotientComplexity_exp_lower_bound_subst (α := α) (fun _ ↦ 0)).1
  simpa using h

/-- Proposition (`main.tex:638-646`), language equality: for single-word downward closures
`L = ↓(u)` and `K = ↓(v)`, `L^{a ← K} = ↓(u^{a ← v})`. -/
theorem singleSubst_downClosure_singleton [DecidableEq α] (a : α) (u v : List α) :
    singleSubst a (downClosure ({v} : Language α)) (downClosure ({u} : Language α)) =
      downClosure ({wordSubst a v u} : Language α) := by
  let K₀ : α → Language α := fun c ↦ if c = a then {v} else {[c]}
  have hne : ∀ c : α, ∃ y, y ∈ K₀ c := fun c ↦ by
    by_cases hca : c = a
    · exact ⟨v, by simp [K₀, hca]⟩
    · exact ⟨[c], by simp [K₀, hca]⟩
  have hKeq : (fun c ↦ downClosure (K₀ c)) =
      (fun c ↦ if c = a then downClosure ({v} : Language α)
        else downClosure ({[c]} : Language α)) := by
    funext c; split_ifs with h <;> simp [K₀, h]
  have hcomm := downClosure_subst hne ({u} : Language α)
  rw [subst_singleton, substWord_wordSubst] at hcomm
  rw [hcomm, hKeq]
  apply le_antisymm
  · refine subst_mono (fun c ↦ ?_) le_rfl
    split_ifs with h
    · exact le_rfl
    · exact subset_downClosure _
  · intro x hx
    rcases mem_subst.mp hx with ⟨w, hw, hxw⟩
    suffices hred : ∀ {w : List α} {x : List α},
        x ∈ substWord (fun c ↦ if c = a then downClosure ({v} : Language α)
          else downClosure ({[c]} : Language α)) w →
        ∃ w', w' <+ w ∧ x ∈ substWord (fun c ↦ if c = a then downClosure ({v} : Language α)
          else {[c]}) w' by
      rcases hred hxw with ⟨w', hw'w, hxw'⟩
      exact mem_subst.mpr ⟨w',
        isDownwardClosed_iff.mp (isDownwardClosed_downClosure _) hw'w hw, hxw'⟩
    intro w'
    induction w' with
    | nil =>
      intro x hx
      exact ⟨[], .slnil, by simpa using hx⟩
    | cons c ws ih =>
      intro x hx
      rw [substWord_cons, Language.mem_mul] at hx
      rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rcases ih hx₂ with ⟨ws', hws', hx₂'⟩
      by_cases hca : c = a
      · refine ⟨c :: ws', hws'.cons_cons c, ?_⟩
        rw [substWord_cons, Language.mem_mul]
        exact ⟨x₁, by simpa [hca] using hx₁, x₂, hx₂', rfl⟩
      · simp only [hca, ↓reduceIte, mem_downClosure_singleton] at hx₁
        have hcases : x₁ = [] ∨ x₁ = [c] := by
          cases hx₁ with
          | cons _ h => exact Or.inl (List.sublist_nil.mp h)
          | cons_cons _ h => rw [List.sublist_nil.mp h]; exact Or.inr rfl
        rcases hcases with rfl | rfl
        · exact ⟨ws', hws'.cons c, by simpa using hx₂'⟩
        · refine ⟨c :: ws', hws'.cons_cons c, ?_⟩
          rw [substWord_cons, Language.mem_mul]
          exact ⟨[c], by simp [hca], x₂, hx₂', rfl⟩

/-- Proposition (`main.tex:638-646`), state complexity bound: over any nonempty alphabet `α`,
`κ(↓(u)^{a ← ↓(v)}) = |u| - |u|_a + |u|_a |v| + 2 ≤ κ(↓(u)) * κ(↓(v))`. -/
theorem quotientComplexity_singleSubst_downClosure_singleton [Nonempty α] [DecidableEq α]
    (a : α) (u v : List α) :
    quotientComplexity
        (singleSubst a (downClosure ({v} : Language α)) (downClosure ({u} : Language α))) =
      u.length - u.count a + u.count a * v.length + 2 ∧
    quotientComplexity
        (singleSubst a (downClosure ({v} : Language α)) (downClosure ({u} : Language α))) ≤
      quotientComplexity (downClosure ({u} : Language α)) *
        quotientComplexity (downClosure ({v} : Language α)) := by
  rw [singleSubst_downClosure_singleton, quotientComplexity_downClosure_singleton,
    quotientComplexity_downClosure_singleton, quotientComplexity_downClosure_singleton,
    length_wordSubst]
  refine ⟨rfl, ?_⟩
  have hcle : u.count a ≤ u.length := List.count_le_length
  have hmul : u.count a * v.length ≤ u.length * v.length := Nat.mul_le_mul_right v.length hcle
  have hsub : u.length - u.count a ≤ u.length := Nat.sub_le _ _
  nlinarith

/-! ### Brzozowski quotient rules and empty substitution (`main.tex:651-684`) -/

/-- The empty-word indicator `L^ε`: `{ε}` if `ε ∈ L`, and `∅` otherwise (`main.tex:653-655`). -/
def epsPart (L : Language α) : Language α :=
  { w | w = [] ∧ [] ∈ L }

/-- Membership in `epsPart L`. -/
@[simp]
theorem mem_epsPart {L : Language α} {w : List α} : w ∈ epsPart L ↔ w = [] ∧ [] ∈ L := by
  unfold epsPart; rfl

/-- `epsPart L = 1` when `[] ∈ L`, and `0` otherwise. -/
theorem epsPart_eq_ite (L : Language α) [Decidable ([] ∈ L)] :
    epsPart L = if [] ∈ L then 1 else 0 := by
  ext w
  split_ifs with h <;> simp [Language.mem_one, h]

/-- Lemma (`main.tex:651-669`), item 1: `{[b]} / [a] = if b = a then 1 else 0`. -/
theorem leftQuotient_singleton_char [DecidableEq α] (a b : α) :
    ({[b]} : Language α).leftQuotient [a] = if b = a then 1 else 0 := by
  ext y
  rw [Language.mem_leftQuotient]
  split_ifs with h
  · subst h; simp [Language.mem_one]
  · simp [Ne.symm h]

/-- Lemma (`main.tex:651-669`), item 2: `(L + K) / x = L / x + K / x`. -/
theorem leftQuotient_add (L K : Language α) (x : List α) :
    (L + K).leftQuotient x = L.leftQuotient x + K.leftQuotient x := by
  ext y
  simp [Language.mem_leftQuotient, Language.mem_add]

/-- Lemma (`main.tex:651-669`), item 3: `(L * K) / [a] = (L / [a]) * K + L^ε * (K / [a])`. -/
theorem leftQuotient_mul_char (L K : Language α) (a : α) :
    (L * K).leftQuotient [a] = L.leftQuotient [a] * K + epsPart L * K.leftQuotient [a] := by
  ext y
  simp only [Language.mem_leftQuotient, Language.mem_add, Language.mem_mul, mem_epsPart]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    cases u with
    | nil =>
      rw [List.nil_append] at huv
      right
      exact ⟨[], ⟨rfl, hu⟩, y, by simpa [huv] using hv, by simp⟩
    | cons c u' =>
      rw [List.cons_append] at huv
      rcases List.cons.inj huv with ⟨rfl, rfl⟩
      left
      exact ⟨u', by simpa using hu, v, hv, rfl⟩
  · rintro (⟨u', hu', v, hv, rfl⟩ | ⟨_, ⟨rfl, hL⟩, v, hv, rfl⟩)
    · exact ⟨a :: u', by simpa using hu', v, hv, rfl⟩
    · exact ⟨[], hL, a :: v, by simpa using hv, rfl⟩

/-- Remark `eq_quotient` (`main.tex:671-678`): for nonempty downward-closed `L`,
`(L * K) / [a] = (L / [a]) * K + K / [a]`. -/
theorem leftQuotient_mul_char_of_isDownwardClosed {L : Language α} (hL : IsDownwardClosed L)
    (hne : ∃ w, w ∈ L) (K : Language α) (a : α) :
    (L * K).leftQuotient [a] = L.leftQuotient [a] * K + K.leftQuotient [a] := by
  rw [leftQuotient_mul_char]
  rcases hne with ⟨w, hw⟩
  have hnil : [] ∈ L := isDownwardClosed_iff.mp hL (List.nil_sublist w) hw
  have heps : epsPart L = 1 := by
    ext x; simp [Language.mem_one, hnil]
  rw [heps, one_mul]

/-- Remark (`main.tex:680-684`): for downward-closed `L`, `L^{a ← ∅} = L^{a ← {ε}}`. -/
theorem singleSubst_zero_eq_one_of_isDownwardClosed [DecidableEq α] {L : Language α}
    (hL : IsDownwardClosed L) (a : α) :
    singleSubst a 0 L = singleSubst a 1 L := by
  have h0 : ∀ w : List α,
      substWord (fun c ↦ if c = a then (0 : Language α) else {[c]}) w =
        if a ∈ w then 0 else {w} := by
    intro w
    induction w with
    | nil =>
      ext z; simp [Language.mem_one]
    | cons c ws ih =>
      rw [substWord_cons, ih]
      by_cases hca : c = a
      · subst hca; simp
      · by_cases haws : a ∈ ws
        · simp [hca, haws]
        · have hnot : a ∉ c :: ws := by simp [Ne.symm hca, haws]
          simp only [hca, ↓reduceIte, haws, hnot]
          ext z
          rw [Language.mem_mul]
          constructor
          · rintro ⟨x, hx, y, hy, rfl⟩
            have hx' : x = [c] := hx
            have hy' : y = ws := hy
            subst hx' hy'; rfl
          · intro hz
            have hz' : z = c :: ws := hz
            exact ⟨[c], rfl, ws, rfl, hz'.symm⟩
  have h1 : ∀ w : List α,
      substWord (fun c ↦ if c = a then (1 : Language α) else {[c]}) w =
        {w.filter (fun c ↦ decide (c ≠ a))} := by
    intro w
    induction w with
    | nil =>
      ext z; simp [Language.mem_one]
    | cons c ws ih =>
      rw [substWord_cons, ih]
      by_cases hca : c = a
      · subst hca; simp
      · simp only [hca, ↓reduceIte, List.filter_cons, ne_eq, not_false_eq_true, decide_true]
        ext z
        rw [Language.mem_mul]
        constructor
        · rintro ⟨x, hx, y, hy, rfl⟩
          have hx' : x = [c] := hx
          have hy' : y = ws.filter (fun d ↦ decide (d ≠ a)) := hy
          subst hx' hy'; rfl
        · intro hz
          have hz' : z = c :: ws.filter (fun d ↦ decide (d ≠ a)) := hz
          exact ⟨[c], rfl, ws.filter (fun d ↦ decide (d ≠ a)), rfl, hz'.symm⟩
  ext z
  simp only [mem_singleSubst, h0, h1]
  constructor
  · rintro ⟨w, hw, hzw⟩
    split_ifs at hzw with haw
    · exact hzw.elim
    · have hzw' : z = w := hzw
      subst z
      refine ⟨w, hw, ?_⟩
      have hwf : w.filter (fun c ↦ decide (c ≠ a)) = w :=
        List.filter_eq_self.mpr fun c hc ↦ decide_eq_true fun h ↦ haw (h ▸ hc)
      rw [hwf]; rfl
  · rintro ⟨w, hw, hzw⟩
    have hzw' : z = w.filter (fun c ↦ decide (c ≠ a)) := hzw
    subst z
    refine ⟨w.filter (fun c ↦ decide (c ≠ a)),
      isDownwardClosed_iff.mp hL List.filter_sublist hw, ?_⟩
    have hnot : a ∉ w.filter (fun c ↦ decide (c ≠ a)) := fun h ↦ by
      have := (List.mem_filter.mp h).2; simp at this
    simp

end Papers.arxiv_2407_10355

end
