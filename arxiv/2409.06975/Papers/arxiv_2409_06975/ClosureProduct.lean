module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06975.ClosureNegative

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Count

/-!
# Non-Closure of `L(RDFAwtl)` Under Shuffle, Product, Reversal, and Iteration

This module formalizes Lemma `LemLc` (c) and Corollary `CorProduct` (Section 3) from František
Mráz and Friedrich Otto, *Repetitive Finite Automata With Translucent Letters*
(`arXiv:2409.06975`).

## Main definitions

* `langBand`: `{w ∈ {a, b}* | |w|_a ≤ |w|_b ≤ 2 |w|_a}` (Lemma `LemLc` (c)).

## Main results

* `langShuffle_langEq_langTwoEq`: `L_= ⧢ L_{2=} = langBand`.
* `not_isRDFAwtlLang_langBand` (Lemma `LemLc` (c)).
* `cor_product_nonclosure` (Corollary `CorProduct`).
-/

public section

namespace Papers.arxiv_2409_06975

/-! ### Lemma 21 (c): `L = {w ∈ {a, b}* | |w|_a ≤ |w|_b ≤ 2 |w|_a} ∉ L(RDFAwtl)` -/

/-- The band language `L = {w ∈ {a, b}* | |w|_a ≤ |w|_b ≤ 2 |w|_a}` (`main.tex:1127`). -/
def langBand : Language Alpha2 :=
  {w | w.count .a ≤ w.count .b ∧ w.count .b ≤ 2 * w.count .a}

/-- Membership in `langBand`. -/
theorem mem_langBand_iff (w : List Alpha2) :
    w ∈ langBand ↔ w.count .a ≤ w.count .b ∧ w.count .b ≤ 2 * w.count .a := Iff.rfl

private theorem isShuffle_count {α : Type*} [DecidableEq α] {u v w : List α}
    (h : IsShuffle u v w) (c : α) : w.count c = u.count c + v.count c := by
  induction h with
  | nil => simp
  | left a _ ih => simp [List.count_cons, ih]; omega
  | right b _ ih => simp [List.count_cons, ih]; omega

private theorem exists_shuffle_of_counts (w : List Alpha2) :
    ∀ ka₁ kb₁ ka₂ kb₂ : ℕ,
      ka₁ + ka₂ = w.count .a → kb₁ + kb₂ = w.count .b →
      ∃ u v : List Alpha2, IsShuffle u v w ∧
        u.count .a = ka₁ ∧ u.count .b = kb₁ ∧ v.count .a = ka₂ ∧ v.count .b = kb₂ := by
  have hab : (Alpha2.a == Alpha2.b) = false := rfl
  have hba : (Alpha2.b == Alpha2.a) = false := rfl
  induction w with
  | nil =>
    intro ka₁ kb₁ ka₂ kb₂ ha hb
    simp only [List.count_nil] at ha hb
    exact ⟨[], [], .nil, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
  | cons ch ws ih =>
    intro ka₁ kb₁ ka₂ kb₂ ha hb
    cases ch with
    | a =>
      simp only [List.count_cons, beq_self_eq_true, hab, ↓reduceIte, Bool.false_eq_true] at ha hb
      by_cases h1 : 1 ≤ ka₁
      · obtain ⟨u, v, hsh, hua, hub, hva, hvb⟩ := ih (ka₁ - 1) kb₁ ka₂ kb₂ (by omega) hb
        exact ⟨.a :: u, v, .left .a hsh,
          by simp [hua]; omega,
          by simp [hub], hva, hvb⟩
      · obtain ⟨u, v, hsh, hua, hub, hva, hvb⟩ := ih ka₁ kb₁ (ka₂ - 1) kb₂ (by omega) hb
        exact ⟨u, .a :: v, .right .a hsh, hua, hub,
          by simp [hva]; omega,
          by simp [hvb]⟩
    | b =>
      simp only [List.count_cons, beq_self_eq_true, hba, ↓reduceIte, Bool.false_eq_true] at ha hb
      by_cases h1 : 1 ≤ kb₁
      · obtain ⟨u, v, hsh, hua, hub, hva, hvb⟩ := ih ka₁ (kb₁ - 1) ka₂ kb₂ ha (by omega)
        exact ⟨.b :: u, v, .left .b hsh,
          by simp [hua],
          by simp [hub]; omega, hva, hvb⟩
      · obtain ⟨u, v, hsh, hua, hub, hva, hvb⟩ := ih ka₁ kb₁ ka₂ (kb₂ - 1) ha (by omega)
        exact ⟨u, .b :: v, .right .b hsh, hua, hub,
          by simp [hva],
          by simp [hvb]; omega⟩

/-- `L_= ⧢ L_{2=} = langBand` (`main.tex:1229`). -/
theorem langShuffle_langEq_langTwoEq : langShuffle langEq langTwoEq = langBand := by
  ext w
  rw [mem_langShuffle_iff, mem_langBand_iff]
  constructor
  · rintro ⟨u, hu, v, hv, hsh⟩
    rw [mem_langEq_iff] at hu
    rw [mem_langTwoEq_iff] at hv
    have ha := isShuffle_count hsh .a
    have hb := isShuffle_count hsh .b
    omega
  · rintro ⟨h1, h2⟩
    set k₂ := w.count .b - w.count .a
    set k₁ := 2 * w.count .a - w.count .b
    obtain ⟨u, v, hsh, hua, hub, hva, hvb⟩ :=
      exists_shuffle_of_counts w k₁ k₁ k₂ (2 * k₂) (by omega) (by omega)
    exact ⟨u, (mem_langEq_iff u).mpr (by omega), v, (mem_langTwoEq_iff v).mpr (by omega), hsh⟩

private theorem steps_accept_iff_of_steps {α Q : Type*} {A : RNFAwtl α Q} (hdet : A.IsDeterministic)
    {c c' : Config α Q} (h : A.Steps c c') :
    A.Steps c .accept ↔ A.Steps c' .accept := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (A.steps_accept_iff_of_step hdet hstep)

private theorem not_transGen_self_of_terminating {α Q : Type*} {A : RNFAwtl α Q}
    (ht : A.IsTerminating) (c : Config α Q) : ¬ Relation.TransGen A.Step c c := by
  rw [RNFAwtl.isTerminating_iff] at ht
  have hrev : ∀ x y, Relation.TransGen A.Step x y →
      Relation.TransGen (fun c₂ c₁ => A.Step c₁ c₂) y x := by
    intro x y h
    induction h with
    | single h1 => exact .single h1
    | tail _ h2 ih => exact .head h2 ih
  intro hcycle
  have hwf : WellFounded (Relation.TransGen (fun c₂ c₁ => A.Step c₁ c₂)) := ht.transGen
  exact hwf.irrefl.irrefl c (hrev c c hcycle)

private theorem step_uniform_ab {Q : Type*} {A : RNFAwtl Alpha2 Q}
    (hacc : A.AcceptsOnlyOnEmpty) (q : Q) :
    (∃ q' dx dy, dx ≤ 1 ∧ dy ≤ 1 ∧
      ∀ x y, 1 ≤ x → 1 ≤ y →
        A.Step (.running q (List.replicate x .a ++ List.replicate y .b))
          (.running q' (List.replicate (x - dx) .a ++ List.replicate (y - dy) .b))) ∨
    (∀ x y, 1 ≤ x → 1 ≤ y →
      A.Step (.running q (List.replicate x .a ++ List.replicate y .b)) .reject) := by
  by_cases ha : Alpha2.a ∈ A.tau q
  · by_cases hb : Alpha2.b ∈ A.tau q
    · have htau : ∀ c : Alpha2, c ∈ A.tau q := fun c => by cases c <;> assumption
      cases hend : A.endStep q with
      | accept =>
        rw [RNFAwtl.acceptsOnlyOnEmpty_iff] at hacc
        have hemp := hacc q [.a] (.accept (fun c _ => htau c) hend)
        cases hemp
      | states S =>
        rcases Set.eq_empty_or_nonempty S with rfl | ⟨q', hq'⟩
        · exact Or.inr fun x y _ _ => .rejectEnd (fun c _ => htau c) hend
        · exact Or.inl ⟨q', 0, 0, by omega, by omega,
            fun x y _ _ => .repeatEnd (fun c _ => htau c) hend hq'⟩
    · rcases Set.eq_empty_or_nonempty (A.step q .b) with hemp | ⟨q', hq'⟩
      · refine Or.inr fun x y _ hy => ?_
        obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le' hy
        exact .rejectLetter (u := List.replicate x .a) (v := List.replicate y' .b)
          (by simp [List.replicate_succ])
          (fun c hc => by rw [List.eq_of_mem_replicate hc]; exact ha) hb hemp
      · refine Or.inl ⟨q', 0, 1, by omega, by omega, fun x y _ hy => ?_⟩
        obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le' hy
        simpa using
          RNFAwtl.Step.read (A := A) (u := List.replicate x .a) (a := .b)
            (v := List.replicate y' .b) (by simp [List.replicate_succ])
            (fun c hc => by rw [List.eq_of_mem_replicate hc]; exact ha) hb hq'
  · rcases Set.eq_empty_or_nonempty (A.step q .a) with hemp | ⟨q', hq'⟩
    · refine Or.inr fun x y hx _ => ?_
      obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le' hx
      exact .rejectLetter (u := []) (v := List.replicate x' .a ++ List.replicate y .b)
        (by simp [List.replicate_succ]) (fun _ h => nomatch h) ha hemp
    · refine Or.inl ⟨q', 1, 0, by omega, by omega, fun x y hx _ => ?_⟩
      obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le' hx
      simpa using
        RNFAwtl.Step.read (A := A) (u := []) (a := .a)
          (v := List.replicate x' .a ++ List.replicate y .b) (by simp [List.replicate_succ])
          (fun _ h => nomatch h) ha hq'

/-- Lemma `LemLc` (c) (`main.tex:1127`): `L = {w ∈ {a, b}* | |w|_a ≤ |w|_b ≤ 2 |w|_a}` is not
accepted by any `RDFAwtl`. -/
theorem not_isRDFAwtlLang_langBand : ¬ IsRDFAwtlLang langBand := by
  intro h
  rw [isRDFAwtlLang_iff] at h
  obtain ⟨Q₀, _, A₀, hdet₀, hlang₀⟩ := h
  obtain ⟨Q, _, A, hlangA, htA, haccA, hdetA_of⟩ := A₀.exists_normalForm
  have hdetA := hdetA_of hdet₀
  have hlang : A.language = langBand := hlangA.trans hlang₀
  obtain ⟨q₀, hstart⟩ := hdetA.start_singleton
  set m := Fintype.card Q
  set N := m + 1
  have hab : (Alpha2.a == Alpha2.b) = false := rfl
  have hba : (Alpha2.b == Alpha2.a) = false := rfl
  have hmem_NN : A.Steps (.running q₀ (List.replicate N .a ++ List.replicate N .b)) .accept := by
    have hm : List.replicate N Alpha2.a ++ List.replicate N .b ∈ A.language := by
      rw [hlang, mem_langBand_iff]
      simp [List.count_append, List.count_replicate, hab, hba]
      omega
    rw [RNFAwtl.mem_language_iff, hstart] at hm
    obtain ⟨q, hq, hs⟩ := hm
    have hqe : q = q₀ := hq
    rwa [hqe] at hs
  have htrace : ∀ k ≤ m,
      ∃ (qs : Fin (k + 1) → Q) (xs ys : Fin (k + 1) → ℕ),
        qs 0 = q₀ ∧ xs 0 = 0 ∧ ys 0 = 0 ∧
        (∀ i : Fin (k + 1), xs i ≤ i.1 ∧ ys i ≤ i.1) ∧
        (∀ (i : Fin k),
          xs ⟨i.1, by omega⟩ ≤ xs ⟨i.1 + 1, by omega⟩ ∧
          ys ⟨i.1, by omega⟩ ≤ ys ⟨i.1 + 1, by omega⟩ ∧
          ∀ x y, N ≤ x → N ≤ y →
            A.Step
              (.running (qs ⟨i.1, by omega⟩)
                (List.replicate (x - xs ⟨i.1, by omega⟩) .a ++
                  List.replicate (y - ys ⟨i.1, by omega⟩) .b))
              (.running (qs ⟨i.1 + 1, by omega⟩)
                (List.replicate (x - xs ⟨i.1 + 1, by omega⟩) .a ++
                  List.replicate (y - ys ⟨i.1 + 1, by omega⟩) .b))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => q₀, fun _ => 0, fun _ => 0, rfl, rfl, rfl,
        fun i => ⟨Nat.zero_le i.1, Nat.zero_le i.1⟩, fun i => Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨qs, xs, ys, hq0, hx0, hy0, hle, hst⟩ := ih (by omega)
      set qlast := qs ⟨k, Nat.lt_succ_self k⟩
      set xlast := xs ⟨k, Nat.lt_succ_self k⟩
      set ylast := ys ⟨k, Nat.lt_succ_self k⟩
      have hxlast : xlast ≤ k := (hle ⟨k, Nat.lt_succ_self k⟩).1
      have hylast : ylast ≤ k := (hle ⟨k, Nat.lt_succ_self k⟩).2
      have hreach_NN : ∀ j (hj : j ≤ k),
          A.Steps (.running q₀ (List.replicate N .a ++ List.replicate N .b))
            (.running (qs ⟨j, by omega⟩)
              (List.replicate (N - xs ⟨j, by omega⟩) .a ++
                List.replicate (N - ys ⟨j, by omega⟩) .b)) := by
        intro j hj
        induction j with
        | zero =>
          have h0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
          rw [h0, hq0, hx0, hy0]
          simp only [Nat.sub_zero]
          exact .refl
        | succ j ihj =>
          exact (ihj (by omega)).tail ((hst ⟨j, by omega⟩).2.2 N N le_rfl le_rfl)
      rcases step_uniform_ab haccA qlast with ⟨q', dx, dy, hdx, hdy, hstep'⟩ | hrej
      · let qs' : Fin (k + 2) → Q := fun i =>
          if hi : i.1 ≤ k then qs ⟨i.1, by omega⟩ else q'
        let xs' : Fin (k + 2) → ℕ := fun i =>
          if hi : i.1 ≤ k then xs ⟨i.1, by omega⟩ else xlast + dx
        let ys' : Fin (k + 2) → ℕ := fun i =>
          if hi : i.1 ≤ k then ys ⟨i.1, by omega⟩ else ylast + dy
        have hq0' : qs' 0 = q₀ := by
          change (if hi : 0 ≤ k then qs 0 else q') = q₀
          simp [hq0]
        have hx0' : xs' 0 = 0 := by
          change (if hi : 0 ≤ k then xs 0 else xlast + dx) = 0
          simp [hx0]
        have hy0' : ys' 0 = 0 := by
          change (if hi : 0 ≤ k then ys 0 else ylast + dy) = 0
          simp [hy0]
        refine ⟨qs', xs', ys', hq0', hx0', hy0', ?_, ?_⟩
        · intro i
          simp only [xs', ys']
          split_ifs with hi
          · exact hle ⟨i.1, by omega⟩
          · omega
        · intro i
          by_cases hik : i.1 < k
          · have h1 : i.1 ≤ k := by omega
            have h2 : i.1 + 1 ≤ k := by omega
            simp only [qs', xs', ys', h1, h2, ↓reduceDIte]
            exact hst ⟨i.1, hik⟩
          · have hik_eq : i.1 = k := by omega
            have h1 : i.1 ≤ k := by omega
            have h2 : ¬ (i.1 + 1 ≤ k) := by omega
            simp only [qs', xs', ys', h1, h2, ↓reduceDIte]
            have hql : qs ⟨i.1, by omega⟩ = qlast := by congr 1; ext; exact hik_eq
            have hxl : xs ⟨i.1, by omega⟩ = xlast := by congr 1; ext; exact hik_eq
            have hyl : ys ⟨i.1, by omega⟩ = ylast := by congr 1; ext; exact hik_eq
            rw [hql, hxl, hyl]
            refine ⟨by omega, by omega, fun x y hx hy => ?_⟩
            have hs1 := hstep' (x - xlast) (y - ylast) (by omega) (by omega)
            have hex : x - xlast - dx = x - (xlast + dx) := by omega
            have hey : y - ylast - dy = y - (ylast + dy) := by omega
            rwa [hex, hey] at hs1
      · exfalso
        have hstep_rej := hrej (N - xlast) (N - ylast) (by omega) (by omega)
        have hacc_last := (steps_accept_iff_of_steps hdetA (hreach_NN k le_rfl)).mp hmem_NN
        have hacc_rej := (A.steps_accept_iff_of_step hdetA hstep_rej).mp hacc_last
        exact A.not_steps_reject_accept hacc_rej
  obtain ⟨qs, xs, ys, hq0, hx0, hy0, hle, hst⟩ := htrace m le_rfl
  have hsteps_seg : ∀ (i j : Fin (m + 1)), i.1 ≤ j.1 → ∀ x y, N ≤ x → N ≤ y →
      A.Steps
        (.running (qs i) (List.replicate (x - xs i) .a ++ List.replicate (y - ys i) .b))
        (.running (qs j) (List.replicate (x - xs j) .a ++ List.replicate (y - ys j) .b)) := by
    intro i j hij x y hx hy
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero =>
      have hjeq : j = i := by ext; omega
      subst hjeq; exact .refl
    | succ d ih =>
      have hj' : i.1 + d < m + 1 := by omega
      have hprev := ih ⟨i.1 + d, hj'⟩ (by dsimp only; omega) rfl
      have hstep := (hst ⟨i.1 + d, by omega⟩).2.2 x y hx hy
      have hjeq : (⟨i.1 + d + 1, by omega⟩ : Fin (m + 1)) = j := by ext; dsimp only; omega
      rw [hjeq] at hstep
      exact hprev.tail hstep
  have htrans_seg : ∀ (i j : Fin (m + 1)), i.1 < j.1 → ∀ x y, N ≤ x → N ≤ y →
      Relation.TransGen A.Step
        (.running (qs i) (List.replicate (x - xs i) .a ++ List.replicate (y - ys i) .b))
        (.running (qs j) (List.replicate (x - xs j) .a ++ List.replicate (y - ys j) .b)) := by
    intro i j hij x y hx hy
    have hstep1 := (hst ⟨i.1, by omega⟩).2.2 x y hx hy
    have hrest := hsteps_seg ⟨i.1 + 1, by omega⟩ j (by dsimp only; omega) x y hx hy
    have h1 : (⟨i.1, by omega⟩ : Fin (m + 1)) = i := by ext; rfl
    rw [h1] at hstep1
    exact Relation.TransGen.head' hstep1 hrest
  have hmono : ∀ (i j : Fin (m + 1)), i.1 ≤ j.1 → xs i ≤ xs j ∧ ys i ≤ ys j := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero =>
      have hjeq : j = i := by ext; omega
      subst hjeq; exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      obtain ⟨h1, h2⟩ := ih ⟨i.1 + d, by omega⟩ (by dsimp only; omega) rfl
      have hstep := hst ⟨i.1 + d, by omega⟩
      have hjeq : (⟨i.1 + d + 1, by omega⟩ : Fin (m + 1)) = j := by ext; dsimp only; omega
      rw [hjeq] at hstep
      exact ⟨h1.trans hstep.1, h2.trans hstep.2.1⟩
  obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt qs (by simp [m])
  have hord : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
  wlog hlt12 : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm hfeq.symm hord.symm (hord.resolve_left hlt12)
  obtain ⟨hx12, hy12⟩ := hmono k₁ k₂ (by omega)
  set dx := xs k₂ - xs k₁
  set dy := ys k₂ - ys k₁
  have hpos : 0 < dx + dy := by
    by_contra h0
    have hxeq : xs k₂ = xs k₁ := by omega
    have hyeq : ys k₂ = ys k₁ := by omega
    have hcyc := htrans_seg k₁ k₂ hlt12 N N le_rfl le_rfl
    rw [← hfeq, hxeq, hyeq] at hcyc
    exact not_transGen_self_of_terminating htA _ hcyc
  have hper : ∀ x y, N ≤ x → N ≤ y →
      (List.replicate (x + dx) Alpha2.a ++ List.replicate (y + dy) .b ∈ langBand ↔
        List.replicate x Alpha2.a ++ List.replicate y .b ∈ langBand) := by
    intro x y hx hy
    rw [← hlang, RNFAwtl.mem_language_iff, RNFAwtl.mem_language_iff, hstart]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    have hs1 := hsteps_seg 0 k₁ (Nat.zero_le _) x y hx hy
    have hs2 := hsteps_seg 0 k₂ (Nat.zero_le _) (x + dx) (y + dy) (by omega) (by omega)
    simp only [hq0, hx0, hy0, Nat.sub_zero] at hs1 hs2
    have h1 : x + dx - xs k₂ = x - xs k₁ := by have := (hle k₁).1; omega
    have h2 : y + dy - ys k₂ = y - ys k₁ := by have := (hle k₁).2; omega
    rw [← hfeq, h1, h2] at hs2
    rw [steps_accept_iff_of_steps hdetA hs1, steps_accept_iff_of_steps hdetA hs2]
  have hband_ab : ∀ x y : ℕ,
      (List.replicate x Alpha2.a ++ List.replicate y .b ∈ langBand) ↔ (x ≤ y ∧ y ≤ 2 * x) := by
    intro x y
    rw [mem_langBand_iff]
    simp [List.count_append, List.count_replicate, hab, hba]
  have hdx_le_dy : dx ≤ dy := by
    have h1 := (hper N N le_rfl le_rfl).mpr ((hband_ab N N).mpr ⟨le_rfl, by omega⟩)
    have h2 := (hband_ab (N + dx) (N + dy)).mp h1
    omega
  have hdy_le_dx : dy ≤ dx := by
    have h1 := (hper (N + dy) (N + dx) (by omega) (by omega)).mp
      ((hband_ab (N + dy + dx) (N + dx + dy)).mpr ⟨by omega, by omega⟩)
    have h2 := (hband_ab (N + dy) (N + dx)).mp h1
    omega
  have hdeq : dx = dy := by omega
  have hdpos : 1 ≤ dx := by omega
  have hcontra := (hper N (2 * N + dx) le_rfl (by omega)).mp
    ((hband_ab (N + dx) (2 * N + dx + dy)).mpr ⟨by omega, by omega⟩)
  have hbad := (hband_ab N (2 * N + dx)).mp hcontra
  omega

/-! ### Corollary 22 (`CorProduct`) -/

private inductive Q3C : Type where
  | s0 | s1 | s2
deriving DecidableEq

private instance : Fintype Q3C where
  elems := {.s0, .s1, .s2}
  complete x := by cases x <;> simp

private def dfaSingletonC : DFA Alpha3 Q3C where
  step
    | .s0, .c => .s1
    | _, _ => .s2
  start := .s0
  accept := {.s1}

private theorem dfaSingletonC_evalFrom_s2 (w : List Alpha3) :
    dfaSingletonC.evalFrom .s2 w = .s2 := by
  induction w with
  | nil => rfl
  | cons ch ws ih => cases ch <;> exact ih

private theorem dfaSingletonC_accepts :
    dfaSingletonC.accepts = ({[.c]} : Language Alpha3) := by
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change dfaSingletonC.evalFrom .s0 w = .s1 ↔ w = [.c]
  cases w with
  | nil => simp [DFA.evalFrom]
  | cons x xs =>
    cases x with
    | a =>
      rw [DFA.evalFrom_cons]
      change dfaSingletonC.evalFrom .s2 xs = .s1 ↔ _
      rw [dfaSingletonC_evalFrom_s2]
      simp
    | b =>
      rw [DFA.evalFrom_cons]
      change dfaSingletonC.evalFrom .s2 xs = .s1 ↔ _
      rw [dfaSingletonC_evalFrom_s2]
      simp
    | c =>
      cases xs with
      | nil =>
        rw [DFA.evalFrom_cons]
        change Q3C.s1 = .s1 ↔ _
        simp
      | cons y ys =>
        rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
        cases y <;>
          (change dfaSingletonC.evalFrom .s2 ys = .s1 ↔ _;
           rw [dfaSingletonC_evalFrom_s2]; simp)

private theorem isRDFAwtlLang_singleton_c :
    IsRDFAwtlLang ({[.c]} : Language Alpha3) :=
  isDFAwtlLang_subset_isRDFAwtlLang
    (isRegular_subset_isDFAwtlLang ⟨Q3C, inferInstance, dfaSingletonC, dfaSingletonC_accepts⟩)

/-- Corollary `CorProduct` (`main.tex:1233-1237`): `L(RDFAwtl)` is not closed under reversal,
(disjoint) product, Kleene plus, Kleene star, or shuffle. -/
theorem cor_product_nonclosure :
    (∃ L : Language Alpha3, IsRDFAwtlLang L ∧ ¬ IsRDFAwtlLang L.reverse) ∧
    (∃ (Δ₁ Δ₂ : Set Alpha3) (L₁ L₂ : Language Alpha3),
      Disjoint Δ₁ Δ₂ ∧
      (∀ w ∈ L₁, ∀ x ∈ w, x ∈ Δ₁) ∧ (∀ w ∈ L₂, ∀ x ∈ w, x ∈ Δ₂) ∧
      IsRDFAwtlLang L₁ ∧ IsRDFAwtlLang L₂ ∧ ¬ IsRDFAwtlLang (L₁ * L₂)) ∧
    (∃ L : Language Alpha3, IsRDFAwtlLang L ∧ ¬ IsRDFAwtlLang (kleenePlus L)) ∧
    (∃ L : Language Alpha3, IsRDFAwtlLang L ∧ ¬ IsRDFAwtlLang (KStar.kstar L)) ∧
    (∃ L₁ L₂ : Language Alpha2,
      IsRDFAwtlLang L₁ ∧ IsRDFAwtlLang L₂ ∧ ¬ IsRDFAwtlLang (langShuffle L₁ L₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨langLcRev, isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langLcRev, ?_⟩
    have hrev : langLcRev.reverse = langLc := by
      ext w
      rw [Language.mem_reverse, mem_langLcRev_iff, mem_langLc_iff]
      constructor
      · rintro ⟨u, huc, hule, hw⟩
        refine ⟨u.reverse, by simpa using huc, by simpa using hule, ?_⟩
        have := congrArg List.reverse hw
        simpa using this
      · rintro ⟨u, huc, hule, rfl⟩
        exact ⟨u.reverse, by simpa using huc, by simpa using hule, by simp⟩
    rw [hrev]
    exact not_isRDFAwtlLang_langLc
  · refine ⟨{.a, .b}, {.c}, langGe3, {[.c]}, ?_, ?_, ?_,
      isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langGe3, isRDFAwtlLang_singleton_c, ?_⟩
    · rw [Set.disjoint_left]
      rintro x (rfl | rfl) h <;> cases h
    · intro w hw x hx
      rw [mem_langGe3_iff] at hw
      cases x with
      | a => exact Or.inl rfl
      | b => exact Or.inr rfl
      | c => have := List.count_pos_iff.mpr hx; omega
    · intro w hw x hx
      have hweq : w = [.c] := hw
      subst hweq
      exact List.mem_singleton.mp hx
    · have hmul : langGe3 * ({[.c]} : Language Alpha3) = langLc := by
        ext w
        rw [mem_langLc_iff, Language.mem_mul]
        constructor
        · rintro ⟨u, hu, v, hv, rfl⟩
          rw [mem_langGe3_iff] at hu
          have hveq : v = [.c] := hv
          subst hveq
          exact ⟨u, hu.1, hu.2, rfl⟩
        · rintro ⟨u, huc, hule, rfl⟩
          exact ⟨u, (mem_langGe3_iff u).mpr ⟨huc, hule⟩, [.c], rfl, rfl⟩
      rw [hmul]
      exact not_isRDFAwtlLang_langLc
  · exact ⟨langLcRev, isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langLcRev,
      not_isRDFAwtlLang_kleenePlus_langLcRev⟩
  · exact ⟨langLcRev, isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langLcRev,
      not_isRDFAwtlLang_kstar_langLcRev⟩
  · exact ⟨langEq, langTwoEq,
      isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langEq,
      isDFAwtlLang_subset_isRDFAwtlLang isDFAwtlLang_langTwoEq,
      langShuffle_langEq_langTwoEq ▸ not_isRDFAwtlLang_langBand⟩

end Papers.arxiv_2409_06975

end
