module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "5' -> 3' Watson-Crick
   Automata accepting Necklaces", arXiv:2409.06976, https://arxiv.org/abs/2409.06976, DOI:
   https://doi.org/10.4204/EPTCS.407.12. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06976.WeakHierarchy

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Hierarchy of Weakly Accepted Necklace Language Classes (Part 2: Theorems 5 and 6)

This module completes the weak acceptance hierarchy from Section 3 (`main.tex:388-431`) of
Benedek Nagy, *"5' -> 3' Watson-Crick Automata accepting Necklaces"* (`arXiv:2409.06976`).

## Main results

* `Papers.arxiv_2409_06976.theorem5_weak_FS_ssubset_F`: Theorem (`thm:5`, `main.tex:388-413`):
  $\mathcal{W}_{FS} \subsetneq \mathcal{W}_{F}$.
* `Papers.arxiv_2409_06976.theorem6_weak_F_ssubset_star`: Theorem (`thm:6`, `main.tex:417-431`):
  $\mathcal{W}_{F} \subsetneq \mathcal{W}_{*}$.
-/

public section

namespace Papers.arxiv_2409_06976

universe u

variable {T : Type u}

/-! ### Theorem 5 (`thm:5`, `main.tex:388-413`): $\mathcal{W}_{FS} \subsetneq \mathcal{W}_{F}$ -/

/-- Helper for `thm:5`: a nonempty prefix of length `≤ r` of `a^i b^{3r} a^{3r-i}` with equal
counts of `a` and `b` must be `a^i b^i` with `2 * i ≤ r`. -/
private lemma thm5_prefix_eq [DecidableEq T] {a b : T} (hab : a ≠ b) {r i : ℕ}
    (hi : i ≤ 3 * r) {x w₁ : List T}
    (hsplit : List.replicate i a ++ List.replicate (3 * r) b ++ List.replicate (3 * r - i) a =
      x ++ w₁)
    (hx_ne : x ≠ []) (hx_le : x.length ≤ r) (hx_bal : x.count a = x.count b) :
    x = List.replicate i a ++ List.replicate i b ∧
    w₁ = List.replicate (3 * r - i) b ++ List.replicate (3 * r - i) a ∧
    2 * i ≤ r := by
  have hx_len_gt : i < x.length := by
    by_contra hle
    push Not at hle
    have htake := congrArg (List.take x.length) hsplit
    rw [List.take_left, List.append_assoc, List.take_append_of_le_length (by simp [hle]),
      List.take_replicate, Nat.min_eq_left hle] at htake
    have hx_a : x.count a = x.length := by rw [← htake]; simp
    have hx_b : x.count b = 0 := by rw [← htake]; simp [List.count_replicate, hab]
    have hpos := List.length_pos_of_ne_nil hx_ne
    omega
  have hx_take : x = List.replicate i a ++ List.replicate (x.length - i) b := by
    have htake := congrArg (List.take x.length) hsplit
    rw [List.take_left, List.append_assoc, List.take_append, List.length_replicate,
      List.take_of_length_le (by simp; omega),
      List.take_append_of_le_length (by simp; omega),
      List.take_replicate, Nat.min_eq_left (by omega)] at htake
    exact htake.symm
  have hca : x.count a = i := by
    rw [hx_take]; simp [List.count_append, List.count_replicate, hab.symm]
  have hcb : x.count b = x.length - i := by
    rw [hx_take]; simp [List.count_append, List.count_replicate, hab]
  have hx_len : x.length = 2 * i := by omega
  have h2i : 2 * i ≤ r := by omega
  have hx_eq : x = List.replicate i a ++ List.replicate i b := by
    rw [hx_take, show x.length - i = i by omega]
  have hw₁_eq : w₁ = List.replicate (3 * r - i) b ++ List.replicate (3 * r - i) a := by
    have h1 : List.replicate (3 * r) b = List.replicate i b ++ List.replicate (3 * r - i) b := by
      rw [← List.replicate_add, Nat.add_sub_cancel' hi]
    rw [h1, hx_eq] at hsplit
    have h2 : (List.replicate i a ++ List.replicate i b) ++
        (List.replicate (3 * r - i) b ++ List.replicate (3 * r - i) a) =
        (List.replicate i a ++ List.replicate i b) ++ w₁ := by
      simp only [List.append_assoc] at hsplit ⊢
      exact hsplit
    exact (List.append_cancel_left h2).symm
  exact ⟨hx_eq, hw₁_eq, h2i⟩

/-- Helper for `thm:5`: a nonempty step of length `≤ r` on `b^m a^m` with `m > r` and
`x = [] ∨ y = []` produces a word whose `a` and `b` counts differ. -/
private lemma thm5_second_step_unbalanced [DecidableEq T] {a b : T} (hab : a ≠ b) {r m : ℕ}
    (hm : r < m) {x y w₂ : List T}
    (hsplit : List.replicate m b ++ List.replicate m a = x ++ w₂ ++ y)
    (hsimple : x = [] ∨ y = []) (hne : x ++ y ≠ []) (hle : x.length + y.length ≤ r) :
    (x ++ y).count a ≠ (x ++ y).count b := by
  rcases hsimple with rfl | rfl
  · simp only [List.nil_append, List.length_nil, zero_add] at hsplit hne hle ⊢
    have hrev := congrArg List.reverse hsplit
    simp only [List.reverse_append, List.reverse_replicate] at hrev
    have htake := congrArg (List.take y.length) hrev
    rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
      Nat.min_eq_left (by omega), List.take_left' (by simp)] at htake
    have hy_eq : y = List.replicate y.length a := by
      have := congrArg List.reverse htake
      simpa [List.reverse_replicate] using this.symm
    rw [hy_eq]
    have hpos := List.length_pos_of_ne_nil hne
    simp [List.count_replicate, hab]
    omega
  · simp only [List.append_nil, List.length_nil, add_zero] at hsplit hne hle ⊢
    have htake := congrArg (List.take x.length) hsplit
    rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
      Nat.min_eq_left (by omega), List.take_left] at htake
    have hx_eq : x = List.replicate x.length b := htake.symm
    rw [hx_eq]
    have hpos := List.length_pos_of_ne_nil hne
    simp [List.count_replicate, hab.symm]
    omega

/-- Core contradiction for `thm:5` (`main.tex:399-412`): no **FS** automaton accepts a conjugate of
`a^{3r} b^{3r}` of the form `a^i b^{3r} a^{3r-i}` while keeping `M.language ⊆ {w | #a = #b}`. -/
private lemma thm5_no_fs_accepts_block [DecidableEq T] {Q : Type*} {M : SensingWKAutomaton T Q}
    (hF : M.IsAllFinal) (hS : M.IsSimple) {a b : T} (hab : a ≠ b)
    (hbal : ∀ w ∈ M.language, w.count a = w.count b)
    {r : ℕ} (hr : ∀ q u v, (M.delta q u v).Nonempty → u.length + v.length ≤ r)
    (hr_pos : 0 < r) {i : ℕ} (hi : i ≤ 3 * r)
    (hacc : M.Accepts (List.replicate i a ++ List.replicate (3 * r) b ++
      List.replicate (3 * r - i) a)) : False := by
  obtain ⟨qf, -, p, s, hps, hcons⟩ := SensingWKAutomaton.accepts_iff_exists_consumes.mp hacc
  have hu_ne : List.replicate i a ++ List.replicate (3 * r) b ++
      List.replicate (3 * r - i) a ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
    omega
  obtain ⟨q₁, q₂, x, y, p', s', heps₁, hδ₁, hxy₁_ne, hrest₁, rfl, rfl⟩ :=
    hcons.exists_first_nonempty_step (by rw [← hps]; exact hu_ne)
  have hcons₁ : M.Consumes M.init x y q₂ := by
    simpa using heps₁.trans (.single hδ₁)
  have hxy₁_bal : (x ++ y).count a = (x ++ y).count b :=
    hbal (x ++ y) (hF.consumes_mem_language hcons₁)
  have hxy₁_le : x.length + y.length ≤ r := hr q₁ x y ⟨q₂, hδ₁⟩
  rcases SensingWKAutomaton.isSimple_iff.mp hS q₁ x y ⟨q₂, hδ₁⟩ with rfl | rfl
  · simp only [List.nil_append, List.length_nil, zero_add] at hps hxy₁_ne hxy₁_bal hxy₁_le
    have hrev := congrArg List.reverse hps
    simp only [List.reverse_append, List.reverse_replicate, List.append_assoc] at hrev
    have hrev' : List.replicate (3 * r - i) a ++ List.replicate (3 * r) b ++ List.replicate i a =
        y.reverse ++ (s'.reverse ++ p'.reverse) := by
      simpa [List.append_assoc] using hrev
    have hyr_bal : y.reverse.count a = y.reverse.count b := by simpa using hxy₁_bal
    have hyr_ne : y.reverse ≠ [] := by simpa using hxy₁_ne
    have hyr_le : y.reverse.length ≤ r := by simpa using hxy₁_le
    obtain ⟨hyr_eq, hw₁_rev, h2j⟩ :=
      thm5_prefix_eq hab (show 3 * r - i ≤ 3 * r by omega)
        (by simpa [Nat.sub_sub_self hi] using hrev') hyr_ne hyr_le hyr_bal
    have hw₁ : p' ++ s' = List.replicate i a ++ List.replicate i b := by
      have := congrArg List.reverse hw₁_rev
      simpa [List.reverse_append, List.reverse_replicate, Nat.sub_sub_self hi] using this
    have hw₁_ne : p' ++ s' ≠ [] := by
      rw [hw₁]
      intro h0
      have hlen := congrArg List.length h0
      simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
      omega
    obtain ⟨q₃, q₄, x', y', p'', s'', heps₂, hδ₂, hxy₂_ne, -, rfl, rfl⟩ :=
      hrest₁.exists_first_nonempty_step hw₁_ne
    have hcons₂ : M.Consumes M.init x' (y' ++ y) q₄ := by
      have hstep₂ : M.Consumes q₂ x' y' q₄ := by simpa using heps₂.trans (.single hδ₂)
      simpa only [List.nil_append] using hcons₁.trans hstep₂
    have hbal₂ : (x' ++ (y' ++ y)).count a = (x' ++ (y' ++ y)).count b :=
      hbal _ (hF.consumes_mem_language hcons₂)
    have hbal_step2 : (x' ++ y').count a = (x' ++ y').count b := by
      simp only [List.count_append] at hbal₂ hxy₁_bal ⊢
      omega
    have hw₁_split : List.replicate i a ++ List.replicate i b = x' ++ (p'' ++ s'') ++ y' := by
      simpa [List.append_assoc] using hw₁.symm
    exact thm5_second_step_unbalanced hab.symm (show r < i by omega) hw₁_split
      (SensingWKAutomaton.isSimple_iff.mp hS q₃ x' y' ⟨q₄, hδ₂⟩) hxy₂_ne (hr q₃ x' y' ⟨q₄, hδ₂⟩)
      hbal_step2.symm
  · simp only [List.append_nil, List.length_nil, add_zero] at hps hxy₁_ne hxy₁_bal hxy₁_le
    have hsplit : List.replicate i a ++ List.replicate (3 * r) b ++ List.replicate (3 * r - i) a =
        x ++ (p' ++ s') := by
      simpa [List.append_assoc] using hps
    obtain ⟨hx_eq, hw₁, h2i⟩ := thm5_prefix_eq hab hi hsplit hxy₁_ne hxy₁_le hxy₁_bal
    have hw₁_ne : p' ++ s' ≠ [] := by
      rw [hw₁]
      intro h0
      have hlen := congrArg List.length h0
      simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
      omega
    obtain ⟨q₃, q₄, x', y', p'', s'', heps₂, hδ₂, hxy₂_ne, -, rfl, rfl⟩ :=
      hrest₁.exists_first_nonempty_step hw₁_ne
    have hcons₂ : M.Consumes M.init (x ++ x') y' q₄ := by
      have hstep₂ : M.Consumes q₂ x' y' q₄ := by simpa using heps₂.trans (.single hδ₂)
      simpa only [List.append_nil] using hcons₁.trans hstep₂
    have hbal₂ : ((x ++ x') ++ y').count a = ((x ++ x') ++ y').count b :=
      hbal _ (hF.consumes_mem_language hcons₂)
    have hbal_step2 : (x' ++ y').count a = (x' ++ y').count b := by
      simp only [List.count_append] at hbal₂ hxy₁_bal ⊢
      omega
    have hw₁_split : List.replicate (3 * r - i) b ++ List.replicate (3 * r - i) a =
        x' ++ (p'' ++ s'') ++ y' := by
      simpa [List.append_assoc] using hw₁.symm
    exact thm5_second_step_unbalanced hab (show r < 3 * r - i by omega) hw₁_split
      (SensingWKAutomaton.isSimple_iff.mp hS q₃ x' y' ⟨q₄, hδ₂⟩) hxy₂_ne (hr q₃ x' y' ⟨q₄, hδ₂⟩)
      hbal_step2

/-- **Theorem 5** (`thm:5`, `main.tex:388-413`):
$\mathcal{W}_{FS} \subsetneq \mathcal{W}_{F}$. -/
theorem theorem5_weak_FS_ssubset_F (T : Type u) [Nontrivial T] :
    weakWKLanguages T .allFinalSimple ⊂ weakWKLanguages T .allFinal := by
  classical
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, _, M, hFS, rfl⟩ := mem_weakWKLanguages_iff.mp hL
    exact mem_weakWKLanguages_iff.mpr
      ⟨Q, inferInstance, M,
        M.satisfies_allFinal_iff.mpr (M.satisfies_allFinalSimple_iff.mp hFS).1, rfl⟩
  · intro hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne T
    have hmemN : cyclicClosure (equalPowerLang a b) ∈ weakWKLanguages T .stateless := by
      rw [proposition1_weak_eq_cyclicClosure, mem_cyclicClosureClass_iff]
      exact ⟨equalPowerLang a b, equalPowerLang_mem_wkLanguages_stateless a b, rfl⟩
    have hmemF : cyclicClosure (equalPowerLang a b) ∈ weakWKLanguages T .allFinal := by
      obtain ⟨Q, _, M, hN, hM⟩ := mem_weakWKLanguages_iff.mp hmemN
      exact mem_weakWKLanguages_iff.mpr
        ⟨Q, inferInstance, M,
          M.satisfies_allFinal_iff.mpr (M.satisfies_stateless_iff.mp hN).isAllFinal, hM⟩
    obtain ⟨Q, _, M, hFS, hM⟩ := mem_weakWKLanguages_iff.mp (hsub hmemF)
    have ⟨hF, hS⟩ := M.satisfies_allFinalSimple_iff.mp hFS
    obtain ⟨r, hr⟩ := M.exists_max_step_length
    have hbal : ∀ w ∈ M.language, w.count a = w.count b := by
      intro w hw
      have hw' : w ∈ cyclicClosure (equalPowerLang a b) :=
        hM ▸ M.mem_weakLanguage_of_mem_language hw
      exact count_eq_of_mem_cyclicClosure_equalPowerLang hab hw'
    have hr_pos : 0 < r := by
      by_contra hr0
      have hab_mem : [a, b] ∈ M.weakLanguage := by
        rw [hM, mem_cyclicClosure_iff]
        exact ⟨[a, b], mem_equalPowerLang_iff.mpr ⟨1, rfl⟩, .refl _⟩
      rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, mem_cyclicClosure_iff] at hab_mem
      obtain ⟨w', hw', hrot⟩ := hab_mem
      have hne : w' ≠ [] := by
        intro h0
        have := hrot.perm.length_eq
        simp [h0] at this
      rw [SensingWKAutomaton.mem_language_iff,
        SensingWKAutomaton.accepts_iff_exists_consumes] at hw'
      obtain ⟨qf, -, p, s, hps, hcons⟩ := hw'
      obtain ⟨q₁, q₂, x, y, -, -, -, hδ, hxy_ne, -, -, -⟩ :=
        hcons.exists_first_nonempty_step (by rw [← hps]; exact hne)
      have hlen := hr q₁ x y ⟨q₂, hδ⟩
      have hpos := List.length_pos_of_ne_nil hxy_ne
      simp only [List.length_append] at hpos
      omega
    have hw_mem : List.replicate (3 * r) a ++ List.replicate (3 * r) b ∈ M.weakLanguage := by
      rw [hM, mem_cyclicClosure_iff]
      exact ⟨_, mem_equalPowerLang_iff.mpr ⟨3 * r, rfl⟩, .refl _⟩
    rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, mem_cyclicClosure_iff] at hw_mem
    obtain ⟨u, hu_acc, hrot⟩ := hw_mem
    have hu_in_two : u ∈ twoBlockLang a b (fun n m ↦ n = 3 * r ∧ m = 3 * r) := by
      rw [← cyclicClosure_powerRelLang, mem_cyclicClosure_iff]
      exact ⟨List.replicate (3 * r) a ++ List.replicate (3 * r) b,
        mem_powerRelLang_iff.mpr ⟨3 * r, 3 * r, ⟨rfl, rfl⟩, rfl⟩, hrot.symm⟩
    rcases mem_twoBlockLang_iff.mp hu_in_two with ⟨i, j, k, ⟨hik, rfl⟩, rfl⟩ |
        ⟨i, j, k, ⟨rfl, hik⟩, rfl⟩
    · have hk : k = 3 * r - i := by omega
      subst hk
      exact thm5_no_fs_accepts_block hF hS hab hbal hr hr_pos (by omega)
        (M.mem_language_iff.mp hu_acc)
    · have hk : k = 3 * r - i := by omega
      subst hk
      exact thm5_no_fs_accepts_block hF hS hab.symm (fun w hw ↦ (hbal w hw).symm)
        hr hr_pos (by omega) (M.mem_language_iff.mp hu_acc)

/-! ### Theorem 6 (`thm:6`, `main.tex:417-431`): $\mathcal{W}_F \subsetneq \mathcal{W}_*$ -/

/-- The base linear language $\{a^n b a^n b \mid n \in \mathbb{N}\}$ (`main.tex:425`). -/
def thm6BaseLang (a b : T) : Language T :=
  {w | ∃ n : ℕ, 0 < n ∧ w = List.replicate n a ++ [b] ++ List.replicate n a ++ [b]}

/-- The witness necklace language
$L = \{a^i b a^n b a^j \mid n \in \mathbb{N}, i + j = n\}$ (`main.tex:424`). -/
def thm6WitnessLang (a b : T) : Language T :=
  {w | ∃ n i j : ℕ, 0 < n ∧ i + j = n ∧
    w = List.replicate i a ++ [b] ++ List.replicate n a ++ [b] ++ List.replicate j a}

/-- `thm6WitnessLang a b` is the cyclic closure of `thm6BaseLang a b` (`main.tex:425`). -/
theorem cyclicClosure_thm6BaseLang (a b : T) :
    cyclicClosure (thm6BaseLang a b) = thm6WitnessLang a b := by
  ext w
  rw [mem_cyclicClosure_iff]
  constructor
  · rintro ⟨w', ⟨n, hn, rfl⟩, hrot⟩
    obtain ⟨u, v, huv, rfl⟩ := isRotated_iff_exists_append.mp hrot
    have hsplit : (List.replicate n a ++ [b]) ++ (List.replicate n a ++ [b]) = u ++ v := by
      simpa [List.append_assoc] using huv
    rcases List.append_eq_append_iff.mp hsplit with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
    · -- `u = (replicate n a ++ [b]) ++ t` and `replicate n a ++ [b] = t ++ v`
      by_cases ht_le : t.length ≤ n
      · have ht : t = List.replicate t.length a := by
          have h1 := congrArg (List.take t.length) ht2
          rw [List.take_left, List.take_append_of_le_length (by simp [ht_le]),
            List.take_replicate, Nat.min_eq_left ht_le] at h1
          exact h1.symm
        have hv : v = List.replicate (n - t.length) a ++ [b] := by
          have h1 := congrArg (List.drop t.length) ht2
          rw [List.drop_left, List.drop_append_of_le_length (by simp [ht_le]),
            List.drop_replicate] at h1
          exact h1.symm
        refine ⟨n, n - t.length, t.length, hn, Nat.sub_add_cancel ht_le, ?_⟩
        rw [ht1, hv, ht]
        simp [List.append_assoc]
      · have hv_nil : v = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length ht2
          simp only [List.length_append, List.length_replicate, List.length_cons,
            List.length_nil] at this
          omega)
        subst hv_nil
        simp only [List.append_nil, List.nil_append] at ht2 ⊢
        refine ⟨n, n, 0, hn, by omega, ?_⟩
        rw [ht1, ← ht2]
        simp [List.append_assoc]
    · -- `replicate n a ++ [b] = u ++ t` and `v = t ++ (replicate n a ++ [b])`
      by_cases hu_le : u.length ≤ n
      · have hu : u = List.replicate u.length a := by
          have h1 := congrArg (List.take u.length) ht1
          rw [List.take_left, List.take_append_of_le_length (by simp [hu_le]),
            List.take_replicate, Nat.min_eq_left hu_le] at h1
          exact h1.symm
        have ht : t = List.replicate (n - u.length) a ++ [b] := by
          have h1 := congrArg (List.drop u.length) ht1
          rw [List.drop_left, List.drop_append_of_le_length (by simp [hu_le]),
            List.drop_replicate] at h1
          exact h1.symm
        refine ⟨n, n - u.length, u.length, hn, Nat.sub_add_cancel hu_le, ?_⟩
        rw [ht2, ht, hu]
        simp [List.append_assoc]
      · have ht_nil : t = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length ht1
          simp only [List.length_append, List.length_replicate, List.length_cons,
            List.length_nil] at this
          omega)
        subst ht_nil
        simp only [List.append_nil, List.nil_append] at ht1 ht2
        refine ⟨n, n, 0, hn, by omega, ?_⟩
        rw [ht2, ← ht1]
        simp [List.append_assoc]
  · rintro ⟨n, i, j, hn, hij, rfl⟩
    refine ⟨List.replicate n a ++ [b] ++ List.replicate n a ++ [b], ⟨n, hn, rfl⟩, ?_⟩
    have hn_eq : List.replicate n a = List.replicate j a ++ List.replicate i a := by
      rw [← List.replicate_add, Nat.add_comm, hij]
    have hrot : List.replicate j a ++
        (List.replicate i a ++ [b] ++ List.replicate n a ++ [b]) ~r
        (List.replicate i a ++ [b] ++ List.replicate n a ++ [b]) ++ List.replicate j a :=
      List.isRotated_append
    have hlhs : List.replicate n a ++ [b] ++ List.replicate n a ++ [b] =
        List.replicate j a ++ (List.replicate i a ++ [b] ++ List.replicate n a ++ [b]) := by
      calc List.replicate n a ++ [b] ++ List.replicate n a ++ [b]
          = (List.replicate j a ++ List.replicate i a) ++ [b] ++ List.replicate n a ++ [b] :=
              congrArg (fun x ↦ x ++ [b] ++ List.replicate n a ++ [b]) hn_eq
        _ = List.replicate j a ++ (List.replicate i a ++ [b] ++ List.replicate n a ++ [b]) := by
              simp only [List.append_assoc]
    rw [hlhs]
    exact hrot

/-- Sensing $5' \to 3'$ WK automaton accepting `thm6BaseLang a b`. -/
def thm6Automaton (a b : T) : SensingWKAutomaton T (Fin 3) where
  init := 0
  accept := {2}
  delta q u v :=
    {q' | (q = 0 ∧ q' = 1 ∧ u = [a] ∧ v = [a, b]) ∨
          (q = 1 ∧ q' = 1 ∧ u = [a] ∧ v = [a]) ∨
          (q = 1 ∧ q' = 2 ∧ u = [b] ∧ v = [])}
  finite_support := by
    refine (((Set.finite_singleton ((0 : Fin 3), [a], [a, b])).union
      (Set.finite_singleton ((1 : Fin 3), [a], [a]))).union
      (Set.finite_singleton ((1 : Fin 3), [b], []))).subset ?_
    rintro ⟨q, u, v⟩ ⟨q', ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

/-- `thm6Automaton a b` weakly accepts `thm6WitnessLang a b`. -/
theorem thm6Automaton_weakLanguage (a b : T) :
    (thm6Automaton a b).weakLanguage = thm6WitnessLang a b := by
  have hlang : (thm6Automaton a b).language = thm6BaseLang a b := by
    ext w
    rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.accepts_iff_exists_consumes]
    constructor
    · rintro ⟨qf, hqf, p, s, rfl, hcons⟩
      have hqf2 : qf = 2 := hqf
      subst hqf2
      suffices ∀ {q : Fin 3} {p s : List T}, (thm6Automaton a b).Consumes q p s 2 →
          (q = 1 → ∃ k : ℕ, p = List.replicate k a ++ [b] ∧ s = List.replicate k a) ∧
          (q = 0 → ∃ n : ℕ, 0 < n ∧
            p = List.replicate n a ++ [b] ∧ s = List.replicate n a ++ [b]) by
        obtain ⟨n, hn, rfl, rfl⟩ := (this hcons).2 rfl
        exact ⟨n, hn, by simp [List.append_assoc]⟩
      intro q p s hcons
      generalize ht : (2 : Fin 3) = t at hcons
      induction hcons with
      | refl q =>
        subst ht
        exact ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
      | @step qa qb qc x y p' s' hδ hrest ih =>
        subst ht
        have ih' := ih rfl
        rcases hδ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
          obtain ⟨k, rfl, rfl⟩ := ih'.1 rfl
          exact ⟨k + 1, Nat.succ_pos k, by simp [List.replicate_succ],
            by rw [List.replicate_succ']; simp [List.append_assoc]⟩
        · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
          obtain ⟨k, rfl, rfl⟩ := ih'.1 rfl
          exact ⟨k + 1, by simp [List.replicate_succ], by simp [List.replicate_succ']⟩
        · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
          generalize ha2 : (2 : Fin 3) = a2 at hrest
          cases hrest with
          | refl => exact ⟨0, rfl, rfl⟩
          | step hδ' _ =>
            rw [← ha2] at hδ'
            rcases hδ' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      have hloop : ∀ m : ℕ,
          (thm6Automaton a b).Consumes 1 (List.replicate m a) (List.replicate m a) 1 := by
        intro m
        induction m with
        | zero => exact .refl 1
        | succ m ih =>
          have hδ : (1 : Fin 3) ∈ (thm6Automaton a b).delta 1 [a] [a] :=
            Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
          have hstep := SensingWKAutomaton.Consumes.step hδ ih
          have hp : [a] ++ List.replicate m a = List.replicate (m + 1) a := by
            rw [List.replicate_succ]; rfl
          have hs : List.replicate m a ++ [a] = List.replicate (m + 1) a := by
            rw [List.replicate_succ']
          rw [hp, hs] at hstep
          exact hstep
      have hstart : (1 : Fin 3) ∈ (thm6Automaton a b).delta 0 [a] [a, b] :=
        Or.inl ⟨rfl, rfl, rfl, rfl⟩
      have hend : (2 : Fin 3) ∈ (thm6Automaton a b).delta 1 [b] [] :=
        Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      have hfull := SensingWKAutomaton.Consumes.step hstart ((hloop k).trans (.single hend))
      refine ⟨2, rfl, List.replicate (k + 1) a ++ [b], List.replicate (k + 1) a ++ [b],
        by simp [List.append_assoc], ?_⟩
      have hp_eq : [a] ++ (List.replicate k a ++ [b]) = List.replicate (k + 1) a ++ [b] := by
        rw [List.replicate_succ]; simp
      have hs_eq : ([] ++ List.replicate k a) ++ [a, b] = List.replicate (k + 1) a ++ [b] := by
        rw [List.replicate_succ']; simp [List.append_assoc]
      rw [hp_eq, hs_eq] at hfull
      exact hfull
  rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, hlang, cyclicClosure_thm6BaseLang]

/-- **Theorem 6** (`thm:6`, `main.tex:417-431`):
$\mathcal{W}_F \subsetneq \mathcal{W}_*$. -/
theorem theorem6_weak_F_ssubset_star (T : Type u) [Nontrivial T] :
    weakWKLanguages T .allFinal ⊂ weakWKLanguages T .star := by
  classical
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨Q, _, M, -, rfl⟩ := mem_weakWKLanguages_iff.mp hL
    exact mem_weakWKLanguages_iff.mpr
      ⟨Q, inferInstance, M, M.satisfies_star_iff.mpr trivial, rfl⟩
  · intro hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne T
    have hmemStar : thm6WitnessLang a b ∈ weakWKLanguages T .star :=
      (thm6Automaton_weakLanguage a b) ▸
        mem_weakWKLanguages_of_finite (thm6Automaton a b)
          ((thm6Automaton a b).satisfies_star_iff.mpr trivial)
    obtain ⟨Q, _, M, hF_sat, hM⟩ := mem_weakWKLanguages_iff.mp (hsub hmemStar)
    have hF : M.IsAllFinal := M.satisfies_allFinal_iff.mp hF_sat
    obtain ⟨r, hr⟩ := M.exists_max_step_length
    have hcount_b : ∀ w ∈ thm6WitnessLang a b, w.count b = 2 := by
      rintro w ⟨n, i, j, -, -, rfl⟩
      simp [List.count_append, List.count_replicate, hab]
    have hw_mem : List.replicate (2 * r + 2) a ++ [b] ++ List.replicate (2 * r + 2) a ++ [b] ∈
        M.weakLanguage := by
      rw [hM]
      exact ⟨2 * r + 2, 2 * r + 2, 0, by omega, by omega, by simp⟩
    rw [SensingWKAutomaton.weakLanguage_eq_cyclicClosure, mem_cyclicClosure_iff] at hw_mem
    obtain ⟨u, hu_acc, hrot⟩ := hw_mem
    have hu_in : u ∈ thm6WitnessLang a b := by
      rw [← cyclicClosure_thm6BaseLang, mem_cyclicClosure_iff]
      exact ⟨_, ⟨2 * r + 2, by omega, rfl⟩, hrot.symm⟩
    obtain ⟨n, i, j, hn, hij, rfl⟩ := hu_in
    have hn_eq : n = 2 * r + 2 := by
      have hlen := hrot.perm.length_eq
      simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil] at hlen
      omega
    subst hn_eq
    rw [SensingWKAutomaton.mem_language_iff,
      SensingWKAutomaton.accepts_iff_exists_consumes] at hu_acc
    obtain ⟨qf, -, p, s, hps, hcons⟩ := hu_acc
    have hu_ne : List.replicate i a ++ [b] ++ List.replicate (2 * r + 2) a ++ [b] ++
        List.replicate j a ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp at this
    obtain ⟨q₁, q₂, x, y, p', s', heps, hδ, -, -, rfl, rfl⟩ :=
      hcons.exists_first_nonempty_step (by rw [← hps]; exact hu_ne)
    have hxy_in : x ++ y ∈ thm6WitnessLang a b := by
      rw [← hM]
      have hcons1 : M.Consumes M.init x y q₂ := by simpa using heps.trans (.single hδ)
      exact M.mem_weakLanguage_of_mem_language (hF.consumes_mem_language hcons1)
    have hxy_cb : (x ++ y).count b = 2 := hcount_b (x ++ y) hxy_in
    have hxy_le : x.length + y.length ≤ r := hr q₁ x y ⟨q₂, hδ⟩
    have hx_pref : x <+: List.replicate i a ++ [b] ++ List.replicate (2 * r + 2) a ++ [b] ++
        List.replicate j a :=
      ⟨p' ++ s' ++ y, by rw [hps]; simp [List.append_assoc]⟩
    have hy_suff : y <:+ List.replicate i a ++ [b] ++ List.replicate (2 * r + 2) a ++ [b] ++
        List.replicate j a :=
      ⟨x ++ p' ++ s', by rw [hps]; simp [List.append_assoc]⟩
    have hx_cb_le : x.count b ≤ 1 := by
      rcases hx_pref with ⟨t, ht⟩
      have hlen_x : x.length ≤ i + 1 + (2 * r + 2) := by omega
      have h1 := congrArg (List.take (i + 1 + (2 * r + 2))) ht
      have hleft_len : (List.replicate i a ++ [b] ++ List.replicate (2 * r + 2) a).length =
          i + 1 + (2 * r + 2) := by simp; omega
      rw [List.append_assoc (List.replicate i a ++ [b] ++ List.replicate (2 * r + 2) a),
        List.take_left' hleft_len,
        List.take_append, List.take_of_length_le hlen_x] at h1
      have hcnt := congrArg (List.count b) h1
      simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil,
        beq_self_eq_true, beq_iff_eq, hab, ↓reduceIte] at hcnt
      omega
    have hy_cb_le : y.count b ≤ 1 := by
      have hrev : y.reverse <+:
          (List.replicate j a ++ [b] ++ List.replicate (2 * r + 2) a ++ [b] ++
            List.replicate i a) := by
        have hr1 := List.reverse_prefix.mpr hy_suff
        simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using hr1
      rcases hrev with ⟨t, ht⟩
      have hlen_y : y.reverse.length ≤ j + 1 + (2 * r + 2) := by simp; omega
      have h1 := congrArg (List.take (j + 1 + (2 * r + 2))) ht
      have hleft_len : (List.replicate j a ++ [b] ++ List.replicate (2 * r + 2) a).length =
          j + 1 + (2 * r + 2) := by simp; omega
      rw [List.append_assoc (List.replicate j a ++ [b] ++ List.replicate (2 * r + 2) a),
        List.take_left' hleft_len,
        List.take_append, List.take_of_length_le hlen_y] at h1
      have hcnt := congrArg (List.count b) h1
      simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil,
        beq_self_eq_true, beq_iff_eq, hab, ↓reduceIte, List.count_reverse] at hcnt
      omega
    have hx_pos : 0 < x.count b := by
      rw [List.count_append] at hxy_cb; omega
    have hy_pos : 0 < y.count b := by
      rw [List.count_append] at hxy_cb; omega
    have hx_gt_i : i < x.length := by
      by_contra hle
      push Not at hle
      rcases hx_pref with ⟨t, ht⟩
      have h1 := congrArg (List.take x.length) ht
      rw [List.take_left, List.append_assoc, List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (by simp; omega), List.take_replicate,
        Nat.min_eq_left hle] at h1
      have hcb : x.count b = 0 := by rw [h1]; simp [List.count_replicate, hab]
      omega
    have hy_gt_j : j < y.length := by
      by_contra hle
      push Not at hle
      have hrev : y.reverse <+:
          (List.replicate j a ++ [b] ++ List.replicate (2 * r + 2) a ++ [b] ++
            List.replicate i a) := by
        have hr1 := List.reverse_prefix.mpr hy_suff
        simpa [List.reverse_append, List.reverse_replicate, List.append_assoc] using hr1
      rcases hrev with ⟨t, ht⟩
      have h1 := congrArg (List.take y.reverse.length) ht
      rw [List.take_left, List.append_assoc, List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (by simp; omega), List.take_replicate,
        Nat.min_eq_left (by simp; omega)] at h1
      have hcb : y.count b = 0 := by
        rw [← List.count_reverse, h1]
        simp [List.count_replicate, hab]
      omega
    omega

end Papers.arxiv_2409_06976
