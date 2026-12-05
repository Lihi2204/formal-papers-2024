module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Bertrand Mathis, "Democratic
   sequences", arXiv:2401.03866, https://arxiv.org/abs/2401.03866. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Order.Real

/-!
# Democratic Sequences: Basic Definitions, Rules, and Section 1 Lemmas

This module formalizes the foundational definitions, democratic choice rules, and Section 1
lemmas (`Lemmas 1–5` and `Proposition 1`) from Anne Bertrand Mathis, *"Democratic sequences"*
(`arXiv:2401.03866`), under standard Lean axioms.

## Main declarations

- `IsWeightFamily`: positive weights on an alphabet `α` summing unconditionally to `1`, with
  countability, finiteness of level superlevel sets, and a nonincreasing `ℕ ≃ α` enumeration when
  `α` is infinite.
- `occCount`, `empFreq`, `deficit`, `excess`, `jokerCount`: occurrence counts on `Finset.Icc 1 M`,
  `M`-frequencies, `M`-deficits, `M`-excesses, and non-alphabet ("Joker") prefix counts.
- `IsDemocraticRule`, `IsStrictDemocraticRule`: general democratic selection rule from step
  `k + 1` onward, and the deterministic lowest-index tie-breaking specialization.
- `tsum_empFreq_add_jokerCount_div`, `tsum_deficit_sub_tsum_excess`, `lemma1_c`, `lemma1_a`,
  `lemma1_b`: general and Joker-free balance identities (`Lemma 1`).
- `lemma2_deficit_le`, `lemma2_deficit_lt_of_appeared`, `lemma2_tsum_deficit_le_one`:
  deficit bounds (`Lemma 2`).
- `lemma3_no_pass_of_weight_lt`: weight threshold exclusion (`Lemma 3`).
- `lemma4_pre_step`, `lemma4_post_step`: first-appearance deficit bounds (`Lemma 4`).
- `lemma5_abs_deficit_succ_sub_le`: one-step Lipschitz variation of deficits (`Lemma 5`).
- `prop1_limsup_empFreq_le`, `tendsto_excess_zero`: upper frequency bound and vanishing of
  excesses (`Proposition 1`).

## Source correspondence

- Weight family and alphabet ordering: Section 1, Method (`main.tex` lines 60–65, 106–108).
- Occurrences, frequencies, deficits, excesses, Joker: Section 1 (`main.tex` lines 66–85,
  110–114).
- Lemma 1 and Remark: Section 1 (`main.tex` lines 120–140, 156–157).
- Proposition 1: Section 1 (`main.tex` lines 159–242).
- Lemmas 2–5: Section 1 (`main.tex` lines 253–324).

## Mathematical notes

- **Alphabet ordering** (`main.tex` lines 61–64, 250–251): the text writes `h < k → λ(a_h) ≤ λ(a_k)`
  for an infinite alphabet with positive summable weights; this is impossible (`not_monotone_enum`),
  and the intended decreasing order (`exists_antitone_enum`) is used later on line 275.
- **Lemma 1 with Joker** (`main.tex` lines 110–114, 120–140, 156–157): when `r ≥ 1` Joker terms
  appear in `u 1, …, u k`, the identity `∑ D_M - ∑ E_M = 0` fails for all `M ≥ k`, being
  replaced by `tsum_deficit_sub_tsum_excess` (`∑ D_M - ∑ E_M = r / M`).
- **Lemma 2** (`main.tex` lines 253–255): the statement claims `D_M(a) < λ(a)` unconditionally,
  whereas `D_M(a) = λ(a)` whenever `a` has not appeared among `u 1, …, u M`; the valid
  inequalities are `lemma2_deficit_le` and `lemma2_deficit_lt_of_appeared`.
- **Lemma 3**: requires injectivity of the alphabet embedding `ι : α → γ` so that `u (M + 1) = ι a`
  cannot arise from another letter `c ≠ a` with `ι c = ι a`.
- **Lemma 4** (`main.tex` lines 308–310): the paper bounds `D_{N_i}` by `λ(a_i)` at stage `N_i`
  (when `N_i > k`); strictly speaking, `≤ λ(a_i)` holds at step `N_i - 1` (`lemma4_pre_step`),
  while at step `N_i` the sharp bound is `λ(a_i) + 1 / N_i` (`lemma4_post_step`).
-/

@[expose] public section

namespace Papers.arxiv_2401_03866

open Filter Finset Function Topology

section WeightFamily

variable {α : Type*}

/-- A positive weight family on an alphabet `α` whose weights have unconditional sum `1`. -/
def IsWeightFamily (w : α → ℝ) : Prop :=
  (∀ a, 0 < w a) ∧ HasSum w 1

theorem isWeightFamily_def (w : α → ℝ) :
    IsWeightFamily w ↔ (∀ a, 0 < w a) ∧ HasSum w 1 :=
  Iff.rfl

@[simp, grind =]
theorem isWeightFamily_iff {w : α → ℝ} :
    IsWeightFamily w ↔ (∀ a, 0 < w a) ∧ HasSum w 1 :=
  Iff.rfl

namespace IsWeightFamily

variable {w : α → ℝ}

theorem pos (hw : IsWeightFamily w) (a : α) : 0 < w a :=
  hw.1 a

theorem hasSum (hw : IsWeightFamily w) : HasSum w 1 :=
  hw.2

theorem summable (hw : IsWeightFamily w) : Summable w :=
  hw.2.summable

theorem tsum_eq_one (hw : IsWeightFamily w) : ∑' a, w a = 1 :=
  hw.2.tsum_eq

theorem nonneg (hw : IsWeightFamily w) (a : α) : 0 ≤ w a :=
  (hw.pos a).le

theorem le_one (hw : IsWeightFamily w) (a : α) : w a ≤ 1 := by
  calc
    w a ≤ ∑' b, w b := hw.summable.le_tsum a (fun b _ ↦ hw.nonneg b)
    _ = 1 := hw.tsum_eq_one

theorem nonempty (hw : IsWeightFamily w) : Nonempty α := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h0 : ∑' a, w a = 0 := tsum_empty
  linarith [hw.tsum_eq_one]

theorem finite_ge (hw : IsWeightFamily w) {c : ℝ} (hc : 0 < c) :
    Set.Finite {a | c ≤ w a} := by
  have ht : Tendsto w cofinite (𝓝 0) := hw.summable.tendsto_cofinite_zero
  have hev : ∀ᶠ a in cofinite, w a < c := ht.eventually_lt_const hc
  simpa only [Filter.eventually_cofinite, not_lt] using hev

/-- Every alphabet supporting a positive summable weight family is countable. -/
theorem countable (hw : IsWeightFamily w) : Countable α := by
  have hsupp : Function.support w = Set.univ := by
    ext a
    simp [(hw.pos a).ne']
  have hc : (Set.univ : Set α).Countable := by
    rw [← hsupp]
    exact hw.summable.countable_support
  exact Set.countable_univ_iff.mp hc

/-- No bijection `e : ℕ ≃ α` makes a positive weight family monotone (`h < k → w (e h) ≤ w (e k)`).
-/
theorem not_monotone_enum (hw : IsWeightFamily w) (e : ℕ ≃ α) :
    ¬ Monotone (w ∘ e) := by
  intro hmono
  have hfin : Set.Finite {a | w (e 0) ≤ w a} := hw.finite_ge (hw.pos (e 0))
  have hsub : Set.univ ⊆ e ⁻¹' {a | w (e 0) ≤ w a} := fun n _ ↦ hmono (Nat.zero_le n)
  have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  exact hinf ((hfin.preimage e.injective.injOn).subset hsub)

private theorem rank_strictMono_aux {α : Type*} (lt : α → α → Prop)
    (irrefl : ∀ x, ¬ lt x x)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (finPre : α → Finset α)
    (hfinPre : ∀ x y, x ∈ finPre y ↔ lt x y)
    {a b : α} (hab : lt a b) :
    (finPre a).card < (finPre b).card := by
  classical
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, (hfinPre a b).mpr hab, fun ha ↦ irrefl a ((hfinPre a a).mp ha)⟩
  · intro x hx
    exact (hfinPre x b).mpr (trans ((hfinPre x a).mp hx) hab)

private theorem rank_surjective_aux {α : Type*} [Infinite α] (lt : α → α → Prop)
    (irrefl : ∀ x, ¬ lt x x)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (tri : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (finPre : α → Finset α)
    (hfinPre : ∀ x y, x ∈ finPre y ↔ lt x y) :
    ∀ n : ℕ, ∃ a : α, (finPre a).card = n := by
  classical
  intro n
  induction n with
  | zero =>
    obtain ⟨x⟩ := Infinite.nonempty α
    let S : Finset α := insert x (finPre x)
    have hSne : S.Nonempty := ⟨x, Finset.mem_insert_self x _⟩
    obtain ⟨a, haS, haMin⟩ := Finset.exists_min_image S (fun z ↦ (finPre z).card) hSne
    refine ⟨a, ?_⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb
    have hba : lt b a := (hfinPre b a).mp hb
    have hbS : b ∈ S := by
      rcases Finset.mem_insert.mp haS with rfl | haPre
      · exact Finset.mem_insert_of_mem hb
      · exact Finset.mem_insert_of_mem ((hfinPre b x).mpr (trans hba ((hfinPre a x).mp haPre)))
    have hlt := rank_strictMono_aux lt irrefl trans finPre hfinPre hba
    exact absurd (haMin b hbS) (not_le_of_gt hlt)
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    let B : Finset α := insert a (finPre a)
    obtain ⟨y, hyB⟩ := Infinite.exists_notMem_finset B
    have hay : lt a y := by
      rcases tri a y with h | rfl | h
      · exact h
      · exact absurd (Finset.mem_insert_self a _) hyB
      · exact absurd (Finset.mem_insert_of_mem ((hfinPre y a).mpr h)) hyB
    let T : Finset α := (insert y (finPre y)).filter (fun z ↦ lt a z)
    have hyT : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_insert_self y _, hay⟩
    obtain ⟨b, hbT, hbMin⟩ := Finset.exists_min_image T (fun z ↦ (finPre z).card) ⟨y, hyT⟩
    have hab : lt a b := (Finset.mem_filter.mp hbT).2
    refine ⟨b, ?_⟩
    have hEq : finPre b = insert a (finPre a) := by
      ext z
      rw [hfinPre, Finset.mem_insert, hfinPre]
      constructor
      · intro hzb
        rcases tri z a with hza | rfl | haz
        · exact Or.inr hza
        · exact Or.inl rfl
        · have hzT : z ∈ T := by
            refine Finset.mem_filter.mpr ⟨?_, haz⟩
            rcases Finset.mem_insert.mp (Finset.mem_filter.mp hbT).1 with hby | hbPre
            · rw [hby] at hzb
              exact Finset.mem_insert_of_mem ((hfinPre z y).mpr hzb)
            · exact Finset.mem_insert_of_mem
                ((hfinPre z y).mpr (trans hzb ((hfinPre b y).mp hbPre)))
          have hlt := rank_strictMono_aux lt irrefl trans finPre hfinPre hzb
          exact absurd (hbMin z hzT) (not_le_of_gt hlt)
      · rintro (rfl | hza)
        · exact hab
        · exact trans hza hab
    rw [hEq, Finset.card_insert_of_notMem, ha]
    intro haPre
    exact irrefl a ((hfinPre a a).mp haPre)

/-- Every infinite positive weight family admits a bijection `e : ℕ ≃ α` making `w ∘ e`
antitone (`n ≤ m → w (e m) ≤ w (e n)`). -/
theorem exists_antitone_enum (hw : IsWeightFamily w) (hα : Infinite α) :
    ∃ e : ℕ ≃ α, Antitone (w ∘ e) := by
  classical
  let _ : Countable α := hw.countable
  obtain ⟨f, hf⟩ := exists_injective_nat α
  let lt : α → α → Prop := fun x y ↦ w y < w x ∨ (w y = w x ∧ f x < f y)
  have irrefl : ∀ x, ¬ lt x x := by
    intro x hx
    rcases hx with h | ⟨_, h⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  have trans : ∀ {x y z}, lt x y → lt y z → lt x z := by
    intro x y z hxy hyz
    rcases hxy with hxy | ⟨exy, fxy⟩
    · rcases hyz with hyz | ⟨eyz, _⟩
      · exact Or.inl (hyz.trans hxy)
      · exact Or.inl (eyz ▸ hxy)
    · rcases hyz with hyz | ⟨eyz, fyz⟩
      · exact Or.inl (exy ▸ hyz)
      · exact Or.inr ⟨eyz.trans exy, fxy.trans fyz⟩
  have tri : ∀ x y, lt x y ∨ x = y ∨ lt y x := by
    intro x y
    rcases lt_trichotomy (w x) (w y) with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases lt_trichotomy (f x) (f y) with hfx | hfx | hfx
      · exact Or.inl (Or.inr ⟨h.symm, hfx⟩)
      · exact Or.inr (Or.inl (hf hfx))
      · exact Or.inr (Or.inr (Or.inr ⟨h, hfx⟩))
    · exact Or.inl (Or.inl h)
  let finPre : α → Finset α := fun y ↦ (hw.finite_ge (hw.pos y)).toFinset.filter (fun x ↦ lt x y)
  have hfinPre : ∀ x y, x ∈ finPre y ↔ lt x y := by
    intro x y
    simp only [finPre, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      and_iff_right_iff_imp]
    rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  let rank : α → ℕ := fun a ↦ (finPre a).card
  have hmono : ∀ {a b : α}, lt a b → rank a < rank b :=
    fun hab ↦ rank_strictMono_aux lt irrefl trans finPre hfinPre hab
  have hInj : Injective rank := by
    intro a b hab
    rcases tri a b with h | rfl | h
    · exact absurd hab (ne_of_lt (hmono h))
    · rfl
    · exact absurd hab.symm (ne_of_lt (hmono h))
  have hSurj : Surjective rank :=
    rank_surjective_aux lt irrefl trans tri finPre hfinPre
  let e : ℕ ≃ α := (Equiv.ofBijective rank ⟨hInj, hSurj⟩).symm
  refine ⟨e, fun m n hmn ↦ ?_⟩
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · have hlt_rel : lt (e m) (e n) := by
      rcases tri (e m) (e n) with h | heq | h
      · exact h
      · exact absurd (e.injective heq) (ne_of_lt hlt)
      · have hr : rank (e n) < rank (e m) := hmono h
        have hrm : rank (e m) = m := (Equiv.ofBijective rank ⟨hInj, hSurj⟩).right_inv m
        have hrn : rank (e n) = n := (Equiv.ofBijective rank ⟨hInj, hSurj⟩).right_inv n
        rw [hrm, hrn] at hr
        exact absurd hlt (not_lt_of_gt hr)
    rcases hlt_rel with h | ⟨h, _⟩
    · exact h.le
    · exact h.le

end IsWeightFamily

end WeightFamily

section Frequencies

variable {α γ : Type*}

/-- Number of indices `n ∈ {1, …, M}` at which `u n = x`. -/
noncomputable def occCount (u : ℕ → γ) (M : ℕ) (x : γ) : ℕ := by
  classical exact ((Finset.Icc 1 M).filter fun n ↦ u n = x).card

theorem occCount_def (u : ℕ → γ) (M : ℕ) (x : γ) :
    occCount u M x = by classical exact ((Finset.Icc 1 M).filter fun n ↦ u n = x).card :=
  rfl

theorem occCount_eq_card_filter [DecidableEq γ] (u : ℕ → γ) (M : ℕ) (x : γ) :
    occCount u M x = ((Finset.Icc 1 M).filter fun n ↦ u n = x).card := by
  rw [occCount_def]
  congr 2

@[simp]
theorem occCount_zero (u : ℕ → γ) (x : γ) : occCount u 0 x = 0 := by
  simp [occCount_def]

theorem occCount_one (u : ℕ → γ) (x : γ) :
    occCount u 1 x = by classical exact if u 1 = x then 1 else 0 := by
  classical
  rw [occCount_eq_card_filter, Finset.Icc_self, Finset.filter_singleton]
  split_ifs <;> simp

theorem occCount_succ_eq (u : ℕ → γ) (M : ℕ) (x : γ) :
    occCount u (M + 1) x = occCount u M x + by classical exact if u (M + 1) = x then 1 else 0 := by
  classical
  simp only [occCount_eq_card_filter]
  have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnot])]
  · simp

theorem occCount_succ_of_eq {u : ℕ → γ} {M : ℕ} {x : γ} (h : u (M + 1) = x) :
    occCount u (M + 1) x = occCount u M x + 1 := by
  classical
  rw [occCount_succ_eq]
  simp [h]

theorem occCount_succ_of_ne {u : ℕ → γ} {M : ℕ} {x : γ} (h : u (M + 1) ≠ x) :
    occCount u (M + 1) x = occCount u M x := by
  classical
  rw [occCount_succ_eq]
  simp [h]

theorem occCount_le (u : ℕ → γ) (M : ℕ) (x : γ) : occCount u M x ≤ M := by
  classical
  rw [occCount_eq_card_filter]
  calc
    ((Finset.Icc 1 M).filter fun n ↦ u n = x).card ≤ (Finset.Icc 1 M).card :=
      Finset.card_filter_le _ _
    _ = M := by simp

theorem occCount_mono {u : ℕ → γ} {M N : ℕ} (hMN : M ≤ N) (x : γ) :
    occCount u M x ≤ occCount u N x := by
  classical
  simp only [occCount_eq_card_filter]
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.Icc_subset_Icc_right hMN

theorem occCount_eq_zero_iff {u : ℕ → γ} {M : ℕ} {x : γ} :
    occCount u M x = 0 ↔ ∀ n ∈ Finset.Icc 1 M, u n ≠ x := by
  classical
  rw [occCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem occCount_pos_iff {u : ℕ → γ} {M : ℕ} {x : γ} :
    0 < occCount u M x ↔ ∃ n ∈ Finset.Icc 1 M, u n = x := by
  rw [Nat.pos_iff_ne_zero, ne_eq, occCount_eq_zero_iff]
  push Not
  rfl

theorem occCount_eq_zero_of_forall_ne {u : ℕ → γ} {M : ℕ} {x : γ}
    (h : ∀ n ∈ Finset.Icc 1 M, u n ≠ x) : occCount u M x = 0 :=
  occCount_eq_zero_iff.mpr h

theorem sum_occCount_eq_card_filter_mem [DecidableEq γ] (u : ℕ → γ) (M : ℕ) (s : Finset γ) :
    ∑ x ∈ s, occCount u M x = ((Finset.Icc 1 M).filter fun n ↦ u n ∈ s).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := u) (s := (Finset.Icc 1 M).filter fun n ↦ u n ∈ s) (t := s)
    (fun n hn ↦ (Finset.mem_filter.mp hn).2)
  rw [hfib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [occCount_eq_card_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩

/-- Number of indices `n ∈ {1, …, M}` whose value `u n` lies outside `Set.range ι`. -/
noncomputable def jokerCount (ι : α → γ) (u : ℕ → γ) (M : ℕ) : ℕ := by
  classical exact ((Finset.Icc 1 M).filter fun n ↦ u n ∉ Set.range ι).card

theorem jokerCount_def (ι : α → γ) (u : ℕ → γ) (M : ℕ) :
    jokerCount ι u M = by
      classical exact ((Finset.Icc 1 M).filter fun n ↦ u n ∉ Set.range ι).card :=
  rfl

@[simp]
theorem jokerCount_zero (ι : α → γ) (u : ℕ → γ) : jokerCount ι u 0 = 0 := by
  classical
  simp [jokerCount_def]

theorem jokerCount_le (ι : α → γ) (u : ℕ → γ) (M : ℕ) : jokerCount ι u M ≤ M := by
  classical
  rw [jokerCount_def]
  calc
    ((Finset.Icc 1 M).filter fun n ↦ u n ∉ Set.range ι).card ≤ (Finset.Icc 1 M).card :=
      Finset.card_filter_le _ _
    _ = M := by simp

theorem jokerCount_eq_zero_of_forall_mem {ι : α → γ} {u : ℕ → γ} {M : ℕ}
    (h : ∀ n ∈ Finset.Icc 1 M, u n ∈ Set.range ι) : jokerCount ι u M = 0 := by
  classical
  rw [jokerCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hmem
  exact hmem (h n hn)

theorem jokerCount_succ_of_mem {ι : α → γ} {u : ℕ → γ} {M : ℕ}
    (h : u (M + 1) ∈ Set.range ι) : jokerCount ι u (M + 1) = jokerCount ι u M := by
  classical
  simp only [jokerCount_def]
  have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.filter_insert, ite_eq_right]
  intro hnot
  exact absurd h hnot

theorem hasSum_occCount_of_inj {ι : α → γ} (hι : Injective ι) (u : ℕ → γ) (M : ℕ) :
    HasSum (fun a ↦ (occCount u M (ι a) : ℝ)) ((M : ℝ) - (jokerCount ι u M : ℝ)) := by
  classical
  let img : Finset γ := ((Finset.Icc 1 M).image u).filter fun x ↦ x ∈ Set.range ι
  let T : Finset α := img.preimage ι hι.injOn
  have hzero : ∀ a ∉ T, (occCount u M (ι a) : ℝ) = 0 := by
    intro a haT
    rw [Nat.cast_eq_zero]
    refine occCount_eq_zero_of_forall_ne fun n hn heq ↦ haT ?_
    refine Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨?_, ⟨a, rfl⟩⟩)
    exact Finset.mem_image.mpr ⟨n, hn, heq⟩
  have hsum_eq : ∑ a ∈ T, (occCount u M (ι a) : ℝ) = (M : ℝ) - (jokerCount ι u M : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.sum_image (fun a _ b _ hab ↦ hι hab)]
    have hsum : ∑ x ∈ T.image ι, occCount u M x =
        ((Finset.Icc 1 M).filter fun n ↦ u n ∈ Set.range ι).card := by
      rw [sum_occCount_eq_card_filter_mem]
      congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, T, img,
        Finset.mem_preimage]
      constructor
      · rintro ⟨hn, ⟨a, ⟨-, _⟩, heq⟩⟩
        exact ⟨hn, ⟨a, heq⟩⟩
      · rintro ⟨hn, ⟨a, ha⟩⟩
        refine ⟨hn, ⟨a, ⟨⟨n, hn, ha.symm⟩, ⟨a, rfl⟩⟩, ha⟩⟩
    rw [hsum]
    have hpart : ((Finset.Icc 1 M).filter fun n ↦ u n ∈ Set.range ι).card + jokerCount ι u M =
        (Finset.Icc 1 M).card := by
      rw [jokerCount_def]
      exact Finset.card_filter_add_card_filter_not (fun n ↦ u n ∈ Set.range ι)
    have hcard : (Finset.Icc 1 M).card = M := by simp
    have hcast : (((Finset.Icc 1 M).filter fun n ↦ u n ∈ Set.range ι).card : ℝ) +
        (jokerCount ι u M : ℝ) = (M : ℝ) := by
      exact_mod_cast hpart.trans hcard
    linarith
  rw [← hsum_eq]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- Empirical `M`-frequency of letter `x` in the prefix `u 1, …, u M`.
By Mathlib division totalization, `empFreq u 0 x = 0`. -/
noncomputable def empFreq (u : ℕ → γ) (M : ℕ) (x : γ) : ℝ :=
  (occCount u M x : ℝ) / (M : ℝ)

theorem empFreq_def (u : ℕ → γ) (M : ℕ) (x : γ) :
    empFreq u M x = (occCount u M x : ℝ) / (M : ℝ) :=
  rfl

@[simp]
theorem empFreq_zero (u : ℕ → γ) (x : γ) : empFreq u 0 x = 0 := by
  simp [empFreq_def]

theorem empFreq_nonneg (u : ℕ → γ) (M : ℕ) (x : γ) : 0 ≤ empFreq u M x := by
  rw [empFreq_def]
  positivity

theorem empFreq_le_one (u : ℕ → γ) (M : ℕ) (x : γ) : empFreq u M x ≤ 1 := by
  rw [empFreq_def]
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))]
    exact_mod_cast occCount_le u M x

theorem empFreq_eq_zero_of_occCount_eq_zero {u : ℕ → γ} {M : ℕ} {x : γ}
    (h : occCount u M x = 0) : empFreq u M x = 0 := by
  simp [empFreq_def, h]

theorem empFreq_succ_eq_self {u : ℕ → γ} {M : ℕ} {x : γ} (h : u (M + 1) = x) :
    empFreq u (M + 1) x = ((occCount u M x : ℝ) + 1) / ((M + 1 : ℕ) : ℝ) := by
  rw [empFreq_def, occCount_succ_of_eq h, Nat.cast_add, Nat.cast_one]

theorem empFreq_succ_ne {u : ℕ → γ} {M : ℕ} {x : γ} (h : u (M + 1) ≠ x) :
    empFreq u (M + 1) x = (occCount u M x : ℝ) / ((M + 1 : ℕ) : ℝ) := by
  rw [empFreq_def, occCount_succ_of_ne h]

theorem empFreq_succ_le_of_ne {u : ℕ → γ} {M : ℕ} {x : γ} (h : u (M + 1) ≠ x) :
    empFreq u (M + 1) x ≤ empFreq u M x := by
  rcases eq_or_ne M 0 with rfl | hM
  · rw [empFreq_succ_ne h, occCount_zero, empFreq_zero]
    simp
  · rw [empFreq_succ_ne h, empFreq_def]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) ?_ ?_
    · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    · exact_mod_cast Nat.le_succ M

theorem abs_empFreq_succ_sub_le (u : ℕ → γ) {M : ℕ} (hM : 1 ≤ M) (x : γ) :
    |empFreq u (M + 1) x - empFreq u M x| ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hcle : (occCount u M x : ℝ) ≤ (M : ℝ) := by exact_mod_cast occCount_le u M x
  have hc0 : (0 : ℝ) ≤ (occCount u M x : ℝ) := Nat.cast_nonneg _
  by_cases h : u (M + 1) = x
  · rw [empFreq_succ_eq_self h, empFreq_def]
    have hdiff : ((occCount u M x : ℝ) + 1) / ((M + 1 : ℕ) : ℝ) -
        (occCount u M x : ℝ) / (M : ℝ) =
        ((M : ℝ) - (occCount u M x : ℝ)) / ((M : ℝ) * ((M + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hM1pos]
    nlinarith
  · rw [empFreq_succ_ne h, empFreq_def]
    have hdiff : (occCount u M x : ℝ) / ((M + 1 : ℕ) : ℝ) -
        (occCount u M x : ℝ) / (M : ℝ) =
        -((occCount u M x : ℝ) / ((M : ℝ) * ((M + 1 : ℕ) : ℝ))) := by
      push_cast
      field_simp
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hM1pos]
    nlinarith

theorem empFreq_sub_one_add_inv_ge (u : ℕ → γ) {m : ℕ} (hm : 2 ≤ m) (x : γ) :
    empFreq u m x ≤ empFreq u (m - 1) x + ((m - 1 : ℕ) : ℝ)⁻¹ := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  simp only [Nat.add_sub_cancel]
  by_cases h : u (M + 1) = x
  · rw [empFreq_succ_eq_self h, empFreq_def]
    rw [inv_eq_one_div, ← add_div]
    refine div_le_div₀ (by positivity) le_rfl hMpos ?_
    push_cast
    linarith
  · calc
      empFreq u (M + 1) x ≤ empFreq u M x := empFreq_succ_le_of_ne h
      _ ≤ empFreq u M x + (M : ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)

/-- `M`-deficit of letter `a`: `max (w a - empFreq u M (ι a)) 0`. -/
noncomputable def deficit (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (M : ℕ) (a : α) : ℝ :=
  max (w a - empFreq u M (ι a)) 0

/-- `M`-excess of letter `a`: `max (empFreq u M (ι a) - w a) 0`. -/
noncomputable def excess (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (M : ℕ) (a : α) : ℝ :=
  max (empFreq u M (ι a) - w a) 0

theorem deficit_def (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (M : ℕ) (a : α) :
    deficit ι w u M a = max (w a - empFreq u M (ι a)) 0 :=
  rfl

theorem excess_def (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (M : ℕ) (a : α) :
    excess ι w u M a = max (empFreq u M (ι a) - w a) 0 :=
  rfl

theorem deficit_nonneg (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (M : ℕ) (a : α) :
    0 ≤ deficit ι w u M a :=
  le_max_right _ _

theorem excess_nonneg (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (M : ℕ) (a : α) :
    0 ≤ excess ι w u M a :=
  le_max_right _ _

theorem deficit_sub_excess (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (M : ℕ) (a : α) :
    deficit ι w u M a - excess ι w u M a = w a - empFreq u M (ι a) := by
  rw [deficit_def, excess_def]
  rcases le_total (empFreq u M (ι a)) (w a) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]

theorem deficit_eq_zero_of_pos_excess {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {M : ℕ} {a : α}
    (h : 0 < excess ι w u M a) : deficit ι w u M a = 0 := by
  rw [excess_def, lt_max_iff] at h
  rcases h with h | h
  · rw [deficit_def, max_eq_right]
    linarith
  · exact absurd h (lt_irrefl 0)

theorem excess_eq_zero_of_pos_deficit {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {M : ℕ} {a : α}
    (h : 0 < deficit ι w u M a) : excess ι w u M a = 0 := by
  rw [deficit_def, lt_max_iff] at h
  rcases h with h | h
  · rw [excess_def, max_eq_right]
    linarith
  · exact absurd h (lt_irrefl 0)

theorem deficit_le_weight {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {M : ℕ} {a : α}
    (hw : 0 ≤ w a) : deficit ι w u M a ≤ w a := by
  rw [deficit_def]
  exact max_le (sub_le_self _ (empFreq_nonneg u M (ι a))) hw

theorem excess_le_empFreq {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {M : ℕ} {a : α}
    (hw : 0 ≤ w a) : excess ι w u M a ≤ empFreq u M (ι a) := by
  rw [excess_def]
  exact max_le (sub_le_self _ hw) (empFreq_nonneg u M (ι a))

theorem deficit_eq_weight_of_occCount_eq_zero {ι : α → γ} {w : α → ℝ} {u : ℕ → γ}
    {M : ℕ} {a : α} (hw : 0 ≤ w a) (h : occCount u M (ι a) = 0) :
    deficit ι w u M a = w a := by
  rw [deficit_def, empFreq_eq_zero_of_occCount_eq_zero h, sub_zero, max_eq_left hw]

theorem deficit_le_of_not_chosen {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {M : ℕ} {a : α}
    (h : u (M + 1) ≠ ι a) : deficit ι w u M a ≤ deficit ι w u (M + 1) a := by
  rw [deficit_def, deficit_def]
  exact max_le_max (sub_le_sub_left (empFreq_succ_le_of_ne h) _) le_rfl

theorem excess_antitone_of_not_chosen {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {M : ℕ} {a : α}
    (h : u (M + 1) ≠ ι a) : excess ι w u (M + 1) a ≤ excess ι w u M a := by
  rw [excess_def, excess_def]
  exact max_le_max (sub_le_sub_right (empFreq_succ_le_of_ne h) _) le_rfl

theorem summable_empFreq {ι : α → γ} (hι : Injective ι) (u : ℕ → γ) (M : ℕ) :
    Summable fun a ↦ empFreq u M (ι a) := by
  have hsum : HasSum (fun a ↦ (occCount u M (ι a) : ℝ) * (M : ℝ)⁻¹)
      (((M : ℝ) - (jokerCount ι u M : ℝ)) * (M : ℝ)⁻¹) :=
    (hasSum_occCount_of_inj hι u M).mul_right (M : ℝ)⁻¹
  refine hsum.summable.congr fun a ↦ ?_
  rw [empFreq_def, div_eq_mul_inv]

theorem summable_deficit {w : α → ℝ} (hw : IsWeightFamily w) (ι : α → γ) (u : ℕ → γ) (M : ℕ) :
    Summable fun a ↦ deficit ι w u M a :=
  Summable.of_nonneg_of_le (fun a ↦ deficit_nonneg ι w u M a)
    (fun a ↦ deficit_le_weight (hw.nonneg a)) hw.summable

theorem summable_excess {w : α → ℝ} (hw : IsWeightFamily w) {ι : α → γ} (hι : Injective ι)
    (u : ℕ → γ) (M : ℕ) : Summable fun a ↦ excess ι w u M a :=
  Summable.of_nonneg_of_le (fun a ↦ excess_nonneg ι w u M a)
    (fun a ↦ excess_le_empFreq (hw.nonneg a)) (summable_empFreq hι u M)

end Frequencies

section DemocraticRule

variable {α γ : Type*}

/-- A sequence `u : ℕ → γ` follows a democratic rule for `(ι, w)` from step `k + 1` onward if
`1 ≤ k` and, for every `M ≥ k`, `u (M + 1)` is a letter in `Set.range ι` attaining the maximum
`M`-deficit whenever at least one letter has strictly positive `M`-deficit. -/
def IsDemocraticRule (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (k : ℕ) : Prop :=
  1 ≤ k ∧ (∀ M, k ≤ M → u (M + 1) ∈ Set.range ι) ∧
    (∀ M, k ≤ M → (∃ a, 0 < deficit ι w u M a) →
      ∃ a, u (M + 1) = ι a ∧ ∀ b, deficit ι w u M b ≤ deficit ι w u M a)

theorem isDemocraticRule_def (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (k : ℕ) :
    IsDemocraticRule ι w u k ↔
      1 ≤ k ∧ (∀ M, k ≤ M → u (M + 1) ∈ Set.range ι) ∧
        (∀ M, k ≤ M → (∃ a, 0 < deficit ι w u M a) →
          ∃ a, u (M + 1) = ι a ∧ ∀ b, deficit ι w u M b ≤ deficit ι w u M a) :=
  Iff.rfl

@[simp, grind =]
theorem isDemocraticRule_iff {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {k : ℕ} :
    IsDemocraticRule ι w u k ↔
      1 ≤ k ∧ (∀ M, k ≤ M → u (M + 1) ∈ Set.range ι) ∧
        (∀ M, k ≤ M → (∃ a, 0 < deficit ι w u M a) →
          ∃ a, u (M + 1) = ι a ∧ ∀ b, deficit ι w u M b ≤ deficit ι w u M a) :=
  Iff.rfl

/-- Deterministic democratic choice rule with index function `idx : α → ℕ`: at each step `M ≥ k`,
if some letter is late (`0 < deficit`), `u (M + 1)` chooses a letter of maximum deficit having the
smallest `idx`; otherwise it chooses `a₀`. -/
def IsStrictDemocraticRule (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (k : ℕ)
    (idx : α → ℕ) (a₀ : α) : Prop :=
  1 ≤ k ∧ Injective idx ∧
    (∀ M, k ≤ M → (∃ a, 0 < deficit ι w u M a) →
      ∃ a, u (M + 1) = ι a ∧
        (∀ b, deficit ι w u M b ≤ deficit ι w u M a) ∧
        (∀ b, deficit ι w u M b = deficit ι w u M a → idx a ≤ idx b)) ∧
    (∀ M, k ≤ M → (∀ a, deficit ι w u M a = 0) → u (M + 1) = ι a₀)

theorem isStrictDemocraticRule_def (ι : α → γ) (w : α → ℝ) (u : ℕ → γ) (k : ℕ)
    (idx : α → ℕ) (a₀ : α) :
    IsStrictDemocraticRule ι w u k idx a₀ ↔
      1 ≤ k ∧ Injective idx ∧
        (∀ M, k ≤ M → (∃ a, 0 < deficit ι w u M a) →
          ∃ a, u (M + 1) = ι a ∧
            (∀ b, deficit ι w u M b ≤ deficit ι w u M a) ∧
            (∀ b, deficit ι w u M b = deficit ι w u M a → idx a ≤ idx b)) ∧
        (∀ M, k ≤ M → (∀ a, deficit ι w u M a = 0) → u (M + 1) = ι a₀) :=
  Iff.rfl

@[simp, grind =]
theorem isStrictDemocraticRule_iff {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {k : ℕ}
    {idx : α → ℕ} {a₀ : α} :
    IsStrictDemocraticRule ι w u k idx a₀ ↔
      1 ≤ k ∧ Injective idx ∧
        (∀ M, k ≤ M → (∃ a, 0 < deficit ι w u M a) →
          ∃ a, u (M + 1) = ι a ∧
            (∀ b, deficit ι w u M b ≤ deficit ι w u M a) ∧
            (∀ b, deficit ι w u M b = deficit ι w u M a → idx a ≤ idx b)) ∧
        (∀ M, k ≤ M → (∀ a, deficit ι w u M a = 0) → u (M + 1) = ι a₀) :=
  Iff.rfl

namespace IsStrictDemocraticRule

theorem isDemocraticRule {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {k : ℕ}
    {idx : α → ℕ} {a₀ : α} (hs : IsStrictDemocraticRule ι w u k idx a₀) :
    IsDemocraticRule ι w u k := by
  refine ⟨hs.1, ?_, ?_⟩
  · intro M hM
    by_cases hlat : ∃ a, 0 < deficit ι w u M a
    · obtain ⟨a, ha, _⟩ := hs.2.2.1 M hM hlat
      exact ⟨a, ha.symm⟩
    · have hzero : ∀ a, deficit ι w u M a = 0 := by
        intro a
        refine le_antisymm ?_ (deficit_nonneg ι w u M a)
        by_contra hlt
        exact hlat ⟨a, not_le.mp hlt⟩
      exact ⟨a₀, (hs.2.2.2 M hM hzero).symm⟩
  · intro M hM hlat
    obtain ⟨a, ha, hmax, _⟩ := hs.2.2.1 M hM hlat
    exact ⟨a, ha, hmax⟩

theorem next_eq_of_agree {ι : α → γ} {w : α → ℝ} {u v : ℕ → γ} {k M : ℕ}
    {idx : α → ℕ} {a₀ : α}
    (hu : IsStrictDemocraticRule ι w u k idx a₀)
    (hv : IsStrictDemocraticRule ι w v k idx a₀)
    (hM : k ≤ M) (hagree : ∀ n ∈ Finset.Icc 1 M, u n = v n) :
    u (M + 1) = v (M + 1) := by
  have hdef : ∀ a, deficit ι w u M a = deficit ι w v M a := by
    intro a
    have hocc : occCount u M (ι a) = occCount v M (ι a) := by
      classical
      simp only [occCount_eq_card_filter]
      congr 1
      exact Finset.filter_congr fun n hn ↦ by rw [hagree n hn]
    simp only [deficit_def, empFreq_def, hocc]
  by_cases hlat : ∃ a, 0 < deficit ι w u M a
  · have hlatv : ∃ a, 0 < deficit ι w v M a := by
      obtain ⟨a, ha⟩ := hlat
      exact ⟨a, hdef a ▸ ha⟩
    obtain ⟨a, hua, hmaxu, hminu⟩ := hu.2.2.1 M hM hlat
    obtain ⟨b, hvb, hmaxv, hminv⟩ := hv.2.2.1 M hM hlatv
    have hba : deficit ι w u M b ≤ deficit ι w u M a := hmaxu b
    have hab : deficit ι w u M a ≤ deficit ι w u M b := by
      rw [hdef a, hdef b]
      exact hmaxv a
    have heq : deficit ι w u M a = deficit ι w u M b := le_antisymm hab hba
    have hidxab : idx a ≤ idx b := hminu b heq.symm
    have hidxba : idx b ≤ idx a := hminv a (by rw [← hdef a, ← hdef b, heq])
    have hab_eq : a = b := hu.2.1 (le_antisymm hidxab hidxba)
    rw [hua, hvb, hab_eq]
  · have hzu : ∀ a, deficit ι w u M a = 0 := fun a ↦
      le_antisymm (not_lt.mp fun h ↦ hlat ⟨a, h⟩) (deficit_nonneg ι w u M a)
    have hzv : ∀ a, deficit ι w v M a = 0 := fun a ↦ by
      rw [← hdef a]
      exact hzu a
    rw [hu.2.2.2 M hM hzu, hv.2.2.2 M hM hzv]

end IsStrictDemocraticRule

end DemocraticRule

section Section1Lemmas

variable {α γ : Type*}

/-! ### Lemma 1 -/

/-- The sum of empirical frequencies across the alphabet plus the Joker frequency fraction at
step `M ≥ 1` equals `1`. -/
theorem tsum_empFreq_add_jokerCount_div {ι : α → γ} (hι : Injective ι)
    (u : ℕ → γ) {M : ℕ} (hM : 1 ≤ M) :
    (∑' a, empFreq u M (ι a)) + (jokerCount ι u M : ℝ) / (M : ℝ) = 1 := by
  have hsum : HasSum (fun a ↦ empFreq u M (ι a))
      (((M : ℝ) - (jokerCount ι u M : ℝ)) / (M : ℝ)) := by
    have h0 := (hasSum_occCount_of_inj hι u M).mul_right (M : ℝ)⁻¹
    simpa only [div_eq_mul_inv, empFreq_def] using h0
  rw [hsum.tsum_eq]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Difference between total `M`-deficit and total `M`-excess equals the Joker fraction
`jokerCount ι u M / M` at every step `M ≥ 1`. -/
theorem tsum_deficit_sub_tsum_excess {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) (u : ℕ → γ) {M : ℕ} (hM : 1 ≤ M) :
    (∑' a, deficit ι w u M a) - (∑' a, excess ι w u M a) =
      (jokerCount ι u M : ℝ) / (M : ℝ) := by
  have hD := summable_deficit hw ι u M
  have hE := summable_excess hw hι u M
  have hF := summable_empFreq hι u M
  rw [← hD.tsum_sub hE]
  have hcongr : (fun a ↦ deficit ι w u M a - excess ι w u M a) =
      (fun a ↦ w a - empFreq u M (ι a)) := by
    ext a
    exact deficit_sub_excess ι w u M a
  rw [hcongr, hw.summable.tsum_sub hF, hw.tsum_eq_one]
  linarith [tsum_empFreq_add_jokerCount_div hι u hM]

/-- Total `M`-excess never exceeds total `M`-deficit, even in the presence of Joker terms. -/
theorem tsum_excess_le_tsum_deficit {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) (u : ℕ → γ) (M : ℕ) :
    (∑' a, excess ι w u M a) ≤ (∑' a, deficit ι w u M a) := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hE0 : ∀ a, excess ι w u 0 a = 0 := fun a ↦ by
      rw [excess_def, empFreq_zero, zero_sub, max_eq_right]
      linarith [hw.nonneg a]
    simp only [hE0, tsum_zero]
    exact tsum_nonneg fun a ↦ deficit_nonneg ι w u 0 a
  · have h1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have heq := tsum_deficit_sub_tsum_excess hw hι u h1
    have hj : 0 ≤ (jokerCount ι u M : ℝ) / (M : ℝ) := by positivity
    linarith

/-- If some letter is in excess at step `M`, then some letter has strictly positive `M`-deficit. -/
theorem exists_pos_deficit_of_pos_excess {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {M : ℕ}
    (h : ∃ b, 0 < excess ι w u M b) : ∃ a, 0 < deficit ι w u M a := by
  obtain ⟨b, hb⟩ := h
  have hE : Summable fun a ↦ excess ι w u M a := summable_excess hw hι u M
  have hposE : 0 < ∑' a, excess ι w u M a :=
    hE.tsum_pos (fun a ↦ excess_nonneg ι w u M a) b hb
  have hposD : 0 < ∑' a, deficit ι w u M a :=
    hposE.trans_le (tsum_excess_le_tsum_deficit hw hι u M)
  by_contra hno
  push Not at hno
  have hD0 : ∀ a, deficit ι w u M a = 0 :=
    fun a ↦ le_antisymm (hno a) (deficit_nonneg ι w u M a)
  simp only [hD0, tsum_zero, lt_self_iff_false] at hposD

/-- Without Joker terms, the algebraic sum of deficits minus excesses equals `0` at every `M ≥ 1`.
-/
theorem lemma1_c {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {M : ℕ} (hM : 1 ≤ M)
    (hno : ∀ n, 1 ≤ n → u n ∈ Set.range ι) :
    (∑' a, deficit ι w u M a) - (∑' a, excess ι w u M a) = 0 := by
  rw [tsum_deficit_sub_tsum_excess hw hι u hM]
  rw [jokerCount_eq_zero_of_forall_mem (fun n hn ↦ hno n (Finset.mem_Icc.mp hn).1)]
  simp

/-- Without Joker terms, the sum of all `M`-deficits equals the sum of all `M`-excesses (`M ≥ 1`).
-/
theorem lemma1_a {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {M : ℕ} (hM : 1 ≤ M)
    (hno : ∀ n, 1 ≤ n → u n ∈ Set.range ι) :
    (∑' a, deficit ι w u M a) = (∑' a, excess ι w u M a) :=
  sub_eq_zero.mp (lemma1_c hw hι hM hno)

/-- Without Joker terms, at step `M ≥ 1` some letter is in excess if and only if some letter is
late. -/
theorem lemma1_b {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {M : ℕ} (hM : 1 ≤ M)
    (hno : ∀ n, 1 ≤ n → u n ∈ Set.range ι) :
    (∃ b, 0 < excess ι w u M b) ↔ (∃ a, 0 < deficit ι w u M a) := by
  refine ⟨exists_pos_deficit_of_pos_excess hw hι, ?_⟩
  rintro ⟨a, ha⟩
  have hD : Summable fun a ↦ deficit ι w u M a := summable_deficit hw ι u M
  have hposD : 0 < ∑' a, deficit ι w u M a :=
    hD.tsum_pos (fun c ↦ deficit_nonneg ι w u M c) a ha
  have hposE : 0 < ∑' b, excess ι w u M b := by
    rw [← lemma1_a hw hι hM hno]
    exact hposD
  by_contra hnoE
  push Not at hnoE
  have hE0 : ∀ b, excess ι w u M b = 0 :=
    fun b ↦ le_antisymm (hnoE b) (excess_nonneg ι w u M b)
  simp only [hE0, tsum_zero, lt_self_iff_false] at hposE

/-! ### Lemma 2 -/

/-- Every letter's `M`-deficit is at most its assigned weight `w a`. -/
theorem lemma2_deficit_le {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {M : ℕ} {a : α}
    (hw : 0 ≤ w a) : deficit ι w u M a ≤ w a :=
  deficit_le_weight hw

/-- Once `a` has appeared among `u 1, …, u M` (`M ≥ 1`), its `M`-deficit is strictly less than
`w a`. -/
theorem lemma2_deficit_lt_of_appeared {ι : α → γ} {w : α → ℝ} {u : ℕ → γ} {M : ℕ} {a : α}
    (hwa : 0 < w a) (hM : 1 ≤ M) (happ : 0 < occCount u M (ι a)) :
    deficit ι w u M a < w a := by
  rw [deficit_def]
  have hfreq : 0 < empFreq u M (ι a) := by
    rw [empFreq_def]
    exact div_pos (Nat.cast_pos.mpr happ) (Nat.cast_pos.mpr hM)
  exact max_lt (sub_lt_self _ hfreq) hwa

/-- The sum of the `M`-deficits over the entire alphabet is at most `1`. -/
theorem lemma2_tsum_deficit_le_one {w : α → ℝ} (hw : IsWeightFamily w)
    (ι : α → γ) (u : ℕ → γ) (M : ℕ) :
    ∑' a, deficit ι w u M a ≤ 1 := by
  calc
    ∑' a, deficit ι w u M a ≤ ∑' a, w a :=
      (summable_deficit hw ι u M).tsum_le_tsum (fun a ↦ deficit_le_weight (hw.nonneg a)) hw.summable
    _ = 1 := hw.tsum_eq_one

/-! ### Lemma 3 -/

/-- If some letter `b` has `M`-deficit at least `g` (`M ≥ k`), no letter `a` with `w a < g` can
be selected at step `M + 1` under a democratic rule. -/
theorem lemma3_no_pass_of_weight_lt {ι : α → γ} (hι : Injective ι)
    {w : α → ℝ} {u : ℕ → γ} {k M : ℕ} {g : ℝ} {a b : α}
    (hd : IsDemocraticRule ι w u k) (hM : k ≤ M)
    (hgb : g ≤ deficit ι w u M b) (hwlt : w a < g) (hwa : 0 ≤ w a) :
    u (M + 1) ≠ ι a := by
  intro hu
  have hpos : 0 < deficit ι w u M b := by
    have hwa_le : deficit ι w u M a ≤ w a := deficit_le_weight hwa
    have ha_nonneg : 0 ≤ deficit ι w u M a := deficit_nonneg ι w u M a
    linarith
  obtain ⟨c, hc, hmax⟩ := hd.2.2 M hM ⟨b, hpos⟩
  have hca : c = a := hι (hc.symm.trans hu)
  subst hca
  have hbc : deficit ι w u M b ≤ deficit ι w u M c := hmax b
  have hca_le : deficit ι w u M c ≤ w c := deficit_le_weight hwa
  linarith

/-! ### Lemma 4 -/

/-- When `a` appears for the first time at step `N > k`, every letter's deficit at the preceding
step `N - 1` is at most `w a`. -/
theorem lemma4_pre_step {ι : α → γ} (hι : Injective ι)
    {w : α → ℝ} {u : ℕ → γ} {k N : ℕ} {a : α}
    (hd : IsDemocraticRule ι w u k) (hwa : 0 < w a) (hkN : k < N)
    (huN : u N = ι a) (hfirst : ∀ n ∈ Finset.Icc 1 (N - 1), u n ≠ ι a) :
    ∀ b, deficit ι w u (N - 1) b ≤ w a := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hkM : k ≤ M := by omega
  simp only [Nat.add_sub_cancel] at hfirst ⊢
  have hocc : occCount u M (ι a) = 0 := occCount_eq_zero_of_forall_ne hfirst
  have hda : deficit ι w u M a = w a := deficit_eq_weight_of_occCount_eq_zero hwa.le hocc
  have hpos : 0 < deficit ι w u M a := hda ▸ hwa
  obtain ⟨c, hc, hmax⟩ := hd.2.2 M hkM ⟨a, hpos⟩
  have hca : c = a := hι (hc.symm.trans huN)
  subst hca
  intro b
  exact (hmax b).trans_eq hda

/-- When `a` appears for the first time at step `N > k`, every letter's deficit immediately after
step `N` is at most `w a + 1 / N`. -/
theorem lemma4_post_step {ι : α → γ} (hι : Injective ι)
    {w : α → ℝ} {u : ℕ → γ} {k N : ℕ} {a : α}
    (hd : IsDemocraticRule ι w u k) (hwa : 0 < w a) (hkN : k < N)
    (huN : u N = ι a) (hfirst : ∀ n ∈ Finset.Icc 1 (N - 1), u n ≠ ι a) :
    ∀ b, deficit ι w u N b ≤ w a + 1 / (N : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM1 : 1 ≤ M := le_trans hd.1 (by omega)
  have hpre := lemma4_pre_step hι hd hwa hkN huN hfirst
  intro b
  have hstep : |deficit ι w u (M + 1) b - deficit ι w u M b| ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
    rw [deficit_def, deficit_def]
    calc
      |max (w b - empFreq u (M + 1) (ι b)) 0 - max (w b - empFreq u M (ι b)) 0|
        ≤ |(w b - empFreq u (M + 1) (ι b)) - (w b - empFreq u M (ι b))| :=
          abs_max_sub_max_le_abs _ _ _
      _ = |empFreq u (M + 1) (ι b) - empFreq u M (ι b)| := by
          rw [show (w b - empFreq u (M + 1) (ι b)) - (w b - empFreq u M (ι b)) =
            -(empFreq u (M + 1) (ι b) - empFreq u M (ι b)) by ring, abs_neg]
      _ ≤ 1 / ((M + 1 : ℕ) : ℝ) := abs_empFreq_succ_sub_le u hM1 (ι b)
  have hsub := (abs_le.mp hstep).2
  have hpre_b := hpre b
  simp only [Nat.add_sub_cancel] at hpre_b
  linarith

/-! ### Lemma 5 -/

/-- One-step variation of `M`-deficit (`M ≥ 1`) is at most `1 / (M + 1)`. -/
theorem lemma5_abs_deficit_succ_sub_le (ι : α → γ) (w : α → ℝ) (u : ℕ → γ)
    {M : ℕ} (hM : 1 ≤ M) (b : α) :
    |deficit ι w u (M + 1) b - deficit ι w u M b| ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
  rw [deficit_def, deficit_def]
  calc
    |max (w b - empFreq u (M + 1) (ι b)) 0 - max (w b - empFreq u M (ι b)) 0|
      ≤ |(w b - empFreq u (M + 1) (ι b)) - (w b - empFreq u M (ι b))| :=
        abs_max_sub_max_le_abs _ _ _
    _ = |empFreq u (M + 1) (ι b) - empFreq u M (ι b)| := by
        rw [show (w b - empFreq u (M + 1) (ι b)) - (w b - empFreq u M (ι b)) =
          -(empFreq u (M + 1) (ι b) - empFreq u M (ι b)) by ring, abs_neg]
    _ ≤ 1 / ((M + 1 : ℕ) : ℝ) := abs_empFreq_succ_sub_le u hM (ι b)

/-! ### Proposition 1 -/

private theorem prop1_not_gt {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) (b : α) :
    ¬ w b < Filter.limsup (fun N ↦ empFreq u N (ι b)) Filter.atTop := by
  classical
  intro hgt
  set L : ℝ := Filter.limsup (fun N ↦ empFreq u N (ι b)) Filter.atTop
  set f : ℝ := L - w b
  have hf : 0 < f := sub_pos.mpr hgt
  have hCobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun N ↦ empFreq u N (ι b)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun N ↦ empFreq_nonneg u N (ι b)
  have hfreq : ∃ᶠ N in Filter.atTop, w b + f / 2 < empFreq u N (ι b) := by
    have hlt : w b + f / 2 < L := by
      dsimp only [f]
      linarith
    exact Filter.frequently_lt_of_lt_limsup hCobdd hlt
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show 0 < f / 4 by linarith)
  let K : ℕ := max (max k 1) (N₀ + 1)
  obtain ⟨P, hP⟩ := exists_nat_one_div_lt (show 0 < (f / 2) / ((K : ℝ) + 1) by positivity)
  let M₀ : ℕ := max (K + 1) (P + 1)
  obtain ⟨M, hMfreq, hMM₀⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop M₀)).exists
  have hPM : P + 1 ≤ M := (le_max_right _ _).trans hMM₀
  have hoccPos : 0 < occCount u M (ι b) := by
    by_contra h0
    have h0' : occCount u M (ι b) = 0 := Nat.eq_zero_of_not_pos h0
    rw [empFreq_eq_zero_of_occCount_eq_zero h0'] at hMfreq
    have hwb : 0 ≤ w b := hw.nonneg b
    linarith
  let hits : Finset ℕ := (Finset.Icc 1 M).filter fun n ↦ u n = ι b
  have hhitsNe : hits.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have h0 : occCount u M (ι b) = 0 := by
      rw [occCount_eq_card_filter]
      change hits.card = 0
      rw [hempty, Finset.card_empty]
    omega
  let m : ℕ := hits.max' hhitsNe
  have hmMem : m ∈ hits := Finset.max'_mem hits hhitsNe
  have hmIcc : m ∈ Finset.Icc 1 M := (Finset.mem_filter.mp hmMem).1
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
  have hmM : m ≤ M := (Finset.mem_Icc.mp hmIcc).2
  have hum : u m = ι b := (Finset.mem_filter.mp hmMem).2
  have hocc_eq : occCount u m (ι b) = occCount u M (ι b) := by
    classical
    simp only [occCount_eq_card_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnm⟩, hun⟩
      exact ⟨⟨hn1, hnm.trans hmM⟩, hun⟩
    · rintro ⟨⟨hn1, hnM⟩, hun⟩
      refine ⟨⟨hn1, ?_⟩, hun⟩
      exact Finset.le_max' hits n (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnM⟩, hun⟩)
  have hfreq_m : w b + f / 2 < empFreq u m (ι b) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hdiv : empFreq u M (ι b) ≤ empFreq u m (ι b) := by
      rw [empFreq_def, empFreq_def, hocc_eq]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_pos (by exact_mod_cast hmM)
    exact hMfreq.trans_le hdiv
  have hKm : K < m := by
    by_contra hle
    have hmK : m ≤ K := not_lt.mp hle
    have hocc_le_m : (occCount u m (ι b) : ℝ) ≤ (m : ℝ) := by exact_mod_cast occCount_le u m (ι b)
    have hP_lt : ((K : ℝ) + 1) / ((P : ℝ) + 1) < f / 2 := by
      have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have h1 : 1 / ((P : ℝ) + 1) * ((K : ℝ) + 1) < f / 2 := (lt_div_iff₀ hK1pos).mp hP
      linarith [show ((K : ℝ) + 1) / ((P : ℝ) + 1) = 1 / ((P : ℝ) + 1) * ((K : ℝ) + 1) by ring]
    have hPm : (m : ℝ) / (M : ℝ) ≤ ((K : ℝ) + 1) / ((P : ℝ) + 1) := by
      have hP1pos : (0 : ℝ) < (P : ℝ) + 1 := by positivity
      refine div_le_div₀ (by positivity) ?_ hP1pos ?_
      · have hmK' : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmK
        linarith
      · exact_mod_cast hPM
    have hfreq_le : empFreq u M (ι b) ≤ (m : ℝ) / (M : ℝ) := by
      rw [empFreq_def, ← hocc_eq]
      exact div_le_div_of_nonneg_right hocc_le_m (by positivity)
    have hwb : 0 ≤ w b := hw.nonneg b
    linarith
  have hk_le_m1 : k ≤ m - 1 := by
    have hk_lt : k < m := lt_of_le_of_lt (le_trans (le_max_left k 1) (le_max_left _ _)) hKm
    omega
  have hm2 : 2 ≤ m := by
    have h1_lt : 1 < m := lt_of_le_of_lt (le_trans (le_max_right k 1) (le_max_left _ _)) hKm
    omega
  have hN₀m : N₀ + 1 ≤ m - 1 := by
    have hN1_lt : N₀ + 1 < m := lt_of_le_of_lt (le_max_right (max k 1) (N₀ + 1)) hKm
    omega
  have hinv_m1 : ((m - 1 : ℕ) : ℝ)⁻¹ < f / 4 := by
    have hinv_le : ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 1 / (N₀ + 1 : ℝ) := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN₀m)
    exact hinv_le.trans_lt hN₀
  have hfreq_m1 : w b + f / 4 < empFreq u (m - 1) (ι b) := by
    have hstep := empFreq_sub_one_add_inv_ge u hm2 (ι b)
    linarith
  have hexcess : 0 < excess ι w u (m - 1) b := by
    rw [excess_def, lt_max_iff]
    left
    linarith
  obtain ⟨a, ha⟩ := exists_pos_deficit_of_pos_excess hw hι ⟨b, hexcess⟩
  obtain ⟨c, hc, hmax⟩ := hd.2.2 (m - 1) hk_le_m1 ⟨a, ha⟩
  have hm_eq : (m - 1) + 1 = m := by omega
  rw [hm_eq, hum] at hc
  have hcb : c = b := hι (hc.symm)
  subst hcb
  have hac : deficit ι w u (m - 1) a ≤ deficit ι w u (m - 1) c := hmax a
  have hc0 : deficit ι w u (m - 1) c = 0 := deficit_eq_zero_of_pos_excess hexcess
  linarith

/-- No letter's upper asymptotic frequency exceeds its assigned weight. -/
theorem prop1_limsup_empFreq_le {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) (b : α) :
    Filter.limsup (fun N ↦ empFreq u N (ι b)) Filter.atTop ≤ w b := by
  by_contra hlt
  exact prop1_not_gt hw hι hd b (not_le.mp hlt)

/-- Every letter's `M`-excess converges to `0` along a democratic sequence. -/
theorem tendsto_excess_zero {w : α → ℝ} (hw : IsWeightFamily w)
    {ι : α → γ} (hι : Injective ι) {u : ℕ → γ} {k : ℕ}
    (hd : IsDemocraticRule ι w u k) (b : α) :
    Filter.Tendsto (fun N ↦ excess ι w u N b) Filter.atTop (𝓝 0) := by
  have hBdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun N ↦ empFreq u N (ι b)) :=
    Filter.isBoundedUnder_of ⟨1, fun N ↦ empFreq_le_one u N (ι b)⟩
  have hlimsup := prop1_limsup_empFreq_le hw hι hd b
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun N ↦
    hc.trans_le (excess_nonneg ι w u N b), fun c hc ↦ ?_⟩
  have hev := Filter.eventually_lt_add_pos_of_limsup_le hBdd hlimsup hc
  refine hev.mono fun N hN ↦ ?_
  rw [excess_def, max_lt_iff]
  exact ⟨by linarith, hc⟩

end Section1Lemmas

end Papers.arxiv_2401_03866
