module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Pernice, Oscar Sprumont, Mary
   Wootters, "List-Decoding Capacity Implies Capacity on the q-ary Symmetric Channel",
   arXiv:2410.20020 (v1), https://arxiv.org/abs/2410.20020. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ListDecodingCapacity
public import Papers.arxiv_2410_20020.Decoding

/-!
# Code Rate, List-Decodability, and Channel Capacities

This module formalizes Section 2.5 (and the randomized-vs-deterministic decoder equivalence for
Section 2.4) of Francisco Pernice, Oscar Sprumont, and Mary Wootters, *List-Decoding Capacity
Implies Capacity on the q-ary Symmetric Channel* (`arXiv:2410.20020v1`), recalling canonical
`PaperLib` predicates for code rates, list-decodability, and list-decoding capacity together
with reliable communication and Shannon capacity on the $q$-ary symmetric channel.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20020.codeRate`, `Papers.arxiv_2410_20020.IsListDecodable`,
  `Papers.arxiv_2410_20020.AdmitsReliableCommQSC`,
  `Papers.arxiv_2410_20020.AchievesQSCCapacity`,
  `Papers.arxiv_2410_20020.AchievesListDecodingCapacity`: rate, list-decodability, and
  channel capacity definitions (recalled from `Coding.codeRate`,
  `InformationTheory.IsListDecodable`, and `InformationTheory.AchievesListDecodingCapacity`).
* `Papers.arxiv_2410_20020.achievesQSCCapacity_iff_randomized`: equivalence between the
  deterministic-decoder and randomized-decoder formulations of `AchievesQSCCapacity` for
  $p \in [0, (q - 1) / q]$ via the optimality of `mlDecoder`.

## Source correspondence

* Section 2.5, Definition 1 (`\label{defncapacityqsc}`, `main.tex:236-241`) $\leftrightarrow$
  `codeRate`, `AdmitsReliableCommQSC`, `AchievesQSCCapacity`,
  `achievesQSCCapacity_iff_randomized`.
* Section 2.5, Definition 2 (`\label{defnlistcapacity}`, `main.tex:244-253`) $\leftrightarrow$
  `IsListDecodable`, `AchievesListDecodingCapacity`.

## Formalization notes

* In Section 2.5 (`main.tex:245`), the prose defines $(p, L)$-list-decodability by saying that the
  ball of radius $p n$ around $z$ contains at most "$p n$ codewords", whereas Section 1
  (`intro3.tex:12`, $|\{c \in C : d(w, c) \le p n\}| \le L$), Section 5 (`main.tex:627-630`), and
  Appendix A (`main.tex:688`) use the list-size bound $L$. We formalize the standard bound $L$ in
  `IsListDecodable`.
-/

@[expose] public section

namespace Papers.arxiv_2410_20020

open Finset Filter Real
open scoped BigOperators Topology

variable {F : Type*}

/-! ### Section 2.5: Code Rate, List-Decodability, and Channel Capacities -/

/-- The rate $\mathrm{rate}(C) = (\log_q |C|) / n$ of a code $C \subseteq F^n$, recalled from
the canonical `Coding.codeRate`. -/
noncomputable def codeRate {n : ℕ} [Fintype F] (C : Set (Fin n → F)) : ℝ :=
  Coding.codeRate C

@[simp]
theorem codeRate_eq_codingCodeRate {n : ℕ} [Fintype F] (C : Set (Fin n → F)) :
    codeRate C = Coding.codeRate C :=
  rfl

theorem codeRate_def {n : ℕ} [Fintype F] (C : Set (Fin n → F)) :
    codeRate C = Real.logb (Fintype.card F) (Nat.card C) / n := by
  rw [codeRate, Coding.codeRate_def, Fintype.card_fin]

/-- For a linear code $C \subseteq \mathbb{F}_q^n$,
$\mathrm{rate}(C) = \dim_{\mathbb{F}_q}(C) / n$. -/
theorem codeRate_submodule_eq_finrank_div {n : ℕ} [Field F] [Fintype F]
    (C : Submodule F (Fin n → F)) :
    codeRate (C : Set (Fin n → F)) = (Module.finrank F C : ℝ) / n := by
  classical
  rw [codeRate_def]
  have hcard : Nat.card (C : Set (Fin n → F)) = Fintype.card F ^ Module.finrank F C := by
    change Nat.card C = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := C)]
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  rw [hcard, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq1, mul_one]

/-- A code $C \subseteq \alpha^n$ is $(p, L)$-list-decodable if for every word $w \in \alpha^n$,
the Hamming ball $\{c \in C : d(w, c) \le p n\}$ contains at most $L$ codewords. Defined via the
canonical `InformationTheory.IsListDecodable` predicate. -/
abbrev IsListDecodable {n : ℕ} {α : Type*} [DecidableEq α]
    (p : ℝ) (L : ℕ) (C : Set (Fin n → α)) : Prop :=
  InformationTheory.IsListDecodable C p L

theorem isListDecodable_def {n : ℕ} {α : Type*} [DecidableEq α]
    (p : ℝ) (L : ℕ) (C : Set (Fin n → α)) :
    IsListDecodable p L C = InformationTheory.IsListDecodable C p L :=
  rfl

theorem isListDecodable_iff {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℝ} {L : ℕ} {C : Set (Fin n → α)} :
    IsListDecodable p L C ↔
      ∀ w : Fin n → α,
        (@Finset.filter (Fin n → α)
          (fun c : Fin n → α ↦ c ∈ C ∧ (hammingDist w c : ℝ) ≤ p * n)
          (Classical.decPred _) Finset.univ).card ≤ L := by
  classical
  rw [IsListDecodable, InformationTheory.isListDecodable_iff_card_filter_hammingDist]
  refine forall_congr' fun w ↦ ?_
  refine iff_of_eq (congrArg (· ≤ L) (congrArg Finset.card ?_))
  ext c
  simp [Fintype.card_fin]

theorem IsListDecodable.pos_of_nonempty {n : ℕ} {α : Type*} [Finite α] [DecidableEq α]
    {p : ℝ} {L : ℕ} {C : Set (Fin n → α)} (hL : IsListDecodable p L C)
    (hC : C.Nonempty) (hp : 0 ≤ p) :
    1 ≤ L := by
  have := Fintype.ofFinite α
  rcases hC with ⟨c, hc⟩
  refine le_trans ?_ ((isListDecodable_iff.mp hL) c)
  refine Finset.card_pos.mpr ⟨c, ?_⟩
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨Finset.mem_univ c, hc, by simp [mul_nonneg hp (Nat.cast_nonneg n)]⟩

theorem IsListDecodable.mono_right {n : ℕ} {α : Type*} [DecidableEq α]
    {p : ℝ} {L L' : ℕ} {C : Set (Fin n → α)} (h : IsListDecodable p L C) (hLL' : L ≤ L') :
    IsListDecodable p L' C :=
  InformationTheory.isListDecodable_iff.mpr
    (InformationTheory.IsListRecoverable.mono_listSize
      (InformationTheory.isListDecodable_iff.mp h) hLL')

theorem IsListDecodable.mono_left {n : ℕ} {α : Type*} [DecidableEq α]
    {p p' : ℝ} {L : ℕ} {C : Set (Fin n → α)} (h : IsListDecodable p L C) (hpp' : p' ≤ p) :
    IsListDecodable p' L C :=
  InformationTheory.isListDecodable_iff.mpr
    (InformationTheory.IsListRecoverable.mono_radius
      (InformationTheory.isListDecodable_iff.mp h) hpp')

/-- A family of codes $\{C_n \subseteq F^n\}$ admits reliable communication over the $q$-ary
symmetric channel with noise parameter sequence $p_n$ if there exist decoders $D_n : F^n \to C_n$
and $\varepsilon_n \to 0$ such that eventually
$\Pr_{z \sim p_n}[D_n(c + z) = c] \ge 1 - \varepsilon_n$ for all $c \in C_n$. -/
def AdmitsReliableCommQSC [Zero F] [Add F] [Fintype F] [DecidableEq F]
    (p : ℕ → ℝ) (C : ∀ n, Set (Fin n → F)) : Prop :=
  ∃ (D : ∀ n, (Fin n → F) → (Fin n → F)) (ε : ℕ → ℝ),
    Tendsto ε atTop (nhds 0) ∧
    ∀ᶠ n in atTop,
      (∀ m, D n m ∈ C n) ∧
      ∀ c ∈ C n, 1 - ε n ≤ qaryProb (p n) {z | D n (c + z) = c}

theorem admitsReliableCommQSC_def [Zero F] [Add F] [Fintype F] [DecidableEq F]
    (p : ℕ → ℝ) (C : ∀ n, Set (Fin n → F)) :
    AdmitsReliableCommQSC p C =
      (∃ (D : ∀ n, (Fin n → F) → (Fin n → F)) (ε : ℕ → ℝ),
        Tendsto ε atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          (∀ m, D n m ∈ C n) ∧
          ∀ c ∈ C n, 1 - ε n ≤ qaryProb (p n) {z | D n (c + z) = c}) :=
  rfl

@[simp, grind =]
theorem admitsReliableCommQSC_iff [Zero F] [Add F] [Fintype F] [DecidableEq F]
    {p : ℕ → ℝ} {C : ∀ n, Set (Fin n → F)} :
    AdmitsReliableCommQSC p C ↔
      ∃ (D : ∀ n, (Fin n → F) → (Fin n → F)) (ε : ℕ → ℝ),
        Tendsto ε atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          (∀ m, D n m ∈ C n) ∧
          ∀ c ∈ C n, 1 - ε n ≤ qaryProb (p n) {z | D n (c + z) = c} :=
  Iff.rfl

/-- A sequence of linear codes $\{C_n \subseteq \mathbb{F}_q^n\}$ achieves capacity over the
$q$-ary symmetric channel $\mathrm{qSC}_p$ if $\mathrm{rate}(C_n) \to 1 - H_q(p)$ and there exist
decoders $D_n : \mathbb{F}_q^n \to C_n$ and $\varepsilon_n \to 0$ (with $\varepsilon_n \ge 0$ and
$p - \varepsilon_n \in [0, 1]$) such that eventually
$\Pr_{z \sim p - \varepsilon_n}[D_n(c + z) = c] \ge 1 - \varepsilon_n$ for all $c \in C_n$. -/
def AchievesQSCCapacity [Field F] [Fintype F] [DecidableEq F]
    (p : ℝ) (C : ∀ n, Submodule F (Fin n → F)) : Prop :=
  Tendsto (fun n ↦ codeRate (C n : Set (Fin n → F))) atTop
    (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) ∧
  ∃ (D : ∀ n, (Fin n → F) → (Fin n → F)) (ε : ℕ → ℝ),
    Tendsto ε atTop (nhds 0) ∧
    ∀ᶠ n in atTop,
      0 ≤ ε n ∧ (p - ε n) ∈ Set.Icc 0 1 ∧
      (∀ m, D n m ∈ C n) ∧
      ∀ c ∈ C n, 1 - ε n ≤ qaryProb (p - ε n) {z | D n (c + z) = c}

theorem achievesQSCCapacity_def [Field F] [Fintype F] [DecidableEq F]
    (p : ℝ) (C : ∀ n, Submodule F (Fin n → F)) :
    AchievesQSCCapacity p C =
      (Tendsto (fun n ↦ codeRate (C n : Set (Fin n → F))) atTop
        (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) ∧
      ∃ (D : ∀ n, (Fin n → F) → (Fin n → F)) (ε : ℕ → ℝ),
        Tendsto ε atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          0 ≤ ε n ∧ (p - ε n) ∈ Set.Icc 0 1 ∧
          (∀ m, D n m ∈ C n) ∧
          ∀ c ∈ C n, 1 - ε n ≤ qaryProb (p - ε n) {z | D n (c + z) = c}) :=
  rfl

@[simp, grind =]
theorem achievesQSCCapacity_iff [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} {C : ∀ n, Submodule F (Fin n → F)} :
    AchievesQSCCapacity p C ↔
      Tendsto (fun n ↦ codeRate (C n : Set (Fin n → F))) atTop
        (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) ∧
      ∃ (D : ∀ n, (Fin n → F) → (Fin n → F)) (ε : ℕ → ℝ),
        Tendsto ε atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          0 ≤ ε n ∧ (p - ε n) ∈ Set.Icc 0 1 ∧
          (∀ m, D n m ∈ C n) ∧
          ∀ c ∈ C n, 1 - ε n ≤ qaryProb (p - ε n) {z | D n (c + z) = c} :=
  Iff.rfl

/-- For $0 \le p \le (q - 1) / q$, `AchievesQSCCapacity p C` (deterministic decoders) is
equivalent to the randomized-decoder formulation of `main.tex:211-241` because `mlDecoder` is
optimal among all randomized decoders by `min_randomized_success_le_symmetricMLDecoder`. -/
theorem achievesQSCCapacity_iff_randomized [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hpq : p ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))
    {C : ∀ n, Submodule F (Fin n → F)} :
    AchievesQSCCapacity p C ↔
      Tendsto (fun n ↦ codeRate (C n : Set (Fin n → F))) atTop
        (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) ∧
      ∃ (W : ∀ n, (Fin n → F) → (Fin n → F) → ℝ) (ε : ℕ → ℝ),
        Tendsto ε atTop (nhds 0) ∧
        ∀ᶠ n in atTop,
          0 ≤ ε n ∧ (p - ε n) ∈ Set.Icc 0 1 ∧
          (∀ m, ∀ c ∈ C n, 0 ≤ W n m c) ∧
          (∀ m, ∃ _ : DecidablePred (· ∈ (C n : Set (Fin n → F))),
            ∑ c ∈ Finset.univ.filter (· ∈ (C n : Set (Fin n → F))), W n m c ≤ 1) ∧
          ∀ c ∈ C n, 1 - ε n ≤ ∑ z : Fin n → F, qaryNoisyWeight (p - ε n) z * W n (c + z) c := by
  classical
  constructor
  · rintro ⟨hrate, D, ε, hε_lim, hε_ev⟩
    refine ⟨hrate, fun n m c ↦ if D n m = c then 1 else 0, ε, hε_lim, ?_⟩
    filter_upwards [hε_ev] with n ⟨hε0, hpε, hDm, hsucc⟩
    refine ⟨hε0, hpε, fun _ _ _ ↦ by split_ifs <;> norm_num, fun m ↦ ⟨Classical.decPred _, ?_⟩,
      fun c hc ↦ ?_⟩
    · simp_rw [eq_comm (a := D n m)]
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    · have hc' := hsucc c hc
      rw [qaryProb_def] at hc'
      refine hc'.trans_eq (Finset.sum_congr rfl fun z _ ↦ ?_)
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> ring
  · rintro ⟨hrate, W, ε, hε_lim, hε_ev⟩
    refine ⟨hrate, fun n ↦ mlDecoder (C n), ε, hε_lim, ?_⟩
    filter_upwards [hε_ev] with n ⟨hε0, hpε, hW_nn, hW_sum, hsucc⟩
    refine ⟨hε0, hpε, fun m ↦ mlDecoder_mem (C n) m, fun c hc ↦ ?_⟩
    have hW_sum' : ∀ m, ∑ c' ∈ Finset.univ.filter (· ∈ (C n : Set (Fin n → F))), W n m c' ≤ 1 := by
      intro m
      obtain ⟨_, hm⟩ := hW_sum m
      simpa using hm
    have hpεq : p - ε n ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) :=
      (sub_le_self p hε0).trans hpq
    have h_opt := min_randomized_success_le_symmetricMLDecoder (C n)
      (isSymmetricMLDecoder_mlDecoder (C n)) (W n) hW_nn hW_sum' hpε.1 hpεq
    have h_inf_ge :
        1 - ε n ≤
          (Finset.univ.filter (· ∈ (C n : Set (Fin n → F)))).inf' ⟨0, by simp⟩
            (fun c' ↦ ∑ z : Fin n → F, qaryNoisyWeight (p - ε n) z * W n (c' + z) c') := by
      refine Finset.le_inf' ⟨0, by simp⟩ _ fun c' hc' ↦ ?_
      exact hsucc c' (Finset.mem_filter.mp hc').2
    rw [qaryProb_mlDecoder_add_comm_eq (C n) (p - ε n) hc, decodingSuccessProb_def]
    refine (h_inf_ge.trans h_opt).trans_eq ?_
    rw [qaryProb_def, qaryProb_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Set.mem_ofPred_eq, mem_zeroDecodingRegion_iff]

/-- A sequence of linear codes $\{C_n \subseteq \mathbb{F}_q^n\}$ achieves list-decoding capacity
at noise fraction $p$ if $\mathrm{rate}(C_n) \to 1 - H_q(p)$ and for every list-size function
$L(n) \to \infty$, there exists $\varepsilon_n \to 0$ (with $\varepsilon_n \ge 0$) such that
eventually $C_n$ is $(p - \varepsilon_n, L(n))$-list-decodable. Recalled from the canonical
`InformationTheory.AchievesListDecodingCapacity`. -/
abbrev AchievesListDecodingCapacity [Field F] [Fintype F] [DecidableEq F]
    (p : ℝ) (C : ∀ n, Submodule F (Fin n → F)) : Prop :=
  InformationTheory.AchievesListDecodingCapacity p C

@[simp]
theorem achievesListDecodingCapacity_eq_informationTheory [Field F] [Fintype F] [DecidableEq F]
    (p : ℝ) (C : ∀ n, Submodule F (Fin n → F)) :
    AchievesListDecodingCapacity p C = InformationTheory.AchievesListDecodingCapacity p C :=
  rfl

theorem achievesListDecodingCapacity_def [Field F] [Fintype F] [DecidableEq F]
    (p : ℝ) (C : ∀ n, Submodule F (Fin n → F)) :
    AchievesListDecodingCapacity p C =
      (Tendsto (fun n ↦ codeRate (C n : Set (Fin n → F))) atTop
        (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) ∧
      ∀ L : ℕ → ℕ, Tendsto L atTop atTop →
        ∃ ε : ℕ → ℝ,
          Tendsto ε atTop (nhds 0) ∧
          ∀ᶠ n in atTop,
            0 ≤ ε n ∧ IsListDecodable (p - ε n) (L n) (C n : Set (Fin n → F))) :=
  rfl

theorem achievesListDecodingCapacity_iff [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} {C : ∀ n, Submodule F (Fin n → F)} :
    AchievesListDecodingCapacity p C ↔
      Tendsto (fun n ↦ codeRate (C n : Set (Fin n → F))) atTop
        (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) ∧
      ∀ L : ℕ → ℕ, Tendsto L atTop atTop →
        ∃ ε : ℕ → ℝ,
          Tendsto ε atTop (nhds 0) ∧
          ∀ᶠ n in atTop,
            0 ≤ ε n ∧ IsListDecodable (p - ε n) (L n) (C n : Set (Fin n → F)) :=
  Iff.rfl

end Papers.arxiv_2410_20020
