module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02021.SteppingUpProb
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Foundations of Hypergraph Stepping-Up: `stepDelta`, Claim 3, and Lemma 3.3

This module formalizes the binary-bit stepping-up infrastructure for
`Papers.arxiv_2404_02021.SteppingUp` (`main.tex:641-699`), using only standard Lean axioms:

1. **`stepDelta` Properties I & II**: `stepDelta_comm`, `stepDelta_lt`, `stepDelta_ne_of_lt`,
   `stepDelta_eq_max_of_lt`, `stepDelta_fin_eq_sup`, and `stepDelta_chain_eq_sup`, plus
   `steppingUpColoring` triple-evaluation lemmas.
2. **Claim 3**: `HasDeltaIncreasing`, `HasDeltaDecreasing`, and
   `card_le_choose_of_no_delta_inc_dec`.
3. **Lemma 3.3 (`\label{blueclique}`, Case-1 off-by-one repair)**: counterexample
   `exists_blue_clique_steppingUpColoring_top` at `n = 2`, `G = ⊤`, plus sharp bounds
   `card_blue_clique_steppingUpColoring_le` and `not_embeds_blue_clique_steppingUpColoring_succ`.
-/

namespace Papers.arxiv_2404_02021

open Finset TauCeti.UniformHypergraph

public section

/-! ### 1. Properties of `stepDelta` and `steppingUpColoring` -/

/-- Symmetry of the highest differing bit `stepDelta u v`. -/
theorem stepDelta_comm {m : ℕ} (u v : Fin (2 ^ m)) : stepDelta u v = stepDelta v u := by
  simp [stepDelta_def, Nat.xor_comm]

/-- For distinct `u, v : Fin (2 ^ m)`, the highest differing bit satisfies `stepDelta u v < m`. -/
theorem stepDelta_lt {m : ℕ} {u v : Fin (2 ^ m)} (huv : u ≠ v) : stepDelta u v < m := by
  rw [stepDelta_def]
  have hne : u.1 ^^^ v.1 ≠ 0 := fun h ↦ huv <| Fin.ext <| Nat.eq_of_testBit_eq fun i ↦ by
    have hb := congrArg (fun n ↦ n.testBit i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hb
    cases hu : u.1.testBit i <;> cases hv : v.1.testBit i <;> simp_all
  exact Nat.log_lt_of_lt_pow hne (Nat.xor_lt_two_pow u.2 v.2)

private lemma nat_log_two_eq_of_testBit {z d : ℕ} (hd : z.testBit d = true)
    (hhi : ∀ i, d < i → z.testBit i = false) : Nat.log 2 z = d := by
  have hz_ne : z ≠ 0 := fun h ↦ by subst h; simp at hd
  have hpow_le : 2 ^ d ≤ z := by
    by_contra hlt; push Not at hlt
    rw [Nat.testBit_lt_two_pow hlt] at hd; contradiction
  have hz_lt : z < 2 ^ (d + 1) := by
    by_contra hle; push Not at hle
    have hdiv : z / 2 ^ (d + 1) ≠ 0 := fun h0 ↦ by
      rw [Nat.div_eq_zero_iff_lt (by positivity)] at h0; omega
    obtain ⟨j, hj⟩ : ∃ j, (z / 2 ^ (d + 1)).testBit j = true := by
      by_contra hno; push Not at hno
      exact hdiv (Nat.eq_of_testBit_eq fun j ↦ by
        rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hno j))
    rw [Nat.testBit_div_two_pow] at hj
    have := hhi (j + (d + 1)) (by omega); simp_all
  exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hz_ne hz_lt))
    (Nat.le_log_of_pow_le (by norm_num) hpow_le)

private lemma testBit_stepDelta_of_lt {m : ℕ} {u v : Fin (2 ^ m)} (huv : u < v) :
    u.1.testBit (stepDelta u v) = false ∧ v.1.testBit (stepDelta u v) = true ∧
    ∀ i, stepDelta u v < i → u.1.testBit i = v.1.testBit i := by
  let d := Nat.log 2 (u.1 ^^^ v.1)
  rw [stepDelta_def]
  have hne : u.1 ^^^ v.1 ≠ 0 := fun h ↦ huv.ne <| Fin.ext <| Nat.eq_of_testBit_eq fun i ↦ by
    have hb := congrArg (fun n ↦ n.testBit i) h
    rw [Nat.testBit_xor, Nat.zero_testBit] at hb
    cases hu : u.1.testBit i <;> cases hv : v.1.testBit i <;> simp_all
  have hd_ge : 2 ^ d ≤ u.1 ^^^ v.1 := Nat.pow_log_le_self 2 hne
  have hd_lt : u.1 ^^^ v.1 < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hdiv1 : (u.1 ^^^ v.1) / 2 ^ d = 1 := by
    rw [Nat.pow_succ] at hd_lt
    have h1 : 1 ≤ (u.1 ^^^ v.1) / 2 ^ d :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hd_ge)
    have h2 : (u.1 ^^^ v.1) / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith)
    omega
  have hxor_d : (u.1 ^^^ v.1).testBit d = true := by
    have h0 := Nat.testBit_div_two_pow (n := d) (u.1 ^^^ v.1) 0
    rw [Nat.zero_add, hdiv1, Nat.testBit_one_zero] at h0; exact h0.symm
  have hdiff_d : u.1.testBit d ≠ v.1.testBit d := by
    rw [Nat.testBit_xor] at hxor_d
    cases hu : u.1.testBit d <;> cases hv : v.1.testBit d <;> simp_all
  have hhi : ∀ i, d < i → u.1.testBit i = v.1.testBit i := fun i hi ↦ by
    have hbit := Nat.testBit_lt_two_pow (lt_of_lt_of_le hd_lt (Nat.pow_le_pow_right (by omega) hi))
    rw [Nat.testBit_xor] at hbit
    cases hu : u.1.testBit i <;> cases hv : v.1.testBit i <;> simp_all
  have hdiv_succ : u.1 / 2 ^ (d + 1) = v.1 / 2 ^ (d + 1) :=
    Nat.eq_of_testBit_eq fun j ↦ by
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      exact hhi (j + (d + 1)) (by omega)
  have hdiv_le : u.1 / 2 ^ d ≤ v.1 / 2 ^ d := Nat.div_le_div_right huv.le
  have hhalf_eq : (u.1 / 2 ^ d) / 2 = (v.1 / 2 ^ d) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ, hdiv_succ]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at hdiff_d
  have hmod_ne : u.1 / 2 ^ d % 2 ≠ v.1 / 2 ^ d % 2 := fun heq ↦ hdiff_d (by simp [heq])
  have hu_mod : u.1 / 2 ^ d % 2 = 0 := by omega
  have hv_mod : v.1 / 2 ^ d % 2 = 1 := by omega
  refine ⟨?_, ?_, hhi⟩
  · rw [Nat.testBit_eq_decide_div_mod_eq, hu_mod]; decide
  · rw [Nat.testBit_eq_decide_div_mod_eq, hv_mod]; decide

/-- **Property I** of `stepDelta`: for every triple `u < v < w`, `stepDelta u v ≠ stepDelta v w`. -/
theorem stepDelta_ne_of_lt {m : ℕ} {u v w : Fin (2 ^ m)} (huv : u < v) (hvw : v < w) :
    stepDelta u v ≠ stepDelta v w := fun heq ↦ by
  have hv1 := (testBit_stepDelta_of_lt huv).2.1
  have hv2 := (testBit_stepDelta_of_lt hvw).1
  rw [heq, hv2] at hv1; contradiction

/-- **Property II** of `stepDelta` for three vertices `u < v < w`. -/
theorem stepDelta_eq_max_of_lt {m : ℕ} {u v w : Fin (2 ^ m)} (huv : u < v) (hvw : v < w) :
    stepDelta u w = max (stepDelta u v) (stepDelta v w) := by
  obtain ⟨hu1, hv1, hhi1⟩ := testBit_stepDelta_of_lt huv
  obtain ⟨hv2, hw2, hhi2⟩ := testBit_stepDelta_of_lt hvw
  have hne := stepDelta_ne_of_lt huv hvw
  rw [stepDelta_def]
  rcases lt_or_gt_of_ne hne with h12 | h21
  · rw [max_eq_right h12.le]
    exact nat_log_two_eq_of_testBit (by rw [Nat.testBit_xor, hhi1 _ h12, hv2, hw2]; rfl)
      fun i hi ↦ by rw [Nat.testBit_xor, hhi1 i (h12.trans hi), hhi2 i hi]; simp
  · rw [max_eq_left h21.le]
    exact nat_log_two_eq_of_testBit (by rw [Nat.testBit_xor, ← hhi2 _ h21, hu1, hv1]; rfl)
      fun i hi ↦ by rw [Nat.testBit_xor, hhi1 i hi, hhi2 i (h21.trans hi)]; simp

/-- **Property II** (`Fin n` interval supremum): for strictly increasing `v : Fin n → Fin (2 ^ m)`
and `a < b < n`, `stepDelta (v a) (v b)` is the supremum of consecutive deltas on `[a, b)`. -/
theorem stepDelta_fin_eq_sup {m n : ℕ} (v : Fin n → Fin (2 ^ m)) (hv : StrictMono v)
    {a b : ℕ} (hab : a < b) (hb : b < n) :
    stepDelta (v ⟨a, by omega⟩) (v ⟨b, hb⟩) =
      ((Finset.univ : Finset (Fin (n - 1))).filter fun j ↦ a ≤ j.1 ∧ j.1 < b).sup
        fun j ↦ stepDelta (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k + 1 := ⟨b - a - 1, by omega⟩
  induction k generalizing a with
  | zero =>
    have hflt : ((Finset.univ : Finset (Fin (n - 1))).filter
        fun j ↦ a ≤ j.1 ∧ j.1 < a + 0 + 1) = {⟨a, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hflt, Finset.sup_singleton]
  | succ k ih =>
    have hlt1 : v ⟨a, by omega⟩ < v ⟨a + k + 1, by omega⟩ := hv (Fin.mk_lt_mk.mpr (by omega))
    have hlt2 : v ⟨a + k + 1, by omega⟩ < v ⟨a + (k + 1) + 1, hb⟩ :=
      hv (Fin.mk_lt_mk.mpr (by omega))
    have hflt : ((Finset.univ : Finset (Fin (n - 1))).filter
        fun j ↦ a ≤ j.1 ∧ j.1 < a + (k + 1) + 1) =
        insert ⟨a + k + 1, by omega⟩ ((Finset.univ : Finset (Fin (n - 1))).filter
          fun j ↦ a ≤ j.1 ∧ j.1 < a + k + 1) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff]; omega
    rw [stepDelta_eq_max_of_lt hlt1 hlt2, ih (by omega) (by omega), hflt, Finset.sup_insert,
      sup_comm]; rfl

/-- **Property II** (`r`-vertex chain form): for `v₁ < ... < v_r`,
`δ(v₁, v_r) = max_{1 ≤ j ≤ r - 1} δ(v_j, v_{j+1})`. -/
theorem stepDelta_chain_eq_sup {m r : ℕ} (hr : 2 ≤ r) (v : Fin r → Fin (2 ^ m))
    (hv : StrictMono v) :
    stepDelta (v ⟨0, by omega⟩) (v ⟨r - 1, by omega⟩) =
      (Finset.univ : Finset (Fin (r - 1))).sup
        fun j ↦ stepDelta (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) := by
  rw [stepDelta_fin_eq_sup v hv (by omega) (by omega)]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨Nat.zero_le _, j.2⟩

private lemma orderEmb_triple_eq {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a < b) (hbc : b < c) (h3 : ({a, b, c} : Finset α).card = 3) :
    let q := ({a, b, c} : Finset α).orderEmbOfFin h3
    q 0 = a ∧ q 1 = b ∧ q 2 = c := by
  intro q
  have hq0 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset α) h3 0
  have hq1 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset α) h3 1
  have hq2 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset α) h3 2
  have h01 : q 0 < q 1 := q.strictMono (by decide)
  have h12 : q 1 < q 2 := q.strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq0 hq1 hq2
  rcases hq0 with h0 | h0 | h0
  · rcases hq2 with h2 | h2 | h2
    · exfalso; rw [h0] at h01; rw [h2] at h12; exact absurd (h01.trans h12) (lt_irrefl a)
    · exfalso; rcases hq1 with h1 | h1 | h1
      · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl a)
      · rw [h2, h1] at h12; exact absurd h12 (lt_irrefl b)
      · rw [h2, h1] at h12; exact absurd h12 hbc.asymm
    · refine ⟨h0, ?_, h2⟩
      rcases hq1 with h1 | h1 | h1
      · exfalso; rw [h0, h1] at h01; exact absurd h01 (lt_irrefl a)
      · exact h1
      · exfalso; rw [h2, h1] at h12; exact absurd h12 (lt_irrefl c)
  · exfalso; rcases hq1 with h1 | h1 | h1
    · rw [h0, h1] at h01; exact absurd h01 hab.asymm
    · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl b)
    · rcases hq2 with h2 | h2 | h2
      · rw [h1, h2] at h12; exact absurd h12 (hab.trans hbc).asymm
      · rw [h1, h2] at h12; exact absurd h12 hbc.asymm
      · rw [h1, h2] at h12; exact absurd h12 (lt_irrefl c)
  · exfalso; rcases hq1 with h1 | h1 | h1
    · rw [h0, h1] at h01; exact absurd h01 (hab.trans hbc).asymm
    · rw [h0, h1] at h01; exact absurd h01 hbc.asymm
    · rw [h0, h1] at h01; exact absurd h01 (lt_irrefl c)

/-- Characterization of red (`false`) triples `{v₁, v₂, v₃}` (`v₁ < v₂ < v₃`) under
`steppingUpColoring G`. -/
theorem steppingUpColoring_triple_eq_false_iff {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] {v₁ v₂ v₃ : Fin (2 ^ m)} (h₁₂ : v₁ < v₂) (h₂₃ : v₂ < v₃) :
    steppingUpColoring G {v₁, v₂, v₃} = false ↔
      stepDelta v₂ v₃ < stepDelta v₁ v₂ ∧
        G.Adj ⟨stepDelta v₁ v₂, stepDelta_lt h₁₂.ne⟩ ⟨stepDelta v₂ v₃, stepDelta_lt h₂₃.ne⟩ := by
  have hcard : ({v₁, v₂, v₃} : Finset (Fin (2 ^ m))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h₂₃.ne]
    simp [h₁₂.ne, (h₁₂.trans h₂₃).ne]
  rw [steppingUpColoring_def]
  split_ifs
  obtain ⟨hq0, hq1, hq2⟩ := orderEmb_triple_eq h₁₂ h₂₃ hcard
  dsimp only; rw [hq0, hq1, hq2]
  have hd1 := stepDelta_lt h₁₂.ne; have hd2 := stepDelta_lt h₂₃.ne
  split_ifs with hcond
  · simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨fun hadj ↦ ⟨hcond.1, hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
  · simp only [false_iff, not_and]
    intro hlt; exfalso; exact hcond ⟨hlt, hd1, hd2⟩

/-- Any triple `v₁ < v₂ < v₃` with `stepDelta v₁ v₂ < stepDelta v₂ v₃` is blue (`true`) under
`steppingUpColoring G`. -/
theorem steppingUpColoring_triple_eq_true_of_lt {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] {v₁ v₂ v₃ : Fin (2 ^ m)} (h₁₂ : v₁ < v₂) (h₂₃ : v₂ < v₃)
    (hinc : stepDelta v₁ v₂ < stepDelta v₂ v₃) :
    steppingUpColoring G {v₁, v₂, v₃} = true := by
  cases h : steppingUpColoring G {v₁, v₂, v₃}
  · exfalso; exact absurd hinc ((steppingUpColoring_triple_eq_false_iff G h₁₂ h₂₃).mp h).1.asymm
  · rfl

/-! ### 2. Claim 3 -/

/-- `A : Finset (Fin (2 ^ m))` contains a `δ`-increasing sequence of order `s`: vertices
`v₀ < v₁ < ⋯ < v_{s-1}` in `A` with `δ(v₀, v₁) < δ(v₁, v₂) < ⋯ < δ(v_{s-2}, v_{s-1})`. -/
def HasDeltaIncreasing {m : ℕ} (A : Finset (Fin (2 ^ m))) (s : ℕ) : Prop :=
  ∃ v : Fin s → Fin (2 ^ m), (∀ i, v i ∈ A) ∧ StrictMono v ∧
    StrictMono (fun i : Fin (s - 1) ↦ stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩))

/-- Definitional characterization of `HasDeltaIncreasing`. -/
lemma hasDeltaIncreasing_iff {m : ℕ} {A : Finset (Fin (2 ^ m))} {s : ℕ} :
    HasDeltaIncreasing A s ↔
      ∃ v : Fin s → Fin (2 ^ m), (∀ i, v i ∈ A) ∧ StrictMono v ∧
        StrictMono (fun i : Fin (s - 1) ↦
          stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)) := by
  rfl

/-- `A : Finset (Fin (2 ^ m))` contains a `δ`-decreasing sequence of order `t`: vertices
`v₀ < v₁ < ⋯ < v_{t-1}` in `A` with `δ(v₀, v₁) > δ(v₁, v₂) > ⋯ > δ(v_{t-2}, v_{t-1})`. -/
def HasDeltaDecreasing {m : ℕ} (A : Finset (Fin (2 ^ m))) (t : ℕ) : Prop :=
  ∃ v : Fin t → Fin (2 ^ m), (∀ i, v i ∈ A) ∧ StrictMono v ∧
    StrictAnti (fun i : Fin (t - 1) ↦ stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩))

/-- Definitional characterization of `HasDeltaDecreasing`. -/
lemma hasDeltaDecreasing_iff {m : ℕ} {A : Finset (Fin (2 ^ m))} {t : ℕ} :
    HasDeltaDecreasing A t ↔
      ∃ v : Fin t → Fin (2 ^ m), (∀ i, v i ∈ A) ∧ StrictMono v ∧
        StrictAnti (fun i : Fin (t - 1) ↦
          stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)) := by
  rfl

private lemma stepDelta_le_max_consec {m n : ℕ} (v : Fin n → Fin (2 ^ m)) (hv : StrictMono v)
    {j₀ : Fin (n - 1)}
    (hj₀ : ∀ i : Fin (n - 1),
      stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) ≤
        stepDelta (v ⟨j₀.1, by omega⟩) (v ⟨j₀.1 + 1, by omega⟩))
    {a b : Fin n} (hab : a < b) :
    stepDelta (v a) (v b) ≤ stepDelta (v ⟨j₀.1, by omega⟩) (v ⟨j₀.1 + 1, by omega⟩) := by
  rw [show v a = v ⟨a.1, a.2⟩ from rfl, show v b = v ⟨b.1, b.2⟩ from rfl,
    stepDelta_fin_eq_sup v hv hab b.2, Finset.sup_le_iff]
  exact fun l _ ↦ hj₀ l

private lemma stepDelta_eq_max_consec_of_cross {m n : ℕ} (v : Fin n → Fin (2 ^ m))
    (hv : StrictMono v) {j₀ : Fin (n - 1)}
    (hj₀ : ∀ i : Fin (n - 1),
      stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) ≤
        stepDelta (v ⟨j₀.1, by omega⟩) (v ⟨j₀.1 + 1, by omega⟩))
    {a b : Fin n} (ha : a.1 ≤ j₀.1) (hb : j₀.1 + 1 ≤ b.1) :
    stepDelta (v a) (v b) = stepDelta (v ⟨j₀.1, by omega⟩) (v ⟨j₀.1 + 1, by omega⟩) := by
  apply le_antisymm (stepDelta_le_max_consec v hv hj₀ (Fin.mk_lt_mk.mpr (by omega)))
  rw [show v a = v ⟨a.1, a.2⟩ from rfl, show v b = v ⟨b.1, b.2⟩ from rfl,
    stepDelta_fin_eq_sup v hv (by omega) b.2]
  exact Finset.le_sup (f := fun j : Fin (n - 1) ↦
    stepDelta (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ha, by omega⟩)

private lemma strictMono_fin_of_consec {n : ℕ} {f : Fin n → ℕ}
    (hf : ∀ (i : ℕ) (hi : i + 1 < n), f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) : StrictMono f := by
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + d + 1 := ⟨b.1 - a.1 - 1, by omega⟩
  have hstep : ∀ (m : ℕ) (hm : a.1 + m + 1 < n), f a < f ⟨a.1 + m + 1, hm⟩ := by
    intro m hm
    induction m with
    | zero => exact hf a.1 hm
    | succ m ih => exact lt_trans (ih (by omega)) (hf (a.1 + m + 1) hm)
  have hb_eq : (⟨a.1 + d + 1, by omega⟩ : Fin n) = b := Fin.ext hd.symm
  exact hb_eq ▸ hstep d (by omega)

private lemma strictAnti_fin_of_consec {n : ℕ} {f : Fin n → ℕ}
    (hf : ∀ (i : ℕ) (hi : i + 1 < n), f ⟨i + 1, hi⟩ < f ⟨i, by omega⟩) : StrictAnti f := by
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + d + 1 := ⟨b.1 - a.1 - 1, by omega⟩
  have hstep : ∀ (m : ℕ) (hm : a.1 + m + 1 < n), f ⟨a.1 + m + 1, hm⟩ < f a := by
    intro m hm
    induction m with
    | zero => exact hf a.1 hm
    | succ m ih => exact lt_trans (hf (a.1 + m + 1) hm) (ih (by omega))
  have hb_eq : (⟨a.1 + d + 1, by omega⟩ : Fin n) = b := Fin.ext hd.symm
  exact hb_eq ▸ hstep d (by omega)

private lemma card_le_choose_aux :
    ∀ k s t : ℕ, s + t = k → 3 ≤ s → 3 ≤ t →
      ∀ {m : ℕ} {A : Finset (Fin (2 ^ m))},
        ¬ HasDeltaIncreasing A s → ¬ HasDeltaDecreasing A t →
        #A ≤ (s + t - 4).choose (t - 2) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s t hsum hs ht m A hinc hdec
    by_cases hA_le : #A ≤ 1
    · have h1 : t - 1 ≤ (s + t - 4).choose (t - 2) := by
        have hle := Nat.choose_le_choose (t - 2) (by omega : t - 1 ≤ s + t - 4)
        have hsym : (t - 1).choose (t - 2) = t - 1 := by
          rw [← Nat.choose_symm (by omega : t - 2 ≤ t - 1),
            show t - 1 - (t - 2) = 1 by omega, Nat.choose_one_right]
        omega
      omega
    have hA2 : 2 ≤ #A := by omega
    let v : Fin (#A) → Fin (2 ^ m) := A.orderEmbOfFin rfl
    have hv_mem : ∀ i, v i ∈ A := fun i ↦ Finset.orderEmbOfFin_mem A rfl i
    have hv_mono : StrictMono v := (A.orderEmbOfFin rfl).strictMono
    have hv_surj : ∀ x ∈ A, ∃ i : Fin (#A), v i = x := fun x hx ↦
      (Finset.range_orderEmbOfFin A rfl ▸ hx : x ∈ Set.range (A.orderEmbOfFin rfl))
    rcases eq_or_lt_of_le hs with rfl | hs4
    · have hanti : StrictAnti (fun i : Fin (#A - 1) ↦
          stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)) :=
        strictAnti_fin_of_consec fun i hi ↦ by
          have h0 : (⟨i, by omega⟩ : Fin #A) < ⟨i + 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
          have h1 : (⟨i + 1, by omega⟩ : Fin #A) < ⟨i + 2, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
          rcases lt_or_gt_of_ne (stepDelta_ne_of_lt (hv_mono h0) (hv_mono h1)) with hlt | hgt
          · exfalso; apply hinc
            let u : Fin 3 → Fin (2 ^ m) := fun j ↦ v ⟨i + j.1, by omega⟩
            refine ⟨u, fun j ↦ hv_mem _, fun a b hab ↦ hv_mono (Fin.mk_lt_mk.mpr (by omega)), ?_⟩
            rw [Fin.strictMono_iff_lt_succ]; intro j; fin_cases j; simpa [u] using hlt
          · exact hgt
      have hlt_t : #A < t := by
        by_contra hle; push Not at hle
        exact hdec ⟨fun i ↦ v (Fin.castLE hle i), fun i ↦ hv_mem _,
          fun a b hab ↦ hv_mono hab,
          fun a b hab ↦ hanti (Fin.mk_lt_mk.mpr hab :
            Fin.castLE (by omega : t - 1 ≤ #A - 1) a < Fin.castLE (by omega) b)⟩
      have hsym : (3 + t - 4).choose (t - 2) = t - 1 := by
        rw [show 3 + t - 4 = t - 1 by omega, ← Nat.choose_symm (by omega : t - 2 ≤ t - 1),
          show t - 1 - (t - 2) = 1 by omega, Nat.choose_one_right]
      omega
    rcases eq_or_lt_of_le ht with rfl | ht4
    · have hmono : StrictMono (fun i : Fin (#A - 1) ↦
          stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)) :=
        strictMono_fin_of_consec fun i hi ↦ by
          have h0 : (⟨i, by omega⟩ : Fin #A) < ⟨i + 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
          have h1 : (⟨i + 1, by omega⟩ : Fin #A) < ⟨i + 2, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
          rcases lt_or_gt_of_ne (stepDelta_ne_of_lt (hv_mono h0) (hv_mono h1)) with hlt | hgt
          · exact hlt
          · exfalso; apply hdec
            let u : Fin 3 → Fin (2 ^ m) := fun j ↦ v ⟨i + j.1, by omega⟩
            refine ⟨u, fun j ↦ hv_mem _, fun a b hab ↦ hv_mono (Fin.mk_lt_mk.mpr (by omega)), ?_⟩
            rw [Fin.strictAnti_iff_succ_lt]; intro j; fin_cases j; simpa [u] using hgt
      have hlt_s : #A < s := by
        by_contra hle; push Not at hle
        exact hinc ⟨fun i ↦ v (Fin.castLE hle i), fun i ↦ hv_mem _,
          fun a b hab ↦ hv_mono hab,
          fun a b hab ↦ hmono (Fin.mk_lt_mk.mpr hab :
            Fin.castLE (by omega : s - 1 ≤ #A - 1) a < Fin.castLE (by omega) b)⟩
      have hsym : (s + 3 - 4).choose (3 - 2) = s - 1 := by
        rw [show s + 3 - 4 = s - 1 by omega, show 3 - 2 = 1 by omega, Nat.choose_one_right]
      omega
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 4 := ⟨s - 4, by omega⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 4 := ⟨t - 4, by omega⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (#A - 1)))
      (fun i ↦ stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hj₀' : ∀ i : Fin (#A - 1),
        stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) ≤
          stepDelta (v ⟨j₀.1, by omega⟩) (v ⟨j₀.1 + 1, by omega⟩) :=
      fun i ↦ hj₀ i (Finset.mem_univ i)
    let w₀ := v ⟨j₀.1, by omega⟩
    let w₁ := v ⟨j₀.1 + 1, by omega⟩
    have hw01 : w₀ < w₁ := hv_mono (Fin.mk_lt_mk.mpr (by omega))
    let A₁ := A.filter (· ≤ w₀)
    let A₂ := A.filter (w₀ < ·)
    have hcardA : #A = #A₁ + #A₂ := by
      rw [← Finset.card_filter_add_card_filter_not (s := A) (p := (· ≤ w₀))]
      congr 2; ext x; simp [A₂, not_le]
    have hinc1 : ¬ HasDeltaIncreasing A₁ (s' + 3) := by
      rintro ⟨u, hu_mem, hu_mono, hu_dmono⟩
      apply hinc
      let u' : Fin (s' + 4) → Fin (2 ^ m) :=
        fun i ↦ if hi : i.1 < s' + 3 then u ⟨i.1, hi⟩ else w₁
      refine ⟨u', fun i ↦ ?_, fun a b hab ↦ ?_, Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_⟩
      · dsimp [u']; split_ifs with hi
        · exact (Finset.mem_filter.mp (hu_mem _)).1
        · exact hv_mem ⟨j₀.1 + 1, by omega⟩
      · dsimp [u']; split_ifs with ha hb hb
        · exact hu_mono hab
        · exact lt_of_le_of_lt (Finset.mem_filter.mp (hu_mem _)).2 hw01
        · omega
        · omega
      · by_cases hi : i.1 + 1 < s' + 2
        · simpa [u', show i.1 < s' + 3 by omega, show i.1 + 1 < s' + 3 by omega,
            show i.1 + 2 < s' + 3 by omega] using hu_dmono
            (Fin.mk_lt_mk.mpr (by omega : i.1 < i.1 + 1) :
              (⟨i.1, by omega⟩ : Fin (s' + 3 - 1)) < ⟨i.1 + 1, by omega⟩)
        · have hi_eq : i.1 = s' + 1 := by omega
          have hl1 : u' ⟨i.castSucc.1, by omega⟩ = u ⟨s' + 1, by omega⟩ := by simp [u', hi_eq]
          have hl2 : u' ⟨i.castSucc.1 + 1, by omega⟩ = u ⟨s' + 2, by omega⟩ := by simp [u', hi_eq]
          have hl2' : u' ⟨i.succ.1, by omega⟩ = u ⟨s' + 2, by omega⟩ := by simp [u', hi_eq]
          have hl3 : u' ⟨i.succ.1 + 1, by omega⟩ = w₁ := by simp [u', hi_eq]
          rw [hl1, hl2, hl2', hl3]
          have hm1 := Finset.mem_filter.mp (hu_mem ⟨s' + 1, by omega⟩)
          have hm2 := Finset.mem_filter.mp (hu_mem ⟨s' + 2, by omega⟩)
          obtain ⟨a, ha⟩ := hv_surj (u ⟨s' + 1, by omega⟩) hm1.1
          obtain ⟨b, hb⟩ := hv_surj (u ⟨s' + 2, by omega⟩) hm2.1
          have hab : a < b := hv_mono.lt_iff_lt.mp <| by
            rw [ha, hb]; exact hu_mono (Fin.mk_lt_mk.mpr (by omega))
          have hb_le : b.1 ≤ j₀.1 :=
            Fin.val_le_of_le (hv_mono.le_iff_le.mp (hb ▸ hm2.2 : v b ≤ v ⟨j₀.1, by omega⟩))
          have hle := stepDelta_le_max_consec v hv_mono hj₀' hab
          have heq := stepDelta_eq_max_consec_of_cross v hv_mono hj₀'
            (a := b) (b := ⟨j₀.1 + 1, by omega⟩) hb_le le_rfl
          have hne := stepDelta_ne_of_lt (hu_mono (Fin.mk_lt_mk.mpr (by omega) :
            (⟨s' + 1, by omega⟩ : Fin (s' + 3)) < ⟨s' + 2, by omega⟩))
            (lt_of_le_of_lt hm2.2 hw01)
          rw [← ha, ← hb, heq]
          exact lt_of_le_of_ne hle (by rw [← ha, ← hb, heq] at hne; exact hne)
    have hdec1 : ¬ HasDeltaDecreasing A₁ (t' + 4) := by
      rintro ⟨u, hu_mem, hu_mono, hu_danti⟩
      exact hdec ⟨u, fun i ↦ (Finset.mem_filter.mp (hu_mem i)).1, hu_mono, hu_danti⟩
    have hinc2 : ¬ HasDeltaIncreasing A₂ (s' + 4) := by
      rintro ⟨u, hu_mem, hu_mono, hu_dmono⟩
      exact hinc ⟨u, fun i ↦ (Finset.mem_filter.mp (hu_mem i)).1, hu_mono, hu_dmono⟩
    have hdec2 : ¬ HasDeltaDecreasing A₂ (t' + 3) := by
      rintro ⟨u, hu_mem, hu_mono, hu_danti⟩
      apply hdec
      let u' : Fin (t' + 4) → Fin (2 ^ m) :=
        fun i ↦ if hi : i.1 = 0 then w₀ else u ⟨i.1 - 1, by omega⟩
      refine ⟨u', fun i ↦ ?_, fun a b hab ↦ ?_, Fin.strictAnti_iff_succ_lt.mpr fun i ↦ ?_⟩
      · dsimp [u']; split_ifs with hi
        · exact hv_mem ⟨j₀.1, by omega⟩
        · exact (Finset.mem_filter.mp (hu_mem _)).1
      · dsimp [u']; split_ifs with ha hb hb
        · omega
        · exact (Finset.mem_filter.mp (hu_mem _)).2
        · omega
        · exact hu_mono (Fin.mk_lt_mk.mpr (by omega))
      · by_cases hi : i.1 = 0
        · have hl0 : u' ⟨i.castSucc.1, by omega⟩ = w₀ := by simp [u', hi]
          have hl1 : u' ⟨i.castSucc.1 + 1, by omega⟩ = u ⟨0, by omega⟩ := by simp [u', hi]
          have hl1' : u' ⟨i.succ.1, by omega⟩ = u ⟨0, by omega⟩ := by simp [u', hi]
          have hl2 : u' ⟨i.succ.1 + 1, by omega⟩ = u ⟨1, by omega⟩ := by simp [u', hi]
          rw [hl0, hl1, hl1', hl2]
          have hm0 := Finset.mem_filter.mp (hu_mem ⟨0, by omega⟩)
          have hm1 := Finset.mem_filter.mp (hu_mem ⟨1, by omega⟩)
          obtain ⟨a, ha⟩ := hv_surj (u ⟨0, by omega⟩) hm0.1
          obtain ⟨b, hb⟩ := hv_surj (u ⟨1, by omega⟩) hm1.1
          have hab : a < b := hv_mono.lt_iff_lt.mp <| by
            rw [ha, hb]; exact hu_mono (Fin.mk_lt_mk.mpr (by omega))
          have ha_ge : j₀.1 + 1 ≤ a.1 := by
            have ha_lt : (⟨j₀.1, by omega⟩ : Fin #A) < a :=
              hv_mono.lt_iff_lt.mp (by rw [ha]; exact hm0.2)
            exact Fin.lt_def.mp ha_lt
          have hle := stepDelta_le_max_consec v hv_mono hj₀' hab
          have heq := stepDelta_eq_max_consec_of_cross v hv_mono hj₀'
            (a := ⟨j₀.1, by omega⟩) (b := a) le_rfl ha_ge
          have hne := stepDelta_ne_of_lt hm0.2 (hu_mono (Fin.mk_lt_mk.mpr (by omega) :
            (⟨0, by omega⟩ : Fin (t' + 3)) < ⟨1, by omega⟩))
          rw [← ha, ← hb, heq]
          exact lt_of_le_of_ne hle (by rw [← ha, ← hb, heq] at hne; exact hne.symm)
        · simpa [u', hi, show i.1 + 1 ≠ 0 by omega, show i.1 + 2 ≠ 0 by omega,
            show i.1 - 1 + 1 = i.1 by omega] using hu_danti
            (Fin.mk_lt_mk.mpr (by omega : i.1 - 1 < i.1) :
              (⟨i.1 - 1, by omega⟩ : Fin (t' + 3 - 1)) < ⟨i.1, by omega⟩)
    have h1 := ih (s' + 3 + (t' + 4)) (by omega) (s' + 3) (t' + 4) rfl (by omega) (by omega)
      hinc1 hdec1
    have h2 := ih (s' + 4 + (t' + 3)) (by omega) (s' + 4) (t' + 3) rfl (by omega) (by omega)
      hinc2 hdec2
    have hrec : (s' + 4 + (t' + 4) - 4).choose (t' + 4 - 2) =
        (s' + 3 + (t' + 4) - 4).choose (t' + 4 - 2) +
          (s' + 4 + (t' + 3) - 4).choose (t' + 3 - 2) := by
      rw [show s' + 4 + (t' + 4) - 4 = (s' + t' + 3) + 1 by omega,
        show t' + 4 - 2 = (t' + 1) + 1 by omega,
        show s' + 3 + (t' + 4) - 4 = s' + t' + 3 by omega,
        show s' + 4 + (t' + 3) - 4 = s' + t' + 3 by omega,
        show t' + 3 - 2 = t' + 1 by omega, Nat.choose_succ_succ, add_comm]
    omega

/-- **Claim 3**: if `A : Finset (Fin (2 ^ m))` contains neither a `δ`-increasing
set of order `s ≥ 3` nor a `δ`-decreasing set of order `t ≥ 3`, then
`#A ≤ (s + t - 4).choose (t - 2)`. -/
theorem card_le_choose_of_no_delta_inc_dec {m s t : ℕ} (hs : 3 ≤ s) (ht : 3 ≤ t)
    {A : Finset (Fin (2 ^ m))}
    (hinc : ¬ HasDeltaIncreasing A s) (hdec : ¬ HasDeltaDecreasing A t) :
    #A ≤ (s + t - 4).choose (t - 2) :=
  card_le_choose_aux (s + t) s t rfl hs ht hinc hdec

/-! ### 3. Lemma 3.3 -/

/-- Sharpness witness at `n = 2`, `G = ⊤`: for `n = 2` (outside the standing regime `n > 2 ^ k ≥ 8`
of Section 3), `{0, 1, 2, 4, ..., 2^{m-1}}` forms a blue clique of size
`m + 1 = (m + 2 - 1).choose (2 - 1)`, showing `3 ≤ n` is sharp for the strict inequality
`#A < (m + n - 1).choose (n - 1)` in Lemma 3.3. -/
theorem exists_blue_clique_steppingUpColoring_top (m : ℕ) (hm : 1 ≤ m) :
    (Kn3 ((m + 2 - 1).choose (2 - 1))).Embeds
      ((Kn3 (2 ^ m)).colorClass (steppingUpColoring (⊤ : SimpleGraph (Fin m))) true) := by
  have hN : (m + 2 - 1).choose (2 - 1) = m + 1 := by
    rw [show 2 - 1 = 1 by rfl, Nat.choose_one_right]; omega
  let f : Fin ((m + 2 - 1).choose (2 - 1)) → Fin (2 ^ m) := fun i ↦
    if hi : i.1 = 0 then ⟨0, Nat.pow_pos (by omega)⟩
    else ⟨2 ^ (i.1 - 1), Nat.pow_lt_pow_right (by omega) (by omega)⟩
  have hf_mono : StrictMono f := fun a b hab ↦ by
    rw [Fin.lt_def] at hab ⊢; dsimp [f]
    split_ifs with ha hb hb <;> [omega; exact Nat.pow_pos (by omega); omega;
      exact Nat.pow_lt_pow_right (by omega) (by omega)]
  have hf_delta : ∀ a b : Fin ((m + 2 - 1).choose (2 - 1)),
      a < b → stepDelta (f a) (f b) = b.1 - 1 := fun a b hab ↦ by
    rw [Fin.lt_def] at hab; have hb0 : b.1 ≠ 0 := by omega
    rw [stepDelta_def]
    by_cases ha0 : a.1 = 0
    · simp only [f, ha0, ↓reduceDIte, hb0, Nat.zero_xor]; exact Nat.log_pow (by norm_num) (b.1 - 1)
    · simp only [f, ha0, ↓reduceDIte, hb0]
      refine nat_log_two_eq_of_testBit ?_ ?_
      · rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
        simp [show a.1 - 1 ≠ b.1 - 1 by omega]
      · intro i hi
        rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
        simp [show a.1 - 1 ≠ i by omega, show b.1 - 1 ≠ i by omega]
  refine (isEmbed_iff.mpr ⟨hf_mono.injective, isHom_iff.mpr fun e he ↦ ?_⟩).embeds
  have he3 : #e = 3 := (Kn3 _).edge_card e he
  let p := e.orderEmbOfFin he3
  have hp01 : p 0 < p 1 := p.strictMono (by decide)
  have hp12 : p 1 < p 2 := p.strictMono (by decide)
  have he_eq : e = {p 0, p 1, p 2} := by
    have him : ({p 0, p 1, p 2} : Finset _) ⊆ e := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem e he3 _
    have hcard : ({p 0, p 1, p 2} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hp12.ne]
      simp [hp01.ne, (hp01.trans hp12).ne]
    exact (Finset.eq_of_subset_of_card_le him (by rw [he3, hcard])).symm
  have himg_eq : e.image f = {f (p 0), f (p 1), f (p 2)} := by
    rw [he_eq]; simp [Finset.image_insert, Finset.image_singleton]
  rw [mem_edges_colorClass_iff, mem_edges_complete]
  refine ⟨by rw [Finset.card_image_of_injective _ hf_mono.injective, he3], ?_⟩
  rw [himg_eq]
  refine steppingUpColoring_triple_eq_true_of_lt ⊤ (hf_mono hp01) (hf_mono hp12) ?_
  rw [hf_delta (p 0) (p 1) hp01, hf_delta (p 1) (p 2) hp12]
  have h1 : 1 ≤ (p 1).1 := by rw [Fin.lt_def] at hp01; omega
  rw [Fin.lt_def] at hp12; omega

private lemma no_delta_decreasing_of_blue_clique {m n : ℕ}
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hG : ∀ I : Finset (Fin m), G.IsIndepSet (I : Set (Fin m)) → #I < n)
    {A : Finset (Fin (2 ^ m))}
    (hA : ∀ e ⊆ A, #e = 3 → steppingUpColoring G e = true) :
    ¬ HasDeltaDecreasing A (n + 1) := by
  rintro ⟨v, hv_mem, hv_mono, hv_danti⟩
  let d : Fin n → Fin m := fun i ↦
    ⟨stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩),
      stepDelta_lt (hv_mono (Fin.mk_lt_mk.mpr (by omega : i.1 < i.1 + 1))).ne⟩
  have hd_inj : Function.Injective d := fun a b hab ↦
    Fin.ext (Fin.ext_iff.mp (hv_danti.injective (Fin.ext_iff.mp hab)))
  let I : Finset (Fin m) := Finset.univ.image d
  have hIcard : #I = n := by
    rw [Finset.card_image_of_injective _ hd_inj, Finset.card_univ, Fintype.card_fin]
  have hIindep : G.IsIndepSet (I : Set (Fin m)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩
    suffices hpair : ∀ {a b : Fin n}, a < b → ¬ G.Adj (d a) (d b) by
      rcases lt_or_gt_of_ne (fun h ↦ hxy (congrArg d h)) with hlt | hgt
      · exact hpair hlt
      · exact fun hadj ↦ hpair hgt hadj.symm
    intro a b hab hadj
    have hva : v ⟨a.1, by omega⟩ < v ⟨b.1, by omega⟩ := hv_mono (Fin.mk_lt_mk.mpr hab)
    have hvb : v ⟨b.1, by omega⟩ < v ⟨b.1 + 1, by omega⟩ := hv_mono (Fin.mk_lt_mk.mpr (by omega))
    let e : Finset (Fin (2 ^ m)) := {v ⟨a.1, by omega⟩, v ⟨b.1, by omega⟩, v ⟨b.1 + 1, by omega⟩}
    have he_sub : e ⊆ A := fun z hz ↦ by
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact hv_mem _
    have he_card : #e = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hvb.ne]
      simp [hva.ne, (hva.trans hvb).ne]
    have hblue := hA e he_sub he_card
    have hsup : stepDelta (v ⟨a.1, by omega⟩) (v ⟨b.1, by omega⟩) =
        stepDelta (v ⟨a.1, by omega⟩) (v ⟨a.1 + 1, by omega⟩) := by
      rw [stepDelta_fin_eq_sup v hv_mono hab (by omega)]
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro l hl
        rcases eq_or_lt_of_le (Finset.mem_filter.mp hl).2.1 with hEq | hal
        · rw [Fin.ext hEq]
        · exact (hv_danti (Fin.mk_lt_mk.mpr hal : a < l)).le
      · exact Finset.le_sup (f := fun l : Fin n ↦
          stepDelta (v ⟨l.1, by omega⟩) (v ⟨l.1 + 1, by omega⟩))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl, hab⟩)
    have hd_lt : stepDelta (v ⟨b.1, by omega⟩) (v ⟨b.1 + 1, by omega⟩) <
        stepDelta (v ⟨a.1, by omega⟩) (v ⟨b.1, by omega⟩) := by
      rw [hsup]; exact hv_danti hab
    have hadj' : G.Adj ⟨stepDelta (v ⟨a.1, by omega⟩) (v ⟨b.1, by omega⟩), stepDelta_lt hva.ne⟩
        ⟨stepDelta (v ⟨b.1, by omega⟩) (v ⟨b.1 + 1, by omega⟩), stepDelta_lt hvb.ne⟩ := by
      convert hadj using 2
    have hfalse := (steppingUpColoring_triple_eq_false_iff G hva hvb).mpr ⟨hd_lt, hadj'⟩
    rw [hfalse] at hblue; contradiction
  have := hG I hIindep; omega

/-- Non-strict upper bound for all `n ≥ 2`: if `G` on `Fin m` (`1 ≤ m`) has no independent set of
size `n` (`2 ≤ n`), every blue clique `A` under `steppingUpColoring G` satisfies
`#A ≤ (m + n - 1).choose (n - 1)`. -/
theorem card_blue_clique_steppingUpColoring_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hG : ∀ I : Finset (Fin m), G.IsIndepSet (I : Set (Fin m)) → #I < n)
    {A : Finset (Fin (2 ^ m))}
    (hA : ∀ e ⊆ A, #e = 3 → steppingUpColoring G e = true) :
    #A ≤ (m + n - 1).choose (n - 1) := by
  have hinc : ¬ HasDeltaIncreasing A (m + 2) := by
    rintro ⟨v, _, hv_mono, hv_dmono⟩
    let d : Fin (m + 1) → Fin m := fun i ↦
      ⟨stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩),
        stepDelta_lt (hv_mono (Fin.mk_lt_mk.mpr (by omega : i.1 < i.1 + 1))).ne⟩
    have hd_inj : Function.Injective d := fun a b hab ↦
      Fin.ext (Fin.ext_iff.mp (hv_dmono.injective (Fin.ext_iff.mp hab)))
    have hcard := Fintype.card_le_of_injective d hd_inj
    simp at hcard
  have hdec : ¬ HasDeltaDecreasing A (n + 1) := no_delta_decreasing_of_blue_clique G hG hA
  simpa only [show m + 2 + (n + 1) - 4 = m + n - 1 by omega,
    show n + 1 - 2 = n - 1 by omega] using
    card_le_choose_of_no_delta_inc_dec (by omega : 3 ≤ m + 2) (by omega : 3 ≤ n + 1) hinc hdec

/-- **Lemma 3.3 (`\label{blueclique}`, `main.tex:656-658`)**: for `1 ≤ m` and `3 ≤ n` (in
particular for all `n > 2 ^ k` with `3 ≤ k`), if `G` on `Fin m` has independence number `< n`, then
every blue clique `A` under `steppingUpColoring G` satisfies `#A < (m + n - 1).choose (n - 1)`. -/
theorem card_blue_clique_steppingUpColoring_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hG : ∀ I : Finset (Fin m), G.IsIndepSet (I : Set (Fin m)) → #I < n)
    {A : Finset (Fin (2 ^ m))}
    (hA : ∀ e ⊆ A, #e = 3 → steppingUpColoring G e = true) :
    #A < (m + n - 1).choose (n - 1) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hA2 : #A ≤ 2 := (Finset.card_le_univ A).trans_eq (by simp)
    have hch : (1 + n - 1).choose (n - 1) = n := by
      rw [show 1 + n - 1 = n by omega, ← Nat.choose_symm (by omega : n - 1 ≤ n),
        show n - (n - 1) = 1 by omega, Nat.choose_one_right]
    omega
  have hm2 : 2 ≤ m := by omega
  by_cases hA2 : #A ≤ 1
  · have hch : 2 ≤ (m + n - 1).choose (n - 1) := by
      have h1 : 1 ≤ (m + n - 2).choose (n - 1) := Nat.choose_pos (by omega)
      have h2 : 1 ≤ (m + n - 2).choose (n - 2) := Nat.choose_pos (by omega)
      have hp : (m + n - 1).choose (n - 1) =
          (m + n - 2).choose (n - 2) + (m + n - 2).choose (n - 1) := by
        rw [show m + n - 1 = (m + n - 2) + 1 by omega, show n - 1 = (n - 2) + 1 by omega,
          Nat.choose_succ_succ]
      omega
    omega
  have hdec : ¬ HasDeltaDecreasing A (n + 1) := no_delta_decreasing_of_blue_clique G hG hA
  let eA := A.orderEmbOfFin rfl
  let v : Fin #A → Fin (2 ^ m) := fun i ↦ eA i
  have hv_mem : ∀ i, v i ∈ A := fun i ↦ Finset.orderEmbOfFin_mem A rfl i
  have hv_mono : StrictMono v := eA.strictMono
  have hv_surj : ∀ x ∈ A, ∃ i, v i = x := fun x hx ↦ by
    have hr : x ∈ Set.range eA := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact hr
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (#A - 1)))
    (fun i ↦ stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hj₀' : ∀ i : Fin (#A - 1),
      stepDelta (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) ≤
        stepDelta (v ⟨j₀.1, by omega⟩) (v ⟨j₀.1 + 1, by omega⟩) :=
    fun i ↦ hj₀ i (Finset.mem_univ i)
  let w₀ := v ⟨j₀.1, by omega⟩
  let w₁ := v ⟨j₀.1 + 1, by omega⟩
  have hw01 : w₀ < w₁ := hv_mono (Fin.mk_lt_mk.mpr (by omega))
  have hdmax_lt : stepDelta w₀ w₁ < m := stepDelta_lt hw01.ne
  let A₁ := A.filter (· ≤ w₀)
  let A₂ := A.filter (w₀ < ·)
  have hcardA : #A = #A₁ + #A₂ := by
    rw [← Finset.card_filter_add_card_filter_not (s := A) (p := (· ≤ w₀))]
    congr 2; ext x; simp [A₂, not_le]
  have hinc1 : ¬ HasDeltaIncreasing A₁ (m + 1) := by
    rintro ⟨u, hu_mem, hu_mono, hu_dmono⟩
    let d : Fin m → Fin (m - 1) := fun i ↦
      ⟨stepDelta (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩), by
        have hm1' := Finset.mem_filter.mp (hu_mem ⟨i.1, by omega⟩)
        have hm2' := Finset.mem_filter.mp (hu_mem ⟨i.1 + 1, by omega⟩)
        obtain ⟨a, ha⟩ := hv_surj (u ⟨i.1, by omega⟩) hm1'.1
        obtain ⟨b, hb⟩ := hv_surj (u ⟨i.1 + 1, by omega⟩) hm2'.1
        have hab : a < b := hv_mono.lt_iff_lt.mp <| by
          rw [ha, hb]; exact hu_mono (Fin.mk_lt_mk.mpr (by omega))
        have hb_le : b.1 ≤ j₀.1 :=
          Fin.val_le_of_le (hv_mono.le_iff_le.mp (hb ▸ hm2'.2 : v b ≤ w₀))
        have hle := stepDelta_le_max_consec v hv_mono hj₀' hab
        have heq := stepDelta_eq_max_consec_of_cross v hv_mono hj₀'
          (a := b) (b := ⟨j₀.1 + 1, by omega⟩) hb_le le_rfl
        have hne := stepDelta_ne_of_lt (hu_mono (Fin.mk_lt_mk.mpr (by omega) :
          (⟨i.1, by omega⟩ : Fin (m + 1)) < ⟨i.1 + 1, by omega⟩))
          (lt_of_le_of_lt hm2'.2 hw01)
        have hlt : stepDelta (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩) < stepDelta w₀ w₁ := by
          rw [← ha, ← hb]
          exact lt_of_le_of_ne hle (by rw [← heq, ha, hb]; exact hne)
        omega⟩
    have hd_inj : Function.Injective d := fun a b hab ↦
      Fin.ext (Fin.ext_iff.mp (hu_dmono.injective (Fin.ext_iff.mp hab)))
    have hcard := Fintype.card_le_of_injective d hd_inj
    simp only [Fintype.card_fin] at hcard; omega
  have hdec1 : ¬ HasDeltaDecreasing A₁ (n + 1) := by
    rintro ⟨u, hu_mem, hu_mono, hu_danti⟩
    exact hdec ⟨u, fun i ↦ (Finset.mem_filter.mp (hu_mem i)).1, hu_mono, hu_danti⟩
  have hinc2 : ¬ HasDeltaIncreasing A₂ (m + 1) := by
    rintro ⟨u, hu_mem, hu_mono, hu_dmono⟩
    let d : Fin m → Fin (m - 1) := fun i ↦
      ⟨stepDelta (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩), by
        have hm1' := Finset.mem_filter.mp (hu_mem ⟨i.1, by omega⟩)
        have hm2' := Finset.mem_filter.mp (hu_mem ⟨i.1 + 1, by omega⟩)
        obtain ⟨a, ha⟩ := hv_surj (u ⟨i.1, by omega⟩) hm1'.1
        obtain ⟨b, hb⟩ := hv_surj (u ⟨i.1 + 1, by omega⟩) hm2'.1
        have hab : a < b := hv_mono.lt_iff_lt.mp <| by
          rw [ha, hb]; exact hu_mono (Fin.mk_lt_mk.mpr (by omega))
        have ha_ge : j₀.1 + 1 ≤ a.1 :=
          Fin.lt_def.mp (hv_mono.lt_iff_lt.mp (by rw [ha]; exact hm1'.2 : w₀ < v a))
        have hle := stepDelta_le_max_consec v hv_mono hj₀' hab
        have heq := stepDelta_eq_max_consec_of_cross v hv_mono hj₀'
          (a := ⟨j₀.1, by omega⟩) (b := a) le_rfl ha_ge
        have hne := stepDelta_ne_of_lt hm1'.2 (hu_mono (Fin.mk_lt_mk.mpr (by omega) :
          (⟨i.1, by omega⟩ : Fin (m + 1)) < ⟨i.1 + 1, by omega⟩))
        have hlt : stepDelta (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩) < stepDelta w₀ w₁ := by
          rw [← ha, ← hb]
          exact lt_of_le_of_ne hle (by rw [← heq, ha, hb]; exact hne.symm)
        omega⟩
    have hd_inj : Function.Injective d := fun a b hab ↦
      Fin.ext (Fin.ext_iff.mp (hu_dmono.injective (Fin.ext_iff.mp hab)))
    have hcard := Fintype.card_le_of_injective d hd_inj
    simp only [Fintype.card_fin] at hcard; omega
  have hdec2 : ¬ HasDeltaDecreasing A₂ n := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
    rintro ⟨u, hu_mem, hu_mono, hu_danti⟩
    apply hdec
    let u' : Fin (n' + 4) → Fin (2 ^ m) :=
      fun i ↦ if hi : i.1 = 0 then w₀ else u ⟨i.1 - 1, by omega⟩
    refine ⟨u', fun i ↦ ?_, fun a b hab ↦ ?_, Fin.strictAnti_iff_succ_lt.mpr fun i ↦ ?_⟩
    · dsimp [u']; split_ifs with hi
      · exact hv_mem ⟨j₀.1, by omega⟩
      · exact (Finset.mem_filter.mp (hu_mem _)).1
    · dsimp [u']; split_ifs with ha hb hb
      · omega
      · exact (Finset.mem_filter.mp (hu_mem _)).2
      · omega
      · exact hu_mono (Fin.mk_lt_mk.mpr (by omega))
    · by_cases hi : i.1 = 0
      · have hl0 : u' ⟨i.castSucc.1, by omega⟩ = w₀ := by simp [u', hi]
        have hl1 : u' ⟨i.castSucc.1 + 1, by omega⟩ = u ⟨0, by omega⟩ := by simp [u', hi]
        have hl1' : u' ⟨i.succ.1, by omega⟩ = u ⟨0, by omega⟩ := by simp [u', hi]
        have hl2 : u' ⟨i.succ.1 + 1, by omega⟩ = u ⟨1, by omega⟩ := by simp [u', hi]
        rw [hl0, hl1, hl1', hl2]
        have hm0 := Finset.mem_filter.mp (hu_mem ⟨0, by omega⟩)
        have hm1' := Finset.mem_filter.mp (hu_mem ⟨1, by omega⟩)
        obtain ⟨a, ha⟩ := hv_surj (u ⟨0, by omega⟩) hm0.1
        obtain ⟨b, hb⟩ := hv_surj (u ⟨1, by omega⟩) hm1'.1
        have hab : a < b := hv_mono.lt_iff_lt.mp <| by
          rw [ha, hb]; exact hu_mono (Fin.mk_lt_mk.mpr (by omega))
        have ha_ge : j₀.1 + 1 ≤ a.1 :=
          Fin.lt_def.mp (hv_mono.lt_iff_lt.mp (by rw [ha]; exact hm0.2 : w₀ < v a))
        have hle := stepDelta_le_max_consec v hv_mono hj₀' hab
        have heq := stepDelta_eq_max_consec_of_cross v hv_mono hj₀'
          (a := ⟨j₀.1, by omega⟩) (b := a) le_rfl ha_ge
        have hne := stepDelta_ne_of_lt hm0.2 (hu_mono (Fin.mk_lt_mk.mpr (by omega) :
          (⟨0, by omega⟩ : Fin (n' + 3)) < ⟨1, by omega⟩))
        rw [← ha, ← hb, heq]
        exact lt_of_le_of_ne hle (by rw [← ha, ← hb, heq] at hne; exact hne.symm)
      · simpa [u', hi, show i.1 + 1 ≠ 0 by omega, show i.1 + 2 ≠ 0 by omega,
          show i.1 - 1 + 1 = i.1 by omega] using hu_danti
          (Fin.mk_lt_mk.mpr (by omega : i.1 - 1 < i.1) :
            (⟨i.1 - 1, by omega⟩ : Fin (n' + 3 - 1)) < ⟨i.1, by omega⟩)
  have h1 : #A₁ ≤ (m + n - 2).choose (n - 1) := by
    simpa only [show m + 1 + (n + 1) - 4 = m + n - 2 by omega,
      show n + 1 - 2 = n - 1 by omega] using
      card_le_choose_of_no_delta_inc_dec (by omega : 3 ≤ m + 1) (by omega : 3 ≤ n + 1) hinc1 hdec1
  have h2 : #A₂ ≤ (m + n - 3).choose (n - 2) := by
    simpa only [show m + 1 + n - 4 = m + n - 3 by omega] using
      card_le_choose_of_no_delta_inc_dec (by omega : 3 ≤ m + 1) hn hinc2 hdec2
  have hp1 : (m + n - 1).choose (n - 1) =
      (m + n - 2).choose (n - 2) + (m + n - 2).choose (n - 1) := by
    rw [show m + n - 1 = (m + n - 2) + 1 by omega, show n - 1 = (n - 2) + 1 by omega,
      Nat.choose_succ_succ]
  have hp2 : (m + n - 2).choose (n - 2) =
      (m + n - 3).choose (n - 3) + (m + n - 3).choose (n - 2) := by
    rw [show m + n - 2 = (m + n - 3) + 1 by omega, show n - 2 = (n - 3) + 1 by omega,
      Nat.choose_succ_succ]
  have hpos : 1 ≤ (m + n - 3).choose (n - 3) := Nat.choose_pos (by omega)
  omega

/-- **Lemma 3.3 (`\label{blueclique}`, `main.tex:656-658`)**: for `1 ≤ m` and `3 ≤ n` (covering
all `n > 2 ^ k` with `3 ≤ k`), `steppingUpColoring G` contains no blue clique on
`(m + n - 1).choose (n - 1)` vertices. -/
theorem not_embeds_blue_clique_steppingUpColoring {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hG : ∀ I : Finset (Fin m), G.IsIndepSet (I : Set (Fin m)) → #I < n) :
    ¬ (Kn3 ((m + n - 1).choose (n - 1))).Embeds
      ((Kn3 (2 ^ m)).colorClass (steppingUpColoring G) true) := by
  rw [embeds_iff]
  rintro ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let A : Finset (Fin (2 ^ m)) := Finset.univ.image f
  have hAcard : #A = (m + n - 1).choose (n - 1) := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hAblue : ∀ e ⊆ A, #e = 3 → steppingUpColoring G e = true := by
    intro e he_sub he3
    let e' : Finset (Fin ((m + n - 1).choose (n - 1))) := Finset.univ.filter fun x ↦ f x ∈ e
    have himg : e'.image f = e := by
      ext y; simp only [e', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, hfx, hy⟩ ↦ hy ▸ hfx, fun hy ↦ ?_⟩
      rcases Finset.mem_image.mp (he_sub hy) with ⟨x, _, rfl⟩; exact ⟨x, hy, rfl⟩
    have he_mem := (isHom_iff.mp hfhom) e' (mem_edges_complete.mpr (by
      rw [← Finset.card_image_of_injective e' hfinj, himg, he3]))
    rw [himg, mem_edges_colorClass_iff] at he_mem; exact he_mem.2
  have := card_blue_clique_steppingUpColoring_lt hm hn G hG hAblue; omega

/-- Non-strict embedding bound for all `n ≥ 2`: `steppingUpColoring G` admits no blue clique of
size `(m + n - 1).choose (n - 1) + 1`. -/
theorem not_embeds_blue_clique_steppingUpColoring_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hG : ∀ I : Finset (Fin m), G.IsIndepSet (I : Set (Fin m)) → #I < n) :
    ¬ (Kn3 ((m + n - 1).choose (n - 1) + 1)).Embeds
      ((Kn3 (2 ^ m)).colorClass (steppingUpColoring G) true) := by
  rw [embeds_iff]
  rintro ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let A : Finset (Fin (2 ^ m)) := Finset.univ.image f
  have hAcard : #A = (m + n - 1).choose (n - 1) + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hAblue : ∀ e ⊆ A, #e = 3 → steppingUpColoring G e = true := by
    intro e he_sub he3
    let e' : Finset (Fin ((m + n - 1).choose (n - 1) + 1)) :=
      Finset.univ.filter fun x ↦ f x ∈ e
    have himg : e'.image f = e := by
      ext y; simp only [e', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, hfx, hy⟩ ↦ hy ▸ hfx, fun hy ↦ ?_⟩
      rcases Finset.mem_image.mp (he_sub hy) with ⟨x, _, rfl⟩; exact ⟨x, hy, rfl⟩
    have he_mem := (isHom_iff.mp hfhom) e' (mem_edges_complete.mpr (by
      rw [← Finset.card_image_of_injective e' hfinj, himg, he3]))
    rw [himg, mem_edges_colorClass_iff] at he_mem; exact he_mem.2
  have := card_blue_clique_steppingUpColoring_le hm hn G hG hAblue; omega

end

end Papers.arxiv_2404_02021
