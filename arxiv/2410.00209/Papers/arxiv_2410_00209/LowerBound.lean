module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle
public import Papers.arxiv_2410_00209.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison Lower Bound for Computing All Closed Repeats

This module formalizes Section 4 (`sec:computation`, Theorem 3 `\label{thm:lower-bound-alphabet}`,
`main.tex:220-252`) of Dmitry Kosolobov, "Closed Repeats" (`arXiv:2410.00209`), using the
`Cslib.FreeM` / `Cslib.Query.LEQuery` comparison query complexity framework.

To keep the entire formalization unconditional under standard Lean axioms, we also prove Ellert's
comparison lower bound `Ω(n̄ log σ)` for the *Alphabet Set Testing* problem (`main.tex:236`) from
first principles via dyadic convex combinations and `Cslib.FreeM.exists_countQueries_ge_clog`, and
then apply Kosolobov's reduction to strings of length `n` with `O(n)` closed repeats.

## Main definitions

* `Papers.arxiv_2410_00209.IsAlphabetSetTestingAlg`: correctness specification of a comparison
  algorithm (`FreeM (LEQuery (Fin (2 * σ + n_bar))) Bool`) for Alphabet Set Testing.
* `Papers.arxiv_2410_00209.IsClosedRepeatsAlg`: correctness specification of a comparison
  algorithm (`FreeM (LEQuery (Fin n)) (Finset (ℕ × ℕ))`) computing all closed repeats on strings
  of length `n` over an ordered alphabet of size at most `cap`.
* `Papers.arxiv_2410_00209.hardString`: Kosolobov's gadget string
  `b₁⋯b_σ x₁ Z₁ ⋯ x_{n̄} Z_{n̄} a₁⋯a_σ` (padded to length `n`).

## Main results

* `Papers.arxiv_2410_00209.alphabetSetTesting_lowerBound`: Ellert's `⌈log₂(σ^{n̄})⌉` comparison
  lower bound for Alphabet Set Testing (`main.tex:236`).
* `Papers.arxiv_2410_00209.card_closedRepeats_hardString_lt`: the gadget string has fewer than
  `2 * d * n` closed repeats (`main.tex:236`).
* `Papers.arxiv_2410_00209.closedRepeats_lowerBound_exact`,
  `Papers.arxiv_2410_00209.thm_lower_bound_alphabet`: Theorem 3
  (`\label{thm:lower-bound-alphabet}`, `main.tex:231-249`), proving an `Ω(n log n)` comparison
  lower bound attained on a string of length `n` over an ordered alphabet of size `Θ(σ)`
  containing `O(n)` closed repeats whenever `σ ≥ n^{1/(d-1)}`.
-/

public section

namespace Papers.arxiv_2410_00209

open Cslib Cslib.Query

/-! ## Trace Extraction and Convexity of Comparison Paths -/

section ComparisonTrace

/-- Instrument a `FreeM (LEQuery ι) β` program to return its sequence of `Bool` comparison answers
while making the exact same queries. -/
private def withTrace {ι β : Type} : FreeM (LEQuery ι) β → FreeM (LEQuery ι) (List Bool)
  | .pure _ => .pure []
  | .liftBind (.le a b) cont =>
      .liftBind (.le a b) fun ans => (ans :: ·) <$> withTrace (cont ans)

private theorem countQueries_withTrace {ι β : Type}
    (oracle : {ρ : Type} → LEQuery ι ρ → ρ) (p : FreeM (LEQuery ι) β) :
    (withTrace p).countQueries oracle = p.countQueries oracle := by
  induction p with
  | pure _ => rfl
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      change 1 + ((oracle (.le a b) :: ·) <$> withTrace (cont (oracle (.le a b)))).countQueries
          oracle = 1 + (cont (oracle (.le a b))).countQueries oracle
      rw [FreeM.countQueries_map, ih]

/-- If `o₁` and `o₂` follow the same comparison trace on `p`, and `o₃` agrees with `o₁` on every
comparison where `o₁` and `o₂` agree, then `p` produces the same result on `o₃` as on `o₁`. -/
private theorem eval_eq_of_withTrace_eq {ι β : Type}
    {o₁ o₂ o₃ : {ρ : Type} → LEQuery ι ρ → ρ}
    (hconv : ∀ a b : ι, o₁ (.le a b) = o₂ (.le a b) → o₃ (.le a b) = o₁ (.le a b))
    (p : FreeM (LEQuery ι) β)
    (htrace : (withTrace p).eval o₁ = (withTrace p).eval o₂) :
    p.eval o₃ = p.eval o₁ := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | le a b =>
      change ((o₁ (.le a b) :: ·) <$> withTrace (cont (o₁ (.le a b)))).eval o₁ =
        ((o₂ (.le a b) :: ·) <$> withTrace (cont (o₂ (.le a b)))).eval o₂ at htrace
      rw [FreeM.eval_map, FreeM.eval_map] at htrace
      obtain ⟨hhead, htail⟩ := List.cons.inj htrace
      have h3 : o₃ (.le a b) = o₁ (.le a b) := hconv a b hhead
      change (cont (o₃ (.le a b))).eval o₃ = (cont (o₁ (.le a b))).eval o₁
      rw [h3]
      rw [← hhead] at htail
      exact ih (o₁ (.le a b)) htail

/-- Dyadic convex combination lemma: for any two distinct functions `f, g : Fin m → Fin σ`,
there exist `k : ℕ` and `h : Fin m → ℤ` such that
`2^(k+1) * h r = (2^(k+1) - 1) * (2*f r + 2) + (2*g r + 2)` for every `r`, every `h r` lies in
`[1, 2 * σ]`, and at least one `h r₀` is odd (`h r₀ % 2 = 1`). -/
private theorem exists_dyadic_midpoint {m σ : ℕ} {f g : Fin m → Fin σ} (hfg : f ≠ g) :
    ∃ (k : ℕ) (h : Fin m → ℤ),
      (∀ r, 1 ≤ h r ∧ h r ≤ 2 * (σ : ℤ)) ∧
      (∃ r₀, h r₀ % 2 = 1) ∧
      (∀ r, (2 : ℤ) ^ (k + 1) * h r =
        ((2 : ℤ) ^ (k + 1) - 1) * (2 * (f r : ℤ) + 2) + (2 * (g r : ℤ) + 2)) := by
  classical
  have hex_ne : ∃ r₁ : Fin m, f r₁ ≠ g r₁ := by
    by_contra h
    push Not at h
    exact hfg (funext h)
  obtain ⟨r₁, hr₁⟩ := hex_ne
  let diff : Fin m → ℤ := fun r => (g r : ℤ) - (f r : ℤ)
  have hdiff_ne : diff r₁ ≠ 0 := by
    intro h0
    apply hr₁
    ext
    have : (g r₁ : ℤ) = (f r₁ : ℤ) := by dsimp only [diff] at h0; omega
    exact_mod_cast this.symm
  let B := (diff r₁).natAbs + 1
  let P : ℕ → Prop := fun k => ∀ r : Fin m, ((2 : ℤ) ^ k) ∣ diff r
  have hP0 : P 0 := fun _ => by simp
  let S := (Finset.range B).filter P
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
  let k := S.max' hS
  have hkS : k ∈ S := Finset.max'_mem S hS
  have hkP : P k := (Finset.mem_filter.mp hkS).2
  have hk_not_succ : ¬ P (k + 1) := by
    intro hsucc
    have hpow_le : 2 ^ (k + 1) ≤ (diff r₁).natAbs := by
      have hdvd := hsucc r₁
      have habs : (2 ^ (k + 1) : ℕ) ∣ (diff r₁).natAbs := by
        exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff_ne) habs
    have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have hk1_mem : k + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
    have hle := Finset.le_max' S (k + 1) hk1_mem
    omega
  have hex_odd : ∃ r₀, ¬ ((2 : ℤ) ^ (k + 1) ∣ diff r₀) := by
    by_contra h
    push Not at h
    exact hk_not_succ h
  obtain ⟨r₀, hr₀⟩ := hex_odd
  let h : Fin m → ℤ := fun r => 2 * (f r : ℤ) + 2 + diff r / (2 : ℤ) ^ k
  have hlin : ∀ r, (2 : ℤ) ^ (k + 1) * h r =
      ((2 : ℤ) ^ (k + 1) - 1) * (2 * (f r : ℤ) + 2) + (2 * (g r : ℤ) + 2) := by
    intro r
    obtain ⟨q, hq⟩ := hkP r
    have h2k_ne : (2 : ℤ) ^ k ≠ 0 := by positivity
    have hdiv : diff r / (2 : ℤ) ^ k = q := by
      rw [hq, Int.mul_ediv_cancel_left q h2k_ne]
    dsimp only [h]
    rw [hdiv, pow_succ]
    have hgf : 2 * (g r : ℤ) - 2 * (f r : ℤ) = 2 * ((2 : ℤ) ^ k * q) := by
      rw [← hq]; dsimp only [diff]; ring
    linarith
  refine ⟨k, h, fun r => ?_, ⟨r₀, ?_⟩, hlin⟩
  · have hpos : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := by positivity
    have hge1 : (1 : ℤ) ≤ (2 : ℤ) ^ (k + 1) - 1 := by
      have : (2 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := by
        calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
          _ ≤ (2 : ℤ) ^ (k + 1) := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hf1 : (2 : ℤ) ≤ 2 * (f r : ℤ) + 2 := by omega
    have hg1 : (2 : ℤ) ≤ 2 * (g r : ℤ) + 2 := by omega
    have hf2 : 2 * (f r : ℤ) + 2 ≤ 2 * (σ : ℤ) := by have := (f r).2; omega
    have hg2 : 2 * (g r : ℤ) + 2 ≤ 2 * (σ : ℤ) := by have := (g r).2; omega
    have hl := hlin r
    constructor <;> nlinarith
  · obtain ⟨q, hq⟩ := hkP r₀
    have h2k_ne : (2 : ℤ) ^ k ≠ 0 := by positivity
    have hdiv : diff r₀ / (2 : ℤ) ^ k = q := by
      rw [hq, Int.mul_ediv_cancel_left q h2k_ne]
    have hnot2 : ¬ ((2 : ℤ) ∣ q) := by
      rintro ⟨t, rfl⟩
      apply hr₀
      refine ⟨t, ?_⟩
      rw [hq, pow_succ]
      ring
    dsimp only [h]
    rw [hdiv]
    omega

end ComparisonTrace

/-! ## Ellert's Alphabet Set Testing Lower Bound (`main.tex:236`) -/

section AlphabetSetTesting

/-- Input encoding for Alphabet Set Testing with disjoint alphabets `Σ = {a₁, ..., a_σ}` and
`Σ' = {b₁, ..., b_σ}` and test string `x ∈ (Σ ∪ Σ')^{n̄}`:
`b_j = 2*j + 1`, `a_j = 2*j + 2`, and `x_r ∈ [1, 2*σ]`. -/
@[expose] def astInput (σ n_bar : ℕ) (x : Fin n_bar → ℤ) : Fin (2 * σ + n_bar) → ℤ :=
  fun pos =>
    if h1 : pos.1 < σ then 2 * (pos.1 : ℤ) + 1
    else if h2 : pos.1 < 2 * σ then 2 * ((pos.1 - σ : ℕ) : ℤ) + 2
    else x ⟨pos.1 - 2 * σ, by omega⟩

/-- A comparison algorithm `prog : FreeM (LEQuery (Fin (2 * σ + n_bar))) Bool` solves Alphabet
Set Testing if on every valid input `astInput σ n_bar x` (`x r ∈ [1, 2 * σ]`) it returns `true`
iff every `x r` is in `Σ` (i.e. even). -/
@[expose] def IsAlphabetSetTestingAlg (σ n_bar : ℕ)
    (prog : FreeM (LEQuery (Fin (2 * σ + n_bar))) Bool) : Prop :=
  ∀ x : Fin n_bar → ℤ, (∀ r, 1 ≤ x r ∧ x r ≤ 2 * (σ : ℤ)) →
    prog.eval (LEQuery.keyOracle (astInput σ n_bar x)) = decide (∀ r, x r % 2 = 0)

/-- Ellert's comparison lower bound (`main.tex:236`): any comparison algorithm solving Alphabet Set
Testing over alphabets of size `σ ≥ 1` on strings of length `n̄` makes at least `⌈log₂(σ^{n̄})⌉`
comparisons in the worst case. -/
theorem alphabetSetTesting_lowerBound {σ n_bar : ℕ} (hσ : 1 ≤ σ)
    {prog : FreeM (LEQuery (Fin (2 * σ + n_bar))) Bool}
    (halg : IsAlphabetSetTestingAlg σ n_bar prog) :
    ∃ x : Fin n_bar → ℤ, (∀ r, 1 ≤ x r ∧ x r ≤ 2 * (σ : ℤ)) ∧
      Nat.clog 2 (σ ^ n_bar) ≤ prog.countQueries (LEQuery.keyOracle (astInput σ n_bar x)) := by
  classical
  let e : (Fin n_bar → Fin σ) ≃ Fin (σ ^ n_bar) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])
  let encode : (Fin n_bar → Fin σ) → (Fin n_bar → ℤ) := fun f r => 2 * (f r : ℤ) + 2
  let oracles : Fin (σ ^ n_bar) → ({ρ : Type} → LEQuery (Fin (2 * σ + n_bar)) ρ → ρ) :=
    fun idx => LEQuery.keyOracle (astInput σ n_bar (encode (e.symm idx)))
  have hpos : 0 < σ ^ n_bar := Nat.pow_pos hσ
  have hinj : Function.Injective (fun idx => (withTrace prog).eval (oracles idx)) := by
    intro idx₁ idx₂ htrace
    by_contra hne
    have hfg : e.symm idx₁ ≠ e.symm idx₂ := fun h => hne (e.symm.injective h)
    obtain ⟨k, h, hbounds, ⟨r₀, hr₀⟩, hlin⟩ := exists_dyadic_midpoint hfg
    have hM : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := by positivity
    have hA : (0 : ℤ) < (2 : ℤ) ^ (k + 1) - 1 := by
      have : (2 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := by
        calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
          _ ≤ (2 : ℤ) ^ (k + 1) := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hcomb : ∀ p : Fin (2 * σ + n_bar),
        (2 : ℤ) ^ (k + 1) * astInput σ n_bar h p =
          ((2 : ℤ) ^ (k + 1) - 1) * astInput σ n_bar (encode (e.symm idx₁)) p +
          1 * astInput σ n_bar (encode (e.symm idx₂)) p := by
      intro p
      dsimp only [astInput]
      split_ifs with h1 h2
      · ring
      · ring
      · simpa [encode, one_mul] using hlin ⟨p.1 - 2 * σ, by omega⟩
    have heval_eq : prog.eval (LEQuery.keyOracle (astInput σ n_bar h)) =
        prog.eval (oracles idx₁) := by
      refine eval_eq_of_withTrace_eq (fun a b hab => ?_) prog htrace
      simp only [oracles, LEQuery.keyOracle_le] at hab ⊢
      by_cases hu : astInput σ n_bar (encode (e.symm idx₁)) a ≤
          astInput σ n_bar (encode (e.symm idx₁)) b
      · have hv : astInput σ n_bar (encode (e.symm idx₂)) a ≤
            astInput σ n_bar (encode (e.symm idx₂)) b := by
          simp only [hu, decide_true] at hab
          exact of_decide_eq_true hab.symm
        have hw : astInput σ n_bar h a ≤ astInput σ n_bar h b := by
          have ha := hcomb a; have hb := hcomb b; nlinarith
        simp only [hu, hw, decide_true]
      · have hv : ¬ (astInput σ n_bar (encode (e.symm idx₂)) a ≤
            astInput σ n_bar (encode (e.symm idx₂)) b) := by
          simp only [hu, decide_false] at hab
          exact of_decide_eq_false hab.symm
        have hw : ¬ (astInput σ n_bar h a ≤ astInput σ n_bar h b) := by
          have ha := hcomb a; have hb := hcomb b; nlinarith
        simp only [hu, hw, decide_false]
    have h1_true : prog.eval (oracles idx₁) = true := by
      rw [halg (encode (e.symm idx₁)) (fun r => by
        have := (e.symm idx₁ r).2; dsimp only [encode]; omega)]
      simp [encode]
    have hh_false : prog.eval (LEQuery.keyOracle (astInput σ n_bar h)) = false := by
      rw [halg h hbounds]
      simp only [decide_eq_false_iff_not, not_forall]
      exact ⟨r₀, by omega⟩
    rw [h1_true, hh_false] at heval_eq
    exact Bool.false_ne_true heval_eq
  obtain ⟨idx, hcnt⟩ := FreeM.exists_countQueries_ge_clog 2 LEQuery.cardResponse_le_two
    (withTrace prog) oracles hpos hinj
  rw [countQueries_withTrace] at hcnt
  exact ⟨encode (e.symm idx),
    fun r => by have := (e.symm idx r).2; dsimp only [encode]; omega, hcnt⟩

end AlphabetSetTesting

/-! ## Theorem 3: `Ω(n log n)` Lower Bound on Strings with `O(n)` Closed Repeats -/

section ClosedRepeatsLowerBound

/-- Distinct `(d - 1)`-letter sentinel strings `Z_r` over `{2*σ + 1, ..., 3*σ}` obtained from the
base-`σ` digits of `r`. -/
@[expose] def sentinelChar (σ r j : ℕ) : ℤ :=
  (2 * σ + 1 : ℤ) + (((r / σ ^ j) % σ : ℕ) : ℤ)

private theorem sentinelChar_bounds {σ : ℕ} (hσ : 1 ≤ σ) (r j : ℕ) :
    (2 * σ + 1 : ℤ) ≤ sentinelChar σ r j ∧ sentinelChar σ r j ≤ 3 * (σ : ℤ) := by
  dsimp only [sentinelChar]
  have hmod : (r / σ ^ j) % σ < σ := Nat.mod_lt _ hσ
  omega

private theorem sentinelChar_injective {σ len r₁ r₂ : ℕ}
    (hr₁ : r₁ < σ ^ len) (hr₂ : r₂ < σ ^ len)
    (heq : ∀ j < len, sentinelChar σ r₁ j = sentinelChar σ r₂ j) : r₁ = r₂ := by
  induction len generalizing r₁ r₂ with
  | zero => simp at hr₁ hr₂; omega
  | succ k ih =>
    have hmod : r₁ % σ = r₂ % σ := by
      have h0 := heq 0 (Nat.succ_pos k)
      simp only [sentinelChar, pow_zero, Nat.div_one] at h0
      have h0' : (((r₁ % σ : ℕ) : ℤ)) = (((r₂ % σ : ℕ) : ℤ)) := by omega
      exact_mod_cast h0'
    have hdiv : r₁ / σ = r₂ / σ := by
      apply ih
      · rw [pow_succ'] at hr₁; exact Nat.div_lt_of_lt_mul hr₁
      · rw [pow_succ'] at hr₂; exact Nat.div_lt_of_lt_mul hr₂
      · intro j hj
        have h := heq (j + 1) (Nat.succ_lt_succ hj)
        simpa only [sentinelChar, pow_succ', Nat.div_div_eq_div_mul] using h
    have h1 := Nat.div_add_mod r₁ σ
    have h2 := Nat.div_add_mod r₂ σ
    rw [hdiv, hmod] at h1
    omega

/-- Kosolobov's gadget string `b₁⋯b_σ x₁ Z₁ ⋯ x_{n̄} Z_{n̄} a₁⋯a_σ` padded to exact length `n`
(`main.tex:236`), where `n̄ = (n - 2 * σ) / d`. -/
@[expose] def hardString (d σ n : ℕ) (x : Fin ((n - 2 * σ) / d) → ℤ) : Fin n → ℤ :=
  fun pos =>
    if h1 : pos.1 < σ then
      2 * (pos.1 : ℤ) + 1
    else if h2 : pos.1 < σ + d * ((n - 2 * σ) / d) then
      let k := pos.1 - σ
      if k % d = 0 then
        x ⟨k / d, by
          have hd : 0 < d := by
            by_contra h0
            have : d = 0 := by omega
            subst this; simp at h2; omega
          exact Nat.div_lt_of_lt_mul (by omega)⟩
      else
        sentinelChar σ (k / d) (k % d - 1)
    else if h3 : pos.1 < 2 * σ + d * ((n - 2 * σ) / d) then
      2 * ((pos.1 - (σ + d * ((n - 2 * σ) / d)) : ℕ) : ℤ) + 2
    else
      3 * (σ : ℤ) + 1

/-- Every character of `hardString d σ n x` lies in `[1, 3 * σ + 1]`. -/
theorem hardString_bounds {d σ n : ℕ} (hσ : 1 ≤ σ) {x : Fin ((n - 2 * σ) / d) → ℤ}
    (hx : ∀ r, 1 ≤ x r ∧ x r ≤ 2 * (σ : ℤ)) (pos : Fin n) :
    1 ≤ hardString d σ n x pos ∧ hardString d σ n x pos ≤ 3 * (σ : ℤ) + 1 := by
  dsimp only [hardString]
  split_ifs with h1 h2 hrem h3
  · omega
  · have hlt : (pos.1 - σ) / d < (n - 2 * σ) / d := by
      have hd : 0 < d := by
        by_contra h0; have hd0 : d = 0 := by omega
        subst hd0; simp only [Nat.zero_mul, Nat.add_zero] at h2; exact h1 h2
      exact Nat.div_lt_of_lt_mul (by omega)
    have := hx ⟨(pos.1 - σ) / d, hlt⟩
    omega
  · have := sentinelChar_bounds hσ ((pos.1 - σ) / d) ((pos.1 - σ) % d - 1); omega
  · omega
  · omega

/-- Every position in `hardString` whose symbol is in the sentinel range `[2*σ + 1, 3*σ]` must
lie inside some `Z_r` (`σ ≤ pos < σ + d * n_bar` and `(pos - σ) % d ≠ 0`). -/
private theorem hardString_sentinel_pos {d σ n : ℕ} {x : Fin ((n - 2 * σ) / d) → ℤ}
    (hx : ∀ r, 1 ≤ x r ∧ x r ≤ 2 * (σ : ℤ)) {pos : Fin n}
    (hsent : 2 * (σ : ℤ) + 1 ≤ hardString d σ n x pos ∧ hardString d σ n x pos ≤ 3 * (σ : ℤ)) :
    σ ≤ pos.1 ∧ pos.1 < σ + d * ((n - 2 * σ) / d) ∧ (pos.1 - σ) % d ≠ 0 := by
  dsimp only [hardString] at hsent
  split_ifs at hsent with h1 h2 hrem h3
  · omega
  · have hlt : (pos.1 - σ) / d < (n - 2 * σ) / d := by
      have hd : 0 < d := by
        by_contra h0; have hd0 : d = 0 := by omega
        subst hd0; simp only [Nat.zero_mul, Nat.add_zero] at h2; exact h1 h2
      exact Nat.div_lt_of_lt_mul (by omega)
    have := hx ⟨(pos.1 - σ) / d, hlt⟩
    omega
  · exact ⟨by omega, h2, hrem⟩
  · omega
  · omega

/-- Helper: evaluating `hardString` on a sentinel position `σ + d * r + 1 + j` (`j < d - 1`). -/
private theorem hardString_eq_sentinel {d σ n : ℕ} (hd : 2 ≤ d)
    (x : Fin ((n - 2 * σ) / d) → ℤ) {r j : ℕ} (hr : r < (n - 2 * σ) / d) (hj : j < d - 1)
    (hpos : σ + d * r + 1 + j < n) :
    hardString d σ n x ⟨σ + d * r + 1 + j, hpos⟩ = sentinelChar σ r j := by
  dsimp only [hardString]
  have h1 : ¬ (σ + d * r + 1 + j < σ) := by omega
  have h2 : σ + d * r + 1 + j < σ + d * ((n - 2 * σ) / d) := by
    have hmul : d * (r + 1) ≤ d * ((n - 2 * σ) / d) := Nat.mul_le_mul_left d hr
    have hexp : d * r + d = d * (r + 1) := by ring
    omega
  have hsub : σ + d * r + 1 + j - σ = (j + 1) + d * r := by omega
  have hrem : (σ + d * r + 1 + j - σ) % d = j + 1 := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (σ + d * r + 1 + j - σ) / d = r := by
    rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  simp only [h1, h2, hrem, ↓reduceDIte, show ¬ (j + 1 = 0) by omega, ↓reduceIte, hdiv,
    Nat.add_sub_cancel]

/-- No substring of length `t ≥ 2 * d` repeats in `hardString d σ n x` (`main.tex:236`). -/
private theorem hardString_not_repeat_of_ge_two_mul_d {d σ n : ℕ} (hd : 2 ≤ d) (hσ : 2 ≤ σ)
    (hn : 4 * d ≤ n) (hσn : σ ≤ n / 4) (hcap : n ≤ σ ^ (d - 1))
    {x : Fin ((n - 2 * σ) / d) → ℤ} (hx : ∀ r, 1 ≤ x r ∧ x r ≤ 2 * (σ : ℤ))
    {p q t : ℕ} (hpq : p < q) (hqt : q + t ≤ n) (ht : 2 * d ≤ t) :
    substring (List.ofFn (hardString d σ n x)) q t ≠
      substring (List.ofFn (hardString d σ n x)) p t := by
  let n_bar := (n - 2 * σ) / d
  have hdn_le : 2 * σ + d * n_bar ≤ n := by
    have : d * n_bar ≤ n - 2 * σ := Nat.mul_div_le (n - 2 * σ) d
    omega
  have hpad_lt : n - (2 * σ + d * n_bar) < d := by
    have hmod := Nat.div_add_mod (n - 2 * σ) d
    have hrem := Nat.mod_lt (n - 2 * σ) (by omega : 0 < d)
    have hdm : d * n_bar + (n - 2 * σ) % d = n - 2 * σ := hmod
    omega
  have hnbar_lt : n_bar < σ ^ (d - 1) := by
    have : n_bar ≤ (n - 2 * σ) / 2 := Nat.div_le_div_left hd (by omega)
    omega
  intro heq
  have hget : ∀ (k : ℕ) (hk : k < t),
      hardString d σ n x ⟨q + k, by omega⟩ = hardString d σ n x ⟨p + k, by omega⟩ := by
    intro k hk
    have hq_le : q + t ≤ (List.ofFn (hardString d σ n x)).length := by
      rw [List.length_ofFn]; exact hqt
    have hp_le : p + t ≤ (List.ofFn (hardString d σ n x)).length := by
      rw [List.length_ofFn]; omega
    have := (substring_eq_iff hq_le hp_le).mp heq k hk
    simpa only [List.getElem_ofFn] using this
  -- Case 1: `p < σ` is impossible because `s[p] ∈ Σ'` and `s[p + 1] ≤ 2 * σ`
  by_cases hpσ : p < σ
  · have hsp_odd : hardString d σ n x ⟨p, by omega⟩ = 2 * (p : ℤ) + 1 := by
      simp [hardString, hpσ]
    have hsp1_le : hardString d σ n x ⟨p + 1, by omega⟩ ≤ 2 * (σ : ℤ) := by
      dsimp only [hardString]
      split_ifs with h1 h2 hrem h3
      · omega
      · exact (hx _).2
      · exfalso
        have : p + 1 = σ := by omega
        simp [this] at hrem
      · omega
      · omega
    have hsq := hget 0 (by omega)
    have hsq1 := hget 1 (by omega)
    simp only [Nat.add_zero] at hsq
    rw [hsp_odd] at hsq
    dsimp only [hardString] at hsq
    split_ifs at hsq with hq1 hq2 hqrem hq3
    · omega
    · -- `q` is at an `x_r` position (`(q - σ) % d = 0`), so `q + 1` is a sentinel (`> 2*σ`)
      have hdiv_lt : (q - σ) / d < (n - 2 * σ) / d := Nat.div_lt_of_lt_mul (by omega)
      have hq1_eq : q + 1 = σ + d * ((q - σ) / d) + 1 + 0 := by
        have hdm := Nat.div_add_mod (q - σ) d
        rw [hqrem, Nat.add_zero] at hdm
        omega
      have hsq1_val : hardString d σ n x ⟨q + 1, by omega⟩ = sentinelChar σ ((q - σ) / d) 0 := by
        convert hardString_eq_sentinel hd x hdiv_lt (j := 0) (by omega) (by omega) using 2
        ext; exact hq1_eq
      have hsq1_sent : 2 * (σ : ℤ) + 1 ≤ hardString d σ n x ⟨q + 1, by omega⟩ := by
        rw [hsq1_val]; exact (sentinelChar_bounds (σ := σ) (by omega) _ _).1
      rw [hsq1] at hsq1_sent
      omega
    · have := (sentinelChar_bounds (σ := σ) (by omega) ((q - σ) / d) ((q - σ) % d - 1)).1; omega
    · omega
    · omega
  -- Case 2: `σ ≤ p` and `p + d ≤ σ + d * n_bar` — `[p, p + 2 * d)` contains a full `Z_r`
  by_cases hpd : p + d ≤ σ + d * n_bar
  · let r := if (p - σ) % d ≤ 1 then (p - σ) / d else (p - σ) / d + 1
    have hdm_p : d * ((p - σ) / d) + (p - σ) % d = p - σ := Nat.div_add_mod (p - σ) d
    have hlt_p : (p - σ) % d < d := Nat.mod_lt (p - σ) (by omega)
    have hr_lt : r < n_bar := by
      dsimp only [r]
      split_ifs with hmod
      · exact Nat.div_lt_of_lt_mul (by omega)
      · have hmul_lt : d * ((p - σ) / d + 1) < d * n_bar := by
          have : d * ((p - σ) / d) + d < p - σ + d := by omega
          have : p - σ + d ≤ d * n_bar := by omega
          linarith
        exact Nat.lt_of_mul_lt_mul_left hmul_lt
    let zStart := σ + d * r + 1
    have hz_ge : p ≤ zStart := by
      dsimp only [zStart, r]
      split_ifs with hmod
      · omega
      · have : d * ((p - σ) / d + 1) = d * ((p - σ) / d) + d := by ring
        omega
    have hz_end : zStart + (d - 1) ≤ p + 2 * d := by
      dsimp only [zStart, r]
      split_ifs with hmod
      · omega
      · have : d * ((p - σ) / d + 1) = d * ((p - σ) / d) + d := by ring
        omega
    let off := zStart - p
    have hoff_end : off + (d - 1) ≤ 2 * d := by omega
    have hq_sent : ∀ j < d - 1,
        σ ≤ q + off + j ∧ q + off + j < σ + d * n_bar ∧ (q + off + j - σ) % d ≠ 0 := by
      intro j hj
      have hpeq : p + (off + j) = σ + d * r + 1 + j := by omega
      have hpn : p + (off + j) < n := by omega
      have hp_val : hardString d σ n x ⟨p + (off + j), hpn⟩ = sentinelChar σ r j := by
        convert hardString_eq_sentinel hd x hr_lt hj (by omega) using 2
        ext; exact hpeq
      have hq_val : hardString d σ n x ⟨q + (off + j), by omega⟩ = sentinelChar σ r j := by
        rw [hget (off + j) (by omega), hp_val]
      have hbnd := sentinelChar_bounds (σ := σ) (by omega) r j
      rw [← hq_val] at hbnd
      simpa [Nat.add_assoc] using hardString_sentinel_pos hx hbnd
    have hq_mod1 : (q + off - σ) % d = 1 := by
      set m₀ := (q + off - σ) % d
      have hm₀_ne : m₀ ≠ 0 := by simpa using (hq_sent 0 (by omega)).2.2
      have hm₀_lt : m₀ < d := Nat.mod_lt _ (by omega)
      by_contra hne1
      have hm₀_ge2 : 2 ≤ m₀ := by omega
      have hj_lt : d - m₀ < d - 1 := by omega
      have hzero := (hq_sent (d - m₀) hj_lt).2.2
      have hge := (hq_sent 0 (by omega)).1
      have hmod0 : (q + off + (d - m₀) - σ) % d = 0 := by
        rw [show q + off + (d - m₀) - σ = (q + off - σ) + (d - m₀) by omega, Nat.add_mod]
        have hm0_eq : (q + off - σ) % d = m₀ := rfl
        rw [hm0_eq, Nat.mod_eq_of_lt (by omega : d - m₀ < d),
          show m₀ + (d - m₀) = d by omega, Nat.mod_self]
      exact hzero hmod0
    let r' := (q + off - σ) / d
    have hr'_lt : r' < n_bar :=
      Nat.div_lt_of_lt_mul (by have := (hq_sent 0 (by omega)).2.1; omega)
    have hdm_q : d * r' + 1 = q + off - σ := by
      have := Nat.div_add_mod (q + off - σ) d
      rw [hq_mod1] at this
      exact this
    have hq_ge : σ ≤ q + off := by simpa using (hq_sent 0 (by omega)).1
    have hr_eq : r' = r := by
      apply sentinelChar_injective (lt_trans hr'_lt hnbar_lt) (lt_trans hr_lt hnbar_lt)
      intro j hj
      have hpeq : p + (off + j) = σ + d * r + 1 + j := by omega
      have hqeq : q + (off + j) = σ + d * r' + 1 + j := by omega
      have hp_val : hardString d σ n x ⟨p + (off + j), by omega⟩ = sentinelChar σ r j := by
        convert hardString_eq_sentinel hd x hr_lt hj (by omega) using 2
        ext; exact hpeq
      have hq_val : hardString d σ n x ⟨q + (off + j), by omega⟩ = sentinelChar σ r' j := by
        convert hardString_eq_sentinel hd x hr'_lt hj (by omega) using 2
        ext; exact hqeq
      rw [← hq_val, ← hp_val]
      exact hget (off + j) (by omega)
    have hzq : q + off = zStart := by
      dsimp only [zStart]
      rw [← hr_eq]
      omega
    omega
  -- Case 3: `p + d > σ + d * n_bar`, so both `p + d - 1` and `q + d - 1` lie in the `a`-block
  · have hq_in_a : σ + d * n_bar ≤ q + (d - 1) ∧ q + (d - 1) < 2 * σ + d * n_bar := by
      constructor <;> omega
    have hp_in_a : σ + d * n_bar ≤ p + (d - 1) ∧ p + (d - 1) < 2 * σ + d * n_bar := by
      constructor <;> omega
    have hqa : hardString d σ n x ⟨q + (d - 1), by omega⟩ =
        2 * ((q + (d - 1) - (σ + d * n_bar) : ℕ) : ℤ) + 2 := by
      dsimp only [hardString]
      have h1 : ¬ (q + (d - 1) < σ) := by omega
      have h2 : ¬ (q + (d - 1) < σ + d * ((n - 2 * σ) / d)) := by
        change ¬ (q + (d - 1) < σ + d * n_bar); omega
      have h3 : q + (d - 1) < 2 * σ + d * ((n - 2 * σ) / d) := hq_in_a.2
      simp only [h1, h2, h3, ↓reduceDIte]; rfl
    have hpa : hardString d σ n x ⟨p + (d - 1), by omega⟩ =
        2 * ((p + (d - 1) - (σ + d * n_bar) : ℕ) : ℤ) + 2 := by
      dsimp only [hardString]
      have h1 : ¬ (p + (d - 1) < σ) := by omega
      have h2 : ¬ (p + (d - 1) < σ + d * ((n - 2 * σ) / d)) := by
        change ¬ (p + (d - 1) < σ + d * n_bar); omega
      have h3 : p + (d - 1) < 2 * σ + d * ((n - 2 * σ) / d) := hp_in_a.2
      simp only [h1, h2, h3, ↓reduceDIte]; rfl
    have hch := hget (d - 1) (by omega)
    rw [hqa, hpa] at hch
    omega

/-- Bound on the number of closed repeats in Kosolobov's gadget string (`main.tex:236`):
`hardString d σ n x` contains strictly fewer than `2 * d * n` closed repeats. -/
theorem card_closedRepeats_hardString_lt {d σ n : ℕ} (hd : 2 ≤ d) (hσ : 2 ≤ σ)
    (hn : 4 * d ≤ n) (hσn : σ ≤ n / 4) (hcap : n ≤ σ ^ (d - 1))
    {x : Fin ((n - 2 * σ) / d) → ℤ} (hx : ∀ r, 1 ≤ x r ∧ x r ≤ 2 * (σ : ℤ)) :
    (closedRepeats (List.ofFn (hardString d σ n x))).card < 2 * d * n := by
  have hsub : closedRepeats (List.ofFn (hardString d σ n x)) ⊆
      Finset.range n ×ˢ Finset.Ico 1 (2 * d) := by
    intro p hp
    have hcr := mem_closedRepeats_iff.mp hp
    obtain ⟨q, hnext, _, _⟩ := isClosedRepeat_iff_exists_nextOcc.mp hcr
    have hlen : (List.ofFn (hardString d σ n x)).length = n := List.length_ofFn
    have hpos := hnext.pos_len
    have hlt := hnext.lt
    have hle : q + p.2 ≤ n := hlen ▸ hnext.add_le
    have ht_lt : p.2 < 2 * d := by
      by_contra hge
      exact hardString_not_repeat_of_ge_two_mul_d hd hσ hn hσn hcap hx hlt hle
        (Nat.le_of_not_lt hge) hnext.sub_eq
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr ⟨hpos, ht_lt⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range, Nat.card_Ico] at hcard
  have hn_pos : 0 < n := by omega
  have hmul_lt : n * (2 * d - 1) < 2 * d * n := by
    have h1 : 2 * d - 1 < 2 * d := by omega
    calc n * (2 * d - 1) < n * (2 * d) := Nat.mul_lt_mul_of_pos_left h1 hn_pos
      _ = 2 * d * n := Nat.mul_comm n (2 * d)
  omega

/-- Coverage characterization in `hardString` (`main.tex:236`): `x ∈ Σ^{n̄}` iff every position
`σ + d * r` is covered by some closed repeat of `hardString d σ n x`. -/
private theorem hardString_all_even_iff_covered {d σ n : ℕ} (hd : 2 ≤ d) (hσ : 1 ≤ σ)
    (hσn : 2 * σ ≤ n) {x : Fin ((n - 2 * σ) / d) → ℤ}
    (hx : ∀ r, 1 ≤ x r ∧ x r ≤ 2 * (σ : ℤ)) :
    (∀ r, x r % 2 = 0) ↔
      ∀ r : Fin ((n - 2 * σ) / d),
        ∃ p ∈ closedRepeats (List.ofFn (hardString d σ n x)),
          p.1 ≤ σ + d * r.1 ∧ σ + d * r.1 < p.1 + p.2 := by
  let n_bar := (n - 2 * σ) / d
  have hdn_le : 2 * σ + d * n_bar ≤ n := by
    have : d * n_bar ≤ n - 2 * σ := Nat.mul_div_le (n - 2 * σ) d
    omega
  constructor
  · intro heven r
    have hxr_bounds := hx r
    have hxr_even := heven r
    let j : ℕ := ((x r - 2) / 2).toNat
    have hj_lt : j < σ := by dsimp only [j]; omega
    have hxr_eq : x r = 2 * (j : ℤ) + 2 := by dsimp only [j]; omega
    let pos₁ := σ + d * r.1
    let pos₂ := σ + d * n_bar + j
    have hdr_lt : d * r.1 < d * n_bar := Nat.mul_lt_mul_of_pos_left r.2 (by omega)
    have hpos₁_lt : pos₁ < n := by dsimp only [pos₁]; omega
    have hpos₂_lt : pos₂ < n := by dsimp only [pos₂]; omega
    have hpos_lt : pos₁ < pos₂ := by dsimp only [pos₁, pos₂]; omega
    have hs1 : hardString d σ n x ⟨pos₁, hpos₁_lt⟩ = x r := by
      dsimp only [hardString, pos₁]
      have h1 : ¬ (σ + d * r.1 < σ) := by omega
      have h2 : σ + d * r.1 < σ + d * ((n - 2 * σ) / d) := by
        change σ + d * r.1 < σ + d * n_bar; omega
      have hrem : (σ + d * r.1 - σ) % d = 0 := by rw [Nat.add_sub_cancel_left, Nat.mul_mod_right]
      have hdiv : (σ + d * r.1 - σ) / d = r.1 := by
        rw [Nat.add_sub_cancel_left, Nat.mul_div_right _ (by omega)]
      simp only [h1, h2, hrem, ↓reduceDIte, ↓reduceIte]
      congr 1; apply Fin.ext; exact hdiv
    have hs2 : hardString d σ n x ⟨pos₂, hpos₂_lt⟩ = x r := by
      dsimp only [hardString, pos₂]
      have h1 : ¬ (σ + d * n_bar + j < σ) := by omega
      have h2 : ¬ (σ + d * n_bar + j < σ + d * ((n - 2 * σ) / d)) := by
        change ¬ (σ + d * n_bar + j < σ + d * n_bar); omega
      have h3 : σ + d * n_bar + j < 2 * σ + d * ((n - 2 * σ) / d) := by
        change σ + d * n_bar + j < 2 * σ + d * n_bar; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have hsub : σ + d * n_bar + j - (σ + d * ((n - 2 * σ) / d)) = j := by
        change σ + d * n_bar + j - (σ + d * n_bar) = j; omega
      rw [hsub]
      exact hxr_eq.symm
    have hsub1 : substring (List.ofFn (hardString d σ n x)) pos₂ 1 =
        substring (List.ofFn (hardString d σ n x)) pos₁ 1 := by
      rw [substring_eq_iff (by simp; omega) (by simp; omega)]
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.add_zero, List.getElem_ofFn]
      rw [hs2, hs1]
    obtain ⟨q, hnext, _⟩ := exists_isNextOcc_of_occ (by omega) hpos_lt (by simp; omega) hsub1
    obtain ⟨ℓ, extR, hℓle, hcr⟩ := exists_closedRepeat_of_nextOcc hnext
    exact ⟨(pos₁ - ℓ, 1 + ℓ + extR), mem_closedRepeats_iff.mpr hcr, by omega, by omega⟩
  · intro hcov
    by_contra hnot
    push Not at hnot
    let Bad := Finset.univ.filter fun r : Fin ((n - 2 * σ) / d) => x r % 2 ≠ 0
    have hBad : Bad.Nonempty := by
      obtain ⟨r, hr⟩ := hnot
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    let rStar := Bad.max' hBad
    have hrStar_bad : x rStar % 2 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Bad hBad)).2
    have hrStar_max : ∀ r : Fin ((n - 2 * σ) / d), rStar < r → x r % 2 = 0 := by
      intro r hgt
      by_contra hne
      have hle := Finset.le_max' Bad r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact absurd hgt (not_lt.mpr hle)
    let posStar := σ + d * rStar.1
    have hdr_lt : d * rStar.1 < d * n_bar := Nat.mul_lt_mul_of_pos_left rStar.2 (by omega)
    have hposStar_lt : posStar < n := by dsimp only [posStar]; omega
    have hsStar : hardString d σ n x ⟨posStar, hposStar_lt⟩ = x rStar := by
      dsimp only [hardString, posStar]
      have h1 : ¬ (σ + d * rStar.1 < σ) := by omega
      have h2 : σ + d * rStar.1 < σ + d * ((n - 2 * σ) / d) := by
        change σ + d * rStar.1 < σ + d * n_bar; omega
      have hrem : (σ + d * rStar.1 - σ) % d = 0 := by
        rw [Nat.add_sub_cancel_left, Nat.mul_mod_right]
      have hdiv : (σ + d * rStar.1 - σ) / d = rStar.1 := by
        rw [Nat.add_sub_cancel_left, Nat.mul_div_right _ (by omega)]
      simp only [h1, h2, hrem, ↓reduceDIte, ↓reduceIte]
      congr 1; apply Fin.ext; exact hdiv
    have hno_later : ∀ k : Fin n, posStar < k.1 →
        hardString d σ n x k ≠ x rStar := by
      intro k hk
      dsimp only [hardString]
      split_ifs with h1 h2 hrem h3
      · omega
      · have hr_gt : rStar < ⟨(k.1 - σ) / d, Nat.div_lt_of_lt_mul (by omega)⟩ := by
          change rStar.1 < (k.1 - σ) / d
          have hdm := Nat.div_add_mod (k.1 - σ) d
          rw [hrem, Nat.add_zero] at hdm
          have : d * rStar.1 < d * ((k.1 - σ) / d) := by dsimp only [posStar] at hk; omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hev := hrStar_max _ hr_gt
        omega
      · have hbnd := (sentinelChar_bounds hσ ((k.1 - σ) / d) ((k.1 - σ) % d - 1)).1
        have := (hx rStar).2
        omega
      · omega
      · have := (hx rStar).2; omega
    obtain ⟨p, hp_mem, hp1, hp2⟩ := hcov rStar
    obtain ⟨q, hnext, _, _⟩ :=
      isClosedRepeat_iff_exists_nextOcc.mp (mem_closedRepeats_iff.mp hp_mem)
    let off := posStar - p.1
    have hoff_lt : off < p.2 := by omega
    have hqlen : q + p.2 ≤ n := by simpa [List.length_ofFn] using hnext.add_le
    have hplen : p.1 + p.2 ≤ n := by have := hnext.lt; omega
    have hchar := (substring_eq_iff (by rw [List.length_ofFn]; exact hqlen)
      (by rw [List.length_ofFn]; exact hplen)).mp hnext.sub_eq off hoff_lt
    simp only [List.getElem_ofFn] at hchar
    have hpeq : p.1 + off = posStar := by omega
    have hqgt : posStar < q + off := by have := hnext.lt; omega
    apply hno_later ⟨q + off, by omega⟩ hqgt
    rw [hchar]
    convert hsStar using 2
    apply Fin.ext; exact hpeq

/-- Correctness specification of a comparison algorithm computing all closed repeats of strings of
length `n` over an ordered alphabet of size at most `cap` (`main.tex:231-233`). -/
@[expose] def IsClosedRepeatsAlg (n cap : ℕ)
    (prog : FreeM (LEQuery (Fin n)) (Finset (ℕ × ℕ))) : Prop :=
  ∀ key : Fin n → ℤ, (∀ pos, 1 ≤ key pos ∧ key pos ≤ (cap : ℤ)) →
    prog.eval (LEQuery.keyOracle key) = closedRepeats (List.ofFn key)

/-- Exact reduction lower bound for Theorem 3 (`main.tex:231-249`): when `σ ≤ n / 4` and
`n ≤ σ ^ (d - 1)`, any comparison algorithm computing all closed repeats over an alphabet of size
`3 * σ + 1` makes at least `⌈log₂(σ^{⌊(n - 2σ)/d⌋})⌉` comparisons on a string with `< 2 * d * n`
closed repeats. -/
theorem closedRepeats_lowerBound_exact {d σ n : ℕ} (hd : 2 ≤ d) (hσ : 2 ≤ σ)
    (hn : 4 * d ≤ n) (hσn : σ ≤ n / 4) (hcap : n ≤ σ ^ (d - 1))
    {prog : FreeM (LEQuery (Fin n)) (Finset (ℕ × ℕ))}
    (halg : IsClosedRepeatsAlg n (3 * σ + 1) prog) :
    ∃ key : Fin n → ℤ,
      (∀ pos, 1 ≤ key pos ∧ key pos ≤ 3 * (σ : ℤ) + 1) ∧
      (closedRepeats (List.ofFn key)).card < 2 * d * n ∧
      Nat.clog 2 (σ ^ ((n - 2 * σ) / d)) ≤ prog.countQueries (LEQuery.keyOracle key) := by
  classical
  let n_bar := (n - 2 * σ) / d
  let e : (Fin n_bar → Fin σ) ≃ Fin (σ ^ n_bar) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])
  let encode : (Fin n_bar → Fin σ) → (Fin n_bar → ℤ) := fun f r => 2 * (f r : ℤ) + 2
  let oracles : Fin (σ ^ n_bar) → ({ρ : Type} → LEQuery (Fin n) ρ → ρ) :=
    fun idx => LEQuery.keyOracle (hardString d σ n (encode (e.symm idx)))
  have hpos : 0 < σ ^ n_bar := Nat.pow_pos (by omega)
  have hinj : Function.Injective (fun idx => (withTrace prog).eval (oracles idx)) := by
    intro idx₁ idx₂ htrace
    by_contra hne
    have hfg : e.symm idx₁ ≠ e.symm idx₂ := fun h => hne (e.symm.injective h)
    obtain ⟨k, h, hbounds, ⟨r₀, hr₀⟩, hlin⟩ := exists_dyadic_midpoint hfg
    have hM : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := by positivity
    have hA : (0 : ℤ) < (2 : ℤ) ^ (k + 1) - 1 := by
      have : (2 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := by
        calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
          _ ≤ (2 : ℤ) ^ (k + 1) := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hcomb : ∀ pos : Fin n,
        (2 : ℤ) ^ (k + 1) * hardString d σ n h pos =
          ((2 : ℤ) ^ (k + 1) - 1) * hardString d σ n (encode (e.symm idx₁)) pos +
          1 * hardString d σ n (encode (e.symm idx₂)) pos := by
      intro pos
      dsimp only [hardString]
      split_ifs with h1 h2 hrem h3
      · ring
      · have hlt : (pos.1 - σ) / d < n_bar := by
          change (pos.1 - σ) / d < (n - 2 * σ) / d
          exact Nat.div_lt_of_lt_mul (by omega)
        simpa [encode, one_mul] using hlin ⟨(pos.1 - σ) / d, hlt⟩
      · ring
      · ring
      · ring
    have heval_eq : prog.eval (LEQuery.keyOracle (hardString d σ n h)) =
        prog.eval (oracles idx₁) := by
      refine eval_eq_of_withTrace_eq (fun a b hab => ?_) prog htrace
      simp only [oracles, LEQuery.keyOracle_le] at hab ⊢
      by_cases hu : hardString d σ n (encode (e.symm idx₁)) a ≤
          hardString d σ n (encode (e.symm idx₁)) b
      · have hv : hardString d σ n (encode (e.symm idx₂)) a ≤
            hardString d σ n (encode (e.symm idx₂)) b := by
          simp only [hu, decide_true] at hab
          exact of_decide_eq_true hab.symm
        have hw : hardString d σ n h a ≤ hardString d σ n h b := by
          have ha := hcomb a; have hb := hcomb b; nlinarith
        simp only [hu, hw, decide_true]
      · have hv : ¬ (hardString d σ n (encode (e.symm idx₂)) a ≤
            hardString d σ n (encode (e.symm idx₂)) b) := by
          simp only [hu, decide_false] at hab
          exact of_decide_eq_false hab.symm
        have hw : ¬ (hardString d σ n h a ≤ hardString d σ n h b) := by
          have ha := hcomb a; have hb := hcomb b; nlinarith
        simp only [hu, hw, decide_false]
    have h1_bounds : ∀ r, 1 ≤ encode (e.symm idx₁) r ∧ encode (e.symm idx₁) r ≤ 2 * (σ : ℤ) :=
      fun r => by have := (e.symm idx₁ r).2; dsimp only [encode]; omega
    rw [halg _ (hardString_bounds (by omega) hbounds),
      halg _ (hardString_bounds (by omega) h1_bounds)] at heval_eq
    have h1_cov := (hardString_all_even_iff_covered hd (by omega) (by omega) h1_bounds).mp
      (fun r => by simp [encode])
    rw [← heval_eq] at h1_cov
    have hh_even := (hardString_all_even_iff_covered hd (by omega) (by omega) hbounds).mpr h1_cov
    have := hh_even r₀
    omega
  obtain ⟨idx, hcnt⟩ := FreeM.exists_countQueries_ge_clog 2 LEQuery.cardResponse_le_two
    (withTrace prog) oracles hpos hinj
  rw [countQueries_withTrace] at hcnt
  have h1_bounds : ∀ r, 1 ≤ encode (e.symm idx) r ∧ encode (e.symm idx) r ≤ 2 * (σ : ℤ) :=
    fun r => by have := (e.symm idx r).2; dsimp only [encode]; omega
  exact ⟨hardString d σ n (encode (e.symm idx)),
    hardString_bounds (by omega) h1_bounds,
    card_closedRepeats_hardString_lt hd hσ hn hσn hcap h1_bounds,
    hcnt⟩

/-- Theorem 3 (`\label{thm:lower-bound-alphabet}`, `main.tex:231-249`): for any constant `d ≥ 2`,
every `n ≥ max 20 (4 * max d 3)`, and every `σ ≥ 2` with `σ ^ (d - 1) ≥ n`, any comparison
algorithm computing all closed repeats over an ordered alphabet of size `3 * σ + 1 = Θ(σ)` spends
`Ω(n log₂ n)` comparisons (explicitly `n * Nat.log 2 n ≤ 4 * d' * (d' - 1) * queries` with
`d' = max d 3`) on a string of length `n` containing strictly fewer than `2 * d' * n = O(n)` closed
repeats. -/
theorem thm_lower_bound_alphabet {d : ℕ} (hd : 2 ≤ d) :
    let d' := max d 3
    ∀ {n σ : ℕ}, max 20 (4 * d') ≤ n → 2 ≤ σ → n ≤ σ ^ (d - 1) →
      ∀ prog : FreeM (LEQuery (Fin n)) (Finset (ℕ × ℕ)),
        IsClosedRepeatsAlg n (3 * σ + 1) prog →
        ∃ key : Fin n → ℤ,
          (∀ pos, 1 ≤ key pos ∧ key pos ≤ 3 * (σ : ℤ) + 1) ∧
          (closedRepeats (List.ofFn key)).card < 2 * d' * n ∧
          n * Nat.log 2 n ≤ 4 * d' * (d' - 1) * prog.countQueries (LEQuery.keyOracle key) := by
  intro d' n σ hn hσ hcap prog halg
  set σ' := min σ (n / 4)
  have hσ'_le_σ : σ' ≤ σ := min_le_left _ _
  have hσ'_le_n4 : σ' ≤ n / 4 := min_le_right _ _
  have hσ'_ge2 : 2 ≤ σ' := by omega
  have hd'_ge2 : 2 ≤ d' := by omega
  have hcap' : n ≤ σ' ^ (d' - 1) := by
    by_cases hle : σ ≤ n / 4
    · have hσ'_eq : σ' = σ := min_eq_left hle
      rw [hσ'_eq]
      exact hcap.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · have hσ'_eq : σ' = n / 4 := min_eq_right (Nat.le_of_not_ge hle)
      rw [hσ'_eq]
      have hsq : n ≤ (n / 4) ^ 2 := by
        have hq : 5 ≤ n / 4 := by omega
        have hrem : n ≤ 4 * (n / 4) + 3 := by omega
        nlinarith
      exact hsq.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have halg' : IsClosedRepeatsAlg n (3 * σ' + 1) prog := fun key hkey =>
    halg key fun pos => ⟨(hkey pos).1, by have := (hkey pos).2; omega⟩
  obtain ⟨key, hkey_bounds, hcard, hclog⟩ :=
    closedRepeats_lowerBound_exact hd'_ge2 hσ'_ge2 (by omega) hσ'_le_n4 hcap' halg'
  refine ⟨key, fun pos => ⟨(hkey_bounds pos).1, by have := (hkey_bounds pos).2; omega⟩, hcard, ?_⟩
  let n_bar := (n - 2 * σ') / d'
  have hnbar_mul : n ≤ 4 * d' * n_bar := by
    have hdm : d' * n_bar + (n - 2 * σ') % d' = n - 2 * σ' := Nat.div_add_mod (n - 2 * σ') d'
    have hmod : (n - 2 * σ') % d' < d' := Nat.mod_lt (n - 2 * σ') (by omega)
    have h2σ : 2 * σ' ≤ n / 2 := by omega
    have h4d : 4 * d' ≤ n := by omega
    have hrem : n - 2 * σ' ≤ d' * n_bar + (d' - 1) := by omega
    have hsub_ge : n ≤ 2 * (n - 2 * σ') := by omega
    nlinarith
  -- Pure `ℕ` exponent bound: `n_bar * Nat.log 2 n ≤ (d' - 1) * Nat.clog 2 (σ' ^ n_bar)`
  have hlog_step : n_bar * Nat.log 2 n ≤ (d' - 1) * Nat.clog 2 (σ' ^ n_bar) := by
    have hpow : 2 ^ (n_bar * Nat.log 2 n) ≤ 2 ^ ((d' - 1) * Nat.clog 2 (σ' ^ n_bar)) := by
      calc 2 ^ (n_bar * Nat.log 2 n)
          = (2 ^ Nat.log 2 n) ^ n_bar := by rw [Nat.mul_comm, pow_mul]
        _ ≤ n ^ n_bar := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) n_bar
        _ ≤ (σ' ^ (d' - 1)) ^ n_bar := Nat.pow_le_pow_left hcap' n_bar
        _ = (σ' ^ n_bar) ^ (d' - 1) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ ≤ (2 ^ Nat.clog 2 (σ' ^ n_bar)) ^ (d' - 1) :=
            Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) _) (d' - 1)
        _ = 2 ^ ((d' - 1) * Nat.clog 2 (σ' ^ n_bar)) := by rw [← pow_mul, Nat.mul_comm]
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  calc n * Nat.log 2 n
      ≤ (4 * d' * n_bar) * Nat.log 2 n := Nat.mul_le_mul_right _ hnbar_mul
    _ = 4 * d' * (n_bar * Nat.log 2 n) := by ring
    _ ≤ 4 * d' * ((d' - 1) * Nat.clog 2 (σ' ^ n_bar)) := Nat.mul_le_mul_left _ hlog_step
    _ = 4 * d' * (d' - 1) * Nat.clog 2 (σ' ^ n_bar) := by ring
    _ ≤ 4 * d' * (d' - 1) * prog.countQueries (LEQuery.keyOracle key) :=
        Nat.mul_le_mul_left _ hclog

end ClosedRepeatsLowerBound

end Papers.arxiv_2410_00209
