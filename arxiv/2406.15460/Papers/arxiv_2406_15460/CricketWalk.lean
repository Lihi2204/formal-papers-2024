module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Engaging Students Through
   Math Competitions", arXiv:2406.15460 (v1), https://arxiv.org/abs/2406.15460v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Fin.Tuple.Basic

/-!
# 2022 AMC 8 Problem 25: Cricket Random Walk on Four Leaves

This module formalizes 2022 AMC 8 Problem 25 (created by Silva Chang), as presented in Béla
Bajnok's *Engaging Students Through Math Competitions* (`arXiv:2406.15460v1`, lines 68–80 and
Figure 1 `RicardoCricket.pdf`).

A cricket hops among four leaves, at each turn hopping uniformly at random to one of the other three
leaves. We formalize both the Markov-chain (`PMF`) recursion approach and the combinatorial
trajectory-counting (`Finset`) approach, proving that after four hops the cricket returns to its
starting leaf with probability $7 / 27$.

## Main declarations

- `Papers.arxiv_2406_15460.cricketStep`: one-step uniform transition `PMF` on the $3$ leaves
  other than the current leaf `u` on any $4$-element leaf set `V`.
- `Papers.arxiv_2406_15460.cricketStep_apply`, `cricketStep_apply_self`, `cricketStep_apply_ne`,
  `support_cricketStep`: evaluation and support API for `cricketStep`.
- `Papers.arxiv_2406_15460.cricketWalk`: $n$-step `PMF` distribution of the cricket walk
  starting from `start`, with `@[simp]` unfolding lemmas `cricketWalk_zero` and `cricketWalk_succ`.
- `Papers.arxiv_2406_15460.returnProb`, `returnProb_zero`, `returnProb_succ`, `returnProb_eq`:
  real-valued $n$-step return probability, its one-step linear recursion
  $p_{n+1} = (1 - p_n) / 3$, and its closed-form formula $p_n = (1 + 3 (-1/3)^n) / 4$.
- `Papers.arxiv_2406_15460.amc8_cricket_four_hops`, `cricketWalk_four_self_ennreal`,
  `amc8_cricket_four_hops_fin_four`, `cricketWalk_four_self_fin_four`: proof that the $4$-step
  return probability equals $7 / 27$ (both in `ℝ` and in `ℝ≥0∞`, and specialized to `Fin 4`).
- `Papers.arxiv_2406_15460.hopTrajectories`, `hopTrajectories_card`,
  `hopTrajectories_four_return_prob`, `cricketWalk_fin_four_eq_card_div`: combinatorial counting of
  valid $n$-hop trajectories on `Fin 4` (cardinality $3^n$, $21 / 81 = 7 / 27$ returning at step
  $4$) and bridge to `cricketWalk`.

## Source correspondence

- `main.tex` (lines 68–80) and Figure 1 (`RicardoCricket.pdf`),
  `arXiv:2406.15460v1`: 2022 AMC 8 Problem 25 (four leaves and a cricket).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2406_15460

section MarkovWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One-step transition distribution of the cricket walk on a $4$-leaf set `V`: from leaf `u`,
the cricket hops uniformly at random to one of the $3$ other leaves `Finset.univ.erase u`. -/
noncomputable def cricketStep (hcard : Fintype.card V = 4) (u : V) : PMF V :=
  PMF.ofFinset (fun v ↦ if v ∈ Finset.univ.erase u then (3 : ℝ≥0∞)⁻¹ else 0)
    (Finset.univ.erase u)
    (by
      have h3 : (Finset.univ.erase u).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
      rw [Finset.sum_congr rfl fun v hv ↦ ite_eq_left hv, Finset.sum_const, h3, nsmul_eq_mul,
        Nat.cast_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
    (fun v hv ↦ ite_eq_right hv)

/-- Pointwise evaluation of `cricketStep` at any pair of leaves. -/
theorem cricketStep_apply (hcard : Fintype.card V = 4) (u v : V) :
    cricketStep hcard u v = if v = u then 0 else (3 : ℝ≥0∞)⁻¹ := by
  rw [cricketStep, PMF.ofFinset_apply]
  by_cases huv : v = u
  · subst huv
    simp
  · have hmem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ v⟩
    rw [ite_eq_left hmem, ite_eq_right huv]

/-- Staying on the same leaf has probability `0` under `cricketStep`. -/
@[simp]
theorem cricketStep_apply_self (hcard : Fintype.card V = 4) (u : V) :
    cricketStep hcard u u = 0 := by
  rw [cricketStep_apply, ite_eq_left rfl]

/-- Hopping from `u` to any distinct leaf `v ≠ u` has probability `3⁻¹` under `cricketStep`. -/
@[simp]
theorem cricketStep_apply_ne (hcard : Fintype.card V = 4) {u v : V} (huv : v ≠ u) :
    cricketStep hcard u v = (3 : ℝ≥0∞)⁻¹ := by
  rw [cricketStep_apply, ite_eq_right huv]

/-- The support of `cricketStep hcard u` is the set of all leaves other than `u`. -/
theorem support_cricketStep (hcard : Fintype.card V = 4) (u : V) :
    (cricketStep hcard u).support = ↑(Finset.univ.erase u) := by
  ext v
  simp only [PMF.mem_support_iff, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases huv : v = u
  · subst huv
    simp
  · simp [huv]

/-- Distribution of the cricket's position after `n` hops on a $4$-leaf set `V` starting from
leaf `start`. -/
noncomputable def cricketWalk (hcard : Fintype.card V = 4) (start : V) : ℕ → PMF V
  | 0 => PMF.pure start
  | n + 1 => (cricketWalk hcard start n).bind (cricketStep hcard)

/-- After `0` hops, the cricket is at `start` with probability `1`. -/
@[simp]
theorem cricketWalk_zero (hcard : Fintype.card V = 4) (start : V) :
    cricketWalk hcard start 0 = PMF.pure start :=
  rfl

/-- After `n + 1` hops, the cricket's distribution is obtained by binding `cricketStep` to its
distribution after `n` hops. -/
@[simp]
theorem cricketWalk_succ (hcard : Fintype.card V = 4) (start : V) (n : ℕ) :
    cricketWalk hcard start (n + 1) = (cricketWalk hcard start n).bind (cricketStep hcard) :=
  rfl

/-- Real-valued probability that the cricket is at its starting leaf `start` after `n` hops. -/
noncomputable def returnProb (hcard : Fintype.card V = 4) (start : V) (n : ℕ) : ℝ :=
  (cricketWalk hcard start n start).toReal

/-- After `0` hops, the return probability is `1`. -/
@[simp]
theorem returnProb_zero (hcard : Fintype.card V = 4) (start : V) :
    returnProb hcard start 0 = 1 := by
  simp [returnProb]

/-- One-step recursion for the return probability: at step `n + 1`, the cricket returns to `start`
iff it was at one of the other $3$ leaves at step `n` and hops to `start` with probability
`1 / 3`. -/
theorem returnProb_succ (hcard : Fintype.card V = 4) (start : V) (n : ℕ) :
    returnProb hcard start (n + 1) = (1 - returnProb hcard start n) / 3 := by
  set p : PMF V := cricketWalk hcard start n
  have hstep : cricketWalk hcard start (n + 1) start =
      (∑ u ∈ Finset.univ.erase start, p u) * (3 : ℝ≥0∞)⁻¹ := by
    rw [cricketWalk_succ, PMF.bind_apply, tsum_fintype,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ start)]
    rw [cricketStep_apply_self hcard start, mul_zero, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [cricketStep_apply_ne hcard (Finset.mem_erase.mp hu).1.symm]
  have huniv : ∑ u : V, p u = 1 := (tsum_fintype p).symm.trans p.tsum_coe
  have htot : p start + ∑ u ∈ Finset.univ.erase start, p u = 1 := by
    rw [Finset.add_sum_erase Finset.univ p (Finset.mem_univ start), huniv]
  have hsum_ne_top : ∑ u ∈ Finset.univ.erase start, p u ≠ ⊤ := by
    have hle : ∑ u ∈ Finset.univ.erase start, p u ≤ 1 := by
      rw [← htot]
      exact le_add_self
    exact (lt_of_le_of_lt hle ENNReal.one_lt_top).ne
  have hreal_tot : (p start).toReal + (∑ u ∈ Finset.univ.erase start, p u).toReal = 1 := by
    rw [← ENNReal.toReal_add (p.apply_ne_top start) hsum_ne_top, htot, ENNReal.toReal_one]
  rw [returnProb, hstep, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hsub : (∑ u ∈ Finset.univ.erase start, p u).toReal = 1 - returnProb hcard start n := by
    rw [returnProb]
    linarith
  rw [hsub]
  norm_num
  ring

/-- Closed-form return probability after `n` hops:
`returnProb hcard start n = (1 + 3 * (-1 / 3 : ℝ) ^ n) / 4`. -/
theorem returnProb_eq (hcard : Fintype.card V = 4) (start : V) (n : ℕ) :
    returnProb hcard start n = (1 + 3 * (-1 / 3 : ℝ) ^ n) / 4 := by
  induction n with
  | zero =>
    rw [returnProb_zero]
    norm_num
  | succ n ih =>
    rw [returnProb_succ, ih, pow_succ']
    ring

/-- Solution to 2022 AMC 8 Problem 25 (real-valued probability): after `4` hops on `4` leaves,
the cricket returns to its starting leaf with probability `7 / 27`. -/
theorem amc8_cricket_four_hops (hcard : Fintype.card V = 4) (start : V) :
    returnProb hcard start 4 = 7 / 27 := by
  rw [returnProb_eq]
  norm_num

/-- Solution to 2022 AMC 8 Problem 25 (`ℝ≥0∞`-valued `PMF` mass): after `4` hops on `4` leaves,
the probability mass of returning to the starting leaf is `7 / 27`. -/
theorem cricketWalk_four_self_ennreal (hcard : Fintype.card V = 4) (start : V) :
    cricketWalk hcard start 4 start = 7 / 27 := by
  rw [← ENNReal.ofReal_toReal ((cricketWalk hcard start 4).apply_ne_top start)]
  change ENNReal.ofReal (returnProb hcard start 4) = 7 / 27
  rw [amc8_cricket_four_hops hcard start, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end MarkovWalk

section FinFourTrajectories

/-- Specialization of `amc8_cricket_four_hops` to the canonical `4`-leaf type `Fin 4`. -/
theorem amc8_cricket_four_hops_fin_four (start : Fin 4) :
    returnProb (Fintype.card_fin 4) start 4 = 7 / 27 :=
  amc8_cricket_four_hops (Fintype.card_fin 4) start

/-- Specialization of `cricketWalk_four_self_ennreal` to the canonical `4`-leaf type `Fin 4`. -/
theorem cricketWalk_four_self_fin_four (start : Fin 4) :
    cricketWalk (Fintype.card_fin 4) start 4 start = 7 / 27 :=
  cricketWalk_four_self_ennreal (Fintype.card_fin 4) start

/-- Finset of all valid `n`-hop trajectories on `Fin 4` starting at `start`, where each hop
moves to a strictly different leaf (`f k.succ ≠ f k.castSucc`). -/
def hopTrajectories (start : Fin 4) (n : ℕ) : Finset (Fin (n + 1) → Fin 4) :=
  Finset.univ.filter fun f ↦ f 0 = start ∧ ∀ k : Fin n, f k.succ ≠ f k.castSucc

private lemma snoc_mem_hopTrajectories_iff (start : Fin 4) (n : ℕ)
    (f : Fin (n + 1) → Fin 4) (v : Fin 4) :
    Fin.snoc f v ∈ hopTrajectories start (n + 1) ↔
      f ∈ hopTrajectories start n ∧ v ≠ f (Fin.last n) := by
  simp only [hopTrajectories, Finset.mem_filter, Finset.mem_univ, true_and]
  let g : Fin (n + 2) → Fin 4 := Fin.snoc f v
  have hg0 : g 0 = f 0 := by simp [g]
  have hforall : (∀ k : Fin (n + 1), g k.succ ≠ g k.castSucc) ↔
      (∀ j : Fin n, f j.succ ≠ f j.castSucc) ∧ v ≠ f (Fin.last n) := by
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, ?_⟩
      · have hj := h j.castSucc
        dsimp only [g] at hj
        rwa [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc] at hj
      · have hlast := h (Fin.last n)
        dsimp only [g] at hlast
        rwa [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc] at hlast
    · rintro ⟨h1, h2⟩ k
      induction k using Fin.lastCases with
      | cast j =>
        dsimp only [g]
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h1 j
      | last =>
        dsimp only [g]
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact h2
  change g 0 = start ∧ (∀ k : Fin (n + 1), g k.succ ≠ g k.castSucc) ↔ _
  rw [hg0, hforall, and_assoc]

private lemma hopTrajectories_zero (start : Fin 4) :
    hopTrajectories start 0 = {fun _ : Fin 1 ↦ start} := by
  ext f
  simp only [hopTrajectories, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hf
    funext i
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    exact hf.1
  · rintro rfl
    exact ⟨rfl, fun k ↦ Fin.elim0 k⟩

/-- The number of valid `n`-hop trajectories on `Fin 4` starting at `start` is `3 ^ n`. -/
theorem hopTrajectories_card (start : Fin 4) (n : ℕ) :
    (hopTrajectories start n).card = 3 ^ n := by
  induction n with
  | zero =>
    rw [hopTrajectories_zero, Finset.card_singleton, pow_zero]
  | succ n ih =>
    have hbij : ((hopTrajectories start n).sigma
        fun f ↦ Finset.univ.erase (f (Fin.last n))).card =
        (hopTrajectories start (n + 1)).card := by
      refine Finset.card_bij (fun p _ ↦ Fin.snoc p.1 p.2) ?_ ?_ ?_
      · rintro ⟨f, v⟩ hp
        rw [Finset.mem_sigma, Finset.mem_erase] at hp
        exact (snoc_mem_hopTrajectories_iff start n f v).mpr ⟨hp.1, hp.2.1⟩
      · rintro ⟨f₁, v₁⟩ _ ⟨f₂, v₂⟩ _ heq
        obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.mp heq
        rfl
      · intro g hg
        refine ⟨⟨Fin.init g, g (Fin.last (n + 1))⟩, ?_, Fin.snoc_init_self g⟩
        have hsnoc : Fin.snoc (Fin.init g) (g (Fin.last (n + 1))) ∈
            hopTrajectories start (n + 1) := by
          rwa [Fin.snoc_init_self]
        obtain ⟨hf, hv⟩ := (snoc_mem_hopTrajectories_iff start n _ _).mp hsnoc
        exact Finset.mem_sigma.mpr ⟨hf, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩⟩
    rw [← hbij, Finset.card_sigma]
    have hconst : ∀ f ∈ hopTrajectories start n,
        (Finset.univ.erase (f (Fin.last n))).card = 3 := by
      intro f _
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ih]
    simp [mul_comm, pow_succ']

private lemma hopTrajectories_filter_last_succ_card (start w : Fin 4) (n : ℕ) :
    ((hopTrajectories start (n + 1)).filter (fun g ↦ g (Fin.last (n + 1)) = w)).card =
      ((hopTrajectories start n).filter (fun f ↦ f (Fin.last n) ≠ w)).card := by
  refine Finset.card_bij (fun g _ ↦ Fin.init g) ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter] at hg ⊢
    have hsnoc : Fin.snoc (Fin.init g) w ∈ hopTrajectories start (n + 1) := by
      rw [← hg.2, Fin.snoc_init_self]
      exact hg.1
    obtain ⟨hf, hne⟩ := (snoc_mem_hopTrajectories_iff start n (Fin.init g) w).mp hsnoc
    exact ⟨hf, hne.symm⟩
  · intro g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_filter] at hg₁ hg₂
    rw [← Fin.snoc_init_self g₁, ← Fin.snoc_init_self g₂, heq, hg₁.2, hg₂.2]
  · intro f hf
    rw [Finset.mem_filter] at hf
    refine ⟨Fin.snoc f w, ?_, by simp⟩
    rw [Finset.mem_filter, Fin.snoc_last]
    exact ⟨(snoc_mem_hopTrajectories_iff start n f w).mpr ⟨hf.1, hf.2.symm⟩, rfl⟩

private lemma hopTrajectories_filter_last_succ_add (start w : Fin 4) (n : ℕ) :
    ((hopTrajectories start (n + 1)).filter (fun g ↦ g (Fin.last (n + 1)) = w)).card +
      ((hopTrajectories start n).filter (fun f ↦ f (Fin.last n) = w)).card = 3 ^ n := by
  rw [hopTrajectories_filter_last_succ_card, add_comm,
    Finset.card_filter_add_card_filter_not, hopTrajectories_card]

private lemma hopTrajectories_filter_last_zero_card (start : Fin 4) :
    ((hopTrajectories start 0).filter (fun f ↦ f (Fin.last 0) = start)).card = 1 := by
  have hset : (hopTrajectories start 0).filter (fun f ↦ f (Fin.last 0) = start) =
      {fun _ : Fin 1 ↦ start} := by
    rw [hopTrajectories_zero]
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hf, _⟩ ↦ hf, fun hf ↦ ⟨hf, hf ▸ rfl⟩⟩
  rw [hset, Finset.card_singleton]

/-- Combinatorial trajectory-counting solution to 2022 AMC 8 Problem 25: out of the `3 ^ 4 = 81`
valid `4`-hop trajectories on `Fin 4` starting at `start`, `21` return to `start`, giving
rational return probability `21 / 81 = 7 / 27`. -/
theorem hopTrajectories_four_return_prob (start : Fin 4) :
    (((hopTrajectories start 4).filter (fun f ↦ f 4 = start)).card : ℚ) /
      (hopTrajectories start 4).card = 7 / 27 := by
  let c : ℕ → ℕ := fun n ↦
    ((hopTrajectories start n).filter (fun f ↦ f (Fin.last n) = start)).card
  have hc0 : c 0 = 1 := hopTrajectories_filter_last_zero_card start
  have hsucc : ∀ n, c (n + 1) = 3 ^ n - c n :=
    fun n ↦ Nat.eq_sub_of_add_eq (hopTrajectories_filter_last_succ_add start start n)
  have hc1 : c 1 = 0 := by change c (0 + 1) = 0; rw [hsucc 0, hc0]; norm_num
  have hc2 : c 2 = 3 := by change c (1 + 1) = 3; rw [hsucc 1, hc1]; norm_num
  have hc3 : c 3 = 6 := by change c (2 + 1) = 6; rw [hsucc 2, hc2]; norm_num
  have hc4 : c 4 = 21 := by change c (3 + 1) = 21; rw [hsucc 3, hc3]; norm_num
  have hfilter4 : ((hopTrajectories start 4).filter (fun f ↦ f 4 = start)).card = 21 := hc4
  rw [hfilter4, hopTrajectories_card]
  norm_num

/-- Bridge between the Markov-chain distribution `cricketWalk` on `Fin 4` and trajectory counting
via `hopTrajectories`: for every `n` and `v`, the probability `cricketWalk _ start n v` equals
the fraction of valid `n`-hop trajectories from `start` that end at `v`. -/
theorem cricketWalk_fin_four_eq_card_div (start v : Fin 4) (n : ℕ) :
    cricketWalk (Fintype.card_fin 4) start n v =
      (((hopTrajectories start n).filter
        (fun f ↦ f (Fin.last n) = v)).card : ℝ≥0∞) / 3 ^ n := by
  induction n generalizing v with
  | zero =>
    rw [cricketWalk_zero, PMF.pure_apply, pow_zero, div_one]
    by_cases hv : v = start
    · subst hv
      rw [ite_eq_left rfl, hopTrajectories_filter_last_zero_card, Nat.cast_one]
    · rw [ite_eq_right hv]
      have hempty : (hopTrajectories start 0).filter (fun f ↦ f (Fin.last 0) = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro f hf hfv
        rw [hopTrajectories, Finset.mem_filter] at hf
        have h0 : f (Fin.last 0) = f 0 := rfl
        exact hv (hfv ▸ h0 ▸ hf.2.1)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  | succ n ih =>
    rw [cricketWalk_succ, PMF.bind_apply, tsum_fintype,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
      cricketStep_apply_self, mul_zero, zero_add]
    have hsum_eq : ∑ u ∈ Finset.univ.erase v,
        cricketWalk (Fintype.card_fin 4) start n u * cricketStep (Fintype.card_fin 4) u v =
        (((∑ u ∈ Finset.univ.erase v,
          ((hopTrajectories start n).filter
            (fun f ↦ f (Fin.last n) = u)).card) : ℕ) : ℝ≥0∞) *
          (3 ^ (n + 1) : ℝ≥0∞)⁻¹ := by
      have hterm : ∀ u ∈ Finset.univ.erase v,
          cricketWalk (Fintype.card_fin 4) start n u * cricketStep (Fintype.card_fin 4) u v =
            (((hopTrajectories start n).filter
              (fun f ↦ f (Fin.last n) = u)).card : ℝ≥0∞) * (3 ^ (n + 1) : ℝ≥0∞)⁻¹ := by
        intro u hu
        rw [ih u, cricketStep_apply_ne _ (Finset.mem_erase.mp hu).1.symm, div_eq_mul_inv,
          mul_assoc, pow_succ, ENNReal.mul_inv (by simp) (by simp)]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum]
    have hpart : (hopTrajectories start n).filter (fun f ↦ f (Fin.last n) ≠ v) =
        (Finset.univ.erase v).biUnion
          (fun u ↦ (hopTrajectories start n).filter (fun f ↦ f (Fin.last n) = u)) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase]
      constructor
      · rintro ⟨hf, hfv⟩
        exact ⟨f (Fin.last n), ⟨hfv, Finset.mem_univ _⟩, hf, rfl⟩
      · rintro ⟨u, ⟨huv, _⟩, hf, rfl⟩
        exact ⟨hf, huv⟩
    have hdisj : Set.PairwiseDisjoint ↑(Finset.univ.erase v)
        (fun u ↦ (hopTrajectories start n).filter (fun f ↦ f (Fin.last n) = u)) := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro f _ h1 h2
      exact hne (h1.symm.trans h2)
    rw [hsum_eq, ← Finset.card_biUnion hdisj, ← hpart, ← hopTrajectories_filter_last_succ_card,
      div_eq_mul_inv]

end FinFourTrajectories

end Papers.arxiv_2406_15460
