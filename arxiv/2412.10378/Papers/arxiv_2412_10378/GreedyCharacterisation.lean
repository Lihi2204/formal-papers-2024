module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vorashil Farzaliyev, "Expansions of real
   numbers in non-integer bases and charaterisation of Lazy expansion of 1", arXiv:2412.10378
   (v1), https://arxiv.org/abs/2412.10378v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10378.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Recursive Digit Characterizations and Characterization of Greedy and Unique Expansions of 1

Formalization of the recursive digit formulas for lazy and greedy $\beta$-expansions
(Chapter 4, Definitions 4.2–4.4) and the characterizations of greedy and unique $\beta$-expansions
of $1$ (Chapter 5, Lemmas 5.1–5.4 and Theorem 5.1 [Theorem 1]) from Farzaliyev
(`arXiv:2412.10378v1`).

## Main declarations

* `isLazyExpansion_iff_digit_formula`, `isGreedyExpansion_iff_digit_formula`: recursive digit
  characterizations of lazy and greedy $\beta$-expansions.
* `lemma5_1_a`, `lemma5_1_b`: tail-sum characterizations (`Lemma 5.1` / `Lemma 1`) of greedy and
  lazy expansions.
* `lemma5_2_a`, `lemma5_2_b`: lexicographic shift inequalities (`Lemma 5.2` / `Lemma 2`) for
  greedy and unique expansions of $x \ge 1$.
* `lemma5_3`: sufficient condition (`Lemma 5.3`) for a sequence dominated lexicographically at
  zeros by an expansion of $x \le 1$ to be greedy.
* `lemma5_4_a`, `lemma5_4_b`: sufficient lexicographic shift conditions (`Lemma 5.4` / `Lemma 4`)
  for greedy and lazy expansions of $x \le 1$.
* `theorem5_1_a`, `theorem5_1_b`: characterizations (`Theorem 5.1` / `Theorem 1`) of greedy and
  unique $\beta$-expansions of $1$.

## Source correspondence

* `main.tex` (`arXiv:2412.10378v1`):
  * Chapter 4, Definitions 4.2–4.4 (lines 626–667) — `isLazyExpansion_iff_digit_formula`,
    `isGreedyExpansion_iff_digit_formula`.
  * Chapter 5, Lemma 5.1 `[Lemma 1]` (lines 670–751) — `lemma5_1_a`, `lemma5_1_b`.
  * Chapter 5, Lemma 5.2 `[Lemma 2]` (lines 753–871) — `lemma5_2_a`, `lemma5_2_b`.
  * Chapter 5, Lemma 5.3 (lines 872–992) — `lemma5_3`.
  * Chapter 5, Lemma 5.4 `[Lemma 4]` (lines 993–1021) — `lemma5_4_a`, `lemma5_4_b`.
  * Chapter 5, Theorem 5.1 `[Theorem 1]` (lines 1022–1044) — `theorem5_1_a`,
    `theorem5_1_b_only_if`, `theorem5_1_b`, `theorem5_1_b_counterexample`.

## Formalization Notes

* **Chapter 5, Theorem 5.1(b) `[Theorem 1(b)]` (`main.tex` lines 1028–1031 and 1043 of
  `arXiv:2412.10378v1`)**: The source states that an expansion $(a_i)$ of $1$ is unique if and
  only if $(1 - a_{k+i}) <_L (a_i)$ whenever $a_k = 1$, and in the $(\Leftarrow)$ proof cites
  Lemma 5.4(b) `[Lemma 10.4(b)]` (which only establishes that $(a_i)$ is lazy, not greedy).
  Without also requiring $(a_{m+i}) <_L (a_i)$ whenever $a_m = 0$, the $(\Leftarrow)$ direction
  does not hold: for the Tribonacci base $\beta \in (1, 2)$ solving $\beta^3 = \beta^2 + \beta + 1$
  and the periodic sequence $a = (1, 1, 0)^\infty$, we have $\mathrm{evalBeta}\,\beta\,a = 1$
  and $(1 - a_{k+1+i})_{i \ge 0} <_L a$ whenever $a_k = 1$, yet $(1, 1, 1, 0, 0, 0, \dots)$ is a
  second expansion of $1$ (`theorem5_1_b_counterexample`). Including both shift conditions yields
  the sharp equivalence (`theorem5_1_b`).
-/

@[expose] public section

namespace Papers.arxiv_2412_10378

/-! ### Helper lemmas for prefix-digit-tail decompositions, splicing, and greedy existence -/

private theorem ite_then {P : Prop} [Decidable P] {α : Type*} (a b : α) (h : P) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private theorem ite_else {P : Prop} [Decidable P] {α : Type*} (a b : α) (h : ¬ P) :
    (if P then a else b) = b := by
  split_ifs
  rfl

private theorem fin2_zero_cast : ((0 : Fin 2) : ℝ) = 0 := by norm_num

private theorem fin2_one_cast : ((1 : Fin 2) : ℝ) = 1 := by norm_num

private theorem inv_pow_succ_pos {β : ℝ} (hβ : 1 < β) (n : ℕ) : 0 < (β ^ (n + 1))⁻¹ :=
  inv_pos.mpr (pow_pos (by linarith) _)

private theorem one_le_inv_sub_one {β : ℝ} (hβ : 1 < β) (hβ2 : β ≤ 2) : 1 ≤ 1 / (β - 1) := by
  rw [le_div_iff₀ (sub_pos.mpr hβ)]
  linarith

private theorem inv_pow_mul_cancel {β : ℝ} (hβ : 1 < β) (n : ℕ) (z : ℝ) :
    (β ^ n)⁻¹ * (β ^ n * z) = z := by
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by linarith)), one_mul]

private theorem evalBeta_eq_prefix_add_digit_add_tail {β : ℝ} (hβ : 1 < β)
    (a : ℕ → Fin 2) (i : ℕ) :
    evalBeta β a =
      (∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) +
        (a i : ℝ) * (β ^ (i + 1))⁻¹ +
        (β ^ (i + 1))⁻¹ * evalBeta β (fun n ↦ a (i + 1 + n)) := by
  rw [evalBeta_eq_add_tail hβ a (i + 1), Finset.sum_range_succ]

private def spliceSeq (a : ℕ → Fin 2) (i : ℕ) (d : Fin 2) (c : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if n < i then a n else if n = i then d else c (n - (i + 1))

private theorem evalBeta_spliceSeq {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) (i : ℕ) (d : Fin 2)
    (c : ℕ → Fin 2) :
    evalBeta β (spliceSeq a i d c) =
      (∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) +
        (d : ℝ) * (β ^ (i + 1))⁻¹ +
        (β ^ (i + 1))⁻¹ * evalBeta β c := by
  rw [evalBeta_eq_prefix_add_digit_add_tail hβ (spliceSeq a i d c) i]
  have h1 : (∑ j ∈ Finset.range i, (spliceSeq a i d c j : ℝ) * (β ^ (j + 1))⁻¹) =
      ∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹ :=
    Finset.sum_congr rfl fun j hj ↦ by
      dsimp [spliceSeq]; rw [ite_then _ _ (Finset.mem_range.mp hj)]
  have h2 : spliceSeq a i d c i = d := by
    dsimp [spliceSeq]; rw [ite_else _ _ (Nat.lt_irrefl i), ite_then _ _ rfl]
  have h3 : (fun n ↦ spliceSeq a i d c (i + 1 + n)) = c := by
    ext n; dsimp [spliceSeq]
    rw [ite_else _ _ (by omega : ¬ i + 1 + n < i), ite_else _ _ (by omega : i + 1 + n ≠ i)]
    have hidx : i + 1 + n - (i + 1) = n := by omega
    rw [hidx]
  rw [h1, h2, h3]

private theorem spliceSeq_lexLt_of_zero_lt_one {a : ℕ → Fin 2} {i : ℕ} (hai : a i = 0)
    (c : ℕ → Fin 2) : lexLt a (spliceSeq a i 1 c) := by
  rw [lexLt_iff]
  refine ⟨i, fun j hj ↦ ?_, ?_⟩
  · dsimp [spliceSeq]; rw [ite_then _ _ hj]
  · dsimp [spliceSeq]; rw [ite_else _ _ (Nat.lt_irrefl i), ite_then _ _ rfl, hai]; decide

private noncomputable def greedyState (β y : ℝ) : ℕ → ℝ × Fin 2
  | 0 => (y, if β⁻¹ ≤ y then 1 else 0)
  | n + 1 =>
    let r := β * (greedyState β y n).1 - ((greedyState β y n).2 : ℝ)
    (r, if β⁻¹ ≤ r then 1 else 0)

private theorem greedyState_mem_Icc {β y : ℝ} (hβ : 1 < β) (hβ2 : β ≤ 2)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / (β - 1)) (n : ℕ) :
    0 ≤ (greedyState β y n).1 ∧ (greedyState β y n).1 ≤ 1 / (β - 1) := by
  have hβ0 : 0 < β := by linarith
  have hβsub : 0 < β - 1 := sub_pos.mpr hβ
  induction n with
  | zero => exact ⟨hy0, hy1⟩
  | succ n ih =>
    have hrec : (greedyState β y (n + 1)).1 =
        β * (greedyState β y n).1 - ((greedyState β y n).2 : ℝ) := rfl
    have hdigit : (greedyState β y n).2 =
        if β⁻¹ ≤ (greedyState β y n).1 then 1 else 0 := by cases n <;> rfl
    rw [hrec, hdigit]
    by_cases h : β⁻¹ ≤ (greedyState β y n).1
    · rw [ite_then _ _ h, fin2_one_cast]
      have h1 : 1 ≤ β * (greedyState β y n).1 := by
        calc (1 : ℝ) = β * β⁻¹ := (mul_inv_cancel₀ hβ0.ne').symm
          _ ≤ β * (greedyState β y n).1 := mul_le_mul_of_nonneg_left h hβ0.le
      have h2 : β * (greedyState β y n).1 ≤ β * (1 / (β - 1)) :=
        mul_le_mul_of_nonneg_left ih.2 hβ0.le
      have h3 : β * (1 / (β - 1)) - 1 = 1 / (β - 1) := by field_simp; ring
      exact ⟨by linarith, by linarith⟩
    · rw [ite_else _ _ h, fin2_zero_cast, sub_zero]
      push Not at h
      have h1 : β * (greedyState β y n).1 ≤ 1 := by
        calc β * (greedyState β y n).1 ≤ β * β⁻¹ := mul_le_mul_of_nonneg_left h.le hβ0.le
          _ = 1 := mul_inv_cancel₀ hβ0.ne'
      exact ⟨mul_nonneg hβ0.le ih.1, h1.trans (one_le_inv_sub_one hβ hβ2)⟩

private theorem greedyState_partial_sum {β y : ℝ} (hβ : 1 < β) (N : ℕ) :
    y = (∑ n ∈ Finset.range N, ((greedyState β y n).2 : ℝ) * (β ^ (n + 1))⁻¹) +
      (β ^ N)⁻¹ * (greedyState β y N).1 := by
  have hβ0 : β ≠ 0 := by linarith
  induction N with
  | zero => simp [greedyState]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hrec : (greedyState β y (N + 1)).1 =
        β * (greedyState β y N).1 - ((greedyState β y N).2 : ℝ) := rfl
    have hcancel : (β⁻¹ * (β ^ N)⁻¹) * (β * (greedyState β y N).1) =
        (β ^ N)⁻¹ * (greedyState β y N).1 := by
      calc (β⁻¹ * (β ^ N)⁻¹) * (β * (greedyState β y N).1)
          = (β⁻¹ * β) * ((β ^ N)⁻¹ * (greedyState β y N).1) := by ring
        _ = (β ^ N)⁻¹ * (greedyState β y N).1 := by rw [inv_mul_cancel₀ hβ0, one_mul]
    have hstep : (β ^ N)⁻¹ * (greedyState β y N).1 =
        ((greedyState β y N).2 : ℝ) * (β ^ (N + 1))⁻¹ +
          (β ^ (N + 1))⁻¹ * (greedyState β y (N + 1)).1 := by
      rw [hrec, pow_succ', mul_inv]
      calc (β ^ N)⁻¹ * (greedyState β y N).1
          = (β⁻¹ * (β ^ N)⁻¹) * (β * (greedyState β y N).1) := hcancel.symm
        _ = ((greedyState β y N).2 : ℝ) * (β⁻¹ * (β ^ N)⁻¹) +
              (β⁻¹ * (β ^ N)⁻¹) * (β * (greedyState β y N).1 - ((greedyState β y N).2 : ℝ)) := by
            ring
    linarith

private theorem exists_evalBeta_eq {β y : ℝ} (hβ : 1 < β) (hβ2 : β ≤ 2)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / (β - 1)) :
    ∃ c : ℕ → Fin 2, evalBeta β c = y := by
  let c : ℕ → Fin 2 := fun n ↦ (greedyState β y n).2
  refine ⟨c, ?_⟩
  have hsum : Filter.Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, (c n : ℝ) * (β ^ (n + 1))⁻¹)
      Filter.atTop (nhds (evalBeta β c)) := by
    rw [evalBeta_def]; exact (summable_evalBeta hβ c).hasSum.tendsto_sum_nat
  have hpow : Filter.Tendsto (fun N : ℕ ↦ (β ^ N)⁻¹ * (1 / (β - 1)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hβ)).mul_const (1 / (β - 1))
  have hrem_zero : Filter.Tendsto (fun N ↦ (β ^ N)⁻¹ * (greedyState β y N).1)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Filter.Eventually.of_forall fun N ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) _))
        (greedyState_mem_Icc hβ hβ2 hy0 hy1 N).1)
      (Filter.Eventually.of_forall fun N ↦ mul_le_mul_of_nonneg_left
        (greedyState_mem_Icc hβ hβ2 hy0 hy1 N).2 (inv_nonneg.mpr (pow_nonneg (by linarith) _)))
  have htot := hsum.add hrem_zero
  have hconst : (fun N ↦ (∑ n ∈ Finset.range N, (c n : ℝ) * (β ^ (n + 1))⁻¹) +
      (β ^ N)⁻¹ * (greedyState β y N).1) = fun _ ↦ y :=
    funext fun N ↦ (greedyState_partial_sum hβ N).symm
  rw [hconst, add_zero] at htot
  exact tendsto_nhds_unique htot tendsto_const_nhds

private theorem lexLt_one_sub_iff (a b : ℕ → Fin 2) :
    lexLt (fun i ↦ 1 - a i) (fun i ↦ 1 - b i) ↔ lexLt b a := by
  simp only [lexLt_iff]
  constructor
  · rintro ⟨n, hn_eq, hn_lt⟩
    refine ⟨n, fun i hi ↦ ?_, ?_⟩
    · have h1 := hn_eq i hi
      generalize ha : a i = da at h1 ⊢; generalize hb : b i = db at h1 ⊢
      fin_cases da <;> fin_cases db <;> simp_all
    · generalize ha : a n = da at hn_lt ⊢; generalize hb : b n = db at hn_lt ⊢
      fin_cases da <;> fin_cases db <;> simp_all
  · rintro ⟨n, hn_eq, hn_lt⟩
    refine ⟨n, fun i hi ↦ by rw [hn_eq i hi], ?_⟩
    generalize ha : a n = da at hn_lt ⊢; generalize hb : b n = db at hn_lt ⊢
    fin_cases da <;> fin_cases db <;> simp_all

private theorem isLazyExpansion_iff_isGreedyExpansion_one_sub {β x : ℝ} (hβ : 1 < β)
    (a : ℕ → Fin 2) :
    IsLazyExpansion β x a ↔ IsGreedyExpansion β (1 / (β - 1) - x) (fun i ↦ 1 - a i) := by
  rw [isLazyExpansion_iff, isGreedyExpansion_iff, evalBeta_one_sub hβ a]
  constructor
  · rintro ⟨ha, hmin⟩
    refine ⟨by linarith, fun c hc hne ↦ ?_⟩
    let b : ℕ → Fin 2 := fun i ↦ 1 - c i
    have hb_eval : evalBeta β b = x := by
      have h1 := evalBeta_one_sub hβ c; dsimp [b]; linarith
    have hne_ab : a ≠ b := by
      intro hab; apply hne; ext i
      have hi : a i = 1 - c i := congr_fun hab i
      generalize hci : c i = dc at hi ⊢; fin_cases dc <;> simp_all
    have hlt := hmin b hb_eval hne_ab
    have hinv : (fun i ↦ 1 - b i) = c := funext fun i ↦ by
      dsimp [b]; generalize hci : c i = dc; fin_cases dc <;> decide
    rw [← lexLt_one_sub_iff, hinv] at hlt
    exact hlt
  · rintro ⟨ha_comp, hmax⟩
    refine ⟨by linarith, fun b hb hne ↦ ?_⟩
    let c : ℕ → Fin 2 := fun i ↦ 1 - b i
    have hc_eval : evalBeta β c = 1 / (β - 1) - x := by rw [evalBeta_one_sub hβ b, hb]
    have hne_ca : c ≠ fun i ↦ 1 - a i := by
      intro hca; apply hne; ext i
      have hi : 1 - b i = 1 - a i := congr_fun hca i
      generalize hai : a i = da at hi ⊢; generalize hbi : b i = db at hi ⊢
      fin_cases da <;> fin_cases db <;> simp_all
    exact (lexLt_one_sub_iff b a).mp (hmax c hc_eval hne_ca)

/-! ### Chapter 4: Recursive digit characterizations of greedy and lazy expansions -/

/-- Recursive digit formula for greedy $\beta$-expansions (Chapter 4, Definition 4.3). -/
theorem isGreedyExpansion_iff_digit_formula {β x : ℝ} (hβ : 1 < β) {a : ℕ → Fin 2}
    (hx : evalBeta β a = x) :
    IsGreedyExpansion β x a ↔
      ∀ i : ℕ, a i =
        if x < (∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) +
            (β ^ (i + 1))⁻¹ then 0 else 1 := by
  constructor
  · intro hgreedy i
    have hsplit := evalBeta_eq_prefix_add_digit_add_tail hβ a i
    rw [hx] at hsplit
    have hr := inv_pow_succ_pos hβ i
    rcases fin2_eq_zero_or_one (a i) with hai0 | hai1
    · suffices hlt : x < (∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) +
          (β ^ (i + 1))⁻¹ by
        rw [hai0, ite_then _ _ hlt]
      by_contra hge
      push Not at hge
      by_cases hβ2 : β ≤ 2
      · let S := ∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹
        have hx_le : x ≤ S + (β ^ (i + 1))⁻¹ * (1 / (β - 1)) := by
          rw [hsplit, hai0, fin2_zero_cast, zero_mul, add_zero]
          have htail_le := mul_le_mul_of_nonneg_left
            (evalBeta_le_inv_sub_one hβ (fun n ↦ a (i + 1 + n))) hr.le
          linarith
        let y := β ^ (i + 1) * (x - (S + (β ^ (i + 1))⁻¹))
        have hy0 : 0 ≤ y := mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
        have hy1 : y ≤ 1 / (β - 1) := by
          have hsub : x - (S + (β ^ (i + 1))⁻¹) ≤
              (β ^ (i + 1))⁻¹ * (1 / (β - 1) - 1) := by linarith
          calc β ^ (i + 1) * (x - (S + (β ^ (i + 1))⁻¹))
              ≤ β ^ (i + 1) * ((β ^ (i + 1))⁻¹ * (1 / (β - 1) - 1)) :=
                mul_le_mul_of_nonneg_left hsub (pow_nonneg (by linarith) _)
            _ = 1 / (β - 1) - 1 := by
                rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by linarith)), one_mul]
            _ ≤ 1 / (β - 1) := by linarith
        rcases exists_evalBeta_eq hβ hβ2 hy0 hy1 with ⟨c, hc⟩
        let b := spliceSeq a i 1 c
        have hb_eval : evalBeta β b = x := by
          rw [evalBeta_spliceSeq hβ, fin2_one_cast, one_mul, hc, inv_pow_mul_cancel hβ]
          dsimp [S]; ring
        have hlt_ab : lexLt a b := spliceSeq_lexLt_of_zero_lt_one hai0 c
        have hne_ba : b ≠ a := fun h ↦ lexLt_irrefl a (h ▸ hlt_ab)
        exact lexLt_irrefl a (lexLt_trans hlt_ab (hgreedy.2 b hb_eval hne_ba))
      · push Not at hβ2
        have hM1 : 1 / (β - 1) < 1 := by rw [div_lt_one (sub_pos.mpr hβ)]; linarith
        have htail_le := evalBeta_le_inv_sub_one hβ (fun n ↦ a (i + 1 + n))
        have h0 : (a i : ℝ) * (β ^ (i + 1))⁻¹ = 0 := by rw [hai0, fin2_zero_cast, zero_mul]
        nlinarith [hsplit, h0]
    · have hge : (∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) + (β ^ (i + 1))⁻¹ ≤ x := by
        rw [hsplit, hai1, fin2_one_cast, one_mul]
        have htail0 := evalBeta_nonneg hβ (fun n ↦ a (i + 1 + n))
        nlinarith
      rw [hai1, ite_else _ _ (not_lt.mpr hge)]
  · intro hdig
    refine ⟨hx, fun b hb hne ↦ ?_⟩
    have hex : ∃ n : ℕ, b n ≠ a n := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    classical
    let i := Nat.find hex
    have hi_ne : b i ≠ a i := Nat.find_spec hex
    have hi_eq : ∀ j < i, b j = a j := fun j hj ↦ by
      by_contra hjeq; exact Nat.find_min hex hj hjeq
    rw [lexLt_iff]
    refine ⟨i, hi_eq, ?_⟩
    rcases fin2_eq_zero_or_one (a i) with hai0 | hai1
    · rcases fin2_eq_zero_or_one (b i) with hbi0 | hbi1
      · exact False.elim (hi_ne (hbi0.trans hai0.symm))
      · exfalso
        have hbsplit := evalBeta_eq_prefix_add_digit_add_tail hβ b i
        rw [hb, hbi1, fin2_one_cast, one_mul] at hbsplit
        have hpref : (∑ j ∈ Finset.range i, (b j : ℝ) * (β ^ (j + 1))⁻¹) =
            ∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹ :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hi_eq j (Finset.mem_range.mp hj)]
        have hxge : (∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) +
            (β ^ (i + 1))⁻¹ ≤ x := by
          rw [hbsplit, hpref]
          have htail0 := evalBeta_nonneg hβ (fun n ↦ b (i + 1 + n))
          nlinarith [inv_pow_succ_pos hβ i]
        have hai_eq := hdig i
        rw [ite_else _ _ (not_lt.mpr hxge), hai0] at hai_eq
        cases hai_eq
    · rcases fin2_eq_zero_or_one (b i) with hbi0 | hbi1
      · rw [hbi0, hai1]; decide
      · exact False.elim (hi_ne (hbi1.trans hai1.symm))

/-- Recursive digit formula for lazy $\beta$-expansions (Chapter 4, Definition 4.2). -/
theorem isLazyExpansion_iff_digit_formula {β x : ℝ} (hβ : 1 < β) {a : ℕ → Fin 2}
    (hx : evalBeta β a = x) :
    IsLazyExpansion β x a ↔
      ∀ i : ℕ, a i =
        if x ≤ (∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) +
            (β ^ (i + 1))⁻¹ * (1 / (β - 1)) then 0 else 1 := by
  have hcomp_eval : evalBeta β (fun i ↦ 1 - a i) = 1 / (β - 1) - x := by
    rw [evalBeta_one_sub hβ a, hx]
  rw [isLazyExpansion_iff_isGreedyExpansion_one_sub hβ a,
    isGreedyExpansion_iff_digit_formula hβ hcomp_eval]
  refine forall_congr' fun i ↦ ?_
  have hgeom_sum :
      (∑ j ∈ Finset.range i, (1 : ℝ) * (β ^ (j + 1))⁻¹) + (β ^ (i + 1))⁻¹ =
        1 / (β - 1) - (β ^ (i + 1))⁻¹ * (1 / (β - 1)) := by
    have h1 := evalBeta_eq_add_tail hβ (fun _ ↦ (1 : Fin 2)) (i + 1)
    rw [evalBeta_one hβ] at h1
    rw [Finset.sum_range_succ, fin2_one_cast] at h1
    linarith
  have hpref_comp :
      (∑ j ∈ Finset.range i, ((1 - a j : Fin 2) : ℝ) * (β ^ (j + 1))⁻¹) + (β ^ (i + 1))⁻¹ =
        1 / (β - 1) - ((∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) +
          (β ^ (i + 1))⁻¹ * (1 / (β - 1))) := by
    have hsub : (∑ j ∈ Finset.range i, ((1 - a j : Fin 2) : ℝ) * (β ^ (j + 1))⁻¹) =
        (∑ j ∈ Finset.range i, (1 : ℝ) * (β ^ (j + 1))⁻¹) -
          ∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fin2_one_sub_cast]; ring
    linarith
  rw [hpref_comp]
  by_cases hle : x ≤ (∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) +
      (β ^ (i + 1))⁻¹ * (1 / (β - 1))
  · have hnot_lt : ¬ (1 / (β - 1) - x < 1 / (β - 1) -
        ((∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) +
          (β ^ (i + 1))⁻¹ * (1 / (β - 1)))) := by linarith
    rw [ite_else _ _ hnot_lt, ite_then _ _ hle]
    generalize hai : a i = d; fin_cases d <;> decide
  · have hlt : 1 / (β - 1) - x < 1 / (β - 1) -
        ((∑ j ∈ Finset.range i, (a j : ℝ) * (β ^ (j + 1))⁻¹) +
          (β ^ (i + 1))⁻¹ * (1 / (β - 1))) := by linarith
    rw [ite_then _ _ hlt, ite_else _ _ hle]
    generalize hai : a i = d; fin_cases d <;> decide

/-! ### Chapter 5: Lemmas 5.1–5.4 and Theorem 5.1 [Theorem 1] -/

/-- **Lemma 5.1(a) (`[Lemma 1(a)]`)**: A binary $\beta$-expansion `(aₙ)` is greedy if and only if
the tail after every `0` evaluates to strictly less than `1`. -/
theorem lemma5_1_a {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    IsGreedyExpansion β (evalBeta β a) a ↔
      ∀ k : ℕ, a k = 0 → evalBeta β (fun i ↦ a (k + 1 + i)) < 1 := by
  rw [isGreedyExpansion_iff_digit_formula hβ rfl]
  constructor
  · intro hdig k hak
    have hk := hdig k
    rw [hak] at hk
    have hlt : evalBeta β a <
        (∑ j ∈ Finset.range k, (a j : ℝ) * (β ^ (j + 1))⁻¹) + (β ^ (k + 1))⁻¹ := by
      by_contra hge; rw [ite_else _ _ hge] at hk; cases hk
    rw [evalBeta_eq_prefix_add_digit_add_tail hβ a k, hak, fin2_zero_cast, zero_mul,
      add_zero] at hlt
    have hr := inv_pow_succ_pos hβ k
    nlinarith
  · intro htail k
    rcases fin2_eq_zero_or_one (a k) with hak0 | hak1
    · have hlt : evalBeta β a <
          (∑ j ∈ Finset.range k, (a j : ℝ) * (β ^ (j + 1))⁻¹) + (β ^ (k + 1))⁻¹ := by
        rw [evalBeta_eq_prefix_add_digit_add_tail hβ a k, hak0, fin2_zero_cast, zero_mul,
          add_zero]
        have hr := inv_pow_succ_pos hβ k
        nlinarith [htail k hak0]
      rw [hak0, ite_then _ _ hlt]
    · have hge : (∑ j ∈ Finset.range k, (a j : ℝ) * (β ^ (j + 1))⁻¹) + (β ^ (k + 1))⁻¹ ≤
          evalBeta β a := by
        rw [evalBeta_eq_prefix_add_digit_add_tail hβ a k, hak1, fin2_one_cast, one_mul]
        have ht0 := evalBeta_nonneg hβ (fun i ↦ a (k + 1 + i))
        nlinarith [inv_pow_succ_pos hβ k]
      rw [hak1, ite_else _ _ (not_lt.mpr hge)]

/-- **Lemma 5.1(b) (`[Lemma 1(b)]`)**: A binary $\beta$-expansion `(aₙ)` is lazy if and only if
the complemented tail after every `1` evaluates to strictly less than `1`. -/
theorem lemma5_1_b {β : ℝ} (hβ : 1 < β) (a : ℕ → Fin 2) :
    IsLazyExpansion β (evalBeta β a) a ↔
      ∀ k : ℕ, a k = 1 → evalBeta β (fun i ↦ 1 - a (k + 1 + i)) < 1 := by
  rw [isLazyExpansion_iff_isGreedyExpansion_one_sub hβ a, ← evalBeta_one_sub hβ a,
    lemma5_1_a hβ (fun i ↦ 1 - a i)]
  refine forall_congr' fun k ↦ ?_
  have h1 : (1 - a k = (0 : Fin 2)) ↔ a k = 1 := by
    generalize hak : a k = d; fin_cases d <;> decide
  rw [h1]

/-- **Lemma 5.2(a) (`[Lemma 2(a)]`)**: If `1 ≤ evalBeta β a` and `a` is greedy, then the tail
after every `0` is strictly lexicographically smaller than `a`. -/
theorem lemma5_2_a {β : ℝ} (hβ : 1 < β) {a : ℕ → Fin 2} (ha1 : 1 ≤ evalBeta β a)
    (hgreedy : IsGreedyExpansion β (evalBeta β a) a) :
    ∀ k : ℕ, a k = 0 → lexLt (fun i ↦ a (k + 1 + i)) a := by
  intro k hak
  let t : ℕ → Fin 2 := fun i ↦ a (k + 1 + i)
  have ht_lt : evalBeta β t < evalBeta β a :=
    ((lemma5_1_a hβ a).mp hgreedy k hak).trans_le ha1
  rcases lexLt_trichotomous t a with hlt | heq | hgt
  · exact hlt
  · exfalso; rw [heq] at ht_lt; exact lt_irrefl _ ht_lt
  · exfalso
    rcases (lexLt_iff a t).mp hgt with ⟨m, hm_eq, hm_lt⟩
    rcases fin2_lt_iff.mp hm_lt with ⟨ham0, htm1⟩
    have hm_tail : evalBeta β (fun i ↦ a (m + 1 + i)) < 1 :=
      (lemma5_1_a hβ a).mp hgreedy m ham0
    have ha_split := evalBeta_eq_prefix_add_digit_add_tail hβ a m
    have ht_split := evalBeta_eq_prefix_add_digit_add_tail hβ t m
    have hpref : (∑ j ∈ Finset.range m, (a j : ℝ) * (β ^ (j + 1))⁻¹) =
        ∑ j ∈ Finset.range m, (t j : ℝ) * (β ^ (j + 1))⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hm_eq j (Finset.mem_range.mp hj)]
    have hr := inv_pow_succ_pos hβ m
    rw [htm1, fin2_one_cast, one_mul] at ht_split
    rw [ham0, fin2_zero_cast, zero_mul, add_zero] at ha_split
    have httail0 := evalBeta_nonneg hβ (fun i ↦ t (m + 1 + i))
    nlinarith

/-- **Lemma 5.2(b) (`[Lemma 2(b)]`)**: If `1 ≤ evalBeta β a` and `a` is unique, then both the
complemented tail after every `1` and the tail after every `0` are strictly lexicographically
smaller than `a`. -/
theorem lemma5_2_b {β : ℝ} (hβ : 1 < β) {a : ℕ → Fin 2} (ha1 : 1 ≤ evalBeta β a)
    (huniq : IsUniqueExpansion β (evalBeta β a) a) :
    (∀ k : ℕ, a k = 1 → lexLt (fun i ↦ 1 - a (k + 1 + i)) a) ∧
      (∀ m : ℕ, a m = 0 → lexLt (fun i ↦ a (m + 1 + i)) a) := by
  rcases isUniqueExpansion_iff_isGreedy_and_isLazy.mp huniq with ⟨hgreedy, hlazy⟩
  refine ⟨fun k hak ↦ ?_, lemma5_2_a hβ ha1 hgreedy⟩
  let c : ℕ → Fin 2 := fun i ↦ 1 - a (k + 1 + i)
  have hc_lt : evalBeta β c < evalBeta β a :=
    ((lemma5_1_b hβ a).mp hlazy k hak).trans_le ha1
  rcases lexLt_trichotomous c a with hlt | heq | hgt
  · exact hlt
  · exfalso; rw [heq] at hc_lt; exact lt_irrefl _ hc_lt
  · exfalso
    rcases (lexLt_iff a c).mp hgt with ⟨n, hn_eq, hn_lt⟩
    rcases fin2_lt_iff.mp hn_lt with ⟨han0, hcn1⟩
    have ha_le_M := evalBeta_le_inv_sub_one hβ a
    have hβ2 : β ≤ 2 := by
      have h1 : (1 : ℝ) ≤ 1 / (β - 1) := ha1.trans ha_le_M
      rw [le_div_iff₀ (sub_pos.mpr hβ)] at h1
      linarith
    have ha_split := evalBeta_eq_prefix_add_digit_add_tail hβ a n
    have hc_split := evalBeta_eq_prefix_add_digit_add_tail hβ c n
    have hpref : (∑ j ∈ Finset.range n, (c j : ℝ) * (β ^ (j + 1))⁻¹) =
        ∑ j ∈ Finset.range n, (a j : ℝ) * (β ^ (j + 1))⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ by rw [← hn_eq j (Finset.mem_range.mp hj)]
    rw [hcn1, fin2_one_cast, one_mul] at hc_split
    rw [han0, fin2_zero_cast, zero_mul, add_zero] at ha_split
    have hctail0 := evalBeta_nonneg hβ (fun i ↦ c (n + 1 + i))
    have hr := inv_pow_succ_pos hβ n
    let y := evalBeta β (fun i ↦ a (n + 1 + i)) - 1
    have hy0 : 0 ≤ y := by dsimp [y]; nlinarith
    have hy1 : y ≤ 1 / (β - 1) := by
      dsimp [y]; linarith [evalBeta_le_inv_sub_one hβ (fun i ↦ a (n + 1 + i))]
    rcases exists_evalBeta_eq hβ hβ2 hy0 hy1 with ⟨u, hu⟩
    let w := spliceSeq a n 1 u
    have hw_eval : evalBeta β w = evalBeta β a := by
      rw [evalBeta_spliceSeq hβ, fin2_one_cast, one_mul, hu, ha_split]; dsimp [y]; ring
    have hw_ne : w ≠ a := fun hwa ↦ by
      have hn : w n = a n := congr_fun hwa n
      simp [w, spliceSeq, han0] at hn
    exact hw_ne ((isUniqueExpansion_iff.mp huniq).2 w hw_eval)

/-! ### Helper block-telescoping construction for Lemma 5.3 -/

private noncomputable def nextZeroIndex {a d : ℕ → Fin 2}
    (hlex : ∀ k : ℕ, d k = 0 → lexLt (fun i ↦ d (k + 1 + i)) a)
    (p : {u : ℕ // d u = 0}) : {u : ℕ // d u = 0} :=
  let r := Classical.choose ((lexLt_iff _ _).mp (hlex p.1 p.2))
  ⟨p.1 + 1 + r,
    (fin2_lt_iff.mp (Classical.choose_spec ((lexLt_iff _ _).mp (hlex p.1 p.2))).2).1⟩

private noncomputable def zeroIndexSeq {a d : ℕ → Fin 2}
    (hlex : ∀ k : ℕ, d k = 0 → lexLt (fun i ↦ d (k + 1 + i)) a)
    (k₀ : ℕ) (hdk₀ : d k₀ = 0) : ℕ → {u : ℕ // d u = 0}
  | 0 => ⟨k₀, hdk₀⟩
  | j + 1 => nextZeroIndex hlex (zeroIndexSeq hlex k₀ hdk₀ j)

private theorem zeroIndexSeq_mono {a d : ℕ → Fin 2}
    (hlex : ∀ k : ℕ, d k = 0 → lexLt (fun i ↦ d (k + 1 + i)) a)
    (k₀ : ℕ) (hdk₀ : d k₀ = 0) :
    StrictMono (fun j ↦ (zeroIndexSeq hlex k₀ hdk₀ j).1) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  change (zeroIndexSeq hlex k₀ hdk₀ j).1 <
    (zeroIndexSeq hlex k₀ hdk₀ j).1 + 1 +
      Classical.choose ((lexLt_iff _ _).mp
        (hlex (zeroIndexSeq hlex k₀ hdk₀ j).1 (zeroIndexSeq hlex k₀ hdk₀ j).2))
  omega

private theorem zeroIndexSeq_block_bound {β : ℝ} (hβ : 1 < β) {a d : ℕ → Fin 2}
    (ha1 : evalBeta β a ≤ 1)
    (hlex : ∀ k : ℕ, d k = 0 → lexLt (fun i ↦ d (k + 1 + i)) a)
    (k₀ : ℕ) (hdk₀ : d k₀ = 0) (j : ℕ) :
    let k := fun m ↦ (zeroIndexSeq hlex k₀ hdk₀ m).1
    let r := Classical.choose ((lexLt_iff _ _).mp
      (hlex (zeroIndexSeq hlex k₀ hdk₀ j).1 (zeroIndexSeq hlex k₀ hdk₀ j).2))
    (∑ i ∈ Finset.Ico (k j + 1) (k (j + 1) + 1), (d i : ℝ) * (β ^ (i + 1))⁻¹) ≤
      (β ^ (k j + 1))⁻¹ - (β ^ (k (j + 1) + 1))⁻¹ -
        (β ^ (k (j + 1) + 1))⁻¹ * evalBeta β (fun i ↦ a (r + 1 + i)) := by
  intro k r
  have hr_spec := Classical.choose_spec ((lexLt_iff _ _).mp
    (hlex (zeroIndexSeq hlex k₀ hdk₀ j).1 (zeroIndexSeq hlex k₀ hdk₀ j).2))
  rcases fin2_lt_iff.mp hr_spec.2 with ⟨hdr0, har1⟩
  have hk_succ : k (j + 1) = k j + 1 + r := rfl
  have hsum_ico :
      (∑ i ∈ Finset.Ico (k j + 1) (k (j + 1) + 1), (d i : ℝ) * (β ^ (i + 1))⁻¹) =
        (β ^ (k j + 1))⁻¹ * ∑ i ∈ Finset.range r, (a i : ℝ) * (β ^ (i + 1))⁻¹ := by
    rw [hk_succ, show k j + 1 + r + 1 = (k j + 1) + (r + 1) by omega,
      Finset.sum_Ico_eq_sum_range,
      show (k j + 1) + (r + 1) - (k j + 1) = r + 1 by omega,
      Finset.sum_range_succ, Finset.mul_sum]
    have hlast : (d (k j + 1 + r) : ℝ) * (β ^ (k j + 1 + r + 1))⁻¹ = 0 := by
      rw [hdr0, fin2_zero_cast, zero_mul]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hr_spec.1 i (Finset.mem_range.mp hi)]
    have hpow : β ^ (k j + 1 + i + 1) = β ^ (k j + 1) * β ^ (i + 1) := by
      rw [← pow_add]; congr 1
    rw [hpow, mul_inv]; ring
  have ha_split := evalBeta_eq_prefix_add_digit_add_tail hβ a r
  rw [har1, fin2_one_cast, one_mul] at ha_split
  have hprefix_le : (∑ i ∈ Finset.range r, (a i : ℝ) * (β ^ (i + 1))⁻¹) ≤
      1 - (β ^ (r + 1))⁻¹ - (β ^ (r + 1))⁻¹ * evalBeta β (fun i ↦ a (r + 1 + i)) := by
    linarith [ha1, ha_split]
  rw [hsum_ico]
  have hmul := mul_le_mul_of_nonneg_left hprefix_le (inv_pow_succ_pos hβ (k j)).le
  have hpow_end : (β ^ (k j + 1))⁻¹ * (β ^ (r + 1))⁻¹ = (β ^ (k (j + 1) + 1))⁻¹ := by
    rw [← mul_inv, ← pow_add, hk_succ]; congr 1
  calc (β ^ (k j + 1))⁻¹ * ∑ i ∈ Finset.range r, (a i : ℝ) * (β ^ (i + 1))⁻¹
      ≤ (β ^ (k j + 1))⁻¹ *
          (1 - (β ^ (r + 1))⁻¹ - (β ^ (r + 1))⁻¹ * evalBeta β (fun i ↦ a (r + 1 + i))) := hmul
    _ = (β ^ (k j + 1))⁻¹ - (β ^ (k j + 1))⁻¹ * (β ^ (r + 1))⁻¹ -
          ((β ^ (k j + 1))⁻¹ * (β ^ (r + 1))⁻¹) * evalBeta β (fun i ↦ a (r + 1 + i)) := by ring
    _ = (β ^ (k j + 1))⁻¹ - (β ^ (k (j + 1) + 1))⁻¹ -
          (β ^ (k (j + 1) + 1))⁻¹ * evalBeta β (fun i ↦ a (r + 1 + i)) := by rw [hpow_end]

/-- **Lemma 5.3**: Let `evalBeta β a ≤ 1` and suppose that whenever `d k = 0` the tail
`fun i ↦ d (k + 1 + i)` is strictly lexicographically smaller than `a`. If either `a` has
infinitely many `1`s or `d` is eventually `0`, then `d` is the greedy expansion of
`evalBeta β d`. -/
theorem lemma5_3 {β : ℝ} (hβ : 1 < β) {a d : ℕ → Fin 2} (ha1 : evalBeta β a ≤ 1)
    (hlex : ∀ k : ℕ, d k = 0 → lexLt (fun i ↦ d (k + 1 + i)) a)
    (hfin : Set.Infinite {i : ℕ | a i = 1} ∨ ∃ N : ℕ, ∀ i ≥ N, d i = 0) :
    IsGreedyExpansion β (evalBeta β d) d := by
  rw [lemma5_1_a hβ d]
  intro k₀ hdk₀
  let seq := zeroIndexSeq hlex k₀ hdk₀
  let k : ℕ → ℕ := fun j ↦ (seq j).1
  let r : ℕ → ℕ := fun j ↦
    Classical.choose ((lexLt_iff _ _).mp (hlex (seq j).1 (seq j).2))
  have hk_strict : StrictMono k := zeroIndexSeq_mono hlex k₀ hdk₀
  have hk_mono : Monotone k := hk_strict.monotone
  have hk_ge : ∀ j : ℕ, k₀ + j ≤ k j := by
    intro j; induction j with
    | zero => exact le_rfl
    | succ j ih => have hlt : k j < k (j + 1) := hk_strict (Nat.lt_succ_self j); omega
  have htel_pow : ∀ M : ℕ,
      (∑ j ∈ Finset.range M, ((β ^ (k j + 1))⁻¹ - (β ^ (k (j + 1) + 1))⁻¹)) =
        (β ^ (k₀ + 1))⁻¹ - (β ^ (k M + 1))⁻¹ := by
    intro M; induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have hk0 : k 0 = k₀ := rfl
      rw [hk0, sub_self]
    | succ M ih => rw [Finset.sum_range_succ, ih]; ring
  have htel : ∀ P : ℕ,
      (∑ n ∈ Finset.range (k P - k₀), (d (k₀ + 1 + n) : ℝ) * (β ^ (k₀ + 1 + n + 1))⁻¹) ≤
        (β ^ (k₀ + 1))⁻¹ - (β ^ (k P + 1))⁻¹ -
          ∑ j ∈ Finset.range P,
            (β ^ (k (j + 1) + 1))⁻¹ * evalBeta β (fun i ↦ a (r j + 1 + i)) := by
    intro P
    have hico_sum :
        (∑ j ∈ Finset.range P,
          ∑ i ∈ Finset.Ico (k j + 1) (k (j + 1) + 1), (d i : ℝ) * (β ^ (i + 1))⁻¹) =
          ∑ i ∈ Finset.Ico (k 0 + 1) (k P + 1), (d i : ℝ) * (β ^ (i + 1))⁻¹ := by
      induction P with
      | zero => simp
      | succ P ih =>
        rw [Finset.sum_range_succ, ih]
        exact Finset.sum_Ico_consecutive (fun i ↦ (d i : ℝ) * (β ^ (i + 1))⁻¹)
          (Nat.add_le_add_right (hk_mono (Nat.zero_le P)) 1)
          (Nat.add_le_add_right (hk_mono (Nat.le_succ P)) 1)
    have hsplit_sum :
        (∑ n ∈ Finset.range (k P - k₀), (d (k₀ + 1 + n) : ℝ) * (β ^ (k₀ + 1 + n + 1))⁻¹) =
          ∑ j ∈ Finset.range P,
            ∑ i ∈ Finset.Ico (k j + 1) (k (j + 1) + 1), (d i : ℝ) * (β ^ (i + 1))⁻¹ := by
      rw [hico_sum, Finset.sum_Ico_eq_sum_range]
      have hk0 : k 0 = k₀ := rfl
      rw [hk0, show k P + 1 - (k₀ + 1) = k P - k₀ by omega]
    rw [hsplit_sum]
    have hblock :
        (∑ j ∈ Finset.range P,
          ∑ i ∈ Finset.Ico (k j + 1) (k (j + 1) + 1), (d i : ℝ) * (β ^ (i + 1))⁻¹) ≤
          ∑ j ∈ Finset.range P,
            ((β ^ (k j + 1))⁻¹ - (β ^ (k (j + 1) + 1))⁻¹ -
              (β ^ (k (j + 1) + 1))⁻¹ * evalBeta β (fun i ↦ a (r j + 1 + i))) :=
      Finset.sum_le_sum fun j _ ↦ zeroIndexSeq_block_bound hβ ha1 hlex k₀ hdk₀ j
    have hsum_sub :
        (∑ j ∈ Finset.range P,
          ((β ^ (k j + 1))⁻¹ - (β ^ (k (j + 1) + 1))⁻¹ -
            (β ^ (k (j + 1) + 1))⁻¹ * evalBeta β (fun i ↦ a (r j + 1 + i)))) =
          (β ^ (k₀ + 1))⁻¹ - (β ^ (k P + 1))⁻¹ -
            ∑ j ∈ Finset.range P,
              (β ^ (k (j + 1) + 1))⁻¹ * evalBeta β (fun i ↦ a (r j + 1 + i)) := by
      rw [Finset.sum_sub_distrib, htel_pow P]
    exact hblock.trans_eq hsum_sub
  have hr_k₀ := inv_pow_succ_pos hβ k₀
  suffices hscaled :
      (β ^ (k₀ + 1))⁻¹ * evalBeta β (fun n ↦ d (k₀ + 1 + n)) < (β ^ (k₀ + 1))⁻¹ by
    nlinarith
  have hscaled_eq :
      (β ^ (k₀ + 1))⁻¹ * evalBeta β (fun n ↦ d (k₀ + 1 + n)) =
        ∑' n : ℕ, (d (k₀ + 1 + n) : ℝ) * (β ^ (k₀ + 1 + n + 1))⁻¹ := by
    rw [evalBeta_def, ← tsum_mul_left]
    congr 1 with n
    have hpow : β ^ (k₀ + 1 + n + 1) = β ^ (k₀ + 1) * β ^ (n + 1) := by rw [← pow_add]; congr 1
    rw [hpow, mul_inv]; ring
  rw [hscaled_eq]
  rcases hfin with hinf_a | ⟨N, hfin_d⟩
  · have hex_one : ∃ s ≥ r 0 + 1, a s = 1 := by
      by_contra hall; push Not at hall
      have hsub : {i : ℕ | a i = 1} ⊆ Finset.range (r 0 + 1) := by
        intro i hi; rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge; push Not at hge
        rcases fin2_eq_zero_or_one (a i) with hai0 | hai1
        · rw [hi] at hai0; cases hai0
        · exact hall i hge hai1
      exact hinf_a ((Finset.finite_toSet (Finset.range (r 0 + 1))).subset hsub)
    rcases hex_one with ⟨s, hs_ge, has1⟩
    let i₀ := s - (r 0 + 1)
    have hs_eq : r 0 + 1 + i₀ = s := by omega
    have htail_pos : 0 < evalBeta β (fun i ↦ a (r 0 + 1 + i)) := by
      rw [evalBeta_def]
      have hterm_pos : 0 < (a (r 0 + 1 + i₀) : ℝ) * (β ^ (i₀ + 1))⁻¹ := by
        rw [hs_eq, has1, fin2_one_cast, one_mul]; exact inv_pow_succ_pos hβ i₀
      exact hterm_pos.trans_le ((summable_evalBeta hβ (fun i ↦ a (r 0 + 1 + i))).le_tsum i₀
        (f := fun i ↦ (a (r 0 + 1 + i) : ℝ) * (β ^ (i + 1))⁻¹)
        fun i _ ↦ mul_nonneg (fin2_cast_nonneg _) (inv_pow_succ_pos hβ i).le)
    let δ := (β ^ (k 1 + 1))⁻¹ * evalBeta β (fun i ↦ a (r 0 + 1 + i))
    have hδ_pos : 0 < δ := mul_pos (inv_pow_succ_pos hβ (k 1)) htail_pos
    have hδ_lt : δ < (β ^ (k₀ + 1))⁻¹ := by
      have har0 : a (r 0) = 1 :=
        (fin2_lt_iff.mp (Classical.choose_spec ((lexLt_iff _ _).mp
          (hlex (seq 0).1 (seq 0).2))).2).2
      have ha_split := evalBeta_eq_prefix_add_digit_add_tail hβ a (r 0)
      rw [har0, fin2_one_cast, one_mul] at ha_split
      have hpref_nonneg : 0 ≤ ∑ j ∈ Finset.range (r 0), (a j : ℝ) * (β ^ (j + 1))⁻¹ :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (fin2_cast_nonneg _) (inv_pow_succ_pos hβ j).le
      have hk1_eq : k 1 = k₀ + 1 + r 0 := rfl
      have hpow_k1 : (β ^ (k 1 + 1))⁻¹ = (β ^ (k₀ + 1))⁻¹ * (β ^ (r 0 + 1))⁻¹ := by
        rw [← mul_inv, ← pow_add, hk1_eq]; congr 1
      dsimp [δ]; rw [hpow_k1, mul_assoc]
      have hsub1 : (β ^ (r 0 + 1))⁻¹ * evalBeta β (fun i ↦ a (r 0 + 1 + i)) < 1 := by
        linarith [ha1, ha_split, hpref_nonneg, inv_pow_succ_pos hβ (r 0)]
      nlinarith
    have hlim : Filter.Tendsto
        (fun P ↦ ∑ n ∈ Finset.range (k P - k₀), (d (k₀ + 1 + n) : ℝ) * (β ^ (k₀ + 1 + n + 1))⁻¹)
        Filter.atTop (nhds (∑' n : ℕ, (d (k₀ + 1 + n) : ℝ) * (β ^ (k₀ + 1 + n + 1))⁻¹)) := by
      have hsumm : Summable (fun n : ℕ ↦ (d (k₀ + 1 + n) : ℝ) * (β ^ (k₀ + 1 + n + 1))⁻¹) := by
        have h1 : (fun n : ℕ ↦ (d (k₀ + 1 + n) : ℝ) * (β ^ (k₀ + 1 + n + 1))⁻¹) =
            fun n ↦ (β ^ (k₀ + 1))⁻¹ * ((d (k₀ + 1 + n) : ℝ) * (β ^ (n + 1))⁻¹) := by
          ext n
          have hpow : β ^ (k₀ + 1 + n + 1) = β ^ (k₀ + 1) * β ^ (n + 1) := by
            rw [← pow_add]; congr 1
          rw [hpow, mul_inv]; ring
        rw [h1]; exact (summable_evalBeta hβ _).mul_left _
      have htend_idx : Filter.Tendsto (fun P : ℕ ↦ k P - k₀) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        exact fun b ↦ ⟨b, fun P hP ↦ by have h1 := hk_ge P; omega⟩
      exact hsumm.hasSum.tendsto_sum_nat.comp htend_idx
    have hbound_le : (∑' n : ℕ, (d (k₀ + 1 + n) : ℝ) * (β ^ (k₀ + 1 + n + 1))⁻¹) ≤
        (β ^ (k₀ + 1))⁻¹ - δ := by
      refine le_of_tendsto' hlim fun P ↦ ?_
      rcases Nat.eq_zero_or_pos P with rfl | hP
      · have h0 : k 0 - k₀ = 0 := by have hk0 : k 0 = k₀ := rfl; omega
        rw [h0, Finset.range_zero, Finset.sum_empty]; linarith
      · have htelP := htel P
        have hdrop_end : 0 ≤ (β ^ (k P + 1))⁻¹ := (inv_pow_succ_pos hβ (k P)).le
        have hdrop_rest : δ ≤ ∑ j ∈ Finset.range P,
            (β ^ (k (j + 1) + 1))⁻¹ * evalBeta β (fun i ↦ a (r j + 1 + i)) :=
          Finset.single_le_sum
            (f := fun j ↦ (β ^ (k (j + 1) + 1))⁻¹ * evalBeta β (fun i ↦ a (r j + 1 + i)))
            (fun j _ ↦ mul_nonneg (inv_pow_succ_pos hβ (k (j + 1))).le
              (evalBeta_nonneg hβ _)) (Finset.mem_range.mpr hP)
        linarith
    linarith
  · let P := N + 1
    have htsum_eq :
        (∑' n : ℕ, (d (k₀ + 1 + n) : ℝ) * (β ^ (k₀ + 1 + n + 1))⁻¹) =
          ∑ n ∈ Finset.range (k P - k₀), (d (k₀ + 1 + n) : ℝ) * (β ^ (k₀ + 1 + n + 1))⁻¹ := by
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      have hge_N : k₀ + 1 + n ≥ N := by have h1 := hk_ge P; omega
      rw [hfin_d (k₀ + 1 + n) hge_N, fin2_zero_cast, zero_mul]
    rw [htsum_eq]
    have htelP := htel P
    have hdrop_sum : 0 ≤ ∑ j ∈ Finset.range P,
        (β ^ (k (j + 1) + 1))⁻¹ * evalBeta β (fun i ↦ a (r j + 1 + i)) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (inv_pow_succ_pos hβ (k (j + 1))).le (evalBeta_nonneg hβ _)
    have hpos_end : 0 < (β ^ (k P + 1))⁻¹ := inv_pow_succ_pos hβ (k P)
    linarith

/-! ### Chapter 5: Lemma 5.4 (`[Lemma 4]`) and Theorem 5.1 (`[Theorem 1]`) -/

/-- **Lemma 5.4(a) (`[Lemma 4(a)]`)**: If `evalBeta β a ≤ 1` and `lexLt (fun i ↦ a (k + 1 + i)) a`
whenever `a k = 0`, then `a` is the greedy expansion of `evalBeta β a`. -/
theorem lemma5_4_a {β : ℝ} (hβ : 1 < β) {a : ℕ → Fin 2} (ha1 : evalBeta β a ≤ 1)
    (hlex : ∀ k : ℕ, a k = 0 → lexLt (fun i ↦ a (k + 1 + i)) a) :
    IsGreedyExpansion β (evalBeta β a) a := by
  refine lemma5_3 hβ ha1 hlex ?_
  by_cases hinf : Set.Infinite {i : ℕ | a i = 1}
  · exact Or.inl hinf
  · rw [Set.not_infinite] at hinf
    rcases hinf.bddAbove with ⟨B, hB⟩
    refine Or.inr ⟨B + 1, fun i hi ↦ ?_⟩
    rcases fin2_eq_zero_or_one (a i) with hai0 | hai1
    · exact hai0
    · exfalso; have hle : i ≤ B := hB hai1; omega

/-- **Lemma 5.4(b) (`[Lemma 4(b)]`)**: If `evalBeta β a ≤ 1` and
`lexLt (fun i ↦ 1 - a (k + 1 + i)) a` whenever `a k = 1`, then `a` is the lazy expansion of
`evalBeta β a`. -/
theorem lemma5_4_b {β : ℝ} (hβ : 1 < β) {a : ℕ → Fin 2} (ha1 : evalBeta β a ≤ 1)
    (hlex : ∀ k : ℕ, a k = 1 → lexLt (fun i ↦ 1 - a (k + 1 + i)) a) :
    IsLazyExpansion β (evalBeta β a) a := by
  by_cases hinf : Set.Infinite {i : ℕ | a i = 1}
  · let d : ℕ → Fin 2 := fun i ↦ 1 - a i
    have hd_lex : ∀ k : ℕ, d k = 0 → lexLt (fun i ↦ d (k + 1 + i)) a := by
      intro k hdk
      have hak1 : a k = 1 := by
        dsimp [d] at hdk; generalize hak : a k = da at hdk ⊢; fin_cases da <;> simp_all
      exact hlex k hak1
    have hd_greedy : IsGreedyExpansion β (evalBeta β d) d :=
      lemma5_3 hβ ha1 hd_lex (Or.inl hinf)
    rw [evalBeta_one_sub hβ a] at hd_greedy
    exact (isLazyExpansion_iff_isGreedyExpansion_one_sub hβ a).mpr hd_greedy
  · rw [Set.not_infinite] at hinf
    by_cases hne : {i : ℕ | a i = 1}.Nonempty
    · exfalso
      let k := hinf.toFinset.max' (hinf.toFinset_nonempty.mpr hne)
      have hak1 : a k = 1 := (hinf.mem_toFinset).mp (Finset.max'_mem _ _)
      rcases (lexLt_iff _ _).mp (hlex k hak1) with ⟨n, _, hn_lt⟩
      have htail_zero : a (k + 1 + n) = 0 := by
        rcases fin2_eq_zero_or_one (a (k + 1 + n)) with h0 | h1
        · exact h0
        · exfalso
          have hle : k + 1 + n ≤ k := Finset.le_max' _ _ ((hinf.mem_toFinset).mpr h1)
          omega
      rw [htail_zero] at hn_lt
      generalize han : a n = da at hn_lt; fin_cases da <;> simp at hn_lt
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have ha_zero : a = fun _ ↦ 0 := by
        refine funext fun i ↦ ?_
        rcases fin2_eq_zero_or_one (a i) with h0 | h1
        · exact h0
        · exfalso; have hmem : i ∈ ({i : ℕ | a i = 1} : Set ℕ) := h1; rw [hne] at hmem; exact hmem
      rw [ha_zero, evalBeta_zero, isLazyExpansion_iff]
      refine ⟨evalBeta_zero β, fun b hb hne_b ↦ False.elim ?_⟩
      exact hne_b ((evalBeta_eq_zero_iff hβ b).mp hb).symm

/-- **Theorem 5.1(a) (`[Theorem 1(a)]`)**: An expansion `a` of `1` in base `β > 1` is the greedy
expansion of `1` if and only if `lexLt (fun i ↦ a (k + 1 + i)) a` whenever `a k = 0`. -/
theorem theorem5_1_a {β : ℝ} (hβ : 1 < β) {a : ℕ → Fin 2} (ha : evalBeta β a = 1) :
    IsGreedyExpansion β 1 a ↔ ∀ k : ℕ, a k = 0 → lexLt (fun i ↦ a (k + 1 + i)) a := by
  rw [← ha]
  exact ⟨lemma5_2_a hβ ha.symm.le, lemma5_4_a hβ ha.le⟩

/-- **Theorem 5.1(b) (`[Theorem 1(b)]`, forward direction)**: If `a` is the unique expansion of `1`
in base `β > 1`, then `lexLt (fun i ↦ 1 - a (k + 1 + i)) a` whenever `a k = 1`. -/
theorem theorem5_1_b_only_if {β : ℝ} (hβ : 1 < β) {a : ℕ → Fin 2} (ha : evalBeta β a = 1) :
    IsUniqueExpansion β 1 a → ∀ k : ℕ, a k = 1 → lexLt (fun i ↦ 1 - a (k + 1 + i)) a := by
  rw [← ha]
  exact fun huniq ↦ (lemma5_2_b hβ ha.symm.le huniq).1

/-- **Theorem 5.1(b) (`[Theorem 1(b)]`, sharp characterization)**: An expansion `a` of `1` in base
`β > 1` is the unique expansion of `1` if and only if `lexLt (fun i ↦ a (m + 1 + i)) a` whenever
`a m = 0` and `lexLt (fun i ↦ 1 - a (k + 1 + i)) a` whenever `a k = 1`. -/
theorem theorem5_1_b {β : ℝ} (hβ : 1 < β) {a : ℕ → Fin 2} (ha : evalBeta β a = 1) :
    IsUniqueExpansion β 1 a ↔
      (∀ m : ℕ, a m = 0 → lexLt (fun i ↦ a (m + 1 + i)) a) ∧
        (∀ k : ℕ, a k = 1 → lexLt (fun i ↦ 1 - a (k + 1 + i)) a) := by
  rw [← ha]
  constructor
  · intro huniq; rcases lemma5_2_b hβ ha.symm.le huniq with ⟨h1, h0⟩; exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    exact isUniqueExpansion_iff_isGreedy_and_isLazy.mpr
      ⟨lemma5_4_a hβ ha.le h0, lemma5_4_b hβ ha.le h1⟩

private def tribonacciSeq (n : ℕ) : Fin 2 := if n % 3 = 2 then 0 else 1

private def tribonacciAlt (n : ℕ) : Fin 2 := if n < 3 then 1 else 0

private theorem exists_tribonacci_base :
    ∃ β : ℝ, 1 < β ∧ β < 2 ∧ β ^ 3 - β ^ 2 - β - 1 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 2 - x - 1
  have hf : Continuous f := by dsimp [f]; continuity
  have hf1 : f 1 = -2 := by dsimp [f]; norm_num
  have hf2 : f 2 = 1 := by dsimp [f]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by rw [hf1, hf2]; norm_num
  rcases intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf.continuousOn hmem with
    ⟨β, hβIcc, hβ0⟩
  refine ⟨β, lt_of_le_of_ne hβIcc.1 fun h1 ↦ ?_, lt_of_le_of_ne hβIcc.2 fun h2 ↦ ?_, hβ0⟩
  · rw [← h1, hf1] at hβ0; norm_num at hβ0
  · rw [h2, hf2] at hβ0; norm_num at hβ0

private theorem evalBeta_tribonacciSeq {β : ℝ} (hβ : 1 < β)
    (htrib : β ^ 3 - β ^ 2 - β - 1 = 0) :
    evalBeta β tribonacciSeq = 1 := by
  have hβ0 : β ≠ 0 := by linarith
  have hβ3_gt : 1 < β ^ 3 := one_lt_pow₀ hβ (by omega)
  have hβ3_sub : β ^ 3 - 1 ≠ 0 := by linarith
  have h0 : 0 ≤ (β ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have h1 : (β ^ 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ3_gt
  have hblock : ∀ j : ℕ,
      (∑ m ∈ Finset.range 3,
        (tribonacciSeq (3 * j + m) : ℝ) * (β ^ (3 * j + m + 1))⁻¹) =
      (β⁻¹ + (β ^ 2)⁻¹) * ((β ^ 3)⁻¹) ^ j := by
    intro j
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hm0 : tribonacciSeq (3 * j) = 1 := by simp [tribonacciSeq, Nat.mul_mod_right]
    have hm1 : tribonacciSeq (3 * j + 1) = 1 := by
      simp only [tribonacciSeq]; rw [show (3 * j + 1) % 3 = 1 by omega]; decide
    have hm2 : tribonacciSeq (3 * j + 2) = 0 := by
      simp only [tribonacciSeq]; rw [show (3 * j + 2) % 3 = 2 by omega]; decide
    rw [add_zero, hm0, hm1, hm2, fin2_one_cast, fin2_zero_cast, one_mul, one_mul, zero_mul,
      add_zero]
    have hp1 : β ^ (3 * j + 1) = β * (β ^ 3) ^ j := by rw [← pow_mul, ← pow_succ']
    have hp2 : β ^ (3 * j + 2) = β ^ 2 * (β ^ 3) ^ j := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hp1, hp2, mul_inv, mul_inv, inv_pow]; ring
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range (3 * N), (tribonacciSeq n : ℝ) * (β ^ (n + 1))⁻¹) =
        ∑ j ∈ Finset.range N, (β⁻¹ + (β ^ 2)⁻¹) * ((β ^ 3)⁻¹) ^ j := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [show 3 * (N + 1) = 3 * N + 3 by omega, Finset.sum_range_add, ih,
        hblock N, Finset.sum_range_succ]
  have hmul3 : Filter.Tendsto (fun N : ℕ ↦ 3 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩
  have hlim_lhs : Filter.Tendsto
      (fun N ↦ ∑ n ∈ Finset.range (3 * N), (tribonacciSeq n : ℝ) * (β ^ (n + 1))⁻¹)
      Filter.atTop (nhds (evalBeta β tribonacciSeq)) := by
    rw [evalBeta_def]; exact (summable_evalBeta hβ tribonacciSeq).hasSum.tendsto_sum_nat.comp hmul3
  have hlim_rhs : Filter.Tendsto
      (fun N ↦ ∑ j ∈ Finset.range N, (β⁻¹ + (β ^ 2)⁻¹) * ((β ^ 3)⁻¹) ^ j)
      Filter.atTop (nhds ((β⁻¹ + (β ^ 2)⁻¹) * (1 - (β ^ 3)⁻¹)⁻¹)) := by
    have h :=
      ((summable_geometric_of_lt_one h0 h1).mul_left (β⁻¹ + (β ^ 2)⁻¹)).hasSum.tendsto_sum_nat
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1] at h; exact h
  simp_rw [hpartial] at hlim_lhs
  rw [tendsto_nhds_unique hlim_lhs hlim_rhs]
  field_simp; linarith

private theorem evalBeta_tribonacciAlt {β : ℝ} (hβ : 1 < β)
    (htrib : β ^ 3 - β ^ 2 - β - 1 = 0) :
    evalBeta β tribonacciAlt = 1 := by
  have hβ0 : β ≠ 0 := by linarith
  rw [evalBeta_eq_add_tail hβ tribonacciAlt 3]
  have htail : (fun i ↦ tribonacciAlt (3 + i)) = fun _ ↦ 0 := funext fun i ↦ by simp [tribonacciAlt]
  have ha0 : tribonacciAlt 0 = 1 := by decide
  have ha1 : tribonacciAlt 1 = 1 := by decide
  have ha2 : tribonacciAlt 2 = 1 := by decide
  rw [htail, evalBeta_zero, mul_zero, add_zero, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, ha0, ha1, ha2, fin2_one_cast,
    one_mul, one_mul, one_mul]
  field_simp
  calc (β ^ (1 + 1) + β ^ (0 + 1)) * β ^ (2 + 1) + β ^ (0 + 1) * β ^ (1 + 1)
      = β ^ 3 * (β ^ 2 + β + 1) := by ring
    _ = β ^ 3 * β ^ 3 := by rw [show β ^ 2 + β + 1 = β ^ 3 by linarith]
    _ = β ^ (0 + 1) * β ^ (1 + 1) * β ^ (2 + 1) := by ring

/-- **Counterexample to the omitted hypothesis in Theorem 5.1(b) `[Theorem 1(b)]`**: For the
Tribonacci base $\beta \in (1, 2)$ ($\beta^3 = \beta^2 + \beta + 1$) and $a = (1, 1, 0)^\infty$,
we have $\mathrm{evalBeta}\,\beta\,a = 1$ and $(1 - a_{k+1+i})_{i \ge 0} <_L a$ whenever
$a_k = 1$, yet $a$ is not the unique expansion of $1$ because $(1, 1, 1, 0, 0, 0, \dots)$ also
evaluates to $1$. -/
theorem theorem5_1_b_counterexample :
    ∃ (β : ℝ) (a : ℕ → Fin 2),
      1 < β ∧ β < 2 ∧ evalBeta β a = 1 ∧
        (∀ k : ℕ, a k = 1 → lexLt (fun i ↦ 1 - a (k + 1 + i)) a) ∧
        ¬ IsUniqueExpansion β 1 a := by
  rcases exists_tribonacci_base with ⟨β, hβ1, hβ2, htrib⟩
  refine ⟨β, tribonacciSeq, hβ1, hβ2, evalBeta_tribonacciSeq hβ1 htrib, ?_, ?_⟩
  · intro k hk
    have hmod : k % 3 = 0 ∨ k % 3 = 1 := by
      have hlt := Nat.mod_lt k (by omega : 0 < 3)
      have hne2 : k % 3 ≠ 2 := fun h2 ↦ by simp [tribonacciSeq, h2] at hk
      omega
    rw [lexLt_iff]
    rcases hmod with h0 | h1
    · refine ⟨0, fun i hi ↦ False.elim (Nat.not_lt_zero i hi), ?_⟩
      simp [tribonacciSeq, show (k + 1 + 0) % 3 = 1 by omega]
    · refine ⟨1, fun i hi ↦ ?_, ?_⟩
      · have hi0 : i = 0 := by omega
        subst hi0; simp [tribonacciSeq, show (k + 1 + 0) % 3 = 2 by omega]
      · simp [tribonacciSeq, show (k + 1 + 1) % 3 = 0 by omega]
  · intro huniq
    have halt_eq := (isUniqueExpansion_iff.mp huniq).2 tribonacciAlt
      (evalBeta_tribonacciAlt hβ1 htrib)
    have h2 : tribonacciAlt 2 = tribonacciSeq 2 := congr_fun halt_eq 2
    simp [tribonacciAlt, tribonacciSeq] at h2

end Papers.arxiv_2412_10378
