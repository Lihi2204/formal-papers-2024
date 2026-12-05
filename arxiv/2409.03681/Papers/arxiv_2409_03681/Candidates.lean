module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.BranchingComplexity
public import Papers.arxiv_2409_03681.Caratheodory
import CslibFrontier.Computability.GenericRAM.Native.IndexFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Candidate Support Sets and Streaming Enumeration (Definition 6 & Lemma 7)

This module formalizes **Definition 6 (`def:candidates`, `main.tex:786-793`)** and
**Lemma 7 (`lem:candidates`, `main.tex:795-797`, proof `main.tex:823-838`)**:

1. **Counterexample to objective-independent Definition 6 (`main.tex:786-797`)**:
   As stated literally in `main.tex:788-792`, Definition 6 depends only on the constraint matrix `A`
   while quantifying over all right-hand sides `b` and all objective vectors `c`. We prove
   (`uniform_candidate_support_not_poly_in_m_delta`) that for every `K : ℕ` there exist `Δ ≥ 2`
   and a `1 × Δ` nonnegative matrix `A = [1, 2, …, Δ]` with pairwise distinct columns and
   `‖A‖_∞ ≤ Δ` such that every `c`-independent candidate support set has cardinality strictly
   exceeding `Δ ^ K`.
2. **Repaired Definition 6 & Lemma 7 (`IsCandidateSupportSet`, `candidateSupportSet`)**:
   Parameterizing `C = C(A, c)` by both `A` and `c` (matching the proof at `main.tex:826` and its
   invocation in Theorem 1 at `main.tex:802`), and working over general `A ∈ ℤ^{m × n}`, we
   construct `candidateSupportSet A c Δ` by enumerating all `b' ∈ {-ΓΔ, …, ΓΔ}^m` with
   `Γ = gammaUpper m Δ`, invoking Algorithm 1 (`branchAlg`) with `σ = Γ`, and retaining `{0, 1}`
   solutions satisfying `2 ^ ‖x‖₁ ≤ (‖x‖₁ * Δ + 1) ^ m`. We prove:
   - Property (i): `∀ x ∈ C, (∀ j, x j ≤ 1) ∧ (‖x‖₁ : ℝ) ≤ gammaReal m Δ`.
   - Property (ii): for every bounded feasible `(A, b, c)` there is an optimal `x*` with
     `supportIndicator x* ∈ C`.
   - Size bound: `|C| ≤ (2 * Γ * Δ + 1) ^ m ≤ (m * Δ) ^ (8 * m)` for `1 ≤ m` and `2 ≤ Δ`.
3. **Streaming polynomial-space enumeration (`streamCandidatesCertificate`)**:
   Using `Cslib.GenericRAM.IndexFold.certificate_factorTimePolySpace`, we construct a native
   Turing-machine streaming enumerator that folds any polynomial-space per-candidate callback
   across all `(2 * Γ * Δ + 1) ^ m` box indices in factored time
   `((2 * Γ * Δ + 1) ^ m + 1) * (K_branch + K_cb) * poly(I)` and polynomial space.

## Main definitions

* `Papers.arxiv_2409_03681.IsUniformCandidateSupportSet`: literal `c`-independent Def 6.
* `Papers.arxiv_2409_03681.IsCandidateSupportSet`: repaired `(A, c)`-dependent Def 6.
* `Papers.arxiv_2409_03681.candidateSupportSet`: explicit candidate support set of Lemma 7.
* `Papers.arxiv_2409_03681.candidateFromIdxList`: list-level candidate generator for index `idx`.
* `Papers.arxiv_2409_03681.streamCandidatesCertificate`: streaming `IndexFold` enumerator.

## Main results

* `Papers.arxiv_2409_03681.uniform_candidate_support_not_poly_in_m_delta`: disproof of
  `c`-independent Lemma 7 even for `m = 1` with distinct positive columns.
* `Papers.arxiv_2409_03681.candidateSupportSet_isCandidateSupportSet`: correctness of Lemma 7.
* `Papers.arxiv_2409_03681.card_candidateSupportSet_le_pow`: `|C| ≤ (m * Δ) ^ (8 * m)`.
* `Papers.arxiv_2409_03681.candidateEnum_factorTimePolySpace`: Lemma 7 time/space certificate.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime

section UniformCounterexample

/-- Literal `c`-independent Definition 6 (`def:candidates`, `main.tex:786-793`), quantifying over
all right-hand sides `b` and all objective vectors `c`. -/
@[expose] def IsUniformCandidateSupportSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ)
    (C : Finset (Fin n → ℕ)) : Prop :=
  (∀ x ∈ C, (∀ j, x j ≤ 1) ∧ (l1Norm x : ℝ) ≤ gammaReal m Δ) ∧
  (∀ (b : Fin m → ℤ) (c : Fin n → ℤ),
    (∃ x, IsFeasible A b x) → IsBounded A b c →
    ∃ x, IsOptimal A b c x ∧ supportIndicator x ∈ C)

private lemma exists_strictMono_primes (r : ℕ) :
    ∃ q : Fin r → ℕ, (∀ i, (q i).Prime) ∧ StrictMono q := by
  induction r with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨q, hqp, hqm⟩ := ih
    let bound := (Finset.univ.sup q) + 1
    obtain ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes bound
    refine ⟨Fin.snoc q p, fun i ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hp
      · simpa using hqp j
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · intro hij
        exact (not_lt.mpr (Fin.le_last j) hij).elim
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hle : q i' ≤ Finset.univ.sup q := Finset.le_sup (Finset.mem_univ i')
          dsimp only [bound] at hpb
          omega
        · intro hij
          simp only [Fin.snoc_castSucc]
          exact hqm (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- **Formalization Note counterexample (`main.tex:786-797`)**: Even for `m = 1` and the
nonnegative `1 × Δ` matrix `A = [1, 2, …, Δ]` with pairwise distinct columns and `‖A‖_∞ ≤ Δ`,
no `c`-independent candidate support set has cardinality bounded by `(m * Δ) ^ K = Δ ^ K`. -/
theorem uniform_candidate_support_not_poly_in_m_delta (K : ℕ) :
    ∃ (Δ : ℕ) (A : Matrix (Fin 1) (Fin Δ) ℤ),
      2 ≤ Δ ∧
      (∀ j, 0 ≤ A 0 j) ∧
      InfNormLe A Δ ∧
      Function.Injective (fun j : Fin Δ ↦ A 0 j) ∧
      ∀ C : Finset (Fin Δ → ℕ), IsUniformCandidateSupportSet A Δ C → Δ ^ K < C.card := by
  set r := K + 1
  obtain ⟨q, hqp, hqm⟩ := exists_strictMono_primes r
  have hq_inj : Function.Injective q := hqm.injective
  have hq_ge2 : ∀ i : Fin r, 2 ≤ q i := fun i ↦ (hqp i).two_le
  set P : ℕ := ∏ i : Fin r, q i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ (hqp i).pos
  have hP_ge2 : 2 ≤ P := by
    have h0 : q ⟨0, by omega⟩ ∣ P := Finset.dvd_prod_of_mem q (Finset.mem_univ _)
    exact le_trans (hq_ge2 ⟨0, by omega⟩) (Nat.le_of_dvd hP_pos h0)
  have hqi_dvd_P : ∀ i : Fin r, q i ∣ P := fun i ↦ Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  have hP_div_eq : ∀ i : Fin r, P / q i = ∏ j ∈ Finset.univ.erase i, q j := by
    intro i
    have hmul : q i * (∏ j ∈ Finset.univ.erase i, q j) = P :=
      Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)
    rw [← hmul, Nat.mul_div_cancel_left _ (hqp i).pos]
  have hP_div_pos : ∀ i : Fin r, 0 < P / q i := by
    intro i
    rw [hP_div_eq i]
    exact Finset.prod_pos fun j _ ↦ (hqp j).pos
  have hP_div_lt : ∀ i : Fin r, P / q i < P := by
    intro i
    exact Nat.div_lt_self hP_pos (hq_ge2 i)
  have hqi_ndvd : ∀ i : Fin r, ¬ q i ∣ P / q i := by
    intro i hdvd
    rw [hP_div_eq i] at hdvd
    have hprod_dvd : ∀ s : Finset (Fin r), q i ∣ ∏ j ∈ s, q j → ∃ j ∈ s, q i ∣ q j := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro h1
        have hle := Nat.le_of_dvd Nat.one_pos h1
        have := hq_ge2 i
        omega
      | @insert a t ha ih =>
        intro hmul
        rw [Finset.prod_insert ha] at hmul
        rcases (hqp i).dvd_mul.mp hmul with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a t, h1⟩
        · obtain ⟨j, hj, hjd⟩ := ih h2
          exact ⟨j, Finset.mem_insert_of_mem hj, hjd⟩
    obtain ⟨j, hj_mem, hj_dvd⟩ := hprod_dvd (Finset.univ.erase i) hdvd
    have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
    have heq : q i = q j := (Nat.prime_dvd_prime_iff_eq (hqp i) (hqp j)).mp hj_dvd
    exact hji (hq_inj heq.symm)
  have hqi_dvd_other : ∀ i j : Fin r, j ≠ i → q i ∣ P / q j := by
    intro i j hji
    rw [hP_div_eq j]
    exact Finset.dvd_prod_of_mem q (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)
  set M : ℕ := P ^ K + 2
  set Δ : ℕ := M * P
  have hM_pos : 0 < M := by omega
  have hΔ_ge2 : 2 ≤ Δ := by
    have : 1 * 2 ≤ M * P := Nat.mul_le_mul (by omega) hP_ge2
    omega
  let A : Matrix (Fin 1) (Fin Δ) ℤ := fun _ j ↦ (j.val + 1 : ℤ)
  refine ⟨Δ, A, hΔ_ge2, fun j ↦ by simp [A]; omega, fun i j ↦ ?_, fun j₁ j₂ h ↦ ?_, ?_⟩
  · simp only [A]
    rw [abs_of_nonneg (by omega)]
    have := j.isLt
    omega
  · simp only [A] at h
    exact Fin.ext (by omega)
  intro C hC
  let valOf : (Fin r → Fin M) → Fin r → ℕ := fun u i ↦ P * (u i).val + P / q i
  have hval_pos : ∀ u i, 0 < valOf u i := fun u i ↦ by
    dsimp only [valOf]
    have := hP_div_pos i
    omega
  have hval_le : ∀ u i, valOf u i ≤ Δ := fun u i ↦ by
    dsimp only [valOf, Δ]
    have hu : (u i).val + 1 ≤ M := (u i).isLt
    have hlt := hP_div_lt i
    have hmul : P * ((u i).val + 1) ≤ P * M := Nat.mul_le_mul_left P hu
    have hcomm : P * M = M * P := Nat.mul_comm P M
    nlinarith
  have hval_dvd_iff : ∀ u (i j : Fin r), q i ∣ valOf u j ↔ j ≠ i := by
    intro u i j
    dsimp only [valOf]
    have hmul : q i ∣ P * (u j).val := dvd_mul_of_dvd_left (hqi_dvd_P i) _
    rw [Nat.dvd_add_right hmul]
    constructor
    · intro hdvd hji
      rcases hji with rfl
      exact hqi_ndvd j hdvd
    · intro hji
      exact hqi_dvd_other i j hji
  let colOf : (Fin r → Fin M) → Fin r → Fin Δ := fun u i ↦
    ⟨valOf u i - 1, by have h1 := hval_pos u i; have h2 := hval_le u i; omega⟩
  have hcol_val : ∀ u i, (colOf u i).val + 1 = valOf u i := fun u i ↦ by
    dsimp only [colOf]; have := hval_pos u i; omega
  have hcol_inj : ∀ u, Function.Injective (colOf u) := by
    intro u i j hij
    have hveq : valOf u i = valOf u j := by
      have := congrArg Fin.val hij
      have h1 := hcol_val u i
      have h2 := hcol_val u j
      omega
    by_contra hne
    have hd1 : q i ∣ valOf u j := (hval_dvd_iff u i j).mpr (Ne.symm hne)
    rw [← hveq] at hd1
    exact ((hval_dvd_iff u i i).mp hd1) rfl
  let indOf : (Fin r → Fin M) → (Fin Δ → ℕ) := fun u j ↦
    if ∃ i : Fin r, colOf u i = j then 1 else 0
  have hind_mem : ∀ u, indOf u ∈ C := by
    intro u
    let b : Fin 1 → ℤ := fun _ ↦ ∑ i : Fin r, (valOf u i : ℤ)
    let c : Fin Δ → ℤ := fun j ↦ if ∃ i : Fin r, colOf u i = j then 0 else 1
    have hfeas_ind : IsFeasible A b (indOf u) := by
      ext row
      fin_cases row
      simp only [mulVec, dotProduct, A, toIntVec_apply, b]
      have hfilter : ∑ j : Fin Δ, ((j.val + 1 : ℤ) * (indOf u j : ℤ)) =
          ∑ j ∈ Finset.univ.image (colOf u), (j.val + 1 : ℤ) := by
        have hset : Finset.univ.image (colOf u) =
            Finset.univ.filter (fun j : Fin Δ ↦ ∃ i : Fin r, colOf u i = j) := by
          ext j; simp
        rw [hset, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [indOf]
        split_ifs <;> simp
      rw [hfilter, Finset.sum_image (fun i _ j _ h ↦ hcol_inj u h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact_mod_cast hcol_val u i
    have hobj_ind : objVal c (indOf u) = 0 := by
      rw [objVal_eq_dotProduct, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [c, indOf, toIntVec_apply]
      split_ifs <;> simp
    have hbdd : IsBounded A b c := by
      refine ⟨0, fun y _ ↦ ?_⟩
      rw [objVal_eq_dotProduct, dotProduct]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have hcj : 0 ≤ c j := by simp only [c]; split_ifs <;> norm_num
      exact mul_nonneg hcj (Int.natCast_nonneg _)
    obtain ⟨x, hx_opt, hx_mem⟩ := hC.2 b c ⟨indOf u, hfeas_ind⟩ hbdd
    have hx_cost : objVal c x = 0 := by
      have h1 : objVal c x ≤ 0 := hobj_ind ▸ hx_opt.2 (indOf u) hfeas_ind
      have h2 : 0 ≤ objVal c x := by
        rw [objVal_eq_dotProduct, dotProduct]
        refine Finset.sum_nonneg fun j _ ↦ ?_
        have hcj : 0 ≤ c j := by simp only [c]; split_ifs <;> norm_num
        exact mul_nonneg hcj (Int.natCast_nonneg _)
      omega
    have hx_zero_out : ∀ j : Fin Δ, (¬ ∃ i : Fin r, colOf u i = j) → x j = 0 := by
      intro j hj
      by_contra hne
      have hpos : (1 : ℤ) ≤ c j * (x j : ℤ) := by
        simp only [c, hj, ↓reduceIte, one_mul]
        omega
      have hge : c j * (x j : ℤ) ≤ objVal c x := by
        rw [objVal_eq_dotProduct, dotProduct]
        exact Finset.single_le_sum (f := fun k : Fin Δ ↦ c k * toIntVec x k)
          (fun k _ ↦ by
            have hck : 0 ≤ c k := by simp only [c]; split_ifs <;> norm_num
            exact mul_nonneg hck (Int.natCast_nonneg _))
          (Finset.mem_univ j)
      omega
    have hAx_nat : ∑ i : Fin r, valOf u i * x (colOf u i) = ∑ i : Fin r, valOf u i := by
      have h0 := congrFun hx_opt.1 0
      simp only [mulVec, dotProduct, A, toIntVec_apply, b] at h0
      have hsupp : ∑ j : Fin Δ, ((j.val + 1 : ℤ) * (x j : ℤ)) =
          ∑ i : Fin r, ((valOf u i : ℤ) * (x (colOf u i) : ℤ)) := by
        have hset : Finset.univ.image (colOf u) =
            Finset.univ.filter (fun j : Fin Δ ↦ ∃ i : Fin r, colOf u i = j) := by
          ext j; simp
        have hfilt : ∑ j : Fin Δ, ((j.val + 1 : ℤ) * (x j : ℤ)) =
            ∑ j ∈ Finset.univ.image (colOf u), ((j.val + 1 : ℤ) * (x j : ℤ)) := by
          rw [hset, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h : ∃ i : Fin r, colOf u i = j
          · simp [h]
          · simp [h, hx_zero_out j h]
        rw [hfilt, Finset.sum_image (fun i _ j _ h ↦ hcol_inj u h)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have := hcol_val u i
        exact_mod_cast congrArg (fun t : ℕ ↦ (t : ℤ) * (x (colOf u i) : ℤ)) this
      rw [hsupp] at h0
      exact_mod_cast h0
    have hx_pos_in : ∀ i : Fin r, x (colOf u i) ≠ 0 := by
      intro i hzero
      have hlhs_dvd : q i ∣ ∑ j : Fin r, valOf u j * x (colOf u j) := by
        refine Finset.dvd_sum fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp [hzero]
        · exact dvd_mul_of_dvd_left ((hval_dvd_iff u i j).mpr hji) _
      rw [hAx_nat] at hlhs_dvd
      have hsplit : ∑ j : Fin r, valOf u j =
          valOf u i + ∑ j ∈ Finset.univ.erase i, valOf u j :=
        (Finset.add_sum_erase Finset.univ (valOf u) (Finset.mem_univ i)).symm
      rw [hsplit] at hlhs_dvd
      have herase_dvd : q i ∣ ∑ j ∈ Finset.univ.erase i, valOf u j :=
        Finset.dvd_sum fun j hj ↦ (hval_dvd_iff u i j).mpr (Finset.mem_erase.mp hj).1
      have hqi_self : q i ∣ valOf u i := (Nat.dvd_add_left herase_dvd).mp hlhs_dvd
      exact ((hval_dvd_iff u i i).mp hqi_self) rfl
    have heq_ind : supportIndicator x = indOf u := by
      ext j
      simp only [supportIndicator_apply, indOf]
      by_cases hj : ∃ i : Fin r, colOf u i = j
      · rcases hj with ⟨i, rfl⟩
        have hne := hx_pos_in i
        simp [hne]
      · have h0 := hx_zero_out j hj
        simp [h0, hj]
    rwa [← heq_ind]
  have hind_inj : Function.Injective indOf := by
    intro u₁ u₂ heq
    funext i
    have hmem : indOf u₂ (colOf u₁ i) = 1 := by
      rw [← heq]; simp [indOf]
    have hex : ∃ j : Fin r, colOf u₂ j = colOf u₁ i := by
      by_contra hno
      simp [indOf, hno] at hmem
    rcases hex with ⟨j, hj⟩
    have hveq : valOf u₂ j = valOf u₁ i := by
      have := congrArg Fin.val hj
      have h1 := hcol_val u₁ i
      have h2 := hcol_val u₂ j
      omega
    have hji : j = i := by
      by_contra hne
      have hdvd : q i ∣ valOf u₂ j := (hval_dvd_iff u₂ i j).mpr hne
      rw [hveq] at hdvd
      exact ((hval_dvd_iff u₁ i i).mp hdvd) rfl
    rcases hji with rfl
    dsimp only [valOf] at hveq
    have hu_eq : (u₂ j).val = (u₁ j).val := by
      have : P * (u₂ j).val = P * (u₁ j).val := by omega
      exact Nat.eq_of_mul_eq_mul_left hP_pos this
    exact Fin.ext hu_eq.symm
  have hcard_ge : M ^ r ≤ C.card := by
    have hsub : Finset.univ.image indOf ⊆ C := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      exact hind_mem u
    have hcard_im : (Finset.univ.image indOf).card = M ^ r := by
      rw [Finset.card_image_of_injective _ hind_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    exact hcard_im ▸ Finset.card_le_card hsub
  have hpow_lt : Δ ^ K < M ^ r := by
    have hM_gt : P ^ K < M := by dsimp only [M]; omega
    have hMK_pos : 0 < M ^ K := Nat.pos_of_ne_zero (pow_ne_zero K hM_pos.ne')
    calc Δ ^ K = (M * P) ^ K := rfl
      _ = M ^ K * P ^ K := Nat.mul_pow M P K
      _ < M ^ K * M := Nat.mul_lt_mul_of_pos_left hM_gt hMK_pos
      _ = M ^ r := by rw [pow_succ]
  exact lt_of_lt_of_le hpow_lt hcard_ge

end UniformCounterexample

section RepairedCandidates

/-- **Repaired Definition 6 (`def:candidates`, `main.tex:786-793`)**: For a constraint matrix
`A ∈ ℤ^{m × n}`, objective vector `c ∈ ℤ^n`, and entrywise bound `Δ`, a set `C ⊆ {0, 1}^n` is a
candidate support set for `(A, c)` if:
- (i) every `x ∈ C` is `{0, 1}`-valued with `(‖x‖₁ : ℝ) ≤ gammaReal m Δ`;
- (ii) for every `b ∈ ℤ^m` making Equation `(1)` feasible and bounded, there exists an optimal
  solution `x*` with `supportIndicator x* ∈ C`. -/
@[expose] def IsCandidateSupportSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ)
    (Δ : ℕ) (C : Finset (Fin n → ℕ)) : Prop :=
  (∀ x ∈ C, (∀ j, x j ≤ 1) ∧ (l1Norm x : ℝ) ≤ gammaReal m Δ) ∧
  (∀ b : Fin m → ℤ, (∃ x, IsFeasible A b x) → IsBounded A b c →
    ∃ x, IsOptimal A b c x ∧ supportIndicator x ∈ C)

/-- Candidate support vector produced from mixed-radix box index `idx` by running Algorithm 1
with `σ = s = gammaUpper m Δ` on `b' = decodeBox m (Γ * Δ) idx` and filtering to `{0, 1}^n`
vectors satisfying `2 ^ ‖x‖₁ ≤ (‖x‖₁ * Δ + 1) ^ m`. -/
@[expose] def candidateFromIdx {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ)
    (Δ idx : ℕ) : Option (Fin n → ℕ) :=
  let Γ := gammaUpper m Δ
  let b' := decodeBox m (Γ * Δ) idx
  match branchAlg A b' c Γ Δ Γ with
  | none => none
  | some x =>
    if (∀ j, x j ≤ 1) ∧ 2 ^ l1Norm x ≤ (l1Norm x * Δ + 1) ^ m then some x else none

/-- Explicit candidate support set of **Lemma 7 (`lem:candidates`)** obtained by collecting all
filtered outputs of `candidateFromIdx` over `0 ≤ idx < (2 * (gammaUpper m Δ * Δ) + 1) ^ m`. -/
@[expose] def candidateSupportSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ)
    (Δ : ℕ) : Finset (Fin n → ℕ) :=
  let Γ := gammaUpper m Δ
  let boxCount := (2 * (Γ * Δ) + 1) ^ m
  (Finset.range boxCount).biUnion fun idx ↦
    match candidateFromIdx A c Δ idx with
    | none => ∅
    | some x => {x}

theorem mem_candidateSupportSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {c : Fin n → ℤ}
    {Δ : ℕ} {x : Fin n → ℕ} :
    x ∈ candidateSupportSet A c Δ ↔
      ∃ idx < (2 * (gammaUpper m Δ * Δ) + 1) ^ m, candidateFromIdx A c Δ idx = some x := by
  unfold candidateSupportSet
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨idx, hidx, hx⟩
    cases h : candidateFromIdx A c Δ idx with
    | none => simp [h] at hx
    | some y =>
      simp only [h, Finset.mem_singleton] at hx
      subst hx
      exact ⟨idx, hidx, h⟩
  · rintro ⟨idx, hidx, h⟩
    exact ⟨idx, hidx, by simp [h]⟩

/-- **Correctness of Lemma 7 (`lem:candidates`, `main.tex:795-797`, `823-838`)**:
for any `A ∈ ℤ^{m × n}` with `‖A‖_∞ ≤ Δ` (`1 ≤ Δ`) and any `c ∈ ℤ^n`, `candidateSupportSet A c Δ`
is a candidate support set for `(A, c)`. -/
theorem candidateSupportSet_isCandidateSupportSet {m n Δ : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {c : Fin n → ℤ} (hΔ : 1 ≤ Δ) (hA : InfNormLe A Δ) :
    IsCandidateSupportSet A c Δ (candidateSupportSet A c Δ) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases mem_candidateSupportSet_iff.mp hx with ⟨idx, _, hcand⟩
    unfold candidateFromIdx at hcand
    dsimp only at hcand
    cases hb : branchAlg A (decodeBox m (gammaUpper m Δ * Δ) idx) c (gammaUpper m Δ) Δ
        (gammaUpper m Δ) with
    | none => simp [hb] at hcand
    | some y =>
      simp only [hb] at hcand
      split_ifs at hcand with hchk
      injection hcand with hyx
      subst hyx
      exact ⟨hchk.1, le_gammaReal_of_two_pow_le hΔ hchk.2⟩
  · intro b hfeas hbdd
    obtain ⟨x, hx_lex, _⟩ := exists_unique_isLexMinOptimal hfeas hbdd
    refine ⟨x, hx_lex.1, ?_⟩
    obtain ⟨hx'_01, hbdd', hx'_lex, hsupp_eq⟩ := supportIndicator_isLexMinOptimal hx_lex
    set x' := supportIndicator x
    set b' := A *ᵥ toIntVec x'
    set Γ := gammaUpper m Δ
    have hcara : (l0Norm x : ℝ) ≤ gammaReal m Δ :=
      le_gammaReal_of_two_pow_le hΔ (two_pow_l0Norm_le_of_isLexMinOptimal hA hx_lex)
    have hl0_le_Γ : l0Norm x' ≤ Γ := by
      have h1 : (l0Norm x : ℝ) ≤ (Γ : ℝ) :=
        le_trans hcara (gammaReal_le_gammaUpper m Δ hΔ)
      have h2 : l0Norm x ≤ Γ := by exact_mod_cast h1
      simpa [x', l0Norm_supportIndicator] using h2
    have hl1_eq_l0 : l1Norm x' = l0Norm x' := by
      simp [x', l1Norm_supportIndicator, l0Norm_supportIndicator]
    have hl1_le_Γ : l1Norm x' ≤ Γ := hl1_eq_l0 ▸ hl0_le_Γ
    have hb'_box : ∀ i : Fin m, |b' i| ≤ ((Γ * Δ : ℕ) : ℤ) := by
      intro i
      calc |b' i| ≤ (l1Norm x' : ℤ) * (Δ : ℤ) := abs_mulVec_le_l1Norm_mul hA x' i
        _ ≤ (Γ : ℤ) * (Δ : ℤ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hl1_le_Γ) (by omega)
        _ = ((Γ * Δ : ℕ) : ℤ) := by push_cast; rfl
    let idx := encodeBox (Γ * Δ) b'
    have hidx_lt : idx < (2 * (Γ * Δ) + 1) ^ m := encodeBox_lt (Γ * Δ) hb'_box
    have hdec : decodeBox m (Γ * Δ) idx = b' := decodeBox_encodeBox (Γ * Δ) hb'_box
    have hbranch : branchAlg A b' c Γ Δ Γ = some x' :=
      branchAlg_eq_some_of_isLexMinOptimal hA hx'_lex hl1_le_Γ hl0_le_Γ
    have htwo_pow : 2 ^ l1Norm x' ≤ (l1Norm x' * Δ + 1) ^ m := by
      rw [hl1_eq_l0]
      exact two_pow_l0Norm_le_of_isLexMinOptimal hA hx'_lex
    have hle1 : ∀ j, x' j ≤ 1 := fun j ↦ by
      rcases hx'_01 j with h0 | h1 <;> omega
    rw [mem_candidateSupportSet_iff]
    refine ⟨idx, hidx_lt, ?_⟩
    unfold candidateFromIdx
    dsimp only
    rw [hdec, hbranch]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hle1, htwo_pow⟩ h

/-- Exact cardinality upper bound for `candidateSupportSet`: at most `(2 * Γ * Δ + 1) ^ m`. -/
theorem card_candidateSupportSet_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ)
    (Δ : ℕ) :
    (candidateSupportSet A c Δ).card ≤ (2 * (gammaUpper m Δ * Δ) + 1) ^ m := by
  unfold candidateSupportSet
  calc ((Finset.range ((2 * (gammaUpper m Δ * Δ) + 1) ^ m)).biUnion fun idx ↦
          match candidateFromIdx A c Δ idx with | none => ∅ | some x => {x}).card
      ≤ ∑ idx ∈ Finset.range ((2 * (gammaUpper m Δ * Δ) + 1) ^ m),
          (match candidateFromIdx A c Δ idx with
          | none => (∅ : Finset (Fin n → ℕ))
          | some x => {x}).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _idx ∈ Finset.range ((2 * (gammaUpper m Δ * Δ) + 1) ^ m), 1 := by
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        cases candidateFromIdx A c Δ idx <;> simp
    _ = (2 * (gammaUpper m Δ * Δ) + 1) ^ m := by simp

/-- Elementary polynomial bound `2 * (gammaUpper m Δ * Δ) + 1 ≤ (m * Δ) ^ 8` for `m ≥ 1, Δ ≥ 2`. -/
theorem two_mul_gammaUpper_mul_add_one_le {m Δ : ℕ} (hm : 1 ≤ m) (hΔ : 2 ≤ Δ) :
    2 * (gammaUpper m Δ * Δ) + 1 ≤ (m * Δ) ^ 8 := by
  have hlog_m : Nat.log 2 (m + 1) ≤ m + 1 := Nat.log_le_self 2 (m + 1)
  have hlog_Δ : Nat.log 2 Δ ≤ Δ := Nat.log_le_self 2 Δ
  set P := m * Δ
  have hP2 : 2 ≤ P := by
    have : 1 * 2 ≤ m * Δ := Nat.mul_le_mul hm hΔ
    omega
  have hm_le_P : m ≤ P := Nat.le_mul_of_pos_right m (by omega)
  have hΔ_le_P : Δ ≤ P := Nat.le_mul_of_pos_left Δ hm
  have hgamma : gammaUpper m Δ ≤ 20 * m * P := by
    rw [gammaUpper_eq]
    have h1 : m + 1 ≤ 2 * m := by omega
    have h2 : Nat.log 2 (m + 1) + Nat.log 2 Δ + 4 ≤ 5 * P := by omega
    calc 2 * (m + 1) * (Nat.log 2 (m + 1) + Nat.log 2 Δ + 4)
        ≤ 2 * (2 * m) * (5 * P) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 20 * m * P := by ring
  have hprod : 2 * (gammaUpper m Δ * Δ) + 1 ≤ 41 * P ^ 2 := by
    have h1 : gammaUpper m Δ * Δ ≤ 20 * P ^ 2 := by
      calc gammaUpper m Δ * Δ ≤ (20 * m * P) * Δ := Nat.mul_le_mul_right Δ hgamma
        _ = 20 * P ^ 2 := by dsimp only [P]; ring
    have hP2_pos : 1 ≤ P ^ 2 := by nlinarith
    omega
  have hP6 : 64 ≤ P ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ P ^ 6 := Nat.pow_le_pow_left hP2 6
  calc 2 * (gammaUpper m Δ * Δ) + 1
      ≤ 41 * P ^ 2 := hprod
    _ ≤ P ^ 6 * P ^ 2 := Nat.mul_le_mul_right (P ^ 2) (by omega)
    _ = P ^ 8 := by ring

/-- **Size bound of Lemma 7 (`lem:candidates`)**: `|C| ≤ (m * Δ) ^ (8 * m)` for `1 ≤ m, 2 ≤ Δ`. -/
theorem card_candidateSupportSet_le_pow {m n Δ : ℕ} (hm : 1 ≤ m) (hΔ : 2 ≤ Δ)
    (A : Matrix (Fin m) (Fin n) ℤ) (c : Fin n → ℤ) :
    (candidateSupportSet A c Δ).card ≤ (m * Δ) ^ (8 * m) := by
  calc (candidateSupportSet A c Δ).card
      ≤ (2 * (gammaUpper m Δ * Δ) + 1) ^ m := card_candidateSupportSet_le A c Δ
    _ ≤ ((m * Δ) ^ 8) ^ m := Nat.pow_le_pow_left (two_mul_gammaUpper_mul_add_one_le hm hΔ) m
    _ = (m * Δ) ^ (8 * m) := (pow_mul (m * Δ) 8 m).symm

/-- Asymptotic branching-factor bound for Lemma 7: the total candidate enumeration factor is bounded
by `(m * Δ) ^ (9 * m * (⌊log₂ Γ⌋ + 2))` for `1 ≤ m` and `2 ≤ Δ`. -/
theorem candidateEnum_factor_le_pow {m Δ : ℕ} (hm : 1 ≤ m) (hΔ : 2 ≤ Δ) :
    let Γ := gammaUpper m Δ
    let box := (2 * (Γ * Δ) + 1) ^ m
    (box + 1) * (2 * box) ^ (Nat.log 2 Γ + 1) ≤ (m * Δ) ^ (9 * m * (Nat.log 2 Γ + 2)) := by
  intro Γ box
  have hbox_pos : 1 ≤ box := Nat.one_le_pow m _ (by omega)
  have hbase : 2 * box ≤ (m * Δ) ^ (9 * m) := by
    have hP2 : 2 ≤ m * Δ := by
      have : 1 * 2 ≤ m * Δ := Nat.mul_le_mul hm hΔ
      omega
    have h2le : 2 ≤ (m * Δ) ^ m := le_trans hP2 (Nat.le_self_pow (by omega) (m * Δ))
    have hbox_le : box ≤ (m * Δ) ^ (8 * m) := by
      calc box ≤ ((m * Δ) ^ 8) ^ m :=
            Nat.pow_le_pow_left (two_mul_gammaUpper_mul_add_one_le hm hΔ) m
        _ = (m * Δ) ^ (8 * m) := (pow_mul (m * Δ) 8 m).symm
    calc 2 * box ≤ (m * Δ) ^ m * (m * Δ) ^ (8 * m) := Nat.mul_le_mul h2le hbox_le
      _ = (m * Δ) ^ (m + 8 * m) := (pow_add _ _ _).symm
      _ = (m * Δ) ^ (9 * m) := by congr 1; omega
  calc (box + 1) * (2 * box) ^ (Nat.log 2 Γ + 1)
      ≤ (2 * box) * (2 * box) ^ (Nat.log 2 Γ + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = (2 * box) ^ (Nat.log 2 Γ + 2) := (pow_succ' _ _).symm
    _ ≤ ((m * Δ) ^ (9 * m)) ^ (Nat.log 2 Γ + 2) := Nat.pow_le_pow_left hbase _
    _ = (m * Δ) ^ (9 * m * (Nat.log 2 Γ + 2)) := (pow_mul _ _ _).symm

end RepairedCandidates

section StreamingCandidates

open EqILPInput BranchInput

/-- List-level `gammaUpper m Δ` computed in unary (bounded by `poly(m, log Δ)`). -/
theorem gammaUpper_poly_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ gammaUpper p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  let encP := encPair encUnary encNat
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) encP encUnary := fst encUnary encNat
  have hΔ : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) encP encNat := snd encUnary encNat
  have hm1 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 + 1) encP encUnary :=
    unary_add.comp (hm.prod (const 1))
  have hlogm : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.log 2 (p.1 + 1)) encP encUnary :=
    binary_log_two.comp (unary_to_binary.comp hm1)
  have hlogΔ : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.log 2 p.2) encP encUnary :=
    binary_log_two.comp hΔ
  have hsum : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ Nat.log 2 (p.1 + 1) + Nat.log 2 p.2 + 4) encP encUnary :=
    unary_add.comp ((unary_add.comp (hlogm.prod hlogΔ)).prod (const 4))
  exact (unary_mul.comp ((unary_mul.comp ((const 2).prod hm1)).prod hsum)).of_enc_eq fun p ↦
    congrArg encUnary (gammaUpper_eq p.1 p.2)

/-- List-level `gammaUpper m Δ` in binary. -/
theorem gammaUpper_poly_binary :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ gammaUpper p.1 p.2)
      (encPair encUnary encNat) encNat :=
  unary_to_binary.comp gammaUpper_poly_unary

/-- List-level candidate generator for box index `idx`: solves the subproblem `b' = decodeBox`
via `branchSolve` and filters to `{0, 1}` vectors passing `2 ^ k ≤ (k * Δ + 1) ^ m`. -/
@[expose] def candidateFromIdxList (P : EqILPInput) (Δ idx : ℕ) : EqSolOutput :=
  let Γ := gammaUpper P.numRows Δ
  let b' := decodeBoxList P.numRows (Γ * Δ) idx
  let inp : BranchInput :=
    { prog := { P with rhs := b' }, sigma := Γ, delta := Δ, supportBound := Γ }
  (branchSolve inp).elim none fun xs ↦
    let is01 := xs.all fun v ↦ decide (v ≤ 1)
    let k := listNatSum xs
    let okSparsity :=
      decide (k ≤ Γ) && decide (natPowUnary 2 k ≤ natPowUnary (k * Δ + 1) P.numRows)
    if is01 && okSparsity then some xs else none

/-- Exact agreement between `candidateFromIdxList` and `candidateFromIdx`. -/
theorem candidateFromIdxList_eq_map (P : EqILPInput) (Δ idx : ℕ) :
    candidateFromIdxList P Δ idx =
      (candidateFromIdx P.toMatrix P.toObj Δ idx).map List.ofFn := by
  unfold candidateFromIdxList candidateFromIdx
  dsimp only
  set Γ := gammaUpper P.numRows Δ
  set b' := decodeBox P.numRows (Γ * Δ) idx
  have hb'_eq :
      ({ P with rhs := decodeBoxList P.numRows (Γ * Δ) idx } : EqILPInput).toRhs = b' := by
    ext r
    simp only [EqILPInput.toRhs_apply, decodeBoxList_eq_ofFn, getD_ofFn_int, r.isLt, dite_true, b']
  have hsolve : branchSolve
      { prog := { P with rhs := decodeBoxList P.numRows (Γ * Δ) idx }
        sigma := Γ, delta := Δ, supportBound := Γ } =
      (branchAlg P.toMatrix b' P.toObj Γ Δ Γ).map List.ofFn := by
    rw [branchSolve_eq_branchAlg]
    have hM : ({ P with rhs := decodeBoxList P.numRows (Γ * Δ) idx } : EqILPInput).toMatrix =
        P.toMatrix := rfl
    have hO : ({ P with rhs := decodeBoxList P.numRows (Γ * Δ) idx } : EqILPInput).toObj =
        P.toObj := rfl
    rw [hM, hO, hb'_eq]
  rw [hsolve]
  cases hba : branchAlg P.toMatrix b' P.toObj Γ Δ Γ with
  | none => rfl
  | some x =>
    obtain ⟨_, hl1_le_Γ, _⟩ := branchAlg_sound _ _ _ _ _ _ x hba
    simp only [Option.map_some, Option.elim_some, listNatSum_ofFn, natPowUnary_eq]
    have h01_iff : ((List.ofFn x).all fun v ↦ decide (v ≤ 1)) = true ↔ ∀ j, x j ≤ 1 := by
      simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
      exact ⟨fun h j ↦ h (x j) ⟨j, rfl⟩, fun h _ ⟨j, hj⟩ ↦ hj ▸ h j⟩
    have hcond_iff : (((List.ofFn x).all fun v ↦ decide (v ≤ 1)) &&
        (decide (l1Norm x ≤ Γ) && decide (2 ^ l1Norm x ≤ (l1Norm x * Δ + 1) ^ P.numRows))) = true ↔
        (∀ j, x j ≤ 1) ∧ 2 ^ l1Norm x ≤ (l1Norm x * Δ + 1) ^ P.numRows := by
      rw [Bool.and_eq_true, Bool.and_eq_true, h01_iff, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hl1_le_Γ, h2⟩⟩
    by_cases hc : (∀ j, x j ≤ 1) ∧ 2 ^ l1Norm x ≤ (l1Norm x * Δ + 1) ^ P.numRows
    · have htrue := hcond_iff.mpr hc
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd htrue h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
      rfl
    · have hfalse : (((List.ofFn x).all fun v ↦ decide (v ≤ 1)) &&
          (decide (l1Norm x ≤ Γ) && decide (2 ^ l1Norm x ≤ (l1Norm x * Δ + 1) ^ P.numRows))) =
          false := Bool.eq_false_iff.mpr (mt hcond_iff.mp hc)
      rw [ite_eq_right_iff.mpr (by simp [hfalse]),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
      rfl

private theorem boolAnd_poly' {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) encIn encBool :=
  (ite hf hg (const false)).of_enc_eq fun x ↦ congrArg encBool (by cases f x <;> rfl)

/-- Helper input builder for `candidateFromIdxList`. -/
private def candBranchInput (q : (EqILPInput × ℕ) × ℕ) : BranchInput :=
  BranchInput.mk
    (EqILPInput.mk q.1.1.numRows q.1.1.numCols q.1.1.rows
      (decodeBoxList q.1.1.numRows (gammaUpper q.1.1.numRows q.1.2 * q.1.2) q.2) q.1.1.obj)
    (gammaUpper q.1.1.numRows q.1.2) q.1.2 (gammaUpper q.1.1.numRows q.1.2)

private theorem candBranchInput_poly :
    ComputableInPolyTime candBranchInput
      (encPair (encPair EqILPInput.enc encNat) encNat) BranchInput.enc := by
  let encP := encPair EqILPInput.enc encNat
  let encQ := encPair encP encNat
  have hP : ComputableInPolyTime (fun q : (EqILPInput × ℕ) × ℕ ↦ q.1.1) encQ EqILPInput.enc :=
    (fst EqILPInput.enc encNat).comp (fst encP encNat)
  have hΔ : ComputableInPolyTime (fun q : (EqILPInput × ℕ) × ℕ ↦ q.1.2) encQ encNat :=
    (snd EqILPInput.enc encNat).comp (fst encP encNat)
  have hidx : ComputableInPolyTime (fun q : (EqILPInput × ℕ) × ℕ ↦ q.2) encQ encNat :=
    snd encP encNat
  have hm : ComputableInPolyTime (fun q : (EqILPInput × ℕ) × ℕ ↦ q.1.1.numRows) encQ encUnary :=
    EqILPInput.enc_numRows_polyTime hP
  have hn : ComputableInPolyTime (fun q : (EqILPInput × ℕ) × ℕ ↦ q.1.1.numCols) encQ encUnary :=
    EqILPInput.enc_numCols_polyTime hP
  have hrows : ComputableInPolyTime (fun q : (EqILPInput × ℕ) × ℕ ↦ q.1.1.rows)
      encQ (encList (encList encIntBin)) :=
    EqILPInput.enc_rows_polyTime hP
  have hobj : ComputableInPolyTime (fun q : (EqILPInput × ℕ) × ℕ ↦ q.1.1.obj)
      encQ (encList encIntBin) :=
    EqILPInput.enc_obj_polyTime hP
  have hΓ : ComputableInPolyTime
      (fun q : (EqILPInput × ℕ) × ℕ ↦ gammaUpper q.1.1.numRows q.1.2) encQ encNat :=
    gammaUpper_poly_binary.comp (hm.prod hΔ)
  have hB : ComputableInPolyTime
      (fun q : (EqILPInput × ℕ) × ℕ ↦ gammaUpper q.1.1.numRows q.1.2 * q.1.2) encQ encNat :=
    binary_mul.comp (hΓ.prod hΔ)
  have hb' : ComputableInPolyTime
      (fun q : (EqILPInput × ℕ) × ℕ ↦
        decodeBoxList q.1.1.numRows (gammaUpper q.1.1.numRows q.1.2 * q.1.2) q.2)
      encQ (encList encIntBin) :=
    decodeBoxList_poly.comp (hm.prod (hB.prod hidx))
  have hprog' : ComputableInPolyTime
      (fun q : (EqILPInput × ℕ) × ℕ ↦
        EqILPInput.mk q.1.1.numRows q.1.1.numCols q.1.1.rows
          (decodeBoxList q.1.1.numRows (gammaUpper q.1.1.numRows q.1.2 * q.1.2) q.2)
          q.1.1.obj)
      encQ EqILPInput.enc :=
    EqILPInput.enc_mk_polyTime hm hn hrows hb' hobj
  exact BranchInput.enc_mk_polyTime hprog' hΓ hΔ hΓ

private theorem candFilter_poly :
    ComputableInPolyTime
      (fun p : ((EqILPInput × ℕ) × ℕ) × EqSolOutput ↦
        let Γ := gammaUpper p.1.1.1.numRows p.1.1.2
        p.2.elim none fun xs ↦
          let is01 := xs.all fun v ↦ decide (v ≤ 1)
          let k := listNatSum xs
          let okSparsity :=
            decide (k ≤ Γ) &&
              decide (natPowUnary 2 k ≤ natPowUnary (k * p.1.1.2 + 1) p.1.1.1.numRows)
          if is01 && okSparsity then some xs else none)
      (encPair (encPair (encPair EqILPInput.enc encNat) encNat) encEqSolOutput) encEqSolOutput := by
  let encQ := encPair (encPair EqILPInput.enc encNat) encNat
  let encP := encPair encQ encEqSolOutput
  let encR := encPair encP (encList encNat)
  refine optionElimWithInput (snd encQ encEqSolOutput) (const none) ?_
  have hpR : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦ r.1.1.1.1) encR EqILPInput.enc :=
    ((fst EqILPInput.enc encNat).comp (fst _ _)).comp (fst encQ encEqSolOutput |>.comp (fst _ _))
  have hΔR : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦ r.1.1.1.2) encR encNat :=
    ((snd EqILPInput.enc encNat).comp (fst _ _)).comp (fst encQ encEqSolOutput |>.comp (fst _ _))
  have hmR : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦ r.1.1.1.1.numRows) encR encUnary :=
    EqILPInput.enc_numRows_polyTime hpR
  have hxsR : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦ r.2) encR (encList encNat) :=
    snd encP (encList encNat)
  have hΓu : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦
        gammaUpper r.1.1.1.1.numRows r.1.1.1.2) encR encUnary :=
    gammaUpper_poly_unary.comp (hmR.prod hΔR)
  have hΓb : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦
        gammaUpper r.1.1.1.1.numRows r.1.1.1.2) encR encNat :=
    unary_to_binary.comp hΓu
  have his01 : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦
        r.2.all fun v ↦ decide (v ≤ 1)) encR encBool :=
    allWithInput hxsR (binary_le.comp ((snd encR encNat).prod (const 1)))
  have hk : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦ listNatSum r.2) encR encNat :=
    listNatSum_poly.comp hxsR
  have hkle : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦
        decide (listNatSum r.2 ≤ gammaUpper r.1.1.1.1.numRows r.1.1.1.2)) encR encBool :=
    binary_le.comp (hk.prod hΓb)
  have hk_cap : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦
        min (gammaUpper r.1.1.1.1.numRows r.1.1.1.2) (listNatSum r.2)) encR encUnary :=
    binary_min_unary' hΓu hk
  have h2pow_cap : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦
        natPowUnary 2 (min (gammaUpper r.1.1.1.1.numRows r.1.1.1.2) (listNatSum r.2)))
      encR encNat :=
    natPowUnary_poly' (const 2) hk_cap
  have hrhs_pow : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦
        natPowUnary (listNatSum r.2 * r.1.1.1.2 + 1) r.1.1.1.1.numRows) encR encNat :=
    natPowUnary_poly' (binary_add.comp ((binary_mul.comp (hk.prod hΔR)).prod (const 1))) hmR
  have hpow_le_cap : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦
        decide (natPowUnary 2 (min (gammaUpper r.1.1.1.1.numRows r.1.1.1.2) (listNatSum r.2)) ≤
          natPowUnary (listNatSum r.2 * r.1.1.1.2 + 1) r.1.1.1.1.numRows)) encR encBool :=
    binary_le.comp (h2pow_cap.prod hrhs_pow)
  have hcond_cap : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦
        (r.2.all fun v ↦ decide (v ≤ 1)) &&
          (decide (listNatSum r.2 ≤ gammaUpper r.1.1.1.1.numRows r.1.1.1.2) &&
            decide (natPowUnary 2 (min (gammaUpper r.1.1.1.1.numRows r.1.1.1.2) (listNatSum r.2)) ≤
              natPowUnary (listNatSum r.2 * r.1.1.1.2 + 1) r.1.1.1.1.numRows))) encR encBool :=
    boolAnd_poly' his01 (boolAnd_poly' hkle hpow_le_cap)
  have hcond : ComputableInPolyTime
      (fun r : (((EqILPInput × ℕ) × ℕ) × EqSolOutput) × List ℕ ↦
        (r.2.all fun v ↦ decide (v ≤ 1)) &&
          (decide (listNatSum r.2 ≤ gammaUpper r.1.1.1.1.numRows r.1.1.1.2) &&
            decide (natPowUnary 2 (listNatSum r.2) ≤
              natPowUnary (listNatSum r.2 * r.1.1.1.2 + 1) r.1.1.1.1.numRows))) encR encBool :=
    hcond_cap.of_enc_eq fun r ↦ congrArg encBool <| by
      by_cases hle : listNatSum r.2 ≤ gammaUpper r.1.1.1.1.numRows r.1.1.1.2
      · simp [hle]
      · simp [hle]
  exact ite hcond ((optionSome (encList encNat)).comp hxsR) (const none)

/-- Native Turing-machine certificate for `candidateFromIdxList`. -/
noncomputable def candidateFromIdxCertificate :
    NativeCertificate (fun q : (EqILPInput × ℕ) × ℕ ↦ candidateFromIdxList q.1.1 q.1.2 q.2)
      (encPair (encPair EqILPInput.enc encNat) encNat) encEqSolOutput :=
  (NativeCertificate.ofPolyTime candFilter_poly).comp
    ((NativeCertificate.ofPolyTime
      (ComputableInPolyTime.id' (encIn := encPair (encPair EqILPInput.enc encNat) encNat))).prod
      (branchSolveCertificate.comp (NativeCertificate.ofPolyTime candBranchInput_poly)))

/-- Per-candidate branching factor `(2 * (2 * Γ * Δ + 1) ^ m) ^ (⌊log₂ Γ⌋ + 1)`. -/
def candidateBranchFactor (m Δ : ℕ) : ℕ :=
  let Γ := gammaUpper m Δ
  natPowUnary (2 * natPowUnary (2 * (Γ * Δ) + 1) m) (Nat.log 2 Γ + 1)

theorem candidateBranchFactor_eq (m Δ : ℕ) :
    candidateBranchFactor m Δ =
      (2 * (2 * (gammaUpper m Δ * Δ) + 1) ^ m) ^ (Nat.log 2 (gammaUpper m Δ) + 1) := by
  unfold candidateBranchFactor
  simp only [natPowUnary_eq]

private theorem one_le_candidateBranchFactor (m Δ : ℕ) : 1 ≤ candidateBranchFactor m Δ := by
  unfold candidateBranchFactor
  dsimp only
  rw [natPowUnary_eq]
  refine Nat.one_le_pow _ _ ?_
  rw [natPowUnary_eq]
  have := Nat.one_le_pow m (2 * (gammaUpper m Δ * Δ) + 1) (by omega)
  omega

/-- **Factored-time and polynomial-space certificate for generating one candidate support**. -/
theorem candidateFromIdxCertificate_factorTimePolySpace :
    candidateFromIdxCertificate.FactorTimePolySpace
      (fun q ↦ candidateBranchFactor q.1.1.numRows q.1.2) := by
  let encQ := encPair (encPair EqILPInput.enc encNat) encNat
  have hK1 : ∀ q : (EqILPInput × ℕ) × ℕ, 1 ≤ candidateBranchFactor q.1.1.numRows q.1.2 :=
    fun q ↦ one_le_candidateBranchFactor q.1.1.numRows q.1.2
  have hbr : (branchSolveCertificate.comp
      (NativeCertificate.ofPolyTime candBranchInput_poly)).FactorTimePolySpace
      (fun q ↦ candidateBranchFactor q.1.1.numRows q.1.2) :=
    (branchSolveCertificate_factorTimePolySpace.comp_polyPre candBranchInput_poly hK1).mono
      fun _ ↦ le_rfl
  have hprod := (NativeCertificate.FactorTimePolySpace.ofPolyTime
    (ComputableInPolyTime.id' (encIn := encQ))).prod hbr
  have hprod' : ((NativeCertificate.ofPolyTime
      (ComputableInPolyTime.id' (encIn := encQ))).prod
      (branchSolveCertificate.comp
        (NativeCertificate.ofPolyTime candBranchInput_poly))).FactorTimePolySpace
      (fun q ↦ candidateBranchFactor q.1.1.numRows q.1.2) :=
    hprod.mono_const 2 fun q ↦ by
      have := hK1 q
      omega
  exact hprod'.comp_ofPolyTime hK1 candFilter_poly

/-- Number of candidate box indices `(2 * (gammaUpper m Δ * Δ) + 1) ^ m`. -/
def candidateBoxCount (m Δ : ℕ) : ℕ :=
  natPowUnary (2 * (gammaUpper m Δ * Δ) + 1) m

theorem candidateBoxCount_eq (m Δ : ℕ) :
    candidateBoxCount m Δ = (2 * (gammaUpper m Δ * Δ) + 1) ^ m :=
  natPowUnary_eq _ _

/-- Polynomial-time computability of the binary candidate box count. -/
theorem candidateBoxCount_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ candidateBoxCount p.1 p.2)
      (encPair encUnary encNat) encNat := by
  unfold candidateBoxCount
  let encP := encPair encUnary encNat
  have hm := fst encUnary encNat
  have hΔ := snd encUnary encNat
  have hbase : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 * (gammaUpper p.1 p.2 * p.2) + 1)
      encP encNat :=
    binary_add.comp ((binary_mul.comp ((const 2).prod
      (binary_mul.comp (gammaUpper_poly_binary.prod hΔ)))).prod (const 1))
  exact natPowUnary_poly' hbase hm

private theorem eqILP_numRows_pair_poly :
    ComputableInPolyTime (fun p : EqILPInput × ℕ ↦ p.1.numRows)
      (encPair EqILPInput.enc encNat) encUnary :=
  EqILPInput.enc_numRows_polyTime (fst EqILPInput.enc encNat)

private theorem candidateBoxCount_eqILP_poly :
    ComputableInPolyTime (fun p : EqILPInput × ℕ ↦ candidateBoxCount p.1.numRows p.2)
      (encPair EqILPInput.enc encNat) encNat :=
  candidateBoxCount_poly.comp' (eqILP_numRows_pair_poly.prod (snd EqILPInput.enc encNat))

private noncomputable def streamCandidatesCert {α : Type} {encA : α ↪ List Bool}
    {init : EqILPInput × ℕ → α}
    (hinit : ComputableInPolyTime init (encPair EqILPInput.enc encNat) encA)
    {step : ((EqILPInput × ℕ) × α) × EqSolOutput → α}
    (cStep : NativeCertificate step
      (encPair (encPair (encPair EqILPInput.enc encNat) encA) encEqSolOutput) encA) :
    NativeCertificate
      (fun p : EqILPInput × ℕ ↦
        (IndexFold.run
          (fun r : ℕ × ((EqILPInput × ℕ) × α) ↦
            (r.2.1, step (r.2, candidateFromIdxList r.2.1.1 r.2.1.2 r.1)))
          (candidateBoxCount p.1.numRows p.2) (p, init p)).2.2)
      (encPair EqILPInput.enc encNat) encA :=
  let encP := encPair EqILPInput.enc encNat
  let encSt := encPair encP encA
  let encBodyIn := encPair encNat encSt
  have harg_cand : ComputableInPolyTime
      (fun r : ℕ × ((EqILPInput × ℕ) × α) ↦ (r.2.1, r.1)) encBodyIn (encPair encP encNat) :=
    ((fst encP encA).comp' (snd encNat encSt)).prod (fst encNat encSt)
  let cCandAt := candidateFromIdxCertificate.comp (NativeCertificate.ofPolyTime harg_cand)
  let cStepArg := (NativeCertificate.ofPolyTime (snd encNat encSt)).prod cCandAt
  let cStepAt := cStep.comp cStepArg
  let cBody :=
    (NativeCertificate.ofPolyTime ((fst encP encA).comp' (snd encNat encSt))).prod cStepAt
  let cCount := NativeCertificate.ofPolyTime candidateBoxCount_eqILP_poly
  let cInit := NativeCertificate.ofPolyTime
    ((ComputableInPolyTime.id' (encIn := encP)).prod hinit)
  (IndexFold.certificate cCount cInit cBody).snd.snd

/-- **Streaming candidate-enumeration combinator (Lemma 7, `lem:candidates`)**:
Given any accumulator type `α` and per-candidate step
`step : ((EqILPInput × ℕ) × α) × EqSolOutput → α` admitting a `NativeCertificate` with
`FactorTimePolySpace Kstep`, streaming over all `(2 * Γ * Δ + 1) ^ m` candidate indices via
`IndexFold` preserves polynomial space and incurs time factor
`((2 * Γ * Δ + 1) ^ m + 1) * (candidateBranchFactor m Δ + Kstep_max)`. -/
theorem streamCandidates_factorTimePolySpace {α : Type} {encA : α ↪ List Bool}
    {init : EqILPInput × ℕ → α}
    (hinit : ComputableInPolyTime init (encPair EqILPInput.enc encNat) encA)
    {step : ((EqILPInput × ℕ) × α) × EqSolOutput → α}
    (cStep : NativeCertificate step
      (encPair (encPair (encPair EqILPInput.enc encNat) encA) encEqSolOutput) encA)
    {Kstep : ((EqILPInput × ℕ) × α) × EqSolOutput → ℕ}
    (hStep : cStep.FactorTimePolySpace Kstep)
    {Ksub B : EqILPInput × ℕ → ℕ}
    (hB_poly : PolyBounded (fun p ↦ (encPair EqILPInput.enc encNat p).length) B)
    (hKsub : ∀ p idx acc cand,
      idx ≤ candidateBoxCount p.1.numRows p.2 →
      (encA acc).length ≤ B p →
      Kstep ((p, acc), cand) ≤ Ksub p)
    (hB_inv : ∀ p j, j ≤ candidateBoxCount p.1.numRows p.2 →
      (encA ((List.range j).foldl
        (fun acc idx ↦ step ((p, acc), candidateFromIdxList p.1 p.2 idx))
        (init p))).length ≤ B p) :
    ∃ cStream : NativeCertificate
        (fun p : EqILPInput × ℕ ↦
          (List.range (candidateBoxCount p.1.numRows p.2)).foldl
            (fun acc idx ↦ step ((p, acc), candidateFromIdxList p.1 p.2 idx))
            (init p))
        (encPair EqILPInput.enc encNat) encA,
      cStream.FactorTimePolySpace fun p ↦
        (candidateBoxCount p.1.numRows p.2 + 1) *
          (candidateBranchFactor p.1.numRows p.2 + Ksub p) := by
  let encP := encPair EqILPInput.enc encNat
  let encSt := encPair encP encA
  let encBodyIn := encPair encNat encSt
  let body : ℕ × ((EqILPInput × ℕ) × α) → (EqILPInput × ℕ) × α := fun r ↦
    (r.2.1, step (r.2, candidateFromIdxList r.2.1.1 r.2.1.2 r.1))
  have hrun_eq : ∀ p j,
      (IndexFold.run body j (p, init p)).2 =
        (p, (List.range j).foldl
          (fun acc idx ↦ step ((p, acc), candidateFromIdxList p.1 p.2 idx))
          (init p)) := by
    intro p j
    induction j with
    | zero => rfl
    | succ k ih =>
      rw [IndexFold.run_succ]
      change (body (IndexFold.run body k (p, init p))) = _
      have hidx : (IndexFold.run body k (p, init p)).1 = k := IndexFold.run_index body k _
      have hpair : IndexFold.run body k (p, init p) =
          (k, (p, (List.range k).foldl
            (fun acc idx ↦ step ((p, acc), candidateFromIdxList p.1 p.2 idx)) (init p))) :=
        Prod.ext hidx ih
      rw [hpair]
      simp only [body, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfinal_eq : ∀ p : EqILPInput × ℕ,
      (IndexFold.run body (candidateBoxCount p.1.numRows p.2) (p, init p)).2.2 =
        (List.range (candidateBoxCount p.1.numRows p.2)).foldl
          (fun acc idx ↦ step ((p, acc), candidateFromIdxList p.1 p.2 idx))
          (init p) := fun p ↦ by
    rw [hrun_eq]
  refine ⟨(streamCandidatesCert hinit cStep).congr hfinal_eq, ?_⟩
  unfold streamCandidatesCert
  have harg_cand : ComputableInPolyTime
      (fun r : ℕ × ((EqILPInput × ℕ) × α) ↦ (r.2.1, r.1)) encBodyIn (encPair encP encNat) :=
    ((fst encP encA).comp' (snd encNat encSt)).prod (fst encNat encSt)
  have hKbr_ge1 : ∀ p : EqILPInput × ℕ, 1 ≤ candidateBranchFactor p.1.numRows p.2 :=
    fun p ↦ one_le_candidateBranchFactor p.1.numRows p.2
  have hcCandAt_ftps :
      (candidateFromIdxCertificate.comp
        (NativeCertificate.ofPolyTime harg_cand)).FactorTimePolySpace
        (fun r ↦ candidateBranchFactor r.2.1.1.numRows r.2.1.2) :=
    candidateFromIdxCertificate_factorTimePolySpace.comp_polyPre harg_cand (fun r ↦ hKbr_ge1 r.2.1)
  have hcStepArg_ftps :
      ((NativeCertificate.ofPolyTime (snd encNat encSt)).prod
        (candidateFromIdxCertificate.comp
          (NativeCertificate.ofPolyTime harg_cand))).FactorTimePolySpace
        (fun r ↦ candidateBranchFactor r.2.1.1.numRows r.2.1.2) :=
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime (snd encNat encSt)).prod
      hcCandAt_ftps).mono_const 2 fun r ↦ by have := hKbr_ge1 r.2.1; omega
  have hcStepAt_ftps :
      (cStep.comp
        ((NativeCertificate.ofPolyTime (snd encNat encSt)).prod
          (candidateFromIdxCertificate.comp
            (NativeCertificate.ofPolyTime harg_cand)))).FactorTimePolySpace
        (fun r ↦ candidateBranchFactor r.2.1.1.numRows r.2.1.2 +
          Kstep (r.2, candidateFromIdxList r.2.1.1 r.2.1.2 r.1)) :=
    hcStepArg_ftps.comp hStep
  have hcBody_ftps :
      ((NativeCertificate.ofPolyTime ((fst encP encA).comp' (snd encNat encSt))).prod
        (cStep.comp
          ((NativeCertificate.ofPolyTime (snd encNat encSt)).prod
            (candidateFromIdxCertificate.comp
              (NativeCertificate.ofPolyTime harg_cand))))).FactorTimePolySpace
        (fun r ↦ candidateBranchFactor r.2.1.1.numRows r.2.1.2 +
          Kstep (r.2, candidateFromIdxList r.2.1.1 r.2.1.2 r.1)) :=
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime
      ((fst encP encA).comp' (snd encNat encSt))).prod hcStepAt_ftps).mono_const 2 fun r ↦ by
        have := hKbr_ge1 r.2.1; omega
  let Bfull : EqILPInput × ℕ → ℕ := fun p ↦ 2 * (encP p).length + 1 + B p
  have hBfull : PolyBounded (fun p ↦ (encP p).length) Bfull :=
    (((PolyBounded.const 2).mul .self).add (.const 1)).add hB_poly
  have hfold_ftps := IndexFold.certificate_factorTimePolySpace
    (NativeCertificate.ofPolyTime_isPolynomial candidateBoxCount_eqILP_poly)
    (NativeCertificate.ofPolyTime_isPolynomial
      ((ComputableInPolyTime.id' (encIn := encP)).prod hinit))
    hcBody_ftps
    (K := fun p ↦ candidateBranchFactor p.1.numRows p.2 + Ksub p)
    (fun p ↦ by have := hKbr_ge1 p; omega)
    hBfull
    (fun p j hj ↦ by
      have hidx : (IndexFold.run body j (p, init p)).1 = j := IndexFold.run_index body j _
      have hacc := hrun_eq p j
      have hpair : IndexFold.run body j (p, init p) =
          (j, (p, (List.range j).foldl
            (fun acc idx ↦ step ((p, acc), candidateFromIdxList p.1 p.2 idx)) (init p))) :=
        Prod.ext hidx hacc
      change candidateBranchFactor (IndexFold.run body j (p, init p)).2.1.1.numRows
          (IndexFold.run body j (p, init p)).2.1.2 +
        Kstep ((IndexFold.run body j (p, init p)).2,
          candidateFromIdxList (IndexFold.run body j (p, init p)).2.1.1
            (IndexFold.run body j (p, init p)).2.1.2 (IndexFold.run body j (p, init p)).1) ≤ _
      rw [hpair]
      dsimp only
      exact Nat.add_le_add_left (hKsub p j _ _ hj (hB_inv p j hj)) _)
    (fun p j hj ↦ by
      change (encPair encP encA (IndexFold.run body j (p, init p)).2).length ≤ Bfull p
      rw [hrun_eq p j, length_encPair]
      have := hB_inv p j hj
      dsimp only [Bfull]
      omega)
  exact hfold_ftps.snd.snd.congr hfinal_eq

/-- **Lemma 7 (`lem:candidates`, `main.tex:795-797`) — Enumeration Time & Polynomial Space**:
Streaming through all `(2 * Γ * Δ + 1) ^ m` candidates (for instance, counting the emitted
candidate supports without storing the set) runs in factored time
`((2 * Γ * Δ + 1) ^ m + 1) * (candidateBranchFactor m Δ + 1) * poly(I)` — i.e.,
`(m * Δ) ^ (O(m * log Γ)) * poly(I)` by `candidateEnum_factor_le_pow` — and polynomial space. -/
theorem candidateEnum_factorTimePolySpace :
    ∃ cCount : NativeCertificate
        (fun p : EqILPInput × ℕ ↦
          (List.range (candidateBoxCount p.1.numRows p.2)).foldl
            (fun cnt idx ↦
              cnt + ((candidateFromIdxList p.1 p.2 idx).elim 0 fun _ ↦ 1))
            0)
        (encPair EqILPInput.enc encNat) encNat,
      cCount.FactorTimePolySpace fun p ↦
        (candidateBoxCount p.1.numRows p.2 + 1) *
          (candidateBranchFactor p.1.numRows p.2 + 1) := by
  let encP := encPair EqILPInput.enc encNat
  let encS := encPair (encPair encP encNat) encEqSolOutput
  let step : ((EqILPInput × ℕ) × ℕ) × EqSolOutput → ℕ := fun q ↦
    q.1.2 + q.2.elim 0 fun _ ↦ 1
  have hstep_poly : ComputableInPolyTime step encS encNat := by
    unfold step
    have hcnt : ComputableInPolyTime (fun q : ((EqILPInput × ℕ) × ℕ) × EqSolOutput ↦ q.1.2)
        encS encNat := (snd encP encNat).comp (fst (encPair encP encNat) encEqSolOutput)
    have hinc : ComputableInPolyTime
        (fun q : ((EqILPInput × ℕ) × ℕ) × EqSolOutput ↦ q.2.elim 0 fun _ ↦ 1) encS encNat :=
      optionElimWithInput (snd (encPair encP encNat) encEqSolOutput) (const 0) (const 1)
    exact binary_add.comp (hcnt.prod hinc)
  have hB_poly : PolyBounded (fun p ↦ (encP p).length)
      (fun p ↦ (encNat (candidateBoxCount p.1.numRows p.2)).length + 1) :=
    candidateBoxCount_eqILP_poly.polyBounded_length.add (.const 1)
  have hle_j : ∀ (p : EqILPInput × ℕ) (j : ℕ),
      (List.range j).foldl
        (fun cnt idx ↦ cnt + ((candidateFromIdxList p.1 p.2 idx).elim 0 fun _ ↦ 1)) 0 ≤ j := by
    intro p j
    induction j with
    | zero => simp
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases candidateFromIdxList p.1 p.2 k <;> simp <;> omega
  exact streamCandidates_factorTimePolySpace (encA := encNat) (init := fun _ ↦ 0) (const 0)
    (NativeCertificate.ofPolyTime hstep_poly)
    (NativeCertificate.FactorTimePolySpace.ofPolyTime hstep_poly)
    (Ksub := fun _ ↦ 1) (B := fun p ↦ (encNat (candidateBoxCount p.1.numRows p.2)).length + 1)
    hB_poly
    (fun _ _ _ _ _ _ ↦ le_rfl)
    (fun p j hj ↦ by
      dsimp only [step]
      rw [encNat_length, encNat_length]
      have h1 := Nat.size_le_size (le_trans (hle_j p j) hj)
      omega)

end StreamingCandidates

end Papers.arxiv_2409_03681
