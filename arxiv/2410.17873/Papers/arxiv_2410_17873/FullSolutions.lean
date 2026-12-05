module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Kunt, "Solving the n-Queens Problem in
   Higher Dimensions", arXiv:2410.17873 (v1), https://arxiv.org/abs/2410.17873. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17873.Cliques
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Exact Small Boards and Coprimality Full-Solution Constructions

This module formalizes the exact trivial small-board cardinalities $|Q_{\max}(1, d)| = 1$ and
$|Q_{\max}(2, d)| = 1$ appearing in Tables 1-3 (`main.tex:268-269, 291-292, 307-308`), the
Van Rees (1981) / Klarner (1979) full-solution construction cited in the Section 3 footnote
(`main.tex:316`), and the resulting LP-relaxation infeasibility certificates for $(11, 3)$ and
$(13, 3)$ (`main.tex:278, 280, 316`) of Tim Kunt, *Solving the n-Queens Problem in Higher
Dimensions* (`arXiv:2410.17873v1`).

## Main declarations

- `Papers.«arxiv-2410.17873».maxPartialSize_one`, `maxPartialSize_two`: exact values
  $|Q_{\max}(1, d)| = 1$ and $|Q_{\max}(2, d)| = 1$.
- `Papers.«arxiv-2410.17873».vanRees_exists_queenSolution`,
  `maxPartialSize_eq_pow_pred_of_coprime`: if $\gcd(n, (2^d - 1)!) = 1$ with $n, d \ge 1$, then
  a full $(n, d)$-queens solution of size $n^{d-1}$ exists and $|Q_{\max}(n, d)| = n^{d-1}$.
- `Papers.«arxiv-2410.17873».maxPartialSize_11_3`, `maxPartialSize_13_3`,
  `baseLP_infeasible_122_11_3`, `baseLP_infeasible_170_13_3`: exact cardinalities and Base LP
  infeasibility of $|Q_{\max}| + 1$ for $(11, 3)$ and $(13, 3)$ (`main.tex:316`).
-/

public section

namespace Papers.arxiv_2410_17873

open Finset SimpleGraph

/-- For every dimension $d$, $|Q_{\max}(1, d)| = 1$ (Tables 1-3, `main.tex:268, 291, 307`). -/
theorem maxPartialSize_one (d : ℕ) : maxPartialSize 1 d = 1 := by
  apply le_antisymm
  · obtain ⟨Q, hQmax⟩ := exists_isMaximalPartialSolution 1 d
    obtain ⟨_, hcard⟩ := isMaximalPartialSolution_iff.mp hQmax
    calc
      maxPartialSize 1 d = Q.card := hcard.symm
      _ ≤ Fintype.card (Queen 1 d) := Finset.card_le_univ Q
      _ = 1 ^ d := card_queen 1 d
      _ = 1 := one_pow d
  · let q₀ : Queen 1 d := ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    have hind : IsNonAttacking 1 d {q₀} := by
      rw [isNonAttacking_iff]
      intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    simpa using card_le_maxPartialSize hind

/-- For every dimension $d$, $|Q_{\max}(2, d)| = 1$ (Tables 1-3, `main.tex:269, 292, 308`): the
entire $(2, d)$-board is a single $h = 1$ cube clique. -/
theorem maxPartialSize_two (d : ℕ) : maxPartialSize 2 d = 1 := by
  let s : Queen 2 d := ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ by omega⟩
  have hs : ∀ i : Fin d, s.coord i + (1 : ℕ) ≤ 2 := fun _ ↦ by simp only [s]; omega
  apply le_antisymm
  · obtain ⟨Q, hQmax⟩ := exists_isMaximalPartialSolution 2 d
    obtain ⟨hQ, hcard⟩ := isMaximalPartialSolution_iff.mp hQmax
    have hall : ∀ q : Queen 2 d, q ∈ cubeVertices 2 d s 1 hs := by
      intro q
      rw [mem_cubeVertices_iff]
      refine ⟨fun i ↦ ⟨(q.coord i - 1).toNat, by
        have := q.lower i
        have := q.upper i
        omega⟩, ?_⟩
      ext i
      simp only [cubeVertex_coord, s]
      have := q.lower i
      omega
    have hclq := isClique_cubeVertices (n := 2) (d := d) (s := s) (h := 1) hs
    rw [← hcard, Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    by_contra hne
    exact isNonAttacking_iff.mp hQ q₁ hq₁ q₂ hq₂ hne
      (queenGraph_adj.mp (hclq (hall q₁) (hall q₂) hne))
  · have hind : IsNonAttacking 2 d {s} := by
      rw [isNonAttacking_iff]
      intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    simpa using card_le_maxPartialSize hind

private lemma signed_binary_sum_ne_zero :
    ∀ (k : ℕ) (c : Fin k → ℤ),
      (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) →
      (∃ i, c i ≠ 0) →
      ∑ i : Fin k, (2 : ℤ) ^ (i : ℕ) * c i ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro c _ ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    intro c hc hnz hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ'] at hsum
    have hfactor :
        ∑ i : Fin k, (2 : ℤ) * (2 : ℤ) ^ (i : ℕ) * c i.succ =
          2 * ∑ i : Fin k, (2 : ℤ) ^ (i : ℕ) * c i.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have heven : (2 : ℤ) ∣ ∑ i : Fin k, (2 : ℤ) * (2 : ℤ) ^ (i : ℕ) * c i.succ := by
      rw [hfactor]
      exact dvd_mul_right 2 _
    have hc0 : c 0 = 0 := by
      rcases hc 0 with h | h | h
      · exfalso
        have h2 : (2 : ℤ) ∣ c 0 := by
          rcases heven with ⟨t, ht⟩
          exact ⟨-t, by linarith⟩
        rw [h] at h2
        omega
      · exact h
      · exfalso
        have h2 : (2 : ℤ) ∣ c 0 := by
          rcases heven with ⟨t, ht⟩
          exact ⟨-t, by linarith⟩
        rw [h] at h2
        omega
    rw [hc0, zero_add, hfactor] at hsum
    have htail : ∑ i : Fin k, (2 : ℤ) ^ (i : ℕ) * c i.succ = 0 := by omega
    have hnz' : ∃ i : Fin k, c i.succ ≠ 0 := by
      rcases hnz with ⟨j, hj⟩
      refine Fin.cases ?_ (fun i hi ↦ ⟨i, hi⟩) j hj
      intro h0
      exact absurd hc0 h0
    exact ih (fun i ↦ c i.succ) (fun i ↦ hc i.succ) hnz' htail

private lemma signed_binary_sum_abs_le :
    ∀ (k : ℕ) (c : Fin k → ℤ),
      (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) →
      |∑ i : Fin k, (2 : ℤ) ^ (i : ℕ) * c i| ≤ (2 : ℤ) ^ k - 1 := by
  intro k
  induction k with
  | zero =>
    intro c _
    simp
  | succ k ih =>
    intro c hc
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ']
    have hfactor :
        ∑ i : Fin k, (2 : ℤ) * (2 : ℤ) ^ (i : ℕ) * c i.succ =
          2 * ∑ i : Fin k, (2 : ℤ) ^ (i : ℕ) * c i.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfactor]
    have htail := ih (fun i ↦ c i.succ) (fun i ↦ hc i.succ)
    have hc0 : |c 0| ≤ 1 := by rcases hc 0 with h | h | h <;> simp [h]
    have htri :
        |c 0 + 2 * ∑ i : Fin k, (2 : ℤ) ^ (i : ℕ) * c i.succ| ≤
          |c 0| + |2 * ∑ i : Fin k, (2 : ℤ) ^ (i : ℕ) * c i.succ| := abs_add_le _ _
    rw [abs_mul, show |(2 : ℤ)| = 2 from by norm_num] at htri
    linarith

/-- Van Rees (1981) / Klarner (1979) full-solution theorem (`main.tex:316` footnote): if
$\gcd(n, (2^d - 1)!) = 1$ with $n, d \ge 1$, then $n^{d-1}$ mutually non-attacking queens can be
placed on the $(n, d)$-board. -/
theorem vanRees_exists_queenSolution {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hcop : Nat.Coprime n (Nat.factorial (2 ^ d - 1))) :
    ∃ Q : Finset (Queen n d), IsQueenSolution n d Q := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  let place : (Fin d' → Fin n) → Queen n (d' + 1) := fun a ↦
    let lastVal : ℕ := (∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (a j : ℕ)) % n
    ⟨Fin.cons ((lastVal : ℤ) + 1) (fun j ↦ (a j : ℤ) + 1),
     fun i ↦ Fin.cases (by simp only [Fin.cons_zero]; omega)
       (fun j ↦ by simp only [Fin.cons_succ]; omega) i,
     fun i ↦ Fin.cases
       (by
         simp only [Fin.cons_zero]
         have hlt : lastVal < n := Nat.mod_lt _ (by omega)
         omega)
       (fun j ↦ by simp only [Fin.cons_succ]; have := (a j).isLt; omega) i⟩
  have hplace_inj : Function.Injective place := by
    intro a b hab
    funext j
    have hj := congrFun (congrArg Queen.coord hab) j.succ
    simp only [place, Fin.cons_succ] at hj
    ext
    omega
  let Q : Finset (Queen n (d' + 1)) := Finset.univ.image place
  refine ⟨Q, isQueenSolution_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isNonAttacking_iff]
    intro q₁ hq₁ q₂ hq₂ hne hadj
    rcases Finset.mem_image.mp hq₁ with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h' ↦ hne (congrArg place h')
    rw [attacks_def] at hadj
    rcases hadj with ⟨_, m, ε, hε, hnz, hcoord⟩
    have hm_ne : m ≠ 0 := by
      intro hm0
      apply hab
      funext j
      have hj := hcoord j.succ
      simp only [place, Fin.cons_succ, hm0, mul_zero, zero_add] at hj
      ext
      omega
    have hm_abs_lt : m.natAbs < n := by
      have hex : ∃ j : Fin d', a j ≠ b j := by
        by_contra hall
        push Not at hall
        exact hab (funext hall)
      rcases hex with ⟨j, hjne⟩
      have hj := hcoord j.succ
      simp only [place, Fin.cons_succ] at hj
      have ha := (a j).isLt
      have hb := (b j).isLt
      rcases hε j.succ with he | he | he <;> simp only [he] at hj
      · omega
      · exact absurd (Fin.ext (by omega)) hjne
      · omega
    let c : Fin (d' + 1) → ℤ := Fin.cons (-ε 0) (fun j ↦ ε j.succ)
    have hc_mem : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1 := by
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rcases hε 0 with h | h | h <;> simp [c, h]
      · simpa [c] using hε j.succ
    have hc_nz : ∃ i, c i ≠ 0 := by
      rcases hnz with ⟨i, hi⟩
      refine Fin.cases ?_ (fun j hj ↦ ⟨j.succ, by simpa [c] using hj⟩) i hi
      intro h0
      exact ⟨0, by simp [c]; omega⟩
    let C : ℤ := ∑ i : Fin (d' + 1), (2 : ℤ) ^ (i : ℕ) * c i
    have hC_ne : C ≠ 0 := signed_binary_sum_ne_zero (d' + 1) c hc_mem hc_nz
    have hC_abs : |C| ≤ (2 : ℤ) ^ (d' + 1) - 1 :=
      signed_binary_sum_abs_le (d' + 1) c hc_mem
    have hC_pos : 1 ≤ C.natAbs := Int.natAbs_pos.mpr hC_ne
    have hC_le : C.natAbs ≤ 2 ^ (d' + 1) - 1 := by
      have h1 : (C.natAbs : ℤ) ≤ ((2 ^ (d' + 1) - 1 : ℕ) : ℤ) := by
        have hpow : 1 ≤ 2 ^ (d' + 1) := Nat.one_le_two_pow
        rw [Int.natCast_natAbs, Int.ofNat_sub hpow]
        push_cast
        exact hC_abs
      exact_mod_cast h1
    have hC_dvd_fact : C.natAbs ∣ Nat.factorial (2 ^ (d' + 1) - 1) :=
      Nat.dvd_factorial hC_pos hC_le
    have hcop_C : Nat.Coprime n C.natAbs := hcop.coprime_dvd_right hC_dvd_fact
    have hmod_eq :
        (n : ℤ) ∣ m * C := by
      have h0 := hcoord 0
      simp only [place, Fin.cons_zero] at h0
      have hdiff0 :
          (((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (a j : ℕ)) % n : ℕ) : ℤ) -
            (((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (b j : ℕ)) % n : ℕ) : ℤ) = ε 0 * m := by
        linarith
      have hcong :
          (n : ℤ) ∣
            (∑ j : Fin d', (2 : ℤ) ^ ((j : ℕ) + 1) * ((a j : ℤ) - (b j : ℤ))) - ε 0 * m := by
        have ha_mod :
            (n : ℤ) ∣
              ((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (a j : ℕ) : ℕ) : ℤ) -
                (((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (a j : ℕ)) % n : ℕ) : ℤ) := by
          refine ⟨((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (a j : ℕ)) / n : ℕ), ?_⟩
          have hdiv := Nat.div_add_mod (∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (a j : ℕ)) n
          omega
        have hb_mod :
            (n : ℤ) ∣
              ((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (b j : ℕ) : ℕ) : ℤ) -
                (((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (b j : ℕ)) % n : ℕ) : ℤ) := by
          refine ⟨((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (b j : ℕ)) / n : ℕ), ?_⟩
          have hdiv := Nat.div_add_mod (∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (b j : ℕ)) n
          omega
        have hsub := dvd_sub ha_mod hb_mod
        have hsum_eq :
            ((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (a j : ℕ) : ℕ) : ℤ) -
              ((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (b j : ℕ) : ℕ) : ℤ) =
              ∑ j : Fin d', (2 : ℤ) ^ ((j : ℕ) + 1) * ((a j : ℤ) - (b j : ℤ)) := by
          push_cast
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hrew :
            (∑ j : Fin d', (2 : ℤ) ^ ((j : ℕ) + 1) * ((a j : ℤ) - (b j : ℤ))) - ε 0 * m =
              (((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (a j : ℕ) : ℕ) : ℤ) -
                (((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (a j : ℕ)) % n : ℕ) : ℤ)) -
              (((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (b j : ℕ) : ℕ) : ℤ) -
                (((∑ j : Fin d', 2 ^ ((j : ℕ) + 1) * (b j : ℕ)) % n : ℕ) : ℤ)) := by
          rw [← hsum_eq]
          linarith
        rw [hrew]
        exact hsub
      have hmC_eq :
          m * C = (∑ j : Fin d', (2 : ℤ) ^ ((j : ℕ) + 1) * ((a j : ℤ) - (b j : ℤ))) - ε 0 * m := by
        simp only [C, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, c,
          Fin.cons_zero, Fin.cons_succ]
        rw [mul_add, Finset.mul_sum]
        have htail :
            ∑ j : Fin d', m * ((2 : ℤ) ^ ((j : ℕ) + 1) * ε j.succ) =
              ∑ j : Fin d', (2 : ℤ) ^ ((j : ℕ) + 1) * ((a j : ℤ) - (b j : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := hcoord j.succ
          simp only [place, Fin.cons_succ] at hj
          have hdiffj : (a j : ℤ) - (b j : ℤ) = ε j.succ * m := by linarith
          rw [hdiffj]
          ring
        rw [htail]
        ring
      rw [hmC_eq]
      exact hcong
    have hdvd_nat : n ∣ m.natAbs * C.natAbs := by
      have h1 := Int.natCast_dvd.mp hmod_eq
      rwa [Int.natAbs_mul] at h1
    have hdvd_m : n ∣ m.natAbs := hcop_C.dvd_of_dvd_mul_right hdvd_nat
    have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne
    have hle_m : n ≤ m.natAbs := Nat.le_of_dvd hm_pos hdvd_m
    omega
  · rw [Finset.card_image_of_injective _ hplace_inj]
    simp

/-- Whenever $\gcd(n, (2^d - 1)!) = 1$ with $n, d \ge 1$, the maximal partial solution achieves the
full upper bound $|Q_{\max}(n, d)| = n^{d-1}$ (`main.tex:316`). -/
theorem maxPartialSize_eq_pow_pred_of_coprime {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hcop : Nat.Coprime n (Nat.factorial (2 ^ d - 1))) :
    maxPartialSize n d = n ^ (d - 1) := by
  apply le_antisymm (maxPartialSize_le_pow_pred hd)
  obtain ⟨Q, hQsol⟩ := vanRees_exists_queenSolution hn hd hcop
  obtain ⟨hQ, hcard⟩ := isQueenSolution_iff.mp hQsol
  rw [← hcard]
  exact card_le_maxPartialSize hQ

/-- Table 1 (`main.tex:278, 316`): $|Q_{\max}(11, 3)| = 121$. -/
theorem maxPartialSize_11_3 : maxPartialSize 11 3 = 121 := by
  have h := maxPartialSize_eq_pow_pred_of_coprime (n := 11) (d := 3)
    (by decide) (by decide) (by decide)
  simpa using h

/-- Table 1 (`main.tex:280, 316`): $|Q_{\max}(13, 3)| = 169$. -/
theorem maxPartialSize_13_3 : maxPartialSize 13 3 = 169 := by
  have h := maxPartialSize_eq_pow_pred_of_coprime (n := 13) (d := 3)
    (by decide) (by decide) (by decide)
  simpa using h

/-- Section 3 remark (`main.tex:316`): for $(n, d) = (11, 3)$, the target $|Q_{\max}(11, 3)| + 1 =
122$ already violates the Base LP relaxation. -/
theorem baseLP_infeasible_122_11_3 :
    ¬ ∃ x ∈ baseLPPolyhedron 11 3, ((maxPartialSize 11 3 + 1 : ℕ) : ℝ) ≤ ∑ s : Queen 11 3, x s :=
  by
  rw [maxPartialSize_11_3]
  exact baseLP_infeasible_succ_pow_pred (n := 11) (d := 3) (by decide)

/-- Section 3 remark (`main.tex:316`): for $(n, d) = (13, 3)$, the target $|Q_{\max}(13, 3)| + 1 =
170$ already violates the Base LP relaxation. -/
theorem baseLP_infeasible_170_13_3 :
    ¬ ∃ x ∈ baseLPPolyhedron 13 3, ((maxPartialSize 13 3 + 1 : ℕ) : ℝ) ≤ ∑ s : Queen 13 3, x s :=
  by
  rw [maxPartialSize_13_3]
  exact baseLP_infeasible_succ_pow_pred (n := 13) (d := 3) (by decide)

end Papers.arxiv_2410_17873

end
