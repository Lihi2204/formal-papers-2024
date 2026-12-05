module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v1, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Analysis.BanachLocalTheory.Khintchine

/-!
# Balanced Vertex Bipartitions Preserving Disjoint Vertex Pairs

Formalization under standard Lean axioms of Shan's balanced bipartition lemma
(`arXiv:2412.05352v1`, `\label{lem:partition}` in `arxiv.tex`):
every graph `G` on `2 * n` vertices (for large `n`) with a family of `t` vertex-disjoint pairs
`(x_i, y_i)` admits a bipartition `(A, B)` of `V(G)` with `|A| = |B|`, `|A ∩ {x_i, y_i}| = 1` for
every `i`, and `|d_A(v) - d_B(v)| ≤ n ^ (2 / 3)` at every vertex `v`.

Following the polynomial-moment proof method via the 8th-moment scalar Khintchine inequality
(`TauCeti.expect_abs_sum_units_smul_pow_two_mul_le` with `m = 4`), we first establish the result
for any bounded nonnegative kernel `w : V → V → ℝ`, then specialize both to `SimpleGraph V`
(`μ = 1`) and to finite multigraphs `Graph V β` of bounded multiplicity `μ` (used directly on `G*`
in Section 3, Step 1).

## Main declarations

- `Papers.«arxiv-2412.05352».exists_equitable_bipartition_weight`: Rademacher 8th-moment partition
  theorem for bounded vertex-pair weights `0 ≤ w u v ≤ μ`.
- `Papers.«arxiv-2412.05352».exists_equitable_bipartition`: Shan's balanced bipartition lemma on
  finite simple graphs (`SimpleGraph V`) splitting prescribed vertex pairs (`0 ≤ t ≤ n`,
  generalizing `1 ≤ t ≤ n`).
- `Papers.«arxiv-2412.05352».crossDegreeCount`,
  `Papers.«arxiv-2412.05352».exists_multigraph_equitable_bipartition`: balanced bipartition theorem
  for finite multigraphs `Graph V β` of edge multiplicity at most `μ`.

## Source correspondence

- `arxiv.tex`, Section 2, `\label{lem:partition}`, and Section 3,
  Step 1. (The imperative RAM time-complexity remark at the end of the cited lemma in Shan (2022)
  lies outside the graph-theoretic carrier model; all structural partition properties (i)–(iii) are
  proved unconditionally.)
-/

public section

namespace Papers.arxiv_2412_05352

open Finset
open scoped Graph

private lemma exists_pairing_extending {V : Type*} [Fintype V] {n t : ℕ}
    (hcard : Fintype.card V = 2 * n) (x y : Fin t → V)
    (hinj : Function.Injective (Sum.elim x y)) :
    ∃ (p q : Fin n → V),
      Function.Injective (Sum.elim p q) ∧
      (∀ i : Fin t, ∃ j : Fin n, p j = x i ∧ q j = y i) := by
  classical
  have h2t_le : 2 * t ≤ 2 * n := by
    have := Fintype.card_le_of_injective (Sum.elim x y) hinj
    simpa [two_mul, hcard] using this
  have htn : t ≤ n := by omega
  let S : Finset V := Finset.univ.image (Sum.elim x y)
  have hScard : S.card = 2 * t := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  let compS : Finset V := Finset.univ \ S
  have hcomp_card : Fintype.card compS = Fintype.card (Fin (n - t) ⊕ Fin (n - t)) := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      hcard, hScard, Fintype.card_sum, Fintype.card_fin]
    omega
  let eqv : Fin (n - t) ⊕ Fin (n - t) ≃ compS := (Fintype.equivOfCardEq hcomp_card).symm
  let p : Fin n → V := fun j ↦
    if hj : j.val < t then x ⟨j.val, hj⟩ else (eqv (Sum.inl ⟨j.val - t, by omega⟩)).1
  let q : Fin n → V := fun j ↦
    if hj : j.val < t then y ⟨j.val, hj⟩ else (eqv (Sum.inr ⟨j.val - t, by omega⟩)).1
  have hmemS : ∀ i : Fin t, x i ∈ S ∧ y i ∈ S := fun i ↦
    ⟨Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, rfl⟩⟩
  have hnotS : ∀ z : compS, z.1 ∉ S := fun z ↦ (Finset.mem_sdiff.mp z.2).2
  refine ⟨p, q, ?_, fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt htn⟩, ?_⟩⟩
  · rintro (a | a) (b | b) hab
    · simp only [Sum.elim_inl, p] at hab
      by_cases ha : a.val < t <;> by_cases hb : b.val < t
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h := congrArg Fin.val (Sum.inl.inj (hinj hab))
        exact congrArg Sum.inl (Fin.ext h)
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (hnotS _ (hab ▸ (hmemS ⟨a.val, ha⟩).1))
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (hnotS _ (hab.symm ▸ (hmemS ⟨b.val, hb⟩).1))
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h := congrArg Fin.val (Sum.inl.inj (eqv.injective (Subtype.ext hab)))
        simp only at h
        exact congrArg Sum.inl (Fin.ext (by omega))
    · simp only [Sum.elim_inl, Sum.elim_inr, p, q] at hab
      by_cases ha : a.val < t <;> by_cases hb : b.val < t
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (Sum.inl_ne_inr (hinj hab))
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (hnotS _ (hab ▸ (hmemS ⟨a.val, ha⟩).1))
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (hnotS _ (hab.symm ▸ (hmemS ⟨b.val, hb⟩).2))
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (Sum.inl_ne_inr (eqv.injective (Subtype.ext hab)))
    · simp only [Sum.elim_inl, Sum.elim_inr, p, q] at hab
      by_cases ha : a.val < t <;> by_cases hb : b.val < t
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (Sum.inr_ne_inl (hinj hab))
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (hnotS _ (hab ▸ (hmemS ⟨a.val, ha⟩).2))
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (hnotS _ (hab.symm ▸ (hmemS ⟨b.val, hb⟩).1))
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (Sum.inr_ne_inl (eqv.injective (Subtype.ext hab)))
    · simp only [Sum.elim_inr, q] at hab
      by_cases ha : a.val < t <;> by_cases hb : b.val < t
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h := congrArg Fin.val (Sum.inr.inj (hinj hab))
        exact congrArg Sum.inr (Fin.ext h)
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (hnotS _ (hab ▸ (hmemS ⟨a.val, ha⟩).2))
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact False.elim (hnotS _ (hab.symm ▸ (hmemS ⟨b.val, hb⟩).2))
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h := congrArg Fin.val (Sum.inr.inj (eqv.injective (Subtype.ext hab)))
        simp only at h
        exact congrArg Sum.inr (Fin.ext (by omega))
  · simp [p, q, i.isLt]

private lemma oddDoubleFactorial_four_eq : TauCeti.oddDoubleFactorial 4 = 105 := by
  simp only [TauCeti.oddDoubleFactorial_succ, TauCeti.oddDoubleFactorial_zero]
  norm_num

private lemma rademacher_markov_count {n : ℕ} (a : Fin n → ℝ) (M : ℝ) (hM : 0 < M) (μ : ℝ)
    (ha : ∀ i : Fin n, |a i| ≤ μ) :
    ((Finset.univ.filter fun ε : Fin n → ℤˣ ↦ M < |∑ i : Fin n, ε i • a i|).card : ℝ) *
        M ^ 8 ≤
      (Fintype.card (Fin n → ℤˣ) : ℝ) * (105 * (n : ℝ) ^ 4 * μ ^ 8) := by
  let bad := Finset.univ.filter fun ε : Fin n → ℤˣ ↦ M < |∑ i : Fin n, ε i • a i|
  have hbad_le : (bad.card : ℝ) * M ^ 8 ≤
      ∑ ε : Fin n → ℤˣ, |∑ i : Fin n, ε i • a i| ^ 8 := by
    calc (bad.card : ℝ) * M ^ 8
        = ∑ _ε ∈ bad, M ^ 8 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ε ∈ bad, |∑ i : Fin n, ε i • a i| ^ 8 := by
          refine Finset.sum_le_sum fun ε hε ↦ ?_
          exact pow_le_pow_left₀ hM.le (Finset.mem_filter.mp hε).2.le 8
      _ ≤ ∑ ε : Fin n → ℤˣ, |∑ i : Fin n, ε i • a i| ^ 8 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 8
  have hexp := TauCeti.expect_abs_sum_units_smul_pow_two_mul_le 4 a
  rw [show 2 * 4 = 8 by norm_num, oddDoubleFactorial_four_eq, Fintype.expect_eq_sum_div_card]
    at hexp
  have hl2 : ‖WithLp.toLp 2 a‖ ^ 2 ≤ (n : ℝ) * μ ^ 2 := by
    have h2 : ‖WithLp.toLp 2 a‖ ^ 2 = ∑ i : Fin n, a i ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) (WithLp.toLp 2 a)
    rw [h2]
    calc ∑ i : Fin n, a i ^ 2
        ≤ ∑ _i : Fin n, μ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (a i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
      _ = (n : ℝ) * μ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hl8 : ‖WithLp.toLp 2 a‖ ^ 8 ≤ (n : ℝ) ^ 4 * μ ^ 8 := by
    calc ‖WithLp.toLp 2 a‖ ^ 8
        = (‖WithLp.toLp 2 a‖ ^ 2) ^ 4 := by ring
      _ ≤ ((n : ℝ) * μ ^ 2) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) hl2 4
      _ = (n : ℝ) ^ 4 * μ ^ 8 := by ring
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard_pos] at hexp
  refine hbad_le.trans (hexp.trans ?_)
  have h105 : (105 : ℝ) * ‖WithLp.toLp 2 a‖ ^ 8 ≤ 105 * ((n : ℝ) ^ 4 * μ ^ 8) :=
    mul_le_mul_of_nonneg_left hl8 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h105 hcard_pos.le]

/-- **Polynomial-moment balanced partition theorem for bounded nonnegative weights**:
for any finite vertex type `V` with `Fintype.card V = 2 * n`, any `n ≥ (210 * μ ^ 8) ^ 3 + 1`,
any nonnegative weight `w : V → V → ℝ` bounded by `μ`, and any `t` pairwise vertex-disjoint
pairs `(x i, y i)`, there exists an equal-size bipartition `(A, B)` of `V` separating every pair
`(x i, y i)` with `|∑ u ∈ A, w v u - ∑ u ∈ B, w v u| ≤ n ^ (2 / 3)` for every vertex `v`. -/
theorem exists_equitable_bipartition_weight {V : Type*} [Fintype V] [DecidableEq V]
    {n μ t : ℕ} (hn : (210 * μ ^ 8) ^ 3 + 1 ≤ n) (hcard : Fintype.card V = 2 * n)
    (w : V → V → ℝ) (hw0 : ∀ u v : V, 0 ≤ w u v) (hwμ : ∀ u v : V, w u v ≤ (μ : ℝ))
    (x y : Fin t → V) (hinj : Function.Injective (Sum.elim x y)) :
    ∃ A B : Finset V,
      Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = B.card ∧
      (∀ i : Fin t, (A ∩ {x i, y i}).card = 1) ∧
      ∀ v : V, |∑ u ∈ A, w v u - ∑ u ∈ B, w v u| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
  classical
  obtain ⟨p, q, hpq_inj, hpairs⟩ := exists_pairing_extending hcard x y hinj
  let leftV (ε : Fin n → ℤˣ) (i : Fin n) : V := if ε i = 1 then p i else q i
  let rightV (ε : Fin n → ℤˣ) (i : Fin n) : V := if ε i = 1 then q i else p i
  have hleft_inj (ε : Fin n → ℤˣ) : Function.Injective (leftV ε) := by
    intro i j hij
    by_cases hi : ε i = 1 <;> by_cases hj : ε j = 1 <;>
      simp only [leftV, hi, hj, ↓reduceIte] at hij
    · exact Sum.inl.inj (hpq_inj hij)
    · exact False.elim (Sum.inl_ne_inr (hpq_inj hij))
    · exact False.elim (Sum.inr_ne_inl (hpq_inj hij))
    · exact Sum.inr.inj (hpq_inj hij)
  have hright_inj (ε : Fin n → ℤˣ) : Function.Injective (rightV ε) := by
    intro i j hij
    by_cases hi : ε i = 1 <;> by_cases hj : ε j = 1 <;>
      simp only [rightV, hi, hj, ↓reduceIte] at hij
    · exact Sum.inr.inj (hpq_inj hij)
    · exact False.elim (Sum.inr_ne_inl (hpq_inj hij))
    · exact False.elim (Sum.inl_ne_inr (hpq_inj hij))
    · exact Sum.inl.inj (hpq_inj hij)
  have hlr_ne (ε : Fin n → ℤˣ) (i j : Fin n) : leftV ε i ≠ rightV ε j := by
    intro hij
    by_cases hi : ε i = 1 <;> by_cases hj : ε j = 1 <;>
      simp only [leftV, rightV, hi, hj, ↓reduceIte] at hij
    · exact Sum.inl_ne_inr (hpq_inj hij)
    · have := Sum.inl.inj (hpq_inj hij); subst this; exact hj hi
    · have := Sum.inr.inj (hpq_inj hij); subst this; exact hi hj
    · exact Sum.inr_ne_inl (hpq_inj hij)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (by omega) hn)
  let M : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hn_pos _
  let bad (v : V) : Finset (Fin n → ℤˣ) :=
    Finset.univ.filter fun ε ↦ M < |∑ i : Fin n, ε i • (w v (p i) - w v (q i))|
  have ha_bd (v : V) (i : Fin n) : |w v (p i) - w v (q i)| ≤ (μ : ℝ) := by
    have h1 := hw0 v (p i); have h2 := hwμ v (p i)
    have h3 := hw0 v (q i); have h4 := hwμ v (q i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmarkov (v : V) :
      ((bad v).card : ℝ) * M ^ 8 ≤
        (Fintype.card (Fin n → ℤˣ) : ℝ) * (105 * (n : ℝ) ^ 4 * (μ : ℝ) ^ 8) :=
    rademacher_markov_count (fun i ↦ w v (p i) - w v (q i)) M hM_pos μ (ha_bd v)
  have hsum_bad :
      (∑ v : V, ((bad v).card : ℝ)) * M ^ 8 ≤
        (Fintype.card (Fin n → ℤˣ) : ℝ) * (210 * (μ : ℝ) ^ 8 * (n : ℝ) ^ 5) := by
    rw [Finset.sum_mul]
    calc ∑ v : V, ((bad v).card : ℝ) * M ^ 8
        ≤ ∑ _v : V, (Fintype.card (Fin n → ℤˣ) : ℝ) * (105 * (n : ℝ) ^ 4 * (μ : ℝ) ^ 8) :=
          Finset.sum_le_sum fun v _ ↦ hmarkov v
      _ = (Fintype.card V : ℝ) *
            ((Fintype.card (Fin n → ℤˣ) : ℝ) * (105 * (n : ℝ) ^ 4 * (μ : ℝ) ^ 8)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card (Fin n → ℤˣ) : ℝ) * (210 * (μ : ℝ) ^ 8 * (n : ℝ) ^ 5) := by
          rw [hcard]; push_cast; ring
  have hM8_pow3 : (M ^ 8) ^ 3 = (n : ℝ) ^ 16 := by
    have hM3 : M ^ 3 = (n : ℝ) ^ 2 := by
      rw [show M ^ 3 = M ^ ((3 : ℕ) : ℝ) from (Real.rpow_natCast M 3).symm,
        ← Real.rpow_mul hn_pos.le]
      norm_num
    calc (M ^ 8) ^ 3 = (M ^ 3) ^ 8 := by ring
      _ = ((n : ℝ) ^ 2) ^ 8 := by rw [hM3]
      _ = (n : ℝ) ^ 16 := by ring
  have hthresh : 210 * (μ : ℝ) ^ 8 * (n : ℝ) ^ 5 < M ^ 8 := by
    have hlt_n : (210 * (μ : ℝ) ^ 8) ^ 3 < (n : ℝ) := by
      exact_mod_cast (by omega : (210 * μ ^ 8) ^ 3 < n)
    have hpow3 : (210 * (μ : ℝ) ^ 8 * (n : ℝ) ^ 5) ^ 3 < (M ^ 8) ^ 3 := by
      rw [hM8_pow3]
      calc (210 * (μ : ℝ) ^ 8 * (n : ℝ) ^ 5) ^ 3
          = (210 * (μ : ℝ) ^ 8) ^ 3 * (n : ℝ) ^ 15 := by ring
        _ < (n : ℝ) * (n : ℝ) ^ 15 := mul_lt_mul_of_pos_right hlt_n (pow_pos hn_pos 15)
        _ = (n : ℝ) ^ 16 := by ring
    exact lt_of_pow_lt_pow_left₀ 3 (pow_nonneg hM_pos.le 8) hpow3
  have hcard_lt : (∑ v : V, (bad v).card) < Fintype.card (Fin n → ℤˣ) := by
    have hreal : (∑ v : V, ((bad v).card : ℝ)) < (Fintype.card (Fin n → ℤˣ) : ℝ) := by
      by_contra hge
      push Not at hge
      have h1 : (Fintype.card (Fin n → ℤˣ) : ℝ) * M ^ 8 ≤
          (∑ v : V, ((bad v).card : ℝ)) * M ^ 8 :=
        mul_le_mul_of_nonneg_right hge (pow_nonneg hM_pos.le 8)
      have h2 := h1.trans hsum_bad
      have hlt' : (Fintype.card (Fin n → ℤˣ) : ℝ) * (210 * (μ : ℝ) ^ 8 * (n : ℝ) ^ 5) <
          (Fintype.card (Fin n → ℤˣ) : ℝ) * M ^ 8 :=
        mul_lt_mul_of_pos_left hthresh (Nat.cast_pos.mpr Fintype.card_pos)
      linarith
    exact_mod_cast hreal
  have hbi_lt : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Fin n → ℤˣ)).card :=
    lt_of_le_of_lt Finset.card_biUnion_le (by simpa using hcard_lt)
  have hne_diff : ((Finset.univ : Finset (Fin n → ℤˣ)) \ Finset.univ.biUnion bad).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ by have := Finset.card_le_card hsub; omega
  obtain ⟨ε, hε⟩ := hne_diff
  have hε_good : ∀ v : V, |∑ i : Fin n, ε i • (w v (p i) - w v (q i))| ≤ M := fun v ↦ by
    have hnot : ε ∉ bad v := fun hb ↦
      (Finset.mem_sdiff.mp hε).2 (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hb⟩)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hnot
  let A : Finset V := Finset.univ.image (leftV ε)
  let B : Finset V := Finset.univ.image (rightV ε)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp huA
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp huB
    exact hlr_ne ε i j (hi.trans hj.symm)
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injective _ (hleft_inj ε), Finset.card_fin]
  have hBcard : B.card = n := by
    rw [Finset.card_image_of_injective _ (hright_inj ε), Finset.card_fin]
  have hunion : A ∪ B = Finset.univ := Finset.eq_univ_of_card (A ∪ B) (by
    rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard, hcard]; omega)
  refine ⟨A, B, hdisj, hunion, by omega, fun i ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨j, hpj, hqj⟩ := hpairs i
    rcases Int.units_eq_one_or (ε j) with h1 | hm1
    · have hxA : x i ∈ A := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [leftV, h1, hpj]⟩
      have hyA : y i ∉ A := fun hy ↦ by
        have hyB : y i ∈ B := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [rightV, h1, hqj]⟩
        exact Finset.disjoint_left.mp hdisj hy hyB
      rw [show A ∩ {x i, y i} = {x i} by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hzA, hze⟩ ↦ hze.resolve_right fun hyz ↦ hyA (hyz ▸ hzA),
          fun h ↦ ⟨h ▸ hxA, Or.inl h⟩⟩, Finset.card_singleton]
    · have hm1' : ε j ≠ 1 := by rw [hm1]; decide
      have hyA : y i ∈ A :=
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [leftV, hm1', hqj]⟩
      have hxA : x i ∉ A := fun hx ↦ by
        have hxB : x i ∈ B :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp [rightV, hm1', hpj]⟩
        exact Finset.disjoint_left.mp hdisj hx hxB
      rw [show A ∩ {x i, y i} = {y i} by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hzA, hze⟩ ↦ hze.resolve_left fun hxz ↦ hxA (hxz ▸ hzA),
          fun h ↦ ⟨h ▸ hyA, Or.inr h⟩⟩, Finset.card_singleton]
  · have hsumA : ∑ u ∈ A, w v u = ∑ i : Fin n, w v (leftV ε i) :=
      Finset.sum_image fun i _ j _ h ↦ hleft_inj ε h
    have hsumB : ∑ u ∈ B, w v u = ∑ i : Fin n, w v (rightV ε i) :=
      Finset.sum_image fun i _ j _ h ↦ hright_inj ε h
    have hdiff : ∑ u ∈ A, w v u - ∑ u ∈ B, w v u =
        ∑ i : Fin n, ε i • (w v (p i) - w v (q i)) := by
      rw [hsumA, hsumB, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or (ε i) with h1 | hm1
      · simp [leftV, rightV, h1]
      · simp [leftV, rightV, hm1, Units.smul_def]
    rw [hdiff]
    exact hε_good v

/-- **Shan's balanced bipartition lemma** (for `0 ≤ t ≤ n` disjoint vertex pairs): there exists
`n₀ : ℕ` with `0 < n₀` such that every simple graph `G` on `2 * n` vertices (`n ≥ n₀`) with
pairwise distinct vertices `(x_i, y_i)` (`i : Fin t`) admits a bipartition `(A, B)` of `V` with
`|A| = |B|`, `|A ∩ {x_i, y_i}| = 1` for every `i`, and `|d_A(v) - d_B(v)| ≤ n ^ (2 / 3)` for every
`v : V`. -/
theorem exists_equitable_bipartition :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {n t : ℕ}, n₀ ≤ n → Fintype.card V = 2 * n →
      ∀ (x y : Fin t → V), Function.Injective (Sum.elim x y) →
      ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = B.card ∧
        (∀ i : Fin t, (A ∩ {x i, y i}).card = 1) ∧
        ∀ v : V,
          |((G.neighborFinset v ∩ A).card : ℝ) - ((G.neighborFinset v ∩ B).card : ℝ)| ≤
            (n : ℝ) ^ ((2 : ℝ) / 3) := by
  refine ⟨210 ^ 3 + 1, by omega, fun {V} _ _ G _ {n t} hn hcard x y hinj ↦ ?_⟩
  let w : V → V → ℝ := fun u v ↦ if G.Adj u v then 1 else 0
  have hn' : (210 * 1 ^ 8) ^ 3 + 1 ≤ n := by simpa using hn
  obtain ⟨A, B, hdisj, hunion, hcardEq, hpair, hbal⟩ :=
    exists_equitable_bipartition_weight (μ := 1) hn' hcard w
      (fun u v ↦ by dsimp [w]; split_ifs <;> norm_num)
      (fun u v ↦ by dsimp [w]; split_ifs <;> norm_num) x y hinj
  refine ⟨A, B, hdisj, hunion, hcardEq, hpair, fun v ↦ ?_⟩
  have hsum : ∀ S : Finset V, ∑ u ∈ S, w v u = ((G.neighborFinset v ∩ S).card : ℝ) := fun S ↦ by
    simp only [w, Finset.sum_boole]
    rw [show (S.filter fun u ↦ G.Adj v u) = G.neighborFinset v ∩ S by
      ext u; simp [Finset.mem_inter, G.mem_neighborFinset, and_comm]]
  simpa only [hsum A, hsum B] using hbal v

/-- Count of edges of a multigraph `G` incident to `v` whose other endpoint lies in `S`. For
loopless `G`, this equals `∑ u ∈ S, G.edgeMultiplicity v u`. -/
noncomputable def crossDegreeCount {V β : Type*} (G : Graph V β) [Finite E(G)]
    (v : V) (S : Finset V) : ℕ := by
  classical
  exact ((Set.toFinite {e : E(G) | ∃ u ∈ S, G.IsLink e.1 v u}).toFinset).card

lemma crossDegreeCount_def {V β : Type*} (G : Graph V β) [Finite E(G)]
    (v : V) (S : Finset V) :
    crossDegreeCount G v S = ∑ u ∈ S, G.edgeMultiplicity v u := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  rw [crossDegreeCount]
  let f : E(G) → V := fun e ↦ if h : ∃ u ∈ S, G.IsLink e.1 v u then h.choose else v
  have hf_mem : ∀ e ∈ (Set.toFinite {e : E(G) | ∃ u ∈ S, G.IsLink e.1 v u}).toFinset,
      f e ∈ S := by
    intro e he
    have h : ∃ u ∈ S, G.IsLink e.1 v u := by simpa using he
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec.1
  rw [Finset.card_eq_sum_card_fiberwise hf_mem]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hfinLink : (G.linkEdgeSet v u).Finite :=
    (G.finite_incidenceSet v).subset (G.linkEdgeSet_subset_incidenceSet_left v u)
  rw [G.edgeMultiplicity_def, ← hfinLink.coe_toFinset, Set.ncard_coe_finset]
  have heq : (((Set.toFinite {e : E(G) | ∃ u' ∈ S, G.IsLink e.1 v u'}).toFinset).filter
      fun e ↦ f e = u).image Subtype.val =
      hfinLink.toFinset := by
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Subtype.exists]
    constructor
    · rintro ⟨e, heG, ⟨⟨u', hu'S, hlink⟩, hfe⟩, rfl⟩
      have hEx : ∃ w ∈ S, G.IsLink e v w := ⟨u', hu'S, hlink⟩
      have hfu : f ⟨e, heG⟩ = hEx.choose := by simp [f, hEx]
      rw [hfu] at hfe
      have hch := hEx.choose_spec.2
      rwa [G.mem_linkEdgeSet_iff, ← hfe]
    · intro hvu
      rw [G.mem_linkEdgeSet_iff] at hvu
      refine ⟨e, hvu.edge_mem, ⟨⟨u, hu, hvu⟩, ?_⟩, rfl⟩
      have hEx : ∃ w ∈ S, G.IsLink e v w := ⟨u, hu, hvu⟩
      simp only [f, hEx, ↓reduceDIte]
      exact hEx.choose_spec.2.right_unique hvu
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, heq]

/-- Multigraph version of Shan's balanced bipartition lemma: every finite multigraph
`G : Graph V β` with `|V| = 2 * n`, `maxMultiplicity ≤ μ`, and `n ≥ (210 * μ ^ 8) ^ 3 + 1` admits
an equitable bipartition `(A, B)` with `|d_A(v) - d_B(v)| ≤ n ^ (2 / 3)` at every vertex `v`. -/
theorem exists_multigraph_equitable_bipartition {V β : Type*} [Fintype V] [DecidableEq V]
    (G : Graph V β) [Finite E(G)] (hV : V(G) = Set.univ)
    {n μ t : ℕ} (hn : (210 * μ ^ 8) ^ 3 + 1 ≤ n) (hcard : Fintype.card V = 2 * n)
    (hμ : G.maxMultiplicity ≤ μ) (x y : Fin t → V) (hinj : Function.Injective (Sum.elim x y)) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = B.card ∧
      (∀ i : Fin t, (A ∩ {x i, y i}).card = 1) ∧
      ∀ v : V,
        |(crossDegreeCount G v A : ℝ) - (crossDegreeCount G v B : ℝ)| ≤
          (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have : Finite V(G) := Set.finite_coe_iff.mpr (by rw [hV]; exact Set.finite_univ)
  let w : V → V → ℝ := fun u v ↦ (G.edgeMultiplicity u v : ℝ)
  obtain ⟨A, B, hdisj, hunion, hcardEq, hpair, hbal⟩ :=
    exists_equitable_bipartition_weight hn hcard w
      (fun u v ↦ Nat.cast_nonneg _)
      (fun u v ↦ Nat.cast_le.mpr ((G.edgeMultiplicity_le_maxMultiplicity u v).trans hμ))
      x y hinj
  refine ⟨A, B, hdisj, hunion, hcardEq, hpair, fun v ↦ ?_⟩
  have hsum : ∀ S : Finset V, ∑ u ∈ S, w v u = (crossDegreeCount G v S : ℝ) := fun S ↦ by
    rw [crossDegreeCount_def]; push_cast; rfl
  simpa only [hsum A, hsum B] using hbal v

end Papers.arxiv_2412_05352
