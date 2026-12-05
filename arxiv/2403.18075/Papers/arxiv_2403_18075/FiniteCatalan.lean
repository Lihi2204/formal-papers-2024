module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.ReversalAndAlternating
public import Papers.arxiv_2403_18075.LinearShuffle
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating

/-!
# Finite Catalan Constant and Weight-2 Alternating Relations (Proposition 4.5)

This module formalizes the finite Catalan constant identity and weight-$2$ alternating linear
shuffle / reversal identities from Proposition 4.5 (`main.tex` lines 1032--1060) of Jianqiang
Zhao, *Finite and Symmetric Euler Sums and Finite and Symmetric (Alternating) Multiple $T$-Values*
(`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

1. Integrality of classical Euler numbers $E_n \in \mathbb{Z}$ (`eulerNumber_isInt`), ensuring
   well-definedness of $G_{\mathcal{A}} = (E_{p-3}/2 \bmod p)_{3 < p \in \mathcal{P}}$
   (`finiteCatalan`).
2. Depth-$1$ evaluation $T_{\mathcal{A}}(\overline{2}) = G_{\mathcal{A}}$
   (`finiteAltMultipleT_singleton_neg_two`), proved via Euler polynomial difference telescoping
   $E_n(x + 1) + E_n(x) = 2x^n$ and Appell's translation identity.
3. Weight-$2$ vanishing ($T_{\mathcal{A}}(2) = T_{\mathcal{A}}(1, 1) = 0$), linear shuffle relation
   $2T_{\mathcal{A}}(1, \overline{1}) + T_{\mathcal{A}}(\overline{1}, \overline{1}) = 0$
   (`two_mul_finiteAltMultipleT_one_neg_one_add_neg_one_neg_one`), and reversal relation
   $T_{\mathcal{A}}(\overline{1}, 1) = -(-1)^{p'} T_{\mathcal{A}}(1, \overline{1})$
   (`finiteAltMultipleT_neg_one_one_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

/-! ### Section 1: Integrality of Euler Numbers and
$T_{\mathcal{A}}(\overline{2}) = G_{\mathcal{A}}$ -/

section FiniteCatalanEvaluation

/-- Every classical Euler number $E_n$ (`_root_.eulerNumber n : ℚ`) is an integer. -/
theorem eulerNumber_isInt (n : ℕ) : ∃ z : ℤ, _root_.eulerNumber n = z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · rcases eq_or_ne m 0 with rfl | hm0
      · exact ⟨1, by simp⟩
      · have hsum := sum_choose_two_mul_eulerNumber_rat m
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
          ite_eq_right hm0, add_eq_zero_iff_eq_neg] at hsum
        have hex : ∀ j : ℕ, ∃ z : ℤ, j < m → _root_.eulerNumber (2 * j) = z := fun j ↦
          if hj : j < m then
            let ⟨z, hz⟩ := ih (2 * j) (by omega)
            ⟨z, fun _ ↦ hz⟩
          else ⟨0, fun h ↦ absurd h hj⟩
        choose z hz using hex
        refine ⟨-∑ j ∈ Finset.range m, ((2 * m).choose (2 * j) : ℤ) * z j, ?_⟩
        have hE : _root_.eulerNumber (2 * m) =
            -∑ j ∈ Finset.range m, ((2 * m).choose (2 * j) : ℚ) * _root_.eulerNumber (2 * j) := by
          linarith [hsum]
        rw [← two_mul, hE]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hz j (Finset.mem_range.mp hj)]
    · exact ⟨0, by rw [eulerNumber_eq_zero_of_odd hodd, Int.cast_zero]⟩

private lemma bernoulli_odd_ge_three_eq_zero {k : ℕ} (hk3 : 3 ≤ k) (hodd : Odd k) :
    _root_.bernoulli k = 0 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli'_eq_zero_of_odd hodd (by omega)]

private lemma aeval_euler_zero_eq_zero_of_even_pos {n : ℕ} (hn2 : 2 ≤ n) (heven : Even n) :
    Polynomial.aeval (0 : ℚ) (Polynomial.euler n) = 0 := by
  rw [Polynomial.aeval_euler_zero, Algebra.algebraMap_self, RingHom.id_apply,
    bernoulli_odd_ge_three_eq_zero (by omega) (heven.add_odd odd_one), mul_zero]

private lemma descTruncatedAltT_singleton_neg_two_eq (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    have : Fact p.Prime := ⟨hp⟩
    descTruncatedAltT (ZMod p) p [.neg 2] = ((_root_.eulerNumber (p - 3) : ℚ) : ZMod p) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set N : ℕ := (p - 1) / 2
  have hpN : p = 2 * N + 1 := by omega
  have hN2 : 2 ≤ N := by omega
  rw [descTruncatedAltT_def]
  have hsum_range :
      (∑ n : DescBoundedTuple p ([SignedIndex.neg 2]).length with IsMultipleTParity n.1,
        ∏ j : Fin ([SignedIndex.neg 2]).length,
          ((signedIndexRingSign (ZMod p) ([SignedIndex.neg 2])[j]) ^
              ((n.1 j - (([SignedIndex.neg 2]).length - j.1)) / 2)) /
            ((n.1 j : ZMod p) ^ (([SignedIndex.neg 2])[j].abs : ℕ))) =
      ∑ r ∈ Finset.range N, (-1 : ZMod p) ^ r * ((2 * r + 1 : ZMod p) ^ (p - 3)) := by
    refine Finset.sum_bij
      (fun n _ ↦ (n.1 ⟨0, by decide⟩ - 1) / 2) ?_ ?_ ?_ ?_
    · intro n hn
      have hpar := (Finset.mem_filter.mp hn).2 ⟨0, by decide⟩
      have hbnd := n.2.2 ⟨0, by decide⟩
      simp only [List.length_cons, List.length_nil, zero_add, tsub_zero] at hpar hbnd
      exact Finset.mem_range.mpr (by omega)
    · intro n₁ hn₁ n₂ hn₂ heq
      have hp1 := (Finset.mem_filter.mp hn₁).2 ⟨0, by decide⟩
      have hp2 := (Finset.mem_filter.mp hn₂).2 ⟨0, by decide⟩
      simp only [List.length_cons, List.length_nil, zero_add, tsub_zero] at hp1 hp2
      apply Subtype.ext; funext j; fin_cases j
      dsimp only at heq ⊢; omega
    · intro r hr
      have hrlt := Finset.mem_range.mp hr
      have hlo : 0 < 2 * r + 1 := by omega
      have hhi : 2 * r + 1 < p := by omega
      refine ⟨⟨fun _ ↦ 2 * r + 1,
          fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
          fun _ ↦ ⟨hlo, hhi⟩⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j; fin_cases j; simp
    · intro n hn
      have hpar := (Finset.mem_filter.mp hn).2 ⟨0, by decide⟩
      have hbnd := n.2.2 ⟨0, by decide⟩
      simp only [List.length_cons, List.length_nil, zero_add, tsub_zero] at hpar hbnd
      set r := (n.1 ⟨0, by decide⟩ - 1) / 2
      have hnval : n.1 ⟨0, by decide⟩ = 2 * r + 1 := by omega
      have hnval' : n.1 0 = 2 * r + 1 := hnval
      have hprod :
          (∏ j : Fin ([SignedIndex.neg 2]).length,
            ((signedIndexRingSign (ZMod p) ([SignedIndex.neg 2])[j]) ^
                ((n.1 j - (([SignedIndex.neg 2]).length - j.1)) / 2)) /
              ((n.1 j : ZMod p) ^ (([SignedIndex.neg 2])[j].abs : ℕ))) =
          ((signedIndexRingSign (ZMod p) ([SignedIndex.neg 2])[0]) ^
              ((n.1 0 - (([SignedIndex.neg 2]).length - 0)) / 2)) /
            ((n.1 0 : ZMod p) ^ (([SignedIndex.neg 2])[0].abs : ℕ)) :=
        Fin.prod_univ_one (fun j : Fin 1 ↦
          ((signedIndexRingSign (ZMod p) ([SignedIndex.neg 2])[j]) ^
              ((n.1 j - (([SignedIndex.neg 2]).length - j.1)) / 2)) /
            ((n.1 j : ZMod p) ^ (([SignedIndex.neg 2])[j].abs : ℕ)))
      rw [hprod]
      rw [show ([SignedIndex.neg 2] : List SignedIndex)[0] = .neg 2 from rfl]
      simp only [signedIndexRingSign_def, SignedIndex.neg_abs, PNat.val_ofNat, hnval',
        show ([SignedIndex.neg 2] : List SignedIndex).length - 0 = 1 by rfl,
        show (2 * r + 1 - 1) / 2 = r by omega]
      have hne0 : ((2 * r + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 * r + 1 := (ZMod.natCast_eq_zero_iff _ p).mp h0
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hflt : ((2 * r + 1 : ℕ) : ZMod p) ^ (p - 1) = 1 :=
        ZMod.pow_card_sub_one_eq_one hne0
      have hinv : (((2 * r + 1 : ℕ) : ZMod p) ^ 2)⁻¹ =
          ((2 * r + 1 : ℕ) : ZMod p) ^ (p - 3) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_add, show 2 + (p - 3) = p - 1 by omega, hflt]
      rw [div_eq_mul_inv, hinv]
      push_cast; rfl
  rw [hsum_range]
  have hp3_even : Even (p - 3) := ⟨N - 1, by omega⟩
  have hreindex :
      (∑ r ∈ Finset.range N, (-1 : ZMod p) ^ r * ((2 * r + 1 : ZMod p) ^ (p - 3))) =
      (-1 : ZMod p) ^ N * (2 : ZMod p) ^ (p - 3) *
        ∑ k ∈ Finset.range (N + 1), (-1 : ZMod p) ^ k * ((k : ZMod p) ^ (p - 3)) := by
    rw [Finset.sum_range_succ' _ N, Nat.cast_zero, zero_pow (by omega : p - 3 ≠ 0),
      mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ N - 1 - r)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
      (fun k hk ↦ ⟨N - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
        by have := Finset.mem_range.mp hk; omega⟩)
      (fun r hr ↦ ?_)
    have hrlt := Finset.mem_range.mp hr
    set k := N - 1 - r
    have hrk : r = N - 1 - k := by omega
    have h2r : (2 * r + 1 : ZMod p) = -((2 : ZMod p) * ((k + 1 : ℕ) : ZMod p)) := by
      have hnat : 2 * r + 1 + 2 * (k + 1) = p := by omega
      have hcast := congrArg (Nat.cast : ℕ → ZMod p) hnat
      push_cast at hcast ⊢
      rw [ZMod.natCast_self] at hcast
      linear_combination hcast
    have hpow_eq : (2 * r + 1 : ZMod p) ^ (p - 3) =
        (2 : ZMod p) ^ (p - 3) * (((k + 1 : ℕ) : ZMod p) ^ (p - 3)) := by
      rw [h2r, hp3_even.neg_pow, mul_pow]
    have hsign : (-1 : ZMod p) ^ r = (-1 : ZMod p) ^ N * (-1 : ZMod p) ^ (k + 1) := by
      rw [← pow_add, show N + (k + 1) = r + 2 * (k + 1) by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    rw [hpow_eq, hsign]; ring
  rw [hreindex]
  have htelQ :
      (2 : ℚ) * ∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k * ((k : ℚ) ^ (p - 3)) =
      (-1 : ℚ) ^ N * Polynomial.aeval ((1 / 2 : ℚ) + (p : ℚ) / 2) (Polynomial.euler (p - 3)) := by
    have hstep :
        (2 : ℚ) * ∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k * ((k : ℚ) ^ (p - 3)) =
        ∑ k ∈ Finset.range (N + 1),
          ((-1 : ℚ) ^ k * Polynomial.aeval (k : ℚ) (Polynomial.euler (p - 3)) -
            (-1 : ℚ) ^ (k + 1) *
              Polynomial.aeval ((k + 1 : ℕ) : ℚ) (Polynomial.euler (p - 3))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heul := Polynomial.aeval_euler_add_one_add (R := ℚ) (p - 3) (k : ℚ)
      push_cast at heul ⊢
      rw [pow_succ]
      linear_combination -((-1 : ℚ) ^ k * heul)
    rw [hstep, Finset.sum_range_sub'
      (fun k ↦ (-1 : ℚ) ^ k * Polynomial.aeval (k : ℚ) (Polynomial.euler (p - 3))) (N + 1),
      Nat.cast_zero, pow_zero, one_mul,
      aeval_euler_zero_eq_zero_of_even_pos (by omega) hp3_even, zero_sub, pow_succ]
    have hN1 : ((N + 1 : ℕ) : ℚ) = (1 / 2 : ℚ) + (p : ℚ) / 2 := by
      have hpQ : (p : ℚ) = 2 * (N : ℚ) + 1 := by exact_mod_cast hpN
      push_cast; linarith
    rw [hN1]; ring
  have happell :
      (2 : ℚ) ^ (p - 3) *
        Polynomial.aeval ((1 / 2 : ℚ) + (p : ℚ) / 2) (Polynomial.euler (p - 3)) =
      _root_.eulerNumber (p - 3) +
        (p : ℚ) * ∑ j ∈ Finset.range (p - 3),
          ((p - 3).choose j : ℚ) * _root_.eulerNumber j * ((p : ℚ) ^ (p - 4 - j)) := by
    rw [Polynomial.aeval_euler_add, Finset.mul_sum, Finset.sum_range_succ, Nat.choose_self,
      Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, add_comm]
    have heul_top : (2 : ℚ) ^ (p - 3) * Polynomial.aeval (1 / 2 : ℚ) (Polynomial.euler (p - 3)) =
        _root_.eulerNumber (p - 3) := by
      simpa [Polynomial.aeval_def] using (eulerNumber_def (p - 3)).symm
    rw [heul_top]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj
    have heul_j : (2 : ℚ) ^ j * Polynomial.aeval (1 / 2 : ℚ) (Polynomial.euler j) =
        _root_.eulerNumber j := by
      simpa [Polynomial.aeval_def] using (eulerNumber_def j).symm
    have hpow2 : (2 : ℚ) ^ (p - 3) = (2 : ℚ) ^ j * (2 : ℚ) ^ (p - 3 - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjlt.le]
    have hpowp : (p : ℚ) ^ (p - 3 - j) = (p : ℚ) * (p : ℚ) ^ (p - 4 - j) := by
      rw [← pow_succ']; congr 1; omega
    calc (2 : ℚ) ^ (p - 3) *
          (((p - 3).choose j : ℚ) * Polynomial.aeval (1 / 2 : ℚ) (Polynomial.euler j) *
            ((p : ℚ) / 2) ^ (p - 3 - j))
        = ((p - 3).choose j : ℚ) *
            ((2 : ℚ) ^ j * Polynomial.aeval (1 / 2 : ℚ) (Polynomial.euler j)) *
            ((2 : ℚ) ^ (p - 3 - j) * ((p : ℚ) / 2) ^ (p - 3 - j)) := by rw [hpow2]; ring
      _ = ((p - 3).choose j : ℚ) * _root_.eulerNumber j * ((p : ℚ) ^ (p - 3 - j)) := by
          rw [heul_j, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℚ) ≠ 0)]
      _ = (p : ℚ) * (((p - 3).choose j : ℚ) * _root_.eulerNumber j *
            ((p : ℚ) ^ (p - 4 - j))) := by
          rw [hpowp]; ring
  have hint_id :
      (2 : ℤ) * ((2 : ℤ) ^ (p - 3) *
          ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (k : ℤ) ^ (p - 3)) =
      (-1 : ℤ) ^ N * ((eulerNumber_isInt (p - 3)).choose +
        (p : ℤ) * ∑ j ∈ Finset.range (p - 3),
          ((p - 3).choose j : ℤ) * (eulerNumber_isInt j).choose * (p : ℤ) ^ (p - 4 - j)) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← (eulerNumber_isInt (p - 3)).choose_spec]
    have hsum_z :
        (∑ j ∈ Finset.range (p - 3),
          ((p - 3).choose j : ℚ) * ((eulerNumber_isInt j).choose : ℚ) * (p : ℚ) ^ (p - 4 - j)) =
        ∑ j ∈ Finset.range (p - 3),
          ((p - 3).choose j : ℚ) * _root_.eulerNumber j * (p : ℚ) ^ (p - 4 - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← (eulerNumber_isInt j).choose_spec]
    rw [hsum_z, ← happell]
    calc (2 : ℚ) * ((2 : ℚ) ^ (p - 3) *
            ∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k * (k : ℚ) ^ (p - 3))
        = (2 : ℚ) ^ (p - 3) *
            ((2 : ℚ) * ∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k * (k : ℚ) ^ (p - 3)) := by ring
      _ = (-1 : ℚ) ^ N * ((2 : ℚ) ^ (p - 3) *
            Polynomial.aeval ((1 / 2 : ℚ) + (p : ℚ) / 2) (Polynomial.euler (p - 3))) := by
          rw [htelQ]; ring
  have hcast_mod := congrArg (Int.cast : ℤ → ZMod p) hint_id
  push_cast at hcast_mod
  rw [ZMod.natCast_self, zero_mul, add_zero] at hcast_mod
  have heul_cast : ((_root_.eulerNumber (p - 3) : ℚ) : ZMod p) =
      (((eulerNumber_isInt (p - 3)).choose : ℤ) : ZMod p) := by
    have hspec : _root_.eulerNumber (p - 3) = ((eulerNumber_isInt (p - 3)).choose : ℚ) :=
      (eulerNumber_isInt (p - 3)).choose_spec
    exact (congrArg (Rat.cast : ℚ → ZMod p) hspec).trans (Rat.cast_intCast _)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  rw [heul_cast]
  apply mul_left_cancel₀ h2ne
  rw [mul_div_cancel₀ _ h2ne]
  calc (2 : ZMod p) * ((-1 : ZMod p) ^ N * (2 : ZMod p) ^ (p - 3) *
          ∑ k ∈ Finset.range (N + 1), (-1 : ZMod p) ^ k * (k : ZMod p) ^ (p - 3))
      = (-1 : ZMod p) ^ N * ((2 : ZMod p) * ((2 : ZMod p) ^ (p - 3) *
          ∑ k ∈ Finset.range (N + 1), (-1 : ZMod p) ^ k * (k : ZMod p) ^ (p - 3))) := by ring
    _ = (-1 : ZMod p) ^ N *
          ((-1 : ZMod p) ^ N * (((eulerNumber_isInt (p - 3)).choose : ℤ) : ZMod p)) := by
        rw [hcast_mod]
    _ = (((eulerNumber_isInt (p - 3)).choose : ℤ) : ZMod p) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, even_two_mul _ |>.neg_one_pow, one_mul]

/-- Depth-$1$ evaluation at $\overline{2}$ (`main.tex` line 1056):
$T_{\mathcal{A}}(\overline{2}) = G_{\mathcal{A}}$. -/
theorem finiteAltMultipleT_singleton_neg_two :
    finiteAltMultipleT [.neg 2] = finiteCatalan := by
  rw [finiteAltMultipleT_def, finiteCatalan_def]
  refine mkKanekoZagier_eq_of_forall_gt 3 fun p hp3 ↦ ?_
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only at hp3 ⊢
  simp only [hp3, ↓reduceIte]
  exact descTruncatedAltT_singleton_neg_two_eq p hp hp3

end FiniteCatalanEvaluation

/-! ### Section 2: Weight-$2$ Relations for $\mathsf{FAMTV}_2$ -/

section FAMTVWeightTwoRelations

private lemma finiteEulerSumLin_add_local (x y : WordAlg3) :
    finiteEulerSumLin (x + y) = finiteEulerSumLin x + finiteEulerSumLin y := by
  rw [finiteEulerSumLin_def, finiteEulerSumLin_def, finiteEulerSumLin_def, map_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma fes_pos_one_pos_one_local : finiteEulerSum [.pos 1, .pos 1] = 0 := by
  have hst := finiteEulerSum_mul_eq_sum_signedStuffle [.pos 1] [.pos 1]
  have hst_list : signedStuffle [.pos 1] [.pos 1] =
      [[.pos 1, .pos 1], [.pos 1, .pos 1], [.pos 2]] := by
    simp only [signedStuffle_def]; decide
  rw [hst_list] at hst
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    finiteEulerSum_singleton_pos, zero_mul] at hst
  rw [← two_smul ℚ] at hst
  exact smul_right_injective (M := KanekoZagierRing) (by norm_num : (2 : ℚ) ≠ 0)
    (hst.symm.trans (smul_zero _).symm)

private lemma fes_neg_one_neg_one_local :
    finiteEulerSum [.neg 1, .neg 1] = (2 : ℚ) • fermatQuotientTwo ^ 2 := by
  have hst := finiteEulerSum_mul_eq_sum_signedStuffle [.neg 1] [.neg 1]
  have hst_list : signedStuffle [.neg 1] [.neg 1] =
      [[.neg 1, .neg 1], [.neg 1, .neg 1], [.pos 2]] := by
    simp only [signedStuffle_def]; decide
  rw [hst_list] at hst
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    finiteEulerSum_singleton_neg_one, finiteEulerSum_singleton_pos] at hst
  rw [← two_smul ℚ, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq] at hst
  refine smul_right_injective (M := KanekoZagierRing) (by norm_num : (2 : ℚ) ≠ 0) ?_
  dsimp only; rw [← hst, smul_smul]; congr 1
  · norm_num
  · exact (sq fermatQuotientTwo).symm

private lemma fes_pos_one_neg_one_local :
    finiteEulerSum [.pos 1, .neg 1] = -fermatQuotientTwo ^ 2 := by
  have hu : IsUnsignedWord (FreeMonoid.of .pos) :=
    ⟨Or.inr ⟨by simp, by simp⟩, by simp⟩
  have hv : IsAdmissibleTailWord (FreeMonoid.of .neg) := Or.inr ⟨by simp, by simp⟩
  have h1 := finiteEulerSum_shuffle_eq_tauRev hu hv
  have htau : tauRev (MonoidAlgebra.single (FreeMonoid.of .pos) 1) =
      MonoidAlgebra.single (FreeMonoid.of .pos) (-1) := by
    rw [tauRev_def]
    change (Finsupp.single (FreeMonoid.of Letter3.pos) (1 : ℚ)).sum _ = _
    rw [Finsupp.sum_single_index (by simp), one_smul, tauRevWord_def]
    have hsu : signedListOfWord (FreeMonoid.of Letter3.pos) = [.pos 1] := by
      rw [signedListOfWord_def]; decide
    rw [hsu]
    simp only [List.reverse_singleton, SignedIndex.weight_cons, SignedIndex.weight_nil,
      SignedIndex.pos_abs, PNat.val_ofNat]
    rfl
  have hsh_prod : wordShuffle3 (FreeMonoid.of .pos) (FreeMonoid.of .neg) =
      [FreeMonoid.of .pos * FreeMonoid.of .neg, FreeMonoid.of .neg * FreeMonoid.of .pos] := by
    simp [wordShuffle3_def, listShuffle3_def]
  have halg : algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .pos) 1)
      (MonoidAlgebra.single (FreeMonoid.of .neg) 1) =
      MonoidAlgebra.single (FreeMonoid.of .pos * FreeMonoid.of .neg) 1 +
        MonoidAlgebra.single (FreeMonoid.of .neg * FreeMonoid.of .pos) 1 := by
    rw [algShuffle3_def]
    change (Finsupp.single (FreeMonoid.of Letter3.pos) (1 : ℚ)).sum _ = _
    rw [Finsupp.sum_single_index (by simp)]
    change (Finsupp.single (FreeMonoid.of Letter3.neg) (1 : ℚ)).sum _ = _
    rw [Finsupp.sum_single_index (by simp), hsh_prod]
    simp
  have hf_single : ∀ (w : Word3) (c : ℚ),
      finiteEulerSumLin (MonoidAlgebra.single w c) = c • finiteEulerSumWord w := by
    intro w c
    rw [finiteEulerSumLin_def]
    change (Finsupp.single w c).sum (fun u r ↦ r • finiteEulerSumWord u) = _
    exact Finsupp.sum_single_index (zero_smul ℚ _)
  rw [halg, htau, MonoidAlgebra.single_mul_single, neg_one_mul, finiteEulerSumLin_add_local,
    hf_single, hf_single, hf_single] at h1
  have hw1 : finiteEulerSumWord (FreeMonoid.of .pos * FreeMonoid.of .neg) =
      finiteEulerSum [.pos 1, .neg 1] := by
    rw [finiteEulerSumWord_def, wordToSeries_def, signedListOfWord_def]
    congr 1
  have hw2 : finiteEulerSumWord (FreeMonoid.of .neg * FreeMonoid.of .pos) =
      finiteEulerSum [.neg 1, .neg 1] := by
    rw [finiteEulerSumWord_def, wordToSeries_def, signedListOfWord_def]
    congr 1
  rw [hw1, hw2, one_smul, neg_one_smul, fes_neg_one_neg_one_local, one_smul] at h1
  have h2 : (2 : ℚ) • finiteEulerSum [.pos 1, .neg 1] =
      (2 : ℚ) • (-fermatQuotientTwo ^ 2) := by
    calc (2 : ℚ) • finiteEulerSum [.pos 1, .neg 1]
        = finiteEulerSum [.pos 1, .neg 1] - (-finiteEulerSum [.pos 1, .neg 1]) := by module
      _ = finiteEulerSum [.pos 1, .neg 1] -
            (finiteEulerSum [.pos 1, .neg 1] + (2 : ℚ) • fermatQuotientTwo ^ 2) := by rw [← h1]
      _ = (2 : ℚ) • (-fermatQuotientTwo ^ 2) := by module
  exact smul_right_injective (M := KanekoZagierRing) (by norm_num : (2 : ℚ) ≠ 0) h2

private lemma fes_neg_one_pos_one_local :
    finiteEulerSum [.neg 1, .pos 1] = fermatQuotientTwo ^ 2 := by
  have hrev := finiteEulerSum_reverse [.pos 1, .neg 1]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    SignedIndex.weight_cons, SignedIndex.weight_nil, SignedIndex.pos_abs, SignedIndex.neg_abs,
    PNat.val_ofNat, signedNegCount_pos_cons, signedNegCount_neg_cons, signedNegCount_nil,
    fes_pos_one_neg_one_local] at hrev
  norm_num at hrev
  exact hrev

/-- Vanishing of unsigned weight-$2$ finite multiple $T$-values: $T_{\mathcal{A}}(2) = 0$. -/
theorem finiteAltMultipleT_singleton_pos_two :
    finiteAltMultipleT [.pos 2] = 0 := by
  have hpos : finiteAltMultipleT [.pos 2] = finiteMultipleT [2] :=
    finiteAltMultipleT_map_pos [2]
  rw [hpos]
  have hs := finiteMultipleT_singleton (s := 2)
  simp only [PNat.val_ofNat] at hs
  rw [hs, finiteEulerSum_singleton_neg_of_two_le (s := 2) le_rfl]
  have hb2 : bernoulliKanekoZagier (2 : ℕ+) = 0 := by
    simpa [PNat.val_ofNat] using bernoulliKanekoZagier_two_mul (k := 1) le_rfl
  rw [hb2, smul_zero, smul_zero]

/-- Vanishing of unsigned weight-$2$ depth-$2$ finite multiple $T$-values:
$T_{\mathcal{A}}(1, 1) = 0$. -/
theorem finiteAltMultipleT_pos_one_pos_one :
    finiteAltMultipleT [.pos 1, .pos 1] = 0 := by
  have hpos : finiteAltMultipleT [.pos 1, .pos 1] = finiteMultipleT [1, 1] :=
    finiteAltMultipleT_map_pos [1, 1]
  rw [hpos]
  have ht := finiteMultipleT_eq_sum_signs [1, 1]
  simp only [List.map_cons, List.map_nil, PNat.val_ofNat] at ht
  rw [ht]
  change (1 / 2 ^ 2 : ℚ) •
    (∑ σ : Fin 2 → Bool, tSignWeight σ • finiteEulerSum (signedListOfSigns [1, 1] σ)) = 0
  have hsum2 :
      (∑ σ : Fin 2 → Bool, tSignWeight σ • finiteEulerSum (signedListOfSigns [1, 1] σ)) =
      tSignWeight ![false, false] • finiteEulerSum (signedListOfSigns [1, 1] ![false, false]) +
        tSignWeight ![false, true] • finiteEulerSum (signedListOfSigns [1, 1] ![false, true]) +
        (tSignWeight ![true, false] • finiteEulerSum (signedListOfSigns [1, 1] ![true, false]) +
          tSignWeight ![true, true] • finiteEulerSum (signedListOfSigns [1, 1] ![true, true])) := by
    have heq : (∑ σ : Fin 2 → Bool,
          tSignWeight σ • finiteEulerSum (signedListOfSigns [1, 1] σ)) =
        ∑ p : Bool × Bool, tSignWeight ![p.1, p.2] •
          finiteEulerSum (signedListOfSigns [1, 1] ![p.1, p.2]) := by
      refine Fintype.sum_equiv
        ⟨fun σ ↦ (σ 0, σ 1), fun p ↦ ![p.1, p.2],
         fun σ ↦ by funext j; fin_cases j <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩ _ _ fun σ ↦ ?_
      have hσeq : σ = ![σ 0, σ 1] := by funext j; fin_cases j <;> rfl
      conv_lhs => rw [hσeq]
      rfl
    rw [heq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    dsimp only
    abel
  rw [hsum2]
  have hsb : ∀ b0 b1 : Bool,
      signedListOfSigns [1, 1] (![b0, b1] : Fin 2 → Bool) =
        [if b0 then .neg 1 else .pos 1, if b1 then .neg 1 else .pos 1] :=
    fun _ _ ↦ rfl
  simp only [tSignWeight_def, hsb, Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte,
    fes_pos_one_pos_one_local, fes_pos_one_neg_one_local, fes_neg_one_pos_one_local,
    fes_neg_one_neg_one_local]
  norm_num [smul_zero]
  module

/-- Weight-$2$ linear shuffle relation (`main.tex` line 1050):
$2 T_{\mathcal{A}}(1, \overline{1}) + T_{\mathcal{A}}(\overline{1}, \overline{1}) = 0$. -/
theorem two_mul_finiteAltMultipleT_one_neg_one_add_neg_one_neg_one :
    (2 : ℚ) • finiteAltMultipleT [.pos 1, .neg 1] + finiteAltMultipleT [.neg 1, .neg 1] = 0 := by
  let u : Word3 := FreeMonoid.of .pos
  let v : Word3 := FreeMonoid.of .neg
  have hu : IsUnsignedWord u := ⟨Or.inr ⟨by simp [u], by simp [u]⟩, by simp [u]⟩
  have hv : IsAdmissibleTailWord v := Or.inr ⟨by simp [v], by simp [v]⟩
  have heven : Even (wordDepth u + wordDepth v) := ⟨1, rfl⟩
  have hsh := finiteAltMultipleT_shuffle_eq_tauRev hu hv heven
  have hf_single : ∀ (w : Word3) (c : ℚ),
      finiteAltMultipleTLin (MonoidAlgebra.single w c) = c • finiteAltMultipleTWord w := by
    intro w c
    rw [finiteAltMultipleTLin_def]
    change (Finsupp.single w c).sum (fun x r ↦ r • finiteAltMultipleTWord x) = _
    exact Finsupp.sum_single_index (zero_smul ℚ _)
  have hf_add : ∀ x y : WordAlg3,
      finiteAltMultipleTLin (x + y) = finiteAltMultipleTLin x + finiteAltMultipleTLin y := by
    intro x y
    rw [finiteAltMultipleTLin_def, finiteAltMultipleTLin_def, finiteAltMultipleTLin_def, map_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
  have halg : algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) =
      MonoidAlgebra.single (u * v) 1 + MonoidAlgebra.single (v * u) 1 := by
    rw [algShuffle3_def]
    change (Finsupp.single u (1 : ℚ)).sum _ = _
    rw [Finsupp.sum_single_index (by simp)]
    change (Finsupp.single v (1 : ℚ)).sum _ = _
    rw [Finsupp.sum_single_index (by simp)]
    have hws : wordShuffle3 u v = [u * v, v * u] := by
      simp [u, v, wordShuffle3_def, listShuffle3_def]
    rw [hws]
    simp
  have hlhs :
      finiteAltMultipleTLin (algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) =
      finiteAltMultipleT [.pos 1, .neg 1] + finiteAltMultipleT [.neg 1, .neg 1] := by
    rw [halg, hf_add, hf_single, hf_single, one_smul, one_smul]
    congr 1
  have hrhs :
      finiteAltMultipleTLin (tauRev (MonoidAlgebra.single u 1) * MonoidAlgebra.single v 1) =
      (-1 : ℚ) • finiteAltMultipleT [.pos 1, .neg 1] := by
    have htau : tauRev (MonoidAlgebra.single u 1) = MonoidAlgebra.single u (-1) := by
      rw [tauRev_def]
      change (Finsupp.single u (1 : ℚ)).sum _ = _
      rw [Finsupp.sum_single_index (by simp), one_smul, tauRevWord_def]
      have hsu : signedListOfWord u = [.pos 1] := by
        rw [signedListOfWord_def]; decide
      rw [hsu]
      simp only [List.reverse_singleton, SignedIndex.weight_cons, SignedIndex.weight_nil,
        SignedIndex.pos_abs, PNat.val_ofNat]
      rfl
    rw [htau, MonoidAlgebra.single_mul_single, neg_one_mul, hf_single]
    congr 1
  rw [hlhs, hrhs] at hsh
  have hcomb : (2 : ℚ) • finiteAltMultipleT [.pos 1, .neg 1] +
      finiteAltMultipleT [.neg 1, .neg 1] =
      (finiteAltMultipleT [.pos 1, .neg 1] + finiteAltMultipleT [.neg 1, .neg 1]) -
        (-1 : ℚ) • finiteAltMultipleT [.pos 1, .neg 1] := by module
  rw [hcomb, hsh, sub_self]

/-- Even-depth reversal relation in weight $2$ (`main.tex` line 1058):
$T_{\mathcal{A}}(\overline{1}, 1) = -(-1)^{p'} T_{\mathcal{A}}(1, \overline{1})$. -/
theorem finiteAltMultipleT_neg_one_one_eq :
    finiteAltMultipleT [.neg 1, .pos 1] =
      -negOneHalfPrime * finiteAltMultipleT [.pos 1, .neg 1] := by
  have hrev := finiteAltMultipleT_reverse_of_even (s := [.pos 1, .neg 1]) ⟨1, rfl⟩
  have hrev_list : ([SignedIndex.pos 1, SignedIndex.neg 1]).reverse = [.neg 1, .pos 1] := rfl
  have hneg : signedNegCount [.pos 1, .neg 1] = 1 := rfl
  have hlen : ([SignedIndex.pos 1, SignedIndex.neg 1]).length / 2 = 1 := rfl
  have hwt : SignedIndex.weight [.pos 1, .neg 1] = 2 := rfl
  rw [hrev_list, hneg, hlen, hwt] at hrev
  norm_num at hrev
  simpa [neg_mul] using hrev

end FAMTVWeightTwoRelations

end Papers.arxiv_2403_18075
