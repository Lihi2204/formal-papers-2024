module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.LenstraLatticeInv
public import CslibFrontier.Algorithms.LatticeReduction.LLL
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness of Gram-Matrix LLL Reduction

Proves `gramLLL_spec`: `gramLLL` terminates within `lllSteps p G0` rounds without triggering the
entry-magnitude guard `2 ^ lllBoundExp`, producing a unimodular `3/4`-reduced basis `U` with
bounded Gram–Schmidt lengths and bounded integer entries.
-/

public section

namespace Papers.arxiv_2410_14272

open Matrix Cslib Cslib.LinearAlgebra InnerProductSpace
open Cslib.Algorithms.LatticeReduction Mathlib.Tactic.Matrix

/-! ### Euclidean Gram–Schmidt orthogonality and swap-norm monotonicity -/

theorem norm_sq_sum_orthogonal {p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin p)}
    (s : Finset (Fin p)) (c : Fin p → ℝ) :
    ‖∑ l ∈ s, c l • gramSchmidt ℝ b l‖ ^ 2 =
      ∑ l ∈ s, (c l) ^ 2 * ‖gramSchmidt ℝ b l‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem l hl]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]; ring
  · intro m _ hml
    rw [inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℝ b hml.symm, mul_zero, mul_zero]

private theorem norm_sq_eq_sum_gramSchmidtCoeff {p : ℕ} (b : Fin p → EuclideanSpace ℝ (Fin p))
    (i : Fin p) :
    ‖b i‖ ^ 2 = ‖gramSchmidt ℝ b i‖ ^ 2 +
      ∑ l ∈ Finset.Iio i, (gramSchmidtCoeff ℝ b i l) ^ 2 * ‖gramSchmidt ℝ b l‖ ^ 2 := by
  have hdec := gramSchmidt_add_sum_coeff (𝕜 := ℝ) b i
  have horth : inner ℝ (gramSchmidt ℝ b i)
      (∑ l ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i l • gramSchmidt ℝ b l) = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hl).ne', mul_zero]
  have horth2 : inner ℝ (∑ l ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i l • gramSchmidt ℝ b l)
      (gramSchmidt ℝ b i) = 0 := by rw [real_inner_comm]; exact horth
  rw [hdec, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    horth, horth2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_sq_sum_orthogonal]
  ring

private theorem gramSchmidt_norm_sq_swap_le {p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin p)}
    {i j : Fin p} (hij : j.val = i.val + 1) (hnot : ¬ ExchangeCondAt (3 / 4) b i j)
    {B : ℝ} (hB : ∀ l : Fin p, ‖gramSchmidt ℝ b l‖ ^ 2 ≤ B) (l : Fin p) :
    ‖gramSchmidt ℝ (b ∘ Equiv.swap i j) l‖ ^ 2 ≤ B := by
  set b' := b ∘ Equiv.swap i j
  have hlt_ij : i < j := Fin.lt_def.mpr (by omega)
  by_cases hli : l < i
  · rw [gramSchmidt_swap_of_lt hij hli]; exact hB l
  by_cases hleqi : l = i
  · subst hleqi
    have hswap : IsSwapStep (3 / 4) b b' := ⟨l, j, hij, hnot, rfl⟩
    obtain ⟨i', j', _, _, hlt⟩ := hswap.exists_norm_sq_lt
    have hnorm : ‖gramSchmidt ℝ b' l‖ ^ 2 < (3 / 4 : ℝ) * ‖gramSchmidt ℝ b l‖ ^ 2 := by
      rw [gramSchmidt_swap_self b hij]; exact lt_of_not_ge hnot
    have hBi := hB l
    nlinarith only [hnorm, hBi, sq_nonneg ‖gramSchmidt ℝ b l‖]
  by_cases hleqj : l = j
  · subst hleqj
    have hbj : b' l = b i := by simp [b']
    have himg : b '' Set.Iio i ⊆ b' '' Set.Iio l := by
      rintro _ ⟨m, hm, rfl⟩
      have hml : m < l := hm.trans hlt_ij
      refine ⟨m, hml, ?_⟩
      simp only [b', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hm.ne hml.ne]
    have hsub1 : gramSchmidt ℝ b i - b' l ∈ Submodule.span ℝ (b' '' Set.Iio l) := by
      rw [hbj]
      exact Submodule.span_mono himg (gramSchmidt_sub_mem_span_Iio ℝ b i)
    have hsub2 : gramSchmidt ℝ b' l - b' l ∈ Submodule.span ℝ (b' '' Set.Iio l) :=
      gramSchmidt_sub_mem_span_Iio ℝ b' l
    have hdiff : gramSchmidt ℝ b i - gramSchmidt ℝ b' l ∈ Submodule.span ℝ (b' '' Set.Iio l) := by
      have : gramSchmidt ℝ b i - gramSchmidt ℝ b' l =
          (gramSchmidt ℝ b i - b' l) - (gramSchmidt ℝ b' l - b' l) := by abel
      rw [this]; exact Submodule.sub_mem _ hsub1 hsub2
    have horth : inner ℝ (gramSchmidt ℝ b' l) (gramSchmidt ℝ b i - gramSchmidt ℝ b' l) = 0 :=
      (Submodule.mem_orthogonal' _ _).mp (gramSchmidt_mem_orthogonal_span_Iio ℝ b' l) _ hdiff
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (gramSchmidt ℝ b' l) (gramSchmidt ℝ b i - gramSchmidt ℝ b' l) horth
    rw [add_sub_cancel] at hpyth
    have hle : ‖gramSchmidt ℝ b' l‖ ^ 2 ≤ ‖gramSchmidt ℝ b i‖ ^ 2 := by
      have hsq : ‖gramSchmidt ℝ b i‖ ^ 2 =
          ‖gramSchmidt ℝ b' l‖ ^ 2 + ‖gramSchmidt ℝ b i - gramSchmidt ℝ b' l‖ ^ 2 := by
        simpa [sq] using hpyth
      nlinarith only [hsq, sq_nonneg ‖gramSchmidt ℝ b i - gramSchmidt ℝ b' l‖]
    exact hle.trans (hB i)
  · have hjl : j < l := by
      have : l.val ≠ i.val := fun h => hleqi (Fin.ext h)
      have : l.val ≠ j.val := fun h => hleqj (Fin.ext h)
      have : ¬ l.val < i.val := fun h => hli (Fin.lt_def.mpr h)
      exact Fin.lt_def.mpr (by omega)
    have hil : i < l := hlt_ij.trans hjl
    have hbl : b' l = b l := by
      simp [b', Equiv.swap_apply_of_ne_of_ne hil.ne' hjl.ne']
    have himg : b' '' Set.Iio l = b '' Set.Iio l := by
      ext x; constructor
      · rintro ⟨m, hm, rfl⟩
        refine ⟨Equiv.swap i j m, ?_, rfl⟩
        rw [Set.mem_Iio] at hm ⊢
        rw [Equiv.swap_apply_def]
        split_ifs
        · exact hjl
        · exact hil
        · exact hm
      · rintro ⟨m, hm, rfl⟩
        refine ⟨Equiv.swap i j m, ?_, by simp [b']⟩
        rw [Set.mem_Iio] at hm ⊢
        rw [Equiv.swap_apply_def]
        split_ifs
        · exact hjl
        · exact hil
        · exact hm
    have heq : gramSchmidt ℝ b' l = gramSchmidt ℝ b l := by
      symm
      refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
      · rw [hbl, himg]; exact gramSchmidt_sub_mem_span_Iio ℝ b l
      · rw [himg]; exact gramSchmidt_mem_orthogonal_span_Iio ℝ b l
    rw [heq]; exact hB l

theorem gramSchmidt_norm_sq_ge_inv_pow {p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin p)}
    (hli : LinearIndependent ℝ b) (hint : HasIntegralGram b)
    {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ l : Fin p, ‖gramSchmidt ℝ b l‖ ^ 2 ≤ B) (j : Fin p) :
    1 / B ^ p ≤ ‖gramSchmidt ℝ b j‖ ^ 2 := by
  have h1 : 1 ≤ gramPrefixDet b (j.val + 1) := one_le_gramPrefixDet hli hint j.isLt
  rw [gramPrefixDet_succ] at h1
  have hpre_le : gramPrefixDet b j.val ≤ B ^ p := by
    have hle1 : gramPrefixDet b j.val ≤ B ^ j.val := by
      have hcard : (Finset.univ.filter fun l : Fin p => (l : ℕ) < j.val).card = j.val := by
        rw [Fin.card_filter_val_lt, min_eq_right j.isLt.le]
      calc gramPrefixDet b j.val
          ≤ ∏ _l ∈ Finset.univ.filter (fun l : Fin p => (l : ℕ) < j.val), B :=
            Finset.prod_le_prod₀ (fun l _ => sq_nonneg _) fun l _ => hB l
        _ = B ^ j.val := by rw [Finset.prod_const, hcard]
    exact hle1.trans (pow_le_pow_right₀ hB1 j.isLt.le)
  have hBp_pos : 0 < B ^ p := pow_pos (by linarith) p
  rw [div_le_iff₀ hBp_pos]
  nlinarith only [h1, hpre_le, sq_nonneg ‖gramSchmidt ℝ b j‖]

private theorem abs_gramSchmidtCoeff_le_of_norm_sq {p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin p)}
    (hli : LinearIndependent ℝ b) (hint : HasIntegralGram b)
    {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ l : Fin p, ‖gramSchmidt ℝ b l‖ ^ 2 ≤ B)
    {M : ℝ} (hM : 0 ≤ M) {i j : Fin p} (hi : ‖b i‖ ^ 2 ≤ M ^ 2) :
    |gramSchmidtCoeff ℝ b i j| ≤ M * B ^ p := by
  have hgj_ne : gramSchmidt ℝ b j ≠ 0 := gramSchmidt_ne_zero j hli
  have hgj_pos : 0 < ‖gramSchmidt ℝ b j‖ := norm_pos_iff.mpr hgj_ne
  have hgj_sq_pos : 0 < ‖gramSchmidt ℝ b j‖ ^ 2 := sq_pos_of_pos hgj_pos
  have hcs := abs_real_inner_le_norm (gramSchmidt ℝ b j) (b i)
  have hbi : ‖b i‖ ≤ M := by
    have h1 := sq_le_sq.mp hi
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM] at h1
  have hge := gramSchmidt_norm_sq_ge_inv_pow hli hint hB1 hB j
  have hinv_le : (‖gramSchmidt ℝ b j‖)⁻¹ ≤ B ^ p := by
    have hBp_pos : 0 < B ^ p := pow_pos (by linarith) p
    have h1 : 1 ≤ B ^ p * ‖gramSchmidt ℝ b j‖ ^ 2 := by
      rw [div_le_iff₀ hBp_pos, mul_comm] at hge; exact hge
    have h2 : 1 ≤ B ^ p * ‖gramSchmidt ℝ b j‖ := by
      have hB2 : 1 ≤ B ^ p := one_le_pow₀ hB1
      have hsq : 1 ≤ (B ^ p * ‖gramSchmidt ℝ b j‖) ^ 2 := by
        calc (1 : ℝ) ≤ B ^ p * ‖gramSchmidt ℝ b j‖ ^ 2 := h1
          _ ≤ B ^ p * (B ^ p * ‖gramSchmidt ℝ b j‖ ^ 2) :=
              le_mul_of_one_le_left (by positivity) hB2
          _ = (B ^ p * ‖gramSchmidt ℝ b j‖) ^ 2 := by ring
      nlinarith only [hsq, mul_nonneg (by positivity : (0 : ℝ) ≤ B ^ p) hgj_pos.le]
    rw [inv_le_comm₀ hgj_pos hBp_pos]
    rwa [← div_le_iff₀' hBp_pos, one_div] at h2
  rw [gramSchmidtCoeff, abs_div]
  simp only [RCLike.ofReal_real_eq_id, id_eq, abs_of_pos hgj_sq_pos]
  calc |inner ℝ (gramSchmidt ℝ b j) (b i)| / ‖gramSchmidt ℝ b j‖ ^ 2
      ≤ (‖gramSchmidt ℝ b j‖ * ‖b i‖) / ‖gramSchmidt ℝ b j‖ ^ 2 :=
        div_le_div_of_nonneg_right hcs hgj_sq_pos.le
    _ = ‖b i‖ * (‖gramSchmidt ℝ b j‖)⁻¹ := by
        field_simp [hgj_pos.ne']
    _ ≤ M * B ^ p := mul_le_mul hbi hinv_le (inv_nonneg.mpr hgj_pos.le) hM

private theorem tableEntriesBounded_of_norm_sq {p : ℕ} {Qint G0 U : List (List ℤ)}
    {SG : Matrix (Fin p) (Fin p) ℝ}
    (hST : SGᵀ = SG) (hSS : SG * SG = (toIntMat p G0).map (Int.cast : ℤ → ℝ))
    (hcoord : ∀ u : Fin p → ℝ, ∀ c : Fin p,
      (u c) ^ 2 ≤ (diagAbsSum p Qint : ℝ) * (u ⬝ᵥ (((toIntMat p G0).map (Int.cast : ℤ → ℝ)) *ᵥ u)))
    (hsh : IsTableShape p p U) {M : ℕ}
    (hU_norm : ∀ i : Fin p, (diagAbsSum p Qint : ℝ) * ‖basisVec SG U i‖ ^ 2 ≤ (M : ℝ) ^ 2) :
    tableEntriesBounded M U = true := by
  rw [tableEntriesBounded_eq]
  rw [List.all_eq_true]; intro row hrow; rw [List.all_eq_true]; intro z hz
  rw [decide_eq_true_eq]
  obtain ⟨i, j, hi, hj, rfl⟩ := exists_rowEntry_eq_of_mem hrow hz
  rw [hsh.1] at hi; rw [hsh.2 row hrow] at hj
  let u : Fin p → ℝ := fun c => (rowEntry U i c.val : ℝ)
  have hc := hcoord u ⟨j, hj⟩
  have hnorm : u ⬝ᵥ (((toIntMat p G0).map (Int.cast : ℤ → ℝ)) *ᵥ u) =
      ‖basisVec SG U ⟨i, hi⟩‖ ^ 2 := by
    rw [basisVec_apply, norm_sq_embedG hST hSS]
  rw [hnorm] at hc
  have hsq : ((rowEntry U i j).natAbs : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have hcast : ((rowEntry U i j).natAbs : ℝ) ^ 2 = (u ⟨j, hj⟩) ^ 2 := by
      dsimp only [u]
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
    rw [hcast]
    exact hc.trans (hU_norm ⟨i, hi⟩)
  have hle : ((rowEntry U i j).natAbs : ℝ) ≤ (M : ℝ) := by
    have := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at this
  exact_mod_cast hle

theorem nat_le_two_pow_size (n : ℕ) : n ≤ 2 ^ n.size :=
  (Nat.lt_size_self n).le

theorem diagAbsSum_ge_one (p : ℕ) (M : List (List ℤ)) : 1 ≤ diagAbsSum p M := by
  rw [diagAbsSum_eq]; omega

/-! ### Correctness of `reduceRowG0` and `gramLLL` -/

private theorem reduceRowG0_spec {p : ℕ} (hp : 2 ≤ p) {Qint G0 : List (List ℤ)}
    {SG : Matrix (Fin p) (Fin p) ℝ}
    (hG0_pd : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).PosDef)
    (hST : SGᵀ = SG) (hSS : SG * SG = (toIntMat p G0).map (Int.cast : ℤ → ℝ))
    (hcoord : ∀ u : Fin p → ℝ, ∀ c : Fin p,
      (u c) ^ 2 ≤ (diagAbsSum p Qint : ℝ) * (u ⬝ᵥ (((toIntMat p G0).map (Int.cast : ℤ → ℝ)) *ᵥ u)))
    {U : List (List ℤ)} (hU : IsUnimodular p U) {k : ℕ} (hk0 : 0 < k) (hkp : k < p)
    (hsize : ∀ i j : Fin p, i.val < k → j < i → |gramSchmidtCoeff ℝ (basisVec SG U) i j| ≤ 1 / 2)
    (hgs_bd : ∀ i : Fin p, ‖gramSchmidt ℝ (basisVec SG U) i‖ ^ 2 ≤ (diagAbsSum p G0 : ℝ))
    (hrow_bd : ∀ i : Fin p, ‖basisVec SG U i‖ ^ 2 ≤ (p : ℝ) * (diagAbsSum p G0 : ℝ)) :
    let G := gramSchmidtG0 p G0 U
    let res := reduceRowG0 p G0 G (2 ^ lllBoundExp p Qint G0) k U
    res.1 = true ∧
    IsUnimodular p res.2 ∧
    gramSchmidt ℝ (basisVec SG res.2) = gramSchmidt ℝ (basisVec SG U) ∧
    potential (basisVec SG res.2) = potential (basisVec SG U) ∧
    (∀ i : Fin p, i ≠ ⟨k, hkp⟩ → basisVec SG res.2 i = basisVec SG U i) ∧
    (∀ l : Fin p, l.val < k → |gramSchmidtCoeff ℝ (basisVec SG res.2) ⟨k, hkp⟩ l| ≤ 1 / 2) ∧
    (∀ i : Fin p, ‖basisVec SG res.2 i‖ ^ 2 ≤ (p : ℝ) * (diagAbsSum p G0 : ℝ)) := by
  intro G res
  set B₀ : ℝ := (diagAbsSum p G0 : ℝ)
  have hB₀1 : 1 ≤ B₀ := by dsimp only [B₀]; exact_mod_cast diagAbsSum_ge_one p G0
  have hB₀_pos : 0 < B₀ := by linarith
  have hSG_det : SG.det ≠ 0 := by
    intro h0
    have hdet : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).det = 0 := by
      rw [← hSS, Matrix.det_mul, h0, mul_zero]
    exact hG0_pd.det_pos.ne' hdet
  set par : ReduceRowParams := {
    dim := p, gram := G0, gs := G, maxEntry := 2 ^ lllBoundExp p Qint G0, rowIdx := k
  }
  have hM0_bd : ∀ l : Fin p, l.val < k →
      |gramSchmidtCoeff ℝ (basisVec SG U) ⟨k, hkp⟩ l| ≤ (p : ℝ) * B₀ ^ (p + 1) := fun l _ => by
    have hli := linearIndependent_basisVec hSG_det hU
    have hint := hasIntegralGram_basisVec hST hSS U
    have hnorm : ‖basisVec SG U ⟨k, hkp⟩‖ ^ 2 ≤ ((p : ℝ) * B₀) ^ 2 := by
      have h1 := hrow_bd ⟨k, hkp⟩
      have h1le : (1 : ℝ) ≤ (p : ℝ) * B₀ := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
        nlinarith only [hp1, hB₀1]
      nlinarith only [h1, h1le]
    have hμ := abs_gramSchmidtCoeff_le_of_norm_sq hli hint hB₀1 hgs_bd (by positivity) hnorm
      (i := ⟨k, hkp⟩) (j := l)
    simpa [pow_succ', mul_assoc] using hμ
  have hstep_inv : ∀ m ≤ k,
      let st := (reduceRowG0Step par)^[m] { rem := k, ok := true, basis := U }
      st.ok = true ∧ st.rem = k - m ∧
      IsUnimodular p st.basis ∧
      gramSchmidt ℝ (basisVec SG st.basis) = gramSchmidt ℝ (basisVec SG U) ∧
      potential (basisVec SG st.basis) = potential (basisVec SG U) ∧
      (∀ i : Fin p, i ≠ ⟨k, hkp⟩ → basisVec SG st.basis i = basisVec SG U i) ∧
      (∀ l : Fin p, k - m ≤ l.val → l.val < k →
        |gramSchmidtCoeff ℝ (basisVec SG st.basis) ⟨k, hkp⟩ l| ≤ 1 / 2) ∧
      (∀ l : Fin p, l.val < k - m →
        |gramSchmidtCoeff ℝ (basisVec SG st.basis) ⟨k, hkp⟩ l| + 1 ≤
          2 ^ m * ((p : ℝ) * B₀ ^ (p + 1) + 1)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, Nat.sub_zero, pow_zero, one_mul]
      refine ⟨trivial, trivial, hU, trivial, trivial, fun _ _ => trivial,
        fun l hge hlt => by omega, fun l hl => ?_⟩
      linarith only [hM0_bd l hl]
    | succ m ih =>
      obtain ⟨hok, hrem, hU', hgs', hpot', hne', hred', hgrow'⟩ := ih (Nat.le_of_succ_le hm)
      rw [Function.iterate_succ_apply']
      set st := (reduceRowG0Step par)^[m] { rem := k, ok := true, basis := U }
      have hrem_pos : 0 < st.rem := by omega
      set j : Fin p := ⟨st.rem - 1, by omega⟩
      have hjk : j < ⟨k, hkp⟩ := Fin.lt_def.mpr (by dsimp only [j]; omega)
      have hli' := linearIndependent_basisVec hSG_det hU'
      have hden_eq : (ratQuadFormInt p G0 (G.getD j.val []) (G.getD j.val []) : ℝ) =
          ‖gramSchmidt ℝ (basisVec SG st.basis) j‖ ^ 2 := by
        rw [hgs']; exact ratQuadFormInt_gramSchmidtG0_self hG0_pd hST hSS hU j
      have hden_ne : ratQuadFormInt p G0 (G.getD j.val []) (G.getD j.val []) ≠ 0 := by
        intro h0
        have hR : ‖gramSchmidt ℝ (basisVec SG st.basis) j‖ ^ 2 = 0 := by
          rw [← hden_eq, h0, Rat.cast_zero]
        exact (pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero j hli')) 2).ne' hR
      let uiQ : List ℚ := (List.range p).map fun c => (rowEntry st.basis k c : ℚ)
      have hui_eq : embedG SG (fun c => (uiQ.getD c.val 0 : ℝ)) =
          basisVec SG st.basis ⟨k, hkp⟩ := by
        congr 1; funext c
        simp only [uiQ, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range c.isLt, Option.map_some, Option.getD_some, Rat.cast_intCast]
      have hnum_eq : (ratQuadFormInt p G0 uiQ (G.getD j.val []) : ℝ) =
          inner ℝ (gramSchmidt ℝ (basisVec SG st.basis) j) (basisVec SG st.basis ⟨k, hkp⟩) := by
        rw [ratQuadFormInt_gramSchmidtG0_eq hG0_pd hST hSS hU uiQ j, hui_eq, ← hgs',
          real_inner_comm]
      set qμ : ℚ := ratQuadFormInt p G0 uiQ (G.getD j.val []) /
        ratQuadFormInt p G0 (G.getD j.val []) (G.getD j.val [])
      have hqμ_eq : (qμ : ℝ) = gramSchmidtCoeff ℝ (basisVec SG st.basis) ⟨k, hkp⟩ j := by
        rw [Rat.cast_div, hnum_eq, hden_eq, gramSchmidtCoeff]; simp
      set r : ℤ := ratRound qμ
      set Unew := subIntRow p st.basis k j.val r
      have hb_new : basisVec SG Unew =
          Function.update (basisVec SG st.basis) ⟨k, hkp⟩
            (basisVec SG st.basis ⟨k, hkp⟩ - r • basisVec SG st.basis j) :=
        basisVec_subIntRow SG st.basis ⟨k, hkp⟩ j r
      have hsz : IsSizeStep (basisVec SG st.basis) (basisVec SG Unew) :=
        ⟨⟨k, hkp⟩, j, hjk, r, hb_new⟩
      have hUnew : IsUnimodular p Unew := isUnimodular_subIntRow hU' hjk.ne r
      have hgs_new : gramSchmidt ℝ (basisVec SG Unew) = gramSchmidt ℝ (basisVec SG U) :=
        hsz.gramSchmidt_eq.trans hgs'
      have hpot_new : potential (basisVec SG Unew) = potential (basisVec SG U) :=
        hsz.potential_eq.trans hpot'
      have hne_new : ∀ i : Fin p, i ≠ ⟨k, hkp⟩ → basisVec SG Unew i = basisVec SG U i := by
        intro i hi
        rw [hb_new, Function.update_of_ne hi, hne' i hi]
      have hcoeff_new : ∀ l : Fin p,
          gramSchmidtCoeff ℝ (basisVec SG Unew) ⟨k, hkp⟩ l =
            gramSchmidtCoeff ℝ (basisVec SG st.basis) ⟨k, hkp⟩ l -
              (r : ℝ) * gramSchmidtCoeff ℝ (basisVec SG st.basis) j l := fun l => by
        rw [hb_new, gramSchmidtCoeff_update_sub_smul _ hjk]
      have hred_new : ∀ l : Fin p, k - (m + 1) ≤ l.val → l.val < k →
          |gramSchmidtCoeff ℝ (basisVec SG Unew) ⟨k, hkp⟩ l| ≤ 1 / 2 := by
        intro l hge hlt
        rw [hcoeff_new l]
        rcases Nat.eq_or_lt_of_le hge with hEq | hGt
        · have hlj : l = j := Fin.ext (by dsimp only [j]; omega)
          subst hlj
          rw [gramSchmidtCoeff_self ℝ (gramSchmidt_ne_zero j hli'), mul_one, ← hqμ_eq]
          exact abs_sub_ratRound_le qμ
        · have hjl : j < l := Fin.lt_def.mpr (by dsimp only [j]; omega)
          rw [gramSchmidtCoeff_eq_zero_of_lt ℝ _ hjl, mul_zero, sub_zero]
          exact hred' l (by omega) hlt
      have hgrow_new : ∀ l : Fin p, l.val < k - (m + 1) →
          |gramSchmidtCoeff ℝ (basisVec SG Unew) ⟨k, hkp⟩ l| + 1 ≤
            2 ^ (m + 1) * ((p : ℝ) * B₀ ^ (p + 1) + 1) := by
        intro l hl
        have hlj : l < j := Fin.lt_def.mpr (by dsimp only [j]; omega)
        have hμjl : |gramSchmidtCoeff ℝ (basisVec SG st.basis) j l| ≤ 1 / 2 := by
          have hcoeff_eq : gramSchmidtCoeff ℝ (basisVec SG st.basis) j l =
              gramSchmidtCoeff ℝ (basisVec SG U) j l := by
            rw [gramSchmidtCoeff, gramSchmidtCoeff, hgs', hne' j hjk.ne]
          rw [hcoeff_eq]
          exact hsize j l (by dsimp only [j]; omega) hlj
        have hr_abs : |(r : ℝ)| ≤
            |gramSchmidtCoeff ℝ (basisVec SG st.basis) ⟨k, hkp⟩ j| + 1 / 2 := by
          have hrr := abs_sub_ratRound_le qμ
          rw [hqμ_eq] at hrr
          linarith [abs_sub_abs_le_abs_sub (r : ℝ)
              (gramSchmidtCoeff ℝ (basisVec SG st.basis) ⟨k, hkp⟩ j),
            abs_sub_comm (gramSchmidtCoeff ℝ (basisVec SG st.basis) ⟨k, hkp⟩ j) (r : ℝ)]
        have hj_bd := hgrow' j (by dsimp only [j]; omega)
        have hl_bd := hgrow' l (by omega)
        have htri : |gramSchmidtCoeff ℝ (basisVec SG Unew) ⟨k, hkp⟩ l| ≤
            |gramSchmidtCoeff ℝ (basisVec SG st.basis) ⟨k, hkp⟩ l| +
              |(r : ℝ)| * |gramSchmidtCoeff ℝ (basisVec SG st.basis) j l| := by
          rw [hcoeff_new l]
          calc _ ≤ |gramSchmidtCoeff ℝ (basisVec SG st.basis) ⟨k, hkp⟩ l| +
                |(r : ℝ) * gramSchmidtCoeff ℝ (basisVec SG st.basis) j l| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have hprod : |(r : ℝ)| * |gramSchmidtCoeff ℝ (basisVec SG st.basis) j l| ≤
            (|gramSchmidtCoeff ℝ (basisVec SG st.basis) ⟨k, hkp⟩ j| + 1 / 2) * (1 / 2) :=
          mul_le_mul hr_abs hμjl (abs_nonneg _) (by positivity)
        have hpow_succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ m * ((p : ℝ) * B₀ ^ (p + 1) + 1) := by positivity
        rw [hpow_succ]
        nlinarith only [htri, hprod, hj_bd, hl_bd, hnn]
      -- Verify the entry-magnitude guard `tableEntriesBounded (2 ^ lllBoundExp) Unew = true`
      have hbd_new : tableEntriesBounded par.maxEntry Unew = true := by
        refine tableEntriesBounded_of_norm_sq hST hSS hcoord hUnew.1 fun i => ?_
        have hnorm_i : ‖basisVec SG Unew i‖ ^ 2 ≤
            (2 : ℝ) ^ (5 * p + 6) * B₀ ^ (2 * p + 3) := by
          by_cases hik : i = ⟨k, hkp⟩
          · subst hik
            rw [norm_sq_eq_sum_gramSchmidtCoeff]
            set C : ℝ := 2 ^ (m + 1) * ((p : ℝ) * B₀ ^ (p + 1) + 1)
            have hC_nn : 0 ≤ C := by positivity
            have hμ_all : ∀ l ∈ Finset.Iio (⟨k, hkp⟩ : Fin p),
                |gramSchmidtCoeff ℝ (basisVec SG Unew) ⟨k, hkp⟩ l| ≤ C := fun l hl => by
              have hlk : l.val < k := Fin.lt_def.mp (Finset.mem_Iio.mp hl)
              by_cases hge : k - (m + 1) ≤ l.val
              · have h1 := hred_new l hge hlk
                have h2 : (1 : ℝ) ≤ C := by
                  dsimp only [C]
                  have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
                  nlinarith only [h1p, show (0 : ℝ) ≤ (p : ℝ) * B₀ ^ (p + 1) by positivity]
                linarith only [h1, h2]
              · linarith only [hgrow_new l (by omega)]
            have hsum_le : ∑ l ∈ Finset.Iio (⟨k, hkp⟩ : Fin p),
                (gramSchmidtCoeff ℝ (basisVec SG Unew) ⟨k, hkp⟩ l) ^ 2 *
                  ‖gramSchmidt ℝ (basisVec SG Unew) l‖ ^ 2 ≤
                (p : ℝ) * (C ^ 2 * B₀) := by
              calc _ ≤ ∑ _l ∈ Finset.Iio (⟨k, hkp⟩ : Fin p), C ^ 2 * B₀ := by
                    refine Finset.sum_le_sum fun l hl => ?_
                    refine mul_le_mul ?_ (hgs_new ▸ hgs_bd l) (sq_nonneg _) (sq_nonneg C)
                    rw [← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hμ_all l hl) 2
                _ = ((Finset.Iio (⟨k, hkp⟩ : Fin p)).card : ℝ) * (C ^ 2 * B₀) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (p : ℝ) * (C ^ 2 * B₀) := by
                    have hcard : (Finset.Iio (⟨k, hkp⟩ : Fin p)).card ≤ p :=
                      (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            have hC_le : C ≤ (2 : ℝ) ^ (2 * p + 2) * B₀ ^ (p + 1) := by
              have h2m : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ p :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hp2p : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
              have h1B : (1 : ℝ) ≤ B₀ ^ (p + 1) := one_le_pow₀ hB₀1
              have h12p : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
              have hinner : (p : ℝ) * B₀ ^ (p + 1) + 1 ≤ (2 : ℝ) ^ (p + 1) * B₀ ^ (p + 1) := by
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p * B₀ ^ (p + 1) := by nlinarith only [h1B, h12p]
                have h2 : (p : ℝ) * B₀ ^ (p + 1) ≤ (2 : ℝ) ^ p * B₀ ^ (p + 1) := by gcongr
                calc (p : ℝ) * B₀ ^ (p + 1) + 1
                    ≤ (2 : ℝ) ^ p * B₀ ^ (p + 1) + (2 : ℝ) ^ p * B₀ ^ (p + 1) := by
                      linarith only [h1, h2]
                  _ = (2 : ℝ) ^ (p + 1) * B₀ ^ (p + 1) := by rw [pow_succ]; ring
              calc C = (2 : ℝ) ^ (m + 1) * ((p : ℝ) * B₀ ^ (p + 1) + 1) := rfl
                _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ (p + 1) * B₀ ^ (p + 1)) :=
                    mul_le_mul h2m hinner (by positivity) (by positivity)
                _ = (2 : ℝ) ^ (2 * p + 1) * B₀ ^ (p + 1) := by
                    rw [← mul_assoc, ← pow_add]; congr 2; omega
                _ ≤ (2 : ℝ) ^ (2 * p + 2) * B₀ ^ (p + 1) :=
                    mul_le_mul_of_nonneg_right
                      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            have hp2p : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
            have hB1 : B₀ ≤ B₀ ^ (2 * p + 3) := by
              simpa only [pow_one] using pow_le_pow_right₀ hB₀1 (show 1 ≤ 2 * p + 3 by omega)
            have hC2 : C ^ 2 ≤ (2 : ℝ) ^ (4 * p + 4) * B₀ ^ (2 * p + 2) := by
              calc C ^ 2 ≤ ((2 : ℝ) ^ (2 * p + 2) * B₀ ^ (p + 1)) ^ 2 :=
                    pow_le_pow_left₀ hC_nn hC_le 2
                _ = (2 : ℝ) ^ (4 * p + 4) * B₀ ^ (2 * p + 2) := by
                    rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2 <;> omega
            calc ‖gramSchmidt ℝ (basisVec SG Unew) ⟨k, hkp⟩‖ ^ 2 +
                  ∑ l ∈ Finset.Iio (⟨k, hkp⟩ : Fin p),
                    (gramSchmidtCoeff ℝ (basisVec SG Unew) ⟨k, hkp⟩ l) ^ 2 *
                      ‖gramSchmidt ℝ (basisVec SG Unew) l‖ ^ 2
                ≤ B₀ + (p : ℝ) * (C ^ 2 * B₀) := add_le_add (hgs_new ▸ hgs_bd ⟨k, hkp⟩) hsum_le
              _ ≤ B₀ ^ (2 * p + 3) +
                    (2 : ℝ) ^ p * (((2 : ℝ) ^ (4 * p + 4) * B₀ ^ (2 * p + 2)) * B₀) := by
                  gcongr
              _ = (1 + (2 : ℝ) ^ (5 * p + 4)) * B₀ ^ (2 * p + 3) := by
                  have hadd : B₀ ^ (2 * p + 2) * B₀ = B₀ ^ (2 * p + 3) :=
                    (pow_succ B₀ (2 * p + 2)).symm
                  have hpow : (2 : ℝ) ^ p * (2 : ℝ) ^ (4 * p + 4) = (2 : ℝ) ^ (5 * p + 4) := by
                    rw [← pow_add]; congr 1; omega
                  rw [show (2 : ℝ) ^ p * ((2 : ℝ) ^ (4 * p + 4) * B₀ ^ (2 * p + 2) * B₀) =
                    ((2 : ℝ) ^ p * (2 : ℝ) ^ (4 * p + 4)) * (B₀ ^ (2 * p + 2) * B₀) by ring,
                    hpow, hadd]
                  ring
              _ ≤ (2 : ℝ) ^ (5 * p + 6) * B₀ ^ (2 * p + 3) := by
                  have h12 : (1 : ℝ) + (2 : ℝ) ^ (5 * p + 4) ≤ (2 : ℝ) ^ (5 * p + 6) := by
                    have hle : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * p + 4) := one_le_pow₀ (by norm_num)
                    have h6 : (2 : ℝ) ^ (5 * p + 6) = 4 * (2 : ℝ) ^ (5 * p + 4) := by
                      rw [show 5 * p + 6 = (5 * p + 4) + 2 by omega, pow_add]; ring
                    linarith only [hle, h6]
                  gcongr
          · rw [hne_new i hik]
            have hp2p : (p : ℝ) ≤ (2 : ℝ) ^ (5 * p + 6) := by
              exact_mod_cast Nat.lt_two_pow_self.le.trans
                (Nat.pow_le_pow_right (by omega) (by omega))
            have hB1 : B₀ ≤ B₀ ^ (2 * p + 3) := by
              simpa only [pow_one] using pow_le_pow_right₀ hB₀1 (show 1 ≤ 2 * p + 3 by omega)
            calc ‖basisVec SG U i‖ ^ 2 ≤ (p : ℝ) * B₀ := hrow_bd i
              _ ≤ (2 : ℝ) ^ (5 * p + 6) * B₀ ^ (2 * p + 3) := by gcongr
        have hdQ_le : (diagAbsSum p Qint : ℝ) ≤ (2 : ℝ) ^ (diagAbsSum p Qint).size := by
          exact_mod_cast nat_le_two_pow_size (diagAbsSum p Qint)
        have hdG_le : B₀ ≤ (2 : ℝ) ^ (diagAbsSum p G0).size := by
          dsimp only [B₀]; exact_mod_cast nat_le_two_pow_size (diagAbsSum p G0)
        calc (diagAbsSum p Qint : ℝ) * ‖basisVec SG Unew i‖ ^ 2
            ≤ (2 : ℝ) ^ (diagAbsSum p Qint).size *
                ((2 : ℝ) ^ (5 * p + 6) * ((2 : ℝ) ^ (diagAbsSum p G0).size) ^ (2 * p + 3)) := by
              have h1 := mul_le_mul_of_nonneg_left hnorm_i (Nat.cast_nonneg (diagAbsSum p Qint))
              have h2 : B₀ ^ (2 * p + 3) ≤ ((2 : ℝ) ^ (diagAbsSum p G0).size) ^ (2 * p + 3) :=
                pow_le_pow_left₀ hB₀_pos.le hdG_le _
              exact h1.trans (mul_le_mul hdQ_le (mul_le_mul_of_nonneg_left h2 (by positivity))
                (by positivity) (by positivity))
          _ = (2 : ℝ) ^ ((diagAbsSum p Qint).size + (5 * p + 6) +
                (diagAbsSum p G0).size * (2 * p + 3)) := by
              rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (2 * lllBoundExp p Qint G0) := by
              apply pow_le_pow_right₀ (by norm_num)
              rw [lllBoundExp_eq]
              have h6p : (diagAbsSum p G0).size * (2 * p + 3) ≤ 6 * p * (diagAbsSum p G0).size := by
                have h23 : 2 * p + 3 ≤ 6 * p := by omega
                calc (diagAbsSum p G0).size * (2 * p + 3)
                    = (2 * p + 3) * (diagAbsSum p G0).size := Nat.mul_comm _ _
                  _ ≤ (6 * p) * (diagAbsSum p G0).size := Nat.mul_le_mul_right _ h23
              have h2mul : 2 * (3 * p * (diagAbsSum p G0).size) =
                  6 * p * (diagAbsSum p G0).size := by
                ring
              omega
          _ = (par.maxEntry : ℝ) ^ 2 := by
              dsimp only [par]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm 2]
      have hnext : reduceRowG0Step par st = { rem := j.val, ok := true, basis := Unew } := by
        rw [reduceRowG0Step_eq]
        have hstop : (!st.ok || decide (st.rem = 0)) = false := by
          simp [hok, show st.rem ≠ 0 by omega]
        simp only [hstop, Bool.false_eq_true, ↓reduceIte]
        change (if ratQuadFormInt p G0 (G.getD j.val []) (G.getD j.val []) = 0 then _
          else if tableEntriesBounded par.maxEntry Unew = true then
            ({ rem := j.val, ok := true, basis := Unew } : ReduceRowState) else _) = _
        simp only [hden_ne, hbd_new, ↓reduceIte]
      rw [hnext]
      exact ⟨rfl, by dsimp only [j]; omega, hUnew, hgs_new, hpot_new, hne_new, hred_new, hgrow_new⟩
  obtain ⟨hok, _, hU', hgs', hpot', hne', hred', _⟩ := hstep_inv k le_rfl
  refine ⟨hok, hU', hgs', hpot', hne', fun l hl => hred' l (by omega) hl, fun i => ?_⟩
  by_cases hik : i = ⟨k, hkp⟩
  · subst hik
    rw [norm_sq_eq_sum_gramSchmidtCoeff]
    have hsum : ∑ l ∈ Finset.Iio (⟨k, hkp⟩ : Fin p),
        (gramSchmidtCoeff ℝ (basisVec SG res.2) ⟨k, hkp⟩ l) ^ 2 *
          ‖gramSchmidt ℝ (basisVec SG res.2) l‖ ^ 2 ≤ ((p - 1 : ℕ) : ℝ) * B₀ := by
      calc _ ≤ ∑ _l ∈ Finset.Iio (⟨k, hkp⟩ : Fin p), B₀ := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hμ := hred' l (by omega) (Fin.lt_def.mp (Finset.mem_Iio.mp hl))
            have hμ2 : (gramSchmidtCoeff ℝ (basisVec SG res.2) ⟨k, hkp⟩ l) ^ 2 ≤ 1 := by
              simp only [res, reduceRowG0_eq]
              rw [← sq_abs]
              nlinarith only [hμ,
                abs_nonneg (gramSchmidtCoeff ℝ (basisVec SG ((reduceRowG0Step par)^[k]
                  { rem := k, ok := true, basis := U }).basis) ⟨k, hkp⟩ l)]
            calc _ ≤ 1 * B₀ := mul_le_mul hμ2 (hgs' ▸ hgs_bd l) (sq_nonneg _) zero_le_one
              _ = B₀ := one_mul B₀
        _ = ((Finset.Iio (⟨k, hkp⟩ : Fin p)).card : ℝ) * B₀ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((p - 1 : ℕ) : ℝ) * B₀ := by
            have hcard : (Finset.Iio (⟨k, hkp⟩ : Fin p)).card ≤ p - 1 := by
              have hlt : (Finset.Iio (⟨k, hkp⟩ : Fin p)).card < p := by
                have := Finset.card_lt_card (show Finset.Iio (⟨k, hkp⟩ : Fin p) ⊂ Finset.univ from
                  Finset.ssubset_univ_iff.mpr fun h => by
                    have : (⟨k, hkp⟩ : Fin p) ∈ Finset.Iio (⟨k, hkp⟩ : Fin p) := by
                      rw [h]; exact Finset.mem_univ _
                    simp at this)
                rwa [Finset.card_univ, Fintype.card_fin] at this
              omega
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB₀_pos.le
    have h1p : (1 : ℝ) + ((p - 1 : ℕ) : ℝ) = (p : ℝ) := by
      have : 1 + (p - 1) = p := by omega
      exact_mod_cast this
    calc _ ≤ B₀ + ((p - 1 : ℕ) : ℝ) * B₀ := add_le_add (hgs' ▸ hgs_bd ⟨k, hkp⟩) hsum
      _ = (1 + ((p - 1 : ℕ) : ℝ)) * B₀ := by ring
      _ = (p : ℝ) * B₀ := by rw [h1p]
  · simp only [res, reduceRowG0_eq]; rw [hne' i hik]; exact hrow_bd i

/-- Full correctness of `gramLLL`: produces a unimodular `3/4`-reduced basis with bounded
Gram–Schmidt lengths and bounded integer entries. -/
theorem gramLLL_spec {p : ℕ} (hp : 2 ≤ p) {Qint G0 : List (List ℤ)}
    {SG : Matrix (Fin p) (Fin p) ℝ}
    (hG0_pd : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).PosDef)
    (hST : SGᵀ = SG) (hSS : SG * SG = (toIntMat p G0).map (Int.cast : ℤ → ℝ))
    (hcoord : ∀ u : Fin p → ℝ, ∀ c : Fin p, (u c) ^ 2 ≤
      (diagAbsSum p Qint : ℝ) * (u ⬝ᵥ (((toIntMat p G0).map (Int.cast : ℤ → ℝ)) *ᵥ u))) :
    let U := gramLLL p Qint G0
    IsUnimodular p U ∧
    IsReduced (3 / 4) (basisVec SG U) ∧
    (∀ i : Fin p, ‖gramSchmidt ℝ (basisVec SG U) i‖ ^ 2 ≤ (diagAbsSum p G0 : ℝ)) ∧
    (∀ i j, i < p → j < p → (rowEntry U i j).natAbs ≤ 2 ^ lllBoundExp p Qint G0) := by
  intro U
  set B₀ : ℝ := (diagAbsSum p G0 : ℝ)
  have hB₀1 : 1 ≤ B₀ := by dsimp only [B₀]; exact_mod_cast diagAbsSum_ge_one p G0
  have hB₀_pos : 0 < B₀ := by linarith
  have hSG_det : SG.det ≠ 0 := by
    intro h0
    have hdet : ((toIntMat p G0).map (Int.cast : ℤ → ℝ)).det = 0 := by
      rw [← hSS, Matrix.det_mul, h0, mul_zero]
    exact hG0_pd.det_pos.ne' hdet
  set par : LLLParams := { dim := p, gram := G0, maxEntry := 2 ^ lllBoundExp p Qint G0 }
  set init : LLLState := { active := true, ok := true, stage := 0, basis := identityIntTable p }
  set N := lllSteps p G0
  set s₀ := 3 * ((diagAbsSum p G0).size + 1) * (p * p) + 1
  have hinit_norm : ∀ i : Fin p, ‖basisVec SG (identityIntTable p) i‖ ^ 2 ≤ B₀ := fun i => by
    rw [basisVec_apply, norm_sq_embedG hST hSS]
    have hunit : (fun c : Fin p => (rowEntry (identityIntTable p) i.val c.val : ℝ)) =
        Pi.single i 1 := by
      funext c
      simp [identityIntTable_eq, rowEntry_tabulateTable_of_lt _ i.isLt c.isLt, Pi.single_apply,
        Fin.ext_iff, eq_comm]
    rw [hunit]
    simp only [dotProduct, mulVec, Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one,
      zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply,
      toIntMat_apply]
    have hle : (rowEntry G0 i.val i.val : ℝ) ≤ |(rowEntry G0 i.val i.val : ℝ)| := le_abs_self _
    have hsum : |(rowEntry G0 i.val i.val : ℝ)| ≤
        ∑ l : Fin p, ((rowEntry G0 l.val l.val).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact Finset.single_le_sum (f := fun l : Fin p => ((rowEntry G0 l.val l.val).natAbs : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    have hdiag : B₀ = 1 + ∑ l : Fin p, ((rowEntry G0 l.val l.val).natAbs : ℝ) := by
      dsimp only [B₀, diagAbsSum]; rw [natListSum_map_range]; push_cast; rfl
    linarith
  have hinit_pot : potential (basisVec SG (identityIntTable p)) < ((3 / 4 : ℝ)⁻¹) ^ s₀ := by
    have h1 : potential (basisVec SG (identityIntTable p)) ≤ B₀ ^ (p * (p - 1) / 2) :=
      potential_le hinit_norm
    have h2 : B₀ ^ (p * (p - 1) / 2) ≤ (2 : ℝ) ^ (((diagAbsSum p G0).size + 1) * (p * p)) := by
      have hB_lt : B₀ ≤ (2 : ℝ) ^ ((diagAbsSum p G0).size + 1) := by
        have hlt := (nat_le_two_pow_size (diagAbsSum p G0)).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
        dsimp only [B₀]; exact_mod_cast hlt
      have htri : p * (p - 1) / 2 ≤ p * p :=
        (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left p (Nat.sub_le p 1))
      calc B₀ ^ (p * (p - 1) / 2)
          ≤ ((2 : ℝ) ^ ((diagAbsSum p G0).size + 1)) ^ (p * (p - 1) / 2) :=
            pow_le_pow_left₀ hB₀_pos.le hB_lt _
        _ = (2 : ℝ) ^ (((diagAbsSum p G0).size + 1) * (p * (p - 1) / 2)) := (pow_mul _ _ _).symm
        _ ≤ (2 : ℝ) ^ (((diagAbsSum p G0).size + 1) * (p * p)) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ htri)
    have h3 : (2 : ℝ) ^ (((diagAbsSum p G0).size + 1) * (p * p)) < ((3 / 4 : ℝ)⁻¹) ^ s₀ := by
      have h64 : (2 : ℝ) ≤ ((3 / 4 : ℝ)⁻¹) ^ 3 := by norm_num
      have h43 : (1 : ℝ) < (3 / 4 : ℝ)⁻¹ := by norm_num
      calc (2 : ℝ) ^ (((diagAbsSum p G0).size + 1) * (p * p))
          ≤ (((3 / 4 : ℝ)⁻¹) ^ 3) ^ (((diagAbsSum p G0).size + 1) * (p * p)) :=
            pow_le_pow_left₀ (by norm_num) h64 _
        _ = ((3 / 4 : ℝ)⁻¹) ^ (3 * ((diagAbsSum p G0).size + 1) * (p * p)) := by
            rw [← pow_mul, mul_assoc]
        _ < ((3 / 4 : ℝ)⁻¹) ^ s₀ := by
            dsimp only [s₀]
            rw [pow_succ]
            nlinarith [pow_pos (show (0 : ℝ) < (3 / 4 : ℝ)⁻¹ by norm_num)
              (3 * ((diagAbsSum p G0).size + 1) * (p * p)), h43]
    exact h1.trans_lt (h2.trans_lt h3)
  have hInv : ∀ m ≤ N,
      let st := (gramLLLStep par)^[m] init
      IsUnimodular p st.basis ∧
      st.ok = true ∧ st.stage ≤ p ∧
      PrefixReduced (3 / 4) (basisVec SG st.basis) st.stage ∧
      (∀ i j : Fin p, i.val < st.stage → j < i →
        |gramSchmidtCoeff ℝ (basisVec SG st.basis) i j| ≤ 1 / 2) ∧
      (∀ i : Fin p, ‖gramSchmidt ℝ (basisVec SG st.basis) i‖ ^ 2 ≤ B₀) ∧
      (∀ i : Fin p, ‖basisVec SG st.basis i‖ ^ 2 ≤ (p : ℝ) * B₀) ∧
      (∀ i j, i < p → j < p → (rowEntry st.basis i j).natAbs ≤ par.maxEntry) ∧
      ((st.active = false ∧ st.stage = p) ∨
        (st.active = true ∧ ∃ s : ℕ, potential (basisVec SG st.basis) < ((3 / 4 : ℝ)⁻¹) ^ s ∧
          p - st.stage + 2 * s ≤ N - m)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, Nat.sub_zero]
      refine ⟨isUnimodular_identity p, rfl, Nat.zero_le p, PrefixReduced.zero _ _,
        fun _ _ hi _ => by dsimp only [init] at hi; omega,
        fun i => (pow_le_pow_left₀ (norm_nonneg _)
          (norm_gramSchmidt_le ℝ _ i) 2).trans (hinit_norm i),
        fun i => (hinit_norm i).trans
          (le_mul_of_one_le_left hB₀_pos.le (by exact_mod_cast (show 1 ≤ p by omega))),
        fun i j hi hj => by
          simp only [init, identityIntTable_eq, par]
          rw [rowEntry_tabulateTable_of_lt _ hi hj]
          split_ifs <;> simp [Nat.one_le_two_pow],
        Or.inr ⟨rfl, s₀, hinit_pot, by simp only [init, N, lllSteps_eq, s₀]; omega⟩⟩
    | succ m ih =>
      obtain ⟨hU', hok', hst', hpre', hsize', hgs', hrow', hent', hterm'⟩ :=
        ih (Nat.le_of_succ_le hm)
      rw [Function.iterate_succ_apply']
      set st := (gramLLLStep par)^[m] init
      rcases hterm' with ⟨hactF, hstP⟩ | ⟨hactT, s, hpot_lt, hfuel⟩
      · have hstep : gramLLLStep par st = st := by simp [gramLLLStep_eq, hactF]
        rw [hstep]
        exact ⟨hU', hok', hst', hpre', hsize', hgs', hrow', hent', Or.inl ⟨hactF, hstP⟩⟩
      · by_cases hk : st.stage < p
        · by_cases hk0 : st.stage = 0
          · have hstep : gramLLLStep par st = { st with stage := 1 } := by
              rw [gramLLLStep_eq]
              simp [par, hactT, hk0, show (0 : ℕ) < p by omega]
            rw [hstep]
            dsimp only
            refine ⟨hU', hok', by omega, PrefixReduced.one _ _,
              fun i j hi hji => absurd hji (by rw [Fin.lt_def]; omega),
              hgs', hrow', hent', Or.inr ⟨hactT, s, hpot_lt, by omega⟩⟩
          · have hred := reduceRowG0_spec hp hG0_pd hST hSS hcoord hU' (by omega) hk hsize'
              hgs' hrow'
            dsimp only at hred
            obtain ⟨hres1, hU1, hgs1, hpot1, hne1, hμ1, hrow1⟩ := hred
            set G := gramSchmidtG0 p G0 st.basis
            set U1 := (reduceRowG0 p G0 G par.maxEntry st.stage st.basis).2
            have hli1 := linearIndependent_basisVec hSG_det hU1
            have hk1 : (⟨st.stage - 1, by omega⟩ : Fin p) < ⟨st.stage, hk⟩ :=
              Fin.lt_def.mpr (by simp only; omega)
            have hnPrev_eq : (ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                (G.getD (st.stage - 1) []) : ℝ) =
                ‖gramSchmidt ℝ (basisVec SG U1) ⟨st.stage - 1, by omega⟩‖ ^ 2 := by
              rw [hgs1]
              exact ratQuadFormInt_gramSchmidtG0_self hG0_pd hST hSS hU' ⟨st.stage - 1, by omega⟩
            have hnCurr_eq : (ratQuadFormInt p G0 (G.getD st.stage [])
                (G.getD st.stage []) : ℝ) =
                ‖gramSchmidt ℝ (basisVec SG U1) ⟨st.stage, hk⟩‖ ^ 2 := by
              rw [hgs1]
              exact ratQuadFormInt_gramSchmidtG0_self hG0_pd hST hSS hU' ⟨st.stage, hk⟩
            have hnPrev_ne : ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                (G.getD (st.stage - 1) []) ≠ 0 := by
              intro h0
              have hR : ‖gramSchmidt ℝ (basisVec SG U1) ⟨st.stage - 1, by omega⟩‖ ^ 2 = 0 := by
                rw [← hnPrev_eq, h0, Rat.cast_zero]
              exact (pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero _ hli1)) 2).ne' hR
            let ukQ : List ℚ := (List.range p).map fun c => (rowEntry U1 st.stage c : ℚ)
            have huk_eq : embedG SG (fun c => (ukQ.getD c.val 0 : ℝ)) =
                basisVec SG U1 ⟨st.stage, hk⟩ := by
              congr 1; funext c
              simp only [ukQ, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range c.isLt, Option.map_some, Option.getD_some, Rat.cast_intCast]
            have hmu_eq : ((ratQuadFormInt p G0 ukQ (G.getD (st.stage - 1) []) /
                ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                  (G.getD (st.stage - 1) []) : ℚ) : ℝ) =
                gramSchmidtCoeff ℝ (basisVec SG U1) ⟨st.stage, hk⟩ ⟨st.stage - 1, by omega⟩ := by
              rw [Rat.cast_div, ratQuadFormInt_gramSchmidtG0_eq hG0_pd hST hSS hU' ukQ
                ⟨st.stage - 1, by omega⟩, huk_eq, ← hgs1, real_inner_comm, hnPrev_eq,
                gramSchmidtCoeff]
              simp
            set muQ : ℚ := ratQuadFormInt p G0 ukQ (G.getD (st.stage - 1) []) /
              ratQuadFormInt p G0 (G.getD (st.stage - 1) []) (G.getD (st.stage - 1) [])
            have hex_iff : ((3 / 4 : ℚ) * ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                (G.getD (st.stage - 1) []) ≤
                ratQuadFormInt p G0 (G.getD st.stage []) (G.getD st.stage []) +
                  muQ * muQ * ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                    (G.getD (st.stage - 1) [])) ↔
                ExchangeCondAt (3 / 4) (basisVec SG U1)
                  ⟨st.stage - 1, by omega⟩ ⟨st.stage, hk⟩ := by
              rw [ExchangeCondAt, norm_sq_gramSchmidt_add_smul _ hk1, ← Rat.cast_le (K := ℝ)]
              push_cast
              rw [hnPrev_eq, hnCurr_eq, hmu_eq, ← sq]
            have hU1_ent : ∀ i j, i < p → j < p → (rowEntry U1 i j).natAbs ≤ par.maxEntry := by
              have htb : tableEntriesBounded par.maxEntry U1 = true :=
                tableEntriesBounded_of_norm_sq hST hSS hcoord hU1.1 fun i => by
                  have h1 := hrow1 i
                  have hdQ_le : (diagAbsSum p Qint : ℝ) ≤ (2 : ℝ) ^ (diagAbsSum p Qint).size := by
                    exact_mod_cast nat_le_two_pow_size (diagAbsSum p Qint)
                  have hdG_le : B₀ ≤ (2 : ℝ) ^ (diagAbsSum p G0).size := by
                    dsimp only [B₀]; exact_mod_cast nat_le_two_pow_size (diagAbsSum p G0)
                  have hp2p : (p : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self.le
                  calc (diagAbsSum p Qint : ℝ) * ‖basisVec SG U1 i‖ ^ 2
                      ≤ (2 : ℝ) ^ (diagAbsSum p Qint).size *
                          ((2 : ℝ) ^ p * (2 : ℝ) ^ (diagAbsSum p G0).size) := by
                        have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (diagAbsSum p Qint))
                        exact this.trans (mul_le_mul hdQ_le
                          (mul_le_mul hp2p hdG_le hB₀_pos.le (by positivity))
                          (by positivity) (by positivity))
                    _ = (2 : ℝ) ^ ((diagAbsSum p Qint).size + p + (diagAbsSum p G0).size) := by
                        rw [← pow_add, ← pow_add, add_assoc]
                    _ ≤ (2 : ℝ) ^ (2 * lllBoundExp p Qint G0) := by
                        apply pow_le_pow_right₀ (by norm_num)
                        rw [lllBoundExp_eq]
                        have h3p : (diagAbsSum p G0).size ≤ 3 * p * (diagAbsSum p G0).size :=
                          Nat.le_mul_of_pos_left _ (by omega)
                        omega
                    _ = (par.maxEntry : ℝ) ^ 2 := by
                        dsimp only [par]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm 2]
              intro i j hi hj
              have hi' : i < U1.length := by rw [hU1.1.1]; exact hi
              have hrm := List.getElem_mem hi'
              have hj' : j < U1[i].length := by rw [hU1.1.2 _ hrm]; exact hj
              have hval : rowEntry U1 i j = U1[i][j] := by
                simp [rowEntry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
                  List.getElem?_eq_getElem hj']
              rw [hval]
              exact decide_eq_true_eq.mp (List.all_eq_true.mp
                (List.all_eq_true.mp htb _ hrm) _ (List.getElem_mem hj'))
            by_cases hex : (3 / 4 : ℚ) * ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                (G.getD (st.stage - 1) []) ≤
                ratQuadFormInt p G0 (G.getD st.stage []) (G.getD st.stage []) +
                  muQ * muQ * ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                    (G.getD (st.stage - 1) [])
            · have hstep : gramLLLStep par st =
                  { active := true, ok := true, stage := st.stage + 1, basis := U1 } := by
                rw [gramLLLStep_eq]
                simp only [par, hactT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk,
                  decide_true, hk0]
                change (if !(reduceRowG0 p G0 G (2 ^ lllBoundExp p Qint G0) st.stage st.basis).1
                  then _
                  else if ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                      (G.getD (st.stage - 1) []) = 0 then _
                  else if decide ((3 / 4 : ℚ) * ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                      (G.getD (st.stage - 1) []) ≤
                      ratQuadFormInt p G0 (G.getD st.stage []) (G.getD st.stage []) +
                        muQ * muQ * ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                          (G.getD (st.stage - 1) [])) then
                    ({ active := true, ok := true, stage := st.stage + 1, basis := U1 } : LLLState)
                  else _) = _
                simp only [hres1, Bool.not_true, Bool.false_eq_true, hnPrev_ne, hex, decide_true,
                  ↓reduceIte]
              rw [hstep]
              dsimp only
              have hpre1 : PrefixReduced (3 / 4) (basisVec SG U1) st.stage :=
                hpre'.congr fun i hi => hne1 i (Fin.ne_of_lt hi)
              have hpre_next : PrefixReduced (3 / 4) (basisVec SG U1) (st.stage + 1) :=
                hpre1.succ hk hμ1 fun _ => hex_iff.mp hex
              have hsize_next : ∀ i j : Fin p, i.val < st.stage + 1 → j < i →
                  |gramSchmidtCoeff ℝ (basisVec SG U1) i j| ≤ 1 / 2 := by
                intro i j hi hji
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
                · have hne_i : i ≠ ⟨st.stage, hk⟩ := fun h => by rw [h] at hlt; simp at hlt
                  rw [gramSchmidtCoeff, hgs1, hne1 i hne_i, ← gramSchmidtCoeff]
                  exact hsize' i j hlt hji
                · obtain rfl : i = ⟨st.stage, hk⟩ := Fin.ext heq
                  exact hμ1 j (Fin.lt_def.mp hji)
              refine ⟨hU1, rfl, by omega, hpre_next, hsize_next, fun i => hgs1 ▸ hgs' i,
                hrow1, hU1_ent, Or.inr ⟨rfl, s, hpot1.symm ▸ hpot_lt, by omega⟩⟩
            · set Uswp := swapIntRows p U1 (st.stage - 1) st.stage
              have hstep : gramLLLStep par st =
                  LLLState.mk true true (st.stage - 1) Uswp := by
                rw [gramLLLStep_eq]
                simp only [par, hactT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk,
                  decide_true, hk0]
                change (if !(reduceRowG0 p G0 G (2 ^ lllBoundExp p Qint G0) st.stage st.basis).1
                  then _
                  else if ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                      (G.getD (st.stage - 1) []) = 0 then _
                  else if decide ((3 / 4 : ℚ) * ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                      (G.getD (st.stage - 1) []) ≤
                      ratQuadFormInt p G0 (G.getD st.stage []) (G.getD st.stage []) +
                        muQ * muQ * ratQuadFormInt p G0 (G.getD (st.stage - 1) [])
                          (G.getD (st.stage - 1) [])) then _
                  else LLLState.mk true true (st.stage - 1) Uswp) = _
                simp only [hres1, Bool.not_true, Bool.false_eq_true, hnPrev_ne, hex, decide_false,
                  ↓reduceIte]
              rw [hstep]
              dsimp only
              have hswap_b : basisVec SG Uswp =
                  basisVec SG U1 ∘ Equiv.swap (⟨st.stage - 1, by omega⟩ : Fin p) ⟨st.stage, hk⟩ :=
                basisVec_swapIntRows SG U1 ⟨st.stage - 1, by omega⟩ ⟨st.stage, hk⟩
              have hnotEx : ¬ ExchangeCondAt (3 / 4) (basisVec SG U1)
                  ⟨st.stage - 1, by omega⟩ ⟨st.stage, hk⟩ := hex_iff.not.mp hex
              have hswap : IsSwapStep (3 / 4) (basisVec SG U1) (basisVec SG Uswp) :=
                ⟨⟨st.stage - 1, by omega⟩, ⟨st.stage, hk⟩, by simp only; omega, hnotEx, hswap_b⟩
              have hUswp : IsUnimodular p Uswp :=
                isUnimodular_swapIntRows hU1 ⟨st.stage - 1, by omega⟩ ⟨st.stage, hk⟩
              obtain _ | s' := s
              · rw [pow_zero, ← hpot1] at hpot_lt
                exact absurd hpot_lt
                  (not_lt.mpr (one_le_potential hli1 (hasIntegralGram_basisVec hST hSS U1)))
              have hpot_next : potential (basisVec SG Uswp) < ((3 / 4 : ℝ)⁻¹) ^ s' := by
                calc potential (basisVec SG Uswp)
                    < (3 / 4 : ℝ) * potential (basisVec SG U1) := hswap.potential_lt hli1
                  _ = (3 / 4 : ℝ) * potential (basisVec SG st.basis) := by rw [hpot1]
                  _ < (3 / 4 : ℝ) * ((3 / 4 : ℝ)⁻¹) ^ (s' + 1) :=
                      mul_lt_mul_of_pos_left hpot_lt (by norm_num)
                  _ = ((3 / 4 : ℝ)⁻¹) ^ s' := by rw [pow_succ]; field_simp
              have hagree : ∀ i : Fin p, i.val < st.stage - 1 →
                  basisVec SG Uswp i = basisVec SG st.basis i := fun i hi => by
                have hneA : i ≠ ⟨st.stage - 1, by omega⟩ := fun h => by
                  rw [h] at hi; simp at hi
                have hneB : i ≠ ⟨st.stage, hk⟩ := fun h => by
                  rw [h] at hi; simp at hi; omega
                rw [hswap_b, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hneA hneB,
                  hne1 i hneB]
              have hpre_next : PrefixReduced (3 / 4) (basisVec SG Uswp) (st.stage - 1) :=
                (hpre'.mono (Nat.sub_le st.stage 1)).congr hagree
              have hsize_next : ∀ i j : Fin p, i.val < st.stage - 1 → j < i →
                  |gramSchmidtCoeff ℝ (basisVec SG Uswp) i j| ≤ 1 / 2 := fun i j hi hji => by
                have hj_lt : j.val < st.stage - 1 := (Fin.lt_def.mp hji).trans hi
                have hgs_j : gramSchmidt ℝ (basisVec SG Uswp) j =
                    gramSchmidt ℝ (basisVec SG st.basis) j :=
                  gramSchmidt_congr_Iic fun l hl => hagree l (lt_of_le_of_lt hl hj_lt)
                rw [gramSchmidtCoeff, hgs_j, hagree i hi, ← gramSchmidtCoeff]
                exact hsize' i j (by omega) hji
              have hgs_next : ∀ i : Fin p,
                  ‖gramSchmidt ℝ (basisVec SG Uswp) i‖ ^ 2 ≤ B₀ := fun i => by
                rw [hswap_b]
                exact gramSchmidt_norm_sq_swap_le (by simp only; omega) hnotEx
                  (fun l => hgs1 ▸ hgs' l) i
              have hrow_next : ∀ i : Fin p, ‖basisVec SG Uswp i‖ ^ 2 ≤ (p : ℝ) * B₀ := fun i => by
                rw [hswap_b, Function.comp_apply]; exact hrow1 _
              have hent_next : ∀ i j, i < p → j < p →
                  (rowEntry Uswp i j).natAbs ≤ par.maxEntry := by
                intro i j hi hj
                simp only [Uswp, swapIntRows_eq]
                rw [rowEntry_tabulateTable_of_lt _ hi hj]
                split_ifs
                · exact hU1_ent st.stage j hk hj
                · exact hU1_ent (st.stage - 1) j (by omega) hj
                · exact hU1_ent i j hi hj
              refine ⟨hUswp, rfl, by omega, hpre_next, hsize_next, hgs_next, hrow_next, hent_next,
                Or.inr ⟨rfl, s', hpot_next, by omega⟩⟩
        · have hstP : st.stage = p := by omega
          have hstep : gramLLLStep par st = { st with active := false } := by
            rw [gramLLLStep_eq]; simp [par, hactT, hk]
          rw [hstep]
          exact ⟨hU', hok', hst', hpre', hsize', hgs', hrow', hent', Or.inl ⟨rfl, hstP⟩⟩
  obtain ⟨hU', _, _, hpre', _, hgs', _, hent', hterm'⟩ := hInv N le_rfl
  have hstP : ((gramLLLStep par)^[N] init).stage = p := by
    rcases hterm' with ⟨_, hstP⟩ | ⟨_, s, hpot_lt, hfuel⟩
    · exact hstP
    · have hs0 : s = 0 := by omega
      subst hs0
      rw [pow_zero] at hpot_lt
      have hli := linearIndependent_basisVec hSG_det hU'
      exact absurd hpot_lt
        (not_lt.mpr (one_le_potential hli (hasIntegralGram_basisVec hST hSS _)))
  exact ⟨hU', hpre'.isReduced hstP.ge, hgs', hent'⟩


end Papers.arxiv_2410_14272
