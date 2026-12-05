module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.DenseJLCore

import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Dense Rademacher JL Projection-Cost Preserving Sketch (`arXiv:2408.08494`, Lemma 3.5(1))

This module proves item 1 of Lemma 3.5 (`lem:pcps`, [CEM+15, MM20]) of Li–Lin–Woodruff
(`arXiv:2408.08494`): an `m × n` dense Rademacher JL matrix with
`m = O((k + log(1 / δ)) / ε^2)` is an `(ε, 0, k)`-column PCP of any fixed `A ∈ ℝ^{n × d}` with
probability at least `1 - δ`, without any `log d` or `log k` loss.

## Main results

* `Papers.arxiv_2408_08494.denseJL_isColumnPCP_explicit`: explicit-constant form of Lemma 3.5(1).
* `Papers.arxiv_2408_08494.denseJL_isColumnPCP`: Lemma 3.5(1).
-/

public section

namespace Papers.arxiv_2408_08494

open MeasureTheory ProbabilityTheory Real Matrix Matrix.OrderedSVD
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

/-- Partition the singular values of a matrix `Z` with `‖Z‖_op ≤ 1` and `‖Z‖_F^2 ≤ 3 k` into
fixed-cardinality dyadic blocks `B_j` (`|B_j| ≤ 3 k · 2^j`) with block upper bounds `τ_j`
satisfying `∑ 2^j τ_j^2 ≤ 3`. -/
private theorem exists_dyadic_svd_partition {n q k : ℕ} (hk : 1 ≤ k)
    (Z : Matrix (Fin n) (Fin q) ℝ) (hZ_op : spectralOpNorm Z ≤ 1)
    (hZ_frob : open scoped Matrix.Norms.Frobenius in ‖Z‖ ^ 2 ≤ 3 * (k : ℝ)) :
    let p := min n q
    ∃ (U : Matrix (Fin n) (Fin p) ℝ) (V : Matrix (Fin q) (Fin p) ℝ) (σ : Fin p → ℝ)
      (B : Fin p → Finset (Fin p)) (_ : ∀ j : Fin p, Fin (B j).card ≃ B j) (τ : Fin p → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Z = U * Matrix.diagonal σ * Vᵀ ∧
      (∀ a, 0 ≤ σ a) ∧ (∀ a, σ a ≤ 1) ∧
      (∀ j l : Fin p, j ≠ l → Disjoint (B j) (B l)) ∧
      (∀ a : Fin p, ∃ j : Fin p, a ∈ B j) ∧
      (∀ j : Fin p, (B j).card ≤ 2 ^ (j : ℕ) * (3 * k)) ∧
      (∀ j, 0 ≤ τ j) ∧ (∀ j, ∀ a ∈ B j, σ a ≤ τ j) ∧
      ∑ j : Fin p, (2 : ℝ) ^ (j : ℕ) * τ j ^ 2 ≤ 3 := by
  intro p
  obtain ⟨U_svd, V_svd, hSVD⟩ := exists_svd_factorization Z
  let Um : Matrix (Fin n) (Fin n) ℝ := (U_svd : Matrix (Fin n) (Fin n) ℝ)
  let Vstar : Matrix.unitaryGroup (Fin q) ℝ := star V_svd
  let Vm : Matrix (Fin q) (Fin q) ℝ := (Vstar : Matrix (Fin q) (Fin q) ℝ)
  have hSVD' : Z = Um * rectDiag n q (fun i ↦ singVal Z i) * Vm := by
    simpa [Um, Vm, Vstar, Matrix.star_eq_conjTranspose] using hSVD
  have hUtU : Umᵀ * Um = 1 := by
    simpa [Um, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U_svd
  have hVVt : Vm * Vmᵀ = 1 := by
    have h := Unitary.coe_star_mul_self V_svd
    simpa [Vm, Vstar, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using h
  let U : Matrix (Fin n) (Fin p) ℝ :=
    Matrix.of fun i a ↦ Um i ⟨a.val, (Nat.lt_min.mp a.isLt).1⟩
  let V : Matrix (Fin q) (Fin p) ℝ :=
    Matrix.of fun j a ↦ Vm ⟨a.val, (Nat.lt_min.mp a.isLt).2⟩ j
  let σ : Fin p → ℝ := fun a ↦ singVal Z a
  have hU_orth : Uᵀ * U = 1 := by
    ext a b
    have hab := congrFun (congrFun hUtU ⟨a.val, (Nat.lt_min.mp a.isLt).1⟩)
      ⟨b.val, (Nat.lt_min.mp b.isLt).1⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U, Matrix.of_apply,
      Fin.ext_iff] at hab ⊢
    exact hab
  have hV_orth : Vᵀ * V = 1 := by
    ext a b
    have hab := congrFun (congrFun hVVt ⟨a.val, (Nat.lt_min.mp a.isLt).2⟩)
      ⟨b.val, (Nat.lt_min.mp b.isLt).2⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, V, Matrix.of_apply,
      Fin.ext_iff] at hab ⊢
    exact hab
  have hZ_eq : Z = U * Matrix.diagonal σ * Vᵀ := by
    rw [hSVD']
    ext i j
    have hmul : (Um * rectDiag n q (singVal Z) * Vm) i j =
        ∑ r : Fin n, Um i r * (rectDiag n q (singVal Z) * Vm) r j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hmid : ∀ r : Fin n, (rectDiag n q (singVal Z) * Vm) r j =
        if hr : (r : ℕ) < q then singVal Z ⟨r, Nat.lt_min.mpr ⟨r.isLt, hr⟩⟩ * Vm ⟨r, hr⟩ j
        else 0 := by
      intro r
      rw [Matrix.mul_apply]
      by_cases hr : (r : ℕ) < q
      · rw [dite_eq_left hr, Finset.sum_eq_single ⟨r, hr⟩]
        · simp [rectDiag_apply]
        · intro c _ hne
          have hval : (r : ℕ) ≠ (c : ℕ) := fun h ↦ hne (Fin.ext h.symm)
          simp [rectDiag_apply, hval]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [dite_eq_right hr]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hval : (r : ℕ) ≠ (c : ℕ) := by omega
        simp [rectDiag_apply, hval]
    rw [hmul]
    simp_rw [hmid]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, V, σ, Matrix.of_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n ↦ (r : ℕ) < q)]
    have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬ (r : ℕ) < q),
        Um i r * (if hr : (r : ℕ) < q then
          singVal Z ⟨r, Nat.lt_min.mpr ⟨r.isLt, hr⟩⟩ * Vm ⟨r, hr⟩ j else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun r hr ↦ ⟨r.val, Nat.lt_min.mpr ⟨r.isLt, (Finset.mem_filter.mp hr).2⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun a _ ↦ ⟨⟨a.val, (Nat.lt_min.mp a.isLt).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.lt_min.mp a.isLt).2⟩, Fin.ext rfl⟩)
      fun r hr ↦ by
        simp only [(Finset.mem_filter.mp hr).2, ↓reduceDIte, Matrix.diagonal_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
  have hσ_le1 : ∀ a : Fin p, σ a ≤ 1 := fun a ↦ by
    have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    have h0 := singVal_antitone Z (show (⟨0, hp_pos⟩ : Fin p) ≤ a from Nat.zero_le _)
    have heq := spectralOpNorm_eq_singVal_zero Z hp_pos
    exact h0.trans (heq ▸ hZ_op)
  have hσ_sum : ∑ a : Fin p, σ a ^ 2 ≤ 3 * (k : ℝ) := by
    open scoped Matrix.Norms.Frobenius in
    have htr : ‖Z‖ ^ 2 = ∑ a : Fin p, σ a ^ 2 := by
      have h1 : ‖Z‖ ^ 2 = (Zᵀ * Z).trace := by
        rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [h1, hZ_eq]
      have hprod : (U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ) =
          V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose]
        calc V * (Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Vᵀ)
            = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by
              simp only [Matrix.mul_assoc]
          _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
              rw [hU_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV_orth, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diagonal_mul_diagonal, sq]
    linarith
  let r : ℕ := 3 * k
  let B : Fin p → Finset (Fin p) := fun j ↦
    Finset.univ.filter fun a : Fin p ↦
      (2 ^ (j : ℕ) - 1) * r ≤ (a : ℕ) ∧ (a : ℕ) < (2 ^ ((j : ℕ) + 1) - 1) * r
  have hB_disj : ∀ j l : Fin p, j ≠ l → Disjoint (B j) (B l) := by
    intro j l hjl
    rw [Finset.disjoint_left]
    intro a haj hal
    have h1 := (Finset.mem_filter.mp haj).2
    have h2 := (Finset.mem_filter.mp hal).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjl) with hlt | hgt
    · have hpow : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ (l : ℕ) := Nat.pow_le_pow_right (by norm_num) hlt
      have hmul : (2 ^ ((j : ℕ) + 1) - 1) * r ≤ (2 ^ (l : ℕ) - 1) * r :=
        Nat.mul_le_mul_right r (Nat.sub_le_sub_right hpow 1)
      omega
    · have hpow : 2 ^ ((l : ℕ) + 1) ≤ 2 ^ (j : ℕ) := Nat.pow_le_pow_right (by norm_num) hgt
      have hmul : (2 ^ ((l : ℕ) + 1) - 1) * r ≤ (2 ^ (j : ℕ) - 1) * r :=
        Nat.mul_le_mul_right r (Nat.sub_le_sub_right hpow 1)
      omega
  have hB_cover : ∀ a : Fin p, ∃ j : Fin p, a ∈ B j := by
    intro a
    classical
    have hex : ∃ t : ℕ, (a : ℕ) < (2 ^ (t + 1) - 1) * r := by
      refine ⟨p - 1, ?_⟩
      have hp1 : 1 ≤ p := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
      have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp1
      rw [hsub]
      have h2p : p + 1 ≤ 2 ^ p := Nat.lt_two_pow_self
      have hr1 : 1 ≤ r := by dsimp [r]; omega
      calc (a : ℕ) < p := a.isLt
        _ ≤ 2 ^ p - 1 := by omega
        _ ≤ (2 ^ p - 1) * r := Nat.le_mul_of_pos_right _ hr1
    let t := Nat.find hex
    have ht_lt : (a : ℕ) < (2 ^ (t + 1) - 1) * r := Nat.find_spec hex
    have ht_p : t < p := by
      have hle : t ≤ p - 1 := by
        refine Nat.find_min' hex ?_
        have hp1 : 1 ≤ p := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
        rw [Nat.sub_add_cancel hp1]
        have h2p : p + 1 ≤ 2 ^ p := Nat.lt_two_pow_self
        have hr1 : 1 ≤ r := by dsimp [r]; omega
        calc (a : ℕ) < p := a.isLt
          _ ≤ 2 ^ p - 1 := by omega
          _ ≤ (2 ^ p - 1) * r := Nat.le_mul_of_pos_right _ hr1
      have hp1 : 1 ≤ p := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
      omega
    have ht_ge : (2 ^ t - 1) * r ≤ (a : ℕ) := by
      cases ht_eq : t with
      | zero => simp
      | succ t' =>
        have hnot := Nat.find_min hex (show t' < Nat.find hex by omega)
        omega
    exact ⟨⟨t, ht_p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ge, ht_lt⟩⟩
  have hB_card : ∀ j : Fin p, (B j).card ≤ 2 ^ (j : ℕ) * r := by
    intro j
    have hcard := Finset.card_le_card_of_injOn
      (f := fun a : Fin p ↦ (a : ℕ) - (2 ^ (j : ℕ) - 1) * r)
      (s := B j) (t := Finset.range (2 ^ (j : ℕ) * r))
      (fun a ha ↦ by
        rcases (Finset.mem_filter.mp ha).2 with ⟨hlo, hhi⟩
        have hdiff : (2 ^ ((j : ℕ) + 1) - 1) * r - (2 ^ (j : ℕ) - 1) * r = 2 ^ (j : ℕ) * r := by
          have h1 : 1 ≤ 2 ^ (j : ℕ) := Nat.one_le_pow _ _ (by norm_num)
          have h2 : 2 ^ ((j : ℕ) + 1) = 2 * 2 ^ (j : ℕ) := by rw [Nat.pow_succ, mul_comm]
          rw [← Nat.sub_mul, h2]; congr 1; omega
        have hle : (2 ^ (j : ℕ) - 1) * r ≤ (2 ^ ((j : ℕ) + 1) - 1) * r :=
          Nat.mul_le_mul_right r (Nat.sub_le_sub_right
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) 1)
        exact Finset.mem_range.mpr (by dsimp only; omega))
      (fun a₁ ha₁ a₂ ha₂ heq ↦ by
        rcases (Finset.mem_filter.mp ha₁).2 with ⟨h1a, _⟩
        rcases (Finset.mem_filter.mp ha₂).2 with ⟨h2a, _⟩
        dsimp only at heq
        exact Fin.ext (by omega))
    simpa [Finset.card_range] using hcard
  let τ : Fin p → ℝ := fun j ↦
    if hlt : (2 ^ (j : ℕ) - 1) * r < p then σ ⟨(2 ^ (j : ℕ) - 1) * r, hlt⟩ else 0
  have hτ_nn : ∀ j, 0 ≤ τ j := fun j ↦ by
    dsimp [τ]; split_ifs
    · exact singVal_nonneg Z _
    · exact le_rfl
  have hτ_ge : ∀ j, ∀ a ∈ B j, σ a ≤ τ j := by
    intro j a ha
    have h := (Finset.mem_filter.mp ha).2
    have hlt : (2 ^ (j : ℕ) - 1) * r < p := lt_of_le_of_lt h.1 a.isLt
    simp only [τ, hlt, ↓reduceDIte, σ]
    exact singVal_antitone Z (show (⟨(2 ^ (j : ℕ) - 1) * r, hlt⟩ : Fin p) ≤ a from h.1)
  have hτ_sum : ∑ j : Fin p, (2 : ℝ) ^ (j : ℕ) * τ j ^ 2 ≤ 3 := by
    by_cases hp0 : p = 0
    · have : IsEmpty (Fin p) := by rw [hp0]; infer_instance
      simp
    have hp1 : 0 < p := Nat.pos_of_ne_zero hp0
    let j0 : Fin p := ⟨0, hp1⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
    have h0_le : (2 : ℝ) ^ (j0 : ℕ) * τ j0 ^ 2 ≤ 1 := by
      have hτ0 : τ j0 ≤ 1 := by
        dsimp [τ]; split_ifs with hlt
        · exact hσ_le1 _
        · norm_num
      have hnn := hτ_nn j0
      simp only [j0, pow_zero, one_mul]
      nlinarith
    have hpos_le : ∑ j ∈ Finset.univ.erase j0, (2 : ℝ) ^ (j : ℕ) * τ j ^ 2 ≤ 2 := by
      have hterm : ∀ j ∈ Finset.univ.erase j0,
          (2 : ℝ) ^ (j : ℕ) * τ j ^ 2 ≤
            (2 / (r : ℝ)) * ∑ a ∈ B ⟨(j : ℕ) - 1, by omega⟩, σ a ^ 2 := by
        intro j hj
        have hj_pos : 0 < (j : ℕ) := by
          have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have : (j : ℕ) ≠ 0 := fun hv ↦ hne (Fin.ext hv)
          omega
        by_cases hlt : (2 ^ (j : ℕ) - 1) * r < p
        · let jprev : Fin p := ⟨(j : ℕ) - 1, by omega⟩
          have hsucc : (jprev : ℕ) + 1 = (j : ℕ) := Nat.sub_add_cancel hj_pos
          have hcard_eq : (B jprev).card = 2 ^ (jprev : ℕ) * r := by
            have hle := hB_card jprev
            have h3 : (2 ^ (jprev : ℕ) - 1) * r + 2 ^ (jprev : ℕ) * r = (2 ^ (j : ℕ) - 1) * r := by
              have h1 : 1 ≤ 2 ^ (jprev : ℕ) := Nat.one_le_pow _ _ (by norm_num)
              have h2 : 2 ^ (j : ℕ) = 2 * 2 ^ (jprev : ℕ) := by
                rw [← hsucc, Nat.pow_succ, mul_comm]
              rw [← Nat.add_mul, h2]; congr 1; omega
            have hge := Finset.card_le_card_of_injOn
              (f := fun t : Fin (2 ^ (jprev : ℕ) * r) ↦
                (⟨(2 ^ (jprev : ℕ) - 1) * r + (t : ℕ), by omega⟩ : Fin p))
              (s := (Finset.univ : Finset (Fin (2 ^ (jprev : ℕ) * r)))) (t := B jprev)
              (fun t _ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; rw [hsucc]; omega⟩)
              (fun t₁ _ t₂ _ heq ↦ by
                have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
            simp only [Finset.card_univ, Fintype.card_fin] at hge
            omega
          have hsum_ge : ((B jprev).card : ℝ) * τ j ^ 2 ≤ ∑ a ∈ B jprev, σ a ^ 2 := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have ha_lt : (a : ℕ) < (2 ^ (j : ℕ) - 1) * r := by
              have h := (Finset.mem_filter.mp ha).2.2
              rwa [hsucc] at h
            have hσ_ge : τ j ≤ σ a := by
              simp only [τ, hlt, ↓reduceDIte, σ]
              exact singVal_antitone Z (show a ≤ ⟨(2 ^ (j : ℕ) - 1) * r, hlt⟩ from ha_lt.le)
            exact pow_le_pow_left₀ (hτ_nn j) hσ_ge 2
          have hr_pos : (0 : ℝ) < (r : ℝ) := by dsimp [r]; positivity
          have hcard_r : ((B jprev).card : ℝ) = (2 : ℝ) ^ (jprev : ℕ) * (r : ℝ) := by
            exact_mod_cast hcard_eq
          have hpow_eq : (2 : ℝ) ^ (j : ℕ) = (2 / (r : ℝ)) * ((B jprev).card : ℝ) := by
            rw [hcard_r, ← hsucc, pow_succ]
            field_simp [hr_pos.ne']
          rw [hpow_eq, mul_assoc]
          exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
        · have hτ0 : τ j = 0 := by simp [τ, hlt]
          rw [hτ0, zero_pow two_ne_zero, mul_zero]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hdisj_img : Set.InjOn (fun j : Fin p ↦ (⟨(j : ℕ) - 1, by omega⟩ : Fin p))
          (Finset.univ.erase j0 : Set (Fin p)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : (j₁ : ℕ) ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hj₁).1 (Fin.ext hv)
        have h2 : (j₂ : ℕ) ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hj₂).1 (Fin.ext hv)
        have hv := congrArg Fin.val heq; dsimp only at hv
        exact Fin.ext (by omega)
      calc ∑ j ∈ Finset.univ.erase j0, (2 : ℝ) ^ (j : ℕ) * τ j ^ 2
          ≤ ∑ j ∈ Finset.univ.erase j0,
              (2 / (r : ℝ)) * ∑ a ∈ B ⟨(j : ℕ) - 1, by omega⟩, σ a ^ 2 :=
            Finset.sum_le_sum hterm
        _ = (2 / (r : ℝ)) *
              ∑ j ∈ Finset.univ.erase j0, ∑ a ∈ B ⟨(j : ℕ) - 1, by omega⟩, σ a ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (2 / (r : ℝ)) *
              ∑ l ∈ (Finset.univ.erase j0).image
                (fun j : Fin p ↦ (⟨(j : ℕ) - 1, by omega⟩ : Fin p)),
                ∑ a ∈ B l, σ a ^ 2 := by
            rw [Finset.sum_image hdisj_img]
        _ ≤ (2 / (r : ℝ)) * ∑ l : Fin p, ∑ a ∈ B l, σ a ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        _ = (2 / (r : ℝ)) * ∑ a : Fin p, σ a ^ 2 := by
            congr 1
            have hunion : Finset.univ.biUnion B = (Finset.univ : Finset (Fin p)) := by
              ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
              exact hB_cover a
            rw [← Finset.sum_biUnion (fun j _ l _ hne ↦ hB_disj j l hne), hunion]
        _ ≤ (2 / (r : ℝ)) * (3 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hσ_sum (by positivity)
        _ = 2 := by
            have hr_eq : (r : ℝ) = 3 * (k : ℝ) := by dsimp [r]; push_cast; rfl
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
            rw [hr_eq]; field_simp [hk_pos.ne']
    linarith
  exact ⟨U, V, σ, B, fun j ↦ (B j).equivFin.symm, τ, hU_orth, hV_orth, hZ_eq,
    fun a ↦ singVal_nonneg Z a, hσ_le1, hB_disj, hB_cover, hB_card, hτ_nn, hτ_ge, hτ_sum⟩

private lemma exp_neg_26_le : Real.exp (-(26 : ℝ)) ≤ 1 / 27 := by
  rw [Real.exp_neg, one_div]
  have h27 : (27 : ℝ) ≤ Real.exp 26 := by
    simpa [show (26 : ℝ) + 1 = 27 by norm_num] using Real.add_one_le_exp (26 : ℝ)
  exact inv_anti₀ (by norm_num) h27

private lemma geom_sum_fin_succ_le {p : ℕ} {r_g : ℝ} (hr0 : 0 ≤ r_g) (hr12 : r_g ≤ 1 / 2) :
    ∑ M : Fin p, r_g ^ ((M : ℕ) + 1) ≤ 2 * r_g := by
  have heq : ∑ M : Fin p, r_g ^ ((M : ℕ) + 1) = r_g * ∑ M ∈ Finset.range p, r_g ^ M := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun M ↦ r_g * r_g ^ M)]
    refine Finset.sum_congr rfl fun M _ ↦ by rw [pow_succ']
  rw [heq]
  have hsum : ∑ M ∈ Finset.range p, r_g ^ M ≤ 2 := by
    rw [geom_sum_eq (by linarith : r_g ≠ 1)]
    rw [div_le_iff_of_neg (by linarith : r_g - 1 < 0)]
    nlinarith [pow_nonneg hr0 p]
  linarith [mul_le_mul_of_nonneg_left hsum hr0]

/-- Helper geometric-series bound for the large-block union bound in
`denseJL_isColumnPCP_explicit`. -/
private lemma denseJL_large_sum_le {p : ℕ} {A_exp δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hA_ge : 27 + 45 * Real.log (1 / δ) ≤ A_exp) :
    ∑ l : Fin p, 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (l : ℕ))) ≤ δ / 3 := by
  have hlg_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hexp_neg26 : Real.exp (-(26 : ℝ)) ≤ 1 / 27 := exp_neg_26_le
  have hgeom_sum : ∀ {r_g : ℝ}, 0 ≤ r_g → r_g ≤ 1 / 2 →
      ∑ M : Fin p, r_g ^ ((M : ℕ) + 1) ≤ 2 * r_g :=
    fun hr0 hr12 ↦ geom_sum_fin_succ_le hr0 hr12
  calc ∑ l : Fin p, 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (l : ℕ)))
      ≤ ∑ l : Fin p, 2 * (Real.exp (-A_exp)) ^ ((l : ℕ) + 1) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have h2l : ((l : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := (l : ℕ)) : (l : ℕ) < 2 ^ (l : ℕ))
        have hmul := mul_le_mul_of_nonneg_left h2l (by linarith : 0 ≤ A_exp)
        push_cast; linarith
    _ = 2 * ∑ l : Fin p, (Real.exp (-A_exp)) ^ ((l : ℕ) + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (2 * Real.exp (-A_exp)) := by
        refine mul_le_mul_of_nonneg_left (hgeom_sum (Real.exp_pos _).le ?_) (by norm_num)
        calc Real.exp (-A_exp) ≤ Real.exp (-(26 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 / 2 := hexp_neg26.trans (by norm_num)
    _ ≤ 4 * (Real.exp (-(26 : ℝ)) * δ) := by
        have h1 : Real.exp (-A_exp) ≤ Real.exp (-(26 : ℝ)) * δ := by
          calc Real.exp (-A_exp) ≤ Real.exp (-(26 : ℝ) - Real.log (1 / δ)) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp (-(26 : ℝ)) * δ := by
                rw [sub_eq_add_neg, Real.exp_add]
                congr 1
                rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ0), one_div, inv_inv]
        linarith
    _ ≤ δ / 3 := by
        have := mul_le_mul_of_nonneg_right hexp_neg26 hδ0.le
        linarith

/-- Helper geometric-series bound for the small-block pair union bound in
`denseJL_isColumnPCP_explicit`. -/
private lemma denseJL_small_sum_le {p : ℕ} {A_exp δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hA_ge : 27 + 45 * Real.log (1 / δ) ≤ A_exp) :
    ∑ j : Fin p, ∑ l : Fin p, 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (max (j : ℕ) (l : ℕ)))) ≤
      δ / 3 := by
  have hlg_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hexp_neg26 : Real.exp (-(26 : ℝ)) ≤ 1 / 27 := exp_neg_26_le
  have hgeom_sum : ∀ {r_g : ℝ}, 0 ≤ r_g → r_g ≤ 1 / 2 →
      ∑ M : Fin p, r_g ^ ((M : ℕ) + 1) ≤ 2 * r_g :=
    fun hr0 hr12 ↦ geom_sum_fin_succ_le hr0 hr12
  have hsplit_max : ∑ j : Fin p, ∑ l : Fin p,
      2 * Real.exp (-(A_exp * (2 : ℝ) ^ (max (j : ℕ) (l : ℕ)))) ≤
      ∑ M : Fin p, 4 * ((M : ℕ) + 1 : ℝ) * Real.exp (-(A_exp * (2 : ℝ) ^ (M : ℕ))) := by
    have hsym : ∀ j l : Fin p,
        2 * Real.exp (-(A_exp * (2 : ℝ) ^ (max (j : ℕ) (l : ℕ)))) ≤
          (if (l : ℕ) ≤ (j : ℕ) then 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (j : ℕ))) else 0) +
          (if (j : ℕ) ≤ (l : ℕ) then 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (l : ℕ))) else 0) := by
      intro j l
      rcases le_total (j : ℕ) (l : ℕ) with hjl | hlj
      · rw [max_eq_right hjl]
        simp only [hjl, ↓reduceIte]
        split_ifs <;> linarith [Real.exp_pos (-(A_exp * (2 : ℝ) ^ (j : ℕ)))]
      · rw [max_eq_left hlj]
        simp only [hlj, ↓reduceIte]
        split_ifs <;> linarith [Real.exp_pos (-(A_exp * (2 : ℝ) ^ (l : ℕ)))]
    calc ∑ j : Fin p, ∑ l : Fin p,
            2 * Real.exp (-(A_exp * (2 : ℝ) ^ (max (j : ℕ) (l : ℕ))))
        ≤ ∑ j : Fin p, ∑ l : Fin p,
            ((if (l : ℕ) ≤ (j : ℕ) then 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (j : ℕ))) else 0) +
            (if (j : ℕ) ≤ (l : ℕ) then 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (l : ℕ))) else 0)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hsym j l
      _ = (∑ j : Fin p, ∑ l : Fin p,
            if (l : ℕ) ≤ (j : ℕ) then 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (j : ℕ))) else 0) +
          (∑ l : Fin p, ∑ j : Fin p,
            if (j : ℕ) ≤ (l : ℕ) then 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (l : ℕ))) else 0) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_comm]
      _ = ∑ M : Fin p, 4 * ((Finset.univ.filter (fun l : Fin p ↦ (l : ℕ) ≤ (M : ℕ))).card : ℝ) *
            Real.exp (-(A_exp * (2 : ℝ) ^ (M : ℕ))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ M : Fin p, 4 * ((M : ℕ) + 1 : ℝ) * Real.exp (-(A_exp * (2 : ℝ) ^ (M : ℕ))) := by
          refine Finset.sum_le_sum fun M _ ↦ ?_
          have hc :
              (Finset.univ.filter (fun l : Fin p ↦ (l : ℕ) ≤ (M : ℕ))).card ≤ (M : ℕ) + 1 := by
            have h := Finset.card_le_card_of_injOn (f := fun l : Fin p ↦ (l : ℕ))
              (s := Finset.univ.filter (fun l : Fin p ↦ (l : ℕ) ≤ (M : ℕ)))
              (t := Finset.range ((M : ℕ) + 1))
              (fun l hl ↦ Finset.mem_range.mpr
                (by have := (Finset.mem_filter.mp hl).2; dsimp only; omega))
              (fun _ _ _ _ heq ↦ Fin.ext heq)
            simpa [Finset.card_range] using h
          have hcr : ((Finset.univ.filter (fun l : Fin p ↦ (l : ℕ) ≤ (M : ℕ))).card : ℝ) ≤
              ((M : ℕ) + 1 : ℝ) := by exact_mod_cast hc
          gcongr
  calc ∑ j : Fin p, ∑ l : Fin p, 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (max (j : ℕ) (l : ℕ))))
      ≤ ∑ M : Fin p, 4 * ((M : ℕ) + 1 : ℝ) * Real.exp (-(A_exp * (2 : ℝ) ^ (M : ℕ))) := hsplit_max
    _ ≤ ∑ M : Fin p, 4 * (Real.exp (-(A_exp - 1))) ^ ((M : ℕ) + 1) := by
        refine Finset.sum_le_sum fun M _ ↦ ?_
        have h2M : ((M : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ (M : ℕ) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := (M : ℕ)) : (M : ℕ) < 2 ^ (M : ℕ))
        have hle_exp : ((M : ℕ) + 1 : ℝ) ≤ Real.exp ((2 : ℝ) ^ (M : ℕ)) :=
          h2M.trans (le_trans (by linarith) (Real.add_one_le_exp ((2 : ℝ) ^ (M : ℕ))))
        rw [← Real.exp_nat_mul]
        calc 4 * ((M : ℕ) + 1 : ℝ) * Real.exp (-(A_exp * (2 : ℝ) ^ (M : ℕ)))
            ≤ 4 * Real.exp ((2 : ℝ) ^ (M : ℕ)) * Real.exp (-(A_exp * (2 : ℝ) ^ (M : ℕ))) := by
              gcongr
          _ = 4 * Real.exp (-((A_exp - 1) * (2 : ℝ) ^ (M : ℕ))) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 4 * Real.exp (((M : ℕ) + 1 : ℕ) * -(A_exp - 1)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              have hmul := mul_le_mul_of_nonneg_left h2M (by linarith : 0 ≤ A_exp - 1)
              push_cast; linarith
    _ = 4 * ∑ M : Fin p, (Real.exp (-(A_exp - 1))) ^ ((M : ℕ) + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (2 * Real.exp (-(A_exp - 1))) := by
        refine mul_le_mul_of_nonneg_left (hgeom_sum (Real.exp_pos _).le ?_) (by norm_num)
        calc Real.exp (-(A_exp - 1)) ≤ Real.exp (-(26 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 / 2 := hexp_neg26.trans (by norm_num)
    _ ≤ 8 * (Real.exp (-(26 : ℝ)) * δ) := by
        have h1 : Real.exp (-(A_exp - 1)) ≤ Real.exp (-(26 : ℝ)) * δ := by
          calc Real.exp (-(A_exp - 1)) ≤ Real.exp (-(26 : ℝ) - Real.log (1 / δ)) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp (-(26 : ℝ)) * δ := by
                rw [sub_eq_add_neg, Real.exp_add]
                congr 1
                rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ0), one_div, inv_inv]
        linarith
    _ ≤ δ / 3 := by
        have := mul_le_mul_of_nonneg_right hexp_neg26 hδ0.le
        linarith

/-- Explicit-constant form of Lemma 3.5(1) (`C = 300000000000`). -/
theorem denseJL_isColumnPCP_explicit {n d k m : ℕ} (hk : 1 ≤ k) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hm : (300000000000 : ℝ) * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (m : ℝ))
    (A : Matrix (Fin n) (Fin d) ℝ) :
    1 - δ ≤ (denseJLMeasure m n).real { S | IsColumnPCP A ε 0 k S } := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have hm_ge1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by
      have hnum : (300000000000 : ℝ) * 1 / (1 / 2 : ℝ) ^ 2 ≤ (m : ℝ) := by
        calc (300000000000 : ℝ) * 1 / (1 / 2 : ℝ) ^ 2
            ≤ (300000000000 : ℝ) * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2 := by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              gcongr
              linarith
          _ ≤ (m : ℝ) := hm
      linarith
    exact_mod_cast h1
  obtain ⟨h, U_H, A_H, A_T, Z, hh, hA, hUH_orth, hUH_AH, _hUH_AT, hAH_AT, hAT_frob, hAT_op,
    hAT_zero, hZ_op, hZ_frob, hZ1, hZ2⟩ := exists_headTail_split hk A
  let R := rankKResidualSq A k
  have hR_nn : 0 ≤ R := rankKResidualSq_nonneg A k
  obtain ⟨U, V, σ, B, eB, τ, hU_orth, hV_orth, hZ_eq, hσ_nn, hσ_le1, hB_disj, hB_cover, hB_card,
    hτ_nn, hτ_ge, hτ_sum⟩ := exists_dyadic_svd_partition hk Z hZ_op hZ_frob
  let p := min n (h + d)
  let η : ℝ := ε / 12
  let c₁ : ℝ := 1 / 60
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  let Small : Finset (Fin p) :=
    Finset.univ.filter fun j : Fin p ↦ c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) ≤ 1
  let Large : Finset (Fin p) :=
    Finset.univ.filter fun j : Fin p ↦ 1 < c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ))
  -- Choose `1/4`-nets `netB j` of `S^{|B j|-1}` with `|netB j| ≤ 9^{|B j|}`.
  classical
  have hnet_ex := fun j : Fin p ↦
    exists_sphere_net_card_le (B j).card (η := (1 / 4 : ℝ≥0)) (by norm_num)
  let netB : ∀ j : Fin p, Finset (EuclideanSpace ℝ (Fin (B j).card)) :=
    fun j ↦ Classical.choose (hnet_ex j)
  have hnet_sub : ∀ j, ∀ x ∈ netB j, ‖x‖ = 1 := fun j x hx ↦
    mem_sphere_zero_iff_norm.mp ((Classical.choose_spec (hnet_ex j)).1 hx)
  have hnet_cov : ∀ j, ∀ x : EuclideanSpace ℝ (Fin (B j).card), ‖x‖ = 1 →
      ∃ x₀ ∈ netB j, ‖x - x₀‖ ≤ 1 / 4 := fun j x hx ↦ by
    obtain ⟨x₀, hx₀, hed⟩ :=
      (Classical.choose_spec (hnet_ex j)).2.1 (mem_sphere_zero_iff_norm.mpr hx)
    refine ⟨x₀, hx₀, ?_⟩
    rw [← dist_eq_norm]
    have h1 : ENNReal.ofReal (dist x x₀) ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by simpa [edist_dist] using hed
    have h2 := ENNReal.toReal_mono ENNReal.coe_ne_top h1
    simpa [ENNReal.toReal_ofReal dist_nonneg] using h2
  have hnet_card : ∀ j : Fin p, ((netB j).card : ℝ) ≤ (9 : ℝ) ^ (B j).card := fun j ↦ by
    have h := (Classical.choose_spec (hnet_ex j)).2.2
    have h9 : (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) ^ (B j).card = (9 : ℝ) ^ (B j).card := by
      congr 1; norm_num
    exact h.trans_eq h9
  -- Define bad events directly on `Matrix (Fin m) (Fin n) ℝ`.
  let uOf : ∀ j : Fin p, EuclideanSpace ℝ (Fin (B j).card) → EuclideanSpace ℝ (Fin n) :=
    fun j x ↦ Matrix.toEuclideanLin (colSubmatrix U (eB j)) x
  let BadSmallPair : Fin p → Fin p → Set (Matrix (Fin m) (Fin n) ℝ) := fun j l ↦
    ⋃ x ∈ netB j, ⋃ y ∈ netB l,
      { S | (c₁ * η * Real.sqrt ((2 : ℝ) ^ (max (j : ℕ) (l : ℕ)))) / 2 <
        |⟪WithLp.toLp 2 (S *ᵥ (uOf j x).ofLp), WithLp.toLp 2 (S *ᵥ (uOf l y).ofLp)⟫ -
          ⟪uOf j x, uOf l y⟫| }
  let BadSmall : Set (Matrix (Fin m) (Fin n) ℝ) := ⋃ j ∈ Small, ⋃ l ∈ Small, BadSmallPair j l
  let BadLargeBlk : Fin p → Set (Matrix (Fin m) (Fin n) ℝ) := fun l ↦
    ⋃ y ∈ netB l,
      { S | (c₁ * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ))) ^ 2 <
        |⟪WithLp.toLp 2 (S *ᵥ (uOf l y).ofLp), WithLp.toLp 2 (S *ᵥ (uOf l y).ofLp)⟫ -
          ⟪uOf l y, uOf l y⟫| }
  let BadLarge : Set (Matrix (Fin m) (Fin n) ℝ) := ⋃ l ∈ Large, BadLargeBlk l
  let BadTail : Set (Matrix (Fin m) (Fin n) ℝ) :=
    { S | open scoped Matrix.Norms.Frobenius in (ε / 4) * R < |‖S * A_T‖ ^ 2 - ‖A_T‖ ^ 2| }
  let Bad : Set (Matrix (Fin m) (Fin n) ℝ) := (BadSmall ∪ BadLarge) ∪ BadTail
  -- Measurability of `Bad` on `Matrix (Fin m) (Fin n) ℝ`.
  have hmeas_inner : ∀ u v : EuclideanSpace ℝ (Fin n),
      Measurable fun S : Matrix (Fin m) (Fin n) ℝ ↦
        |⟪WithLp.toLp 2 (S *ᵥ u.ofLp), WithLp.toLp 2 (S *ᵥ v.ofLp)⟫ - ⟪u, v⟫| := by
    intro u v
    have hmul : ∀ w : EuclideanSpace ℝ (Fin n), ∀ r : Fin m,
        Measurable fun S : Matrix (Fin m) (Fin n) ℝ ↦ (S *ᵥ w.ofLp) r := fun w r ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((show Measurable fun S : Matrix (Fin m) (Fin n) ℝ ↦ S r i from
          (measurable_pi_apply i).comp (measurable_pi_apply r))).mul measurable_const
    have hip : Measurable fun S : Matrix (Fin m) (Fin n) ℝ ↦
        ⟪WithLp.toLp 2 (S *ᵥ u.ofLp), WithLp.toLp 2 (S *ᵥ v.ofLp)⟫ := by
      have heq : (fun S : Matrix (Fin m) (Fin n) ℝ ↦
          ⟪WithLp.toLp 2 (S *ᵥ u.ofLp), WithLp.toLp 2 (S *ᵥ v.ofLp)⟫) =
          fun S ↦ ∑ r : Fin m, (S *ᵥ v.ofLp) r * (S *ᵥ u.ofLp) r := by
        ext S; rw [PiLp.inner_apply]; simp [RCLike.inner_apply]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun r _ ↦ (hmul v r).mul (hmul u r)
    exact continuous_abs.measurable.comp (hip.sub measurable_const)
  have hBadSmall_meas : MeasurableSet BadSmall :=
    Finset.measurableSet_biUnion Small fun j _ ↦ Finset.measurableSet_biUnion Small fun l _ ↦
      Finset.measurableSet_biUnion (netB j) fun x _ ↦ Finset.measurableSet_biUnion (netB l)
        fun y _ ↦ measurableSet_lt measurable_const (hmeas_inner (uOf j x) (uOf l y))
  have hBadLarge_meas : MeasurableSet BadLarge :=
    Finset.measurableSet_biUnion Large fun l _ ↦ Finset.measurableSet_biUnion (netB l) fun y _ ↦
      measurableSet_lt measurable_const (hmeas_inner (uOf l y) (uOf l y))
  have hBadTail_meas : MeasurableSet BadTail := by
    have hfrob_meas : Measurable fun S : Matrix (Fin m) (Fin n) ℝ ↦
        open scoped Matrix.Norms.Frobenius in |‖S * A_T‖ ^ 2 - ‖A_T‖ ^ 2| := by
      have hsq : (fun S : Matrix (Fin m) (Fin n) ℝ ↦ open scoped Matrix.Norms.Frobenius in
          ‖S * A_T‖ ^ 2) = fun S ↦ ∑ r : Fin m, ∑ c : Fin d, ((S * A_T) r c) ^ 2 := by
        ext S; exact frobenius_norm_sq_eq_sum_sq (S * A_T)
      have hm_sq : Measurable fun S : Matrix (Fin m) (Fin n) ℝ ↦
          open scoped Matrix.Norms.Frobenius in ‖S * A_T‖ ^ 2 := by
        rw [hsq]
        refine Finset.measurable_sum Finset.univ fun r _ ↦
          Finset.measurable_sum Finset.univ fun c _ ↦ ?_
        simp only [Matrix.mul_apply]
        exact (Finset.measurable_sum Finset.univ fun i _ ↦
          ((show Measurable fun S : Matrix (Fin m) (Fin n) ℝ ↦ S r i from
            (measurable_pi_apply i).comp (measurable_pi_apply r))).mul measurable_const).pow_const 2
      exact continuous_abs.measurable.comp (hm_sq.sub measurable_const)
    exact measurableSet_lt measurable_const hfrob_meas
  have hBad_meas : MeasurableSet Bad := (hBadSmall_meas.union hBadLarge_meas).union hBadTail_meas
  -- Deterministic implication: `S ∉ Bad → IsColumnPCP A ε 0 k S`.
  have hGood_sub : Badᶜ ⊆ { S | IsColumnPCP A ε 0 k S } := by
    intro S hS
    have hnotS : S ∉ BadSmall := fun h ↦ hS (Or.inl (Or.inl h))
    have hnotL : S ∉ BadLarge := fun h ↦ hS (Or.inl (Or.inr h))
    have hnotT : S ∉ BadTail := fun h ↦ hS (Or.inr h)
    have hSmall_op : ∀ j l : Fin p,
        c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) ≤ 1 →
        c₁ * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ)) ≤ 1 →
        spectralOpNorm ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) * colSubmatrix U (eB l)) ≤
          c₁ * η * Real.sqrt ((2 : ℝ) ^ (max (j : ℕ) (l : ℕ))) := by
      intro j l hjS hlS
      refine spectralOpNorm_le_of_quarter_nets _ (hnet_sub j) (hnet_sub l)
        (hnet_cov j) (hnet_cov l) (by positivity) fun x hx y hy ↦ ?_
      have hpt : |⟪WithLp.toLp 2 (S *ᵥ (uOf j x).ofLp), WithLp.toLp 2 (S *ᵥ (uOf l y).ofLp)⟫ -
          ⟪uOf j x, uOf l y⟫| ≤ (c₁ * η * Real.sqrt ((2 : ℝ) ^ (max (j : ℕ) (l : ℕ)))) / 2 := by
        by_contra hlt
        push Not at hlt
        exact hnotS (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩)
          (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlS⟩)
            (Set.mem_biUnion hx (Set.mem_biUnion hy hlt))))
      have heq : ⟪x, Matrix.toEuclideanLin
          ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) * colSubmatrix U (eB l)) y⟫ =
          ⟪WithLp.toLp 2 (S *ᵥ (uOf j x).ofLp), WithLp.toLp 2 (S *ᵥ (uOf l y).ofLp)⟫ -
            ⟪uOf j x, uOf l y⟫ := by
        have hcomp : Matrix.toEuclideanLin
            ((colSubmatrix U (eB j))ᵀ * (Sᵀ * S - 1) * colSubmatrix U (eB l)) y =
            Matrix.toEuclideanLin (colSubmatrix U (eB j))ᵀ
              (Matrix.toEuclideanLin (Sᵀ * S - 1) (uOf l y)) := by
          ext a; simp [uOf, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
        have haU := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (colSubmatrix U (eB j))
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at haU
        rw [hcomp, haU, LinearMap.adjoint_inner_right]
        have hsub : Matrix.toEuclideanLin (Sᵀ * S - 1) (uOf l y) =
            Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S (uOf l y)) - uOf l y := by
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        have haS := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at haS
        rw [hsub, inner_sub_right, haS, LinearMap.adjoint_inner_right]
        rfl
      rwa [heq]
    have hLarge_op : ∀ l : Fin p, 1 < c₁ * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ)) →
        spectralOpNorm (S * colSubmatrix U (eB l)) ≤
          2 * (c₁ * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ))) := by
      intro l hlL
      let tl := c₁ * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ))
      have h1 := spectralOpNorm_le_of_quarter_net_right (S * colSubmatrix U (eB l))
        (hnet_cov l) (B := (3 / 2 : ℝ) * tl) (by positivity) fun y hy ↦ by
        have hpt : |⟪WithLp.toLp 2 (S *ᵥ (uOf l y).ofLp), WithLp.toLp 2 (S *ᵥ (uOf l y).ofLp)⟫ -
            ⟪uOf l y, uOf l y⟫| ≤ tl ^ 2 := by
          by_contra hlt
          push Not at hlt
          exact hnotL (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlL⟩)
            (Set.mem_biUnion hy hlt))
        have hu1 : ‖uOf l y‖ = 1 := by
          rw [colSubmatrix_norm_eq hU_orth, hnet_sub l y hy]
        have hsq_eq : ⟪WithLp.toLp 2 (S *ᵥ (uOf l y).ofLp), WithLp.toLp 2 (S *ᵥ (uOf l y).ofLp)⟫ =
            ‖Matrix.toEuclideanLin (S * colSubmatrix U (eB l)) y‖ ^ 2 := by
          rw [real_inner_self_eq_norm_sq]
          congr 2; ext i
          simp [uOf, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hsq_eq, real_inner_self_eq_norm_sq, hu1, one_pow] at hpt
        have hle :
            ‖Matrix.toEuclideanLin (S * colSubmatrix U (eB l)) y‖ ^ 2 ≤ ((3 / 2 : ℝ) * tl) ^ 2 := by
          have := (abs_le.mp hpt).2
          nlinarith
        nlinarith [norm_nonneg (Matrix.toEuclideanLin (S * colSubmatrix U (eB l)) y)]
      have h2 : (4 / 3 : ℝ) * ((3 / 2 : ℝ) * tl) = 2 * tl := by ring
      linarith
    have hD_op := dyadic_block_opNorm_le S U hU_orth σ hσ_nn hσ_le1 B hB_disj hB_cover eB τ hτ_nn
      hτ_ge hτ_sum hη0 hη1 hSmall_op hLarge_op
    have hZ_op_bd : spectralOpNorm (Zᵀ * (Sᵀ * S - 1) * Z) ≤ ε / 12 := by
      have hV_op : spectralOpNorm V ≤ 1 := by
        rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
        change ‖Matrix.toEuclideanLin V x‖ ≤ 1 * ‖x‖
        have hsq : ‖Matrix.toEuclideanLin V x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint V
          rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
          rw [← LinearMap.adjoint_inner_right, ← hadj]
          have hcomp : Matrix.toEuclideanLin Vᵀ (Matrix.toEuclideanLin V x) = x := by
            have h1 : Matrix.toEuclideanLin Vᵀ (Matrix.toEuclideanLin V x) =
                Matrix.toEuclideanLin (Vᵀ * V) x := by
              ext a; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
            rw [h1, hV_orth]
            ext a; simp [Matrix.toEuclideanLin]
          rw [hcomp]
        nlinarith [norm_nonneg (Matrix.toEuclideanLin V x), norm_nonneg x]
      have hfac : Zᵀ * (Sᵀ * S - 1) * Z =
          V * (Matrix.diagonal σ * Uᵀ * (Sᵀ * S - 1) * U * Matrix.diagonal σ) * Vᵀ := by
        rw [hZ_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose]
        simp only [Matrix.mul_assoc]
      rw [hfac]
      calc spectralOpNorm (V * (Matrix.diagonal σ * Uᵀ * (Sᵀ * S - 1) * U * Matrix.diagonal σ) * Vᵀ)
          ≤ spectralOpNorm (V * (Matrix.diagonal σ * Uᵀ * (Sᵀ * S - 1) * U * Matrix.diagonal σ)) *
              spectralOpNorm Vᵀ := spectralOpNorm_mul_le _ _
        _ ≤ (spectralOpNorm V *
              spectralOpNorm (Matrix.diagonal σ * Uᵀ * (Sᵀ * S - 1) * U * Matrix.diagonal σ)) *
              spectralOpNorm V := by
            rw [spectralOpNorm_transpose]
            exact mul_le_mul_of_nonneg_right (spectralOpNorm_mul_le _ _) (spectralOpNorm_nonneg V)
        _ ≤ (1 * η) * 1 := by
            have h1 := mul_le_mul hV_op hD_op (spectralOpNorm_nonneg _) zero_le_one
            exact mul_le_mul h1 hV_op (spectralOpNorm_nonneg V) (by positivity)
        _ = ε / 12 := by simp [η]
    have hTail_bd : open scoped Matrix.Norms.Frobenius in
        |‖S * A_T‖ ^ 2 - ‖A_T‖ ^ 2| ≤ (ε / 4) * R := not_lt.mp hnotT
    exact isColumnPCP_of_stableRank_and_tailFrob hk hε0.le hh hA hUH_orth hUH_AH hAH_AT hAT_zero
      hZ1 hZ2 hZ_op_bd hTail_bd
  -- Bound `(denseJLMeasure m n).real Bad ≤ δ` via union bound and geometric series.
  let P := Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.rademacherMeasure
  let A_exp : ℝ := (m : ℝ) * ε ^ 2 / 6635520000 - 18 * (k : ℝ)
  have hA_ge : 27 + 45 * Real.log (1 / δ) ≤ A_exp := by
    have h1 : 45 * ((k : ℝ) + Real.log (1 / δ)) ≤ (m : ℝ) * ε ^ 2 / 6635520000 := by
      have hm' : 300000000000 * ((k : ℝ) + Real.log (1 / δ)) ≤ (m : ℝ) * ε ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hε0)).mp hm
      linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [A_exp]; linarith
  have hlog9 : Real.log 9 ≤ 3 := by
    have h1 : (9 : ℝ) ≤ Real.exp 3 := by
      have he : (7 / 4 : ℝ) ≤ Real.exp (3 / 4) := by
        simpa [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] using Real.add_one_le_exp (3 / 4 : ℝ)
      have hpow : (7 / 4 : ℝ) ^ 4 ≤ Real.exp (3 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
      rw [← Real.exp_nat_mul] at hpow
      have h3 : (4 : ℕ) * (3 / 4 : ℝ) = 3 := by norm_num
      rw [h3] at hpow
      linarith [show (9 : ℝ) ≤ (7 / 4 : ℝ) ^ 4 by norm_num]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have hexp_neg26 : Real.exp (-(26 : ℝ)) ≤ 1 / 27 := exp_neg_26_le
  have htail_le : (denseJLMeasure m n).real BadTail ≤ δ / 3 := by
    have hmap : (denseJLMeasure m n).real BadTail =
        P.real (denseJLMatrix m n ⁻¹' BadTail) := by
      rw [Measure.real, Measure.real, denseJLMeasure_eq_map,
        Measure.map_apply (measurable_denseJLMatrix m n) hBadTail_meas]
    rw [hmap]
    refine (denseJL_tailFrob_bound hm_ge1 hk A_T hR_nn hε0 hε1 hAT_frob hAT_op).trans ?_
    have hexp_le : -((m : ℝ) * (k : ℝ) * ε ^ 2 / 51200) ≤ -(26 + Real.log (1 / δ)) := by
      have hm' : 300000000000 * ((k : ℝ) + Real.log (1 / δ)) ≤ (m : ℝ) * ε ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hε0)).mp hm
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : (m : ℝ) * ε ^ 2 ≤ (m : ℝ) * (k : ℝ) * ε ^ 2 := by nlinarith
      linarith
    calc 2 * Real.exp (-((m : ℝ) * (k : ℝ) * ε ^ 2 / 51200))
        ≤ 2 * Real.exp (-(26 + Real.log (1 / δ))) := by gcongr
      _ = 2 * Real.exp (-(26 : ℝ)) * δ := by
          rw [neg_add, Real.exp_add, mul_assoc]
          congr 2
          rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ0), one_div, inv_inv]
      _ ≤ 2 * (1 / 27) * δ := by gcongr
      _ ≤ δ / 3 := by linarith
  have hlarge_le : (denseJLMeasure m n).real BadLarge ≤ δ / 3 := by
    have hmap : (denseJLMeasure m n).real BadLarge =
        P.real (denseJLMatrix m n ⁻¹' BadLarge) := by
      rw [Measure.real, Measure.real, denseJLMeasure_eq_map,
        Measure.map_apply (measurable_denseJLMatrix m n) hBadLarge_meas]
    rw [hmap]
    have hunion1 : P.real (denseJLMatrix m n ⁻¹' BadLarge) ≤
        ∑ l ∈ Large, P.real (denseJLMatrix m n ⁻¹' BadLargeBlk l) := by
      rw [Set.preimage_iUnion₂]
      exact measureReal_biUnion_finset_le _ _
    have hblk : ∀ l ∈ Large, P.real (denseJLMatrix m n ⁻¹' BadLargeBlk l) ≤
        2 * Real.exp (-(A_exp * (2 : ℝ) ^ (l : ℕ))) := by
      intro l hl
      have hl_gt : 1 < c₁ * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ)) := (Finset.mem_filter.mp hl).2
      have hu1 : P.real (denseJLMatrix m n ⁻¹' BadLargeBlk l) ≤
          ∑ y ∈ netB l, 2 * Real.exp (-((m : ℝ) * ε ^ 2 * (2 : ℝ) ^ (l : ℕ) / 6635520000)) := by
        rw [Set.preimage_iUnion₂]
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
        have hbd := denseJL_bilinear_tail hm_ge1 (uOf l y) (uOf l y)
          (by rw [colSubmatrix_norm_eq hU_orth, hnet_sub l y hy])
          (by rw [colSubmatrix_norm_eq hU_orth, hnet_sub l y hy])
          (t := (c₁ * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ))) ^ 2) (by positivity)
        refine hbd.trans ?_
        set uL := c₁ * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ))
        have huL_ge1 : 1 ≤ uL ^ 2 := one_le_pow₀ hl_gt.le
        have hmin : min ((uL ^ 2) ^ 2) (uL ^ 2) = uL ^ 2 :=
          min_eq_right (le_mul_of_one_le_left (sq_nonneg uL) huL_ge1 |>.trans_eq (sq _).symm)
        rw [hmin]
        have hsq : uL ^ 2 = ε ^ 2 * (2 : ℝ) ^ (l : ℕ) / 518400 := by
          dsimp [uL, c₁, η]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hsq]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have hq : -(1 / 3200 : ℝ) * ((m : ℝ) * (ε ^ 2 * (2 : ℝ) ^ (l : ℕ) / 518400)) =
            -(4 * ((m : ℝ) * ε ^ 2 * (2 : ℝ) ^ (l : ℕ) / 6635520000)) := by ring
        rw [hq]
        have hnn : 0 ≤ (m : ℝ) * ε ^ 2 * (2 : ℝ) ^ (l : ℕ) / 6635520000 := by positivity
        linarith
      calc P.real (denseJLMatrix m n ⁻¹' BadLargeBlk l)
          ≤ ((netB l).card : ℝ) *
              (2 * Real.exp (-((m : ℝ) * ε ^ 2 * (2 : ℝ) ^ (l : ℕ) / 6635520000))) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using hu1
        _ ≤ Real.exp (18 * (k : ℝ) * (2 : ℝ) ^ (l : ℕ)) *
              (2 * Real.exp (-((m : ℝ) * ε ^ 2 * (2 : ℝ) ^ (l : ℕ) / 6635520000))) := by
            have hnc : ((netB l).card : ℝ) ≤ Real.exp (18 * (k : ℝ) * (2 : ℝ) ^ (l : ℕ)) := by
              calc ((netB l).card : ℝ) ≤ (9 : ℝ) ^ (B l).card := hnet_card l
                _ ≤ (9 : ℝ) ^ (2 ^ (l : ℕ) * (3 * k)) :=
                    pow_le_pow_right₀ (by norm_num) (hB_card l)
                _ = Real.exp (((2 ^ (l : ℕ) * (3 * k) : ℕ) : ℝ) * Real.log 9) := by
                    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
                _ ≤ Real.exp (18 * (k : ℝ) * (2 : ℝ) ^ (l : ℕ)) := by
                    apply Real.exp_le_exp.mpr
                    push_cast
                    have h9 := mul_le_mul_of_nonneg_left hlog9
                      (show (0 : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) * (3 * (k : ℝ)) by positivity)
                    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) * (k : ℝ) by positivity]
            exact mul_le_mul_of_nonneg_right hnc (by positivity)
        _ = 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (l : ℕ))) := by
            rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
            congr 2; dsimp [A_exp]; ring
    calc P.real (denseJLMatrix m n ⁻¹' BadLarge)
        ≤ ∑ l ∈ Large, 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (l : ℕ))) :=
          hunion1.trans (Finset.sum_le_sum hblk)
      _ ≤ ∑ l : Fin p, 2 * Real.exp (-(A_exp * (2 : ℝ) ^ (l : ℕ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Large) fun _ _ _ ↦ by positivity
      _ ≤ δ / 3 := denseJL_large_sum_le hδ0 hδ1 hA_ge
  have hsmall_le : (denseJLMeasure m n).real BadSmall ≤ δ / 3 := by
    have hmap : (denseJLMeasure m n).real BadSmall =
        P.real (denseJLMatrix m n ⁻¹' BadSmall) := by
      rw [Measure.real, Measure.real, denseJLMeasure_eq_map,
        Measure.map_apply (measurable_denseJLMatrix m n) hBadSmall_meas]
    rw [hmap]
    have hunion1 : P.real (denseJLMatrix m n ⁻¹' BadSmall) ≤
        ∑ j ∈ Small, ∑ l ∈ Small, P.real (denseJLMatrix m n ⁻¹' BadSmallPair j l) := by
      rw [Set.preimage_iUnion₂]
      refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [Set.preimage_iUnion₂]
      exact measureReal_biUnion_finset_le _ _
    have hpair : ∀ j ∈ Small, ∀ l ∈ Small,
        P.real (denseJLMatrix m n ⁻¹' BadSmallPair j l) ≤
          2 * Real.exp (-(A_exp * (2 : ℝ) ^ (max (j : ℕ) (l : ℕ)))) := by
      intro j hj l hl
      have hj_le : c₁ * η * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) ≤ 1 := (Finset.mem_filter.mp hj).2
      have hl_le : c₁ * η * Real.sqrt ((2 : ℝ) ^ (l : ℕ)) ≤ 1 := (Finset.mem_filter.mp hl).2
      have hmax_le : c₁ * η * Real.sqrt ((2 : ℝ) ^ (max (j : ℕ) (l : ℕ))) ≤ 1 := by
        rcases le_total (j : ℕ) (l : ℕ) with hjl | hlj
        · rwa [max_eq_right hjl]
        · rwa [max_eq_left hlj]
      let M := max (j : ℕ) (l : ℕ)
      have hu2 : P.real (denseJLMatrix m n ⁻¹' BadSmallPair j l) ≤
          ∑ x ∈ netB j, ∑ y ∈ netB l,
            2 * Real.exp (-((m : ℝ) * ε ^ 2 * (2 : ℝ) ^ M / 6635520000)) := by
        rw [Set.preimage_iUnion₂]
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
        rw [Set.preimage_iUnion₂]
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
        have hbd := denseJL_bilinear_tail hm_ge1 (uOf j x) (uOf l y)
          (by rw [colSubmatrix_norm_eq hU_orth, hnet_sub j x hx])
          (by rw [colSubmatrix_norm_eq hU_orth, hnet_sub l y hy])
          (t := (c₁ * η * Real.sqrt ((2 : ℝ) ^ M)) / 2) (by positivity)
        refine hbd.trans ?_
        set uS := (c₁ * η * Real.sqrt ((2 : ℝ) ^ M)) / 2
        have huS_nn : 0 ≤ uS := by positivity
        have huS_le1 : uS ≤ 1 :=
          (div_le_self (by positivity) (by norm_num)).trans hmax_le
        have hmin : min (uS ^ 2) uS = uS ^ 2 :=
          min_eq_left (by rw [sq]; exact mul_le_of_le_one_left huS_nn huS_le1)
        rw [hmin]
        have hsq : uS ^ 2 = ε ^ 2 * (2 : ℝ) ^ M / 2073600 := by
          dsimp [uS, c₁, η]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hsq]
        have hcalc : -(1 / 3200 : ℝ) * ((m : ℝ) * (ε ^ 2 * (2 : ℝ) ^ M / 2073600)) =
            -((m : ℝ) * ε ^ 2 * (2 : ℝ) ^ M / 6635520000) := by ring
        rw [hcalc]
      have hcard_prod : ((netB j).card : ℝ) * ((netB l).card : ℝ) ≤
          Real.exp (18 * (k : ℝ) * (2 : ℝ) ^ M) := by
        calc ((netB j).card : ℝ) * ((netB l).card : ℝ)
            ≤ (9 : ℝ) ^ (B j).card * (9 : ℝ) ^ (B l).card :=
              mul_le_mul (hnet_card j) (hnet_card l) (Nat.cast_nonneg _) (by positivity)
          _ = (9 : ℝ) ^ ((B j).card + (B l).card) := (pow_add 9 _ _).symm
          _ ≤ (9 : ℝ) ^ (2 ^ M * (6 * k)) := by
              refine pow_le_pow_right₀ (by norm_num) ?_
              have h1 : (B j).card ≤ 2 ^ M * (3 * k) :=
                (hB_card j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
                  (le_max_left _ _)))
              have h2 : (B l).card ≤ 2 ^ M * (3 * k) :=
                (hB_card l).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
                  (le_max_right _ _)))
              calc (B j).card + (B l).card
                  ≤ 2 ^ M * (3 * k) + 2 ^ M * (3 * k) := Nat.add_le_add h1 h2
                _ = 2 ^ M * (6 * k) := by ring
          _ = Real.exp (((2 ^ M * (6 * k) : ℕ) : ℝ) * Real.log 9) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
          _ ≤ Real.exp (18 * (k : ℝ) * (2 : ℝ) ^ M) := by
              apply Real.exp_le_exp.mpr
              push_cast
              have h9 := mul_le_mul_of_nonneg_left hlog9
                (show (0 : ℝ) ≤ (2 : ℝ) ^ M * (6 * (k : ℝ)) by positivity)
              linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ M * (k : ℝ) by positivity]
      calc P.real (denseJLMatrix m n ⁻¹' BadSmallPair j l)
          ≤ ((netB j).card : ℝ) * ((netB l).card : ℝ) *
              (2 * Real.exp (-((m : ℝ) * ε ^ 2 * (2 : ℝ) ^ M / 6635520000))) := by
            simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hu2
        _ ≤ Real.exp (18 * (k : ℝ) * (2 : ℝ) ^ M) *
              (2 * Real.exp (-((m : ℝ) * ε ^ 2 * (2 : ℝ) ^ M / 6635520000))) :=
            mul_le_mul_of_nonneg_right hcard_prod (by positivity)
        _ = 2 * Real.exp (-(A_exp * (2 : ℝ) ^ M)) := by
            rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
            congr 2; dsimp [A_exp]; ring
    calc P.real (denseJLMatrix m n ⁻¹' BadSmall)
        ≤ ∑ j ∈ Small, ∑ l ∈ Small,
            2 * Real.exp (-(A_exp * (2 : ℝ) ^ (max (j : ℕ) (l : ℕ)))) :=
          hunion1.trans (Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun l hl ↦ hpair j hj l hl)
      _ ≤ ∑ j : Fin p, ∑ l : Fin p,
            2 * Real.exp (-(A_exp * (2 : ℝ) ^ (max (j : ℕ) (l : ℕ)))) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Small) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by positivity).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ Small) fun _ _ _ ↦ by positivity)
      _ ≤ δ / 3 := denseJL_small_sum_le hδ0 hδ1 hA_ge
  have hBad_le : (denseJLMeasure m n).real Bad ≤ δ := by
    have h1 := measureReal_union_le (μ := denseJLMeasure m n) (BadSmall ∪ BadLarge) BadTail
    have h2 := measureReal_union_le (μ := denseJLMeasure m n) BadSmall BadLarge
    linarith
  have hcompl : 1 - δ ≤ (denseJLMeasure m n).real Badᶜ := by
    rw [probReal_compl_eq_one_sub hBad_meas]; linarith
  exact hcompl.trans (measureReal_mono hGood_sub)

/-- **Lemma 3.5(1)** (`lem:pcps`, dense JL / Rademacher PCP):
There exists an absolute constant `C > 0` such that for all `n d k m : ℕ` (`1 ≤ k`),
`0 < ε ≤ 1 / 2`, `0 < δ ≤ 1 / 2`, and `m ≥ C * (k + log(1 / δ)) / ε^2`, a dense Rademacher JL
matrix `S ~ denseJLMeasure m n` is an `(ε, 0, k)`-column PCP of any fixed
`A : Matrix (Fin n) (Fin d) ℝ` with probability at least `1 - δ`. -/
theorem denseJL_isColumnPCP :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n d k m : ℕ}, 1 ≤ k → ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
        C * ((k : ℝ) + Real.log (1 / δ)) / ε ^ 2 ≤ (m : ℝ) →
        ∀ A : Matrix (Fin n) (Fin d) ℝ,
          1 - δ ≤ (denseJLMeasure m n).real { S | IsColumnPCP A ε 0 k S } :=
  ⟨300000000000, by positivity,
    fun {_ _ _ _} hk {_ _} hε0 hε1 hδ0 hδ1 hm A ↦
      denseJL_isColumnPCP_explicit hk hε0 hε1 hδ0 hδ1 hm A⟩

end Papers.arxiv_2408_08494
