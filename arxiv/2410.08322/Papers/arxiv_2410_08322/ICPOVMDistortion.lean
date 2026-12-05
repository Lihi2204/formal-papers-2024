module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krumnow, Zoltán Zimborás, Jens
   Eisert, "Extendibility of fermionic states and rigorous ground state approximations of
   interacting fermionic systems", arXiv:2410.08322 (v1), https://arxiv.org/abs/2410.08322.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08322.ICPOVM

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Informationally Complete 4-Design POVM One-Sided and Two-Sided Distortion Bounds

Construction under standard Lean axioms of a finite informationally complete POVM with at most
`|S| ^ 8` outcomes from a Carathéodory-pruned complex spherical 4-design, together with the
elementary Berger fourth-moment inequality and simultaneous one-sided quantum-classical
(`3 * √(|S| * (|S| + 1))`) and two-sided classical-classical (`9 * (|S| + 1)`) trace-norm
distortion bounds (`arXiv:2410.08322v1`).

## Main declarations

* `Papers.arxiv_2410_08322.exists_spherical_four_design_le_pow_eight`: existence of a complex
  spherical 4-design on `ℂ^S` with `1 ≤ R ≤ |S| ^ 8` outcomes via real Hermitian dimension
  pruning.
* `Papers.arxiv_2410_08322.icOneSidedBlock`: post-measurement operator block
  `(ξ * (1 ⊗ₖ M r)).partialTraceRight` on the first subsystem when the second subsystem is
  measured by `M`.
* `Papers.arxiv_2410_08322.icTwoSidedProb`: real expectation `Re Tr((M r₁ ⊗ₖ M r₂) * ξ)` under
  local product measurements `M ⊗ M`.
* `Papers.arxiv_2410_08322.exists_icPOVM_distortion`: existence of a finite POVM `M` on `ℂ^S`
  with `1 ≤ R ≤ |S| ^ 8` outcomes satisfying both the one-sided `3 * √(|S| * (|S| + 1))` and
  two-sided `9 * (|S| + 1)` trace-norm distortion bounds on zero-marginal Hermitian operators.
* `Papers.arxiv_2410_08322.oneSided_distortion_le_sqrt_two`,
  `Papers.arxiv_2410_08322.oneSided_distortion_le_sqrt_three_halves`,
  `Papers.arxiv_2410_08322.twoSided_distortion_le_eighteen`,
  `Papers.arxiv_2410_08322.twoSided_distortion_le_twentySeven_div_two`: linear dimension upper
  bounds for `1 ≤ d` and `2 ≤ d`.

## Source correspondence

* Section `sec:spin_star`, Section `sec:Special case: complete bipartite graphs`, and the proofs
  of `thm:special_distinguish_psa` and `thm:gen_distinguish_psa` in `arXiv:2410.08322v1` (proving
  from scratch the `k = 1, 2` informational completeness distortion bounds and `≤ d ^ 8` outcome
  bound of Brandão and Harrow, *Commun. Math. Phys.* **346** (2016), 397–434, Lemma 14).

## Formalization notes

None.
-/

public section
noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder BigOperators

namespace Papers.arxiv_2410_08322

/-! ### 1. Carathéodory Pruning of Spherical 4-Designs to `R ≤ |S| ^ 8` Outcomes -/

private lemma pureTensorPow_isHermitian {D : Type*} (v : D → ℂ) (m : ℕ) :
    (pureTensorPow v m).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pureTensorPow_apply, star_prod, star_mul', star_star]
  exact Finset.prod_congr rfl fun i _ ↦ mul_comm _ _

private lemma trace_pureTensorPow_of_norm_sq_eq_one {D : Type*} [Fintype D] {v : D → ℂ}
    (hv : ∑ a : D, ‖v a‖ ^ 2 = 1) (m : ℕ) :
    (pureTensorPow v m).trace = 1 := by
  rw [pureTensorPow_def, Matrix.trace_piKronecker]
  exact Finset.prod_eq_one fun _ _ ↦ by rw [trace_pureState, hv, Complex.ofReal_one]

private def encodeHerm {α : Type*} {N : ℕ} (e : α ≃ Fin N) (H : Matrix α α ℂ) :
    Fin N × Fin N → ℝ :=
  fun p ↦
    if p.1 < p.2 then (H (e.symm p.1) (e.symm p.2)).re
    else if p.2 < p.1 then (H (e.symm p.2) (e.symm p.1)).im
    else (H (e.symm p.1) (e.symm p.1)).re

private lemma sum_smul_eq_zero_of_encodeHerm {α : Type*} {N R : ℕ} (e : α ≃ Fin N)
    {H : Fin R → Matrix α α ℂ} (hH : ∀ r, (H r).IsHermitian) {c : Fin R → ℝ}
    (hsum : ∑ r : Fin R, c r • encodeHerm e (H r) = 0) :
    ∑ r : Fin R, (c r : ℂ) • H r = 0 := by
  have hent (i j : Fin N) : ∑ r : Fin R, c r * encodeHerm e (H r) (i, j) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hsum (i, j)
  have hre_symm (r : Fin R) (x y : α) : (H r x y).re = (H r y x).re := by
    have h := congrArg Complex.re (congrFun (congrFun (hH r).eq y) x)
    simpa [Matrix.conjTranspose_apply] using h
  have him_symm (r : Fin R) (x y : α) : (H r x y).im = -(H r y x).im := by
    have h := congrArg Complex.im (congrFun (congrFun (hH r).eq y) x)
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h
    linarith
  ext x y
  let i := e x
  let j := e y
  have hx : e.symm i = x := e.symm_apply_apply x
  have hy : e.symm j = y := e.symm_apply_apply y
  apply Complex.ext
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Matrix.zero_apply, Complex.zero_re]
    rcases lt_trichotomy i j with hij | hij | hji
    · have h1 := hent i j
      simpa [encodeHerm, hij, hx, hy] using h1
    · have hxy : x = y := e.injective hij
      subst hxy
      have h1 := hent i i
      simpa [encodeHerm, hx] using h1
    · have h1 := hent j i
      simp only [encodeHerm, hji, ↓reduceIte, hx, hy] at h1
      simpa [hre_symm _ x y] using h1
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Matrix.zero_apply, Complex.zero_im]
    rcases lt_trichotomy i j with hij | hij | hji
    · have h1 := hent j i
      have hnot : ¬ j < i := asymm hij
      simpa [encodeHerm, hnot, hij, hx, hy] using h1
    · have hxy : x = y := e.injective hij
      subst hxy
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have him0 : (H r x x).im = 0 := by linarith [him_symm r x x]
      simp [him0]
    · have h1 := hent i j
      have hnot : ¬ i < j := asymm hji
      simp only [encodeHerm, hnot, hji, ↓reduceIte, hx, hy] at h1
      calc ∑ r : Fin R, c r * (H r x y).im
          = -∑ r : Fin R, c r * (H r y x).im := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun r _ ↦ by rw [him_symm r x y]; ring
        _ = 0 := by rw [h1, neg_zero]

private lemma prune_four_design_step {S : Type*} [Fintype S]
    {R : ℕ} (hgt : Fintype.card S ^ 8 < R + 1)
    {w : Fin (R + 1) → ℝ} {v : Fin (R + 1) → S → ℂ}
    (hw : ∀ r, 0 ≤ w r) (hsum : ∑ r, w r = 1) (hv : ∀ r, ∑ a : S, ‖v r a‖ ^ 2 = 1)
    {Target : Matrix (Fin 4 → S) (Fin 4 → S) ℂ}
    (hdes : (∑ r : Fin (R + 1), (w r : ℂ) • pureTensorPow (v r) 4) = Target) :
    ∃ (w' : Fin R → ℝ) (v' : Fin R → S → ℂ),
      (∀ r, 0 ≤ w' r) ∧ (∑ r, w' r = 1) ∧ (∀ r, ∑ a : S, ‖v' r a‖ ^ 2 = 1) ∧
      (∑ r : Fin R, (w' r : ℂ) • pureTensorPow (v' r) 4) = Target := by
  classical
  suffices hex : ∃ (u : Fin (R + 1) → ℝ) (r₀ : Fin (R + 1)),
      (∀ r, 0 ≤ u r) ∧ (∑ r, u r = 1) ∧ u r₀ = 0 ∧
      (∑ r : Fin (R + 1), (u r : ℂ) • pureTensorPow (v r) 4) = Target by
    obtain ⟨u, r₀, hu_nn, hu_sum, hu0, hu_des⟩ := hex
    refine ⟨fun i ↦ u (r₀.succAbove i), fun i ↦ v (r₀.succAbove i),
      fun i ↦ hu_nn _, ?_, fun i ↦ hv _, ?_⟩
    · have h1 := Fin.sum_univ_succAbove u r₀
      rw [hu_sum, hu0, zero_add] at h1
      exact h1.symm
    · have h1 := Fin.sum_univ_succAbove
        (fun r : Fin (R + 1) ↦ (u r : ℂ) • pureTensorPow (v r) 4) r₀
      rw [hu_des, hu0, Complex.ofReal_zero, zero_smul, zero_add] at h1
      exact h1.symm
  by_cases hzero : ∃ r₀, w r₀ = 0
  · obtain ⟨r₀, hr₀⟩ := hzero
    exact ⟨w, r₀, hw, hsum, hr₀, hdes⟩
  let N := Fintype.card (Fin 4 → S)
  let e : (Fin 4 → S) ≃ Fin N := Fintype.equivFin (Fin 4 → S)
  let g : Fin (R + 1) → (Fin N × Fin N → ℝ) :=
    fun r ↦ encodeHerm e (pureTensorPow (v r) 4)
  have hnot_indep : ¬ LinearIndependent ℝ g := by
    intro hind
    have hle := hind.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hle
    have hN : N * N = Fintype.card S ^ 8 := by
      dsimp only [N]
      rw [Fintype.card_fun, Fintype.card_fin]
      ring
    omega
  obtain ⟨c₀, hc₀_sum, r₁, hr₁_ne⟩ := Fintype.not_linearIndependent_iff.mp hnot_indep
  have hc₀_mat : ∑ r : Fin (R + 1), (c₀ r : ℂ) • pureTensorPow (v r) 4 = 0 :=
    sum_smul_eq_zero_of_encodeHerm e (fun r ↦ pureTensorPow_isHermitian (v r) 4) hc₀_sum
  have hc₀_tot : ∑ r : Fin (R + 1), c₀ r = 0 := by
    have htr := congrArg (fun M : Matrix (Fin 4 → S) (Fin 4 → S) ℂ ↦ M.trace.re) hc₀_mat
    simpa [Matrix.trace_sum, Matrix.trace_smul,
      trace_pureTensorPow_of_norm_sq_eq_one (hv _) 4] using htr
  let c : Fin (R + 1) → ℝ := if 0 < c₀ r₁ then c₀ else fun r ↦ -c₀ r
  have hc_pos : 0 < c r₁ := by
    dsimp only [c]
    split_ifs with h
    · exact h
    · have : c₀ r₁ < 0 := lt_of_le_of_ne (not_lt.mp h) hr₁_ne
      linarith
  have hc_tot : ∑ r : Fin (R + 1), c r = 0 := by
    dsimp only [c]
    split_ifs
    · exact hc₀_tot
    · simp [Finset.sum_neg_distrib, hc₀_tot]
  have hc_mat : ∑ r : Fin (R + 1), (c r : ℂ) • pureTensorPow (v r) 4 = 0 := by
    dsimp only [c]
    split_ifs
    · exact hc₀_mat
    · simp only [Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib, hc₀_mat, neg_zero]
  let posSet : Finset (Fin (R + 1)) := Finset.univ.filter fun r ↦ 0 < c r
  have hpos_ne : posSet.Nonempty := ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_pos⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Finset.exists_min_image posSet (fun r ↦ w r / c r) hpos_ne
  have hr₀_pos : 0 < c r₀ := (Finset.mem_filter.mp hr₀_mem).2
  let t : ℝ := w r₀ / c r₀
  have ht_nn : 0 ≤ t := div_nonneg (hw r₀) hr₀_pos.le
  let u : Fin (R + 1) → ℝ := fun r ↦ w r - t * c r
  refine ⟨u, r₀, fun r ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only [u]
    by_cases hcr : 0 < c r
    · have hle : t ≤ w r / c r := hr₀_min r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩)
      have hmul : t * c r ≤ w r := (le_div_iff₀ hcr).mp hle
      linarith
    · have hle : c r ≤ 0 := not_lt.mp hcr
      nlinarith [hw r]
  · simp only [u, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hc_tot, mul_zero, sub_zero]
  · dsimp only [u, t]
    rw [div_mul_cancel₀ _ hr₀_pos.ne', sub_self]
  · calc ∑ r : Fin (R + 1), (u r : ℂ) • pureTensorPow (v r) 4
        = (∑ r : Fin (R + 1), (w r : ℂ) • pureTensorPow (v r) 4) -
            (t : ℂ) • ∑ r : Fin (R + 1), (c r : ℂ) • pureTensorPow (v r) 4 := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [u]
          push_cast
          rw [sub_smul, mul_smul]
      _ = Target := by rw [hdes, hc_mat, smul_zero, sub_zero]

/-- Existence of a finite complex spherical 4-design on `ℂ^S` with `1 ≤ R ≤ |S| ^ 8` outcomes,
obtained by Carathéodory linear-dependence pruning in the `|S| ^ 8`-dimensional real space of
Hermitian operators on `(ℂ^S)^{⊗ 4}`. -/
theorem exists_spherical_four_design_le_pow_eight (S : Type*) [Fintype S] [DecidableEq S]
    [Nonempty S] :
    ∃ (R : ℕ) (w : Fin R → ℝ) (v : Fin R → S → ℂ),
      1 ≤ R ∧ R ≤ Fintype.card S ^ 8 ∧
      (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, ∑ a : S, ‖v r a‖ ^ 2 = 1) ∧
      (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) 4) =
        ((Nat.choose (4 + Fintype.card S - 1) 4 : ℝ)⁻¹ : ℂ) • symProj S 4 := by
  let Target : Matrix (Fin 4 → S) (Fin 4 → S) ℂ :=
    ((Nat.choose (4 + Fintype.card S - 1) 4 : ℝ)⁻¹ : ℂ) • symProj S 4
  have hrec : ∀ R₀ : ℕ,
      (∃ (w : Fin R₀ → ℝ) (v : Fin R₀ → S → ℂ),
        (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, ∑ a : S, ‖v r a‖ ^ 2 = 1) ∧
        (∑ r : Fin R₀, (w r : ℂ) • pureTensorPow (v r) 4) = Target) →
      ∃ (R : ℕ) (w : Fin R → ℝ) (v : Fin R → S → ℂ),
        1 ≤ R ∧ R ≤ Fintype.card S ^ 8 ∧
        (∀ r, 0 ≤ w r) ∧ (∑ r, w r = 1) ∧ (∀ r, ∑ a : S, ‖v r a‖ ^ 2 = 1) ∧
        (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) 4) = Target := by
    intro R₀
    induction R₀ with
    | zero =>
      rintro ⟨w, _, _, hsum, _, _⟩
      simp at hsum
    | succ R ih =>
      rintro ⟨w, v, hw, hsum, hv, hdes⟩
      by_cases hle : R + 1 ≤ Fintype.card S ^ 8
      · exact ⟨R + 1, w, v, Nat.succ_pos R, hle, hw, hsum, hv, hdes⟩
      · exact ih (prune_four_design_step (not_le.mp hle) hw hsum hv hdes)
  obtain ⟨R₀, w₀, v₀, hw₀, hsum₀, hv₀, hdes₀⟩ := exists_finite_spherical_design S 4
  exact hrec R₀ ⟨w₀, v₀, hw₀, hsum₀, hv₀, hdes₀⟩

/-! ### 2. Elementary Berger 4th-Moment Inequality and Moment-to-Frobenius Lemma -/

private lemma weighted_sq_cubed_le_mul_fourth {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, w i * a i ^ 2) ^ 3 ≤
      (∑ i ∈ s, w i * a i) ^ 2 * (∑ i ∈ s, w i * a i ^ 4) := by
  let M₁ := ∑ i ∈ s, w i * a i
  let M₂ := ∑ i ∈ s, w i * a i ^ 2
  let M₃ := ∑ i ∈ s, w i * a i ^ 3
  let M₄ := ∑ i ∈ s, w i * a i ^ 4
  have hM₂_nn : 0 ≤ M₂ := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hM₄_nn : 0 ≤ M₄ := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (pow_nonneg (ha i hi) 4)
  have h213 : M₂ ^ 2 ≤ M₁ * M₃ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (w i * a i)) (fun i ↦ Real.sqrt (w i * a i ^ 3))
    have hlhs : (∑ i ∈ s, Real.sqrt (w i * a i) * Real.sqrt (w i * a i ^ 3)) = M₂ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Real.sqrt_mul (mul_nonneg (hw i hi) (ha i hi)),
        show (w i * a i) * (w i * a i ^ 3) = (w i * a i ^ 2) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg (hw i hi) (sq_nonneg _))]
    have hr1 : (∑ i ∈ s, Real.sqrt (w i * a i) ^ 2) = M₁ :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (mul_nonneg (hw i hi) (ha i hi))
    have hr3 : (∑ i ∈ s, Real.sqrt (w i * a i ^ 3) ^ 2) = M₃ :=
      Finset.sum_congr rfl fun i hi ↦
        Real.sq_sqrt (mul_nonneg (hw i hi) (pow_nonneg (ha i hi) 3))
    rwa [hlhs, hr1, hr3] at hcs
  have h324 : M₃ ^ 2 ≤ M₂ * M₄ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (w i * a i ^ 2)) (fun i ↦ Real.sqrt (w i * a i ^ 4))
    have hlhs : (∑ i ∈ s, Real.sqrt (w i * a i ^ 2) * Real.sqrt (w i * a i ^ 4)) = M₃ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Real.sqrt_mul (mul_nonneg (hw i hi) (sq_nonneg _)),
        show (w i * a i ^ 2) * (w i * a i ^ 4) = (w i * a i ^ 3) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg (hw i hi) (pow_nonneg (ha i hi) 3))]
    have hr2 : (∑ i ∈ s, Real.sqrt (w i * a i ^ 2) ^ 2) = M₂ :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (mul_nonneg (hw i hi) (sq_nonneg _))
    have hr4 : (∑ i ∈ s, Real.sqrt (w i * a i ^ 4) ^ 2) = M₄ :=
      Finset.sum_congr rfl fun i hi ↦
        Real.sq_sqrt (mul_nonneg (hw i hi) (pow_nonneg (ha i hi) 4))
    rwa [hlhs, hr2, hr4] at hcs
  have h4 : M₂ * M₂ ^ 3 ≤ M₂ * (M₁ ^ 2 * M₄) :=
    calc M₂ * M₂ ^ 3 = (M₂ ^ 2) ^ 2 := by ring
      _ ≤ (M₁ * M₃) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h213 2
      _ = M₁ ^ 2 * M₃ ^ 2 := by ring
      _ ≤ M₁ ^ 2 * (M₂ * M₄) := mul_le_mul_of_nonneg_left h324 (sq_nonneg _)
      _ = M₂ * (M₁ ^ 2 * M₄) := by ring
  change M₂ ^ 3 ≤ M₁ ^ 2 * M₄
  by_cases hpos : 0 < M₂
  · exact le_of_mul_le_mul_left h4 hpos
  · have h0 : M₂ = 0 := le_antisymm (not_lt.mp hpos) hM₂_nn
    rw [h0]
    simpa using mul_nonneg (sq_nonneg M₁) hM₄_nn

private lemma frob_le_of_moments {K C F M₁ M₂ M₄ : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hM₁ : 0 ≤ M₁) (hberger : M₂ ^ 3 ≤ M₁ ^ 2 * M₄)
    (hM₂ : M₂ = K⁻¹ * F) (hM₄ : M₄ ≤ C ^ 2 * K⁻¹ ^ 2 * F ^ 2) :
    Real.sqrt F ≤ C * Real.sqrt K * M₁ := by
  by_cases hF0 : F = 0
  · subst hF0; rw [Real.sqrt_zero]; positivity
  have hF_pos : 0 < F := lt_of_le_of_ne hF (Ne.symm hF0)
  have hcub : (K⁻¹ * F) ^ 3 ≤ M₁ ^ 2 * (C ^ 2 * K⁻¹ ^ 2 * F ^ 2) := by
    rw [← hM₂]
    exact hberger.trans (mul_le_mul_of_nonneg_left hM₄ (sq_nonneg _))
  have hmul : F ^ 2 * F ≤ F ^ 2 * (C * Real.sqrt K * M₁) ^ 2 := by
    have hK3 : 0 ≤ K ^ 3 := pow_nonneg hK.le 3
    have h1 := mul_le_mul_of_nonneg_left hcub hK3
    have hK_ne : K ≠ 0 := hK.ne'
    have hl : K ^ 3 * (K⁻¹ * F) ^ 3 = F ^ 2 * F := by field_simp [hK_ne]
    have hr : K ^ 3 * (M₁ ^ 2 * (C ^ 2 * K⁻¹ ^ 2 * F ^ 2)) =
        F ^ 2 * (C * Real.sqrt K * M₁) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK.le]
      field_simp [hK_ne]
    rwa [hl, hr] at h1
  have hsq : Real.sqrt F ^ 2 ≤ (C * Real.sqrt K * M₁) ^ 2 := by
    rw [Real.sq_sqrt hF]
    exact le_of_mul_le_mul_left hmul (pow_pos hF_pos 2)
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq

/-! ### 3. Zero-Marginal Tensor-Network Vanishing & Moment Contraction Helpers -/

private lemma schattenNorm_two_sq_eq_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    Matrix.schattenNorm 2 A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.re_to_complex, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

private lemma schattenNorm_one_le_card_mul_sqrt_frob {S : Type*} [Fintype S] [DecidableEq S]
    (ξ : Matrix (S × S) (S × S) ℂ) :
    Matrix.schattenNorm 1 ξ ≤
      (Fintype.card S : ℝ) * Real.sqrt (∑ p : S × S, ∑ q : S × S, ‖ξ p q‖ ^ 2) := by
  have h1 := schattenNorm_one_le_sqrt_card_mul_frobenius ξ
  have hcard : Real.sqrt (Fintype.card (S × S) : ℝ) = (Fintype.card S : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]
  have hfrob : Matrix.schattenNorm 2 ξ =
      Real.sqrt (∑ p : S × S, ∑ q : S × S, ‖ξ p q‖ ^ 2) := by
    rw [← Real.sqrt_sq (Matrix.schattenNorm_nonneg 2 ξ), schattenNorm_two_sq_eq_sum_norm_sq]
  rwa [hcard, hfrob] at h1

private lemma sum_prod_eq_zero_of_fixed_right {S : Type*} [Fintype S] {m : ℕ}
    {ξ : Matrix (S × S) (S × S) ℂ} (hptR : ξ.partialTraceRight = 0)
    (π σ : Equiv.Perm (Fin m)) {i₀ : Fin m} (hfix : σ i₀ = i₀) :
    ∑ x : Fin m → S, ∑ y : Fin m → S, ∏ i : Fin m, ξ (x i, y i) (x (π i), y (σ i)) = 0 := by
  classical
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  let e := Matrix.piSplitRight i₀ (fun _ : Fin m ↦ S)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  have hterm (b : S) :
      (∏ i : Fin m, ξ (x i, e.symm (τ, b) i) (x (π i), e.symm (τ, b) (σ i))) =
        ξ (x i₀, b) (x (π i₀), b) *
          ∏ j : {j : Fin m // j ≠ i₀}, ξ (x j.1, τ j) (x (π j.1),
            τ ⟨σ j.1, fun h ↦ j.2 (σ.injective (h.trans hfix.symm))⟩) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [e, hfix]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase i₀)]
      let eSub : ↥(Finset.univ.erase i₀) ≃ {j : Fin m // j ≠ i₀} :=
        Equiv.subtypeEquivRight fun j ↦ by simp
      refine Fintype.prod_equiv eSub _ _ fun j ↦ ?_
      have hj : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
      have hσj : σ j.1 ≠ i₀ := fun h ↦ hj (σ.injective (h.trans hfix.symm))
      simp only [e, Matrix.piSplitRight_symm_apply_ne hj, Matrix.piSplitRight_symm_apply_ne hσj]
      rfl
  simp_rw [hterm, ← Finset.sum_mul]
  have h0 : ∑ b : S, ξ (x i₀, b) (x (π i₀), b) = 0 := by
    simpa [Matrix.partialTraceRight_apply] using congrFun (congrFun hptR (x i₀)) (x (π i₀))
  rw [h0, zero_mul]

private lemma sum_prod_eq_zero_of_fixed_left {S : Type*} [Fintype S] {m : ℕ}
    {ξ : Matrix (S × S) (S × S) ℂ} (hptL : ξ.partialTraceLeft = 0)
    (π σ : Equiv.Perm (Fin m)) {i₀ : Fin m} (hfix : π i₀ = i₀) :
    ∑ x : Fin m → S, ∑ y : Fin m → S, ∏ i : Fin m, ξ (x i, y i) (x (π i), y (σ i)) = 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  let e := Matrix.piSplitRight i₀ (fun _ : Fin m ↦ S)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  have hterm (a : S) :
      (∏ i : Fin m, ξ (e.symm (τ, a) i, y i) (e.symm (τ, a) (π i), y (σ i))) =
        ξ (a, y i₀) (a, y (σ i₀)) *
          ∏ j : {j : Fin m // j ≠ i₀}, ξ (τ j, y j.1)
            (τ ⟨π j.1, fun h ↦ j.2 (π.injective (h.trans hfix.symm))⟩, y (σ j.1)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [e, hfix]
    · rw [← Finset.prod_coe_sort (Finset.univ.erase i₀)]
      let eSub : ↥(Finset.univ.erase i₀) ≃ {j : Fin m // j ≠ i₀} :=
        Equiv.subtypeEquivRight fun j ↦ by simp
      refine Fintype.prod_equiv eSub _ _ fun j ↦ ?_
      have hj : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
      have hπj : π j.1 ≠ i₀ := fun h ↦ hj (π.injective (h.trans hfix.symm))
      simp only [e, Matrix.piSplitRight_symm_apply_ne hj, Matrix.piSplitRight_symm_apply_ne hπj]
      rfl
  simp_rw [hterm, ← Finset.sum_mul]
  have h0 : ∑ a : S, ξ (a, y i₀) (a, y (σ i₀)) = 0 := by
    simpa [Matrix.partialTraceLeft_apply] using congrFun (congrFun hptL (y i₀)) (y (σ i₀))
  rw [h0, zero_mul]

private def twoEntryEquiv (S : Type*) : (Fin 2 → S) ≃ S × S where
  toFun f := (f 0, f 1)
  invFun p i := match i with
    | 0 => p.1
    | 1 => p.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private def splitFourTwoEquiv (S : Type*) : (Fin 4 → S) ≃ (Fin 2 → S) × (Fin 2 → S) where
  toFun x := (fun i ↦ match i with | 0 => x 0 | 1 => x 1,
    fun i ↦ match i with | 0 => x 2 | 1 => x 3)
  invFun pq u := match u with
    | 0 => pq.1 0
    | 1 => pq.1 1
    | 2 => pq.2 0
    | 3 => pq.2 1
  left_inv x := funext fun u ↦ by fin_cases u <;> rfl
  right_inv := fun ⟨p, q⟩ ↦ Prod.ext
    (funext fun i ↦ by fin_cases i <;> rfl)
    (funext fun i ↦ by fin_cases i <;> rfl)

private def arrowProdEquiv (α β γ : Type*) : (α → β × γ) ≃ (α → β) × (α → γ) where
  toFun f := (fun a ↦ (f a).1, fun a ↦ (f a).2)
  invFun fg a := (fg.1 a, fg.2 a)
  left_inv _ := rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private lemma sum_prod_swap_two_eq_frob {S : Type*} [Fintype S]
    {ξ : Matrix (S × S) (S × S) ℂ} (hξ : ξ.IsHermitian) :
    (∑ x : Fin 2 → S, ∑ y : Fin 2 → S,
        ∏ i : Fin 2, ξ (x i, y i) (x (Equiv.swap 0 1 i), y (Equiv.swap 0 1 i))) =
      ((∑ p : S × S, ∑ q : S × S, ‖ξ p q‖ ^ 2 : ℝ) : ℂ) := by
  have heq :
      (∑ x : Fin 2 → S, ∑ y : Fin 2 → S,
          ∏ i : Fin 2, ξ (x i, y i) (x (Equiv.swap 0 1 i), y (Equiv.swap 0 1 i))) =
        ∑ a : S × S, ∑ b : S × S, ξ (a.1, b.1) (a.2, b.2) * ξ (a.2, b.2) (a.1, b.1) := by
    refine Fintype.sum_equiv (twoEntryEquiv S) _ _ fun x ↦ ?_
    refine Fintype.sum_equiv (twoEntryEquiv S) _ _ fun y ↦ ?_
    simp [Fin.prod_univ_two, twoEntryEquiv]
  rw [heq]
  have hprod :
      (∑ a : S × S, ∑ b : S × S, ξ (a.1, b.1) (a.2, b.2) * ξ (a.2, b.2) (a.1, b.1)) =
        ∑ p : S × S, ∑ q : S × S, ξ p q * star (ξ p q) := by
    rw [← Fintype.sum_prod_type (f := fun ab : (S × S) × (S × S) ↦
        ξ (ab.1.1, ab.2.1) (ab.1.2, ab.2.2) * ξ (ab.1.2, ab.2.2) (ab.1.1, ab.2.1)),
      ← Fintype.sum_prod_type (f := fun pq : (S × S) × (S × S) ↦ ξ pq.1 pq.2 * star (ξ pq.1 pq.2))]
    let e : (S × S) × (S × S) ≃ (S × S) × (S × S) :=
      { toFun := fun ab ↦ ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2))
        invFun := fun pq ↦ ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ↦ ?_
    have hconj : ξ (a₂, b₂) (a₁, b₁) = star (ξ (a₁, b₁) (a₂, b₂)) := by
      simpa [Matrix.conjTranspose_apply] using
        (congrFun (congrFun hξ.eq (a₂, b₂)) (a₁, b₁)).symm
    simp [e, hconj]
  rw [hprod, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma choose_two_mul_fact (d : ℕ) (hd : 1 ≤ d) :
    ((Nat.choose (2 + d - 1) 2 : ℝ) * ((2 : ℕ).factorial : ℝ)) = (d : ℝ) * ((d : ℝ) + 1) := by
  have h1 := Nat.add_one_mul_choose_eq d 1
  rw [Nat.choose_one_right] at h1
  rw [show 2 + d - 1 = d + 1 by omega]
  have hnat : Nat.choose (d + 1) 2 * (2 : ℕ).factorial = d * (d + 1) := by
    change Nat.choose (d + 1) 2 * 2 = d * (d + 1)
    linarith
  exact_mod_cast hnat

private lemma choose_four_mul_fact (d : ℕ) (hd : 1 ≤ d) :
    ((Nat.choose (4 + d - 1) 4 : ℝ) * ((4 : ℕ).factorial : ℝ)) =
      (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3) := by
  have c4 := Nat.add_one_mul_choose_eq (d + 2) 3
  have c3 := Nat.add_one_mul_choose_eq (d + 1) 2
  have c2 := Nat.add_one_mul_choose_eq d 1
  rw [Nat.choose_one_right] at c2
  rw [show 4 + d - 1 = d + 3 by omega]
  have h4 : 4 * Nat.choose (d + 3) 4 = (d + 3) * Nat.choose (d + 2) 3 := by linarith
  have h3 : 3 * Nat.choose (d + 2) 3 = (d + 2) * Nat.choose (d + 1) 2 := by linarith
  have h2 : 2 * Nat.choose (d + 1) 2 = (d + 1) * d := by linarith
  have hnat : Nat.choose (d + 3) 4 * (4 : ℕ).factorial = d * (d + 1) * (d + 2) * (d + 3) := by
    change Nat.choose (d + 3) 4 * 24 = d * (d + 1) * (d + 2) * (d + 3)
    calc Nat.choose (d + 3) 4 * 24
        = 6 * (4 * Nat.choose (d + 3) 4) := by ring
      _ = (d + 3) * (2 * (3 * Nat.choose (d + 2) 3)) := by rw [h4]; ring
      _ = (d + 3) * (d + 2) * (2 * Nat.choose (d + 1) 2) := by rw [h3]; ring
      _ = d * (d + 1) * (d + 2) * (d + 3) := by rw [h2]; ring
  exact_mod_cast hnat

private lemma sum_weight_pureTensorPow_mul_eq {S : Type*} [Fintype S] [DecidableEq S]
    {R m : ℕ} {w : Fin R → ℝ} {v : Fin R → S → ℂ}
    (hdes : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) m) =
      ((Nat.choose (m + Fintype.card S - 1) m : ℝ)⁻¹ : ℂ) • symProj S m)
    (y : Fin m → S) (Φ : (Fin m → S) → ℂ) :
    (∑ z : Fin m → S, Φ z * ∑ r : Fin R, (w r : ℂ) * pureTensorPow (v r) m z y) =
      ((((Nat.choose (m + Fintype.card S - 1) m : ℝ) * (m.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin m), Φ (y ∘ σ) := by
  let c : ℝ := ((Nat.choose (m + Fintype.card S - 1) m : ℝ) * (m.factorial : ℝ))⁻¹
  have h1d (z : Fin m → S) :
      (∑ r : Fin R, (w r : ℂ) * pureTensorPow (v r) m z y) =
        ∑ σ : Equiv.Perm (Fin m), (c : ℂ) * (if z = y ∘ σ then (1 : ℂ) else 0) := by
    have hent := congrFun (congrFun hdes z) y
    simp only [Matrix.sum_apply, Matrix.smul_apply, symProj_def, permMatrix_apply,
      smul_eq_mul] at hent
    rw [hent, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp only [c]; push_cast; ring
  simp_rw [h1d, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (y ∘ σ) (Finset.mem_univ _) fun z _ hzy ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzy, mul_zero, mul_zero]]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  ring

private lemma card_derangements_fin_four :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ ∀ u : Fin 4, σ u ≠ u).card = 9 := by
  decide

private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

/-! ### 4. One-Sided Quantum-Classical Block and Distortion Bound -/

/-- Post-measurement operator block on the first subsystem when the second subsystem of a
bipartite operator `ξ` on `S × S` is measured with outcome `r` of `M : Ω → Matrix S S ℂ`. -/
def icOneSidedBlock {S Ω : Type*} [Fintype S] [DecidableEq S] (M : Ω → Matrix S S ℂ)
    (ξ : Matrix (S × S) (S × S) ℂ) (r : Ω) : Matrix S S ℂ :=
  (ξ * ((1 : Matrix S S ℂ) ⊗ₖ M r)).partialTraceRight

/-- Explicit definition of `icOneSidedBlock`. -/
theorem icOneSidedBlock_def {S Ω : Type*} [Fintype S] [DecidableEq S] (M : Ω → Matrix S S ℂ)
    (ξ : Matrix (S × S) (S × S) ℂ) (r : Ω) :
    icOneSidedBlock M ξ r = (ξ * ((1 : Matrix S S ℂ) ⊗ₖ M r)).partialTraceRight := by rfl

/-- Entrywise formula for `icOneSidedBlock`. -/
@[simp] theorem icOneSidedBlock_apply {S Ω : Type*} [Fintype S] [DecidableEq S]
    (M : Ω → Matrix S S ℂ) (ξ : Matrix (S × S) (S × S) ℂ) (r : Ω) (a₁ a₂ : S) :
    icOneSidedBlock M ξ r a₁ a₂ = ∑ b₁ : S, ∑ b₂ : S, ξ (a₁, b₁) (a₂, b₂) * M r b₂ b₁ := by
  simp only [icOneSidedBlock, Matrix.partialTraceRight_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Finset.sum_eq_single a₂]
  · simp
  · intro c _ hc; simp [hc]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

private def oneSidedSlice {S : Type*} [Fintype S] (u : S → ℂ)
    (ξ : Matrix (S × S) (S × S) ℂ) : Matrix S S ℂ :=
  Matrix.of fun a₁ a₂ ↦ ∑ b₁ : S, ∑ b₂ : S, ξ (a₁, b₁) (a₂, b₂) * (u b₂ * star (u b₁))

private lemma icOneSidedBlock_designPOVM {S : Type*} [Fintype S] [DecidableEq S] {R : ℕ}
    (w : Fin R → ℝ) (v : Fin R → S → ℂ) (ξ : Matrix (S × S) (S × S) ℂ) (r : Fin R) :
    icOneSidedBlock (designPOVM w v) ξ r =
      (((Fintype.card S : ℝ) * w r : ℝ) : ℂ) • oneSidedSlice (v r) ξ := by
  ext a₁ a₂
  simp only [icOneSidedBlock_apply, designPOVM_apply, Matrix.smul_apply, oneSidedSlice,
    Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by push_cast; ring

private lemma oneSidedSlice_star_eq {S : Type*} [Fintype S] (u : S → ℂ)
    {ξ : Matrix (S × S) (S × S) ℂ} (hξ : ξ.IsHermitian) (a₁ a₂ : S) :
    star (oneSidedSlice u ξ a₁ a₂) = oneSidedSlice u ξ a₂ a₁ := by
  simp only [oneSidedSlice, Matrix.of_apply, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
  have hconj : star (ξ (a₁, b₁) (a₂, b₂)) = ξ (a₂, b₂) (a₁, b₁) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hξ.eq (a₂, b₂)) (a₁, b₁)
  rw [hconj]
  ring

private lemma oneSidedSlice_frob_sq_coe {S : Type*} [Fintype S] [DecidableEq S] (u : S → ℂ)
    {ξ : Matrix (S × S) (S × S) ℂ} (hξ : ξ.IsHermitian) :
    ((Matrix.schattenNorm 2 (oneSidedSlice u ξ) ^ 2 : ℝ) : ℂ) =
      ∑ x : Fin 2 → S, ∏ i : Fin 2, oneSidedSlice u ξ (x i) (x (Equiv.swap 0 1 i)) := by
  rw [schattenNorm_two_sq_eq_sum_norm_sq, Complex.ofReal_sum]
  symm
  refine (Fintype.sum_equiv (twoEntryEquiv S) _
    (fun p : S × S ↦ oneSidedSlice u ξ p.1 p.2 * oneSidedSlice u ξ p.2 p.1) fun x ↦ ?_).trans ?_
  · simp [Fin.prod_univ_two, twoEntryEquiv]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [← oneSidedSlice_star_eq u hξ a₁ a₂]
    simp [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private def pairingPermFour : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private lemma pairingPermFour_derangement : ∀ u : Fin 4, pairingPermFour u ≠ u := by
  decide

private lemma oneSidedSlice_frob_pow_four_coe {S : Type*} [Fintype S] [DecidableEq S] (u : S → ℂ)
    {ξ : Matrix (S × S) (S × S) ℂ} (hξ : ξ.IsHermitian) :
    ((Matrix.schattenNorm 2 (oneSidedSlice u ξ) ^ 4 : ℝ) : ℂ) =
      ∑ x : Fin 4 → S, ∏ i : Fin 4, oneSidedSlice u ξ (x i) (x (pairingPermFour i)) := by
  have hsq := oneSidedSlice_frob_sq_coe u hξ
  have h4 : ((Matrix.schattenNorm 2 (oneSidedSlice u ξ) ^ 4 : ℝ) : ℂ) =
      (((Matrix.schattenNorm 2 (oneSidedSlice u ξ) ^ 2 : ℝ) : ℂ)) ^ 2 := by push_cast; ring
  rw [h4, hsq, sq]
  symm
  refine (Fintype.sum_equiv (splitFourTwoEquiv S) _
    (fun pq : (Fin 2 → S) × (Fin 2 → S) ↦
      (∏ i : Fin 2, oneSidedSlice u ξ (pq.1 i) (pq.1 (Equiv.swap 0 1 i))) *
        (∏ i : Fin 2, oneSidedSlice u ξ (pq.2 i) (pq.2 (Equiv.swap 0 1 i)))) fun x ↦ ?_).trans ?_
  · have hp0 : pairingPermFour 0 = 1 := by decide
    have hp1 : pairingPermFour 1 = 0 := by decide
    have hp2 : pairingPermFour 2 = 3 := by decide
    have hp3 : pairingPermFour 3 = 2 := by decide
    have hs0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := by decide
    have hs1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide
    have he0 : (splitFourTwoEquiv S x).1 0 = x 0 := rfl
    have he1 : (splitFourTwoEquiv S x).1 1 = x 1 := rfl
    have he2 : (splitFourTwoEquiv S x).2 0 = x 2 := rfl
    have he3 : (splitFourTwoEquiv S x).2 1 = x 3 := rfl
    rw [Fin.prod_univ_four, Fin.prod_univ_two, Fin.prod_univ_two, hp0, hp1, hp2, hp3,
      hs0, hs1, he0, he1, he2, he3]
    ring
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only
    exact (Finset.mul_sum Finset.univ
      (fun q : Fin 2 → S ↦ ∏ i : Fin 2, oneSidedSlice u ξ (q i) (q (Equiv.swap 0 1 i))) _).symm

private lemma avg_oneSidedSlice_prod {S : Type*} [Fintype S] [DecidableEq S]
    {R m : ℕ} {w : Fin R → ℝ} {v : Fin R → S → ℂ}
    (hdes : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) m) =
      ((Nat.choose (m + Fintype.card S - 1) m : ℝ)⁻¹ : ℂ) • symProj S m)
    (ξ : Matrix (S × S) (S × S) ℂ) (π : Equiv.Perm (Fin m)) :
    (∑ r : Fin R, (w r : ℂ) * ∑ x : Fin m → S,
        ∏ i : Fin m, oneSidedSlice (v r) ξ (x i) (x (π i))) =
      ((((Nat.choose (m + Fintype.card S - 1) m : ℝ) * (m.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Fin m), ∑ x : Fin m → S, ∑ y : Fin m → S,
          ∏ i : Fin m, ξ (x i, y i) (x (π i), y (σ i)) := by
  let c : ℝ := ((Nat.choose (m + Fintype.card S - 1) m : ℝ) * (m.factorial : ℝ))⁻¹
  have hexp (u : S → ℂ) (x : Fin m → S) :
      (∏ i : Fin m, oneSidedSlice u ξ (x i) (x (π i))) =
        ∑ y : Fin m → S, ∑ z : Fin m → S,
          (∏ i : Fin m, ξ (x i, y i) (x (π i), z i)) * pureTensorPow u m z y := by
    have h1 (i : Fin m) : oneSidedSlice u ξ (x i) (x (π i)) =
        ∑ bc : S × S, ξ (x i, bc.1) (x (π i), bc.2) * (u bc.2 * star (u bc.1)) := by
      simp only [oneSidedSlice, Matrix.of_apply, Fintype.sum_prod_type]
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine (Fintype.sum_equiv (arrowProdEquiv (Fin m) S S) _
      (fun yz : (Fin m → S) × (Fin m → S) ↦
        (∏ i : Fin m, ξ (x i, yz.1 i) (x (π i), yz.2 i)) * pureTensorPow u m yz.2 yz.1)
      fun bc ↦ ?_).trans (Fintype.sum_prod_type _)
    rw [Finset.prod_mul_distrib, pureTensorPow_apply]
    rfl
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep (x : Fin m → S) :
      (∑ r : Fin R, ∑ y : Fin m → S, ∑ z : Fin m → S,
          (w r : ℂ) * ((∏ i : Fin m, ξ (x i, y i) (x (π i), z i)) *
            pureTensorPow (v r) m z y)) =
        (c : ℂ) * ∑ σ : Equiv.Perm (Fin m), ∑ y : Fin m → S,
          ∏ i : Fin m, ξ (x i, y i) (x (π i), y (σ i)) := by
    rw [Finset.sum_comm]
    have hy (y : Fin m → S) :
        (∑ r : Fin R, ∑ z : Fin m → S,
            (w r : ℂ) * ((∏ i : Fin m, ξ (x i, y i) (x (π i), z i)) *
              pureTensorPow (v r) m z y)) =
          (c : ℂ) * ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, ξ (x i, y i) (x (π i), y (σ i)) := by
      rw [Finset.sum_comm]
      have hz (z : Fin m → S) :
          (∑ r : Fin R, (w r : ℂ) * ((∏ i : Fin m, ξ (x i, y i) (x (π i), z i)) *
              pureTensorPow (v r) m z y)) =
            (∏ i : Fin m, ξ (x i, y i) (x (π i), z i)) *
              ∑ r : Fin R, (w r : ℂ) * pureTensorPow (v r) m z y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      simp_rw [hz]
      exact sum_weight_pureTensorPow_mul_eq hdes y
        (fun z ↦ ∏ i : Fin m, ξ (x i, y i) (x (π i), z i))
    simp_rw [hy, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  simp_rw [hstep, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

private lemma oneSided_bound_of_designs {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {R : ℕ} {w : Fin R → ℝ} {v : Fin R → S → ℂ} (hw : ∀ r, 0 ≤ w r)
    (hdes₂ : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) 2) =
      ((Nat.choose (2 + Fintype.card S - 1) 2 : ℝ)⁻¹ : ℂ) • symProj S 2)
    (hdes₄ : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) 4) =
      ((Nat.choose (4 + Fintype.card S - 1) 4 : ℝ)⁻¹ : ℂ) • symProj S 4)
    {ξ : Matrix (S × S) (S × S) ℂ} (hξ : ξ.IsHermitian) (hptR : ξ.partialTraceRight = 0) :
    Matrix.schattenNorm 1 ξ ≤
      3 * Real.sqrt ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1)) *
        ∑ r : Fin R, Matrix.schattenNorm 1 (icOneSidedBlock (designPOVM w v) ξ r) := by
  let d := Fintype.card S
  have hd1 : 1 ≤ d := Fintype.card_pos
  let D : ℝ := (d : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr hd1
  let K : ℝ := D * (D + 1)
  have hK_pos : 0 < K := by positivity
  let F : ℝ := ∑ p : S × S, ∑ q : S × S, ‖ξ p q‖ ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let a : Fin R → ℝ := fun r ↦ Matrix.schattenNorm 2 (oneSidedSlice (v r) ξ)
  have ha_nn : ∀ r, 0 ≤ a r := fun r ↦ Matrix.schattenNorm_nonneg 2 _
  let M₁ := ∑ r : Fin R, w r * a r
  let M₂ := ∑ r : Fin R, w r * a r ^ 2
  let M₄ := ∑ r : Fin R, w r * a r ^ 4
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (ha_nn r)
  have hM₂_eq : M₂ = K⁻¹ * F := by
    have hcoe : (M₂ : ℂ) = ((K⁻¹ * F : ℝ) : ℂ) := by
      calc (M₂ : ℂ)
          = ∑ r : Fin R, (w r : ℂ) * ((a r ^ 2 : ℝ) : ℂ) := by
              simp [M₂, Complex.ofReal_sum, Complex.ofReal_mul]
        _ = ∑ r : Fin R, (w r : ℂ) * ∑ x : Fin 2 → S,
              ∏ i : Fin 2, oneSidedSlice (v r) ξ (x i) (x (Equiv.swap 0 1 i)) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [oneSidedSlice_frob_sq_coe (v r) hξ]
        _ = ((K⁻¹ : ℝ) : ℂ) * ∑ σ : Equiv.Perm (Fin 2), ∑ x : Fin 2 → S, ∑ y : Fin 2 → S,
              ∏ i : Fin 2, ξ (x i, y i) (x (Equiv.swap 0 1 i), y (σ i)) := by
              rw [avg_oneSidedSlice_prod hdes₂ ξ (Equiv.swap 0 1), choose_two_mul_fact d hd1]
        _ = ((K⁻¹ * F : ℝ) : ℂ) := by
              rw [Finset.sum_eq_single_of_mem (Equiv.swap 0 1) (Finset.mem_univ _) fun σ _ hσ ↦ by
                rcases perm_fin_two_cases σ with rfl | rfl
                · exact sum_prod_eq_zero_of_fixed_right hptR (Equiv.swap 0 1) 1 (i₀ := 0) rfl
                · exact absurd rfl hσ]
              rw [sum_prod_swap_two_eq_frob hξ, Complex.ofReal_mul]
    exact Complex.ofReal_injective hcoe
  have hM₄_le : M₄ ≤ 3 ^ 2 * K⁻¹ ^ 2 * F ^ 2 := by
    have hcoe : (M₄ : ℂ) =
        ((((D * (D + 1) * (D + 2) * (D + 3))⁻¹ : ℝ)) : ℂ) *
          ∑ σ : Equiv.Perm (Fin 4), ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
            ∏ i : Fin 4, ξ (x i, y i) (x (pairingPermFour i), y (σ i)) := by
      calc (M₄ : ℂ)
          = ∑ r : Fin R, (w r : ℂ) * ((a r ^ 4 : ℝ) : ℂ) := by
              simp [M₄, Complex.ofReal_sum, Complex.ofReal_mul]
        _ = ∑ r : Fin R, (w r : ℂ) * ∑ x : Fin 4 → S,
              ∏ i : Fin 4, oneSidedSlice (v r) ξ (x i) (x (pairingPermFour i)) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [oneSidedSlice_frob_pow_four_coe (v r) hξ]
        _ = _ := by
              rw [avg_oneSidedSlice_prod hdes₄ ξ pairingPermFour, choose_four_mul_fact d hd1]
    have hM₄_nn : 0 ≤ M₄ := Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (pow_nonneg (ha_nn r) 4)
    have hnorm : M₄ = ‖(M₄ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hM₄_nn]
    let derSet := Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ ∀ u : Fin 4, σ u ≠ u
    have hfilt :
        (∑ σ : Equiv.Perm (Fin 4), ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
            ∏ i : Fin 4, ξ (x i, y i) (x (pairingPermFour i), y (σ i))) =
          ∑ σ ∈ derSet, ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
            ∏ i : Fin 4, ξ (x i, y i) (x (pairingPermFour i), y (σ i)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
      simp only [derSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_ne_iff] at hσ
      obtain ⟨u₀, hu₀⟩ := hσ
      exact sum_prod_eq_zero_of_fixed_right hptR pairingPermFour σ hu₀
    have hsum_norm :
        ‖∑ σ ∈ derSet, ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
            ∏ i : Fin 4, ξ (x i, y i) (x (pairingPermFour i), y (σ i))‖ ≤ 9 * F ^ 2 := by
      refine (norm_sum_le derSet _).trans ?_
      calc ∑ σ ∈ derSet, ‖∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
              ∏ i : Fin 4, ξ (x i, y i) (x (pairingPermFour i), y (σ i))‖
          ≤ ∑ _σ ∈ derSet, F ^ 2 := Finset.sum_le_sum fun σ hσ ↦
              norm_sum_prod_derangement_le_frobenius_pow_four ξ pairingPermFour σ
                pairingPermFour_derangement (Finset.mem_filter.mp hσ).2
        _ = 9 * F ^ 2 := by
              rw [Finset.sum_const, card_derangements_fin_four, nsmul_eq_mul]; norm_num
    have hden_pos : 0 < D * (D + 1) * (D + 2) * (D + 3) := by positivity
    have hden_ge : K ^ 2 ≤ D * (D + 1) * (D + 2) * (D + 3) := by
      dsimp only [K]; nlinarith
    have hinv_le : (D * (D + 1) * (D + 2) * (D + 3))⁻¹ ≤ K⁻¹ ^ 2 := by
      rw [inv_pow]
      exact inv_anti₀ (pow_pos hK_pos 2) hden_ge
    rw [hnorm, hcoe, hfilt, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
    calc (D * (D + 1) * (D + 2) * (D + 3))⁻¹ *
          ‖∑ σ ∈ derSet, ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
              ∏ i : Fin 4, ξ (x i, y i) (x (pairingPermFour i), y (σ i))‖
        ≤ (D * (D + 1) * (D + 2) * (D + 3))⁻¹ * (9 * F ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hden_pos.le)
      _ ≤ K⁻¹ ^ 2 * (9 * F ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = 3 ^ 2 * K⁻¹ ^ 2 * F ^ 2 := by ring
  have hfrob : Real.sqrt F ≤ 3 * Real.sqrt K * M₁ :=
    frob_le_of_moments hK_pos (by norm_num) hF_nn hM₁_nn
      (weighted_sq_cubed_le_mul_fourth Finset.univ w a (fun r _ ↦ hw r) (fun r _ ↦ ha_nn r))
      hM₂_eq hM₄_le
  have hDM₁ :
      D * M₁ ≤ ∑ r : Fin R, Matrix.schattenNorm 1 (icOneSidedBlock (designPOVM w v) ξ r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hanti := Matrix.schattenNorm_anti_left zero_lt_one one_le_two
      (icOneSidedBlock (designPOVM w v) ξ r)
    have h2 : Matrix.schattenNorm 2 (icOneSidedBlock (designPOVM w v) ξ r) = D * (w r * a r) := by
      rw [icOneSidedBlock_designPOVM, Matrix.schattenNorm_smul zero_lt_two,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hD_pos.le (hw r))]
      dsimp only [D, d, a]
      ring
    rwa [h2] at hanti
  calc Matrix.schattenNorm 1 ξ
      ≤ D * Real.sqrt F := schattenNorm_one_le_card_mul_sqrt_frob ξ
    _ ≤ D * (3 * Real.sqrt K * M₁) := mul_le_mul_of_nonneg_left hfrob hD_pos.le
    _ = 3 * Real.sqrt K * (D * M₁) := by ring
    _ ≤ 3 * Real.sqrt K *
          ∑ r : Fin R, Matrix.schattenNorm 1 (icOneSidedBlock (designPOVM w v) ξ r) :=
        mul_le_mul_of_nonneg_left hDM₁ (by positivity)

/-! ### 5. Two-Sided Classical-Classical Expectation and Distortion Bound -/

/-- Real expectation `Re Tr((M r₁ ⊗ₖ M r₂) * ξ)` under local product measurement outcomes
`(r₁, r₂)` of `M : Ω → Matrix S S ℂ`. -/
def icTwoSidedProb {S Ω : Type*} [Fintype S] (M : Ω → Matrix S S ℂ)
    (ξ : Matrix (S × S) (S × S) ℂ) (r₁ r₂ : Ω) : ℝ :=
  Complex.re (((M r₁ ⊗ₖ M r₂) * ξ).trace)

/-- Explicit definition of `icTwoSidedProb`. -/
theorem icTwoSidedProb_def {S Ω : Type*} [Fintype S] (M : Ω → Matrix S S ℂ)
    (ξ : Matrix (S × S) (S × S) ℂ) (r₁ r₂ : Ω) :
    icTwoSidedProb M ξ r₁ r₂ = Complex.re (((M r₁ ⊗ₖ M r₂) * ξ).trace) := by rfl

/-- Simp evaluation of `icTwoSidedProb`. -/
@[simp] theorem icTwoSidedProb_apply {S Ω : Type*} [Fintype S] (M : Ω → Matrix S S ℂ)
    (ξ : Matrix (S × S) (S × S) ℂ) (r₁ r₂ : Ω) :
    icTwoSidedProb M ξ r₁ r₂ = Complex.re (((M r₁ ⊗ₖ M r₂) * ξ).trace) := by rfl

private def twoSidedExp {S : Type*} [Fintype S] (u₁ u₂ : S → ℂ)
    (ξ : Matrix (S × S) (S × S) ℂ) : ℂ :=
  ∑ p : S × S, ∑ q : S × S, (u₁ p.1 * star (u₁ q.1)) * (u₂ p.2 * star (u₂ q.2)) * ξ q p

private lemma twoSidedExp_star_eq {S : Type*} [Fintype S] (u₁ u₂ : S → ℂ)
    {ξ : Matrix (S × S) (S × S) ℂ} (hξ : ξ.IsHermitian) :
    star (twoSidedExp u₁ u₂ ξ) = twoSidedExp u₁ u₂ ξ := by
  simp only [twoSidedExp, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  have hconj : star (ξ q p) = ξ p q := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hξ.eq p) q
  rw [hconj]
  ring

private lemma twoSidedExp_coe_re {S : Type*} [Fintype S] (u₁ u₂ : S → ℂ)
    {ξ : Matrix (S × S) (S × S) ℂ} (hξ : ξ.IsHermitian) :
    (((twoSidedExp u₁ u₂ ξ).re : ℝ) : ℂ) = twoSidedExp u₁ u₂ ξ := by
  have him : (twoSidedExp u₁ u₂ ξ).im = 0 := by
    have h := congrArg Complex.im (twoSidedExp_star_eq u₁ u₂ hξ)
    simp only [RCLike.star_def, Complex.conj_im] at h
    linarith
  exact Complex.ext rfl (by simp [him])

private lemma icTwoSidedProb_designPOVM {S : Type*} [Fintype S] {R : ℕ}
    (w : Fin R → ℝ) (v : Fin R → S → ℂ) (ξ : Matrix (S × S) (S × S) ℂ) (r₁ r₂ : Fin R) :
    icTwoSidedProb (designPOVM w v) ξ r₁ r₂ =
      (Fintype.card S : ℝ) ^ 2 * (w r₁ * w r₂) * (twoSidedExp (v r₁) (v r₂) ξ).re := by
  have htr : (((designPOVM w v r₁ ⊗ₖ designPOVM w v r₂) * ξ).trace) =
      (((Fintype.card S : ℝ) ^ 2 * (w r₁ * w r₂) : ℝ) : ℂ) * twoSidedExp (v r₁) (v r₂) ξ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      designPOVM_apply, twoSidedExp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    push_cast; ring
  rw [icTwoSidedProb_apply, htr, Complex.re_ofReal_mul]

private lemma avg_twoSidedExp_pow {S : Type*} [Fintype S] [DecidableEq S]
    {R m : ℕ} {w : Fin R → ℝ} {v : Fin R → S → ℂ}
    (hdes : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) m) =
      ((Nat.choose (m + Fintype.card S - 1) m : ℝ)⁻¹ : ℂ) • symProj S m)
    (ξ : Matrix (S × S) (S × S) ℂ) :
    (∑ r₁ : Fin R, ∑ r₂ : Fin R,
        (w r₁ : ℂ) * (w r₂ : ℂ) * twoSidedExp (v r₁) (v r₂) ξ ^ m) =
      ((((Nat.choose (m + Fintype.card S - 1) m : ℝ) * (m.factorial : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 *
        ∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          ∑ x : Fin m → S, ∑ y : Fin m → S,
            ∏ i : Fin m, ξ (x i, y i) (x (π i), y (σ i)) := by
  have hpow (u₁ u₂ : S → ℂ) :
      twoSidedExp u₁ u₂ ξ ^ m =
        ∑ x : Fin m → S, ∑ y : Fin m → S, ∑ x' : Fin m → S, ∑ y' : Fin m → S,
          (∏ i : Fin m, ξ (x i, y i) (x' i, y' i)) *
            pureTensorPow u₁ m x' x * pureTensorPow u₂ m y' y := by
    have hsingle : twoSidedExp u₁ u₂ ξ =
        ∑ pq : (S × S) × (S × S),
          ξ pq.2 pq.1 * (u₁ pq.1.1 * star (u₁ pq.2.1)) * (u₂ pq.1.2 * star (u₂ pq.2.2)) := by
      rw [twoSidedExp, ← Fintype.sum_prod_type (f := fun pq : (S × S) × (S × S) ↦
        (u₁ pq.1.1 * star (u₁ pq.2.1)) * (u₂ pq.1.2 * star (u₂ pq.2.2)) * ξ pq.2 pq.1)]
      exact Finset.sum_congr rfl fun pq _ ↦ by ring
    have hconst (z : ℂ) : z ^ m = ∏ _i : Fin m, z := by simp [Finset.prod_const]
    rw [hconst, hsingle, Fintype.prod_sum]
    let e1 : (Fin m → (S × S) × (S × S)) ≃
        ((Fin m → S) × (Fin m → S)) × ((Fin m → S) × (Fin m → S)) :=
      (arrowProdEquiv (Fin m) (S × S) (S × S)).trans
        (Equiv.prodCongr (arrowProdEquiv (Fin m) S S) (arrowProdEquiv (Fin m) S S))
    refine (Fintype.sum_equiv e1 _
      (fun t : ((Fin m → S) × (Fin m → S)) × ((Fin m → S) × (Fin m → S)) ↦
        (∏ i : Fin m, ξ (t.2.1 i, t.2.2 i) (t.1.1 i, t.1.2 i)) *
          pureTensorPow u₁ m t.1.1 t.2.1 * pureTensorPow u₂ m t.1.2 t.2.2) fun g ↦ ?_).trans ?_
    · simp only [Finset.prod_mul_distrib, pureTensorPow_apply]
      rfl
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Fintype.sum_prod_type]
  let c : ℝ := ((Nat.choose (m + Fintype.card S - 1) m : ℝ) * (m.factorial : ℝ))⁻¹
  simp_rw [hpow, Finset.mul_sum]
  have hr1 (r₁ : Fin R) :
      (∑ r₂ : Fin R, ∑ x : Fin m → S, ∑ y : Fin m → S, ∑ x' : Fin m → S, ∑ y' : Fin m → S,
          (w r₁ : ℂ) * (w r₂ : ℂ) *
            ((∏ i : Fin m, ξ (x i, y i) (x' i, y' i)) *
              pureTensorPow (v r₁) m x' x * pureTensorPow (v r₂) m y' y)) =
        (c : ℂ) * ∑ σ : Equiv.Perm (Fin m), ∑ x : Fin m → S, ∑ y : Fin m → S, ∑ x' : Fin m → S,
          (w r₁ : ℂ) * pureTensorPow (v r₁) m x' x *
            ∏ i : Fin m, ξ (x i, y i) (x' i, y (σ i)) := by
    rw [Finset.sum_comm]
    have hx (x : Fin m → S) :
        (∑ r₂ : Fin R, ∑ y : Fin m → S, ∑ x' : Fin m → S, ∑ y' : Fin m → S,
            (w r₁ : ℂ) * (w r₂ : ℂ) *
              ((∏ i : Fin m, ξ (x i, y i) (x' i, y' i)) *
                pureTensorPow (v r₁) m x' x * pureTensorPow (v r₂) m y' y)) =
          (c : ℂ) * ∑ σ : Equiv.Perm (Fin m), ∑ y : Fin m → S, ∑ x' : Fin m → S,
            (w r₁ : ℂ) * pureTensorPow (v r₁) m x' x *
              ∏ i : Fin m, ξ (x i, y i) (x' i, y (σ i)) := by
      rw [Finset.sum_comm]
      have hy (y : Fin m → S) :
          (∑ r₂ : Fin R, ∑ x' : Fin m → S, ∑ y' : Fin m → S,
              (w r₁ : ℂ) * (w r₂ : ℂ) *
                ((∏ i : Fin m, ξ (x i, y i) (x' i, y' i)) *
                  pureTensorPow (v r₁) m x' x * pureTensorPow (v r₂) m y' y)) =
            (c : ℂ) * ∑ σ : Equiv.Perm (Fin m), ∑ x' : Fin m → S,
              (w r₁ : ℂ) * pureTensorPow (v r₁) m x' x *
                ∏ i : Fin m, ξ (x i, y i) (x' i, y (σ i)) := by
        rw [Finset.sum_comm]
        have hx' (x' : Fin m → S) :
            (∑ r₂ : Fin R, ∑ y' : Fin m → S,
                (w r₁ : ℂ) * (w r₂ : ℂ) *
                  ((∏ i : Fin m, ξ (x i, y i) (x' i, y' i)) *
                    pureTensorPow (v r₁) m x' x * pureTensorPow (v r₂) m y' y)) =
              (c : ℂ) * ∑ σ : Equiv.Perm (Fin m),
                (w r₁ : ℂ) * pureTensorPow (v r₁) m x' x *
                  ∏ i : Fin m, ξ (x i, y i) (x' i, y (σ i)) := by
          rw [Finset.sum_comm]
          have hy' (y' : Fin m → S) :
              (∑ r₂ : Fin R, (w r₁ : ℂ) * (w r₂ : ℂ) *
                  ((∏ i : Fin m, ξ (x i, y i) (x' i, y' i)) *
                    pureTensorPow (v r₁) m x' x * pureTensorPow (v r₂) m y' y)) =
                ((w r₁ : ℂ) * pureTensorPow (v r₁) m x' x *
                  ∏ i : Fin m, ξ (x i, y i) (x' i, y' i)) *
                    ∑ r₂ : Fin R, (w r₂ : ℂ) * pureTensorPow (v r₂) m y' y := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          simp_rw [hy']
          exact sum_weight_pureTensorPow_mul_eq hdes y
            (fun y' ↦ (w r₁ : ℂ) * pureTensorPow (v r₁) m x' x *
              ∏ i : Fin m, ξ (x i, y i) (x' i, y' i))
        simp_rw [hx']
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
      simp_rw [hy]; rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
    simp_rw [hx]; rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
  simp_rw [hr1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hσ_step (σ : Equiv.Perm (Fin m)) :
      (∑ r₁ : Fin R, ∑ x : Fin m → S, ∑ y : Fin m → S, ∑ x' : Fin m → S,
          (w r₁ : ℂ) * pureTensorPow (v r₁) m x' x *
            ∏ i : Fin m, ξ (x i, y i) (x' i, y (σ i))) =
        (c : ℂ) * ∑ π : Equiv.Perm (Fin m), ∑ x : Fin m → S, ∑ y : Fin m → S,
          ∏ i : Fin m, ξ (x i, y i) (x (π i), y (σ i)) := by
    rw [Finset.sum_comm]
    have hx2 (x : Fin m → S) :
        (∑ r₁ : Fin R, ∑ y : Fin m → S, ∑ x' : Fin m → S,
            (w r₁ : ℂ) * pureTensorPow (v r₁) m x' x *
              ∏ i : Fin m, ξ (x i, y i) (x' i, y (σ i))) =
          (c : ℂ) * ∑ π : Equiv.Perm (Fin m), ∑ y : Fin m → S,
            ∏ i : Fin m, ξ (x i, y i) (x (π i), y (σ i)) := by
      rw [Finset.sum_comm]
      have hy2 (y : Fin m → S) :
          (∑ r₁ : Fin R, ∑ x' : Fin m → S,
              (w r₁ : ℂ) * pureTensorPow (v r₁) m x' x *
                ∏ i : Fin m, ξ (x i, y i) (x' i, y (σ i))) =
            (c : ℂ) * ∑ π : Equiv.Perm (Fin m),
              ∏ i : Fin m, ξ (x i, y i) (x (π i), y (σ i)) := by
        rw [Finset.sum_comm]
        have hx'2 (x' : Fin m → S) :
            (∑ r₁ : Fin R, (w r₁ : ℂ) * pureTensorPow (v r₁) m x' x *
                ∏ i : Fin m, ξ (x i, y i) (x' i, y (σ i))) =
              (∏ i : Fin m, ξ (x i, y i) (x' i, y (σ i))) *
                ∑ r₁ : Fin R, (w r₁ : ℂ) * pureTensorPow (v r₁) m x' x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hx'2]
        exact sum_weight_pureTensorPow_mul_eq hdes x
          (fun x' ↦ ∏ i : Fin m, ξ (x i, y i) (x' i, y (σ i)))
      simp_rw [hy2, ← Finset.mul_sum]; congr 1; exact Finset.sum_comm
    simp_rw [hx2, ← Finset.mul_sum]; congr 1; exact Finset.sum_comm
  simp_rw [hσ_step, ← Finset.mul_sum]
  rw [← mul_assoc, ← sq, Finset.sum_comm]

private lemma twoSided_bound_of_designs {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {R : ℕ} {w : Fin R → ℝ} {v : Fin R → S → ℂ} (hw : ∀ r, 0 ≤ w r)
    (hdes₂ : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) 2) =
      ((Nat.choose (2 + Fintype.card S - 1) 2 : ℝ)⁻¹ : ℂ) • symProj S 2)
    (hdes₄ : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) 4) =
      ((Nat.choose (4 + Fintype.card S - 1) 4 : ℝ)⁻¹ : ℂ) • symProj S 4)
    {ξ : Matrix (S × S) (S × S) ℂ} (hξ : ξ.IsHermitian)
    (hptL : ξ.partialTraceLeft = 0) (hptR : ξ.partialTraceRight = 0) :
    Matrix.schattenNorm 1 ξ ≤
      9 * ((Fintype.card S : ℝ) + 1) *
        ∑ r₁ : Fin R, ∑ r₂ : Fin R, |icTwoSidedProb (designPOVM w v) ξ r₁ r₂| := by
  let d := Fintype.card S
  have hd1 : 1 ≤ d := Fintype.card_pos
  let D : ℝ := (d : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr hd1
  let K₀ : ℝ := D * (D + 1)
  have hK₀_pos : 0 < K₀ := by positivity
  let K : ℝ := K₀ ^ 2
  have hK_pos : 0 < K := sq_pos_of_pos hK₀_pos
  let F : ℝ := ∑ p : S × S, ∑ q : S × S, ‖ξ p q‖ ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let W : Fin R × Fin R → ℝ := fun p ↦ w p.1 * w p.2
  have hW_nn : ∀ p, 0 ≤ W p := fun p ↦ mul_nonneg (hw p.1) (hw p.2)
  let a : Fin R × Fin R → ℝ := fun p ↦ |(twoSidedExp (v p.1) (v p.2) ξ).re|
  have ha_nn : ∀ p, 0 ≤ a p := fun p ↦ abs_nonneg _
  let M₁ := ∑ p : Fin R × Fin R, W p * a p
  let M₂ := ∑ p : Fin R × Fin R, W p * a p ^ 2
  let M₄ := ∑ p : Fin R × Fin R, W p * a p ^ 4
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun p _ ↦ mul_nonneg (hW_nn p) (ha_nn p)
  have hM₂_eq : M₂ = K⁻¹ * F := by
    have hcoe : (M₂ : ℂ) = ((K⁻¹ * F : ℝ) : ℂ) := by
      calc (M₂ : ℂ)
          = ∑ r₁ : Fin R, ∑ r₂ : Fin R,
              (w r₁ : ℂ) * (w r₂ : ℂ) * twoSidedExp (v r₁) (v r₂) ξ ^ 2 := by
              rw [show M₂ = ∑ r₁ : Fin R, ∑ r₂ : Fin R, (w r₁ * w r₂) * a (r₁, r₂) ^ 2 from
                Fintype.sum_prod_type _, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
              dsimp only [a]
              rw [sq_abs, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
                twoSidedExp_coe_re (v r₁) (v r₂) hξ]
        _ = ((K₀⁻¹ : ℝ) : ℂ) ^ 2 *
              ∑ π : Equiv.Perm (Fin 2), ∑ σ : Equiv.Perm (Fin 2),
                ∑ x : Fin 2 → S, ∑ y : Fin 2 → S,
                  ∏ i : Fin 2, ξ (x i, y i) (x (π i), y (σ i)) := by
              rw [avg_twoSidedExp_pow hdes₂ ξ, choose_two_mul_fact d hd1]
        _ = ((K⁻¹ * F : ℝ) : ℂ) := by
              rw [Finset.sum_eq_single_of_mem (Equiv.swap 0 1) (Finset.mem_univ _) fun π _ hπ ↦ by
                rcases perm_fin_two_cases π with rfl | rfl
                · exact Finset.sum_eq_zero fun σ _ ↦
                    sum_prod_eq_zero_of_fixed_left hptL 1 σ (i₀ := 0) rfl
                · exact absurd rfl hπ]
              rw [Finset.sum_eq_single_of_mem (Equiv.swap 0 1) (Finset.mem_univ _) fun σ _ hσ ↦ by
                rcases perm_fin_two_cases σ with rfl | rfl
                · exact sum_prod_eq_zero_of_fixed_right hptR (Equiv.swap 0 1) 1 (i₀ := 0) rfl
                · exact absurd rfl hσ]
              rw [sum_prod_swap_two_eq_frob hξ]
              dsimp only [K, F]
              push_cast; ring
    exact Complex.ofReal_injective hcoe
  have hM₄_le : M₄ ≤ 9 ^ 2 * K⁻¹ ^ 2 * F ^ 2 := by
    let den : ℝ := D * (D + 1) * (D + 2) * (D + 3)
    have hden_pos : 0 < den := by positivity
    have hcoe : (M₄ : ℂ) =
        ((den⁻¹ : ℝ) : ℂ) ^ 2 *
          ∑ π : Equiv.Perm (Fin 4), ∑ σ : Equiv.Perm (Fin 4),
            ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
              ∏ i : Fin 4, ξ (x i, y i) (x (π i), y (σ i)) := by
      calc (M₄ : ℂ)
          = ∑ r₁ : Fin R, ∑ r₂ : Fin R,
              (w r₁ : ℂ) * (w r₂ : ℂ) * twoSidedExp (v r₁) (v r₂) ξ ^ 4 := by
              rw [show M₄ = ∑ r₁ : Fin R, ∑ r₂ : Fin R, (w r₁ * w r₂) * a (r₁, r₂) ^ 4 from
                Fintype.sum_prod_type _, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
              have habs4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
                calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
                  _ = (x ^ 2) ^ 2 := by rw [sq_abs]
                  _ = x ^ 4 := by ring
              dsimp only [a]
              rw [habs4, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
                twoSidedExp_coe_re (v r₁) (v r₂) hξ]
        _ = _ := by
              rw [avg_twoSidedExp_pow hdes₄ ξ, choose_four_mul_fact d hd1]
    have hM₄_nn : 0 ≤ M₄ :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (hW_nn p) (pow_nonneg (ha_nn p) 4)
    have hnorm : M₄ = ‖(M₄ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hM₄_nn]
    let derSet := Finset.univ.filter fun τ : Equiv.Perm (Fin 4) ↦ ∀ u : Fin 4, τ u ≠ u
    have hfilt :
        (∑ π : Equiv.Perm (Fin 4), ∑ σ : Equiv.Perm (Fin 4),
            ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
              ∏ i : Fin 4, ξ (x i, y i) (x (π i), y (σ i))) =
          ∑ π ∈ derSet, ∑ σ ∈ derSet,
            ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
              ∏ i : Fin 4, ξ (x i, y i) (x (π i), y (σ i)) := by
      have hπ_sub :
          (∑ π : Equiv.Perm (Fin 4), ∑ σ : Equiv.Perm (Fin 4),
              ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
                ∏ i : Fin 4, ξ (x i, y i) (x (π i), y (σ i))) =
            ∑ π ∈ derSet, ∑ σ : Equiv.Perm (Fin 4),
              ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
                ∏ i : Fin 4, ξ (x i, y i) (x (π i), y (σ i)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun π _ hπ ↦ ?_
        simp only [derSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          not_ne_iff] at hπ
        obtain ⟨u₀, hu₀⟩ := hπ
        exact Finset.sum_eq_zero fun σ _ ↦ sum_prod_eq_zero_of_fixed_left hptL π σ hu₀
      rw [hπ_sub]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ ?_
      simp only [derSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_ne_iff] at hσ
      obtain ⟨u₀, hu₀⟩ := hσ
      exact sum_prod_eq_zero_of_fixed_right hptR π σ hu₀
    have hsum_norm :
        ‖∑ π ∈ derSet, ∑ σ ∈ derSet,
            ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
              ∏ i : Fin 4, ξ (x i, y i) (x (π i), y (σ i))‖ ≤ 81 * F ^ 2 := by
      refine (norm_sum_le derSet _).trans ?_
      have hinner (π : Equiv.Perm (Fin 4)) (hπ : π ∈ derSet) :
          ‖∑ σ ∈ derSet, ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
              ∏ i : Fin 4, ξ (x i, y i) (x (π i), y (σ i))‖ ≤ 9 * F ^ 2 := by
        refine (norm_sum_le derSet _).trans ?_
        calc ∑ σ ∈ derSet, ‖∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
                ∏ i : Fin 4, ξ (x i, y i) (x (π i), y (σ i))‖
            ≤ ∑ _σ ∈ derSet, F ^ 2 := Finset.sum_le_sum fun σ hσ ↦
                norm_sum_prod_derangement_le_frobenius_pow_four ξ π σ
                  (Finset.mem_filter.mp hπ).2 (Finset.mem_filter.mp hσ).2
          _ = 9 * F ^ 2 := by
                rw [Finset.sum_const, card_derangements_fin_four, nsmul_eq_mul]; norm_num
      calc ∑ π ∈ derSet, ‖∑ σ ∈ derSet, ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
              ∏ i : Fin 4, ξ (x i, y i) (x (π i), y (σ i))‖
          ≤ ∑ _π ∈ derSet, (9 * F ^ 2) := Finset.sum_le_sum hinner
        _ = 81 * F ^ 2 := by
              rw [Finset.sum_const, card_derangements_fin_four, nsmul_eq_mul]; ring
    have hden_ge : K ≤ den := by dsimp only [K, K₀, den]; nlinarith
    have hinv_le : den⁻¹ ^ 2 ≤ K⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hden_pos.le) (inv_anti₀ hK_pos hden_ge) 2
    rw [hnorm, hcoe, hfilt, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
    calc den⁻¹ ^ 2 *
          ‖∑ π ∈ derSet, ∑ σ ∈ derSet,
              ∑ x : Fin 4 → S, ∑ y : Fin 4 → S,
                ∏ i : Fin 4, ξ (x i, y i) (x (π i), y (σ i))‖
        ≤ den⁻¹ ^ 2 * (81 * F ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_norm (sq_nonneg _)
      _ ≤ K⁻¹ ^ 2 * (81 * F ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = 9 ^ 2 * K⁻¹ ^ 2 * F ^ 2 := by ring
  have hfrob : Real.sqrt F ≤ 9 * K₀ * M₁ := by
    have h1 := frob_le_of_moments hK_pos (by norm_num) hF_nn hM₁_nn
      (weighted_sq_cubed_le_mul_fourth Finset.univ W a (fun p _ ↦ hW_nn p) (fun p _ ↦ ha_nn p))
      hM₂_eq hM₄_le
    rwa [show Real.sqrt K = K₀ from Real.sqrt_sq hK₀_pos.le] at h1
  have hD2M₁ : D ^ 2 * M₁ =
      ∑ r₁ : Fin R, ∑ r₂ : Fin R, |icTwoSidedProb (designPOVM w v) ξ r₁ r₂| := by
    dsimp only [M₁, W, a]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [icTwoSidedProb_designPOVM, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg D),
      abs_of_nonneg (mul_nonneg (hw r₁) (hw r₂))]
    dsimp only [D]; ring
  calc Matrix.schattenNorm 1 ξ
      ≤ D * Real.sqrt F := schattenNorm_one_le_card_mul_sqrt_frob ξ
    _ ≤ D * (9 * K₀ * M₁) := mul_le_mul_of_nonneg_left hfrob hD_pos.le
    _ = 9 * (D + 1) * (D ^ 2 * M₁) := by dsimp only [K₀]; ring
    _ = 9 * (D + 1) *
          ∑ r₁ : Fin R, ∑ r₂ : Fin R, |icTwoSidedProb (designPOVM w v) ξ r₁ r₂| := by
        rw [hD2M₁]

/-! ### 6. Combined Informationally Complete POVM Theorem and Dimension Helpers -/

/-- **Informationally complete 4-design POVM with one-sided and two-sided distortion bounds**:
for any nonempty finite alphabet `S`, there exists a finite POVM `M : Fin R → Matrix S S ℂ` with
`1 ≤ R ≤ |S| ^ 8` outcomes simultaneously satisfying:
1. One-sided quantum-classical distortion `3 * √(|S| * (|S| + 1))` on bipartite Hermitian matrices
   `ξ` with `ξ.partialTraceRight = 0`.
2. Two-sided classical-classical distortion `9 * (|S| + 1)` on bipartite Hermitian matrices `ξ`
   with `ξ.partialTraceLeft = 0` and `ξ.partialTraceRight = 0`. -/
theorem exists_icPOVM_distortion (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] :
    ∃ (R : ℕ) (M : Fin R → Matrix S S ℂ),
      1 ≤ R ∧ R ≤ Fintype.card S ^ 8 ∧ Matrix.IsPOVM M ∧
      (∀ ξ : Matrix (S × S) (S × S) ℂ, ξ.IsHermitian → ξ.partialTraceRight = 0 →
        Matrix.schattenNorm 1 ξ ≤
          3 * Real.sqrt ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1)) *
            ∑ r : Fin R, Matrix.schattenNorm 1 (icOneSidedBlock M ξ r)) ∧
      (∀ ξ : Matrix (S × S) (S × S) ℂ,
        ξ.IsHermitian → ξ.partialTraceLeft = 0 → ξ.partialTraceRight = 0 →
        Matrix.schattenNorm 1 ξ ≤
          9 * ((Fintype.card S : ℝ) + 1) *
            ∑ r₁ : Fin R, ∑ r₂ : Fin R, |icTwoSidedProb M ξ r₁ r₂|) := by
  obtain ⟨R, w, v, hR1, hR8, hw, _, hv, hdes₄⟩ := exists_spherical_four_design_le_pow_eight S
  have hd : 1 ≤ Fintype.card S := Fintype.card_pos
  have hdes₄' : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) (3 + 1)) =
      ((Nat.choose (3 + Fintype.card S) (3 + 1) : ℝ)⁻¹ : ℂ) • symProj S (3 + 1) := by
    simpa [show 4 + Fintype.card S - 1 = 3 + Fintype.card S by omega] using hdes₄
  have hdes₃ := spherical_design_pred hv hdes₄'
  have hdes₃' : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) (2 + 1)) =
      ((Nat.choose (2 + Fintype.card S) (2 + 1) : ℝ)⁻¹ : ℂ) • symProj S (2 + 1) := by
    simpa [show 3 + Fintype.card S - 1 = 2 + Fintype.card S by omega] using hdes₃
  have hdes₂ := spherical_design_pred hv hdes₃'
  have hdes₂' : (∑ r : Fin R, (w r : ℂ) • pureTensorPow (v r) (1 + 1)) =
      ((Nat.choose (1 + Fintype.card S) (1 + 1) : ℝ)⁻¹ : ℂ) • symProj S (1 + 1) := by
    simpa [show 2 + Fintype.card S - 1 = 1 + Fintype.card S by omega] using hdes₂
  have hdes₁ := spherical_design_pred hv hdes₂'
  refine ⟨R, designPOVM w v, hR1, hR8, isPOVM_designPOVM hw hdes₁,
    fun ξ hξ hptR ↦ oneSided_bound_of_designs hw hdes₂ hdes₄ hξ hptR,
    fun ξ hξ hptL hptR ↦ twoSided_bound_of_designs hw hdes₂ hdes₄ hξ hptL hptR⟩

/-- Linear dimension upper bound `3 * √(d * (d + 1)) ≤ 3 * √2 * d` for `1 ≤ d`. -/
theorem oneSided_distortion_le_sqrt_two {d : ℝ} (hd : 1 ≤ d) :
    3 * Real.sqrt (d * (d + 1)) ≤ 3 * Real.sqrt 2 * d := by
  have hd0 : 0 ≤ d := by linarith
  have hsq : d * (d + 1) ≤ 2 * d ^ 2 := by nlinarith
  calc 3 * Real.sqrt (d * (d + 1))
      ≤ 3 * Real.sqrt (2 * d ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (by norm_num)
    _ = 3 * Real.sqrt 2 * d := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hd0]; ring

/-- Sharper linear dimension upper bound `3 * √(d * (d + 1)) ≤ 3 * √(3 / 2) * d` for `2 ≤ d`. -/
theorem oneSided_distortion_le_sqrt_three_halves {d : ℝ} (hd : 2 ≤ d) :
    3 * Real.sqrt (d * (d + 1)) ≤ 3 * Real.sqrt (3 / 2) * d := by
  have hd0 : 0 ≤ d := by linarith
  have hsq : d * (d + 1) ≤ 3 / 2 * d ^ 2 := by nlinarith
  calc 3 * Real.sqrt (d * (d + 1))
      ≤ 3 * Real.sqrt (3 / 2 * d ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (by norm_num)
    _ = 3 * Real.sqrt (3 / 2) * d := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hd0]; ring

/-- Linear dimension upper bound `9 * (d + 1) ≤ 18 * d` for `1 ≤ d`. -/
theorem twoSided_distortion_le_eighteen {d : ℝ} (hd : 1 ≤ d) :
    9 * (d + 1) ≤ 18 * d := by
  linarith

/-- Sharper linear dimension upper bound `9 * (d + 1) ≤ 27 / 2 * d` for `2 ≤ d`. -/
theorem twoSided_distortion_le_twentySeven_div_two {d : ℝ} (hd : 2 ≤ d) :
    9 * (d + 1) ≤ 27 / 2 * d := by
  linarith

end Papers.arxiv_2410_08322
