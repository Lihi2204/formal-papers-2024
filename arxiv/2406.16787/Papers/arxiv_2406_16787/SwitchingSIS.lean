module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maisha Islam Sejunti, Dane Taylor, Naoki
   Masuda, "A Parrondo paradox in susceptible-infectious-susceptible dynamics over periodic
   temporal networks", arXiv:2406.16787 (v3), https://arxiv.org/abs/2406.16787, DOI:
   https://doi.org/10.1016/j.mbs.2024.109336. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16787.StaticPersistence
public import Papers.arxiv_2406_16787.SwitchingFloquet

import PaperLib.LinearAlgebra.Matrix.Metzler
import PaperLib.LinearAlgebra.Matrix.MetzlerPerron
import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
import PaperLib.LinearAlgebra.Matrix.PerronReducible
import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Switching SIS Monodromy Entrywise Bounds and Perron--Frobenius Positivity

Formalization of the matrix-exponential strict positivity theorem (Appendix A, Eq. (A.1)),
diagonal lower bounds, time-averaged comparison, and
primitivity/irreducibility of `monodromySwitch` from Section `\label{sec:SIS_temporal}` and
Appendix A of `manuscript_final.tex` (`arXiv:2406.16787v3`).

## Main declarations

* `one_add_le_exp_of_isEntrywiseNonneg`, `one_le_exp_diag_of_isEntrywiseNonneg`,
  `le_exp_of_isEntrywiseNonneg`, `exp_smul_le_exp_smul_of_le`: entrywise comparison bounds for
  matrix exponentials of nonnegative matrices.
* `isPrimitive_of_isIrreducible_diag_pos_entrywise`, `exp_smul_pos_of_isIrreducible`: primitivity
  criterion and strict entrywise positivity of `NormedSpace.exp (t • A)` for irreducible `A ≥ 0`
  (Section 2.3 and Appendix A).
* `monodromySwitch_isEntrywiseNonneg`, `exp_neg_mul_le_monodromySwitch_diag`,
  `stage_mul_le_monodromySwitch`, `timeAvgAdj_smul_le_monodromySwitch`: unconditional nonnegativity,
  diagonal lower bound $e^{-\mu T} \le \mathcal{T}_{ii}$, stage lower bounds, and
  $\overline{\mathbf{A}}$ comparison for `monodromySwitch`.
* `perronRoot_monodromySwitch_pos`, `isPrimitive_monodromySwitch_of_isIrreducible_timeAvgAdj`,
  `isIrreducible_monodromySwitch_of_isIrreducible_timeAvgAdj`: strict Perron positivity and
  primitivity/irreducibility of $\mathcal{T}$ under irreducible `timeAvgAdj`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2406_16787

/-! ### Matrix Exponential Entrywise Bounds and Monodromy Positivity -/

section MonodromyPerron

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def toEndCLM :
    Matrix ι ι ℝ ≃ₐ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext x i
    change ((Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap)) x) i = T x i
    rw [Matrix.toLin'_toMatrix']
    rfl
  map_mul' A B := by
    ext x i
    change (Matrix.toLin' (A * B) x) i = (Matrix.toLin' A (Matrix.toLin' B x)) i
    rw [Matrix.toLin'_mul]; rfl
  map_add' A B := by
    ext x i
    change (Matrix.toLin' (A + B) x) i = (Matrix.toLin' A x) i + (Matrix.toLin' B x) i
    simp
  commutes' c := by
    ext x i
    change (Matrix.toLin' (algebraMap ℝ (Matrix ι ι ℝ) c) x) i =
      (algebraMap ℝ ((ι → ℝ) →L[ℝ] (ι → ℝ)) c x) i
    simp [Algebra.algebraMap_eq_smul_one]

private theorem continuous_toEndCLM_symm : Continuous (toEndCLM (ι := ι)).symm := by
  refine continuous_matrix fun i j ↦ ?_
  have h : (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ (toEndCLM (ι := ι)).symm T i j) =
      fun T ↦ T (Pi.single j 1) i := by
    funext T
    have h1 : toEndCLM ((toEndCLM (ι := ι)).symm T) (Pi.single j 1) i =
        ((toEndCLM (ι := ι)).symm T) i j := by
      change (((toEndCLM (ι := ι)).symm T) *ᵥ Pi.single j 1) i = ((toEndCLM (ι := ι)).symm T) i j
      rw [Matrix.mulVec_single_one]; rfl
    rw [← h1, AlgEquiv.apply_symm_apply]
  rw [h]
  exact (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1)).continuous

private theorem hasSum_exp_apply (B : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (B ^ n) i j)) (NormedSpace.exp B i j) := by
  have hsum_end : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (toEndCLM B) ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM B)
  have hhas_mat : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • B ^ n)
      ((toEndCLM (ι := ι)).symm (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (toEndCLM B) ^ n)) := by
    have h := hsum_end.hasSum.map (toEndCLM (ι := ι)).symm.toAddMonoidHom (continuous_toEndCLM_symm)
    simpa [Function.comp_def, map_smul, map_pow] using h
  have hexp_eq : NormedSpace.exp B =
      (toEndCLM (ι := ι)).symm (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (toEndCLM B) ^ n) := by
    rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only; exact hhas_mat.tsum_eq
  have hhas_exp : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • B ^ n) (NormedSpace.exp B) := by
    rwa [hexp_eq]
  let ev : Matrix ι ι ℝ →+ ℝ :=
    { toFun := fun M ↦ M i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hmap : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • B ^ n) i j) (NormedSpace.exp B i j) :=
    hhas_exp.map ev (continuous_apply_apply i j)
  simpa only [Matrix.smul_apply, smul_eq_mul] using hmap

/-- For an entrywise nonnegative matrix `B`, `1 + B ≤ NormedSpace.exp B` entrywise. -/
theorem one_add_le_exp_of_isEntrywiseNonneg {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (i j : ι) : ((1 : Matrix ι ι ℝ) + B) i j ≤ NormedSpace.exp B i j := by
  have hsum := hasSum_exp_apply B i j
  have hnn : ∀ n : ℕ, 0 ≤ ((n.factorial : ℝ)⁻¹ * (B ^ n) i j) := fun n ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hB.pow n i j)
  have hpart : ∑ n ∈ Finset.range 2, ((n.factorial : ℝ)⁻¹ * (B ^ n) i j) ≤
      NormedSpace.exp B i j := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range 2) (fun n _ ↦ hnn n)
  simpa [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one]
    using hpart

/-- Entrywise lower bound `1 ≤ NormedSpace.exp B i i` for nonnegative `B`. -/
theorem one_le_exp_diag_of_isEntrywiseNonneg {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (i : ι) : 1 ≤ NormedSpace.exp B i i := by
  have h := one_add_le_exp_of_isEntrywiseNonneg hB i i
  simp only [Matrix.add_apply, Matrix.one_apply_eq] at h
  linarith [hB i i]

/-- Entrywise lower bound `B i j ≤ NormedSpace.exp B i j` for nonnegative `B`. -/
theorem le_exp_of_isEntrywiseNonneg {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg) (i j : ι) :
    B i j ≤ NormedSpace.exp B i j := by
  have h := one_add_le_exp_of_isEntrywiseNonneg hB i j
  have h1 : (0 : ℝ) ≤ (1 : Matrix ι ι ℝ) i j := Matrix.isEntrywiseNonneg_one i j
  simp only [Matrix.add_apply] at h
  linarith

/-- Entrywise monotonicity of `s ↦ NormedSpace.exp (s • A)` for `A.IsEntrywiseNonneg`. -/
theorem exp_smul_le_exp_smul_of_le {A : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (i j : ι) :
    NormedSpace.exp (s • A) i j ≤ NormedSpace.exp (t • A) i j := by
  have hcomm : Commute (s • A) ((t - s) • A) := ((Commute.refl A).smul_left s).smul_right (t - s)
  have hsplit : t • A = s • A + (t - s) • A := by rw [← add_smul, add_sub_cancel]
  have hE1 : (NormedSpace.exp (s • A)).IsEntrywiseNonneg := (hA.smul hs).exp
  have hE2nn : ((t - s) • A).IsEntrywiseNonneg := hA.smul (sub_nonneg.mpr hst)
  have hE2 := hE2nn.exp
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_apply]
  have hle : NormedSpace.exp (s • A) i j * 1 ≤
      NormedSpace.exp (s • A) i j * NormedSpace.exp ((t - s) • A) j j :=
    mul_le_mul_of_nonneg_left (one_le_exp_diag_of_isEntrywiseNonneg hE2nn j) (hE1 i j)
  calc NormedSpace.exp (s • A) i j
    _ = NormedSpace.exp (s • A) i j * 1 := (mul_one _).symm
    _ ≤ NormedSpace.exp (s • A) i j * NormedSpace.exp ((t - s) • A) j j := hle
    _ ≤ ∑ r : ι, NormedSpace.exp (s • A) i r * NormedSpace.exp ((t - s) • A) r j :=
        Finset.single_le_sum (f := fun r ↦ NormedSpace.exp (s • A) i r *
          NormedSpace.exp ((t - s) • A) r j) (fun r _ ↦ mul_nonneg (hE1 i r) (hE2 r j))
          (Finset.mem_univ j)

private theorem isEntrywiseNonneg_listProd (L : List (Matrix ι ι ℝ))
    (hL : ∀ M ∈ L, M.IsEntrywiseNonneg) : L.prod.IsEntrywiseNonneg := by
  induction L with
  | nil => simpa using Matrix.isEntrywiseNonneg_one
  | cons M L ih =>
    rw [List.prod_cons]
    exact (hL M (by simp)).mul (ih fun N hN ↦ hL N (by simp [hN]))

private theorem listProd_diag_ge_one (L : List (Matrix ι ι ℝ))
    (hnn : ∀ M ∈ L, M.IsEntrywiseNonneg) (hdiag : ∀ M ∈ L, ∀ i, 1 ≤ M i i) (i : ι) :
    1 ≤ L.prod i i := by
  induction L with
  | nil => simp
  | cons M L ih =>
    have hLnn : L.prod.IsEntrywiseNonneg :=
      isEntrywiseNonneg_listProd L fun N hN ↦ hnn N (by simp [hN])
    have hLdiag : 1 ≤ L.prod i i := ih (fun N hN ↦ hnn N (by simp [hN]))
      (fun N hN ↦ hdiag N (by simp [hN]))
    rw [List.prod_cons, Matrix.mul_apply]
    have hterm : 1 ≤ M i i * L.prod i i :=
      one_le_mul_of_one_le_of_one_le (hdiag M (by simp) i) hLdiag
    exact hterm.trans (Finset.single_le_sum
      (f := fun r ↦ M i r * L.prod r i)
      (fun r _ ↦ mul_nonneg (hnn M (by simp) i r) (hLnn r i)) (Finset.mem_univ i))

private theorem listProd_ge_mem (L : List (Matrix ι ι ℝ))
    (hnn : ∀ M ∈ L, M.IsEntrywiseNonneg) (hdiag : ∀ M ∈ L, ∀ i, 1 ≤ M i i)
    {M : Matrix ι ι ℝ} (hM : M ∈ L) (i j : ι) : M i j ≤ L.prod i j := by
  induction L with
  | nil => simp at hM
  | cons X L ih =>
    have hXnn : X.IsEntrywiseNonneg := hnn X (by simp)
    have hLnn : L.prod.IsEntrywiseNonneg :=
      isEntrywiseNonneg_listProd L fun N hN ↦ hnn N (by simp [hN])
    rw [List.prod_cons, Matrix.mul_apply]
    rcases List.mem_cons.mp hM with rfl | hML
    · have hLjj : 1 ≤ L.prod j j := listProd_diag_ge_one L (fun N hN ↦ hnn N (by simp [hN]))
        (fun N hN ↦ hdiag N (by simp [hN])) j
      calc M i j = M i j * 1 := (mul_one _).symm
        _ ≤ M i j * L.prod j j := mul_le_mul_of_nonneg_left hLjj (hXnn i j)
        _ ≤ ∑ r : ι, M i r * L.prod r j := Finset.single_le_sum
            (f := fun r ↦ M i r * L.prod r j)
            (fun r _ ↦ mul_nonneg (hXnn i r) (hLnn r j)) (Finset.mem_univ j)
    · have hih := ih (fun N hN ↦ hnn N (by simp [hN])) (fun N hN ↦ hdiag N (by simp [hN])) hML
      calc M i j ≤ L.prod i j := hih
        _ = 1 * L.prod i j := (one_mul _).symm
        _ ≤ X i i * L.prod i j := mul_le_mul_of_nonneg_right (hdiag X (by simp) i) (hLnn i j)
        _ ≤ ∑ r : ι, X i r * L.prod r j := Finset.single_le_sum
            (f := fun r ↦ X i r * L.prod r j)
            (fun r _ ↦ mul_nonneg (hXnn i r) (hLnn r j)) (Finset.mem_univ i)

private theorem exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (hsum : 0 < ∑ a ∈ s, f a) : ∃ a ∈ s, 0 < f a := by
  by_contra hnone
  push Not at hnone
  exact absurd (Finset.sum_nonpos hnone) hsum.not_ge

/-- Any nonnegative matrix `P` with strictly positive diagonal that dominates every strictly
positive entry of an irreducible matrix `A` is primitive. -/
theorem isPrimitive_of_isIrreducible_diag_pos_entrywise {P A : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hdiag : ∀ i : ι, 0 < P i i) (hA : A.IsIrreducible)
    (hdom : ∀ i j : ι, 0 < A i j → 0 < P i j) : P.IsPrimitive := by
  classical
  have hAnn : A.IsEntrywiseNonneg := hA.nonneg
  have hpow_dom : ∀ (m : ℕ) (i j : ι), 0 < (A ^ m) i j → 0 < (P ^ m) i j := by
    intro m
    induction m with
    | zero => intro i j hij; simpa using hij
    | succ m ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply] at hij ⊢
      obtain ⟨r, _, hr⟩ := exists_pos_of_sum_pos hij
      have hAm_pos : 0 < (A ^ m) i r := by
        by_contra hle
        exact absurd (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (hAnn r j)) hr.not_ge
      have hArj_pos : 0 < A r j := by
        by_contra hle
        exact absurd (mul_nonpos_of_nonneg_of_nonpos (hAnn.pow m i r) (not_lt.mp hle)) hr.not_ge
      have hprod_pos : 0 < (P ^ m) i r * P r j := mul_pos (ih i r hAm_pos) (hdom r j hArj_pos)
      exact hprod_pos.trans_le (Finset.single_le_sum
        (f := fun s ↦ (P ^ m) i s * P s j)
        (fun s _ ↦ mul_nonneg (hP.pow m i s) (hP s j)) (Finset.mem_univ r))
  have hdiag_pow : ∀ (k : ℕ) (i : ι), 0 < (P ^ k) i i := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact (mul_pos ih (hdiag i)).trans_le (Finset.single_le_sum
        (f := fun s ↦ (P ^ k) i s * P s i)
        (fun s _ ↦ mul_nonneg (hP.pow k i s) (hP s i)) (Finset.mem_univ i))
  have hacc : ∀ p : ι × ι, ∃ k > 0, 0 < (A ^ k) p.1 p.2 := fun p ↦
    (Matrix.isIrreducible_iff_exists_pow_pos hAnn).mp hA p.1 p.2
  let m : ι × ι → ℕ := fun p ↦ Nat.find (hacc p)
  let K : ℕ := 1 + Finset.univ.sup m
  have hK_pos : 0 < K := by dsimp [K]; omega
  refine ⟨hP, ⟨K, hK_pos, fun i j ↦ ?_⟩⟩
  have hm_spec := Nat.find_spec (hacc (i, j))
  have hm_le : m (i, j) ≤ K :=
    (Finset.le_sup (f := m) (Finset.mem_univ (i, j))).trans (Nat.le_add_left _ 1)
  have hPm : 0 < (P ^ m (i, j)) i j := hpow_dom (m (i, j)) i j hm_spec.2
  rw [show K = m (i, j) + (K - m (i, j)) by omega, pow_add, Matrix.mul_apply]
  exact (mul_pos hPm (hdiag_pow (K - m (i, j)) j)).trans_le (Finset.single_le_sum
    (f := fun s ↦ (P ^ m (i, j)) i s * (P ^ (K - m (i, j))) s j)
    (fun s _ ↦ mul_nonneg (hP.pow _ i s) (hP.pow _ s j)) (Finset.mem_univ j))

/-- If `A` is irreducible and `0 < t`, then `NormedSpace.exp (t • A)` is entrywise strictly
positive (Sec. 2.3 L406--409 and Appendix A, Eq. (A.1)). -/
theorem exp_smul_pos_of_isIrreducible {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {t : ℝ}
    (ht : 0 < t) (i j : ι) : 0 < NormedSpace.exp (t • A) i j := by
  have h1nn : (1 : Matrix ι ι ℝ).IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_one
  have h1A_prim : ((1 : Matrix ι ι ℝ) + A).IsPrimitive :=
    isPrimitive_of_isIrreducible_diag_pos_entrywise
      (h1nn.add hA.nonneg)
      (fun r ↦ by simp only [Matrix.add_apply, Matrix.one_apply_eq]; linarith [hA.nonneg r r])
      hA (fun r s hrs ↦ by
        simp only [Matrix.add_apply]
        linarith [h1nn r s])
  obtain ⟨k, hk, hkpos⟩ := h1A_prim.exists_pos_pow
  have hirr : A.IsIrreducibleMetzler :=
    ⟨fun r s _ ↦ hA.nonneg r s, 1, k, hk, by simpa using hkpos⟩
  exact hirr.exp_smul_pos ht i j

/-- Nonnegativity of `monodromySwitch A tau beta mu` for nonnegative stage matrices, `0 ≤ beta`,
and nonnegative durations `tau`. -/
theorem monodromySwitch_isEntrywiseNonneg {k : ℕ} {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    {beta : ℝ} (hb : 0 ≤ beta) (mu : ℝ) :
    (monodromySwitch A tau beta mu).IsEntrywiseNonneg := by
  rw [monodromySwitch_def]
  refine (isEntrywiseNonneg_listProd _ fun M hM ↦ ?_).smul (Real.exp_pos _).le
  rw [List.mem_reverse, List.mem_ofFn] at hM
  obtain ⟨l, rfl⟩ := hM
  exact ((hA l).smul (mul_nonneg hb (htau l))).exp

/-- Unconditional positive diagonal lower bound
`Real.exp (-(mu * switchingPeriod tau)) ≤ monodromySwitch A tau beta mu i i`. -/
theorem exp_neg_mul_le_monodromySwitch_diag {k : ℕ} {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    {beta : ℝ} (hb : 0 ≤ beta) (mu : ℝ) (i : ι) :
    Real.exp (-(mu * switchingPeriod tau)) ≤ monodromySwitch A tau beta mu i i := by
  rw [monodromySwitch_def, Matrix.smul_apply, smul_eq_mul]
  refine le_mul_of_one_le_right (Real.exp_pos _).le (listProd_diag_ge_one _ (fun M hM ↦ ?_)
    (fun M hM r ↦ ?_) i)
  · rw [List.mem_reverse, List.mem_ofFn] at hM
    obtain ⟨l, rfl⟩ := hM
    exact ((hA l).smul (mul_nonneg hb (htau l))).exp
  · rw [List.mem_reverse, List.mem_ofFn] at hM
    obtain ⟨l, rfl⟩ := hM
    exact one_le_exp_diag_of_isEntrywiseNonneg ((hA l).smul (mul_nonneg hb (htau l))) r

/-- Stagewise entrywise lower bound on `monodromySwitch`: for every `l : Fin k`,
`exp (-(mu * T)) * (beta * tau l * A l i j) ≤ monodromySwitch A tau beta mu i j`. -/
theorem stage_mul_le_monodromySwitch {k : ℕ} {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    {beta : ℝ} (hb : 0 ≤ beta) (mu : ℝ) (l : Fin k) (i j : ι) :
    Real.exp (-(mu * switchingPeriod tau)) * ((beta * tau l) * A l i j) ≤
      monodromySwitch A tau beta mu i j := by
  rw [monodromySwitch_def, Matrix.smul_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hBl : ((beta * tau l) • A l).IsEntrywiseNonneg := (hA l).smul (mul_nonneg hb (htau l))
  have hmem : NormedSpace.exp ((beta * tau l) • A l) ∈
      (List.ofFn fun m : Fin k ↦ NormedSpace.exp ((beta * tau m) • A m)).reverse := by
    rw [List.mem_reverse, List.mem_ofFn]
    exact ⟨l, rfl⟩
  have h1 := le_exp_of_isEntrywiseNonneg hBl i j
  have h2 := listProd_ge_mem _ (fun M hM ↦ by
      rw [List.mem_reverse, List.mem_ofFn] at hM
      obtain ⟨m, rfl⟩ := hM
      exact ((hA m).smul (mul_nonneg hb (htau m))).exp)
    (fun M hM r ↦ by
      rw [List.mem_reverse, List.mem_ofFn] at hM
      obtain ⟨m, rfl⟩ := hM
      exact one_le_exp_diag_of_isEntrywiseNonneg ((hA m).smul (mul_nonneg hb (htau m))) r) hmem i j
  exact (show ((beta * tau l) • A l) i j = beta * tau l * A l i j by simp [smul_eq_mul]) ▸
    h1.trans h2

/-- Entrywise comparison against the time-averaged adjacency matrix `timeAvgAdj A tau`:
`((beta * T * exp (-(mu * T))) / k) • timeAvgAdj A tau ≤ monodromySwitch A tau beta mu`. -/
theorem timeAvgAdj_smul_le_monodromySwitch {k : ℕ} [NeZero k] {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    (hT : 0 < switchingPeriod tau) {beta : ℝ} (hb : 0 ≤ beta) (mu : ℝ) (i j : ι) :
    (beta * switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau)) / (k : ℝ)) *
        timeAvgAdj A tau i j ≤ monodromySwitch A tau beta mu i j := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hsum : ∑ l : Fin k, Real.exp (-(mu * switchingPeriod tau)) *
      ((beta * tau l) * A l i j) ≤ (k : ℝ) * monodromySwitch A tau beta mu i j := by
    calc ∑ l : Fin k, Real.exp (-(mu * switchingPeriod tau)) * ((beta * tau l) * A l i j)
      _ ≤ ∑ _l : Fin k, monodromySwitch A tau beta mu i j :=
          Finset.sum_le_sum fun l _ ↦ stage_mul_le_monodromySwitch hA htau hb mu l i j
      _ = (k : ℝ) * monodromySwitch A tau beta mu i j := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hrew : ∑ l : Fin k, Real.exp (-(mu * switchingPeriod tau)) * ((beta * tau l) * A l i j) =
      beta * switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau)) *
        timeAvgAdj A tau i j := by
    rw [timeAvgAdj_apply]
    have hmul : beta * switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau)) *
        (switchingPeriod tau)⁻¹ = beta * Real.exp (-(mu * switchingPeriod tau)) := by
      field_simp [hT.ne']
    calc ∑ l : Fin k, Real.exp (-(mu * switchingPeriod tau)) * (beta * tau l * A l i j)
      _ = ∑ l : Fin k, (beta * Real.exp (-(mu * switchingPeriod tau))) * (tau l * A l i j) :=
          Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (beta * Real.exp (-(mu * switchingPeriod tau))) * ∑ l : Fin k, tau l * A l i j :=
          (Finset.mul_sum _ _ _).symm
      _ = beta * switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau)) *
            ((switchingPeriod tau)⁻¹ * ∑ l : Fin k, tau l * A l i j) := by
          rw [← mul_assoc, hmul]
  rw [hrew] at hsum
  rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
  linarith

/-- Unconditional strict positivity of `Matrix.perronRoot (monodromySwitch A tau beta mu)` and
explicit lower bound `Real.exp (-(mu * switchingPeriod tau)) ≤ perronRoot (monodromySwitch ...)`
when `[Nonempty ι]`. -/
theorem perronRoot_monodromySwitch_pos [Nonempty ι] {k : ℕ} {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    {beta : ℝ} (hb : 0 ≤ beta) (mu : ℝ) :
    Real.exp (-(mu * switchingPeriod tau)) ≤ Matrix.perronRoot (monodromySwitch A tau beta mu) ∧
      0 < Matrix.perronRoot (monodromySwitch A tau beta mu) := by
  have hunit : IsUnit (monodromySwitch A tau beta mu) := by
    rw [← monodromySwitchMatrix_eq_monodromySwitch, ← switchingMonodromy_staticLinMatrix_eq]
    exact isUnit_switchingMonodromy _ _
  have hpos := perronRoot_pos_of_isUnit hunit
  let c : ℝ := Real.exp (-(mu * switchingPeriod tau))
  have hc_nn : (c • (1 : Matrix ι ι ℝ)).IsEntrywiseNonneg :=
    Matrix.isEntrywiseNonneg_one.smul (Real.exp_pos _).le
  have hle_mat : ∀ i j : ι, (c • (1 : Matrix ι ι ℝ)) i j ≤ monodromySwitch A tau beta mu i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa [c] using exp_neg_mul_le_monodromySwitch_diag hA htau hb mu i
    · simpa [c, hij] using monodromySwitch_isEntrywiseNonneg hA htau hb mu i j
  have hc_perr : Matrix.perronRoot (c • (1 : Matrix ι ι ℝ)) = c := by
    have h1 : Matrix.perronRoot (1 : Matrix ι ι ℝ) = 1 := by
      rw [← (Matrix.spectralBound_eq_perronRoot_of_nonneg Matrix.isEntrywiseNonneg_one).1,
        show (1 : Matrix ι ι ℝ) = 0 + (1 : ℝ) • (1 : Matrix ι ι ℝ) by simp,
        Matrix.spectralBound_add_smul_one,
        (Matrix.spectralBound_eq_perronRoot_of_nonneg Matrix.isEntrywiseNonneg_zero).1]
      have h0 : Matrix.perronRoot (0 : Matrix ι ι ℝ) = 0 := by
        simpa using perronRoot_smul_of_nonneg (1 : Matrix ι ι ℝ) le_rfl
      rw [h0, zero_add]
    rw [perronRoot_smul_of_nonneg _ (Real.exp_pos _).le, h1, mul_one]
  have hbound : c ≤ Matrix.perronRoot (monodromySwitch A tau beta mu) := by
    simpa only [hc_perr] using Matrix.perronRoot_le_of_entrywise_le hc_nn hle_mat
  exact ⟨hbound, hpos⟩

/-- When `timeAvgAdj A tau` is irreducible, `0 < beta`, `0 ≤ tau l`, `0 < switchingPeriod tau`,
and `[NeZero k]`, `monodromySwitch A tau beta mu` is primitive. -/
theorem isPrimitive_monodromySwitch_of_isIrreducible_timeAvgAdj {k : ℕ} [NeZero k]
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible) {beta : ℝ} (hb : 0 < beta) (mu : ℝ) :
    (monodromySwitch A tau beta mu).IsPrimitive := by
  have hnn := monodromySwitch_isEntrywiseNonneg hA htau hb.le mu
  have hdiag : ∀ i : ι, 0 < monodromySwitch A tau beta mu i i := fun i ↦
    (Real.exp_pos _).trans_le (exp_neg_mul_le_monodromySwitch_diag hA htau hb.le mu i)
  have hdom : ∀ i j : ι, 0 < timeAvgAdj A tau i j → 0 < monodromySwitch A tau beta mu i j := by
    intro i j hij
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
    have hcoeff : 0 < beta * switchingPeriod tau * Real.exp (-(mu * switchingPeriod tau)) /
        (k : ℝ) := by positivity
    exact (mul_pos hcoeff hij).trans_le
      (timeAvgAdj_smul_le_monodromySwitch hA htau hT hb.le mu i j)
  exact isPrimitive_of_isIrreducible_diag_pos_entrywise hnn hdiag hIrr hdom

/-- When `timeAvgAdj A tau` is irreducible, `0 < beta`, `0 ≤ tau l`, `0 < switchingPeriod tau`,
and `[NeZero k]`, `monodromySwitch A tau beta mu` is irreducible. -/
theorem isIrreducible_monodromySwitch_of_isIrreducible_timeAvgAdj {k : ℕ} [NeZero k]
    {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 ≤ tau l) (hT : 0 < switchingPeriod tau)
    (hIrr : (timeAvgAdj A tau).IsIrreducible) {beta : ℝ} (hb : 0 < beta) (mu : ℝ) :
    (monodromySwitch A tau beta mu).IsIrreducible :=
  (isPrimitive_monodromySwitch_of_isIrreducible_timeAvgAdj hA htau hT hIrr hb mu).isIrreducible

end MonodromyPerron

end Papers.arxiv_2406_16787
