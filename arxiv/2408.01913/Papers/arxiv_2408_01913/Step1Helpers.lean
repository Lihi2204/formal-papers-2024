module

public import Papers.arxiv_2408_01913.ScaleBlocks
public import Papers.arxiv_2408_01913.SchurRouche

import Mathlib.Analysis.Analytic.Constructions

/-!
# Shared Schur-Complement, Periodic Extension, and Small-Parameter Helpers for Step 1

Provides reusable Schur-complement `0`-Sobolev norm estimates, `1`-periodic and even complex-ball
extension lemmas, `ScalePropD` assembly helpers, and uniform small-`ε₀` parameter combinators (such
as `mul_rpow_div_rpow_eq`) shared by `Step1Base.lean` (Section 4.2 Step 1, lines 868–1195) and
`Step1Induction.lean` (Section 4.3 Step 1, lines 1621–2292) of `ShiWen-manuscript.tex`
(`arXiv:2408.01913v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

section Step1SharedHelpers

variable {d : ℕ}

/-- Determinant of a matrix indexed by a singleton finset `{a}`. -/
lemma det_singleton_eq {A : Finset (Fin d → ℝ)} {a : Fin d → ℝ} (hA : A = {a})
    (M : Matrix A A ℂ) : M.det = M ⟨a, hA ▸ Finset.mem_singleton_self a⟩
      ⟨a, hA ▸ Finset.mem_singleton_self a⟩ := by cases hA; rw [Matrix.det_unique M]; congr

/-- Congruence of `blockOpMat` determinant and inverse `0`-Sobolev norm under set equality. -/
lemma blockOpMat_congr_det_inv {Λ₁ Λ₂ : Finset (Fin d → ℝ)} (h : Λ₁ = Λ₂) (v : ℂ → ℂ)
    (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) (z : ℂ) : (blockOpMat Λ₁ v ω E ε φ z).det =
    (blockOpMat Λ₂ v ω E ε φ z).det ∧ matZeroNorm (blockOpMat Λ₁ v ω E ε φ z)⁻¹ =
    matZeroNorm (blockOpMat Λ₂ v ω E ε φ z)⁻¹ := by subst h; exact ⟨rfl, rfl⟩

/-- Additivity of `realDotOmega` in the vector argument. -/
lemma realDotOmega_add_local (x y ω : Fin d → ℝ) :
    realDotOmega (x + y) ω = realDotOmega x ω + realDotOmega y ω := by
  simp only [realDotOmega_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Negation equivariance of `realDotOmega` in the vector argument. -/
lemma realDotOmega_neg_local (x ω : Fin d → ℝ) : realDotOmega (-x) ω = -realDotOmega x ω := by
  simp only [realDotOmega_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Integer shift invariance `v (z + n) = v z` for a `1`-periodic potential `v`. -/
lemma v_add_int {v : ℂ → ℂ} (hper : ∀ z, v (z + 1) = v z) (z : ℂ) (n : ℤ) : v (z + (n : ℂ)) = v z :=
  Int.induction_on n (by simp)
    (fun i ih ↦ by rw [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]) fun i ih ↦ by
      have h1 := hper (z + ((-((i : ℤ)) - 1 : ℤ) : ℂ))
      rw [show z + ((-((i : ℤ)) - 1 : ℤ) : ℂ) + 1 = z + ((-(i : ℤ) : ℤ) : ℂ) by push_cast; ring,
        ih] at h1; simpa only [sub_eq_add_neg] using h1.symm

/-- Elementary bound `1 + A / (B * δ ^ p) ≤ (1 + A / B) * δ ^ (-p)` for `0 < δ < 1` and `0 ≤ p`. -/
lemma one_add_div_mul_rpow_le {A B δ p : ℝ} (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp : 0 ≤ p) :
    1 + A / (B * δ ^ p) ≤ (1 + A / B) * δ ^ (-p) := by
  have hr1 : 1 ≤ δ ^ (-p) := (Real.rpow_neg hδ0.le p).symm ▸
    (one_le_inv₀ (Real.rpow_pos_of_pos hδ0 p)).mpr (Real.rpow_le_one hδ0.le hδ1.le hp)
  rw [show A / (B * δ ^ p) = (A / B) * δ ^ (-p) by rw [Real.rpow_neg hδ0.le]; field_simp,
    add_mul, one_mul]; linarith

/-- Squared bound `(1 + A / (B * δ ^ p)) ^ 2 ≤ (1 + A / B) ^ 2 * δ ^ (-(2 * p))` for `0 < δ < 1`. -/
lemma sq_one_add_div_mul_rpow_le {A B δ p : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ <
    1) (hp : 0 ≤ p) : (1 + A / (B * δ ^ p)) ^ 2 ≤ (1 + A / B) ^ 2 * δ ^ (-(2 * p)) := by
  have hsq := pow_le_pow_left₀ (by positivity) (one_add_div_mul_rpow_le (A := A) hB hδ0 hδ1 hp) 2
  rwa [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hδ0.le,
    show -p * ((2 : ℕ) : ℝ) = -(2 * p) by ring] at hsq

/-- Diagonal Neumann invertibility and `0`-Sobolev norm bound `≤ 2 / m_d` for `blockOpMat`. -/
lemma blockOpMat_inv_of_diag_lb {L : Fin d → ℤ} {Y : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ shiftedLattice L) {k : Fin d → ℝ} (hk : k ∈ shiftedLattice L)
    {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) {φ : (Fin d
    → ℤ) → ℂ} (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) (ε E z : ℂ) (hz : z ∈ complexStrip R)
    {m_d W : ℝ} (hm : 0 < m_d) (hW : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W)
    (hsmall : ‖ε‖ * W ≤ (1 / 2) * m_d) (hdiag : ∀ y ∈ Y, m_d ≤ ‖v (z + (realDotOmega y ω : ℂ)) -
      E‖) : IsUnit (blockOpMat Y v ω E ε (liftHopping φ) z).det ∧
    matZeroNorm (blockOpMat Y v ω E ε (liftHopping φ) z)⁻¹ ≤ 2 / m_d := by
  let Y_int := intBlockOfTemplate Y k; let w : ℂ := z - (realDotOmega k ω : ℂ)
  have himg : Y_int.image (shiftToReal k) = Y := image_shiftToReal_intBlockOfTemplate hY hk
  have hw : w ∈ complexStrip R := by simpa [w, mem_complexStrip] using mem_complexStrip.mp hz
  have hper := ((isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv).2.2.2.1
  have hvb : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (w + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, fun _ ⟨n, h⟩ ↦ h ▸ norm_le_stripSupNorm hper hv.continuousOn
      (by simpa [mem_complexStrip] using mem_complexStrip.mp hw)⟩
  obtain ⟨hinv, hnorm⟩ := greenOp_shiftedOp_diag_neumann hv ω ε E w hw hm hW hsmall Y_int fun n
    hn ↦ by rw [show w + (dotOmega n ω : ℂ) = z + (realDotOmega (intToReal n - k) ω : ℂ) by
              simp only [w, realDotOmega_sub, intToReal_def, realDotOmega_intCast]; push_cast; ring]
            exact hdiag _ (mem_intBlockOfTemplate.mp hn)
  have hwk : w + (realDotOmega k ω : ℂ) = z := sub_add_cancel z _
  have hdet_img : IsUnit (blockOpMat (Y_int.image (shiftToReal k)) v ω E ε (liftHopping φ) (w +
      (realDotOmega k ω : ℂ))).det := by
    rw [← det_toSubMatrix_shiftedOp_eq_det_blockOpMat k Y_int v ω ε w E hφ hvb]
    exact (isInvertibleOn_iff_isUnit_det Y_int _).mp hinv
  have hcong := blockOpMat_congr_det_inv himg v ω E ε (liftHopping φ) z
  refine ⟨by rw [hwk, hcong.1] at hdet_img; exact hdet_img, ?_⟩
  rw [sobolevNorm_zero_greenOp_shiftedOp_eq_blockOpMat k Y_int v ω ε w E hφ hvb hdet_img, hwk,
    hcong.2] at hnorm; exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm

/-- Off-diagonal `0`-Sobolev bounds `≤ ‖ε‖ * W` on `block12`, `block21`, and `block22 -
diagBlockMat` of `blockOpMat (Y ∪ A)`. -/
lemma matZeroNorm_blockOpMat_sub_diag_and_off {L : Fin d → ℤ} {Y A : Finset (Fin d → ℝ)}
    (hdisj : Disjoint Y A) (hY : (Y : Set (Fin d → ℝ)) ⊆ shiftedLattice L) (hA : (A : Set (Fin d →
    ℝ)) ⊆ shiftedLattice L) {k : Fin d → ℝ} (hk : k ∈ shiftedLattice L) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (E ε : ℂ) {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) {W : ℝ}
    (hW0 : 0 ≤ W) (hW : sobolevNorm 0 (hoppingOp φ) ≤ ENNReal.ofReal W) (z : ℂ) :
    let M := blockOpMat (Y ∪ A) v ω E ε (liftHopping φ) z
    rectMatZeroNorm (block12 M) ≤ ‖ε‖ * W ∧ rectMatZeroNorm (block21 M) ≤ ‖ε‖ * W ∧ matZeroNorm
      (block22 M - diagBlockMat A v ω E z) ≤ ‖ε‖ * W := by
  let Y_int := intBlockOfTemplate Y k; let A_int := intBlockOfTemplate A k
  have hYi : Y_int.image (shiftToReal k) = Y := image_shiftToReal_intBlockOfTemplate hY hk
  have hAi : A_int.image (shiftToReal k) = A := image_shiftToReal_intBlockOfTemplate hA hk
  have hdisj_int : Disjoint Y_int A_int := Finset.disjoint_left.mpr fun m hmY hmA ↦
    Finset.disjoint_left.mp hdisj (mem_intBlockOfTemplate.mp hmY) (mem_intBlockOfTemplate.mp hmA)
  have h12_21 := rectMatZeroNorm_block12_21_le hdisj_int k v ω E ε φ z hφ hW0 hW
  rw [hYi, hAi] at h12_21; refine ⟨h12_21.1, h12_21.2, ?_⟩; rw [block22_blockOpMat_union]
  let H_int : Matrix A_int A_int ℂ := toSubMatrix (ε • hoppingOp φ) A_int
  have hH_norm : matZeroNorm H_int ≤ ‖ε‖ * W := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (norm_nonneg _) hW0)).mp <| by
    rw [← sobolevNorm_zero_restrictSub_eq_matZeroNorm]
    exact (sobolevNorm_restrictSub_le 0 _ _).trans <| by
      rw [sobolevNorm_smul]; exact (mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq <| by
        rw [ENNReal.ofReal_mul (norm_nonneg ε), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  rw [← hAi]; let H_r := H_int.submatrix (shiftEquiv k A_int).symm (shiftEquiv k A_int).symm
  have hHr_eq : blockOpMat (A_int.image (shiftToReal k)) v ω E ε (liftHopping φ) z - diagBlockMat
      (A_int.image (shiftToReal k)) v ω E z = H_r := by
    ext p q; let p' := (shiftEquiv k A_int).symm p; let q' := (shiftEquiv k A_int).symm q
    have hp := congrArg Subtype.val ((shiftEquiv k A_int).apply_symm_apply p)
    have hq := congrArg Subtype.val ((shiftEquiv k A_int).apply_symm_apply q)
    have hHr_pq : H_r p q = ε * liftHopping φ (p.1 - q.1) := by
      simp only [H_r, H_int, Matrix.submatrix_apply, toSubMatrix_apply]
      have hsub_eq : p.1 - q.1 = fun i ↦ ((p'.1 - q'.1) i : ℝ) := by
        have hp' : shiftToReal k p'.1 = p.1 := (shiftEquiv_apply_val k A_int p').symm.trans hp
        have hq' : shiftToReal k q'.1 = q.1 := (shiftEquiv_apply_val k A_int q').symm.trans hq
        rw [← hp', ← hq']; ext i; simp [shiftToReal_def]
      rw [opEntry_smul, opEntry_hoppingOp hφ, hsub_eq, liftHopping_intCast]
    rw [Matrix.sub_apply, blockOpMat_apply, hHr_pq]
    by_cases hpq : p = q <;> [subst hpq; skip]
    · simp [diagBlockMat_apply_self]
    · simp [hpq, diagBlockMat_apply_ne _ _ _ _ _ hpq]
  rw [hHr_eq]; have heq := matZeroNorm_submatrix_shiftEquiv k A_int H_r
  rw [show H_r.submatrix (shiftEquiv k A_int) (shiftEquiv k A_int) = H_int by
    ext a b; simp [H_r, Matrix.submatrix_apply]] at heq; rwa [← heq]

/-- Equality of `block11` and `schurComplement` invariants at `z` and `w` for ball extension. -/
abbrev BallExtTuple (Y A : Finset (Fin d → ℝ)) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) (θ₁ z w : ℂ) : Prop :=
  (block11 (blockOpMat (Y ∪ A) v ω E ε φ z)).det = (block11 (blockOpMat (Y ∪ A) v ω E ε φ w)).det ∧
  matZeroNorm (block11 (blockOpMat (Y ∪ A) v ω E ε φ z))⁻¹ = matZeroNorm (block11 (blockOpMat (Y ∪
    A) v ω E ε φ w))⁻¹ ∧ (schurComplement (blockOpMat (Y ∪ A) v ω E ε φ z)).det =
  (schurComplement (blockOpMat (Y ∪ A) v ω E ε φ w)).det ∧ (∀ u, rectMatDiagSup (schurComplement
    (blockOpMat (Y ∪ A) v ω E ε φ z)) u = rectMatDiagSup (schurComplement (blockOpMat (Y ∪ A) v ω E
    ε φ w)) u) ∧ matZeroNorm (schurComplement (blockOpMat (Y ∪ A) v ω E ε φ z)) = matZeroNorm
    (schurComplement (blockOpMat (Y ∪ A) v ω E ε φ w)) ∧ torusComplexNorm (z - θ₁) *
    torusComplexNorm (z + θ₁) = torusComplexNorm (w - θ₁) * torusComplexNorm (w + θ₁)

/-- Extend `block11` and `schurComplement` invariants from `closedBall c ρ` via `1`-periodicity. -/
lemma extend_from_ball_center_periodic (Y A : Finset (Fin d → ℝ)) {R : ℝ} {v : ℂ → ℂ}
    (hper : ∀ z, v (z + 1) = v z) (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ) {c θ₁ : ℂ}
    {ρ : ℝ} (hD_strip : closedBall c ρ ⊆ complexStrip R) {z : ℂ} (hz : torusComplexNorm (z - c) < ρ)
    : ∃ w ∈ closedBall c ρ, z ∈ complexStrip R ∧ BallExtTuple Y A v ω E ε φ θ₁ z w := by
  obtain ⟨m, hm_ball, _⟩ := exists_int_shift_mem_ball_of_torusComplexNorm_lt hz
  let w := z - (m : ℂ); have hw_mem : w ∈ closedBall c ρ := ball_subset_closedBall hm_ball
  have hMz : blockOpMat (Y ∪ A) v ω E ε φ z = blockOpMat (Y ∪ A) v ω E ε φ w :=
    (show z = w + (m : ℂ) by simp [w]) ▸ blockOpMat_add_int _ hper ω E ε φ w m
  refine ⟨w, hw_mem, (show z = w + (m : ℂ) by simp [w]) ▸ add_int_mem_complexStrip (hD_strip hw_mem)
    m, by rw [hMz], by rw [hMz], by rw [hMz], fun _ ↦ by rw [hMz], by rw [hMz], ?_⟩
  rw [show w - θ₁ = (z - θ₁) - (m : ℂ) by simp [w]; ring, show w + θ₁ = (z + θ₁) - (m : ℂ) by
    simp [w]; ring, torusComplexNorm_sub_int, torusComplexNorm_sub_int]

/-- Extend `block11` and `schurComplement` invariants from `closedBall θ₀ ρ` using evenness. -/
lemma extend_from_ball_even_periodic {Y A : Finset (Fin d → ℝ)} (hY : ∀ x, x ∈ Y ↔ -x ∈ Y)
    (hA : ∀ x, x ∈ A ↔ -x ∈ A) {R : ℝ} {v : ℂ → ℂ} (hper : ∀ z, v (z + 1) = v z)
    (heven : ∀ z ∈ complexStrip R, v (-z) = v z) (ω : Fin d → ℝ) (E ε : ℂ) (φ : (Fin d → ℝ) → ℂ)
    {θ₀ θ₁ : ℂ} {ρ : ℝ} (hD_strip : closedBall θ₀ ρ ⊆ complexStrip R) {z : ℂ}
    (hz : min (torusComplexNorm (z + θ₀)) (torusComplexNorm (z - θ₀)) < ρ) :
    ∃ w ∈ closedBall θ₀ ρ, z ∈ complexStrip R ∧ BallExtTuple Y A v ω E ε φ θ₁ z w := by
  rcases min_lt_iff.mp hz with hz_plus | hz_minus
  · obtain ⟨w, hw_mem, hnz_strip, h11d, h11i, hSd, hSd_u, hSn, htp⟩ :=
      extend_from_ball_center_periodic Y A hper ω E ε φ hD_strip (z := -z)
        (by rw [show -z - θ₀ = -(z + θ₀) by ring, torusComplexNorm_neg]; exact hz_plus)
    have hz_strip : z ∈ complexStrip R := by simpa using neg_mem_complexStrip hnz_strip
    have hsym := blockOpMat_two_mul_center_sub_props hY hA hper heven ω E ε φ (Or.inl rfl) hz_strip
    simp only [mul_zero, zero_sub] at hsym
    refine ⟨w, hw_mem, hz_strip, hsym.1.symm.trans h11d, hsym.2.1.symm.trans h11i,
      hsym.2.2.1.symm.trans hSd, fun u ↦ (hsym.2.2.2.1 u).symm.trans (hSd_u u),
      hsym.2.2.2.2.symm.trans hSn, ?_⟩
    rw [← htp, show -z - θ₁ = -(z + θ₁) by ring, show -z + θ₁ = -(z - θ₁) by ring,
      torusComplexNorm_neg, torusComplexNorm_neg, mul_comm]
  · exact extend_from_ball_center_periodic Y A hper ω E ε φ hD_strip hz_minus

/-- Comparison `δ₁ ^ (-1 / 15) ≤ δ₀ ^ (-2)` for `0 < γ ≤ 1` and `0 < ε₀`. -/
lemma deltaSeq_one_neg_fifteenth_le_inv_sq {γ ε₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) :
    (deltaSeq γ ε₀ 1) ^ (-(1 : ℝ) / 15) ≤ (deltaSeq γ ε₀ 0) ^ (-2 : ℝ) := by
  have hd0 := deltaSeq_pos hγ0 hε₀ 0; have hd1 := deltaSeq_pos hγ0 hε₀ 1
  have hle : deltaSeq γ ε₀ 0 ^ (30 : ℕ) ≤ deltaSeq γ ε₀ 1 := by
    rw [deltaSeq_succ, div_pow, show γ * (deltaSeq γ ε₀ 0 ^ (30 : ℕ) / γ ^ (30 : ℕ)) = deltaSeq γ
      ε₀ 0 ^ (30 : ℕ) / γ ^ (29 : ℕ) by
      rw [show (30 : ℕ) = 29 + 1 by norm_num, pow_succ]; field_simp [hγ0.ne']]
    exact le_div_self (by positivity) (by positivity) (pow_le_one₀ hγ0.le hγ1)
  calc (deltaSeq γ ε₀ 1) ^ (-(1 : ℝ) / 15) = ((deltaSeq γ ε₀ 1) ^ ((1 : ℝ) / 15))⁻¹ := by
        rw [show -(1 : ℝ) / 15 = -((1 : ℝ) / 15) by ring, Real.rpow_neg hd1.le]
    _ ≤ (((deltaSeq γ ε₀ 0 ^ (30 : ℕ)) : ℝ) ^ ((1 : ℝ) / 15))⁻¹ :=
        inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hle (by positivity))
    _ = (deltaSeq γ ε₀ 0) ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, ← Real.rpow_neg hd0.le]; congr 1; norm_num

/-- Torus norm bound `torusComplexNorm ((r : ℂ) ± w) ≤ 1` when `|w.im| ≤ 1 / 2`. -/
lemma torusComplexNorm_ofReal_pm_le_one {r : ℝ} {w : ℂ} (hw : |w.im| ≤ 1 / 2) :
    torusComplexNorm ((r : ℂ) - w) ≤ 1 ∧ torusComplexNorm ((r : ℂ) + w) ≤ 1 := by
  have haux (u : ℂ) (hu : |u.im| ≤ 1 / 2) : torusComplexNorm u ≤ 1 := by
    rw [torusComplexNorm_def]; have hre := torusRealNorm_le_half u.re
    have him2 : u.im ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [sq_abs u.im, abs_nonneg u.im]
    exact (Real.sqrt_le_sqrt (by nlinarith [torusRealNorm_nonneg u.re])).trans_eq Real.sqrt_one
  exact ⟨haux _ (by simpa using hw), haux _ (by simpa using hw)⟩

/-- Derive `ScalePropD.green_zero` at `(θ, k)` from `block11` and Schur bounds at `θ + k · ω`. -/
lemma green_zero_from_schur_at_phase
    {H' : ScaleHierarchy d} {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) {ω :
    Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m : Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) {ε E : ℂ} {W
    A_bd S_bd m_det B_target : ℝ} (hW0 : 0 ≤ W) (hW_le1 : ‖ε‖ * W ≤ 1) (hW : sobolevNorm 0
    (hoppingOp φ) ≤ ENNReal.ofReal W) (hm : 0 < m_det) (hSbd : 1 ≤ S_bd) (hA0 : 0 ≤ A_bd) {s : ℕ}
    (hIm : |(H'.θ_seq s).im| ≤ 1 / 2) (hP_sub : ∀ θ : ℝ, H'.P_set θ s ⊆ shiftedLattice (cumShift
    H'.l_seq s)) (hBt_sub : (H'.Btilde_tpl s : Set (Fin d → ℝ)) ⊆ shiftedLattice (cumShift H'.l_seq
    s)) (hA_sub_Bt : H'.A_tpl s ⊆ H'.Btilde_tpl s) {k_card : ℕ} (hcard : (H'.A_tpl s).card ≤
    k_card) {θ : ℝ} {k : Fin d → ℝ} (hk : k ∈ H'.P_set θ s) (ht1 : torusComplexNorm (((θ +
    realDotOmega k ω : ℝ) : ℂ) - H'.θ_seq s) ≠ 0) (ht2 : torusComplexNorm (((θ + realDotOmega k ω :
    ℝ) : ℂ) + H'.θ_seq s) ≠ 0) (hY_unit : IsUnit (block11 (blockOpMat ((H'.Btilde_tpl s \ H'.A_tpl
    s) ∪ H'.A_tpl s) v ω E ε (liftHopping φ) ((θ + realDotOmega k ω : ℝ) : ℂ))).det) (hY_inv :
    matZeroNorm (block11 (blockOpMat ((H'.Btilde_tpl s \ H'.A_tpl s) ∪ H'.A_tpl s) v ω E ε
      (liftHopping φ) ((θ + realDotOmega k ω : ℝ) : ℂ)))⁻¹ ≤ A_bd)
    (hS_norm : matZeroNorm (templateSchurMat H' v ω φ ε E s ((θ + realDotOmega k ω : ℝ) : ℂ)) ≤
      S_bd) (hS_det : m_det * torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H'.θ_seq s) *
      torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H'.θ_seq s) ≤ ‖(templateSchurMat H' v ω
      φ ε E s ((θ + realDotOmega k ω : ℝ) : ℂ)).det‖)
    (hB_lt : 4 * (1 + A_bd) ^ 2 * (1 + (k_card : ℝ) ^ 2 * S_bd ^ k_card / m_det) ≤ B_target) :
    IsInvertibleOn (omegaTildeBlock H' s k : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
      sobolevNorm 0 (greenOp (omegaTildeBlock H' s k : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ)
        E)) < ENNReal.ofReal (B_target * (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) -
        H'.θ_seq s))⁻¹ * (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H'.θ_seq s))⁻¹) := by
  let z : ℂ := ((θ + realDotOmega k ω : ℝ) : ℂ); let Y := H'.Btilde_tpl s \ H'.A_tpl s
  let A := H'.A_tpl s; have hkL : k ∈ shiftedLattice (cumShift H'.l_seq s) := hP_sub θ hk
  obtain ⟨h12, h21, _⟩ := matZeroNorm_blockOpMat_sub_diag_and_off Finset.sdiff_disjoint (fun _ hx ↦
    hBt_sub (Finset.sdiff_subset hx)) (fun _ hx ↦ hBt_sub (hA_sub_Bt hx)) hkL v ω E ε hφ hW0 hW z
  obtain ⟨hM_unit, hMinv_lt⟩ := step1_schur_inv_and_block_inv Finset.sdiff_disjoint (blockOpMat (Y
    ∪ A) v ω E ε (liftHopping φ) z) hY_unit hm hY_inv (h12.trans hW_le1) (h21.trans hW_le1) hS_norm
    hcard hSbd hS_det ht1 ht2
  obtain ⟨ht1_le1, ht2_le1⟩ := torusComplexNorm_ofReal_pm_le_one (r := θ + realDotOmega k ω) hIm
  have ht1_pos := lt_of_le_of_ne (torusComplexNorm_nonneg _) ht1.symm
  have ht2_pos := lt_of_le_of_ne (torusComplexNorm_nonneg _) ht2.symm
  have ht_prod_ge1 : 1 ≤ (torusComplexNorm (z - H'.θ_seq s))⁻¹ * (torusComplexNorm (z + H'.θ_seq
      s))⁻¹ := one_mul (1 : ℝ) ▸ mul_le_mul ((one_le_inv₀ ht1_pos).mpr ht1_le1)
        ((one_le_inv₀ ht2_pos).mpr ht2_le1) zero_le_one (inv_nonneg.mpr ht1_pos.le)
  set K : ℝ := (k_card : ℝ) ^ 2 * S_bd ^ k_card / m_det
  have hMinv_target : matZeroNorm (blockOpMat (Y ∪ A) v ω E ε (liftHopping φ) z)⁻¹ < B_target *
      (torusComplexNorm (z - H'.θ_seq s))⁻¹ * (torusComplexNorm (z + H'.θ_seq s))⁻¹ := by
    have hK_nn : 0 ≤ K := by positivity
    have hpos4 : 0 ≤ 4 * (1 + A_bd) ^ 2 := by positivity
    have hstep1 : 4 * (1 + A_bd) ^ 2 * (1 + K * (torusComplexNorm (z - H'.θ_seq s))⁻¹ *
          (torusComplexNorm (z + H'.θ_seq s))⁻¹) ≤ 4 * (1 + A_bd) ^ 2 * (1 + K) *
        ((torusComplexNorm (z - H'.θ_seq s))⁻¹ * (torusComplexNorm (z + H'.θ_seq s))⁻¹) := by
      nlinarith
    have hstep2 := mul_le_mul_of_nonneg_right hB_lt (mul_nonneg (inv_nonneg.mpr ht1_pos.le)
      (inv_nonneg.mpr ht2_pos.le))
    rw [← mul_assoc B_target] at hstep2; exact hMinv_lt.trans_le (hstep1.trans hstep2)
  have hYA_eq : Y ∪ A = (omegaTildeBlock H' s k).image (shiftToReal k) := by
    rw [Finset.sdiff_union_of_subset hA_sub_Bt, omegaTildeBlock_def,
      image_shiftToReal_intBlockOfTemplate hBt_sub hkL]
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, _, _⟩
  have hvb : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖) :=
    ⟨stripSupNorm R v, fun _ ⟨n, h⟩ ↦ h ▸ norm_le_stripSupNorm hper hv.continuousOn
      (by simpa [mem_complexStrip] using mem_complexStrip.mp (ofReal_mem_complexStrip hR.le θ))⟩
  have hcong := blockOpMat_congr_det_inv hYA_eq v ω E ε (liftHopping φ) z
  have hdet_img : IsUnit (blockOpMat ((omegaTildeBlock H' s k).image (shiftToReal k)) v ω E ε
      (liftHopping φ) ((θ : ℂ) + (realDotOmega k ω : ℂ))).det := by
    rw [← show z = (θ : ℂ) + (realDotOmega k ω : ℂ) by simp [z], ← hcong.1]; exact hM_unit
  refine ⟨by rw [isInvertibleOn_iff_isUnit_det, det_toSubMatrix_shiftedOp_eq_det_blockOpMat k _ v ω
    ε (θ : ℂ) E hφ hvb]; exact hdet_img, ?_⟩
  rw [sobolevNorm_zero_greenOp_shiftedOp_eq_blockOpMat k _ v ω ε (θ : ℂ) E hφ hvb hdet_img, ← show
    z = (θ : ℂ) + (realDotOmega k ω : ℂ) by simp [z], ← hcong.2]
  have hB_pos : 0 < B_target := lt_of_lt_of_le (by positivity) hB_lt
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (mul_pos hB_pos (inv_pos.mpr ht1_pos)) (inv_pos.mpr
    ht2_pos))).mpr hMinv_target

/-- Inactive Step-1 subcase `deltaSeq γ ε₀ s ≤ |(H.θ_seq s).im|` at any scale `s : ℕ`. -/
lemma step1_inactive_subcase {H : ScaleHierarchy d} {R : ℝ} {v : ℂ → ℂ}
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E : ℂ} {γ ε₀ : ℝ} {l_s : Fin d → ℤ} {B_next
    Btilde_next A_next : Finset (Fin d → ℝ)} {P_next : ℝ → Set (Fin d → ℝ)} {s : ℕ} (hθ_mem :
    H.θ_seq s ∈ complexStrip (R / 2)) (hInact : deltaSeq γ ε₀ s ≤ |(H.θ_seq s).im|) (hP_empty : ∀ θ
    : ℝ, P_next θ = ∅) (hscale : 10 * (deltaSeq γ ε₀ (s + 1)) ^ ((2 : ℝ) / 3) ≤ deltaSeq γ ε₀ s) :
    let H' := H.updateAt s (H.θ_seq s) l_s B_next Btilde_next A_next P_next
    ScalePropD H' R v ω φ ε E γ ε₀ (s + 1) ∧ ScalePropF H' ω γ ε₀ (s + 1) := by
  intro H'; have hθ_prev : H'.θ_seq s = H.θ_seq s := ((H.agreesUpTo_updateAt s (H.θ_seq s) l_s
    B_next Btilde_next A_next P_next).θ_eq s le_rfl).symm
  have hθ_cur : H'.θ_seq (s + 1) = H.θ_seq s := H.updateAt_θ_seq_self _ _ _ _ _ _ _
  refine ⟨⟨by rwa [hθ_cur], fun hlt ↦ ?_, fun hlt ↦ ?_, fun θ k hk ↦ ?_, fun hlt ↦ ?_⟩,
    fun θ k _ hmin ↦ ?_⟩
  · rw [Nat.add_sub_cancel, hθ_prev] at hlt; exact absurd hlt (not_lt_of_ge hInact)
  · rw [Nat.add_sub_cancel, hθ_prev] at hlt; exact absurd hlt (not_lt_of_ge hInact)
  · rw [H.updateAt_P_set_self, hP_empty θ] at hk; exact absurd hk (Set.notMem_empty k)
  · rw [Nat.add_sub_cancel, hθ_prev] at hlt; exact absurd hlt (not_lt_of_ge hInact)
  · rw [hθ_cur] at hmin
    have h1 := abs_im_le_torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s)
    have h2 := abs_im_le_torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s)
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, zero_add, zero_sub,
      abs_neg] at h1 h2
    linarith [le_min (hInact.trans h1) (hInact.trans h2)]

/-- Congruence of `templateSchurMat` and `block11` under `Btilde_tpl` and `A_tpl` equalities. -/
lemma templateSchurMat_congr_eq {H' : ScaleHierarchy d} {t : ℕ}
    {Bt A : Finset (Fin d → ℝ)} (hBt : H'.Btilde_tpl t = Bt) (hA : H'.A_tpl t = A) (v : ℂ → ℂ) (ω :
    Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ) (ε E z : ℂ) : (blockOpMat (H'.Btilde_tpl t \ H'.A_tpl t) v ω E
    ε (liftHopping φ) z).det = (blockOpMat (Bt \ A) v ω E ε (liftHopping φ) z).det ∧ (block11
    (blockOpMat ((H'.Btilde_tpl t \ H'.A_tpl t) ∪ H'.A_tpl t) v ω E ε (liftHopping φ) z)).det =
      (block11 (blockOpMat ((Bt \ A) ∪ A) v ω E ε (liftHopping φ) z)).det ∧
    matZeroNorm (block11 (blockOpMat ((H'.Btilde_tpl t \ H'.A_tpl t) ∪ H'.A_tpl t) v ω E ε
        (liftHopping φ) z))⁻¹ =
      matZeroNorm (block11 (blockOpMat ((Bt \ A) ∪ A) v ω E ε (liftHopping φ) z))⁻¹ ∧
    (∀ u, rectMatDiagSup (templateSchurMat H' v ω φ ε E t z) u = rectMatDiagSup (schurComplement
      (blockOpMat ((Bt \ A) ∪ A) v ω E ε (liftHopping φ) z)) u) ∧
    matZeroNorm (templateSchurMat H' v ω φ ε E t z) = matZeroNorm (schurComplement (blockOpMat ((Bt
      \ A) ∪ A) v ω E ε (liftHopping φ) z)) ∧
    (templateSchurMat H' v ω φ ε E t z).det = (schurComplement (blockOpMat ((Bt \ A) ∪ A) v ω E ε
      (liftHopping φ) z)).det := by
  rw [templateSchurMat_def]; cases hBt; cases hA; exact ⟨rfl, rfl, rfl, fun _ ↦ rfl, rfl, rfl⟩

/-- Construct `dBound` for `ScalePropD.schur_dom` from a `0`-norm bound on `S w - diagBlockMat`. -/
lemma dBound_from_diagBlockMat {A : Finset (Fin d → ℝ)} {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) {θ₀ : ℂ} (hθ₀ : θ₀ ∈ complexStrip R)
    {S : ℂ → Matrix A A ℂ} {U : Set ℂ} (hU : U ⊆ complexStrip R) {η δ_sum : ℝ} (hη0 : 0 ≤ η) (hdiff
    : ∀ w ∈ U, matZeroNorm (S w - diagBlockMat A v ω (v θ₀) w) ≤ η) (hcard_eta : (A.card : ℝ) ^ 2 *
    η < δ_sum) (hδ_lt : δ_sum < 2 * stripSupNorm R v) : ∃ dBound : (Fin d → ℝ) → ℝ, (∀ u, 0 ≤
    dBound u) ∧ ∑ u ∈ diffFinset A A, dBound u < 2 * stripSupNorm R v + δ_sum ∧ 2 * stripSupNorm R
      v + δ_sum < 4 * stripSupNorm R v ∧ ∀ w ∈ U, ∀ u, (rectMatDiagSup (S w) u : ℝ) ≤ dBound u := by
  let dBound : (Fin d → ℝ) → ℝ := fun u ↦ (if u = 0 then 2 * stripSupNorm R v else 0) + (if u ∈
    diffFinset A A then η else 0)
  have hv_pos := stripSupNorm_pos hv
  refine ⟨dBound, fun u ↦ by dsimp only [dBound]; split_ifs <;> linarith, ?_, by linarith, fun w hw
    u ↦ ?_⟩
  · rw [Finset.sum_add_distrib]
    have hsum1 : (∑ u ∈ diffFinset A A, if u = 0 then 2 * stripSupNorm R v else 0) ≤ 2 *
        stripSupNorm R v := by
      by_cases h0 : (0 : Fin d → ℝ) ∈ diffFinset A A
      · rw [Finset.sum_eq_single 0 (fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h) (fun h ↦
          absurd h0 h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦
          by subst h; exact absurd hx h0]; linarith
    have hsum2 : (∑ u ∈ diffFinset A A, if u ∈ diffFinset A A then η else 0) ≤
        (A.card : ℝ) ^ 2 * η := by
      rw [Finset.sum_congr rfl fun _ hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h, Finset.sum_const,
        nsmul_eq_mul, diffFinset_def]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_image_le.trans (by simp [sq])) hη0
    linarith
  · by_cases huA : u ∈ diffFinset A A
    · have hsingle {M : Matrix A A ℂ} {B : ℝ} (hM : matZeroNorm M ≤ B) :
          (rectMatDiagSup M u : ℝ) ≤ B :=
        (by rw [rectMatZeroNorm_def]; exact Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) huA
          : (rectMatDiagSup M u : ℝ) ≤ rectMatZeroNorm M).trans hM
      have htri : (rectMatDiagSup (S w) u : ℝ) ≤ (rectMatDiagSup (diagBlockMat A v ω (v θ₀) w) u :
          ℝ) + (rectMatDiagSup (S w - diagBlockMat A v ω (v θ₀) w) u : ℝ) := by
        have h := rectMatDiagSup_add_le (diagBlockMat A v ω (v θ₀) w) (S w - diagBlockMat A v ω (v
          θ₀) w) u; rw [add_sub_cancel] at h; exact_mod_cast h
      have hdiag : (rectMatDiagSup (diagBlockMat A v ω (v θ₀) w) u : ℝ) ≤ if u = 0 then 2 *
          stripSupNorm R v else 0 := by
        split_ifs with hu0
        · exact hsingle (matZeroNorm_diagBlockMat_le A hv ω hθ₀ (hU hw))
        · suffices rectMatDiagSup (diagBlockMat A v ω (v θ₀) w) u = 0 by simp [this]
          rw [rectMatDiagSup_def, show (0 : NNReal) = ⊥ from rfl, Finset.sup_eq_bot_iff]
          intro p _; split_ifs with hp
          · rw [diagBlockMat_apply_ne _ _ _ _ _ fun h ↦ hu0 (by simpa [h] using hp.symm)]; simp
          · rfl
      dsimp only [dBound]; simp only [huA, ↓reduceIte]; linarith [hsingle (hdiff w hw)]
    · rw [rectMatDiagSup_eq_zero_of_not_mem _ huA, NNReal.coe_zero]
      dsimp only [dBound]; split_ifs <;> linarith

/-- Bound `matZeroNorm (schurComplement M - diagBlockMat A) ≤ 2 * (‖ε‖ * W)` via `block11` norm. -/
lemma matZeroNorm_schur_sub_diagBlockMat_le
    {L : Fin d → ℤ} {Y A : Finset (Fin d → ℝ)} (hdisj : Disjoint Y A) (hY : (Y : Set (Fin d → ℝ)) ⊆
    shiftedLattice L) (hA : (A : Set (Fin d → ℝ)) ⊆ shiftedLattice L) {k : Fin d → ℝ} (hk : k ∈
    shiftedLattice L) (v : ℂ → ℂ) (ω : Fin d → ℝ) (E ε : ℂ) {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m : Fin
    d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) {W m_d : ℝ} (hW0 : 0 ≤ W) (hm : 0 < m_d) (hW : sobolevNorm 0
    (hoppingOp φ) ≤ ENNReal.ofReal W) (hsmall : ‖ε‖ * W ≤ (1 / 2) * m_d) {z : ℂ} (hYinv :
    matZeroNorm (block11 (blockOpMat (Y ∪ A) v ω E ε (liftHopping φ) z))⁻¹ ≤ 2 / m_d) : matZeroNorm
    (schurComplement (blockOpMat (Y ∪ A) v ω E ε (liftHopping φ) z) - diagBlockMat A v ω E z) ≤ 2 *
      (‖ε‖ * W) := by
  let M := blockOpMat (Y ∪ A) v ω E ε (liftHopping φ) z; obtain ⟨h12, h21, _⟩ :=
    matZeroNorm_blockOpMat_sub_diag_and_off hdisj hY hA hk v ω E ε hφ hW0 hW z
  have hquad : matZeroNorm (block21 M * (block11 M)⁻¹ * block12 M) ≤ ‖ε‖ * W := by
    have h1 : rectMatZeroNorm (block21 M * (block11 M)⁻¹) ≤ (‖ε‖ * W) * (2 / m_d) :=
      (rectMatZeroNorm_mul_le _ _).trans (mul_le_mul h21 hYinv (rectMatZeroNorm_nonneg _)
        (mul_nonneg (norm_nonneg _) hW0))
    have hle1 : (‖ε‖ * W) * (2 / m_d) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans_eq (by field_simp [hm.ne'])
    exact (rectMatZeroNorm_mul_le _ _).trans ((mul_le_mul h1 h12 (rectMatZeroNorm_nonneg _)
      (by positivity)).trans (by nlinarith [mul_nonneg (norm_nonneg ε) hW0]))
  rw [show schurComplement M - diagBlockMat A v ω E z = (block22 M - diagBlockMat A v ω E z) +
    -(block21 M * (block11 M)⁻¹ * block12 M) by rw [schurComplement_def]; abel]
  exact (rectMatZeroNorm_add_le _ _).trans (by rw [rectMatZeroNorm_neg]; linarith)

/-- Assemble `ScalePropD` at `s + 1` from local estimates on `U` and periodic/even extensions. -/
lemma scalePropD_of_ball_ext_succ {H' : ScaleHierarchy d} {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' m :
    Fin d → ℤ, (‖φ m‖₊ : ℝ≥0∞)) < ⊤) {ε E : ℂ} {γ ε₀ W A_bd m_det : ℝ} {s : ℕ} {Bt A : Finset (Fin
    d → ℝ)} {k_card : ℕ} {U : Set ℂ} (hW0 : 0 ≤ W) (hW_le1 : ‖ε‖ * W ≤ 1) (hW : sobolevNorm 0
    (hoppingOp φ) ≤ ENNReal.ofReal W) (hA0 : 0 ≤ A_bd) (hm_det : 0 < m_det) (hθ_strip : H'.θ_seq (s
    + 1) ∈ complexStrip (R / 2)) (hθ_im : |(H'.θ_seq (s + 1)).im| ≤ 1 / 2) (hBt_eq : H'.Btilde_tpl
    (s + 1) = Bt) (hA_eq : H'.A_tpl (s + 1) = A) (hP_sub : ∀ θ : ℝ, H'.P_set θ (s + 1) ⊆
    shiftedLattice (cumShift H'.l_seq (s + 1))) (hBt_sub : (H'.Btilde_tpl (s + 1) : Set (Fin d →
    ℝ)) ⊆ shiftedLattice (cumShift H'.l_seq (s + 1))) (hA_sub_Bt : H'.A_tpl (s + 1) ⊆ H'.Btilde_tpl
    (s + 1)) (hA_card : A.card ≤ k_card) (hY_inv : ∀ w ∈ U, IsUnit (blockOpMat (Bt \ A) v ω E ε
    (liftHopping φ) w).det ∧ matZeroNorm (blockOpMat (Bt \ A) v ω E ε (liftHopping φ) w)⁻¹ ≤ A_bd)
    (hDom_U : ∃ dBound : (Fin d → ℝ) → ℝ, (∀ u, 0 ≤ dBound u) ∧ ∑ u ∈ diffFinset A A, dBound u < 2
        * stripSupNorm R v + ∑ l ∈ Finset.range (s + 1), deltaSeq γ ε₀ l ∧
      2 * stripSupNorm R v + ∑ l ∈ Finset.range (s + 1), deltaSeq γ ε₀ l < 4 * stripSupNorm R v ∧ ∀
      w ∈ U, ∀ u, (rectMatDiagSup (schurComplement (blockOpMat ((Bt \ A) ∪ A) v ω E ε (liftHopping
        φ) w)) u : ℝ) ≤ dBound u)
    (hS_det : ∀ w ∈ U, m_det * torusComplexNorm (w - H'.θ_seq (s + 1)) * torusComplexNorm (w +
      H'.θ_seq (s + 1)) ≤ ‖(schurComplement (blockOpMat ((Bt \ A) ∪ A) v ω E ε (liftHopping φ)
      w)).det‖)
    (hS_det_zero : (schurComplement (blockOpMat ((Bt \ A) ∪ A) v ω E ε (liftHopping φ)
      (H'.θ_seq (s + 1)))).det = 0)
    (hExt_cov : ∀ z : ℂ, min (torusComplexNorm (z + H'.θ_seq (s + 1))) (torusComplexNorm (z -
      H'.θ_seq (s + 1))) < (deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / 2) → ∃ w ∈ U, z ∈ complexStrip R ∧
      BallExtTuple (Bt \ A) A v ω E ε (liftHopping φ) (H'.θ_seq (s + 1)) z w)
    (hExt_phase : ∀ θ : ℝ, ∀ k ∈ H'.P_set θ (s + 1), let zk : ℂ := ((θ + realDotOmega k ω : ℝ) : ℂ);
      ∃ w ∈ U, zk ∈ complexStrip R ∧ BallExtTuple (Bt \ A) A v ω E ε (liftHopping φ) (H'.θ_seq (s +
        1)) zk w)
    (hmdet_ge : (deltaSeq γ ε₀ (s + 1)) ^ ((2 : ℝ) / 75) ≤ m_det) (hgreen_bd : 4 * (1 + A_bd) ^ 2 *
      (1 + (k_card : ℝ) ^ 2 * (4 * stripSupNorm R v + 1) ^ k_card / m_det) ≤
      (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15)) :
    ScalePropD H' R v ω φ ε E γ ε₀ (s + 1) := by
  obtain ⟨dBound, hd0, hsum_lt, h4_lt, hdom⟩ := hDom_U
  refine ⟨hθ_strip, fun _ ↦ ⟨dBound, hd0, hA_eq ▸ hsum_lt, h4_lt, fun z hz u ↦ ?_⟩, fun _ z hz ↦
    ?_, fun θ k hk ht1 ht2 ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨w, hw, _, _, _, _, hdiag_eq, _, _⟩ := hExt_cov z hz
    rw [(templateSchurMat_congr_eq hBt_eq hA_eq v ω φ ε E z).2.2.2.1 u, hdiag_eq u]
    exact hdom w hw u
  · have hcg := templateSchurMat_congr_eq hBt_eq hA_eq v ω φ ε E z
    obtain ⟨w, hw, _, h11_det, _, hS_det_w, _, _, ht_prod⟩ := hExt_cov z hz
    rw [hcg.1, hcg.2.2.2.2.2, ← block11_blockOpMat_union (Bt \ A) A, h11_det,
      block11_blockOpMat_union]
    refine ⟨(hY_inv w hw).1, ?_⟩
    rw [hS_det_w, mul_assoc ((deltaSeq γ ε₀ (s + 1)) ^ ((2 : ℝ) / 75)), ht_prod, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmdet_ge (torusComplexNorm_nonneg
      _)) (torusComplexNorm_nonneg _)).trans (hS_det w hw)
  · let zk : ℂ := ((θ + realDotOmega k ω : ℝ) : ℂ)
    have hcg := templateSchurMat_congr_eq hBt_eq hA_eq v ω φ ε E zk
    obtain ⟨w, hw, _, h11_det, h11_inv, hS_det_w, _, hS_norm_w, ht_prod⟩ := hExt_phase θ k hk
    have hS_norm_z : matZeroNorm (templateSchurMat H' v ω φ ε E (s + 1) zk) ≤ 4 * stripSupNorm R v
        + 1 := by
      rw [hcg.2.2.2.2.1, hS_norm_w]
      have hle_sum : matZeroNorm (schurComplement (blockOpMat ((Bt \ A) ∪ A) v ω E ε (liftHopping
          φ) w)) ≤ ∑ u ∈ diffFinset A A, dBound u := by
        change rectMatZeroNorm _ ≤ _; rw [rectMatZeroNorm_def]
        exact Finset.sum_le_sum fun u _ ↦ hdom w hw u
      linarith
    have hS_det_z : m_det * torusComplexNorm (zk - H'.θ_seq (s + 1)) * torusComplexNorm (zk +
        H'.θ_seq (s + 1)) ≤ ‖(templateSchurMat H' v ω φ ε E (s + 1) zk).det‖ := by
      rw [hcg.2.2.2.2.2, hS_det_w, mul_assoc m_det, ht_prod, ← mul_assoc]; exact hS_det w hw
    exact green_zero_from_schur_at_phase hv hφ hW0 hW_le1 hW hm_det
      (by linarith [stripSupNorm_pos hv]) hA0 hθ_im hP_sub hBt_sub hA_sub_Bt (hA_eq ▸ hA_card) hk
      ht1 ht2 (by rw [hcg.2.1, h11_det, block11_blockOpMat_union]; exact (hY_inv w hw).1)
      (by rw [hcg.2.2.1, h11_inv, block11_blockOpMat_union]; exact (hY_inv w hw).2) hS_norm_z
      hS_det_z hgreen_bd
  · rw [(templateSchurMat_congr_eq hBt_eq hA_eq v ω φ ε E (H'.θ_seq (s + 1))).2.2.2.2.2]
    exact hS_det_zero

/-- Conjunction combinator for existential small-`ε₀` threshold statements. -/
lemma combine_eps_bounds {P Q : ℝ → Prop} (hP : ∃ b > 0, ∀ ε₀, 0 < ε₀ → ε₀ ≤ b → P ε₀)
    (hQ : ∃ b > 0, ∀ ε₀, 0 < ε₀ → ε₀ ≤ b → Q ε₀) : ∃ b > 0, ∀ ε₀, 0 < ε₀ → ε₀ ≤ b → P ε₀ ∧ Q ε₀ :=
  let ⟨b₁, hb₁, h₁⟩ := hP; let ⟨b₂, hb₂, h₂⟩ := hQ
  ⟨min b₁ b₂, lt_min hb₁ hb₂, fun ε₀ h0 hle ↦ ⟨h₁ ε₀ h0 (hle.trans (min_le_left _ _)),
    h₂ ε₀ h0 (hle.trans (min_le_right _ _))⟩⟩

/-- Small-`ε₀` inequality `A * δ_s ^ p < B * δ_s ^ q * δ_{s+1} ^ r` when `(p - q) - 30 * r > 0`. -/
lemma exists_eps_delta_rpow_lt {τ γ A B p q r : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hA : 0 < A)
    (hB : 0 < B) (hexp : 0 < (p - q) - 30 * r) : ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound →
      ∀ s : ℕ, A * (deltaSeq γ ε₀ s) ^ p <
        B * (deltaSeq γ ε₀ s) ^ q * (deltaSeq γ ε₀ (s + 1)) ^ r := by
  obtain ⟨ε_b, hεb, h⟩ := exists_delta_scale_ineq (a := 0) (b := 0) (c := p - q) (e := -r)
    (C := A / B) hτ hγ (div_pos hA hB) le_rfl (by simp only [zero_div, add_zero]; linarith)
  refine ⟨ε_b, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩; have hs := (h ε₀ hε₀ hle).2 s
  simp only [Real.rpow_zero, mul_one] at hs
  have hds := deltaSeq_pos hγ hε₀ s; have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hmul := mul_lt_mul_of_pos_right hs (by positivity : 0 < B * (deltaSeq γ ε₀ s) ^ q *
    (deltaSeq γ ε₀ (s + 1)) ^ r); rw [one_mul] at hmul; refine lt_of_eq_of_lt ?_ hmul
  calc A * (deltaSeq γ ε₀ s) ^ p = (A / B) * B * ((deltaSeq γ ε₀ s) ^ (p - q) * (deltaSeq γ ε₀ s) ^
        q) * ((deltaSeq γ ε₀ (s + 1)) ^ (-r) * (deltaSeq γ ε₀ (s + 1)) ^ r) := by
        rw [div_mul_cancel₀ _ hB.ne', ← Real.rpow_add hds, sub_add_cancel, ← Real.rpow_add hds1,
          neg_add_cancel, Real.rpow_zero, mul_one]
    _ = A / B * (deltaSeq γ ε₀ s) ^ (p - q) * (deltaSeq γ ε₀ (s + 1)) ^ (-r) * (B * (deltaSeq γ ε₀
          s) ^ q * (deltaSeq γ ε₀ (s + 1)) ^ r) := by ring

/-- Small-`ε₀` inequality `A * δ_{s+1} ^ p < B * δ_s ^ q` when `30 * p - q > 0`. -/
lemma exists_eps_delta_succ_rpow_lt {τ γ A B p q : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hA : 0 < A)
    (hB : 0 < B) (hexp : 0 < 30 * p - q) : ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound →
      ∀ s : ℕ, A * (deltaSeq γ ε₀ (s + 1)) ^ p < B * (deltaSeq γ ε₀ s) ^ q := by
  obtain ⟨ε_b, hεb, h⟩ := exists_eps_delta_rpow_lt (A := A) (B := B) (p := 0) (q := q) (r := -p) hτ
    hγ hA hB (by linarith); refine ⟨ε_b, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hmul := mul_lt_mul_of_pos_right (h ε₀ hε₀ hle s) (Real.rpow_pos_of_pos hds1 p)
  rwa [Real.rpow_zero, mul_one, mul_assoc (B * (deltaSeq γ ε₀ s) ^ q), ← Real.rpow_add hds1,
    neg_add_cancel, Real.rpow_zero, mul_one] at hmul

/-- Bound `‖ε‖ * W ≤ δ₀ ^ 30 * W` and `≤ 1` from `‖ε‖ ≤ ε₀` and `2 * W * δ₀ ^ 30 < δ₀ < 1`. -/
lemma eps_mul_W_bounds {γ ε₀ W : ℝ} {ε : ℂ} (hε₀ : 0 < ε₀) (hW0 : 0 < W) (hε : ‖ε‖ ≤ ε₀)
    (hδ0_lt1 : deltaSeq γ ε₀ 0 < 1) (hdom : 2 * W * (deltaSeq γ ε₀ 0) ^ (30 : ℕ) < deltaSeq γ ε₀ 0)
    : ‖ε‖ * W ≤ (deltaSeq γ ε₀ 0) ^ (30 : ℕ) * W ∧ ‖ε‖ * W ≤ 1 := by
  have hε_d0 : ε₀ = (deltaSeq γ ε₀ 0) ^ (30 : ℕ) := by
    rw [deltaSeq_zero, ← Real.rpow_natCast, ← Real.rpow_mul hε₀.le]; norm_num
  have h1 := mul_le_mul_of_nonneg_right (hε.trans_eq hε_d0) hW0.le
  exact ⟨h1, by linarith [h1, hδ0_lt1, (by positivity : 0 ≤ W * (deltaSeq γ ε₀ 0) ^ (30 : ℕ))]⟩

/-- Algebraic identity `(A / B) * (δ ^ p / δ ^ q) = (A / B) * δ ^ (p - q)` for `0 < δ`. -/
lemma mul_rpow_div_rpow_eq {A B δ p q : ℝ} (hδ : 0 < δ) : (A / B) * (δ ^ p / δ ^ q) = (A / B) *
    δ ^ (p - q) := by rw [← Real.rpow_sub hδ]

/-- Small-`ε₀` inequality `A * δ₀ ^ p < B` for `p > 0`. -/
lemma exists_eps_d0_lt {τ γ A B p : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hA : 0 < A) (hB : 0 < B)
    (hp : 0 < p) : ∃ b > 0, ∀ ε₀, 0 < ε₀ → ε₀ ≤ b → A * (deltaSeq γ ε₀ 0) ^ p < B :=
  let ⟨b, hb, h⟩ := exists_eps_delta_rpow_lt (p := p) (q := 0) (r := 0) hτ hγ hA hB (by linarith)
  ⟨b, hb, fun ε₀ h0 hle ↦ by simpa using h ε₀ h0 hle 0⟩

/-- Small-`ε₀` inequality `A * δ₀ ^ p < B * δ₀ ^ q` for `q < p`. -/
lemma exists_eps_d0_lt_d0 {τ γ A B p q : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hA : 0 < A) (hB : 0 < B)
    (hqp : q < p) : ∃ b > 0, ∀ ε₀, 0 < ε₀ → ε₀ ≤ b → A * (deltaSeq γ ε₀ 0) ^ p < B *
      (deltaSeq γ ε₀ 0) ^ q :=
  let ⟨b, hb, h⟩ := exists_eps_delta_rpow_lt (p := p) (q := q) (r := 0) hτ hγ hA hB (by linarith)
  ⟨b, hb, fun ε₀ h0 hle ↦ by simpa using h ε₀ h0 hle 0⟩

/-- Small-`ε₀` inequality `A * δ₁ ^ p < B * δ₀ ^ q` for `30 * p > q`. -/
lemma exists_eps_d1_lt_d0 {τ γ A B p q : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hA : 0 < A) (hB : 0 < B)
    (hexp : 0 < 30 * p - q) : ∃ b > 0, ∀ ε₀, 0 < ε₀ → ε₀ ≤ b → A * (deltaSeq γ ε₀ 1) ^ p < B *
      (deltaSeq γ ε₀ 0) ^ q :=
  let ⟨b, hb, h⟩ := exists_eps_delta_succ_rpow_lt (p := p) (q := q) hτ hγ hA hB hexp
  ⟨b, hb, fun ε₀ h0 hle ↦ h ε₀ h0 hle 0⟩

/-- Pointwise lower bound `C * torusComplexNorm (z + w₀) ≤ ‖g z‖` from `f z = (z - w₀) * g z`. -/
lemma norm_factor_ge_of_sub_mul_ge {w₀ : ℂ} {ρ C : ℝ} (hρ : 0 < ρ) {f g : ℂ → ℂ}
    (hg_anal : AnalyticOnNhd ℂ g (closedBall w₀ ρ)) (hfg : ∀ z, f z = (z - w₀) * g z)
    (hlb : ∀ z ∈ closedBall w₀ ρ, C * torusComplexNorm (z + w₀) * ‖z - w₀‖ ≤ ‖f z‖) :
    ∀ z ∈ closedBall w₀ ρ, C * torusComplexNorm (z + w₀) ≤ ‖g z‖ := fun z hz ↦ by
  have hne (w : ℂ) (hw : w ∈ closedBall w₀ ρ) (hw_ne : w ≠ w₀) : C * torusComplexNorm (w + w₀) ≤
      ‖g w‖ := by
    have h1 := hlb w hw; rw [hfg w, norm_mul, mul_comm ‖w - w₀‖ ‖g w‖] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne))
  by_cases hz0 : z = w₀
  · subst hz0; let u : ℕ → ℂ := fun n ↦ z + ((ρ / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hu_tend : Tendsto u atTop (𝓝 z) := by
      simpa [u] using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)))
    have hu_ball (n : ℕ) : u n ∈ closedBall z ρ ∧ u n ≠ z := by
      have hpos : 0 < ρ / ((n : ℝ) + 2) := div_pos hρ (by positivity)
      have hle : ρ / ((n : ℝ) + 2) ≤ ρ :=
        div_le_self hρ.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      have hnorm_u : ‖u n - z‖ = ρ / ((n : ℝ) + 2) := by
        rw [show u n - z = ((ρ / ((n : ℝ) + 2) : ℝ) : ℂ) by dsimp only [u]; ring,
          Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact ⟨by rw [mem_closedBall, dist_eq_norm, hnorm_u]; exact hle,
        fun h ↦ hpos.ne' (by rw [← hnorm_u, h, sub_self, norm_zero])⟩
    exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul
        (continuous_torusComplexNorm.continuousAt.tendsto.comp (continuousAt_id.add
          continuousAt_const))).comp hu_tend) (((hg_anal z hz).continuousAt.norm).tendsto.comp
        hu_tend) (Filter.Eventually.of_forall fun n ↦ hne (u n) (hu_ball n).1 (hu_ball n).2)
  · exact hne z hz hz0

/-- Instantiate a generic `ScaleHierarchy` continuation at `H.updateAt s θ_next ...` cleanly. -/
lemma step1_apply_update_at {H : ScaleHierarchy d} {ω : Fin d → ℝ} {τ γ ε₀ R : ℝ} {v : ℂ → ℂ} {φ :
    (Fin d → ℤ) → ℂ} {ε E θ_next : ℂ} {s : ℕ} {l_s : Fin d → ℤ} {B_n Bt_n A_n : Finset (Fin d → ℝ)}
    {P_n : ℝ → Set (Fin d → ℝ)} (hABC : ∀ θ_n : ℂ, let H' := H.updateAt s θ_n l_s B_n Bt_n A_n P_n;
      ScalePropA H' ω τ γ ε₀ (s + 1) ∧ ScalePropB H' ω γ ε₀ (s + 1) ∧ ScalePropC H' ω γ ε₀ (s + 1))
    (hFin : ∀ H'' : ScaleHierarchy d, H''.θ_seq (s + 1) = θ_next → H''.Btilde_tpl (s + 1) = Bt_n →
      H''.A_tpl (s + 1) = A_n → H''.l_seq s = l_s → H.AgreesUpTo H'' s → (ScalePropA H'' ω τ γ ε₀ (s
      + 1) ∧ ScalePropB H'' ω γ ε₀ (s + 1) ∧ ScalePropC H'' ω γ ε₀ (s + 1)) → ScalePropD H'' R v ω φ
      ε E γ ε₀ (s + 1) ∧ ScalePropF H'' ω γ ε₀ (s + 1)) :
    let H' := H.updateAt s θ_next l_s B_n Bt_n A_n P_n
    ScalePropD H' R v ω φ ε E γ ε₀ (s + 1) ∧ ScalePropF H' ω γ ε₀ (s + 1) :=
  hFin _ (H.updateAt_θ_seq_self s θ_next l_s B_n Bt_n A_n P_n)
    (H.updateAt_Btilde_tpl_self s θ_next l_s B_n Bt_n A_n P_n) (H.updateAt_A_tpl_self s θ_next l_s
      B_n Bt_n A_n P_n) (H.updateAt_l_seq_self s θ_next l_s B_n Bt_n A_n P_n)
    (H.agreesUpTo_updateAt s θ_next l_s B_n Bt_n A_n P_n) (hABC θ_next)

/-- Torus-norm Diophantine lower bound on a ball of radius `R_ball` around `0`. -/
lemma dio_ball_lb {τ γ K_rad B_mid C_lb R_ball : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) {m : Fin d → ℤ} (hm_ne : m ≠ 0) (hm_r : ‖m‖ ≤ K_rad)
    (hdio1 : B_mid < γ / K_rad ^ τ - R_ball) (hdio2 : C_lb ≤ B_mid) {w_s : ℂ} (hw_s :
    torusComplexNorm w_s ≤ R_ball) : C_lb ≤ torusComplexNorm ((dotOmega m ω : ℂ) + w_s) := by
  have hm_pos : (0 : ℝ) < ‖m‖ := norm_pos_iff.mpr hm_ne
  have hdio_m : γ / K_rad ^ τ ≤ torusRealNorm (dotOmega m ω) := (div_le_div_of_nonneg_left hγ.le
    (Real.rpow_pos_of_pos hm_pos τ) (Real.rpow_le_rpow hm_pos.le hm_r hτ.le)).trans
      ((isDiophantine_def τ γ ω).mp hω |>.2 m hm_ne)
  have htri := torusComplexNorm_sub_le ((dotOmega m ω : ℂ) + w_s) w_s
  rw [add_sub_cancel_right, torusComplexNorm_ofReal] at htri; linarith

/-- Perturbation shift helper for `ScalePropF`: `torusComplexNorm (z₁ + Δ) < δ_prev`. -/
lemma propF_shift_lt {z₀ z₁ Δ : ℂ} {η δ_prev δ_next : ℝ} (hΔ : torusComplexNorm Δ ≤ η)
    (h1 : torusComplexNorm z₁ < 10 * δ_next ^ ((2 : ℝ) / 3))
    (h2 : 10 * δ_next ^ ((2 : ℝ) / 3) + η ≤ δ_prev) (heq : z₀ = z₁ + Δ) :
    torusComplexNorm z₀ < δ_prev := by
  rw [heq]; linarith [torusComplexNorm_add_le z₁ Δ]

end Step1SharedHelpers

end Papers.arxiv_2408_01913
