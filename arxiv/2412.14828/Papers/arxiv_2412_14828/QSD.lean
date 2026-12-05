module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "Quantum circuit synthesis with SQiSW", arXiv:2412.14828, https://arxiv.org/abs/2412.14828,
   DOI: https://doi.org/10.22331/q-2025-10-20-1889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14828.Multiplexor
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
import TauCeti.Analysis.Matrix.Normal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cosine-Sine Decomposition, Demultiplexing, and QSD (`main.tex:724-846`)

Proves Lemma 7 (Cosine-Sine Decomposition for arbitrary `n ≥ 2`), Lemma 8 (Demultiplexing of a
1-control multiplexor for arbitrary `n ≥ 2`), and Lemma 9 (Quantum Shannon Decomposition for
arbitrary `n ≥ 2`), unconditionally under standard Lean axioms.

## Main results

- `lemma_7_cosine_sine_decomposition`: CSD `U = L * multiplexorRy θ * R` for all `U : Gate (m + 1)`.
- `lemma_8_demultiplexing`: `lastCtrlMultiplexor U₀ U₁ = V * multiplexorRz θ * W`.
- `lemma_9_quantum_shannon_decomposition`: QSD for all `U : Gate (m + 1)`.
-/

public section

namespace Papers.arxiv_2412_14828

open Complex Matrix Cslib.Quantum
open scoped Real InnerProductSpace

/-! ### Lemma 7: Cosine-Sine Decomposition (`main.tex:724-760`) -/

/-- **Lemma 7 (Cosine-Sine Decomposition, `main.tex:724-760`)**: Every `(m + 1)`-qubit unitary gate
`U : Gate (m + 1)` (`n = m + 1 ≥ 2`) decomposes as
`lastCtrlMultiplexor L₀ L₁ * multiplexorRy θ * lastCtrlMultiplexor R₀ R₁`. -/
theorem lemma_7_cosine_sine_decomposition {m : ℕ} (U : Gate (m + 1)) :
    ∃ (L₀ L₁ R₀ R₁ : Gate m) (θ : (Fin m → Bool) → ℝ),
      U = lastCtrlMultiplexor L₀ L₁ * multiplexorRy θ * lastCtrlMultiplexor R₀ R₁ := by
  let N : ℕ := Fintype.card (Fin m → Bool)
  let e : (Fin m → Bool) ≃ Fin N := Fintype.equivFin (Fin m → Bool)
  let blk (a b : Bool) : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j =>
      (U : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ)
        (Fin.snoc (e.symm i) a) (Fin.snoc (e.symm j) b)
  let W00 := blk false false
  let W01 := blk false true
  let W10 := blk true false
  let W11 := blk true true
  have hU_block (a b : Bool) :
      star (blk false a) * blk false b + star (blk true a) * blk true b =
        if a = b then 1 else 0 := by
    ext i j
    have hu := congrFun (congrFun (mem_unitaryGroup_iff'.mp U.2)
      (Fin.snoc (e.symm i) a)) (Fin.snoc (e.symm j) b)
    let eSnoc : (Fin (m + 1) → Bool) ≃ Fin N × Bool :=
      { toFun := fun v => (e (Fin.init v), v (Fin.last m))
        invFun := fun p => Fin.snoc (e.symm p.1) p.2
        left_inv := fun v => by simp [Fin.snoc_init_self]
        right_inv := fun p => Prod.ext (by simp) (by simp) }
    simp only [Matrix.mul_apply, star_apply] at hu
    have hsum := Fintype.sum_equiv eSnoc
      (fun v => star ((U : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ)
        v (Fin.snoc (e.symm i) a)) *
        (U : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ)
          v (Fin.snoc (e.symm j) b))
      (fun p => star ((U : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ)
        (Fin.snoc (e.symm p.1) p.2) (Fin.snoc (e.symm i) a)) *
        (U : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ)
          (Fin.snoc (e.symm p.1) p.2) (Fin.snoc (e.symm j) b))
      (fun v => by
        have hv : Fin.snoc (e.symm (e (Fin.init v))) (v (Fin.last m)) = v := by
          rw [e.symm_apply_apply, Fin.snoc_init_self]
        dsimp only [eSnoc, Equiv.coe_fn_mk]
        rw [hv])
    rw [hsum] at hu
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool] at hu
    have heq_iff : ((Fin.snoc (e.symm i) a : Fin (m + 1) → Bool) =
        Fin.snoc (e.symm j) b) ↔ a = b ∧ i = j := by
      constructor
      · intro h
        have h1 := congrFun h (Fin.last m)
        simp only [Fin.snoc_last] at h1
        have h2 : e.symm i = e.symm j := by
          have := congrArg Fin.init h; simpa using this
        exact ⟨h1, e.symm.injective h2⟩
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [Matrix.add_apply, Matrix.mul_apply, star_apply, blk, Matrix.of_apply]
    by_cases hab : a = b
    · rw [ite_eq_left hab, Matrix.one_apply]
      rw [Matrix.one_apply, if_congr heq_iff rfl rfl] at hu
      simp only [hab, true_and] at hu
      rw [hab, add_comm]; exact hu
    · rw [ite_eq_right hab, Matrix.zero_apply]
      rw [Matrix.one_apply, if_congr heq_iff rfl rfl] at hu
      simp only [hab, false_and, ↓reduceIte] at hu
      rw [add_comm]; exact hu
  obtain ⟨U₀, V₀', hsvd'⟩ := Matrix.OrderedSVD.exists_svd_factorization W00
  let V₀ : unitaryGroup (Fin N) ℂ := star V₀'
  let c : Fin N → ℝ := fun k => Matrix.OrderedSVD.singVal W00 ⟨k.val, by omega⟩
  let Cmat : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun k => (c k : ℂ)
  have hrect_eq : Matrix.OrderedSVD.rectDiag N N
      (fun k => (Matrix.OrderedSVD.singVal W00 k : ℂ)) = Cmat := by
    ext i j
    rw [Matrix.OrderedSVD.rectDiag_apply]
    by_cases hij : i = j
    · subst hij; simp [Cmat, c]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [Cmat, hij, hne]
  have hsvd : W00 = (U₀ : Matrix (Fin N) (Fin N) ℂ) * Cmat * (V₀ : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hsvd']
    change ((U₀ : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.OrderedSVD.rectDiag N N (fun k => (Matrix.OrderedSVD.singVal W00 k : ℂ))) *
      (V₀' : Matrix (Fin N) (Fin N) ℂ)ᴴ = _
    congr 2
  let B : Matrix (Fin N) (Fin N) ℂ := W10 * star (V₀ : Matrix (Fin N) (Fin N) ℂ)
  have hC_star : star Cmat = Cmat := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Cmat, star_apply]
    · simp [Cmat, star_apply, hij, Ne.symm hij]
  have hBtB : star B * B = Matrix.diagonal fun k => ((1 - c k ^ 2 : ℝ) : ℂ) := by
    have h00 := hU_block false false
    simp only [↓reduceIte] at h00
    have hW00s : star W00 * W00 =
        star (V₀ : Matrix _ _ ℂ) * (Cmat * Cmat) * (V₀ : Matrix _ _ ℂ) := by
      rw [hsvd, star_mul, star_mul, hC_star]
      have hU0 := mem_unitaryGroup_iff'.mp U₀.2
      calc
        star (V₀ : Matrix _ _ ℂ) * (Cmat * star (U₀ : Matrix _ _ ℂ)) *
            ((U₀ : Matrix _ _ ℂ) * Cmat * (V₀ : Matrix _ _ ℂ))
            = star (V₀ : Matrix _ _ ℂ) * Cmat * (star (U₀ : Matrix _ _ ℂ) * (U₀ : Matrix _ _ ℂ)) *
                Cmat * (V₀ : Matrix _ _ ℂ) := by simp only [Matrix.mul_assoc]
        _ = star (V₀ : Matrix _ _ ℂ) * (Cmat * Cmat) * (V₀ : Matrix _ _ ℂ) := by
              rw [hU0, mul_one]; simp only [Matrix.mul_assoc]
    have hV0_mul := mem_unitaryGroup_iff.mp V₀.2
    have hV0_star := mem_unitaryGroup_iff'.mp V₀.2
    have h1 : star B * B = (V₀ : Matrix _ _ ℂ) * (star W10 * W10) * star (V₀ : Matrix _ _ ℂ) := by
      dsimp only [B]; rw [star_mul, star_star]; simp only [Matrix.mul_assoc]
    have h2 : star W10 * W10 = 1 - star W00 * W00 := eq_sub_of_add_eq' h00
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul, mul_one, hV0_mul, hW00s]
    have h3 : (V₀ : Matrix _ _ ℂ) * (star (V₀ : Matrix _ _ ℂ) * (Cmat * Cmat) *
        (V₀ : Matrix _ _ ℂ)) * star (V₀ : Matrix _ _ ℂ) = Cmat * Cmat := by
      calc
        (V₀ : Matrix _ _ ℂ) * (star (V₀ : Matrix _ _ ℂ) * (Cmat * Cmat) *
            (V₀ : Matrix _ _ ℂ)) * star (V₀ : Matrix _ _ ℂ)
            = ((V₀ : Matrix _ _ ℂ) * star (V₀ : Matrix _ _ ℂ)) * (Cmat * Cmat) *
                ((V₀ : Matrix _ _ ℂ) * star (V₀ : Matrix _ _ ℂ)) := by simp only [Matrix.mul_assoc]
        _ = Cmat * Cmat := by rw [hV0_mul, one_mul, mul_one]
    rw [h3]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Cmat, Matrix.diagonal_mul_diagonal, sq]
    · simp [Cmat, Matrix.diagonal_mul_diagonal, hij]
  have hc_nn (k : Fin N) : 0 ≤ c k := Matrix.OrderedSVD.singVal_nonneg W00 _
  have hc_sq_le (k : Fin N) : c k ^ 2 ≤ 1 := by
    have hkk := congrArg Complex.re (congrFun (congrFun hBtB k) k)
    simp only [Matrix.mul_apply, star_apply, Complex.star_def, Matrix.diagonal_apply_eq,
      Complex.ofReal_re, Complex.re_sum] at hkk
    have hnn : 0 ≤ ∑ i : Fin N, ((starRingEnd ℂ) (B i k) * B i k).re := by
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      positivity
    linarith
  have hc_le1 (k : Fin N) : c k ≤ 1 := by nlinarith only [hc_nn k, hc_sq_le k]
  let θ : Fin N → ℝ := fun k => Real.arccos (c k)
  let s : Fin N → ℝ := fun k => Real.sin (θ k)
  have hcos_θ (k : Fin N) : Real.cos (θ k) = c k :=
    Real.cos_arccos (by linarith [hc_nn k]) (hc_le1 k)
  have hs_nn (k : Fin N) : 0 ≤ s k := by
    dsimp only [s, θ]; rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  have hs_sq (k : Fin N) : s k ^ 2 = 1 - c k ^ 2 := by
    dsimp only [s, θ]; rw [Real.sin_arccos, Real.sq_sqrt (by linarith [hc_sq_le k])]
  let posSet : Set (Fin N) := {k | 0 < s k}
  let v : Fin N → EuclideanSpace ℂ (Fin N) := fun k =>
    WithLp.toLp 2 (fun i => ((s k : ℂ)⁻¹) * B i k)
  have hv_orth : Orthonormal ℂ (posSet.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    simp only [Set.domRestrict_apply, PiLp.inner_apply, RCLike.inner_apply, v]
    have hdot : ∑ i : Fin N, (((s k₂ : ℂ)⁻¹) * B i k₂) *
        (starRingEnd ℂ) (((s k₁ : ℂ)⁻¹) * B i k₁) =
        ((s k₁ : ℂ)⁻¹) * ((s k₂ : ℂ)⁻¹) * (star B * B) k₁ k₂ := by
      simp only [Matrix.mul_apply, star_apply, Complex.star_def, map_mul, map_inv₀,
        Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, hBtB]
    by_cases h12 : k₁ = k₂
    · subst h12
      have hne : (s k₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hk₁)
      simp only [↓reduceIte, Matrix.diagonal_apply_eq]
      rw [← hs_sq k₁, Complex.ofReal_pow]
      field_simp [hne]
    · have hsub : (⟨k₁, hk₁⟩ : posSet) ≠ ⟨k₂, hk₂⟩ := fun h => h12 (congrArg Subtype.val h)
      simp [h12, hsub]
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq
    (by simp)
  let U₁ : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i k => (b k).ofLp i
  have hU₁_u : U₁ ∈ unitaryGroup (Fin N) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext j k
    have horth := (orthonormal_iff_ite.mp b.orthonormal) j k
    simp only [PiLp.inner_apply, RCLike.inner_apply] at horth
    simp only [Matrix.mul_apply, star_apply, U₁, Matrix.of_apply, Matrix.one_apply]
    rw [← horth]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  let Smat : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun k => (s k : ℂ)
  have hU₁S : U₁ * Smat = B := by
    ext i k
    simp only [Matrix.mul_apply, Smat, Matrix.diagonal_apply, U₁, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      by_cases hsk : 0 < s k
      · have hbk := hb k hsk
        rw [hbk]
        simp only [v]
        have hne : (s k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsk)
        field_simp [hne]
      · have hs0 : s k = 0 := le_antisymm (not_lt.mp hsk) (hs_nn k)
        have hB0 : B i k = 0 := by
          have hkk := congrArg Complex.re (congrFun (congrFun hBtB k) k)
          simp only [Matrix.mul_apply, star_apply, Complex.star_def, Matrix.diagonal_apply_eq,
            Complex.ofReal_re, Complex.re_sum] at hkk
          have hsum0 : ∑ r : Fin N, ‖B r k‖ ^ 2 = 0 := by
            have hrewrite : ∑ r : Fin N, ((starRingEnd ℂ) (B r k) * B r k).re =
                ∑ r : Fin N, ‖B r k‖ ^ 2 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
            rw [← hrewrite, hkk, ← hs_sq k, hs0]; norm_num
          have hle : ‖B i k‖ ^ 2 ≤ 0 := by
            have := Finset.single_le_sum (f := fun r : Fin N => ‖B r k‖ ^ 2)
              (fun r _ => sq_nonneg _) (Finset.mem_univ i)
            linarith
          have hn0 : ‖B i k‖ = 0 := by nlinarith only [hle, norm_nonneg (B i k)]
          exact norm_eq_zero.mp hn0
        simp [hs0, hB0]
    · intro r _ hr; simp [hr]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  have hW10 : W10 = U₁ * Smat * (V₀ : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hU₁S]; dsimp only [B]
    rw [Matrix.mul_assoc, mem_unitaryGroup_iff'.mp V₀.2, mul_one]
  let X : Matrix (Fin N) (Fin N) ℂ := star (U₀ : Matrix (Fin N) (Fin N) ℂ) * W01
  let Y : Matrix (Fin N) (Fin N) ℂ := star U₁ * W11
  let R₁ : Matrix (Fin N) (Fin N) ℂ := -Smat * X + Cmat * Y
  have hS_star : star Smat = Smat := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Smat, star_apply]
    · simp [Smat, star_apply, hij, Ne.symm hij]
  have hCS_comm : Cmat * Smat = Smat * Cmat := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Cmat, Smat, mul_comm]
    · simp [Cmat, Smat, hij]
  have hC2S2 : Cmat * Cmat + Smat * Smat = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Cmat, Smat, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have h : (c i : ℂ) * c i + (s i : ℂ) * s i = ((c i ^ 2 + s i ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h, hs_sq i]; norm_num
    · simp [Cmat, Smat, Matrix.diagonal_mul_diagonal, hij]
  have hCXSY : Cmat * X + Smat * Y = 0 := by
    have h01 := hU_block false true
    simp only [Bool.false_eq_true, ↓reduceIte] at h01
    have h1 : star W00 * W01 = star (V₀ : Matrix _ _ ℂ) * (Cmat * X) := by
      rw [hsvd, star_mul, star_mul, hC_star]; simp only [X, Matrix.mul_assoc]
    have h2 : star W10 * W11 = star (V₀ : Matrix _ _ ℂ) * (Smat * Y) := by
      rw [hW10, star_mul, star_mul, hS_star]; simp only [Y, Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.mul_add] at h01
    have h3 := congrArg ((V₀ : Matrix _ _ ℂ) * ·) h01
    rw [← Matrix.mul_assoc, mem_unitaryGroup_iff.mp V₀.2, one_mul, mul_zero] at h3
    exact h3
  have hXY_u : star X * X + star Y * Y = 1 := by
    have h11 := hU_block true true
    simp only [↓reduceIte] at h11
    have h1 : star X * X = star W01 * W01 := by
      dsimp only [X]; rw [star_mul, star_star]
      calc
        star W01 * (U₀ : Matrix _ _ ℂ) * (star (U₀ : Matrix _ _ ℂ) * W01)
            = star W01 * ((U₀ : Matrix _ _ ℂ) * star (U₀ : Matrix _ _ ℂ)) * W01 := by
              simp only [Matrix.mul_assoc]
        _ = star W01 * W01 := by rw [mem_unitaryGroup_iff.mp U₀.2, mul_one]
    have h2 : star Y * Y = star W11 * W11 := by
      dsimp only [Y]; rw [star_mul, star_star]
      calc
        star W11 * U₁ * (star U₁ * W11)
            = star W11 * (U₁ * star U₁) * W11 := by simp only [Matrix.mul_assoc]
        _ = star W11 * W11 := by rw [mem_unitaryGroup_iff.mp hU₁_u, mul_one]
    rw [h1, h2]; exact h11
  have hR₁_u : R₁ ∈ unitaryGroup (Fin N) ℂ := by
    rw [mem_unitaryGroup_iff']
    dsimp only [R₁]
    have hzero : star (Cmat * X + Smat * Y) * (Cmat * X + Smat * Y) = 0 := by
      rw [hCXSY, star_zero, zero_mul]
    have hexp : star (-Smat * X + Cmat * Y) * (-Smat * X + Cmat * Y) +
        star (Cmat * X + Smat * Y) * (Cmat * X + Smat * Y) =
        star X * (Cmat * Cmat + Smat * Smat) * X + star Y * (Cmat * Cmat + Smat * Smat) * Y := by
      simp only [star_add, star_mul, star_neg, hC_star, hS_star, Matrix.add_mul, Matrix.mul_add,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      have hsc1 : star X * (Smat * (Cmat * Y)) = star X * (Cmat * (Smat * Y)) := by
        rw [← Matrix.mul_assoc Smat, ← hCS_comm, Matrix.mul_assoc]
      have hsc2 : star Y * (Cmat * (Smat * X)) = star Y * (Smat * (Cmat * X)) := by
        rw [← Matrix.mul_assoc Cmat, hCS_comm, Matrix.mul_assoc]
      rw [hsc1, hsc2]; abel
    rw [hzero, add_zero, hC2S2, mul_one, mul_one, hXY_u] at hexp
    exact hexp
  have hX_eq : X = -Smat * R₁ := by
    dsimp only [R₁]
    rw [Matrix.mul_add, Matrix.neg_mul Smat (-Smat * X), Matrix.neg_mul Smat X, Matrix.mul_neg,
      neg_neg, ← Matrix.mul_assoc Smat Smat, Matrix.neg_mul Smat (Cmat * Y),
      ← Matrix.mul_assoc Smat Cmat, ← hCS_comm, Matrix.mul_assoc Cmat]
    have hSY : Smat * Y = -(Cmat * X) := eq_neg_of_add_eq_zero_right hCXSY
    rw [hSY, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc Cmat Cmat, ← Matrix.add_mul,
      add_comm (Smat * Smat), hC2S2, one_mul]
  have hY_eq : Y = Cmat * R₁ := by
    dsimp only [R₁]
    rw [Matrix.mul_add, ← Matrix.mul_assoc Cmat (-Smat), Matrix.mul_neg, hCS_comm,
      Matrix.neg_mul, Matrix.mul_assoc Smat, ← Matrix.mul_assoc Cmat Cmat]
    have hCX : Cmat * X = -(Smat * Y) := eq_neg_of_add_eq_zero_left hCXSY
    rw [hCX, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc Smat Smat, ← Matrix.add_mul,
      add_comm (Smat * Smat), hC2S2, one_mul]
  have hW01 : W01 = (U₀ : Matrix (Fin N) (Fin N) ℂ) * (-Smat) * R₁ := by
    calc
      W01 = (U₀ : Matrix _ _ ℂ) * X := by
        dsimp only [X]; rw [← Matrix.mul_assoc, mem_unitaryGroup_iff.mp U₀.2, one_mul]
      _ = (U₀ : Matrix _ _ ℂ) * (-Smat * R₁) := by rw [hX_eq]
      _ = (U₀ : Matrix _ _ ℂ) * (-Smat) * R₁ := by simp only [Matrix.mul_assoc]
  have hW11 : W11 = U₁ * Cmat * R₁ := by
    calc
      W11 = U₁ * Y := by
        dsimp only [Y]; rw [← Matrix.mul_assoc, mem_unitaryGroup_iff.mp hU₁_u, one_mul]
      _ = U₁ * (Cmat * R₁) := by rw [hY_eq]
      _ = U₁ * Cmat * R₁ := by simp only [Matrix.mul_assoc]
  let toGate (M : Matrix (Fin N) (Fin N) ℂ) (hM : M ∈ unitaryGroup (Fin N) ℂ) : Gate m :=
    ⟨M.submatrix e e, submatrix_equiv_mem_unitary.mpr hM⟩
  let L₀ := toGate U₀ U₀.2
  let L₁ := toGate U₁ hU₁_u
  let R₀ := toGate V₀ V₀.2
  let R₁g := toGate R₁ hR₁_u
  let φ : (Fin m → Bool) → ℝ := fun x => 2 * θ (e x)
  refine ⟨L₀, L₁, R₀, R₁g, φ, ?_⟩
  apply Subtype.ext
  ext y x
  have hsnoc_y : y = Fin.snoc (e.symm (e (Fin.init y))) (y (Fin.last m)) := by
    rw [e.symm_apply_apply, Fin.snoc_init_self]
  have hsnoc_x : x = Fin.snoc (e.symm (e (Fin.init x))) (x (Fin.last m)) := by
    rw [e.symm_apply_apply, Fin.snoc_init_self]
  have hLHS : (U : Matrix _ _ ℂ) y x =
      blk (y (Fin.last m)) (x (Fin.last m)) (e (Fin.init y)) (e (Fin.init x)) := by
    dsimp only [blk, Matrix.of_apply]
    rw [e.symm_apply_apply, e.symm_apply_apply, Fin.snoc_init_self, Fin.snoc_init_self]
  rw [hLHS, Submonoid.coe_mul, Submonoid.coe_mul]
  let eSnoc : (Fin (m + 1) → Bool) ≃ Fin N × Bool :=
    { toFun := fun v => (e (Fin.init v), v (Fin.last m))
      invFun := fun p => Fin.snoc (e.symm p.1) p.2
      left_inv := fun v => by simp [Fin.snoc_init_self]
      right_inv := fun p => Prod.ext (by simp) (by simp) }
  have hmux_snoc (u v : Fin (m + 1) → Bool) :
      (multiplexorRy φ : Matrix _ _ ℂ) u v =
        if e (Fin.init u) = e (Fin.init v) then
          matRy (φ (Fin.init v)) (if u (Fin.last m) then 1 else 0)
            (if v (Fin.last m) then 1 else 0)
        else 0 := by
    rw [multiplexorRy_eq, multiplexor_apply]
    have hsp1 (z : Fin (m + 1) → Bool) : (bitSplitEquiv m 1 z).1 = Fin.init z := by
      funext i; rw [bitSplitEquiv_apply]; rfl
    have hsp2 (z : Fin (m + 1) → Bool) : (bitSplitEquiv m 1 z).2 = fun _ => z (Fin.last m) := by
      funext j; fin_cases j; rw [bitSplitEquiv_apply]
      exact congrArg z (Fin.ext (by simp [Fin.natAdd, Fin.last]))
    rw [hsp1, hsp1, hsp2, hsp2]
    have hiff : Fin.init u = Fin.init v ↔ e (Fin.init u) = e (Fin.init v) := e.apply_eq_iff_eq.symm
    rw [if_congr hiff rfl rfl]
    by_cases h : e (Fin.init u) = e (Fin.init v)
    · simp only [h, ↓reduceIte]
      rw [gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gateRy, bit1EquivFin2_apply,
        bit1EquivFin2_apply]
    · simp only [h, ↓reduceIte]
  let M_L : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ :=
    (lastCtrlMultiplexor L₀ L₁ : Matrix _ _ ℂ)
  let M_Ry : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ :=
    (multiplexorRy φ : Matrix _ _ ℂ)
  let M_R : Matrix (Fin (m + 1) → Bool) (Fin (m + 1) → Bool) ℂ :=
    (lastCtrlMultiplexor R₀ R₁g : Matrix _ _ ℂ)
  have hmid (i j : Fin N) (a b : Bool) :
      (M_L * M_Ry) (Fin.snoc (e.symm i) a) (Fin.snoc (e.symm j) b) =
      ((if a then U₁ else (U₀ : Matrix _ _ ℂ)) i j) *
        matRy (2 * θ j) (if a then 1 else 0) (if b then 1 else 0) := by
    rw [Matrix.mul_apply]
    have hsum := Fintype.sum_equiv eSnoc
      (fun v => M_L (Fin.snoc (e.symm i) a) v * M_Ry v (Fin.snoc (e.symm j) b))
      (fun p => M_L (Fin.snoc (e.symm i) a) (Fin.snoc (e.symm p.1) p.2) *
        M_Ry (Fin.snoc (e.symm p.1) p.2) (Fin.snoc (e.symm j) b))
      (fun v => by
        have hv : Fin.snoc (e.symm (e (Fin.init v))) (v (Fin.last m)) = v := by
          rw [e.symm_apply_apply, Fin.snoc_init_self]
        dsimp only [eSnoc, Equiv.coe_fn_mk]
        rw [hv])
    rw [hsum, Finset.sum_eq_single (j, a)]
    · simp only [M_L, M_Ry, lastCtrlMultiplexor_apply, hmux_snoc, Fin.snoc_last, Fin.init_snoc,
        Equiv.apply_symm_apply, ↓reduceIte, φ]
      cases a <;> simp [L₀, L₁, toGate]
    · intro p _ hp
      simp only [M_L, M_Ry, lastCtrlMultiplexor_apply, hmux_snoc, Fin.snoc_last, Fin.init_snoc,
        Equiv.apply_symm_apply]
      by_cases hp2 : a = p.2
      · have hp1 : p.1 ≠ j := fun h => hp (Prod.ext h hp2.symm)
        simp [hp1]
      · simp [hp2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  change blk (y (Fin.last m)) (x (Fin.last m)) (e (Fin.init y)) (e (Fin.init x)) =
    ((M_L * M_Ry) * M_R) y x
  rw [Matrix.mul_apply]
  have hsum2 := Fintype.sum_equiv eSnoc
    (fun v => (M_L * M_Ry) y v * M_R v x)
    (fun p => (M_L * M_Ry) (Fin.snoc (e.symm (e (Fin.init y))) (y (Fin.last m)))
      (Fin.snoc (e.symm p.1) p.2) *
      M_R (Fin.snoc (e.symm p.1) p.2) (Fin.snoc (e.symm (e (Fin.init x))) (x (Fin.last m))))
    (fun v => by
      have hv : Fin.snoc (e.symm (e (Fin.init v))) (v (Fin.last m)) = v := by
        rw [e.symm_apply_apply, Fin.snoc_init_self]
      dsimp only [eSnoc, Equiv.coe_fn_mk]
      rw [hv, ← hsnoc_y, ← hsnoc_x])
  rw [hsum2]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (x (Fin.last m))]
  · have hsum_entry :
        ∑ k : Fin N,
          ((if y (Fin.last m) then U₁ else (U₀ : Matrix _ _ ℂ)) (e (Fin.init y)) k) *
          matRy (2 * θ k) (if y (Fin.last m) then 1 else 0) (if x (Fin.last m) then 1 else 0) *
          ((if x (Fin.last m) then R₁ else (V₀ : Matrix _ _ ℂ)) k (e (Fin.init x))) =
        blk (y (Fin.last m)) (x (Fin.last m)) (e (Fin.init y)) (e (Fin.init x)) := by
      cases hy : y (Fin.last m) <;> cases hx : x (Fin.last m)
      · change _ = W00 (e (Fin.init y)) (e (Fin.init x))
        rw [hsvd]; simp only [Matrix.mul_apply, Cmat, Matrix.diagonal_apply, matRy_apply,
          Bool.false_eq_true, ↓reduceIte, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
          hcos_θ]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hr; simp [hr]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      · change _ = W01 (e (Fin.init y)) (e (Fin.init x))
        rw [hW01]; simp only [Matrix.mul_apply, Smat, Matrix.neg_apply, Matrix.diagonal_apply,
          matRy_apply, Bool.false_eq_true, ↓reduceIte, zero_ne_one,
          mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp [s]
        · intro r _ hr; simp [hr]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      · change _ = W10 (e (Fin.init y)) (e (Fin.init x))
        rw [hW10]; simp only [Matrix.mul_apply, Smat, Matrix.diagonal_apply, matRy_apply,
          Bool.false_eq_true, ↓reduceIte, one_ne_zero,
          mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp [s]
        · intro r _ hr; simp [hr]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      · change _ = W11 (e (Fin.init y)) (e (Fin.init x))
        rw [hW11]; simp only [Matrix.mul_apply, Cmat, Matrix.diagonal_apply, matRy_apply,
          ↓reduceIte, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), hcos_θ]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hr; simp [hr]
        · intro hm; exact absurd (Finset.mem_univ k) hm
    rw [← hsum_entry]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hmid]
    simp only [M_R, lastCtrlMultiplexor_apply, Fin.snoc_last, Fin.init_snoc, ↓reduceIte]
    cases x (Fin.last m) <;> simp [R₀, R₁g, toGate]
  · intro b _ hb
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [M_R, lastCtrlMultiplexor_apply, hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### Lemma 8: Demultiplexing (`main.tex:762-798`) -/

/-- **Lemma 8 (Demultiplexing of a 1-control multiplexor, `main.tex:762-798`)**: Every 1-control
multiplexor `lastCtrlMultiplexor U₀ U₁ : Gate (m + 1)` (`n = m + 1 ≥ 2`) decomposes as
`place Fin.castSuccEmb V * multiplexorRz θ * place Fin.castSuccEmb W`. -/
theorem lemma_8_demultiplexing {m : ℕ} (U₀ U₁ : Gate m) :
    ∃ (V W : Gate m) (θ : (Fin m → Bool) → ℝ),
      lastCtrlMultiplexor U₀ U₁ =
        place Fin.castSuccEmb V * multiplexorRz θ * place Fin.castSuccEmb W := by
  let A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
    (U₀ : Matrix _ _ ℂ) * star (U₁ : Matrix _ _ ℂ)
  have hA_u : A ∈ unitaryGroup (Fin m → Bool) ℂ :=
    mul_mem U₀.2 (Unitary.star_mem U₁.2)
  have : IsStarNormal A := by
    refine ⟨?_⟩
    change star A * A = A * star A
    rw [mem_unitaryGroup_iff'.mp hA_u, mem_unitaryGroup_iff.mp hA_u]
  obtain ⟨Vm, hVm_u, d, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  have hd_u : Matrix.diagonal d ∈ unitaryGroup (Fin m → Bool) ℂ := by
    rw [← hdiag]
    exact mul_mem (mul_mem (Unitary.star_mem hVm_u) hA_u) hVm_u
  have hd_norm (c : Fin m → Bool) : ‖d c‖ = 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hd_u) c) c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, star_apply, Matrix.one_apply_eq] at h
    rw [Finset.sum_eq_single c] at h
    · simp only [↓reduceIte] at h
      have hre := congrArg Complex.re h
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at hre
      nlinarith only [norm_nonneg (d c), hre]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ c) hm
  let θ : (Fin m → Bool) → ℝ := fun c => -Complex.arg (d c)
  let D : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
    Matrix.diagonal fun c => Complex.exp (-(I * ((θ c / 2 : ℝ) : ℂ)))
  have hD_u : D ∈ unitaryGroup (Fin m → Bool) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, star_apply, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 : -(I * ((θ a / 2 : ℝ) : ℂ)) +
            (starRingEnd ℂ) (-(I * ((θ a / 2 : ℝ) : ℂ))) = 0 := by
          simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
        rw [h0, Complex.exp_zero]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    · simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, star_apply, Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : a = k
      · subst h1; simp [Ne.symm hab]
      · simp [h1]
  have hD_sq : D * D = Matrix.diagonal d := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, ← Complex.exp_add]
      have h : -(I * ((θ a / 2 : ℝ) : ℂ)) + -(I * ((θ a / 2 : ℝ) : ℂ)) =
          (Complex.arg (d a) : ℂ) * I := by
        dsimp only [θ]; push_cast; ring
      rw [h]
      have harg := Complex.norm_mul_exp_arg_mul_I (d a)
      rw [hd_norm a, Complex.ofReal_one, one_mul] at harg
      exact harg
    · simp [D, hab]
  let Wm : Matrix (Fin m → Bool) (Fin m → Bool) ℂ := star D * star Vm * (U₀ : Matrix _ _ ℂ)
  have hWm_u : Wm ∈ unitaryGroup (Fin m → Bool) ℂ :=
    mul_mem (mul_mem (Unitary.star_mem hD_u) (Unitary.star_mem hVm_u)) U₀.2
  let V : Gate m := ⟨Vm, hVm_u⟩
  let W : Gate m := ⟨Wm, hWm_u⟩
  refine ⟨V, W, θ, ?_⟩
  have hD_star_eq : star D = Matrix.diagonal fun c => Complex.exp (I * ((θ c / 2 : ℝ) : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [D, star_apply, Matrix.diagonal_apply_eq, Complex.star_def, ← Complex.exp_conj]
      congr 1; simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    · simp [D, star_apply, hab, Ne.symm hab]
  have hmux_eq : multiplexorRz θ =
      lastCtrlMultiplexor ⟨D, hD_u⟩ ⟨star D, Unitary.star_mem hD_u⟩ := by
    apply Subtype.ext
    ext y x
    rw [multiplexorRz_eq, multiplexor_apply, lastCtrlMultiplexor_apply]
    have hsp1 (z : Fin (m + 1) → Bool) : (bitSplitEquiv m 1 z).1 = Fin.init z := by
      funext i; rw [bitSplitEquiv_apply]; rfl
    have hsp2 (z : Fin (m + 1) → Bool) : (bitSplitEquiv m 1 z).2 = fun _ => z (Fin.last m) := by
      funext j; fin_cases j; rw [bitSplitEquiv_apply]
      exact congrArg z (Fin.ext (by simp [Fin.natAdd, Fin.last]))
    rw [hsp1, hsp1, hsp2, hsp2]
    by_cases hb : y (Fin.last m) = x (Fin.last m)
    · rw [ite_eq_left hb]
      by_cases hc : Fin.init y = Fin.init x
      · rw [ite_eq_left hc, gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gateRz,
          bit1EquivFin2_apply, bit1EquivFin2_apply, hb]
        cases hx : x (Fin.last m)
        · simp [matRz_apply, D, hc]
        · simp only [↓reduceIte, matRz_apply, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
          change Complex.exp (I * ((θ (Fin.init x) / 2 : ℝ) : ℂ)) =
            (star D) (Fin.init y) (Fin.init x)
          rw [hD_star_eq]; simp [hc]
      · rw [ite_eq_right hc]
        cases hx : x (Fin.last m)
        · simp [D, hc]
        · simp only [↓reduceIte]
          change 0 = (star D) (Fin.init y) (Fin.init x)
          rw [hD_star_eq]; simp [hc]
    · rw [ite_eq_right hb]
      split_ifs
      · rw [gate1_apply_eq_fin2, gate1EquivUnitaryFin2_gateRz, bit1EquivFin2_apply,
          bit1EquivFin2_apply]
        cases hy : y (Fin.last m) <;> cases hx : x (Fin.last m) <;>
          simp_all [matRz_apply]
      · rfl
  rw [place_castSuccEmb_eq_lastCtrlMultiplexor, place_castSuccEmb_eq_lastCtrlMultiplexor,
    hmux_eq, lastCtrlMultiplexor_mul, lastCtrlMultiplexor_mul]
  congr 1
  · apply Subtype.ext
    simp only [Submonoid.coe_mul, V, W, Wm]
    calc
      (U₀ : Matrix _ _ ℂ)
          = (Vm * star Vm) * (U₀ : Matrix _ _ ℂ) := by rw [mem_unitaryGroup_iff.mp hVm_u, one_mul]
      _ = Vm * (D * star D) * star Vm * (U₀ : Matrix _ _ ℂ) := by
            rw [mem_unitaryGroup_iff.mp hD_u, mul_one]
      _ = Vm * D * (star D * star Vm * (U₀ : Matrix _ _ ℂ)) := by simp only [Matrix.mul_assoc]
  · apply Subtype.ext
    simp only [Submonoid.coe_mul, V, W, Wm]
    have hst_sq : star D * star D =
        star Vm * (U₁ : Matrix _ _ ℂ) * star (U₀ : Matrix _ _ ℂ) * Vm := by
      have h1 := congrArg star hD_sq
      rw [star_mul, ← hdiag, star_mul, star_mul, star_star] at h1
      dsimp only [A] at h1
      rw [star_mul, star_star] at h1
      simpa only [Matrix.mul_assoc] using h1
    calc
      (U₁ : Matrix _ _ ℂ)
          = (Vm * star Vm) * (U₁ : Matrix _ _ ℂ) *
              (star (U₀ : Matrix _ _ ℂ) * (U₀ : Matrix _ _ ℂ)) := by
            rw [mem_unitaryGroup_iff.mp hVm_u, mem_unitaryGroup_iff'.mp U₀.2, one_mul, mul_one]
      _ = Vm * (star Vm * (U₁ : Matrix _ _ ℂ) * star (U₀ : Matrix _ _ ℂ) * Vm) *
            star Vm * (U₀ : Matrix _ _ ℂ) := by
            calc
              Vm * star Vm * (U₁ : Matrix _ _ ℂ) * (star (U₀ : Matrix _ _ ℂ) * (U₀ : Matrix _ _ ℂ))
                  = Vm * star Vm * (U₁ : Matrix _ _ ℂ) * star (U₀ : Matrix _ _ ℂ) *
                      (Vm * star Vm) * (U₀ : Matrix _ _ ℂ) := by
                    rw [mem_unitaryGroup_iff.mp hVm_u, mul_one]; simp only [Matrix.mul_assoc]
              _ = Vm * (star Vm * (U₁ : Matrix _ _ ℂ) * star (U₀ : Matrix _ _ ℂ) * Vm) *
                    star Vm * (U₀ : Matrix _ _ ℂ) := by simp only [Matrix.mul_assoc]
      _ = Vm * (star D * star D) * star Vm * (U₀ : Matrix _ _ ℂ) := by rw [← hst_sq]
      _ = Vm * star D * (star D * star Vm * (U₀ : Matrix _ _ ℂ)) := by simp only [Matrix.mul_assoc]

/-! ### Lemma 9: Quantum Shannon Decomposition (`main.tex:802-846`) -/

/-- **Lemma 9 (Quantum Shannon Decomposition, `main.tex:802-846`)**: Every `(m + 1)`-qubit gate
`U : Gate (m + 1)` (`n = m + 1 ≥ 2`) decomposes into four `m`-qubit gates on qubits `0, …, m - 1`,
two `multiplexorRz` gates, and one `multiplexorRy` gate. -/
theorem lemma_9_quantum_shannon_decomposition {m : ℕ} (U : Gate (m + 1)) :
    ∃ (G₁ G₂ G₃ G₄ : Gate m) (φ₁ θ φ₂ : (Fin m → Bool) → ℝ),
      U = place Fin.castSuccEmb G₄ * multiplexorRz φ₂ * place Fin.castSuccEmb G₃ *
            multiplexorRy θ *
          place Fin.castSuccEmb G₂ * multiplexorRz φ₁ * place Fin.castSuccEmb G₁ := by
  obtain ⟨L₀, L₁, R₀, R₁, θ, hcsd⟩ := lemma_7_cosine_sine_decomposition U
  obtain ⟨G₄, G₃, φ₂, hL⟩ := lemma_8_demultiplexing L₀ L₁
  obtain ⟨G₂, G₁, φ₁, hR⟩ := lemma_8_demultiplexing R₀ R₁
  refine ⟨G₁, G₂, G₃, G₄, φ₁, θ, φ₂, ?_⟩
  rw [hcsd, hL, hR]
  simp only [mul_assoc]

end Papers.arxiv_2412_14828
