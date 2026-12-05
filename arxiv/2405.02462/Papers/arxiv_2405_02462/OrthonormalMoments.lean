module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Finite Sample Analysis
   and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression",
   arXiv:2405.02462, https://arxiv.org/abs/2405.02462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.Optimization.MatrixCompletion.Basic
public import Papers.arxiv_2405_02462.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Orthogonal, Stiefel, and Uniform Sphere Moment Identities

This module establishes second- and fourth-order inner-product moment identities for columns of
Haar-distributed orthonormal and orthogonal matrices as well as uniform unit-sphere vectors on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with the coincidence and
right-invariance of `Matrix.orthogonalHaarProb` and `MeasureTheory.orthogonalHaarProbMeasure`.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02462».stiefelCol`, `stiefelCol_def`, `stiefelCol_apply`,
  `continuous_stiefelCol`, `measurable_stiefelCol`: Column extraction of a real matrix into
  `EuclideanSpace ℝ (Fin n)` with continuity and measurability.
* `Papers.«arxiv-2405.02462».integral_sq_inner_stiefelHaarProb`,
  `integral_pow_four_inner_stiefelHaarProb`,
  `integral_sq_inner_mul_sq_inner_stiefelHaarProb`: Second, fourth, and cross-column fourth
  moments of inner products against Haar-distributed Stiefel columns (Identities 28, 29, 30).
* `Papers.«arxiv-2405.02462».integral_sq_inner_uniformSphereMeasure`,
  `integral_pow_four_inner_uniformSphereMeasure`: Second and fourth moments of inner products
  against the uniform unit-sphere probability measure.
* `Papers.«arxiv-2405.02462».orthogonalHaarProb_eq_orthogonalHaarProbMeasure`,
  `isMulRightInvariant_orthogonalHaarProb`, `integral_sq_inner_orthogonalHaarProb`,
  `integral_pow_four_inner_orthogonalHaarProb`,
  `integral_sq_inner_mul_sq_inner_orthogonalHaarProb`: Identification of
  `Matrix.orthogonalHaarProb` with `MeasureTheory.orthogonalHaarProbMeasure`, right-invariance,
  and column inner-product moments on the full orthogonal group `O(n)`.

## Source correspondence

* `arXiv:2405.02462v1` (`ex_article.tex`):
  * Appendix moment catalog (`\label{sec:identities}`, Identities 28, 29, 30) and Section 4
    (`thm:LSQ`) orthogonal-group invariance and column moments.
-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix

variable {n r : ℕ}

private theorem integral_sum_univ {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {f : ι → Ω → E}
    (hf : ∀ i, Integrable (f i) P) :
    ∫ ω, (∑ i : ι, f i ω) ∂P = ∑ i : ι, ∫ ω, f i ω ∂P :=
  integral_finsetSum Finset.univ fun i _ ↦ hf i

/-! ### Stiefel column extraction and continuity/measurability -/

/-- Extracts the `i`-th column of `U : Matrix (Fin n) (Fin r) ℝ` in `EuclideanSpace ℝ (Fin n)`. -/
def stiefelCol (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin r) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun a ↦ U a i

/-- Definitional characterization of `stiefelCol`. -/
theorem stiefelCol_def (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin r) :
    stiefelCol U i = WithLp.toLp 2 fun a ↦ U a i := by rfl

/-- Coordinate evaluation of `stiefelCol`. -/
@[simp, grind =] theorem stiefelCol_apply (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin r) (a : Fin n) :
    stiefelCol U i a = U a i := by rfl

/-- Extracting the `i`-th column as a Euclidean vector is continuous. -/
@[continuity, fun_prop] theorem continuous_stiefelCol (i : Fin r) :
    Continuous fun U : Matrix (Fin n) (Fin r) ℝ ↦ stiefelCol U i := by
  have h : (fun U : Matrix (Fin n) (Fin r) ℝ ↦ stiefelCol U i) =
      WithLp.toLp 2 ∘ fun U a ↦ U a i := by
    ext U a; simp [stiefelCol_apply]
  rw [h]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun a ↦ (continuous_apply i).comp (continuous_apply a))

/-- Extracting the `i`-th column as a Euclidean vector is measurable. -/
@[fun_prop] theorem measurable_stiefelCol (i : Fin r) :
    Measurable fun U : Matrix (Fin n) (Fin r) ℝ ↦ stiefelCol U i :=
  (continuous_stiefelCol i).measurable

/-! ### Orthogonal-group entry moment calculations -/

private abbrev orthEntry (g : Matrix.orthogonalGroup (Fin n) ℝ) (a k : Fin n) : ℝ :=
  (g : Matrix (Fin n) (Fin n) ℝ) a k

private theorem orthEntry_abs_le_one (g : Matrix.orthogonalGroup (Fin n) ℝ) (a k : Fin n) :
    |orthEntry g a k| ≤ 1 := by
  have hg := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2) k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hg
  have hle : orthEntry g a k ^ 2 ≤ 1 := by
    rw [← hg]
    simpa only [sq] using
      Finset.single_le_sum (fun b _ ↦ mul_self_nonneg (orthEntry g b k)) (Finset.mem_univ a)
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa only [sq] using hle)

private theorem measurable_orthEntry (a k : Fin n) :
    Measurable fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦ orthEntry g a k :=
  (Matrix.measurable_apply (i := a) (j := k)).comp measurable_subtype_coe

private theorem integrable_orth_bounded {f : Matrix.orthogonalGroup (Fin n) ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ g, |f g| ≤ C) :
    Integrable f (Matrix.orthogonalHaarProb n) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun g ↦ by simpa only [Real.norm_eq_abs] using hC g)

private theorem integrable_orth_four (a₁ k₁ a₂ k₂ a₃ k₃ a₄ k₄ : Fin n) :
    Integrable (fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦
      orthEntry g a₁ k₁ * orthEntry g a₂ k₂ * orthEntry g a₃ k₃ * orthEntry g a₄ k₄)
      (Matrix.orthogonalHaarProb n) :=
  integrable_orth_bounded
    ((((measurable_orthEntry a₁ k₁).mul (measurable_orthEntry a₂ k₂)).mul
      (measurable_orthEntry a₃ k₃)).mul (measurable_orthEntry a₄ k₄)) (C := 1) fun g ↦ by
    simp only [abs_mul]
    have h1 := orthEntry_abs_le_one g a₁ k₁
    have h2 := orthEntry_abs_le_one g a₂ k₂
    have h3 := orthEntry_abs_le_one g a₃ k₃
    have h4 := orthEntry_abs_le_one g a₄ k₄
    calc |orthEntry g a₁ k₁| * |orthEntry g a₂ k₂| * |orthEntry g a₃ k₃| * |orthEntry g a₄ k₄|
        ≤ 1 * 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num

private theorem integrable_orth_sq_mul_sq (a k c l : Fin n) :
    Integrable (fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦
      orthEntry g a k ^ 2 * orthEntry g c l ^ 2) (Matrix.orthogonalHaarProb n) := by
  have heq : (fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦
      orthEntry g a k ^ 2 * orthEntry g c l ^ 2) = fun g ↦
      orthEntry g a k * orthEntry g a k * orthEntry g c l * orthEntry g c l := by
    ext g; ring
  simpa only [heq] using integrable_orth_four a k a k c l c l

private theorem integrable_orth_pow_four (a k : Fin n) :
    Integrable (fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦ orthEntry g a k ^ 4)
      (Matrix.orthogonalHaarProb n) := by
  have heq : (fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦ orthEntry g a k ^ 4) = fun g ↦
      orthEntry g a k * orthEntry g a k * orthEntry g a k * orthEntry g a k := by
    ext g; ring
  simpa only [heq] using integrable_orth_four a k a k a k a k

private theorem integral_orth_mul_left (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    {f : Matrix.orthogonalGroup (Fin n) ℝ → ℝ} (hf : Measurable f) :
    ∫ g, f (Q * g) ∂Matrix.orthogonalHaarProb n = ∫ g, f g ∂Matrix.orthogonalHaarProb n := by
  have hm := integral_map (measurable_const_mul Q).aemeasurable hf.aestronglyMeasurable
    (μ := Matrix.orthogonalHaarProb n)
  rw [map_mul_left_eq_self (Matrix.orthogonalHaarProb n) Q] at hm
  exact hm.symm

private def permOrthogonal (σ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.of fun p q ↦ if p = σ q then 1 else 0, by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      σ.injective.eq_iff]⟩

private theorem permOrthogonal_mul_apply (σ : Equiv.Perm (Fin n))
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (q k : Fin n) :
    orthEntry (permOrthogonal σ * g) (σ q) k = orthEntry g q k := by
  simp [orthEntry, permOrthogonal, Submonoid.coe_mul, Matrix.mul_apply, σ.injective.eq_iff]

private def signOrthogonal (c : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal fun p ↦ if p = c then (-1 : ℝ) else 1, by
    rw [Matrix.mem_orthogonalGroup_iff', Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (by funext p; by_cases hp : p = c <;> simp [hp])⟩

private theorem signOrthogonal_mul_apply (c : Fin n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (p k : Fin n) :
    orthEntry (signOrthogonal c * g) p k = (if p = c then -1 else 1) * orthEntry g p k := by
  simp [orthEntry, signOrthogonal, Submonoid.coe_mul, Matrix.diagonal_mul]

private noncomputable def planarOrthogonal {a c : Fin n} (hac : a ≠ c) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  let s : ℝ := (Real.sqrt 2)⁻¹
  ⟨Matrix.of fun p q ↦
      if p = a then (if q = a then s else if q = c then s else 0)
      else if p = c then (if q = a then s else if q = c then -s else 0)
      else (if p = q then 1 else 0), by
    have hs2 : s * s = 1 / 2 := by
      dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [Matrix.mem_orthogonalGroup_iff']
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← Finset.sum_subset (Finset.subset_univ ({a, c, p} : Finset (Fin n))) (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2.1, hx.2.2])]
    by_cases hpa : p = a <;> by_cases hpc : p = c <;>
      by_cases hqa : q = a <;> by_cases hqc : q = c <;> by_cases hpq : p = q
    all_goals (subst_vars; simp_all [eq_comm])
    all_goals linarith [hs2]⟩

private theorem planarOrthogonal_mul_apply_first {a c : Fin n} (hac : a ≠ c)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (k : Fin n) :
    orthEntry (planarOrthogonal hac * g) a k =
      (Real.sqrt 2)⁻¹ * (orthEntry g a k + orthEntry g c k) := by
  simp only [orthEntry, planarOrthogonal, Submonoid.coe_mul, Matrix.mul_apply, Matrix.of_apply,
    ↓reduceIte]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, c} : Finset (Fin n))) (fun x _ hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2])]
  simp [hac, mul_add]

private theorem integral_orth_entry_sq (a k : Fin n) :
    ∫ g, orthEntry g a k ^ 2 ∂Matrix.orthogonalHaarProb n = 1 / (n : ℝ) := by
  have hn : 0 < n := by have := a.isLt; omega
  have hswap (b : Fin n) :
      ∫ g, orthEntry g b k ^ 2 ∂Matrix.orthogonalHaarProb n =
        ∫ g, orthEntry g a k ^ 2 ∂Matrix.orthogonalHaarProb n := by
    have h := integral_orth_mul_left (permOrthogonal (Equiv.swap a b))
      ((measurable_orthEntry b k).pow_const 2)
    have hstep (g : Matrix.orthogonalGroup (Fin n) ℝ) :
        orthEntry (permOrthogonal (Equiv.swap a b) * g) b k = orthEntry g a k := by
      simpa using permOrthogonal_mul_apply (Equiv.swap a b) g a k
    simp_rw [hstep] at h; exact h.symm
  have hsum : ∑ b : Fin n, (∫ g, orthEntry g b k ^ 2 ∂Matrix.orthogonalHaarProb n) = 1 := by
    rw [← integral_sum_univ fun b ↦
      integrable_orth_bounded ((measurable_orthEntry b k).pow_const 2) (C := 1) fun g ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (orthEntry_abs_le_one g b k)]
    have hcol (g : Matrix.orthogonalGroup (Fin n) ℝ) : ∑ b : Fin n, orthEntry g b k ^ 2 = 1 := by
      have hg := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2) k) k
      simpa only [orthEntry, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq]
        using hg
    simp_rw [hcol]; simp
  simp_rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hn.ne') (by linarith)

private theorem integral_orth_entry_pow_four (a k : Fin n) :
    ∫ g, orthEntry g a k ^ 4 ∂Matrix.orthogonalHaarProb n = 3 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  let μ := Matrix.orthogonalHaarProb n
  have hn : 1 ≤ n := by have := a.isLt; omega
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · cases hn1
    have ha0 : a = 0 := Subsingleton.elim a 0
    subst ha0
    have h1 (g : Matrix.orthogonalGroup (Fin 1) ℝ) : orthEntry g 0 k ^ 4 = 1 := by
      have hg := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mp g.2) k) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
        Matrix.one_apply_eq] at hg
      calc orthEntry g 0 k ^ 4 = (orthEntry g 0 k * orthEntry g 0 k) ^ 2 := by ring
        _ = 1 := by rw [hg]; norm_num
    simp_rw [h1]; norm_num
  · have hswap4 (b : Fin n) :
        ∫ g, orthEntry g b k ^ 4 ∂μ = ∫ g, orthEntry g a k ^ 4 ∂μ := by
      have h := integral_orth_mul_left (permOrthogonal (Equiv.swap a b))
        ((measurable_orthEntry b k).pow_const 4)
      have hstep (g : Matrix.orthogonalGroup (Fin n) ℝ) :
          orthEntry (permOrthogonal (Equiv.swap a b) * g) b k = orthEntry g a k := by
        simpa using permOrthogonal_mul_apply (Equiv.swap a b) g a k
      simp_rw [hstep] at h; exact h.symm
    have hrel (c : Fin n) (hac : a ≠ c) :
        3 * ∫ g, orthEntry g a k ^ 2 * orthEntry g c k ^ 2 ∂μ =
          ∫ g, orthEntry g a k ^ 4 ∂μ := by
      have hrot := integral_orth_mul_left (planarOrthogonal hac)
        ((measurable_orthEntry a k).pow_const 4)
      simp_rw [planarOrthogonal_mul_apply_first hac] at hrot
      have hs4 (x : ℝ) : ((Real.sqrt 2)⁻¹ * x) ^ 4 = (1 / 4 : ℝ) * x ^ 4 := by
        have hs2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
          rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
        calc ((Real.sqrt 2)⁻¹ * x) ^ 4 = (((Real.sqrt 2)⁻¹ : ℝ) ^ 2) ^ 2 * x ^ 4 := by ring
          _ = (1 / 4 : ℝ) * x ^ 4 := by rw [hs2]; ring
      simp_rw [hs4] at hrot
      let fEven : Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun g ↦
        orthEntry g a k ^ 4 + 6 * (orthEntry g a k ^ 2 * orthEntry g c k ^ 2) +
          orthEntry g c k ^ 4
      let fOdd : Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun g ↦
        4 * (orthEntry g a k * orthEntry g a k * orthEntry g a k * orthEntry g c k) +
          4 * (orthEntry g a k * orthEntry g c k * orthEntry g c k * orthEntry g c k)
      have hexp (g : Matrix.orthogonalGroup (Fin n) ℝ) :
          (orthEntry g a k + orthEntry g c k) ^ 4 = fEven g + fOdd g := by
        dsimp [fEven, fOdd]; ring
      have hmOdd : Measurable fOdd :=
        (measurable_const.mul
          ((((measurable_orthEntry a k).mul (measurable_orthEntry a k)).mul
            (measurable_orthEntry a k)).mul (measurable_orthEntry c k))).add
        (measurable_const.mul
          ((((measurable_orthEntry a k).mul (measurable_orthEntry c k)).mul
            (measurable_orthEntry c k)).mul (measurable_orthEntry c k)))
      have hIntOdd : Integrable fOdd μ :=
        ((integrable_orth_four a k a k a k c k).const_mul 4).add
          ((integrable_orth_four a k c k c k c k).const_mul 4)
      have hOdd0 : ∫ g, fOdd g ∂μ = 0 := by
        have hs := integral_orth_mul_left (signOrthogonal c) hmOdd
        have hneg (g : Matrix.orthogonalGroup (Fin n) ℝ) :
            fOdd (signOrthogonal c * g) = -fOdd g := by
          dsimp [fOdd]; repeat rw [signOrthogonal_mul_apply]
          simp [hac]; ring
        simp_rw [hneg, integral_neg] at hs; linarith
      have hIntEven : Integrable fEven μ :=
        ((integrable_orth_pow_four a k).add ((integrable_orth_sq_mul_sq a k c k).const_mul 6)).add
          (integrable_orth_pow_four c k)
      change ∫ g, (1 / 4 : ℝ) * (orthEntry g a k + orthEntry g c k) ^ 4 ∂μ =
        ∫ g, orthEntry g a k ^ 4 ∂μ at hrot
      rw [integral_const_mul] at hrot
      simp_rw [hexp] at hrot
      rw [integral_add hIntEven hIntOdd, hOdd0, add_zero] at hrot
      dsimp [fEven] at hrot
      rw [integral_add
          ((integrable_orth_pow_four a k).fun_add
            ((integrable_orth_sq_mul_sq a k c k).const_mul 6))
          (integrable_orth_pow_four c k),
        integral_add (integrable_orth_pow_four a k)
          ((integrable_orth_sq_mul_sq a k c k).const_mul 6),
        integral_const_mul, hswap4 c] at hrot
      linarith
    have hsum : ∑ c : Fin n, (∫ g, orthEntry g a k ^ 2 * orthEntry g c k ^ 2 ∂μ) = 1 / (n : ℝ) := by
      rw [← integral_sum_univ fun c ↦ integrable_orth_sq_mul_sq a k c k]
      have hcol (g : Matrix.orthogonalGroup (Fin n) ℝ) :
          ∑ c : Fin n, orthEntry g a k ^ 2 * orthEntry g c k ^ 2 = orthEntry g a k ^ 2 := by
        rw [← Finset.mul_sum]
        have hg := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2) k) k
        have h1 : ∑ c : Fin n, orthEntry g c k ^ 2 = 1 := by
          simpa only [orthEntry, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq]
            using hg
        rw [h1, mul_one]
      simp_rw [hcol]; exact integral_orth_entry_sq a k
    have hmul3 := congrArg (3 * ·) hsum
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)] at hmul3
    have herase : (∑ c ∈ Finset.univ.erase a,
        3 * ∫ g, orthEntry g a k ^ 2 * orthEntry g c k ^ 2 ∂μ) =
        ((n : ℝ) - 1) * ∫ g, orthEntry g a k ^ 4 ∂μ := by
      rw [Finset.sum_congr rfl fun c hc ↦ hrel c (Finset.mem_erase.mp hc).1.symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    have hdiag : (fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦
        orthEntry g a k ^ 2 * orthEntry g a k ^ 2) = fun g ↦ orthEntry g a k ^ 4 := by ext g; ring
    rw [herase, hdiag] at hmul3
    have hlin : ((n : ℝ) + 2) * (∫ g, orthEntry g a k ^ 4 ∂μ) = 3 / (n : ℝ) := by
      calc ((n : ℝ) + 2) * (∫ g, orthEntry g a k ^ 4 ∂μ)
          = 3 * (∫ g, orthEntry g a k ^ 4 ∂μ) +
              ((n : ℝ) - 1) * (∫ g, orthEntry g a k ^ 4 ∂μ) := by ring
        _ = 3 * (1 / (n : ℝ)) := hmul3
        _ = 3 / (n : ℝ) := by ring
    have hnpos : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    apply (eq_div_iff hnpos.ne').mpr
    calc (∫ g, orthEntry g a k ^ 4 ∂μ) * ((n : ℝ) * ((n : ℝ) + 2))
        = (n : ℝ) * (((n : ℝ) + 2) * ∫ g, orthEntry g a k ^ 4 ∂μ) := by ring
      _ = (n : ℝ) * (3 / (n : ℝ)) := by rw [hlin]
      _ = 3 := mul_div_cancel₀ 3 hn_ne

private theorem integral_orth_entry_sq_mul_sq_col (a : Fin n) {k l : Fin n} (hkl : k ≠ l) :
    ∫ g, orthEntry g a k ^ 2 * orthEntry g a l ^ 2 ∂Matrix.orthogonalHaarProb n =
      1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  let μ := Matrix.orthogonalHaarProb n
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact hkl (hsub.elim k l)
  obtain ⟨c₀, hac₀⟩ : ∃ c : Fin n, a ≠ c := by
    by_cases ha0 : a = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [ha0]; intro h; exact absurd (congrArg Fin.val h) (by simp)
    · exact ⟨⟨0, by omega⟩, ha0⟩
  let α : ℝ := ∫ g, orthEntry g a k ^ 2 * orthEntry g a l ^ 2 ∂μ
  have hα_eq (b : Fin n) : ∫ g, orthEntry g b k ^ 2 * orthEntry g b l ^ 2 ∂μ = α := by
    have h := integral_orth_mul_left (permOrthogonal (Equiv.swap a b))
      (f := fun g ↦ orthEntry g b k ^ 2 * orthEntry g b l ^ 2)
      (((measurable_orthEntry b k).pow_const 2).mul ((measurable_orthEntry b l).pow_const 2))
    have h1 (g : Matrix.orthogonalGroup (Fin n) ℝ) :
        orthEntry (permOrthogonal (Equiv.swap a b) * g) b k = orthEntry g a k := by
      simpa using permOrthogonal_mul_apply (Equiv.swap a b) g a k
    have h2 (g : Matrix.orthogonalGroup (Fin n) ℝ) :
        orthEntry (permOrthogonal (Equiv.swap a b) * g) b l = orthEntry g a l := by
      simpa using permOrthogonal_mul_apply (Equiv.swap a b) g a l
    simp_rw [h1, h2] at h; exact h.symm
  have hexists_perm (b d : Fin n) (hbd : b ≠ d) :
      ∃ σ : Equiv.Perm (Fin n), σ a = b ∧ σ c₀ = d := by
    let σ₁ := Equiv.swap a b
    let σ₂ := Equiv.swap (σ₁ c₀) d
    refine ⟨σ₂ * σ₁, ?_, by simp [σ₂]⟩
    have hne : b ≠ σ₁ c₀ := fun h ↦
      hac₀ (σ₁.injective (by simpa only [σ₁, Equiv.swap_apply_left] using h))
    simp [σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hne hbd]
  let β : ℝ := ∫ g, orthEntry g a k ^ 2 * orthEntry g c₀ l ^ 2 ∂μ
  let γ : ℝ := ∫ g, orthEntry g a k * orthEntry g a l * orthEntry g c₀ k * orthEntry g c₀ l ∂μ
  have hβ_eq (b d : Fin n) (hbd : b ≠ d) :
      ∫ g, orthEntry g b k ^ 2 * orthEntry g d l ^ 2 ∂μ = β := by
    obtain ⟨σ, rfl, rfl⟩ := hexists_perm b d hbd
    have h := integral_orth_mul_left (permOrthogonal σ)
      (f := fun g ↦ orthEntry g (σ a) k ^ 2 * orthEntry g (σ c₀) l ^ 2)
      (((measurable_orthEntry (σ a) k).pow_const 2).mul
        ((measurable_orthEntry (σ c₀) l).pow_const 2))
    simp_rw [permOrthogonal_mul_apply] at h; exact h.symm
  have hγ_eq (b d : Fin n) (hbd : b ≠ d) :
      ∫ g, orthEntry g b k * orthEntry g b l * orthEntry g d k * orthEntry g d l ∂μ = γ := by
    obtain ⟨σ, rfl, rfl⟩ := hexists_perm b d hbd
    have h := integral_orth_mul_left (permOrthogonal σ)
      (f := fun g ↦ orthEntry g (σ a) k * orthEntry g (σ a) l *
        orthEntry g (σ c₀) k * orthEntry g (σ c₀) l)
      ((((measurable_orthEntry (σ a) k).mul (measurable_orthEntry (σ a) l)).mul
        (measurable_orthEntry (σ c₀) k)).mul (measurable_orthEntry (σ c₀) l))
    simp_rw [permOrthogonal_mul_apply] at h; exact h.symm
  have heq1 : α + ((n : ℝ) - 1) * β = 1 / (n : ℝ) := by
    have hsum : ∑ d : Fin n, (∫ g, orthEntry g a k ^ 2 * orthEntry g d l ^ 2 ∂μ) = 1 / (n : ℝ) := by
      rw [← integral_sum_univ fun d ↦ integrable_orth_sq_mul_sq a k d l]
      have hcol (g : Matrix.orthogonalGroup (Fin n) ℝ) :
          ∑ d : Fin n, orthEntry g a k ^ 2 * orthEntry g d l ^ 2 = orthEntry g a k ^ 2 := by
        rw [← Finset.mul_sum]
        have hg := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2) l) l
        have h1 : ∑ d : Fin n, orthEntry g d l ^ 2 = 1 := by
          simpa only [orthEntry, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq]
            using hg
        rw [h1, mul_one]
      simp_rw [hcol]; exact integral_orth_entry_sq a k
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)] at hsum
    have herase : (∑ d ∈ Finset.univ.erase a,
        ∫ g, orthEntry g a k ^ 2 * orthEntry g d l ^ 2 ∂μ) = ((n : ℝ) - 1) * β := by
      rw [Finset.sum_congr rfl fun d hd ↦ hβ_eq a d (Finset.mem_erase.mp hd).1.symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [herase] at hsum; exact hsum
  have heq2 : α + ((n : ℝ) - 1) * γ = 0 := by
    have hsum : ∑ d : Fin n,
        (∫ g, orthEntry g a k * orthEntry g a l * orthEntry g d k * orthEntry g d l ∂μ) = 0 := by
      rw [← integral_sum_univ fun d ↦ integrable_orth_four a k a l d k d l]
      have horth (g : Matrix.orthogonalGroup (Fin n) ℝ) :
          ∑ d : Fin n, orthEntry g a k * orthEntry g a l * orthEntry g d k * orthEntry g d l =
            0 := by
        have hmul (d : Fin n) :
            orthEntry g a k * orthEntry g a l * orthEntry g d k * orthEntry g d l =
              (orthEntry g a k * orthEntry g a l) * (orthEntry g d k * orthEntry g d l) :=
          mul_assoc _ _ _
        simp_rw [hmul, ← Finset.mul_sum]
        have hg := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2) k) l
        have h0 : ∑ d : Fin n, orthEntry g d k * orthEntry g d l = 0 := by
          simpa only [orthEntry, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.one_apply_ne hkl] using hg
        rw [h0, mul_zero]
      simp_rw [horth]; simp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)] at hsum
    have hdiag : (∫ g, orthEntry g a k * orthEntry g a l * orthEntry g a k * orthEntry g a l ∂μ) =
        α := by
      dsimp [α]; congr with g; ring
    have herase : (∑ d ∈ Finset.univ.erase a,
        ∫ g, orthEntry g a k * orthEntry g a l * orthEntry g d k * orthEntry g d l ∂μ) =
        ((n : ℝ) - 1) * γ := by
      rw [Finset.sum_congr rfl fun d hd ↦ hγ_eq a d (Finset.mem_erase.mp hd).1.symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hdiag, herase] at hsum; exact hsum
  have heq3 : α = β + 2 * γ := by
    have hrot := integral_orth_mul_left (planarOrthogonal hac₀)
      (f := fun g ↦ orthEntry g a k ^ 2 * orthEntry g a l ^ 2)
      (((measurable_orthEntry a k).pow_const 2).mul ((measurable_orthEntry a l).pow_const 2))
    simp_rw [planarOrthogonal_mul_apply_first hac₀] at hrot
    have hs4 (x y : ℝ) :
        ((Real.sqrt 2)⁻¹ * x) ^ 2 * ((Real.sqrt 2)⁻¹ * y) ^ 2 = (1 / 4 : ℝ) * (x ^ 2 * y ^ 2) := by
      have hs2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc ((Real.sqrt 2)⁻¹ * x) ^ 2 * ((Real.sqrt 2)⁻¹ * y) ^ 2
          = (((Real.sqrt 2)⁻¹ : ℝ) ^ 2) ^ 2 * (x ^ 2 * y ^ 2) := by ring
        _ = (1 / 4 : ℝ) * (x ^ 2 * y ^ 2) := by rw [hs2]; ring
    simp_rw [hs4] at hrot
    let fEven : Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun g ↦
      orthEntry g a k ^ 2 * orthEntry g a l ^ 2 + orthEntry g c₀ k ^ 2 * orthEntry g c₀ l ^ 2 +
        orthEntry g a k ^ 2 * orthEntry g c₀ l ^ 2 + orthEntry g c₀ k ^ 2 * orthEntry g a l ^ 2 +
        4 * (orthEntry g a k * orthEntry g a l * orthEntry g c₀ k * orthEntry g c₀ l)
    let fOdd : Matrix.orthogonalGroup (Fin n) ℝ → ℝ := fun g ↦
      2 * (orthEntry g a k * orthEntry g a k * orthEntry g a l * orthEntry g c₀ l +
        orthEntry g a k * orthEntry g c₀ k * orthEntry g a l * orthEntry g a l +
        orthEntry g c₀ k * orthEntry g c₀ l * orthEntry g a k * orthEntry g c₀ l +
        orthEntry g c₀ k * orthEntry g c₀ l * orthEntry g c₀ k * orthEntry g a l)
    have hexp (g : Matrix.orthogonalGroup (Fin n) ℝ) :
        (orthEntry g a k + orthEntry g c₀ k) ^ 2 * (orthEntry g a l + orthEntry g c₀ l) ^ 2 =
          fEven g + fOdd g := by dsimp [fEven, fOdd]; ring
    have hm4 (a₁ k₁ a₂ k₂ a₃ k₃ a₄ k₄ : Fin n) : Measurable fun g ↦
        orthEntry g a₁ k₁ * orthEntry g a₂ k₂ * orthEntry g a₃ k₃ * orthEntry g a₄ k₄ :=
      (((measurable_orthEntry a₁ k₁).mul (measurable_orthEntry a₂ k₂)).mul
        (measurable_orthEntry a₃ k₃)).mul (measurable_orthEntry a₄ k₄)
    have hmOdd : Measurable fOdd :=
      measurable_const.mul
        ((((hm4 a k a k a l c₀ l).add (hm4 a k c₀ k a l a l)).add
          (hm4 c₀ k c₀ l a k c₀ l)).add (hm4 c₀ k c₀ l c₀ k a l))
    have hIntOdd : Integrable fOdd μ :=
      ((((integrable_orth_four a k a k a l c₀ l).add (integrable_orth_four a k c₀ k a l a l)).add
        (integrable_orth_four c₀ k c₀ l a k c₀ l)).add
        (integrable_orth_four c₀ k c₀ l c₀ k a l)).const_mul 2
    have hOdd0 : ∫ g, fOdd g ∂μ = 0 := by
      have hs := integral_orth_mul_left (signOrthogonal c₀) hmOdd
      have hneg (g : Matrix.orthogonalGroup (Fin n) ℝ) :
          fOdd (signOrthogonal c₀ * g) = -fOdd g := by
        dsimp [fOdd]; repeat rw [signOrthogonal_mul_apply]
        simp [hac₀]; ring
      simp_rw [hneg, integral_neg] at hs; linarith
    have hIntEven : Integrable fEven μ :=
      ((((integrable_orth_sq_mul_sq a k a l).add (integrable_orth_sq_mul_sq c₀ k c₀ l)).add
        (integrable_orth_sq_mul_sq a k c₀ l)).add (integrable_orth_sq_mul_sq c₀ k a l)).add
        ((integrable_orth_four a k a l c₀ k c₀ l).const_mul 4)
    change ∫ g, (1 / 4 : ℝ) *
      ((orthEntry g a k + orthEntry g c₀ k) ^ 2 * (orthEntry g a l + orthEntry g c₀ l) ^ 2) ∂μ =
      α at hrot
    rw [integral_const_mul] at hrot
    simp_rw [hexp] at hrot
    rw [integral_add hIntEven hIntOdd, hOdd0, add_zero] at hrot
    dsimp [fEven] at hrot
    rw [integral_add
        ((((integrable_orth_sq_mul_sq a k a l).fun_add
          (integrable_orth_sq_mul_sq c₀ k c₀ l)).fun_add
          (integrable_orth_sq_mul_sq a k c₀ l)).fun_add
          (integrable_orth_sq_mul_sq c₀ k a l))
        ((integrable_orth_four a k a l c₀ k c₀ l).const_mul 4),
      integral_add (((integrable_orth_sq_mul_sq a k a l).fun_add
        (integrable_orth_sq_mul_sq c₀ k c₀ l)).fun_add
        (integrable_orth_sq_mul_sq a k c₀ l))
        (integrable_orth_sq_mul_sq c₀ k a l),
      integral_add ((integrable_orth_sq_mul_sq a k a l).fun_add
        (integrable_orth_sq_mul_sq c₀ k c₀ l))
        (integrable_orth_sq_mul_sq a k c₀ l),
      integral_add (integrable_orth_sq_mul_sq a k a l)
        (integrable_orth_sq_mul_sq c₀ k c₀ l),
      integral_const_mul, hα_eq c₀, hβ_eq c₀ a hac₀.symm] at hrot
    change (1 / 4 : ℝ) * (α + α + β + β + 4 * γ) = α at hrot
    linarith
  have hlin : ((n : ℝ) + 2) * α = 1 / (n : ℝ) := by
    have h3 := congrArg (((n : ℝ) - 1) * ·) heq3
    linarith [heq1, heq2, h3]
  have hnpos : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hnpos.ne').mpr
  calc α * ((n : ℝ) * ((n : ℝ) + 2))
      = (n : ℝ) * (((n : ℝ) + 2) * α) := by ring
    _ = (n : ℝ) * (1 / (n : ℝ)) := by rw [hlin]
    _ = 1 := mul_div_cancel₀ 1 hn_ne

private theorem exists_orth_inner_eq_norm_mul_entry {m' : ℕ}
    (b : EuclideanSpace ℝ (Fin (m' + 1))) :
    ∃ Q : Matrix.orthogonalGroup (Fin (m' + 1)) ℝ,
      ∀ U : Matrix (Fin (m' + 1)) (Fin r) ℝ, ∀ i : Fin r,
        ⟪b, stiefelCol U i⟫_ℝ =
          ‖b‖ * ((Q : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) * U) (Fin.last m') i := by
  by_cases hb : b = 0
  · refine ⟨1, fun U i ↦ ?_⟩
    subst hb; simp
  · let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1 :=
      ⟨‖b‖⁻¹ • b, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg b)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]⟩
    obtain ⟨Q, hQ⟩ := TauCeti.orthogonalGroupLastColumn_surjective m' u
    refine ⟨Q⁻¹, fun U i ↦ ?_⟩
    have hcol : Matrix.UnitaryGroup.toLinearIsometryEquiv Q
        (EuclideanSpace.single (Fin.last m') 1) = ‖b‖⁻¹ • b := by
      rw [← TauCeti.coe_orthogonalGroupLastColumn m' Q, hQ]
    have hb_eq : b = ‖b‖ • Matrix.UnitaryGroup.toLinearIsometryEquiv Q
        (EuclideanSpace.single (Fin.last m') 1) := by
      rw [hcol, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), one_smul]
    nth_rw 1 [hb_eq]
    rw [real_inner_smul_left]
    congr 1
    rw [(Matrix.UnitaryGroup.toLinearIsometryEquiv Q).inner_map_eq_flip,
      ← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply,
      EuclideanSpace.inner_single_left,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, stiefelCol_apply]

private theorem integral_stiefel_mul_left_eq_orth {m' : ℕ} (hr : r ≤ m' + 1)
    (Q : Matrix.orthogonalGroup (Fin (m' + 1)) ℝ)
    {f : Matrix (Fin (m' + 1)) (Fin r) ℝ → ℝ} (hf : Measurable f) :
    ∫ U, f ((Q : Matrix _ _ ℝ) * U) ∂Matrix.stiefelHaarProb (m' + 1) r hr =
      ∫ g, f (Matrix.stiefelProj hr g) ∂Matrix.orthogonalHaarProb (m' + 1) := by
  have hcont : Continuous fun U : Matrix (Fin (m' + 1)) (Fin r) ℝ ↦
      (Q : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) * U :=
    continuous_const.matrix_mul continuous_id
  have hm := integral_map hcont.measurable.aemeasurable hf.aestronglyMeasurable
    (μ := Matrix.stiefelHaarProb (m' + 1) r hr)
  rw [Matrix.map_mul_left_stiefelHaarProb hr Q] at hm
  rw [← hm, Matrix.stiefelHaarProb_def,
    integral_map (Matrix.measurable_stiefelProj hr).aemeasurable hf.aestronglyMeasurable]

/-! ### Stiefel-Haar and uniform sphere inner-product moments -/

/-- Expected squared inner product `𝔼[⟪b, qᵢ⟫²]` for a Stiefel-Haar column equals
`‖b‖ ^ 2 * (1 / n)`. -/
theorem integral_sq_inner_stiefelHaarProb (hr : r ≤ n) (b : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    ∫ U, ⟪b, stiefelCol U i⟫_ℝ ^ 2 ∂Matrix.stiefelHaarProb n r hr =
      ‖b‖ ^ 2 * (1 / (n : ℝ)) := by
  have hn : 0 < n := by have := i.isLt; omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨Q, hQ⟩ := exists_orth_inner_eq_norm_mul_entry (r := r) b
  have hrew (U : Matrix (Fin (m' + 1)) (Fin r) ℝ) :
      ⟪b, stiefelCol U i⟫_ℝ ^ 2 =
        ‖b‖ ^ 2 * (((Q : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) * U) (Fin.last m') i) ^ 2 := by
    rw [hQ U i, mul_pow]
  simp_rw [hrew]
  rw [integral_const_mul,
    integral_stiefel_mul_left_eq_orth hr Q (f := fun U ↦ U (Fin.last m') i ^ 2)
      ((Matrix.measurable_apply (i := Fin.last m') (j := i)).pow_const 2)]
  congr 1
  simpa only [Matrix.stiefelProj_apply, orthEntry] using
    integral_orth_entry_sq (Fin.last m') (Fin.castLE hr i)

/-- Expected fourth inner product `𝔼[⟪b, qᵢ⟫⁴]` for a Stiefel-Haar column equals
`‖b‖ ^ 4 * (3 / (n * (n + 2)))`. -/
theorem integral_pow_four_inner_stiefelHaarProb (hr : r ≤ n) (b : EuclideanSpace ℝ (Fin n))
    (i : Fin r) :
    ∫ U, ⟪b, stiefelCol U i⟫_ℝ ^ 4 ∂Matrix.stiefelHaarProb n r hr =
      ‖b‖ ^ 4 * (3 / ((n : ℝ) * ((n : ℝ) + 2))) := by
  have hn : 0 < n := by have := i.isLt; omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨Q, hQ⟩ := exists_orth_inner_eq_norm_mul_entry (r := r) b
  have hrew (U : Matrix (Fin (m' + 1)) (Fin r) ℝ) :
      ⟪b, stiefelCol U i⟫_ℝ ^ 4 =
        ‖b‖ ^ 4 * (((Q : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) * U) (Fin.last m') i) ^ 4 := by
    rw [hQ U i, mul_pow]
  simp_rw [hrew]
  rw [integral_const_mul,
    integral_stiefel_mul_left_eq_orth hr Q (f := fun U ↦ U (Fin.last m') i ^ 4)
      ((Matrix.measurable_apply (i := Fin.last m') (j := i)).pow_const 4)]
  congr 1
  simpa only [Matrix.stiefelProj_apply, orthEntry] using
    integral_orth_entry_pow_four (Fin.last m') (Fin.castLE hr i)

/-- Expected cross-column fourth moment `𝔼[⟪b, qᵢ⟫² ⟪b, qⱼ⟫²]` (`i ≠ j`) under `stiefelHaarProb`
equals `‖b‖ ^ 4 * (1 / (n * (n + 2)))`. -/
theorem integral_sq_inner_mul_sq_inner_stiefelHaarProb (hr : r ≤ n) (b : EuclideanSpace ℝ (Fin n))
    {i j : Fin r} (hij : i ≠ j) :
    ∫ U, ⟪b, stiefelCol U i⟫_ℝ ^ 2 * ⟪b, stiefelCol U j⟫_ℝ ^ 2 ∂Matrix.stiefelHaarProb n r hr =
      ‖b‖ ^ 4 * (1 / ((n : ℝ) * ((n : ℝ) + 2))) := by
  have hn : 0 < n := by have := i.isLt; omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨Q, hQ⟩ := exists_orth_inner_eq_norm_mul_entry (r := r) b
  have hrew (U : Matrix (Fin (m' + 1)) (Fin r) ℝ) :
      ⟪b, stiefelCol U i⟫_ℝ ^ 2 * ⟪b, stiefelCol U j⟫_ℝ ^ 2 =
        ‖b‖ ^ 4 * ((((Q : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) * U) (Fin.last m') i) ^ 2 *
          (((Q : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) * U) (Fin.last m') j) ^ 2) := by
    rw [hQ U i, hQ U j]; ring
  simp_rw [hrew]
  rw [integral_const_mul,
    integral_stiefel_mul_left_eq_orth hr Q
      (f := fun U ↦ U (Fin.last m') i ^ 2 * U (Fin.last m') j ^ 2)
      (((Matrix.measurable_apply (i := Fin.last m') (j := i)).pow_const 2).mul
        ((Matrix.measurable_apply (i := Fin.last m') (j := j)).pow_const 2))]
  congr 1
  have hcast_ne : Fin.castLE hr i ≠ Fin.castLE hr j :=
    fun h ↦ hij ((Fin.castLE_injective hr) h)
  simpa only [Matrix.stiefelProj_apply, orthEntry] using
    integral_orth_entry_sq_mul_sq_col (Fin.last m') hcast_ne

private theorem map_lastCol_orthogonalHaarProb (m' : ℕ) :
    (Matrix.orthogonalHaarProb (m' + 1)).map (TauCeti.orthogonalGroupLastColumn m') =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m' + 1))) := by
  have hm_ne_zero : TauCeti.orthogonalGroupMeasure m' Set.univ ≠ 0 := by
    intro h0
    have hpos := TauCeti.orthogonalGroupVolume_pos m'
    rw [TauCeti.orthogonalGroupVolume_def, Measure.real, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [Matrix.orthogonalHaarProb_def,
    Measure.map_smul _ (TauCeti.continuous_orthogonalGroupLastColumn m').measurable.aemeasurable,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure m',
    TauCeti.orthogonalGroupMeasure_univ_succ m',
    ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hm_ne_zero), smul_smul, mul_assoc,
    ENNReal.inv_mul_cancel hm_ne_zero (measure_ne_top _ _), mul_one,
    TauCeti.Probability.uniformSphereMeasure_def]

/-- Expected squared inner product `𝔼[⟪b, q⟫²]` on `uniformSphereMeasure` equals
`‖b‖ ^ 2 * (1 / n)`. -/
theorem integral_sq_inner_uniformSphereMeasure (b : EuclideanSpace ℝ (Fin n)) :
    ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪b, (q : EuclideanSpace ℝ (Fin n))⟫_ℝ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ‖b‖ ^ 2 * (1 / (n : ℝ)) := by
  have h := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure b b
  simp_rw [← sq] at h
  rw [h, real_inner_self_eq_norm_sq, finrank_euclideanSpace_fin, div_eq_mul_one_div]

/-- Expected fourth inner product `𝔼[⟪b, q⟫⁴]` on `uniformSphereMeasure` equals
`‖b‖ ^ 4 * (3 / (n * (n + 2)))`. -/
theorem integral_pow_four_inner_uniformSphereMeasure (b : EuclideanSpace ℝ (Fin n)) :
    ∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ⟪b, (q : EuclideanSpace ℝ (Fin n))⟫_ℝ ^ 4
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ‖b‖ ^ 4 * (3 / ((n : ℝ) * ((n : ℝ) + 2))) := by
  rcases eq_zero_or_pos n with rfl | hn
  · have hb0 : b = 0 := Subsingleton.elim b 0
    subst hb0; simp
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hcont : Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m' + 1))) 1 ↦
        ⟪b, (q : EuclideanSpace ℝ (Fin (m' + 1)))⟫_ℝ ^ 4 :=
      ((continuous_const.inner continuous_subtype_val).pow 4)
    rw [← map_lastCol_orthogonalHaarProb m',
      integral_map (TauCeti.continuous_orthogonalGroupLastColumn m').measurable.aemeasurable
        hcont.aestronglyMeasurable]
    have hstiefel := integral_pow_four_inner_stiefelHaarProb (le_refl (m' + 1)) b (Fin.last m')
    have hmeas_st : Measurable fun U : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ ↦
        ⟪b, stiefelCol U (Fin.last m')⟫_ℝ ^ 4 := by
      have hlin (U : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) :
          ⟪b, stiefelCol U (Fin.last m')⟫_ℝ =
            ∑ a : Fin (m' + 1), b a * U a (Fin.last m') := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, stiefelCol_apply]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      simp_rw [hlin]
      exact (Finset.measurable_sum _ fun a _ ↦
        measurable_const.mul (Matrix.measurable_apply (i := a) (j := Fin.last m'))).pow_const 4
    rw [Matrix.stiefelHaarProb_def, integral_map
      (Matrix.measurable_stiefelProj (le_refl (m' + 1))).aemeasurable
      hmeas_st.aestronglyMeasurable] at hstiefel
    rw [← hstiefel]
    congr with g
    have hcol : (TauCeti.orthogonalGroupLastColumn m' g : EuclideanSpace ℝ (Fin (m' + 1))) =
        stiefelCol (Matrix.stiefelProj (le_refl (m' + 1)) g) (Fin.last m') := by
      ext a
      rw [TauCeti.coe_orthogonalGroupLastColumn,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_single]
      simp
    rw [hcol]

/-! ### Orthogonal-group Haar coincidence, right-invariance, and column moments -/

/-- `Matrix.orthogonalHaarProb n` coincides with
`MeasureTheory.orthogonalHaarProbMeasure n`. -/
theorem orthogonalHaarProb_eq_orthogonalHaarProbMeasure (n : ℕ) :
    Matrix.orthogonalHaarProb n = MeasureTheory.orthogonalHaarProbMeasure n :=
  MeasureTheory.eq_orthogonalHaarProbMeasure_of_isMulLeftInvariant n
    (Matrix.orthogonalHaarProb n)

/-- The normalized Haar probability measure `Matrix.orthogonalHaarProb n` is
right-translation invariant. -/
theorem isMulRightInvariant_orthogonalHaarProb (n : ℕ) :
    (Matrix.orthogonalHaarProb n).IsMulRightInvariant := by
  rw [orthogonalHaarProb_eq_orthogonalHaarProbMeasure]
  infer_instance

private theorem stiefelCol_stiefelProj_refl (g : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    stiefelCol (Matrix.stiefelProj (le_refl n) g) i =
      stiefelCol (g : Matrix (Fin n) (Fin n) ℝ) i := by
  ext a
  rw [stiefelCol_apply, stiefelCol_apply, Matrix.stiefelProj_apply]
  rfl

/-- Expected squared inner product `𝔼[⟪b, gᵢ⟫²]` for a column of a Haar-distributed orthogonal
matrix equals `‖b‖ ^ 2 * (1 / n)`. -/
theorem integral_sq_inner_orthogonalHaarProb (b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∫ g, ⟪b, stiefelCol (g : Matrix (Fin n) (Fin n) ℝ) i⟫_ℝ ^ 2
      ∂Matrix.orthogonalHaarProb n = ‖b‖ ^ 2 * (1 / (n : ℝ)) := by
  have hmeas : Measurable fun U : Matrix (Fin n) (Fin n) ℝ ↦ ⟪b, stiefelCol U i⟫_ℝ ^ 2 :=
    ((continuous_const.inner (continuous_stiefelCol i)).pow 2).measurable
  have h := integral_sq_inner_stiefelHaarProb (le_refl n) b i
  rw [Matrix.stiefelHaarProb_def,
    integral_map (Matrix.measurable_stiefelProj (le_refl n)).aemeasurable
      hmeas.aestronglyMeasurable] at h
  simp_rw [stiefelCol_stiefelProj_refl] at h
  exact h

/-- Expected fourth inner product `𝔼[⟪b, gᵢ⟫⁴]` for a column of a Haar-distributed orthogonal
matrix equals `‖b‖ ^ 4 * (3 / (n * (n + 2)))`. -/
theorem integral_pow_four_inner_orthogonalHaarProb (b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∫ g, ⟪b, stiefelCol (g : Matrix (Fin n) (Fin n) ℝ) i⟫_ℝ ^ 4
      ∂Matrix.orthogonalHaarProb n = ‖b‖ ^ 4 * (3 / ((n : ℝ) * ((n : ℝ) + 2))) := by
  have hmeas : Measurable fun U : Matrix (Fin n) (Fin n) ℝ ↦ ⟪b, stiefelCol U i⟫_ℝ ^ 4 :=
    ((continuous_const.inner (continuous_stiefelCol i)).pow 4).measurable
  have h := integral_pow_four_inner_stiefelHaarProb (le_refl n) b i
  rw [Matrix.stiefelHaarProb_def,
    integral_map (Matrix.measurable_stiefelProj (le_refl n)).aemeasurable
      hmeas.aestronglyMeasurable] at h
  simp_rw [stiefelCol_stiefelProj_refl] at h
  exact h

/-- Expected cross-column fourth moment `𝔼[⟪b, gᵢ⟫² ⟪b, gⱼ⟫²]` (`i ≠ j`) under
`Matrix.orthogonalHaarProb` equals `‖b‖ ^ 4 * (1 / (n * (n + 2)))`. -/
theorem integral_sq_inner_mul_sq_inner_orthogonalHaarProb (b : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    ∫ g, ⟪b, stiefelCol (g : Matrix (Fin n) (Fin n) ℝ) i⟫_ℝ ^ 2 *
        ⟪b, stiefelCol (g : Matrix (Fin n) (Fin n) ℝ) j⟫_ℝ ^ 2
      ∂Matrix.orthogonalHaarProb n = ‖b‖ ^ 4 * (1 / ((n : ℝ) * ((n : ℝ) + 2))) := by
  have hmeas : Measurable fun U : Matrix (Fin n) (Fin n) ℝ ↦
      ⟪b, stiefelCol U i⟫_ℝ ^ 2 * ⟪b, stiefelCol U j⟫_ℝ ^ 2 :=
    (((continuous_const.inner (continuous_stiefelCol i)).pow 2).mul
      ((continuous_const.inner (continuous_stiefelCol j)).pow 2)).measurable
  have h := integral_sq_inner_mul_sq_inner_stiefelHaarProb (le_refl n) b hij
  rw [Matrix.stiefelHaarProb_def,
    integral_map (Matrix.measurable_stiefelProj (le_refl n)).aemeasurable
      hmeas.aestronglyMeasurable] at h
  simp_rw [stiefelCol_stiefelProj_refl] at h
  exact h

end Papers.arxiv_2405_02462
