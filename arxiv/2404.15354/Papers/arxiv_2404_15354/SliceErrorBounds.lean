module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Jian Yang, Shangsong Liang,
   Dongsheng Luo, "Polynomial Selection in Spectral Graph Neural Networks: An Error-Sum of
   Function Slices Approach", arXiv:2404.15354 (v2), https://arxiv.org/abs/2404.15354, DOI:
   https://doi.org/10.1145/3696410.3714760. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2404_15354.LeastSquares

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Polynomial Slice Approximation Bounds and Spectral GNN Layer Error Bounds

This module formalizes the continuous and discrete slice-sum polynomial approximation bounds,
exact orthogonal-slice residual identities, local slice least-squares lower bounds, and one-layer
spectral GNN construction error bounds from Section 3.1 and Appendices A and B of Li, Yang, Liang,
and Luo (`arXiv:2404.15354v2`), proved under standard Lean axioms.

## Main declarations

* `polyApproxErrorCont_le_sq_sum_sqrt`, `polyApproxErrorCont_eq_sum_sub_two_inner`,
  `sum_polyApproxErrorCont_le_iff`, `localSliceApproxErrorCont`, and
  `sum_localSliceApproxErrorCont_le_polyApproxErrorCont`.
* `polyApproxErrorDisc_le_sum`, `polyApproxErrorDisc_le_sq_sum_sqrt`,
  `polyApproxErrorDisc_sq_eq_sum_sq_sub_two_inner`, `sum_polyApproxErrorDisc_le_iff`,
  `localSliceApproxErrorDisc`, and `sum_localSliceApproxErrorDisc_sq_le_sq`.
* `frobenius_norm_orthog_conj`, `gnnConstructionError_le_reg_mul_sq_sum_sqrt`,
  `mul_frobenius_norm_ge_singularValue`, `gnnConstructionError_repaired_bounds`,
  `gnnConstructionError_localSlice_bounds`, and `gnnConstructionError_top_fin_two_nonvacuous`.

## Source correspondence

* Section 3.1, Lemma 3.4 & Appendix A (`TFGNN.tex:426-443`, `appendix.tex:6-62`,
  `lemma:inequality-polynomial-error`, `eq:inequality-polynomial-error`).
* Section 3.1, Theorem 3.5 & Appendix B (`TFGNN.tex:446-462`, `appendix.tex:66-107`,
  `theorem:inequality-gnn-layer-error`, `eq:inequality-gnn-layer-error`).
-/

public section

namespace Papers.arxiv_2404_15354

open MeasureTheory Polynomial Matrix
open scoped Matrix.Norms.Frobenius

/-! ### Continuous Slice Error Upper Bound (Lemma 3.4 Right-Hand Side) -/

/-- Almost-everywhere congruence invariance of `polyApproxErrorCont D` under `spectralMeasure`. -/
theorem polyApproxErrorCont_congr_ae (D : ℕ) {f g : ℝ → ℝ} (hfg : f =ᵐ[spectralMeasure] g) :
    polyApproxErrorCont D f = polyApproxErrorCont D g := by
  rw [polyApproxErrorCont_def, polyApproxErrorCont_def, lsePolyCont_congr_ae D hfg]
  exact integral_congr_ae (by filter_upwards [hfg] with x hx; rw [hx])

private lemma toLp_sum_univ_spectralMeasure {α : Type*} [Fintype α] (f : α → ℝ → ℝ)
    (hf : ∀ a, MemLp (f a) 2 spectralMeasure) :
    (memLp_sum_spectralMeasure Finset.univ f (fun a _ ↦ hf a)).toLp
        (fun x ↦ ∑ a : α, f a x) = ∑ a : α, (hf a).toLp (f a) := by
  classical
  suffices ∀ T : Finset α,
      (memLp_sum_spectralMeasure T f (fun a _ ↦ hf a)).toLp (fun x ↦ ∑ a ∈ T, f a x) =
        ∑ a ∈ T, (hf a).toLp (f a) from this Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact MemLp.toLp_zero _
  | @insert a T haT ih =>
      have hT := memLp_sum_spectralMeasure T f (fun b _ ↦ hf b)
      have hcongr : (memLp_sum_spectralMeasure (insert a T) f (fun b _ ↦ hf b)).toLp
            (fun x ↦ ∑ b ∈ insert a T, f b x) =
          ((hf a).add hT).toLp (f a + fun x ↦ ∑ b ∈ T, f b x) :=
        MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert haT])
      rw [hcongr, MemLp.toLp_add (hf a) hT, ih, Finset.sum_insert haT]

/-- Continuous slice-decomposition upper bound (`eq:inequality-polynomial-error`, RHS):
if `f = ∑_{s ∈ S} f_s` almost everywhere on `[0, 2]` with each `f_s ∈ L²([0, 2])`, then
`polyApproxErrorCont D f ≤ (∑_{s ∈ S} √(polyApproxErrorCont D (f_s s)))²`. -/
theorem polyApproxErrorCont_le_sq_sum_sqrt {ι : Type*} (D : ℕ) (S : Finset ι)
    (f : ℝ → ℝ) (f_s : ι → ℝ → ℝ) (hf_s : ∀ s ∈ S, MemLp (f_s s) 2 spectralMeasure)
    (hf_sum : f =ᵐ[spectralMeasure] fun x ↦ ∑ s ∈ S, f_s s x) :
    polyApproxErrorCont D f ≤ (∑ s ∈ S, Real.sqrt (polyApproxErrorCont D (f_s s))) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ ∑ s ∈ S, f_s s x
  have hg : MemLp g 2 spectralMeasure := memLp_sum_spectralMeasure S f_s hf_s
  rw [polyApproxErrorCont_congr_ae D hf_sum, polyApproxErrorCont_eq_norm_sq D hg]
  have hlse : lsePolyCont D g = ∑ s ∈ S, lsePolyCont D (f_s s) := lsePolyCont_sum D S f_s hf_s
  let hp : ∀ s : {s // s ∈ S},
      MemLp (fun x ↦ (lsePolyCont D (f_s s.1)).eval x) 2 spectralMeasure :=
    fun s ↦ memLp_polynomial_eval_spectralMeasure (lsePolyCont D (f_s s.1))
  have htoLp_p : (memLp_polynomial_eval_spectralMeasure (lsePolyCont D g)).toLp
        (fun x ↦ (lsePolyCont D g).eval x) =
      ∑ s : {s // s ∈ S}, (hp s).toLp (fun x ↦ (lsePolyCont D (f_s s.1)).eval x) :=
    (MemLp.toLp_congr _ (memLp_sum_spectralMeasure Finset.univ _ (fun s _ ↦ hp s))
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [hlse, ← Polynomial.coe_evalRingHom, map_sum, ← Finset.sum_attach S,
          Finset.univ_eq_attach])).trans (toLp_sum_univ_spectralMeasure _ hp)
  have htoLp_g : hg.toLp g = ∑ s : {s // s ∈ S}, (hf_s s.1 s.2).toLp (f_s s.1) :=
    (MemLp.toLp_congr _ (memLp_sum_spectralMeasure Finset.univ (fun s : {s // s ∈ S} ↦ f_s s.1)
      (fun s _ ↦ hf_s s.1 s.2)) (Filter.Eventually.of_forall fun x ↦ by
        simpa [g, Finset.univ_eq_attach] using
          (Finset.sum_attach S (fun s ↦ f_s s x)).symm)).trans
      (toLp_sum_univ_spectralMeasure _ (fun s : {s // s ∈ S} ↦ hf_s s.1 s.2))
  rw [htoLp_p, htoLp_g, ← Finset.sum_sub_distrib]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le Finset.univ _).trans_eq ?_) 2
  rw [← Finset.sum_attach S (fun s ↦ Real.sqrt (polyApproxErrorCont D (f_s s))),
    ← Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [polyApproxErrorCont_eq_norm_sq D (hf_s s.1 s.2), Real.sqrt_sq (norm_nonneg _)]

/-- Specialization of the continuous slice upper bound to disjoint `functionSlice t f` slices
partitioning `[0, 2]`. -/
theorem polyApproxErrorCont_le_sq_sum_sqrt_functionSlice {n : ℕ} (D : ℕ)
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (ht0 : t 0 = 0) (htn : t (Fin.last n) = 2)
    (hn : 0 < n) {f : ℝ → ℝ} (hf : MemLp f 2 spectralMeasure) :
    polyApproxErrorCont D f ≤
      (∑ s : Fin n, Real.sqrt (polyApproxErrorCont D (functionSlice t f s))) ^ 2 :=
  polyApproxErrorCont_le_sq_sum_sqrt D Finset.univ f (functionSlice t f)
    (fun s _ ↦ functionSlice_def t f s ▸
      MemLp.indicator_spectralMeasure (measurableSet_sliceInterval t s) hf)
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ hx ↦
      (sum_functionSlice_eq_of_mem ht hn f (by rwa [ht0, htn])).symm)

/-- Specialization of the continuous slice upper bound to literal closed-interval slices
`closedFunctionSlice t f`, via almost-everywhere equivalence with `functionSlice t f`. -/
theorem polyApproxErrorCont_le_sq_sum_sqrt_closedFunctionSlice {n : ℕ} (D : ℕ)
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (ht0 : t 0 = 0) (htn : t (Fin.last n) = 2)
    (hn : 0 < n) {f : ℝ → ℝ} (hf : MemLp f 2 spectralMeasure) :
    polyApproxErrorCont D f ≤
      (∑ s : Fin n, Real.sqrt (polyApproxErrorCont D (closedFunctionSlice t f s))) ^ 2 := by
  refine (polyApproxErrorCont_le_sq_sum_sqrt_functionSlice D ht ht0 htn hn hf).trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [polyApproxErrorCont_congr_ae D
      (ae_restrict_of_ae (functionSlice_ae_eq_closedFunctionSlice t f s))]

/-! ### Exact Orthogonal-Slice Error Identity & Continuous Lower-Bound Repairs -/

private lemma sum_filter_ne_eq_two_mul_sum_filter_lt {n : ℕ} (g : Fin n → Fin n → ℝ)
    (hsym : ∀ p q : Fin n, g p q = g q p) :
    (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (· ≠ p), g p q) =
      2 * ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·), g p q := by
  have hsplit : ∀ p : Fin n, (∑ q ∈ Finset.univ.filter (· ≠ p), g p q) =
      (∑ q ∈ Finset.univ.filter (p < ·), g p q) + ∑ q ∈ Finset.univ.filter (· < p), g p q := by
    intro p
    have hunion : Finset.univ.filter (· ≠ p) =
        Finset.univ.filter (p < ·) ∪ Finset.univ.filter (· < p) := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]; omega
    rw [hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ hpq hqp ↦ lt_asymm hpq hqp)]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by rw [hsym p q]

private lemma norm_sum_sub_starProjection_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] {n : ℕ}
    (u : Fin n → E) (horth : ∀ p q : Fin n, p ≠ q → inner ℝ (u p) (u q) = 0) :
    ‖(∑ s : Fin n, u s) - K.starProjection (∑ s : Fin n, u s)‖ ^ 2 =
      (∑ s : Fin n, ‖u s - K.starProjection (u s)‖ ^ 2) -
        2 * ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·),
          inner ℝ (K.starProjection (u p)) (K.starProjection (u q)) := by
  let v : Fin n → E := fun s ↦ K.starProjection (u s)
  let r : Fin n → E := fun s ↦ u s - v s
  have hcross : ∀ {p q : Fin n}, p ≠ q → inner ℝ (r p) (r q) = -inner ℝ (v p) (v q) := by
    intro p q hpq
    have h0 : inner ℝ (r p + v p) (r q + v q) = 0 := by
      simpa [r, v, sub_add_cancel] using horth p q hpq
    have hrp_vq : inner ℝ (r p) (v q) = 0 :=
      Submodule.starProjection_inner_eq_zero (u p) (v q) (Submodule.starProjection_apply_mem K _)
    have hvp_rq : inner ℝ (v p) (r q) = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero (u q) (v p)
        (Submodule.starProjection_apply_mem K _)
    rw [inner_add_left, inner_add_right, inner_add_right, hrp_vq, hvp_rq] at h0; linarith
  have hsum : (∑ s : Fin n, u s) - K.starProjection (∑ s : Fin n, u s) = ∑ s : Fin n, r s := by
    rw [map_sum, ← Finset.sum_sub_distrib]
  rw [hsum, ← real_inner_self_eq_norm_sq, sum_inner,
    ← sum_filter_ne_eq_two_mul_sum_filter_lt (fun p q ↦ inner ℝ (v p) (v q))
      (fun p q ↦ real_inner_comm (v q) (v p))]
  have hrow : ∀ p : Fin n, inner ℝ (r p) (∑ q : Fin n, r q) =
      ‖r p‖ ^ 2 - ∑ q ∈ Finset.univ.filter (· ≠ p), inner ℝ (v p) (v q) := by
    intro p
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), real_inner_self_eq_norm_sq]
    have herase : Finset.univ.erase p = Finset.univ.filter (· ≠ p) := by ext q; simp
    rw [herase, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congr_arg _ (Finset.sum_congr rfl fun q hq ↦ hcross (Finset.mem_filter.mp hq).2.symm)
  simp_rw [hrow, Finset.sum_sub_distrib]; rfl

/-- Exact Hilbert-space error identity for pairwise orthogonal slices on `[0, 2]`:
`polyApproxErrorCont D f` equals `∑_s polyApproxErrorCont D (f_s s)` minus twice the upper
off-diagonal sum of `L²([0, 2])` inner products of `lsePolyCont D (f_s s)`. -/
theorem polyApproxErrorCont_eq_sum_sub_two_inner {n : ℕ} (D : ℕ) (f : ℝ → ℝ)
    (f_s : Fin n → ℝ → ℝ) (hf_s : ∀ s : Fin n, MemLp (f_s s) 2 spectralMeasure)
    (horth : ∀ p q : Fin n, p ≠ q → ∫ x in Set.Icc (0 : ℝ) 2, f_s p x * f_s q x = 0)
    (hf_sum : f =ᵐ[spectralMeasure] fun x ↦ ∑ s : Fin n, f_s s x) :
    polyApproxErrorCont D f = (∑ s : Fin n, polyApproxErrorCont D (f_s s)) -
      2 * ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·),
        ∫ x in Set.Icc (0 : ℝ) 2,
          (lsePolyCont D (f_s p)).eval x * (lsePolyCont D (f_s q)).eval x := by
  let g : ℝ → ℝ := fun x ↦ ∑ s : Fin n, f_s s x
  have hg : MemLp g 2 spectralMeasure :=
    memLp_sum_spectralMeasure Finset.univ f_s fun s _ ↦ hf_s s
  let u : Fin n → Lp ℝ 2 spectralMeasure := fun s ↦ (hf_s s).toLp (f_s s)
  have hu_orth : ∀ p q : Fin n, p ≠ q → inner ℝ (u p) (u q) = 0 := fun p q hpq ↦ by
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (horth p q hpq)
    filter_upwards [MemLp.coeFn_toLp (hf_s p), MemLp.coeFn_toLp (hf_s q)] with x hxp hxq
    change inner ℝ (u p x) (u q x) = f_s p x * f_s q x
    rw [hxp, hxq, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [polyApproxErrorCont_congr_ae D hf_sum, polyApproxErrorCont_eq_norm_sq D hg,
    toLp_lsePolyCont_eq_starProjection D hg, norm_sub_rev,
    toLp_sum_univ_spectralMeasure f_s hf_s,
    norm_sum_sub_starProjection_sq_eq (polyL2Subspace D) u hu_orth]
  congr 1
  · exact Finset.sum_congr rfl fun s _ ↦ by
      rw [polyApproxErrorCont_eq_norm_sq D (hf_s s),
        toLp_lsePolyCont_eq_starProjection D (hf_s s), norm_sub_rev]
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← toLp_lsePolyCont_eq_starProjection D (hf_s p),
      ← toLp_lsePolyCont_eq_starProjection D (hf_s q), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_polynomial_eval_spectralMeasure _),
      MemLp.coeFn_toLp (memLp_polynomial_eval_spectralMeasure _)] with x hxp hxq
    rw [hxp, hxq, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Specialization of `polyApproxErrorCont_eq_sum_sub_two_inner` to `functionSlice t f`. -/
theorem polyApproxErrorCont_functionSlice_eq_sum_sub_two_inner {n : ℕ} (D : ℕ)
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (ht0 : t 0 = 0) (htn : t (Fin.last n) = 2)
    (hn : 0 < n) {f : ℝ → ℝ} (hf : MemLp f 2 spectralMeasure) :
    polyApproxErrorCont D f = (∑ s : Fin n, polyApproxErrorCont D (functionSlice t f s)) -
      2 * ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·),
        ∫ x in Set.Icc (0 : ℝ) 2,
          (lsePolyCont D (functionSlice t f p)).eval x *
            (lsePolyCont D (functionSlice t f q)).eval x :=
  polyApproxErrorCont_eq_sum_sub_two_inner D f (functionSlice t f)
    (fun s ↦ functionSlice_def t f s ▸
      MemLp.indicator_spectralMeasure (measurableSet_sliceInterval t s) hf)
    (fun _ _ hpq ↦ by simp [functionSlice_mul_eq_zero_of_ne ht f hpq])
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ hx ↦
      (sum_functionSlice_eq_of_mem ht hn f (by rwa [ht0, htn])).symm)

/-- Exact necessary and sufficient condition for the continuous slice-sum lower bound
`∑_s polyApproxErrorCont D (f_s s) ≤ polyApproxErrorCont D f` on pairwise orthogonal slices. -/
theorem sum_polyApproxErrorCont_le_iff {n : ℕ} (D : ℕ) (f : ℝ → ℝ) (f_s : Fin n → ℝ → ℝ)
    (hf_s : ∀ s : Fin n, MemLp (f_s s) 2 spectralMeasure)
    (horth : ∀ p q : Fin n, p ≠ q → ∫ x in Set.Icc (0 : ℝ) 2, f_s p x * f_s q x = 0)
    (hf_sum : f =ᵐ[spectralMeasure] fun x ↦ ∑ s : Fin n, f_s s x) :
    (∑ s : Fin n, polyApproxErrorCont D (f_s s)) ≤ polyApproxErrorCont D f ↔
      (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·),
        ∫ x in Set.Icc (0 : ℝ) 2,
          (lsePolyCont D (f_s p)).eval x * (lsePolyCont D (f_s q)).eval x) ≤ 0 := by
  rw [polyApproxErrorCont_eq_sum_sub_two_inner D f f_s hf_s horth hf_sum]
  constructor <;> intro h <;> linarith

/-- Local continuous slice least-squares approximation error on a subset `S ⊆ ℝ`:
`inf_{P ∈ Polynomial.degreeLE ℝ D} ∫_{x ∈ S} |P(x) - f(x)|² dx`. -/
noncomputable def localSliceApproxErrorCont (D : ℕ) (S : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  ⨅ P : Polynomial.degreeLE ℝ D, ∫ x in S, |P.1.eval x - f x| ^ 2

/-- Definitional unfolding of `localSliceApproxErrorCont`. -/
theorem localSliceApproxErrorCont_def (D : ℕ) (S : Set ℝ) (f : ℝ → ℝ) :
    localSliceApproxErrorCont D S f =
      ⨅ P : Polynomial.degreeLE ℝ D, ∫ x in S, |P.1.eval x - f x| ^ 2 := by rfl

/-- Nonnegativity of `localSliceApproxErrorCont D S f`. -/
theorem localSliceApproxErrorCont_nonneg (D : ℕ) (S : Set ℝ) (f : ℝ → ℝ) :
    0 ≤ localSliceApproxErrorCont D S f :=
  Real.iInf_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Every degree-`≤ D` polynomial upper-bounds `localSliceApproxErrorCont D S f`. -/
theorem localSliceApproxErrorCont_le_of_mem_degreeLE (D : ℕ) (S : Set ℝ) (f : ℝ → ℝ)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ D) :
    localSliceApproxErrorCont D S f ≤ ∫ x in S, |P.eval x - f x| ^ 2 := by
  rw [localSliceApproxErrorCont_def]
  exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
    (⟨P, hP⟩ : Polynomial.degreeLE ℝ D)

/-- On `[0, 2]`, `localSliceApproxErrorCont` coincides with `polyApproxErrorCont`. -/
theorem localSliceApproxErrorCont_Icc_eq (D : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 spectralMeasure) :
    localSliceApproxErrorCont D (Set.Icc (0 : ℝ) 2) f = polyApproxErrorCont D f :=
  le_antisymm
    (by rw [polyApproxErrorCont_def]
        exact localSliceApproxErrorCont_le_of_mem_degreeLE D _ f (lsePolyCont_mem_degreeLE D f))
    (le_ciInf fun P ↦ polyApproxErrorCont_le_of_mem_degreeLE D hf P.2)

/-- Unconditional continuous local-slice lower bound: for pairwise-disjoint measurable subsets
`S s ⊆ [0, 2]`, the sum of local slice LSE errors never exceeds `polyApproxErrorCont D f`. -/
theorem sum_localSliceApproxErrorCont_le_polyApproxErrorCont {n : ℕ} (D : ℕ)
    {S : Fin n → Set ℝ} (hmeas : ∀ s : Fin n, MeasurableSet (S s))
    (hdisj : Pairwise (fun p q : Fin n ↦ Disjoint (S p) (S q)))
    (hsub : ∀ s : Fin n, S s ⊆ Set.Icc (0 : ℝ) 2) {f : ℝ → ℝ} (hf : MemLp f 2 spectralMeasure) :
    (∑ s : Fin n, localSliceApproxErrorCont D (S s) f) ≤ polyApproxErrorCont D f := by
  let g : ℝ → ℝ := fun x ↦ |(lsePolyCont D f).eval x - f x| ^ 2
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 2) volume :=
    ((memLp_polynomial_eval_spectralMeasure (lsePolyCont D f)).sub hf).integrable_sq.congr
      (Filter.Eventually.of_forall fun _ ↦ (sq_abs _).symm)
  calc
    (∑ s : Fin n, localSliceApproxErrorCont D (S s) f)
      ≤ ∑ s : Fin n, ∫ x in S s, g x := Finset.sum_le_sum fun s _ ↦
          localSliceApproxErrorCont_le_of_mem_degreeLE D (S s) f (lsePolyCont_mem_degreeLE D f)
    _ = ∫ x in ⋃ s : Fin n, S s, g x := (MeasureTheory.integral_iUnion_fintype hmeas hdisj
          fun s ↦ hg_int.mono_set (hsub s)).symm
    _ ≤ ∫ x in Set.Icc (0 : ℝ) 2, g x := MeasureTheory.setIntegral_mono_set hg_int
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hx ↦ Set.iUnion_subset hsub hx)
    _ = polyApproxErrorCont D f := (polyApproxErrorCont_def D f).symm

/-- Specialization of `sum_localSliceApproxErrorCont_le_polyApproxErrorCont` to `sliceInterval t`
on monotone breakpoints spanning `[0, 2]`. -/
theorem sum_localSliceApproxErrorCont_sliceInterval_le {n : ℕ} (D : ℕ)
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (ht0 : t 0 = 0) (htn : t (Fin.last n) = 2)
    {f : ℝ → ℝ} (hf : MemLp f 2 spectralMeasure) :
    (∑ s : Fin n, localSliceApproxErrorCont D (sliceInterval t s) f) ≤
      polyApproxErrorCont D f := by
  refine sum_localSliceApproxErrorCont_le_polyApproxErrorCont D (measurableSet_sliceInterval t)
    (pairwise_disjoint_sliceInterval ht) ?_ hf
  intro s x hx
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ s)
  rw [← ht0, ← htn, ← iUnion_sliceInterval_eq_Icc ht hn]; exact Set.mem_iUnion.mpr ⟨s, hx⟩

/-! ### Discrete Slice Error Bounds & Orthogonal-Slice Identities -/

/-- For nonnegative real terms, `∑_{s ∈ S} a s ≤ (∑_{s ∈ S} √(a s))²`. -/
theorem sum_le_sq_sum_sqrt {ι : Type*} (S : Finset ι) {a : ι → ℝ} (ha : ∀ s ∈ S, 0 ≤ a s) :
    ∑ s ∈ S, a s ≤ (∑ s ∈ S, Real.sqrt (a s)) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i S)
      have haS : ∀ s ∈ S, 0 ≤ a s := fun s hs ↦ ha s (Finset.mem_insert_of_mem hs)
      have hprod : 0 ≤ 2 * Real.sqrt (a i) * ∑ s ∈ S, Real.sqrt (a s) :=
        mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      calc
        a i + ∑ s ∈ S, a s ≤ Real.sqrt (a i) ^ 2 + (∑ s ∈ S, Real.sqrt (a s)) ^ 2 := by
              rw [Real.sq_sqrt hai]; linarith [ih haS]
        _ ≤ (Real.sqrt (a i) + ∑ s ∈ S, Real.sqrt (a s)) ^ 2 := by nlinarith

/-- Discrete triangle-inequality upper bound: if `f(lam i) = ∑_s f_s(lam i)` on the spectrum,
then `polyApproxErrorDisc D lam f ≤ ∑_s polyApproxErrorDisc D lam (f_s s)`. -/
theorem polyApproxErrorDisc_le_sum {n k : ℕ} (D : ℕ) (lam : Fin k → ℝ) (f : ℝ → ℝ)
    (f_s : Fin n → ℝ → ℝ) (hf_sum : ∀ i : Fin k, f (lam i) = ∑ s : Fin n, f_s s (lam i)) :
    polyApproxErrorDisc D lam f ≤ ∑ s : Fin n, polyApproxErrorDisc D lam (f_s s) := by
  have hlse : lsePolyDisc D lam f = ∑ s : Fin n, lsePolyDisc D lam (f_s s) :=
    (lsePolyDisc_congr_on_spectrum D lam hf_sum).trans (lsePolyDisc_sum D lam Finset.univ f_s)
  have hdiag : Matrix.diagonal (fun i ↦ (lsePolyDisc D lam f).eval (lam i) - f (lam i)) =
      ∑ s : Fin n, Matrix.diagonal
        (fun i ↦ (lsePolyDisc D lam (f_s s)).eval (lam i) - f_s s (lam i)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, hlse, hf_sum i,
        ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_sub_distrib]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.sum_apply]
  rw [polyApproxErrorDisc_def, hdiag]
  exact (norm_sum_le Finset.univ _).trans_eq
    (Finset.sum_congr rfl fun s _ ↦ (polyApproxErrorDisc_def D lam (f_s s)).symm)

/-- Discrete slice error upper bound in squared-root-sum form
`polyApproxErrorDisc D lam f ≤ (∑_s √(polyApproxErrorDisc D lam (f_s s)))²`. -/
theorem polyApproxErrorDisc_le_sq_sum_sqrt {n k : ℕ} (D : ℕ) (lam : Fin k → ℝ) (f : ℝ → ℝ)
    (f_s : Fin n → ℝ → ℝ) (hf_sum : ∀ i : Fin k, f (lam i) = ∑ s : Fin n, f_s s (lam i)) :
    polyApproxErrorDisc D lam f ≤
      (∑ s : Fin n, Real.sqrt (polyApproxErrorDisc D lam (f_s s))) ^ 2 :=
  (polyApproxErrorDisc_le_sum D lam f f_s hf_sum).trans
    (sum_le_sq_sum_sqrt Finset.univ fun s _ ↦ polyApproxErrorDisc_nonneg D lam (f_s s))

/-- Exact discrete squared-error identity for slices orthogonal on `lam`:
`polyApproxErrorDisc D lam f ^ 2` equals `∑_s polyApproxErrorDisc D lam (f_s s) ^ 2` minus twice
the upper off-diagonal inner-product sum of discrete polynomial projections. -/
theorem polyApproxErrorDisc_sq_eq_sum_sq_sub_two_inner {n k : ℕ} (D : ℕ) (lam : Fin k → ℝ)
    (f : ℝ → ℝ) (f_s : Fin n → ℝ → ℝ)
    (horth : ∀ p q : Fin n, p ≠ q → ∑ i : Fin k, f_s p (lam i) * f_s q (lam i) = 0)
    (hf_sum : ∀ i : Fin k, f (lam i) = ∑ s : Fin n, f_s s (lam i)) :
    polyApproxErrorDisc D lam f ^ 2 = (∑ s : Fin n, polyApproxErrorDisc D lam (f_s s) ^ 2) -
      2 * ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·),
        ∑ i : Fin k, (lsePolyDisc D lam (f_s p)).eval (lam i) *
          (lsePolyDisc D lam (f_s q)).eval (lam i) := by
  let u : Fin n → EuclideanSpace ℝ (Fin k) := fun s ↦ WithLp.toLp 2 (f_s s ∘ lam)
  have hu_orth : ∀ p q : Fin n, p ≠ q → inner ℝ (u p) (u q) = 0 := fun p q hpq ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa [u, dotProduct, mul_comm] using horth p q hpq
  have hu_sum : WithLp.toLp 2 (f ∘ lam) = ∑ s : Fin n, u s := by ext i; simp [u, hf_sum i]
  have hnorm_eq : ∀ g : ℝ → ℝ, polyApproxErrorDisc D lam g ^ 2 =
      ‖WithLp.toLp 2 (g ∘ lam) -
        (polyEvalSubspace D lam).starProjection (WithLp.toLp 2 (g ∘ lam))‖ ^ 2 := fun g ↦ by
    rw [polyApproxErrorDisc_eq_euclidean_norm]
    have hsub : WithLp.toLp 2 (fun i ↦ (lsePolyDisc D lam g).eval (lam i) - g (lam i)) =
        (polyEvalSubspace D lam).starProjection (WithLp.toLp 2 (g ∘ lam)) -
          WithLp.toLp 2 (g ∘ lam) := by rw [← eval_lsePolyDisc_eq_starProjection]; rfl
    rw [hsub, norm_sub_rev]
  rw [hnorm_eq f, hu_sum, norm_sum_sub_starProjection_sq_eq (polyEvalSubspace D lam) u hu_orth]
  congr 1
  · exact Finset.sum_congr rfl fun s _ ↦ (hnorm_eq (f_s s)).symm
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← eval_lsePolyDisc_eq_starProjection, ← eval_lsePolyDisc_eq_starProjection,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; simp [dotProduct, mul_comm]

/-- Necessary and sufficient condition for the squared discrete slice-error lower bound
`∑_s polyApproxErrorDisc D lam (f_s s) ^ 2 ≤ polyApproxErrorDisc D lam f ^ 2`. -/
theorem sum_polyApproxErrorDisc_sq_le_sq_iff {n k : ℕ} (D : ℕ) (lam : Fin k → ℝ)
    (f : ℝ → ℝ) (f_s : Fin n → ℝ → ℝ)
    (horth : ∀ p q : Fin n, p ≠ q → ∑ i : Fin k, f_s p (lam i) * f_s q (lam i) = 0)
    (hf_sum : ∀ i : Fin k, f (lam i) = ∑ s : Fin n, f_s s (lam i)) :
    (∑ s : Fin n, polyApproxErrorDisc D lam (f_s s) ^ 2) ≤ polyApproxErrorDisc D lam f ^ 2 ↔
      (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·),
        ∑ i : Fin k, (lsePolyDisc D lam (f_s p)).eval (lam i) *
          (lsePolyDisc D lam (f_s q)).eval (lam i)) ≤ 0 := by
  rw [polyApproxErrorDisc_sq_eq_sum_sq_sub_two_inner D lam f f_s horth hf_sum]
  constructor <;> intro h <;> linarith

private lemma sq_sum_eq_sum_sq_add_two_mul {n : ℕ} (a : Fin n → ℝ) :
    (∑ s : Fin n, a s) ^ 2 = (∑ s : Fin n, a s ^ 2) +
      2 * ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·), a p * a q := by
  rw [sq, Finset.sum_mul]
  have hrow : ∀ p : Fin n, a p * (∑ q : Fin n, a q) =
      a p ^ 2 + ∑ q ∈ Finset.univ.filter (· ≠ p), a p * a q := fun p ↦ by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), sq]
    have herase : Finset.univ.erase p = Finset.univ.filter (· ≠ p) := by ext q; simp
    rw [herase]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib,
    sum_filter_ne_eq_two_mul_sum_filter_lt (fun p q ↦ a p * a q) (fun _ _ ↦ mul_comm _ _)]

/-- Necessary and sufficient condition for the unsquared discrete slice-sum lower bound
`∑_s polyApproxErrorDisc D lam (f_s s) ≤ polyApproxErrorDisc D lam f` on orthogonal slices. -/
theorem sum_polyApproxErrorDisc_le_iff {n k : ℕ} (D : ℕ) (lam : Fin k → ℝ)
    (f : ℝ → ℝ) (f_s : Fin n → ℝ → ℝ)
    (horth : ∀ p q : Fin n, p ≠ q → ∑ i : Fin k, f_s p (lam i) * f_s q (lam i) = 0)
    (hf_sum : ∀ i : Fin k, f (lam i) = ∑ s : Fin n, f_s s (lam i)) :
    (∑ s : Fin n, polyApproxErrorDisc D lam (f_s s)) ≤ polyApproxErrorDisc D lam f ↔
      (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (p < ·),
        (polyApproxErrorDisc D lam (f_s p) * polyApproxErrorDisc D lam (f_s q) +
          ∑ i : Fin k, (lsePolyDisc D lam (f_s p)).eval (lam i) *
            (lsePolyDisc D lam (f_s q)).eval (lam i))) ≤ 0 := by
  rw [← sq_le_sq₀ (Finset.sum_nonneg fun s _ ↦ polyApproxErrorDisc_nonneg D lam (f_s s))
      (polyApproxErrorDisc_nonneg D lam f), sq_sum_eq_sum_sq_add_two_mul,
    polyApproxErrorDisc_sq_eq_sum_sq_sub_two_inner D lam f f_s horth hf_sum]
  simp_rw [Finset.sum_add_distrib]; constructor <;> intro h <;> linarith

/-- Local discrete slice least-squares approximation error on eigenvalues `lam i ∈ S`:
`inf_{P ∈ Polynomial.degreeLE ℝ D} √(∑_{lam i ∈ S} |P(lam i) - f(lam i)|²)`. -/
noncomputable def localSliceApproxErrorDisc {k : ℕ} (D : ℕ) (lam : Fin k → ℝ)
    (S : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  ⨅ P : Polynomial.degreeLE ℝ D,
    Real.sqrt (∑ i : Fin k, S.indicator (fun x ↦ |P.1.eval x - f x| ^ 2) (lam i))

/-- Definitional unfolding of `localSliceApproxErrorDisc`. -/
theorem localSliceApproxErrorDisc_def {k : ℕ} (D : ℕ) (lam : Fin k → ℝ)
    (S : Set ℝ) (f : ℝ → ℝ) :
    localSliceApproxErrorDisc D lam S f =
      ⨅ P : Polynomial.degreeLE ℝ D,
        Real.sqrt (∑ i : Fin k, S.indicator (fun x ↦ |P.1.eval x - f x| ^ 2) (lam i)) := by rfl

/-- Nonnegativity of `localSliceApproxErrorDisc D lam S f`. -/
theorem localSliceApproxErrorDisc_nonneg {k : ℕ} (D : ℕ) (lam : Fin k → ℝ)
    (S : Set ℝ) (f : ℝ → ℝ) : 0 ≤ localSliceApproxErrorDisc D lam S f :=
  Real.iInf_nonneg fun _ ↦ Real.sqrt_nonneg _

/-- Every degree-`≤ D` polynomial upper-bounds `localSliceApproxErrorDisc D lam S f`. -/
theorem localSliceApproxErrorDisc_le_of_mem_degreeLE {k : ℕ} (D : ℕ) (lam : Fin k → ℝ)
    (S : Set ℝ) (f : ℝ → ℝ) {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ D) :
    localSliceApproxErrorDisc D lam S f ≤
      Real.sqrt (∑ i : Fin k, S.indicator (fun x ↦ |P.eval x - f x| ^ 2) (lam i)) := by
  rw [localSliceApproxErrorDisc_def]
  exact ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.sqrt_nonneg _⟩
    (⟨P, hP⟩ : Polynomial.degreeLE ℝ D)

/-- Unconditional discrete local-slice lower bound: for any pairwise-disjoint sets `S s`,
`∑_s localSliceApproxErrorDisc D lam (S s) f ^ 2 ≤ polyApproxErrorDisc D lam f ^ 2`. -/
theorem sum_localSliceApproxErrorDisc_sq_le_sq {n k : ℕ} (D : ℕ) (lam : Fin k → ℝ)
    {S : Fin n → Set ℝ} (hdisj : Pairwise (fun p q : Fin n ↦ Disjoint (S p) (S q))) (f : ℝ → ℝ) :
    (∑ s : Fin n, localSliceApproxErrorDisc D lam (S s) f ^ 2) ≤
      polyApproxErrorDisc D lam f ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ |(lsePolyDisc D lam f).eval x - f x| ^ 2
  have hterm : ∀ s : Fin n, localSliceApproxErrorDisc D lam (S s) f ^ 2 ≤
      ∑ i : Fin k, (S s).indicator g (lam i) := fun s ↦
    (pow_le_pow_left₀ (localSliceApproxErrorDisc_nonneg D lam (S s) f)
      (localSliceApproxErrorDisc_le_of_mem_degreeLE D lam (S s) f
        (lsePolyDisc_mem_degreeLE D lam f)) 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _))
  calc
    (∑ s : Fin n, localSliceApproxErrorDisc D lam (S s) f ^ 2)
      ≤ ∑ s : Fin n, ∑ i : Fin k, (S s).indicator g (lam i) := Finset.sum_le_sum fun s _ ↦ hterm s
    _ = ∑ i : Fin k, ∑ s : Fin n, (S s).indicator g (lam i) := Finset.sum_comm
    _ ≤ ∑ i : Fin k, g (lam i) := Finset.sum_le_sum fun i _ ↦ by
          by_cases hex : ∃ s : Fin n, lam i ∈ S s
          · obtain ⟨s₀, hs₀⟩ := hex
            rw [Finset.sum_eq_single s₀ (fun s _ hss₀ ↦ Set.indicator_of_notMem
              (Set.disjoint_left.mp (hdisj hss₀.symm) hs₀) g)
              (fun hmem ↦ (hmem (Finset.mem_univ s₀)).elim)]
            exact le_of_eq (Set.indicator_of_mem hs₀ g)
          · push Not at hex
            simp only [Set.indicator_of_notMem (hex _) g, Finset.sum_const_zero]
            exact sq_nonneg _
    _ = polyApproxErrorDisc D lam f ^ 2 := by
          rw [polyApproxErrorDisc_eq_euclidean_norm, EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [g, Real.norm_eq_abs]

/-! ### Spectral GNN Layer Construction Error Bounds (Theorem 3.5) -/

/-- Orthogonal conjugation preserves the Frobenius norm: `‖U * M * Uᵀ‖_F = ‖M‖_F`. -/
theorem frobenius_norm_orthog_conj {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖U * M * Uᵀ‖ = ‖M‖ := by
  have hUU : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  have hUcol : U.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr (mul_eq_one_comm.mp hUU)
  rw [hUcol.frobenius_norm_mul_transpose_right, hUcol.frobenius_norm_mul_left_eq]

/-- Orthogonal conjugation of the diagonal discrete LSE residual matrix has Frobenius norm equal
to `polyApproxErrorDisc D lam f`. -/
theorem frobenius_norm_orthog_conj_lsePolyDisc {n : ℕ} (D : ℕ) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (f : ℝ → ℝ) :
    ‖U * Matrix.diagonal (fun i ↦ (lsePolyDisc D lam f).eval (lam i) - f (lam i)) * Uᵀ‖ =
      polyApproxErrorDisc D lam f := by
  rw [frobenius_norm_orthog_conj hU, polyApproxErrorDisc_def]

/-- Submultiplicative Frobenius upper bound on GNN construction error under `L₂` weight
regularization `‖W‖_F ≤ r`: `gnnConstructionError ≤ r * ‖X‖_F * polyApproxErrorDisc`. -/
theorem gnnConstructionError_le_reg_mul_polyApproxErrorDisc {n m c : ℕ} (D : ℕ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ) {r : ℝ} (hW : ‖W‖ ≤ r)
    (f : ℝ → ℝ) : gnnConstructionError D U lam X W f ≤ r * ‖X‖ * polyApproxErrorDisc D lam f := by
  let E := U * Matrix.diagonal (fun i ↦ (lsePolyDisc D lam f).eval (lam i) - f (lam i)) * Uᵀ
  rw [gnnConstructionError_def]
  calc
    ‖E * X * W‖ ≤ ‖E * X‖ * ‖W‖ := Matrix.frobenius_norm_mul (E * X) W
    _ ≤ ‖E‖ * ‖X‖ * ‖W‖ := mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul E X)
          (norm_nonneg W)
    _ ≤ ‖E‖ * ‖X‖ * r := mul_le_mul_of_nonneg_left hW (mul_nonneg (norm_nonneg E) (norm_nonneg X))
    _ = r * ‖X‖ * polyApproxErrorDisc D lam f := by
          rw [frobenius_norm_orthog_conj_lsePolyDisc D hU lam f]; ring

/-- Slice-sum Frobenius upper bound on spectral GNN layer construction error:
`gnnConstructionError ≤ r * ‖X‖_F * ∑_s polyApproxErrorDisc D lam (f_s s)`. -/
theorem gnnConstructionError_le_reg_mul_sum {n m c k : ℕ} (D : ℕ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ) {r : ℝ} (hW : ‖W‖ ≤ r)
    (f : ℝ → ℝ) (f_s : Fin k → ℝ → ℝ)
    (hf_sum : ∀ i : Fin n, f (lam i) = ∑ s : Fin k, f_s s (lam i)) :
    gnnConstructionError D U lam X W f ≤
      r * ‖X‖ * ∑ s : Fin k, polyApproxErrorDisc D lam (f_s s) :=
  (gnnConstructionError_le_reg_mul_polyApproxErrorDisc D hU lam X W hW f).trans <|
    mul_le_mul_of_nonneg_left (polyApproxErrorDisc_le_sum D lam f f_s hf_sum)
      (mul_nonneg ((norm_nonneg W).trans hW) (norm_nonneg X))

/-- Displayed spectral GNN layer construction error upper bound (`eq:inequality-gnn-layer-error`,
RHS): `gnnConstructionError ≤ r * ‖X‖_F * (∑_s √(polyApproxErrorDisc D lam (f_s s)))²`. -/
theorem gnnConstructionError_le_reg_mul_sq_sum_sqrt {n m c k : ℕ} (D : ℕ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ) {r : ℝ} (hW : ‖W‖ ≤ r)
    (f : ℝ → ℝ) (f_s : Fin k → ℝ → ℝ)
    (hf_sum : ∀ i : Fin n, f (lam i) = ∑ s : Fin k, f_s s (lam i)) :
    gnnConstructionError D U lam X W f ≤
      r * ‖X‖ * (∑ s : Fin k, Real.sqrt (polyApproxErrorDisc D lam (f_s s))) ^ 2 :=
  (gnnConstructionError_le_reg_mul_sum D hU lam X W hW f f_s hf_sum).trans <|
    mul_le_mul_of_nonneg_left
      (sum_le_sq_sum_sqrt Finset.univ fun s _ ↦ polyApproxErrorDisc_nonneg D lam (f_s s))
      (mul_nonneg ((norm_nonneg W).trans hW) (norm_nonneg X))

/-- Specialization of the spectral GNN construction error upper bound to the normalized Laplacian
eigenbasis of any finite graph `G : SimpleGraph (Fin n)` and `functionSlice t f`. -/
theorem gnnConstructionError_graph_functionSlice_le {n m c k : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) {t : Fin (k + 1) → ℝ}
    (ht : Monotone t) (ht0 : t 0 = 0) (htk : t (Fin.last k) = 2) (hk : 0 < k)
    (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ) {r : ℝ} (hW : ‖W‖ ≤ r)
    (f : ℝ → ℝ) :
    gnnConstructionError D (normLapEigenvectors G) (normLapEigenvaluesAsc G) X W f ≤
      r * ‖X‖ * (∑ s : Fin k,
        Real.sqrt (polyApproxErrorDisc D (normLapEigenvaluesAsc G) (functionSlice t f s))) ^ 2 :=
  gnnConstructionError_le_reg_mul_sq_sum_sqrt D (normLapEigenvectors_mem_orthogonalGroup G)
    (normLapEigenvaluesAsc G) X W hW f (functionSlice t f) fun i ↦
      (sum_functionSlice_eq_of_mem ht hk f
        (by rw [ht0, htk]; exact ⟨normLapEigenvaluesAsc_nonneg G i,
          normLapEigenvaluesAsc_le_two G i⟩)).symm

private lemma frobenius_norm_sq_eq_sum_sq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin q, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hpos : (0 : ℝ) ≤ ∑ i : Fin p, ∑ j : Fin q, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos]; norm_num

/-- Singular-value Frobenius lower bound for right matrix multiplication: for `0 < q`,
`B.singularValue (q - 1) * ‖M‖_F ≤ ‖M * B‖_F`. -/
theorem mul_frobenius_norm_ge_singularValue {p q c : ℕ} (hq : 0 < q)
    (M : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin c) ℝ) :
    B.singularValue (q - 1) * ‖M‖ ≤ ‖M * B‖ := by
  refine (sq_le_sq₀ (mul_nonneg (B.singularValue_nonneg (q - 1)) (norm_nonneg M))
    (norm_nonneg (M * B))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq M, frobenius_norm_sq_eq_sum_sq (M * B), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let v : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (M i)
  have hv_norm : ‖v‖ ^ 2 = ∑ k : Fin q, (M i k) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [v]
  have hBv_norm : ‖Bᵀ.toEuclideanLin v‖ ^ 2 = ∑ j : Fin c, ((M * B) i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Real.norm_eq_abs, mul_comm]
  rw [← hv_norm, ← hBv_norm, ← mul_pow, ← Matrix.singularValue_transpose B (q - 1)]
  exact pow_le_pow_left₀ (mul_nonneg (Bᵀ.singularValue_nonneg (q - 1)) (norm_nonneg v))
    (Matrix.singularValue_min_mul_norm_le_norm_apply hq Bᵀ v) 2

/-- Singular-value lower bound on spectral GNN layer construction error: for `0 < n`, `0 < m`,
and orthogonal `U`, `X.singularValue (n - 1) * W.singularValue (m - 1) *
polyApproxErrorDisc D lam f ≤ gnnConstructionError D U lam X W f`. -/
theorem gnnConstructionError_ge_singularValues_mul_polyApproxErrorDisc {n m c : ℕ}
    (hn : 0 < n) (hm : 0 < m) (D : ℕ) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin m) (Fin c) ℝ) (f : ℝ → ℝ) :
    X.singularValue (n - 1) * W.singularValue (m - 1) * polyApproxErrorDisc D lam f ≤
      gnnConstructionError D U lam X W f := by
  let E := U * Matrix.diagonal (fun i ↦ (lsePolyDisc D lam f).eval (lam i) - f (lam i)) * Uᵀ
  rw [gnnConstructionError_def]
  calc
    X.singularValue (n - 1) * W.singularValue (m - 1) * polyApproxErrorDisc D lam f
      = W.singularValue (m - 1) * (X.singularValue (n - 1) * ‖E‖) := by
          rw [frobenius_norm_orthog_conj_lsePolyDisc D hU lam f]; ring
    _ ≤ W.singularValue (m - 1) * ‖E * X‖ := mul_le_mul_of_nonneg_left
          (mul_frobenius_norm_ge_singularValue hn E X) (W.singularValue_nonneg (m - 1))
    _ ≤ ‖E * X * W‖ := mul_frobenius_norm_ge_singularValue hm (E * X) W

/-- Repaired two-sided spectral GNN construction error inequality combining the singular-value
lower bound (under the sharp cross-term slice condition) with the `L₂`-regularized upper bound. -/
theorem gnnConstructionError_repaired_bounds {n m c k : ℕ} (hn : 0 < n) (hm : 0 < m) (D : ℕ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ) {r : ℝ} (hW : ‖W‖ ≤ r)
    (f : ℝ → ℝ) (f_s : Fin k → ℝ → ℝ)
    (horth : ∀ p q : Fin k, p ≠ q → ∑ i : Fin n, f_s p (lam i) * f_s q (lam i) = 0)
    (hf_sum : ∀ i : Fin n, f (lam i) = ∑ s : Fin k, f_s s (lam i))
    (hcross : (∑ p : Fin k, ∑ q ∈ Finset.univ.filter (p < ·),
        (polyApproxErrorDisc D lam (f_s p) * polyApproxErrorDisc D lam (f_s q) +
          ∑ i : Fin n, (lsePolyDisc D lam (f_s p)).eval (lam i) *
            (lsePolyDisc D lam (f_s q)).eval (lam i))) ≤ 0) :
    X.singularValue (n - 1) * W.singularValue (m - 1) *
        (∑ s : Fin k, polyApproxErrorDisc D lam (f_s s)) ≤
      gnnConstructionError D U lam X W f ∧
    gnnConstructionError D U lam X W f ≤
      r * ‖X‖ * (∑ s : Fin k, Real.sqrt (polyApproxErrorDisc D lam (f_s s))) ^ 2 :=
  ⟨(mul_le_mul_of_nonneg_left
      ((sum_polyApproxErrorDisc_le_iff D lam f f_s horth hf_sum).mpr hcross)
      (mul_nonneg (X.singularValue_nonneg (n - 1)) (W.singularValue_nonneg (m - 1)))).trans
    (gnnConstructionError_ge_singularValues_mul_polyApproxErrorDisc hn hm D hU lam X W f),
   gnnConstructionError_le_reg_mul_sq_sum_sqrt D hU lam X W hW f f_s hf_sum⟩

/-- Unconditional two-sided spectral GNN construction error bounds pairing the local discrete
slice `ℓ²` lower bound with the `L₂`-regularized global slice upper bound. -/
theorem gnnConstructionError_localSlice_bounds {n m c k : ℕ} (hn : 0 < n) (hm : 0 < m) (D : ℕ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ) {r : ℝ} (hW : ‖W‖ ≤ r)
    {S : Fin k → Set ℝ} (hdisj : Pairwise (fun p q : Fin k ↦ Disjoint (S p) (S q)))
    (f : ℝ → ℝ) (f_s : Fin k → ℝ → ℝ)
    (hf_sum : ∀ i : Fin n, f (lam i) = ∑ s : Fin k, f_s s (lam i)) :
    X.singularValue (n - 1) * W.singularValue (m - 1) *
        Real.sqrt (∑ s : Fin k, localSliceApproxErrorDisc D lam (S s) f ^ 2) ≤
      gnnConstructionError D U lam X W f ∧
    gnnConstructionError D U lam X W f ≤
      r * ‖X‖ * (∑ s : Fin k, Real.sqrt (polyApproxErrorDisc D lam (f_s s))) ^ 2 := by
  refine ⟨?_, gnnConstructionError_le_reg_mul_sq_sum_sqrt D hU lam X W hW f f_s hf_sum⟩
  have hloc_le : Real.sqrt (∑ s : Fin k, localSliceApproxErrorDisc D lam (S s) f ^ 2) ≤
      polyApproxErrorDisc D lam f := by
    rw [← Real.sqrt_sq (polyApproxErrorDisc_nonneg D lam f)]
    exact Real.sqrt_le_sqrt (sum_localSliceApproxErrorDisc_sq_le_sq D lam hdisj f)
  exact (mul_le_mul_of_nonneg_left hloc_le
      (mul_nonneg (X.singularValue_nonneg (n - 1)) (W.singularValue_nonneg (m - 1)))).trans
    (gnnConstructionError_ge_singularValues_mul_polyApproxErrorDisc hn hm D hU lam X W f)

/-! ### Concrete Non-Vacuity Witness on `⊤ : SimpleGraph (Fin 2)` -/

private lemma singularValue_one_matrix {n k : ℕ} (hk : k < n) :
    (1 : Matrix (Fin n) (Fin n) ℝ).singularValue k = 1 := by
  let L := (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨k, by simpa [finrank_euclideanSpace] using hk⟩
  rw [Matrix.singularValue_def]
  change L.singularValues idx = 1
  rw [← L.norm_apply_rightSingularBasis idx]
  have hL : L (L.rightSingularBasis idx) = L.rightSingularBasis idx := by ext j; simp [L]
  rw [hL]; exact L.rightSingularBasis.orthonormal.1 idx

private lemma normLapEigenvaluesAsc_top_fin_two :
    normLapEigenvaluesAsc (⊤ : SimpleGraph (Fin 2)) 0 = 0 ∧
      normLapEigenvaluesAsc (⊤ : SimpleGraph (Fin 2)) 1 = 2 := by
  rw [normLapEigenvaluesAsc_def, normLapEigenvaluesAsc_def]
  have h0 : finCongr (Fintype.card_fin 2).symm (0 : Fin 2).rev = 1 := by decide
  have h1 : finCongr (Fintype.card_fin 2).symm (1 : Fin 2).rev = 0 := by decide
  rw [h0, h1]
  exact ⟨SimpleGraph.eigenvalues₀_normLapMatrix_top_fin_two_one,
    SimpleGraph.eigenvalues₀_normLapMatrix_top_fin_two_zero⟩

/-- Concrete intended-domain non-vacuity witness on `⊤ : SimpleGraph (Fin 2)` with degree `D = 0`,
target filter `f(x) = x`, identity feature/weight matrices `X = 1`, `W = 1`, and two-slice
breakpoints `t = ![0, 1, 2]`: all hypotheses of `gnnConstructionError_repaired_bounds` hold
jointly and both the lower bound and `gnnConstructionError` are strictly positive. -/
theorem gnnConstructionError_top_fin_two_nonvacuous :
    let G : SimpleGraph (Fin 2) := ⊤
    let U := normLapEigenvectors G
    let lam := normLapEigenvaluesAsc G
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let t : Fin 3 → ℝ := ![0, 1, 2]
    let f_s := functionSlice t id
    U ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ Monotone t ∧ t 0 = 0 ∧ t (Fin.last 2) = 2 ∧
      (∀ p q : Fin 2, p ≠ q → ∑ i : Fin 2, f_s p (lam i) * f_s q (lam i) = 0) ∧
      (∀ i : Fin 2, id (lam i) = ∑ s : Fin 2, f_s s (lam i)) ∧
      (∑ p : Fin 2, ∑ q ∈ Finset.univ.filter (p < ·),
        (polyApproxErrorDisc 0 lam (f_s p) * polyApproxErrorDisc 0 lam (f_s q) +
          ∑ i : Fin 2, (lsePolyDisc 0 lam (f_s p)).eval (lam i) *
            (lsePolyDisc 0 lam (f_s q)).eval (lam i))) ≤ 0 ∧
      0 < X.singularValue 1 * W.singularValue 1 *
        (∑ s : Fin 2, polyApproxErrorDisc 0 lam (f_s s)) ∧
      X.singularValue 1 * W.singularValue 1 *
        (∑ s : Fin 2, polyApproxErrorDisc 0 lam (f_s s)) ≤ gnnConstructionError 0 U lam X W id ∧
      gnnConstructionError 0 U lam X W id ≤
        ‖W‖ * ‖X‖ * (∑ s : Fin 2, Real.sqrt (polyApproxErrorDisc 0 lam (f_s s))) ^ 2 := by
  intro G U lam X W t f_s
  have hU : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := normLapEigenvectors_mem_orthogonalGroup G
  have ht : Monotone t := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [t] at hab ⊢
  obtain ⟨hlam0, hlam1⟩ : lam 0 = 0 ∧ lam 1 = 2 := normLapEigenvaluesAsc_top_fin_two
  have horth : ∀ p q : Fin 2, p ≠ q → ∑ i : Fin 2, f_s p (lam i) * f_s q (lam i) = 0 :=
    fun p q hpq ↦ by simp [f_s, functionSlice_mul_eq_zero_of_ne ht id hpq]
  have hf_sum : ∀ i : Fin 2, id (lam i) = ∑ s : Fin 2, f_s s (lam i) := fun i ↦
    (sum_functionSlice_eq_of_mem ht (by decide : 0 < 2) id
      ⟨normLapEigenvaluesAsc_nonneg G i, normLapEigenvaluesAsc_le_two G i⟩).symm
  have hf0_spec : ∀ i : Fin 2, f_s 0 (lam i) = ((0 : ℝ) • id) (lam i) := by
    intro i; fin_cases i
    · have hm : (0 : ℝ) ∈ sliceInterval t 0 := by rw [sliceInterval_def]; simp [t]
      change functionSlice t id 0 (lam 0) = _; rw [hlam0, functionSlice_of_mem t id 0 hm]; simp
    · have hm : (2 : ℝ) ∉ sliceInterval t 0 := by rw [sliceInterval_def]; simp [t]
      change functionSlice t id 0 (lam 1) = _; rw [hlam1, functionSlice_of_notMem t id 0 hm]; simp
  have hlse0 : lsePolyDisc 0 lam (f_s 0) = 0 := by
    rw [lsePolyDisc_congr_on_spectrum 0 lam hf0_spec, lsePolyDisc_smul, zero_smul]
  have herr0 : polyApproxErrorDisc 0 lam (f_s 0) = 0 := by
    have hd : (fun i ↦ (lsePolyDisc 0 lam (f_s 0)).eval (lam i) - f_s 0 (lam i)) = 0 := by
      ext i; rw [hlse0, hf0_spec i]; simp
    simp [polyApproxErrorDisc_def, hd]
  have hcross : (∑ p : Fin 2, ∑ q ∈ Finset.univ.filter (p < ·),
      (polyApproxErrorDisc 0 lam (f_s p) * polyApproxErrorDisc 0 lam (f_s q) +
        ∑ i : Fin 2, (lsePolyDisc 0 lam (f_s p)).eval (lam i) *
          (lsePolyDisc 0 lam (f_s q)).eval (lam i))) ≤ 0 := by
    have hflt0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
    have hflt1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
    rw [Fin.sum_univ_two, hflt0, hflt1]; simp [herr0, hlse0]
  have hf1_spec : ∀ i : Fin 2, f_s 1 (lam i) = id (lam i) := fun i ↦ by
    have hs := hf_sum i; rw [Fin.sum_univ_two, hf0_spec i] at hs; simpa using hs.symm
  have herr1_eq : polyApproxErrorDisc 0 lam (f_s 1) = polyApproxErrorDisc 0 lam id := by
    simp only [polyApproxErrorDisc_def, lsePolyDisc_congr_on_spectrum 0 lam hf1_spec, hf1_spec]
  have herr_pos : 0 < polyApproxErrorDisc 0 lam id := by
    by_contra hle
    have h0 := le_antisymm (not_lt.mp hle) (polyApproxErrorDisc_nonneg 0 lam id)
    rw [polyApproxErrorDisc_eq_euclidean_norm, norm_eq_zero] at h0
    have hev0 := congr_fun (congr_arg WithLp.ofLp h0) 0
    have hev1 := congr_fun (congr_arg WithLp.ofLp h0) 1
    have hc := Polynomial.eq_C_of_degree_le_zero (degree_lsePolyDisc_le 0 lam id)
    dsimp [id] at hev0 hev1
    rw [hc, hlam0, Polynomial.eval_C] at hev0; rw [hc, hlam1, Polynomial.eval_C] at hev1; linarith
  have hpos_lb : 0 < X.singularValue 1 * W.singularValue 1 *
      (∑ s : Fin 2, polyApproxErrorDisc 0 lam (f_s s)) := by
    rw [singularValue_one_matrix (by decide : 1 < 2), Fin.sum_univ_two, herr0, herr1_eq]; linarith
  have hbounds := gnnConstructionError_repaired_bounds (by decide : 0 < 2) (by decide : 0 < 2)
    0 hU lam X W (le_refl ‖W‖) id f_s horth hf_sum hcross
  exact ⟨hU, ht, rfl, rfl, horth, hf_sum, hcross, hpos_lb, hbounds.1, hbounds.2⟩

end Papers.arxiv_2404_15354
