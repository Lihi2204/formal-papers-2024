module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v2), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12611.NullspaceCharacterization
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Univariate Polynomial Slices and Deterministic Resultant Nullspace Criterion

Univariate slice polynomials and deterministic Sylvester resultant uniqueness criteria for the
full-grid MOCCA calibration matrix $\mathbf{A}_N$:

1. **Shifted univariate polynomial slices**: `slicePolyX1` and `slicePolyX2` representing the
   shifted slices $z_1^{\lfloor L/2 \rfloor} z_2^{\lfloor L/2 \rfloor} c(z_1, z_2)$ in each
   variable, together with linearity, coefficient, evaluation, symmetry, and degree bounds
   (`coeff_slicePolyX1`, `coeff_slicePolyX2`, `eval_slicePolyX1`, `eval_slicePolyX2`,
   `eval_slicePolyX1_eq_eval_slicePolyX2`, `natDegree_slicePolyX1_le`,
   `natDegree_slicePolyX2_le`).
2. **Resultant coprimality and scalar proportionality**: Sylvester resultant nonvanishing implies
   coprimality (`isCoprime_of_resultant_ne_zero`) and forces solutions of the cross-polynomial
   equation of degree at most $d$ to be scalar multiples (`exists_scalar_of_coprime_cross`).
3. **Deterministic nullspace dimension one**: for $L = 1$ with full support rank and nonzero
   coil-parameter sum (`ker_moccaMatrix_one_eq_span`, `finrank_ker_moccaMatrix_one_eq_one`), and
   for odd $L \ge 2$ under full support rank and slice resultant nonvanishing
   (`ker_moccaMatrix_eq_span_of_resultant_ne_zero`,
   `finrank_ker_moccaMatrix_eq_one_of_resultant_ne_zero`).

## Main declarations

- `Papers.«arxiv-2403.12611».slicePolyX1`, `Papers.«arxiv-2403.12611».slicePolyX2`,
  `Papers.«arxiv-2403.12611».coeff_slicePolyX1`, `Papers.«arxiv-2403.12611».coeff_slicePolyX2`,
  `Papers.«arxiv-2403.12611».eval_slicePolyX1_eq_eval_slicePolyX2`,
  `Papers.«arxiv-2403.12611».eval_slicePolyX1`, `Papers.«arxiv-2403.12611».eval_slicePolyX2`,
  `Papers.«arxiv-2403.12611».natDegree_slicePolyX1_le`,
  `Papers.«arxiv-2403.12611».natDegree_slicePolyX2_le`.
- `Papers.«arxiv-2403.12611».isCoprime_of_resultant_ne_zero`,
  `Papers.«arxiv-2403.12611».exists_scalar_of_coprime_cross`.
- `Papers.«arxiv-2403.12611».ker_moccaMatrix_one_eq_span`,
  `Papers.«arxiv-2403.12611».finrank_ker_moccaMatrix_one_eq_one`,
  `Papers.«arxiv-2403.12611».ker_moccaMatrix_eq_span_of_resultant_ne_zero`,
  `Papers.«arxiv-2403.12611».finrank_ker_moccaMatrix_eq_one_of_resultant_ne_zero`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 4.1 (`\label{sec:ana1}`), Theorem 4.2 (`\label{theoana1}`):
  shifted slice polynomials $z_1^n z_2^n c^{(j)}(\mathbf{z})$ and deterministic resultant
  uniqueness criterion for $\ker \mathbf{A}_N$.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2403_12611

/-! ### 1. Shifted Univariate Slice Polynomials -/

section SlicePolynomials

/-- Shifted univariate polynomial slice in the first variable obtained from
$z_1^{\lfloor L/2 \rfloor} z_2^{\lfloor L/2 \rfloor} c(z_1, z_2)$ at fixed
$z_2 \in \mathbb{C}$. -/
noncomputable def slicePolyX1 {L : ℕ} (c : Grid2D L → ℂ) (z₂ : ℂ) : ℂ[X] :=
  ∑ a : Fin L, Polynomial.C
    (∑ b : Fin L, c (finEquivGrid1D L a, finEquivGrid1D L b) * z₂ ^ b.1) * Polynomial.X ^ a.1

lemma slicePolyX1_def {L : ℕ} (c : Grid2D L → ℂ) (z₂ : ℂ) :
    slicePolyX1 c z₂ = ∑ a : Fin L, Polynomial.C
      (∑ b : Fin L, c (finEquivGrid1D L a, finEquivGrid1D L b) * z₂ ^ b.1) *
        Polynomial.X ^ a.1 := by rfl

@[simp] lemma slicePolyX1_zero (L : ℕ) (z₂ : ℂ) :
    slicePolyX1 (0 : Grid2D L → ℂ) z₂ = 0 := by
  simp [slicePolyX1_def]

lemma slicePolyX1_add {L : ℕ} (c d : Grid2D L → ℂ) (z₂ : ℂ) :
    slicePolyX1 (c + d) z₂ = slicePolyX1 c z₂ + slicePolyX1 d z₂ := by
  simp only [slicePolyX1_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]

lemma slicePolyX1_sub {L : ℕ} (c d : Grid2D L → ℂ) (z₂ : ℂ) :
    slicePolyX1 (c - d) z₂ = slicePolyX1 c z₂ - slicePolyX1 d z₂ := by
  simp only [slicePolyX1_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, map_sub]

lemma slicePolyX1_smul {L : ℕ} (μ : ℂ) (c : Grid2D L → ℂ) (z₂ : ℂ) :
    slicePolyX1 (μ • c) z₂ = Polynomial.C μ * slicePolyX1 c z₂ := by
  rw [slicePolyX1_def, slicePolyX1_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_assoc, ← map_mul, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma slicePolyX1_sum {ι : Type*} {L : ℕ} (s : Finset ι) (c : ι → Grid2D L → ℂ) (z₂ : ℂ) :
    slicePolyX1 (∑ i ∈ s, c i) z₂ = ∑ i ∈ s, slicePolyX1 (c i) z₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, slicePolyX1_add, ih, Finset.sum_insert hi]

lemma coeff_slicePolyX1 {L : ℕ} (c : Grid2D L → ℂ) (z₂ : ℂ) (d : ℕ) :
    (slicePolyX1 c z₂).coeff d =
      if h : d < L then
        ∑ b : Fin L, c (finEquivGrid1D L ⟨d, h⟩, finEquivGrid1D L b) * z₂ ^ b.1
      else 0 := by
  rw [slicePolyX1_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases h : d < L
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨d, h⟩]
    · simp
    · intro a _ ha
      have hne : d ≠ a.1 := fun hd ↦ ha (Fin.ext hd.symm)
      simp [hne]
    · simp
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : d ≠ a.1 := by omega
    simp [hne]

/-- Shifted univariate polynomial slice in the second variable obtained from
$z_1^{\lfloor L/2 \rfloor} z_2^{\lfloor L/2 \rfloor} c(z_1, z_2)$ at fixed
$z_1 \in \mathbb{C}$. -/
noncomputable def slicePolyX2 {L : ℕ} (c : Grid2D L → ℂ) (z₁ : ℂ) : ℂ[X] :=
  ∑ b : Fin L, Polynomial.C
    (∑ a : Fin L, c (finEquivGrid1D L a, finEquivGrid1D L b) * z₁ ^ a.1) * Polynomial.X ^ b.1

lemma slicePolyX2_def {L : ℕ} (c : Grid2D L → ℂ) (z₁ : ℂ) :
    slicePolyX2 c z₁ = ∑ b : Fin L, Polynomial.C
      (∑ a : Fin L, c (finEquivGrid1D L a, finEquivGrid1D L b) * z₁ ^ a.1) *
        Polynomial.X ^ b.1 := by rfl

lemma slicePolyX2_eq_slicePolyX1_swap {L : ℕ} (c : Grid2D L → ℂ) (z₁ : ℂ) :
    slicePolyX2 c z₁ = slicePolyX1 (fun r ↦ c (r.2, r.1)) z₁ := by rfl

@[simp] lemma slicePolyX2_zero (L : ℕ) (z₁ : ℂ) :
    slicePolyX2 (0 : Grid2D L → ℂ) z₁ = 0 :=
  slicePolyX1_zero L z₁

lemma slicePolyX2_add {L : ℕ} (c d : Grid2D L → ℂ) (z₁ : ℂ) :
    slicePolyX2 (c + d) z₁ = slicePolyX2 c z₁ + slicePolyX2 d z₁ :=
  slicePolyX1_add (fun r ↦ c (r.2, r.1)) (fun r ↦ d (r.2, r.1)) z₁

lemma slicePolyX2_sub {L : ℕ} (c d : Grid2D L → ℂ) (z₁ : ℂ) :
    slicePolyX2 (c - d) z₁ = slicePolyX2 c z₁ - slicePolyX2 d z₁ :=
  slicePolyX1_sub (fun r ↦ c (r.2, r.1)) (fun r ↦ d (r.2, r.1)) z₁

lemma slicePolyX2_smul {L : ℕ} (μ : ℂ) (c : Grid2D L → ℂ) (z₁ : ℂ) :
    slicePolyX2 (μ • c) z₁ = Polynomial.C μ * slicePolyX2 c z₁ :=
  slicePolyX1_smul μ (fun r ↦ c (r.2, r.1)) z₁

lemma slicePolyX2_sum {ι : Type*} {L : ℕ} (s : Finset ι) (c : ι → Grid2D L → ℂ) (z₁ : ℂ) :
    slicePolyX2 (∑ i ∈ s, c i) z₁ = ∑ i ∈ s, slicePolyX2 (c i) z₁ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, slicePolyX2_add, ih, Finset.sum_insert hi]

lemma coeff_slicePolyX2 {L : ℕ} (c : Grid2D L → ℂ) (z₁ : ℂ) (d : ℕ) :
    (slicePolyX2 c z₁).coeff d =
      if h : d < L then
        ∑ a : Fin L, c (finEquivGrid1D L a, finEquivGrid1D L ⟨d, h⟩) * z₁ ^ a.1
      else 0 :=
  coeff_slicePolyX1 (fun r ↦ c (r.2, r.1)) z₁ d

/-- Evaluating `slicePolyX1 c z₂` at $z_1$ agrees with evaluating `slicePolyX2 c z₁` at $z_2$ for
all $z_1, z_2 \in \mathbb{C}$. -/
theorem eval_slicePolyX1_eq_eval_slicePolyX2 {L : ℕ} (c : Grid2D L → ℂ) (z₁ z₂ : ℂ) :
    (slicePolyX1 c z₂).eval z₁ = (slicePolyX2 c z₁).eval z₂ := by
  simp only [slicePolyX1_def, slicePolyX2_def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For nonzero $z_1, z_2 \in \mathbb{C}$, evaluating `slicePolyX1 c z₂` at $z_1$ equals
$z_1^{\lfloor L/2 \rfloor} z_2^{\lfloor L/2 \rfloor} c(z_1, z_2)$. -/
theorem eval_slicePolyX1 {L : ℕ} (c : Grid2D L → ℂ) {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (slicePolyX1 c z₂).eval z₁ =
      z₁ ^ ((L : ℤ) / 2) * z₂ ^ ((L : ℤ) / 2) * laurentEval2D c z₁ z₂ := by
  rw [slicePolyX1_def, Polynomial.eval_finsetSum, laurentEval2D_def,
    ← Equiv.sum_comp (Equiv.prodCongr (finEquivGrid1D L) (finEquivGrid1D L)),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.sum_mul, Finset.mul_sum, Equiv.prodCongr_apply, Prod.map_apply, coe_finEquivGrid1D]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [zpow_sub₀ hz₁, zpow_sub₀ hz₂, zpow_natCast, zpow_natCast]
  have h1 : z₁ ^ ((L : ℤ) / 2) ≠ 0 := zpow_ne_zero _ hz₁
  have h2 : z₂ ^ ((L : ℤ) / 2) ≠ 0 := zpow_ne_zero _ hz₂
  field_simp [h1, h2]

/-- For nonzero $z_1, z_2 \in \mathbb{C}$, evaluating `slicePolyX2 c z₁` at $z_2$ equals
$z_1^{\lfloor L/2 \rfloor} z_2^{\lfloor L/2 \rfloor} c(z_1, z_2)$. -/
theorem eval_slicePolyX2 {L : ℕ} (c : Grid2D L → ℂ) {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (slicePolyX2 c z₁).eval z₂ =
      z₁ ^ ((L : ℤ) / 2) * z₂ ^ ((L : ℤ) / 2) * laurentEval2D c z₁ z₂ := by
  rw [← eval_slicePolyX1_eq_eval_slicePolyX2, eval_slicePolyX1 c hz₁ hz₂]

/-- The shifted univariate slice `slicePolyX1 c z₂` has degree at most $L - 1$. -/
theorem natDegree_slicePolyX1_le {L : ℕ} (c : Grid2D L → ℂ) (z₂ : ℂ) :
    (slicePolyX1 c z₂).natDegree ≤ L - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  have hlt : ¬ d < L := by omega
  simp [coeff_slicePolyX1, hlt]

/-- The shifted univariate slice `slicePolyX2 c z₁` has degree at most $L - 1$. -/
theorem natDegree_slicePolyX2_le {L : ℕ} (c : Grid2D L → ℂ) (z₁ : ℂ) :
    (slicePolyX2 c z₁).natDegree ≤ L - 1 :=
  natDegree_slicePolyX1_le (fun r ↦ c (r.2, r.1)) z₁

private lemma eq_of_slicePolyX1_eq_at_nodes {L : ℕ} {u w : Grid2D L → ℂ}
    (h : ∀ i : Fin L, slicePolyX1 u ((i.1 : ℂ) + 1) = slicePolyX1 w ((i.1 : ℂ) + 1)) :
    u = w := by
  let f : Fin L → ℂ := fun i ↦ (i.1 : ℂ) + 1
  have hf_inj : Function.Injective f := fun i₁ i₂ hi ↦ by
    have hcast : ((i₁.1 : ℂ) + 1) - 1 = ((i₂.1 : ℂ) + 1) - 1 := congrArg (· - 1) hi
    simp only [add_sub_cancel_right, Nat.cast_inj] at hcast
    exact Fin.ext hcast
  have hdiff : ∀ a : Fin L, (fun b : Fin L ↦
      (u - w) (finEquivGrid1D L a, finEquivGrid1D L b)) = 0 := fun a ↦
    Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hf_inj fun i ↦ by
      have hcoeff : (slicePolyX1 (u - w) (f i)).coeff a.1 = 0 := by
        rw [slicePolyX1_sub, h i, sub_self, Polynomial.coeff_zero]
      simpa [coeff_slicePolyX1, a.2] using hcoeff
  refine sub_eq_zero.mp (funext fun ⟨r₁, r₂⟩ ↦ ?_)
  simpa using congrFun (hdiff ((finEquivGrid1D L).symm r₁)) ((finEquivGrid1D L).symm r₂)

private lemma poly_eq_of_eval_eq_on_ne_zero {P Q : ℂ[X]}
    (h : ∀ z : ℂ, z ≠ 0 → P.eval z = Q.eval z) : P = Q := by
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℂ := (Finset.range ((P - Q).natDegree + 1)).image fun k : ℕ ↦ (k : ℂ) + 1
  have hcard : S.card = (P - Q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ fun k₁ k₂ hk ↦ by
      have hk' : ((k₁ : ℂ) + 1) - 1 = ((k₂ : ℂ) + 1) - 1 := congrArg (· - 1) hk
      simp only [add_sub_cancel_right, Nat.cast_inj] at hk'
      exact hk', Finset.card_range]
  have hsub : S.val ⊆ (P - Q).roots := fun z hz ↦ by
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨k, _, rfl⟩
    exact (Polynomial.mem_roots hsub_ne).mpr (by simp [Polynomial.IsRoot,
      h _ (Nat.cast_add_one_ne_zero k)])
  have hle : S.card ≤ (P - Q).roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
  have hdeg := Polynomial.card_roots' (P - Q)
  omega

end SlicePolynomials

/-! ### 2. Resultant Coprimality and Deterministic Nullspace Uniqueness -/

section DeterministicResultant

/-- Nonvanishing of the $(d, d)$-Sylvester resultant for two polynomials of degree at most $d$
over $\mathbb{C}$ ($d \ne 0$) implies coprimality in $\mathbb{C}[X]$. -/
theorem isCoprime_of_resultant_ne_zero {f g : ℂ[X]} {d : ℕ} (hd : d ≠ 0)
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) (hres : Polynomial.resultant f g d d ≠ 0) :
    IsCoprime f g := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg (Or.inl hd)
  refine ⟨Polynomial.C (Polynomial.resultant f g d d)⁻¹ * p,
    Polynomial.C (Polynomial.resultant f g d d)⁻¹ * q, ?_⟩
  calc (Polynomial.C (Polynomial.resultant f g d d)⁻¹ * p) * f +
        (Polynomial.C (Polynomial.resultant f g d d)⁻¹ * q) * g
    _ = Polynomial.C (Polynomial.resultant f g d d)⁻¹ * (f * p + g * q) := by ring
    _ = Polynomial.C (Polynomial.resultant f g d d)⁻¹ *
          Polynomial.C (Polynomial.resultant f g d d) := by rw [hpq]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hres, map_one]

/-- If $f, g, q \in \mathbb{C}[X]$ have degree at most $d \ge 1$, $\mathrm{coeff}_d(f) \ne 0$,
$\mathrm{res}_{d,d}(f, g) \ne 0$, and $f r = q g$ for some $r \in \mathbb{C}[X]$, then $q$ is a
scalar multiple of $f$. -/
theorem exists_scalar_of_coprime_cross {f g q : ℂ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hf_coeff : f.coeff d ≠ 0) (hf_deg : f.natDegree ≤ d) (hg_deg : g.natDegree ≤ d)
    (hq_deg : q.natDegree ≤ d) (hres : Polynomial.resultant f g d d ≠ 0)
    (hcross : ∃ r : ℂ[X], f * r = q * g) :
    ∃ μ : ℂ, q = Polynomial.C μ * f := by
  rcases hcross with ⟨r, hfr⟩
  rcases isCoprime_of_resultant_ne_zero (by omega) hf_deg hg_deg hres with ⟨a, b, hab⟩
  have hdvd_q : f ∣ q := ⟨a * q + b * r, by
    calc q = (a * f + b * g) * q := by rw [hab, one_mul]
      _ = (a * f) * q + b * (q * g) := by ring
      _ = f * (a * q + b * r) := by rw [← hfr]; ring⟩
  rcases hdvd_q with ⟨u, rfl⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ hf_coeff (by rw [h0, Polynomial.coeff_zero])
  have hf_natDeg : f.natDegree = d :=
    le_antisymm hf_deg (Polynomial.le_natDegree_of_ne_zero hf_coeff)
  by_cases hu0 : u = 0
  · exact ⟨0, by simp [hu0]⟩
  · have hudeg : u.natDegree = 0 := by have := Polynomial.natDegree_mul hf_ne hu0; omega
    exact ⟨u.coeff 0, by conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hudeg, mul_comm]⟩

/-- Deterministic nullspace characterization for `L = 1`: if
$\mathrm{rank}(\mathbf{V}_{\mathbf{m}}) = 1$ and the sum of the scalar coil parameters
$\sum_{\ell=0}^{N_c-1} c_0^{(\ell)}$ is nonzero, the nullspace of `moccaMatrix N N 1 y` is
spanned by `Function.uncurry c`. -/
theorem ker_moccaMatrix_one_eq_span {N Nc : ℕ} [NeZero N]
    {m : Grid2D N → ℂ} {c : Fin Nc → Grid2D 1 → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j))
    (hrank : Matrix.rank (supportFourierMatrix m 1) = 1)
    (hsum : ∑ l : Fin Nc, c l (finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩,
      finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩) ≠ 0) :
    LinearMap.ker (moccaMatrix N N 1 y).mulVecLin = Submodule.span ℂ {Function.uncurry c} := by
  let r₀ : Grid2D 1 := (finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩,
    finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩)
  have huniq1 : ∀ r₁ : Grid1D 1, r₁ = finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩ := fun r₁ ↦ by
    apply Subtype.ext; have := mem_centeredGrid1D.mp r₁.2; simp only [coe_finEquivGrid1D]; omega
  have huniq : ∀ r : Grid2D 1, r = r₀ := fun ⟨r₁, r₂⟩ ↦ Prod.ext (huniq1 r₁) (huniq1 r₂)
  have heval1 : ∀ u : Grid2D 1 → ℂ, laurentEval2D u 1 1 = u r₀ := fun u ↦ by
    rw [laurentEval2D_def, Finset.sum_eq_single r₀]
    · simp
    · intro r _ hr; exact False.elim (hr (huniq r))
    · simp
  apply le_antisymm
  · intro vVec hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    let v := Function.curry vVec
    have hv' : moccaMatrix N N 1 y *ᵥ Function.uncurry v = 0 := by simpa [v] using hv
    have hlau : ∀ j : Fin Nc, c j r₀ * (∑ l ∈ Finset.univ.erase j, v l r₀) =
        v j r₀ * (∑ l ∈ Finset.univ.erase j, c l r₀) := fun j ↦ by
      simpa [heval1] using laurentEval2D_mul_sum_eq_of_moccaMatrix_ker odd_one hs hy
        (by simpa using hrank) hv' j one_ne_zero one_ne_zero
    rw [Submodule.mem_span_singleton]
    refine ⟨(∑ l : Fin Nc, v l r₀) * (∑ l : Fin Nc, c l r₀)⁻¹, funext fun ⟨j, r⟩ ↦ ?_⟩
    rw [huniq r]
    have hfull : c j r₀ * (∑ l : Fin Nc, v l r₀) = v j r₀ * (∑ l : Fin Nc, c l r₀) := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun l ↦ v l r₀) (Finset.mem_univ j)).symm
      have h2 := (Finset.add_sum_erase Finset.univ (fun l ↦ c l r₀) (Finset.mem_univ j)).symm
      rw [h1, h2]; linear_combination hlau j
    change (∑ l : Fin Nc, v l r₀) * (∑ l : Fin Nc, c l r₀)⁻¹ * c j r₀ = v j r₀
    have hsum' : ∑ l : Fin Nc, c l r₀ ≠ 0 := hsum
    calc (∑ l : Fin Nc, v l r₀) * (∑ l : Fin Nc, c l r₀)⁻¹ * c j r₀
      _ = (c j r₀ * ∑ l : Fin Nc, v l r₀) * (∑ l : Fin Nc, c l r₀)⁻¹ := by ring
      _ = (v j r₀ * ∑ l : Fin Nc, c l r₀) * (∑ l : Fin Nc, c l r₀)⁻¹ := by rw [hfull]
      _ = v j r₀ := by rw [mul_assoc, mul_inv_cancel₀ hsum', mul_one]
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact moccaMatrix_mulVec_eq_zero_of_laurentEval2D_mul_sum_eq hs hy fun _ _ _ _ _ ↦ rfl

/-- Under the hypotheses of `ker_moccaMatrix_one_eq_span`, the nullspace of `moccaMatrix N N 1 y`
has dimension $1$ over $\mathbb{C}$. -/
theorem finrank_ker_moccaMatrix_one_eq_one {N Nc : ℕ} [NeZero N]
    {m : Grid2D N → ℂ} {c : Fin Nc → Grid2D 1 → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j))
    (hrank : Matrix.rank (supportFourierMatrix m 1) = 1)
    (hsum : ∑ l : Fin Nc, c l (finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩,
      finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩) ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (moccaMatrix N N 1 y).mulVecLin) = 1 := by
  rw [ker_moccaMatrix_one_eq_span hs hy hrank hsum]
  exact finrank_span_singleton fun h0 ↦ hsum <| Finset.sum_eq_zero fun l _ ↦
    congrFun h0 (l, (finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩,
      finEquivGrid1D 1 ⟨0, Nat.zero_lt_one⟩))

/-- Deterministic resultant criterion for nullspace uniqueness when $L \ge 2$ is odd: if at the
$L$ sample nodes $\zeta_i = i + 1$ ($i \in \mathrm{Fin}\, L$) every univariate slice
`slicePolyX1 (c j) ζ_i` has nonzero degree-$(L - 1)$ coefficient and nonzero Sylvester resultant
with $\sum_{\ell \ne j} \mathrm{slicePolyX1}\,(c\,\ell)\,\zeta_i$, and for some reference coil
$j_0$ the slices `slicePolyX1 (c j₀) ζ_i` do not vanish at $1$ while `slicePolyX2 (c j₀) 1` has
nonzero degree-$(L - 1)$ coefficient and nonzero resultant with
$\sum_{\ell \ne j_0} \mathrm{slicePolyX2}\,(c\,\ell)\,1$, then the nullspace of
`moccaMatrix N N L y` is spanned by `Function.uncurry c`. -/
theorem ker_moccaMatrix_eq_span_of_resultant_ne_zero {N Nc L : ℕ} [NeZero N]
    (hL : Odd L) (hL2 : 2 ≤ L)
    {m : Grid2D N → ℂ} {c : Fin Nc → Grid2D L → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j))
    (hrank : Matrix.rank (supportFourierMatrix m L) = (2 * L - 1) ^ 2)
    (hcX1 : ∀ i : Fin L, ∀ j : Fin Nc,
      (slicePolyX1 (c j) ((i.1 : ℂ) + 1)).coeff (L - 1) ≠ 0)
    (hrX1 : ∀ i : Fin L, ∀ j : Fin Nc,
      Polynomial.resultant (slicePolyX1 (c j) ((i.1 : ℂ) + 1))
        (∑ l ∈ Finset.univ.erase j, slicePolyX1 (c l) ((i.1 : ℂ) + 1)) (L - 1) (L - 1) ≠ 0)
    (hX2 : ∃ j₀ : Fin Nc,
      (∀ i : Fin L, (slicePolyX1 (c j₀) ((i.1 : ℂ) + 1)).eval 1 ≠ 0) ∧
        (slicePolyX2 (c j₀) 1).coeff (L - 1) ≠ 0 ∧
        Polynomial.resultant (slicePolyX2 (c j₀) 1)
          (∑ l ∈ Finset.univ.erase j₀, slicePolyX2 (c l) 1) (L - 1) (L - 1) ≠ 0) :
    LinearMap.ker (moccaMatrix N N L y).mulVecLin = Submodule.span ℂ {Function.uncurry c} := by
  have hd : 1 ≤ L - 1 := by omega
  apply le_antisymm
  · intro vVec hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    let v := Function.curry vVec
    have hv' : moccaMatrix N N L y *ᵥ Function.uncurry v = 0 := by simpa [v] using hv
    have hpolyX1 : ∀ (z₂ : ℂ), z₂ ≠ 0 → ∀ j : Fin Nc,
        slicePolyX1 (c j) z₂ * (∑ l ∈ Finset.univ.erase j, slicePolyX1 (v l) z₂) =
          slicePolyX1 (v j) z₂ * (∑ l ∈ Finset.univ.erase j, slicePolyX1 (c l) z₂) :=
      fun z₂ hz₂ j ↦ poly_eq_of_eval_eq_on_ne_zero fun z₁ hz₁ ↦ by
        simp only [Polynomial.eval_mul, ← slicePolyX1_sum, eval_slicePolyX1 _ hz₁ hz₂,
          laurentEval2D_sum]
        have hlau := laurentEval2D_mul_sum_eq_of_moccaMatrix_ker hL hs hy hrank hv' j hz₁ hz₂
        linear_combination (z₁ ^ ((L : ℤ) / 2) * z₂ ^ ((L : ℤ) / 2)) ^ 2 * hlau
    have hpolyX2 : ∀ j : Fin Nc,
        slicePolyX2 (c j) 1 * (∑ l ∈ Finset.univ.erase j, slicePolyX2 (v l) 1) =
          slicePolyX2 (v j) 1 * (∑ l ∈ Finset.univ.erase j, slicePolyX2 (c l) 1) :=
      fun j ↦ poly_eq_of_eval_eq_on_ne_zero fun z₂ hz₂ ↦ by
        simp only [Polynomial.eval_mul, ← slicePolyX2_sum, eval_slicePolyX2 _ one_ne_zero hz₂,
          laurentEval2D_sum]
        have hlau :=
          laurentEval2D_mul_sum_eq_of_moccaMatrix_ker hL hs hy hrank hv' j one_ne_zero hz₂
        linear_combination (1 ^ ((L : ℤ) / 2) * z₂ ^ ((L : ℤ) / 2)) ^ 2 * hlau
    rcases hX2 with ⟨j₀, heval1, hcX2_0, hrX2_0⟩
    obtain ⟨μ, hμ_X2⟩ := exists_scalar_of_coprime_cross hd hcX2_0 (natDegree_slicePolyX2_le _ _)
      (by rw [← slicePolyX2_sum]; exact natDegree_slicePolyX2_le _ _)
      (natDegree_slicePolyX2_le _ _) hrX2_0 ⟨_, hpolyX2 j₀⟩
    have hslice_eq : ∀ i : Fin L, ∀ j : Fin Nc,
        slicePolyX1 (v j) ((i.1 : ℂ) + 1) =
          Polynomial.C μ * slicePolyX1 (c j) ((i.1 : ℂ) + 1) := by
      intro i
      let ζ : ℂ := (i.1 : ℂ) + 1
      have hζ : ζ ≠ 0 := Nat.cast_add_one_ne_zero i.1
      have hex_j : ∀ j : Fin Nc, ∃ μj : ℂ,
          slicePolyX1 (v j) ζ = Polynomial.C μj * slicePolyX1 (c j) ζ := fun j ↦
        exists_scalar_of_coprime_cross hd (hcX1 i j) (natDegree_slicePolyX1_le _ _)
          (by rw [← slicePolyX1_sum]; exact natDegree_slicePolyX1_le _ _)
          (natDegree_slicePolyX1_le _ _) (hrX1 i j) ⟨_, hpolyX1 ζ hζ j⟩
      choose μf hμf using hex_j
      have hsum_ne_zero : ∑ l : Fin Nc, slicePolyX1 (c l) ζ ≠ 0 := fun hsum0 ↦ by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun l ↦ slicePolyX1 (c l) ζ) (Finset.mem_univ j₀)
        rw [hsum0] at hsplit
        have herase := eq_neg_of_add_eq_zero_right hsplit
        have hcop := isCoprime_of_resultant_ne_zero (by omega) (natDegree_slicePolyX1_le _ _)
          (by rw [← slicePolyX1_sum]; exact natDegree_slicePolyX1_le _ _) (hrX1 i j₀)
        rw [herase] at hcop
        rcases hcop with ⟨a, b, hab⟩
        dsimp only [ζ] at hab
        have hunit : IsUnit (slicePolyX1 (c j₀) ((i.1 : ℂ) + 1)) :=
          isUnit_of_dvd_one ⟨a - b, by linear_combination hab.symm⟩
        have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
        have hdeg_ge := Polynomial.le_natDegree_of_ne_zero (hcX1 i j₀)
        omega
      have hμf_eq : ∀ j : Fin Nc, μf j = μf j₀ := fun j ↦ by
        have hrel_all : ∀ k : Fin Nc,
            ∑ l : Fin Nc, Polynomial.C (μf l) * slicePolyX1 (c l) ζ =
              Polynomial.C (μf k) * ∑ l : Fin Nc, slicePolyX1 (c l) ζ := fun k ↦ by
          have hcr' : slicePolyX1 (c k) ζ *
                (∑ l ∈ Finset.univ.erase k, Polynomial.C (μf l) * slicePolyX1 (c l) ζ) =
              slicePolyX1 (c k) ζ *
                (Polynomial.C (μf k) * ∑ l ∈ Finset.univ.erase k, slicePolyX1 (c l) ζ) := by
            calc slicePolyX1 (c k) ζ *
                  (∑ l ∈ Finset.univ.erase k, Polynomial.C (μf l) * slicePolyX1 (c l) ζ)
              _ = slicePolyX1 (c k) ζ * ∑ l ∈ Finset.univ.erase k, slicePolyX1 (v l) ζ := by
                  congr 1; exact Finset.sum_congr rfl fun l _ ↦ (hμf l).symm
              _ = slicePolyX1 (v k) ζ * ∑ l ∈ Finset.univ.erase k, slicePolyX1 (c l) ζ :=
                  hpolyX1 ζ hζ k
              _ = slicePolyX1 (c k) ζ *
                    (Polynomial.C (μf k) * ∑ l ∈ Finset.univ.erase k, slicePolyX1 (c l) ζ) := by
                  rw [hμf k]; ring
          have hck_ne : slicePolyX1 (c k) ζ ≠ 0 := fun h0 ↦
            hcX1 i k (by rw [h0, Polynomial.coeff_zero])
          have hcancel := mul_left_cancel₀ hck_ne hcr'
          have h1 := (Finset.add_sum_erase Finset.univ
            (fun l ↦ Polynomial.C (μf l) * slicePolyX1 (c l) ζ) (Finset.mem_univ k)).symm
          have h2 := (Finset.add_sum_erase Finset.univ
            (fun l ↦ slicePolyX1 (c l) ζ) (Finset.mem_univ k)).symm
          rw [h1, hcancel, h2, mul_add]
        exact Polynomial.C_injective
          (mul_right_cancel₀ hsum_ne_zero ((hrel_all j).symm.trans (hrel_all j₀)))
      have hμj0_eq : μf j₀ = μ := by
        have hev1 : (slicePolyX1 (v j₀) ζ).eval 1 = μf j₀ * (slicePolyX1 (c j₀) ζ).eval 1 := by
          rw [hμf j₀, Polynomial.eval_mul, Polynomial.eval_C]
        have hev2 : (slicePolyX1 (v j₀) ζ).eval 1 = μ * (slicePolyX1 (c j₀) ζ).eval 1 := by
          rw [eval_slicePolyX1_eq_eval_slicePolyX2, hμ_X2, Polynomial.eval_mul, Polynomial.eval_C,
            ← eval_slicePolyX1_eq_eval_slicePolyX2]
        exact mul_right_cancel₀ (heval1 i) (hev1.symm.trans hev2)
      exact fun j ↦ by rw [hμf j, hμf_eq j, hμj0_eq]
    rw [Submodule.mem_span_singleton]
    refine ⟨μ, funext fun ⟨j, r⟩ ↦ ?_⟩
    have hv_eq : v j = μ • c j := (eq_of_slicePolyX1_eq_at_nodes fun i ↦ by
      rw [slicePolyX1_smul, hslice_eq i j]).symm
    change (μ • c j) r = v j r
    rw [hv_eq]
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact moccaMatrix_mulVec_eq_zero_of_laurentEval2D_mul_sum_eq hs hy fun _ _ _ _ _ ↦ rfl

/-- Under the hypotheses of `ker_moccaMatrix_eq_span_of_resultant_ne_zero`, the nullspace of
`moccaMatrix N N L y` has dimension $1$ over $\mathbb{C}$. -/
theorem finrank_ker_moccaMatrix_eq_one_of_resultant_ne_zero {N Nc L : ℕ} [NeZero N]
    (hL : Odd L) (hL2 : 2 ≤ L)
    {m : Grid2D N → ℂ} {c : Fin Nc → Grid2D L → ℂ} {s y : Fin Nc → Grid2D N → ℂ}
    (hs : ∀ j, s j = coilSensitivity (N := N) (c j))
    (hy : ∀ j, y j = kSpaceData m (s j))
    (hrank : Matrix.rank (supportFourierMatrix m L) = (2 * L - 1) ^ 2)
    (hcX1 : ∀ i : Fin L, ∀ j : Fin Nc,
      (slicePolyX1 (c j) ((i.1 : ℂ) + 1)).coeff (L - 1) ≠ 0)
    (hrX1 : ∀ i : Fin L, ∀ j : Fin Nc,
      Polynomial.resultant (slicePolyX1 (c j) ((i.1 : ℂ) + 1))
        (∑ l ∈ Finset.univ.erase j, slicePolyX1 (c l) ((i.1 : ℂ) + 1)) (L - 1) (L - 1) ≠ 0)
    (hX2 : ∃ j₀ : Fin Nc,
      (∀ i : Fin L, (slicePolyX1 (c j₀) ((i.1 : ℂ) + 1)).eval 1 ≠ 0) ∧
        (slicePolyX2 (c j₀) 1).coeff (L - 1) ≠ 0 ∧
        Polynomial.resultant (slicePolyX2 (c j₀) 1)
          (∑ l ∈ Finset.univ.erase j₀, slicePolyX2 (c l) 1) (L - 1) (L - 1) ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (moccaMatrix N N L y).mulVecLin) = 1 := by
  rw [ker_moccaMatrix_eq_span_of_resultant_ne_zero hL hL2 hs hy hrank hcX1 hrX1 hX2]
  rcases hX2 with ⟨j₀, _, hcX2_0, _⟩
  exact finrank_span_singleton fun h0 ↦ hcX2_0 (by
    have hcj0 : c j₀ = 0 := funext fun r ↦ congrFun h0 (j₀, r)
    simp [hcj0])

end DeterministicResultant

end Papers.arxiv_2403_12611
