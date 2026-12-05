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

public import Papers.arxiv_2410_08322.DistinguishableSpecialPSA
public import Papers.arxiv_2410_08322.QuantumDefs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2410_08322.ICPOVMDistortion
import Papers.arxiv_2410_08322.PostMeasurementState
import Papers.arxiv_2410_08322.QCDecoupling
import Papers.arxiv_2410_08322.SamplingWithoutReplacement

/-!
# General Product-State Approximations for Distinguishable Particles

Formalizes Theorem 8 (`thm:gen_distinguish_psa`), Corollary 9 (general graphs), and the
Appendix A Brandão–Harrow product-state approximation bound of `arXiv:2410.08322v1`, proved under
standard Lean axioms.

## Main declarations

- `rowMarginal`, `transitionMatrix`: marginal weight vector `π_j = ∑_i G_{i, j}` and associated
  random-walk transition matrix `A_{i, j} = G_{i, j} / π_j` for a symmetric weight matrix `G`.
- `distinguishable_psa_general_sharp_sq`, `distinguishable_psa_general_sharp`: sharpened
  one-sided quantum-classical decoupling bounds with prefactor `7` and zero additive `‖π‖₂²` term.
- `distinguishable_psa_general`: Theorem 8 (`thm:gen_distinguish_psa`), bounding
  `∑_{i, j} G_{i, j} ‖ρ^{i, j} - σ^{i, j}‖₁` by
  `47 * (d^4 * ln d * tr(A^2) * ‖π‖₂²)^(1/5) + 2 * ‖π‖₂²`.
- `distinguishable_psa_brandao_harrow`: Appendix A Brandão–Harrow comparison bound with exponent
  `1/8` and prefactor `14`.
- `edgeInvDegSum`, `edgeInvDegSum_eq_half_dart_sum`, `distinguishable_psa_general_graph`:
  Corollary 9 for general simple graphs `G : SimpleGraph V`.

## Source correspondence

- `FermionicDeFinetti.tex`, Section 4 (`thm:gen_distinguish_psa`, lines 572–579; Corollary 9,
  lines 584–597), Appendix A (Brandão–Harrow comparison bound, lines 921–927), and Appendix B.2
  (lines 1202–1373) in `arXiv:2410.08322v1`.

## Formalization notes

None.
-/

public section
noncomputable section

open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators

namespace Papers.arxiv_2410_08322

/-! ### 1. Marginal Weight Vector and Transition Matrix -/

section WeightMatrix
variable {V : Type*} [Fintype V]

/-- Column-sum marginal weight vector `π_j = ∑_i G_{i, j}` of a real matrix `G : Matrix V V ℝ`.
For symmetric `G`, this equals the row-sum marginal `∑_j G_{i, j}`. -/
def rowMarginal (G : Matrix V V ℝ) (j : V) : ℝ :=
  ∑ i : V, G i j

/-- Definitional expansion of `rowMarginal` as a function. -/
theorem rowMarginal_def (G : Matrix V V ℝ) :
    rowMarginal G = fun j ↦ ∑ i : V, G i j := by
  ext j; rw [rowMarginal]

/-- Evaluation of `rowMarginal` at a vertex `j`. -/
theorem rowMarginal_apply (G : Matrix V V ℝ) (j : V) :
    rowMarginal G j = ∑ i : V, G i j := by
  rw [rowMarginal]

/-- Transition matrix `A_{i, j} = G_{i, j} / π_j` associated to a weight matrix `G` (equal to `0`
whenever `π_j = 0` by Lean's division-by-zero convention). -/
def transitionMatrix (G : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ G i j / rowMarginal G j

/-- Definitional expansion of `transitionMatrix`. -/
theorem transitionMatrix_def (G : Matrix V V ℝ) :
    transitionMatrix G = Matrix.of fun i j ↦ G i j / rowMarginal G j := by
  rw [transitionMatrix]

/-- Entrywise evaluation of `transitionMatrix`. -/
@[simp] theorem transitionMatrix_apply (G : Matrix V V ℝ) (i j : V) :
    transitionMatrix G i j = G i j / rowMarginal G j := by
  rw [transitionMatrix_def, Matrix.of_apply]

/-- Nonnegativity of `rowMarginal` for an entrywise nonnegative matrix `G`. -/
theorem rowMarginal_nonneg {G : Matrix V V ℝ} (hG_nn : ∀ i j, 0 ≤ G i j) (j : V) :
    0 ≤ rowMarginal G j := by
  rw [rowMarginal_apply]
  exact Finset.sum_nonneg fun i _ ↦ hG_nn i j

/-- Total sum of `rowMarginal G` equals `1` when the entries of `G` sum to `1`. -/
theorem sum_rowMarginal {G : Matrix V V ℝ} (hG_sum : ∑ i : V, ∑ j : V, G i j = 1) :
    ∑ j : V, rowMarginal G j = 1 := by
  simp_rw [rowMarginal_apply]
  rw [Finset.sum_comm]
  exact hG_sum

/-- For symmetric `G`, `rowMarginal G i` also equals the row sum `∑ j, G i j`. -/
theorem rowMarginal_eq_sum_row {G : Matrix V V ℝ} (hG_symm : G.IsSymm) (i : V) :
    rowMarginal G i = ∑ j : V, G i j := by
  rw [rowMarginal_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hG_symm.apply i j

/-- Nonnegativity of entries of `transitionMatrix G` when `G` is entrywise nonnegative. -/
theorem transitionMatrix_nonneg {G : Matrix V V ℝ} (hG_nn : ∀ i j, 0 ≤ G i j) (i j : V) :
    0 ≤ transitionMatrix G i j := by
  rw [transitionMatrix_apply]
  exact div_nonneg (hG_nn i j) (rowMarginal_nonneg hG_nn j)

/-- Nonnegativity of `tr(A^2)` for an entrywise nonnegative weight matrix `G`. -/
theorem trace_transitionMatrix_sq_nonneg {G : Matrix V V ℝ} (hG_nn : ∀ i j, 0 ≤ G i j) :
    0 ≤ (transitionMatrix G * transitionMatrix G).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (transitionMatrix_nonneg hG_nn i j) (transitionMatrix_nonneg hG_nn j i)

private lemma entry_le_rowMarginal_right {G : Matrix V V ℝ} (hG_nn : ∀ i j, 0 ≤ G i j) (i j : V) :
    G i j ≤ rowMarginal G j := by
  rw [rowMarginal_apply]
  exact Finset.single_le_sum (fun a _ ↦ hG_nn a j) (Finset.mem_univ i)

private lemma entry_le_rowMarginal_left {G : Matrix V V ℝ} (hG_symm : G.IsSymm)
    (hG_nn : ∀ i j, 0 ≤ G i j) (i j : V) :
    G i j ≤ rowMarginal G i := by
  rw [rowMarginal_eq_sum_row hG_symm]
  exact Finset.single_le_sum (fun b _ ↦ hG_nn i b) (Finset.mem_univ j)

private lemma trace_transitionMatrix_sq_pos {G : Matrix V V ℝ} (hG_symm : G.IsSymm)
    (hG_nn : ∀ i j, 0 ≤ G i j) (hG_sum : ∑ i : V, ∑ j : V, G i j = 1) :
    0 < (transitionMatrix G * transitionMatrix G).trace := by
  have hex : ∃ i j : V, 0 < G i j := by
    by_contra h
    push Not at h
    have hzero : ∑ i : V, ∑ j : V, G i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (h i j) (hG_nn i j)
    linarith
  obtain ⟨i₀, j₀, hG_pos⟩ := hex
  have hπi_pos : 0 < rowMarginal G i₀ :=
    lt_of_lt_of_le hG_pos (entry_le_rowMarginal_left hG_symm hG_nn i₀ j₀)
  have hπj_pos : 0 < rowMarginal G j₀ :=
    lt_of_lt_of_le hG_pos (entry_le_rowMarginal_right hG_nn i₀ j₀)
  have hGji_pos : 0 < G j₀ i₀ := by rwa [hG_symm.apply i₀ j₀]
  have hterm_pos : 0 < transitionMatrix G i₀ j₀ * transitionMatrix G j₀ i₀ := by
    rw [transitionMatrix_apply, transitionMatrix_apply]
    exact mul_pos (div_pos hG_pos hπj_pos) (div_pos hGji_pos hπi_pos)
  rw [Matrix.trace]
  refine lt_of_lt_of_le hterm_pos ?_
  have hdiag : transitionMatrix G i₀ j₀ * transitionMatrix G j₀ i₀ ≤
      (transitionMatrix G * transitionMatrix G) i₀ i₀ := by
    rw [Matrix.mul_apply]
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (transitionMatrix_nonneg hG_nn i₀ j)
        (transitionMatrix_nonneg hG_nn j i₀))
      (Finset.mem_univ j₀)
  have hle_sum : (transitionMatrix G * transitionMatrix G) i₀ i₀ ≤
      ∑ i : V, (transitionMatrix G * transitionMatrix G).diag i :=
    Finset.single_le_sum (f := fun i ↦ (transitionMatrix G * transitionMatrix G).diag i)
      (fun i _ ↦ by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (transitionMatrix_nonneg hG_nn i j) (transitionMatrix_nonneg hG_nn j i))
      (Finset.mem_univ i₀)
  exact hdiag.trans hle_sum

private lemma one_le_suppCard_mul_sum_sq {μ : V → ℝ} (hμ_sum : ∑ j : V, μ j = 1) :
    1 ≤ (suppCard μ : ℝ) * ∑ j : V, μ j ^ 2 := by
  classical
  set S : Finset V := Finset.univ.filter fun j ↦ μ j ≠ 0
  have hsumS : ∑ j ∈ S, μ j = 1 := by
    have hEq : ∑ j ∈ S, μ j = ∑ j : V, μ j := by
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
      simpa [S] using hj
    rw [hEq, hμ_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) μ
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsumS] at hcs
  have hsq_le : ∑ j ∈ S, μ j ^ 2 ≤ ∑ j : V, μ j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ ↦ sq_nonneg (μ j)
  have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hcard : S.card = suppCard μ := by
    dsimp only [S]; exact (suppCard_eq_card_filter μ).symm
  rw [← hcard]
  exact hcs.trans (mul_le_mul_of_nonneg_left hsq_le hS_nn)

private lemma nonempty_of_sum_eq_one {G : Matrix V V ℝ} (hG_sum : ∑ i : V, ∑ j : V, G i j = 1) :
    Nonempty V := by
  by_contra hE
  have : IsEmpty V := not_nonempty_iff.mp hE
  simp at hG_sum

private lemma log_card_nonneg_of_nonempty (S : Type*) [Fintype S] [Nonempty S] :
    0 ≤ Real.log (Fintype.card S) :=
  Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)

end WeightMatrix

/-! ### 2. Analytic Balancing, Concavity, and Heavy-Edge Helpers -/

section AnalyticHelpers

private lemma sum_mul_sqrt_le_sqrt_sum {ι : Type*} (s : Finset ι) {w f : ι → ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ 1) (hf_nn : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, w i * Real.sqrt (f i) ≤ Real.sqrt (∑ i ∈ s, w i * f i) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (w i))
    (fun i ↦ Real.sqrt (w i) * Real.sqrt (f i))
  have hL : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (f i)) =
      ∑ i ∈ s, w i * Real.sqrt (f i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn i hi)]
  have hW : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw_nn i hi)
  have hF : ∑ i ∈ s, (Real.sqrt (w i) * Real.sqrt (f i)) ^ 2 = ∑ i ∈ s, w i * f i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [mul_pow, Real.sq_sqrt (hw_nn i hi), Real.sq_sqrt (hf_nn i hi)]
  rw [hL, hW, hF] at hcs
  have hF_nn : 0 ≤ ∑ i ∈ s, w i * f i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (hf_nn i hi)
  exact hcs.trans (mul_le_of_le_one_left hF_nn hw_sum)

private lemma rpow_one_fourth_eq_sqrt_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 4) = Real.sqrt (Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

private lemma sum_mul_rpow_one_fourth_le {ι : Type*} (s : Finset ι) {w f : ι → ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i ≤ 1) (hf_nn : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, w i * f i ^ ((1 : ℝ) / 4) ≤ (∑ i ∈ s, w i * f i) ^ ((1 : ℝ) / 4) := by
  have hF_nn : 0 ≤ ∑ i ∈ s, w i * f i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn i hi) (hf_nn i hi)
  have hrew : ∑ i ∈ s, w i * f i ^ ((1 : ℝ) / 4) =
      ∑ i ∈ s, w i * Real.sqrt (Real.sqrt (f i)) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [rpow_one_fourth_eq_sqrt_sqrt (hf_nn i hi)]
  rw [hrew, rpow_one_fourth_eq_sqrt_sqrt hF_nn]
  exact (sum_mul_sqrt_le_sqrt_sum s hw_nn hw_sum (fun i _ ↦ Real.sqrt_nonneg (f i))).trans
    (Real.sqrt_le_sqrt (sum_mul_sqrt_le_sqrt_sum s hw_nn hw_sum hf_nn))

private lemma exists_mem_le_of_sum_mul_le {ι : Type*} (s : Finset ι) {w g : ι → ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) {U : ℝ}
    (hU : ∑ i ∈ s, w i * g i ≤ U) :
    ∃ i ∈ s, g i ≤ U := by
  by_contra h
  push Not at h
  have hlt : U < ∑ i ∈ s, w i * g i := by
    have hgt : ∑ i ∈ s, w i * U < ∑ i ∈ s, w i * g i := by
      refine Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (h i hi).le (hw_nn i hi)) ?_
      have hpos : ∃ i ∈ s, 0 < w i := by
        by_contra h0
        push Not at h0
        have heq0 : ∑ i ∈ s, w i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ le_antisymm (h0 i hi) (hw_nn i hi)
        linarith
      obtain ⟨i₀, hi₀, hw₀⟩ := hpos
      exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (h i₀ hi₀) hw₀⟩
    rwa [← Finset.sum_mul, hw_sum, one_mul] at hgt
  linarith

private lemma le_rpow_one_fourth_of_forall_sqrt_balance {x u v : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ lam : ℝ, 0 < lam → x ≤ Real.sqrt (u * lam + v / lam)) :
    x ≤ (4 * u * v) ^ ((1 : ℝ) / 4) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hx0 : x = 0 := by
      by_contra hne
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
      let lam : ℝ := (v + 1) / (x ^ 2 / 2)
      have hlam_pos : 0 < lam := by positivity
      have hle := h lam hlam_pos
      rw [zero_mul, zero_add] at hle
      have hsq : x ^ 2 ≤ v / lam := (Real.le_sqrt hx (by positivity)).mp hle
      have hval : v / lam = v / (v + 1) * (x ^ 2 / 2) := by
        dsimp only [lam]; field_simp [hx_pos.ne', (show (0 : ℝ) < v + 1 by linarith).ne']
      have hfrac : v / (v + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith [sq_pos_of_pos hx_pos]
    rw [hx0, mul_zero, zero_mul, Real.zero_rpow (by norm_num)]
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · have hx0 : x = 0 := by
        by_contra hne
        have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
        let lam : ℝ := (x ^ 2 / 2) / u
        have hlam_pos : 0 < lam := by positivity
        have hle := h lam hlam_pos
        rw [zero_div, add_zero] at hle
        have hsq : x ^ 2 ≤ u * lam := (Real.le_sqrt hx (by positivity)).mp hle
        have hval : u * lam = x ^ 2 / 2 := by dsimp only [lam]; field_simp [hu_pos.ne']
        nlinarith [sq_pos_of_pos hx_pos]
      rw [hx0, mul_zero, Real.zero_rpow (by norm_num)]
    · let lam : ℝ := Real.sqrt (v / u)
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hv_pos hu_pos)
      have hle := h lam hlam_pos
      have h1 : u * lam = Real.sqrt (u * v) := by
        have hsq : (u * lam) ^ 2 = u * v := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hv_pos.le hu_pos.le)]
          field_simp [hu_pos.ne']
        rw [← hsq, Real.sqrt_sq (mul_nonneg hu_pos.le hlam_pos.le)]
      have h2 : v / lam = Real.sqrt (u * v) := by
        have hsq : (v / lam) ^ 2 = u * v := by
          rw [div_pow, Real.sq_sqrt (div_nonneg hv_pos.le hu_pos.le)]
          field_simp [hu_pos.ne', hv_pos.ne']
        rw [← hsq, Real.sqrt_sq (div_nonneg hv_pos.le hlam_pos.le)]
      rw [h1, h2, ← two_mul] at hle
      have heq : Real.sqrt (2 * Real.sqrt (u * v)) = (4 * u * v) ^ ((1 : ℝ) / 4) := by
        calc Real.sqrt (2 * Real.sqrt (u * v))
            = Real.sqrt (Real.sqrt (2 ^ 2) * Real.sqrt (u * v)) := by
              rw [Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (Real.sqrt (4 * u * v)) := by
              rw [← Real.sqrt_mul (by positivity), show (2 : ℝ) ^ 2 * (u * v) = 4 * u * v by ring]
          _ = (4 * u * v) ^ ((1 : ℝ) / 4) :=
              (rpow_one_fourth_eq_sqrt_sqrt (by positivity)).symm
      rwa [heq] at hle

private lemma le_mul_rpow_one_fifth_of_pow_five_le {B_val C_const Z : ℝ}
    (hC : 0 ≤ C_const) (hZ : 0 ≤ Z) (hle : B_val ^ 5 ≤ C_const ^ 5 * Z) :
    B_val ≤ C_const * Z ^ ((1 : ℝ) / 5) := by
  have hR_nn : 0 ≤ C_const * Z ^ ((1 : ℝ) / 5) := mul_nonneg hC (Real.rpow_nonneg hZ _)
  by_contra hlt
  push Not at hlt
  have hgt : (C_const * Z ^ ((1 : ℝ) / 5)) ^ 5 < B_val ^ 5 :=
    pow_lt_pow_left₀ hlt hR_nn (by decide : 5 ≠ 0)
  rw [mul_pow, ← Real.rpow_natCast (Z ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul hZ,
    show (1 : ℝ) / 5 * (5 : ℕ) = 1 by norm_num, Real.rpow_one] at hgt
  linarith

private lemma isSeparableState_self_of_card_le_one {V S : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype S] (hcard : Fintype.card S ≤ 1)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    IsSeparableState ρ := by
  classical
  let v₀ : V := Classical.arbitrary V
  have : Nonempty S := ⟨hρ.nonempty.some v₀⟩
  have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard
  let s₀ : S := Classical.arbitrary S
  let σ_site : V → Matrix S S ℂ := fun _ ↦ 1
  have hdm_one : (1 : Matrix S S ℂ).IsDensityMatrix := by
    have hunivS : (Finset.univ : Finset S) = {s₀} := by
      ext x; simp [Subsingleton.elim x s₀]
    exact Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.PosSemidef.one, by simp [Matrix.trace, hunivS]⟩
  have hprod : IsProductState (1 : Matrix (V → S) (V → S) ℂ) :=
    ⟨σ_site, fun _ ↦ hdm_one, Matrix.piKronecker_one.symm⟩
  have : Subsingleton (V → S) := inferInstance
  let f₀ : V → S := fun _ ↦ s₀
  have huniv : (Finset.univ : Finset (V → S)) = {f₀} := by
    ext g; simp [Subsingleton.elim g f₀]
  have hρ_eq : ρ = 1 := by
    ext g₁ g₂
    rw [Subsingleton.elim g₁ f₀, Subsingleton.elim g₂ f₀]
    have htr : ρ f₀ f₀ = 1 := by simpa [Matrix.trace, huniv] using hρ.trace
    simp [htr]
  exact hρ_eq ▸ hprod.isSeparableState

private lemma isSeparableState_self_of_isEmpty {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] (hEmpty : IsEmpty V) {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    IsSeparableState ρ := by
  let σ_empty : V → Matrix S S ℂ := fun v ↦ hEmpty.elim v
  have hprod : IsProductState (Matrix.piKronecker σ_empty) :=
    ⟨σ_empty, fun v ↦ hEmpty.elim v, rfl⟩
  let f₀ : V → S := fun v ↦ hEmpty.elim v
  have hf₀_uniq : ∀ g : V → S, g = f₀ := fun g ↦ funext fun v ↦ hEmpty.elim v
  have htr : ρ f₀ f₀ = 1 := by
    have h1 := hρ.trace
    rw [Matrix.trace, Finset.sum_eq_single f₀
      (fun g _ hg ↦ absurd (hf₀_uniq g) hg)
      (fun hmem ↦ absurd (Finset.mem_univ f₀) hmem), Matrix.diag_apply] at h1
    exact h1
  have hρ_eq : ρ = Matrix.piKronecker σ_empty := by
    ext g₁ g₂
    rw [hf₀_uniq g₁, hf₀_uniq g₂, htr, Matrix.piKronecker_apply,
      Finset.prod_eq_one fun v _ ↦ hEmpty.elim v]
  exact hρ_eq ▸ hprod.isSeparableState

private lemma exists_separable_of_swor_tradeoff_fifth {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] [Nonempty S]
    {G : Matrix V V ℝ} (hG_nn : ∀ i j, 0 ≤ G i j) (hG_sum : ∑ i : V, ∑ j : V, G i j = 1)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix)
    {M_supp : ℕ} {α β : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β) (hαM : 2 ≤ α * (M_supp : ℝ))
    (hstep : ∀ k : ℕ, 1 ≤ k → k ≤ M_supp →
      ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
        ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
          α * ((k : ℝ) - 1) + β / (k : ℝ) ^ ((1 : ℝ) / 4)) :
    ∃ (σ : Matrix (V → S) (V → S) ℂ) (B_val : ℝ),
      IsSeparableState σ ∧ 0 ≤ B_val ∧
      ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤ B_val ∧
      B_val ^ 5 = (3125 / 256 : ℝ) * α * β ^ 4 := by
  let q : ℝ := β / (4 * α)
  have hq_pos : 0 < q := by positivity
  let x : ℝ := q ^ ((4 : ℝ) / 5)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hq_pos _
  have hx_rpow4 : x ^ ((1 : ℝ) / 4) = q ^ ((1 : ℝ) / 5) := by
    dsimp only [x]
    rw [← Real.rpow_mul hq_pos.le]
    norm_num
  have hx_mul : x * x ^ ((1 : ℝ) / 4) = q := by
    rw [hx_rpow4]
    dsimp only [x]
    rw [← Real.rpow_add hq_pos, show (4 : ℝ) / 5 + 1 / 5 = 1 by norm_num, Real.rpow_one]
  have hβ_div : β / x ^ ((1 : ℝ) / 4) = 4 * α * x := by
    have hx4_ne : x ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    rw [div_eq_iff hx4_ne]
    calc β = 4 * α * q := by dsimp only [q]; field_simp [hα_pos.ne']
      _ = 4 * α * (x * x ^ ((1 : ℝ) / 4)) := by rw [hx_mul]
      _ = 4 * α * x * x ^ ((1 : ℝ) / 4) := by ring
  let B_val : ℝ := 5 * α * x
  have hB_nn : 0 ≤ B_val := by positivity
  have hB_five : B_val ^ 5 = (3125 / 256 : ℝ) * α * β ^ 4 := by
    have hx5 : x ^ 5 = q ^ 4 := by
      dsimp only [x]
      rw [← Real.rpow_natCast (q ^ ((4 : ℝ) / 5)) 5, ← Real.rpow_mul hq_pos.le,
        show (4 : ℝ) / 5 * (5 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    calc B_val ^ 5 = 3125 * α ^ 5 * x ^ 5 := by dsimp only [B_val]; ring
      _ = 3125 * α ^ 5 * (β / (4 * α)) ^ 4 := by rw [hx5]
      _ = (3125 / 256 : ℝ) * α * β ^ 4 := by field_simp [hα_pos.ne']; ring
  let k : ℕ := Nat.floor x + 1
  have hk1 : 1 ≤ k := by omega
  by_cases hkM : k ≤ M_supp
  · obtain ⟨σ, hσ, hle⟩ := hstep k hk1 hkM
    have hkm1 : (k : ℝ) - 1 ≤ x := by
      have : (k : ℝ) - 1 = (Nat.floor x : ℝ) := by dsimp only [k]; push_cast; ring
      rw [this]; exact Nat.floor_le hx_pos.le
    have hxk : x ≤ (k : ℝ) := by
      have hlt := Nat.lt_floor_add_one x
      dsimp only [k]; push_cast; exact hlt.le
    have hdiv_le : β / (k : ℝ) ^ ((1 : ℝ) / 4) ≤ β / x ^ ((1 : ℝ) / 4) :=
      div_le_div_of_nonneg_left hβ_pos.le (Real.rpow_pos_of_pos hx_pos _)
        (Real.rpow_le_rpow hx_pos.le hxk (by norm_num))
    refine ⟨σ, B_val, hσ, hB_nn, hle.trans ?_, hB_five⟩
    calc α * ((k : ℝ) - 1) + β / (k : ℝ) ^ ((1 : ℝ) / 4)
        ≤ α * x + β / x ^ ((1 : ℝ) / 4) :=
          add_le_add (mul_le_mul_of_nonneg_left hkm1 hα_pos.le) hdiv_le
      _ = B_val := by rw [hβ_div]; dsimp only [B_val]; ring
  · have hMx : (M_supp : ℝ) ≤ x := by
      have hle_fl : M_supp ≤ Nat.floor x := by omega
      exact (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le hx_pos.le)
    have h2_le : 2 ≤ α * x :=
      hαM.trans (mul_le_mul_of_nonneg_left hMx hα_pos.le)
    let σ₀ : Matrix (V → S) (V → S) ℂ :=
      Matrix.piKronecker fun _ : V ↦ (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
    have hσ₀_sep : IsSeparableState σ₀ :=
      IsProductState.isSeparableState
        ⟨fun _ ↦ (Fintype.card S : ℝ)⁻¹ • 1,
          fun _ ↦ Matrix.isDensityMatrix_inv_card_smul_one, rfl⟩
    have hle2 : ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ₀ i j ≤ 2 := by
      calc ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ₀ i j
          ≤ ∑ i : V, ∑ j : V, G i j * 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left
                (distinguishablePairDist_le_two hρ hσ₀_sep.isDensityMatrix i j) (hG_nn i j)
        _ = (∑ i : V, ∑ j : V, G i j) * 2 := by
            simp_rw [← Finset.sum_mul]
        _ = 2 := by rw [hG_sum, one_mul]
    refine ⟨σ₀, B_val, hσ₀_sep, hB_nn, ?_, hB_five⟩
    dsimp only [B_val]
    linarith

end AnalyticHelpers

/-! ### 3. Fixed-Conditioning Bound and SWOR Averaging (Appendix B.2) -/

section GeneralPSACore
variable {V S Ω : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Fintype Ω]

omit [DecidableEq V] in
private lemma heavy_edge_sum_le {G : Matrix V V ℝ} (hG_symm : G.IsSymm)
    (hG_nn : ∀ i j, 0 ≤ G i j) {lam : ℝ} (hlam : 0 < lam) :
    ∑ i : V, ∑ j : V,
        (if G i j > lam * rowMarginal G i * rowMarginal G j then G i j else 0) ≤
      (transitionMatrix G * transitionMatrix G).trace / lam := by
  have htr : (transitionMatrix G * transitionMatrix G).trace / lam =
      ∑ i : V, ∑ j : V, transitionMatrix G i j * transitionMatrix G j i / lam := by
    rw [Matrix.trace, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_div]
  rw [htr]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hB
  · have hπi_nn : 0 ≤ rowMarginal G i := rowMarginal_nonneg hG_nn i
    have hπj_nn : 0 ≤ rowMarginal G j := rowMarginal_nonneg hG_nn j
    have hG_pos : 0 < G i j := lt_of_le_of_lt (by positivity) hB
    have hπi_pos : 0 < rowMarginal G i :=
      lt_of_lt_of_le hG_pos (entry_le_rowMarginal_left hG_symm hG_nn i j)
    have hπj_pos : 0 < rowMarginal G j :=
      lt_of_lt_of_le hG_pos (entry_le_rowMarginal_right hG_nn i j)
    have hπj_lt : rowMarginal G j < transitionMatrix G j i / lam := by
      rw [transitionMatrix_apply, hG_symm.apply i j, lt_div_iff₀ hlam,
        lt_div_iff₀ hπi_pos]
      linarith
    have hG_eq : G i j = transitionMatrix G i j * rowMarginal G j := by
      rw [transitionMatrix_apply, div_mul_cancel₀ _ hπj_pos.ne']
    have hAij_nn : 0 ≤ transitionMatrix G i j := transitionMatrix_nonneg hG_nn i j
    calc G i j = transitionMatrix G i j * rowMarginal G j := hG_eq
      _ ≤ transitionMatrix G i j * (transitionMatrix G j i / lam) :=
          mul_le_mul_of_nonneg_left hπj_lt.le hAij_nn
      _ = transitionMatrix G i j * transitionMatrix G j i / lam := by ring
  · exact div_nonneg
      (mul_nonneg (transitionMatrix_nonneg hG_nn i j) (transitionMatrix_nonneg hG_nn j i))
      hlam.le

private lemma fixed_set_general_psa_bound {G : Matrix V V ℝ} (hG_symm : G.IsSymm)
    (hG_nn : ∀ i j, 0 ≤ G i j) (hG_sum : ∑ i : V, ∑ j : V, G i j = 1)
    {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M) {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) {K : ℝ}
    (hdist : ∀ ξ : Matrix (S × S) (S × S) ℂ, ξ.IsHermitian → ξ.partialTraceRight = 0 →
      Matrix.schattenNorm 1 ξ ≤ K * ∑ r : Ω, Matrix.schattenNorm 1 (icOneSidedBlock M ξ r))
    (C : Finset V) :
    ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ (sepApproxState M ρ C) i j ≤
      4 * ∑ c ∈ C, rowMarginal G c +
        (32 * K ^ 2 * (transitionMatrix G * transitionMatrix G).trace *
          ∑ i : V, ∑ j ∈ Finset.univ.erase i,
            rowMarginal G i * rowMarginal G j * qcInfoGain M ρ i j C) ^ ((1 : ℝ) / 4) := by
  let σ := sepApproxState M ρ C
  have hσ_dm : σ.IsDensityMatrix := sepApproxState_isDensityMatrix hM hρ C
  let δ : V → V → ℝ := fun i j ↦
    if i ∈ C ∨ j ∈ C then 0 else distinguishablePairDist ρ σ i j
  have hδ_nn : ∀ i j : V, 0 ≤ δ i j := fun i j ↦ by
    dsimp only [δ]; split_ifs
    · exact le_rfl
    · exact distinguishablePairDist_nonneg ρ σ i j
  have hδ_le2 : ∀ i j : V, δ i j ≤ 2 := fun i j ↦ by
    dsimp only [δ]; split_ifs
    · norm_num
    · exact distinguishablePairDist_le_two hρ hσ_dm i j
  have hδ_self : ∀ i : V, δ i i = 0 := fun i ↦ by
    dsimp only [δ]; split_ifs
    · rfl
    · exact distinguishablePairDist_self ρ σ i
  have hδ_sq_le : ∀ i j : V, i ≠ j → δ i j ^ 2 ≤ 2 * K ^ 2 * qcInfoGain M ρ i j C := by
    intro i j hij
    have hqc_nn : 0 ≤ qcInfoGain M ρ i j C := qcInfoGain_nonneg hM hρ i j C
    dsimp only [δ]
    split_ifs with hmem
    · rw [zero_pow (by decide)]; positivity
    · have hle := schattenNorm_one_twoSiteRdm_sub_sepApproxState_le_qcInfoGain hM hρ hdist C hij
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), zero_add] at hle
      rw [distinguishablePairDist_of_ne ρ σ hij]
      calc Matrix.schattenNorm 1 (twoSiteRdm ρ i j hij - twoSiteRdm σ i j hij) ^ 2
          ≤ (K * Real.sqrt (2 * qcInfoGain M ρ i j C)) ^ 2 :=
            pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 1 _) hle 2
        _ = K ^ 2 * (2 * qcInfoGain M ρ i j C) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ = 2 * K ^ 2 * qcInfoGain M ρ i j C := by ring
  have hsplit : ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
      (∑ i : V, ∑ j : V, G i j * (if i ∈ C ∨ j ∈ C then (2 : ℝ) else 0)) +
        ∑ i : V, ∑ j : V, G i j * δ i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hG_nn i j)
    dsimp only [δ]
    split_ifs with hmem
    · rw [add_zero]; exact distinguishablePairDist_le_two hρ hσ_dm i j
    · rw [zero_add]
  have hbdry : ∑ i : V, ∑ j : V, G i j * (if i ∈ C ∨ j ∈ C then (2 : ℝ) else 0) ≤
      4 * ∑ c ∈ C, rowMarginal G c := by
    have hpt : ∀ i j : V,
        G i j * (if i ∈ C ∨ j ∈ C then (2 : ℝ) else 0) ≤
          G i j * (if i ∈ C then (2 : ℝ) else 0) + G i j * (if j ∈ C then (2 : ℝ) else 0) := by
      intro i j
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hG_nn i j)
      by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;> simp [hi, hj]
    calc ∑ i : V, ∑ j : V, G i j * (if i ∈ C ∨ j ∈ C then (2 : ℝ) else 0)
        ≤ ∑ i : V, ∑ j : V,
            (G i j * (if i ∈ C then (2 : ℝ) else 0) + G i j * (if j ∈ C then (2 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = (∑ i : V, ∑ j : V, G i j * (if i ∈ C then (2 : ℝ) else 0)) +
            (∑ i : V, ∑ j : V, G i j * (if j ∈ C then (2 : ℝ) else 0)) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 2 * (∑ c ∈ C, rowMarginal G c) + 2 * (∑ c ∈ C, rowMarginal G c) := by
          congr 1
          · calc ∑ i : V, ∑ j : V, G i j * (if i ∈ C then (2 : ℝ) else 0)
                = ∑ i : V, (if i ∈ C then (2 : ℝ) else 0) * ∑ j : V, G i j :=
                  Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, mul_comm]
              _ = ∑ i : V, if i ∈ C then 2 * rowMarginal G i else 0 :=
                  Finset.sum_congr rfl fun i _ ↦ by
                    rw [← rowMarginal_eq_sum_row hG_symm i]; split_ifs <;> ring
              _ = 2 * ∑ c ∈ C, rowMarginal G c := by
                  rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ C) = C by ext; simp,
                    Finset.mul_sum]
          · rw [Finset.sum_comm]
            calc ∑ j : V, ∑ i : V, G i j * (if j ∈ C then (2 : ℝ) else 0)
                = ∑ j : V, (if j ∈ C then (2 : ℝ) else 0) * ∑ i : V, G i j :=
                  Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, mul_comm]
              _ = ∑ j : V, if j ∈ C then 2 * rowMarginal G j else 0 :=
                  Finset.sum_congr rfl fun j _ ↦ by
                    rw [← rowMarginal_apply G j]; split_ifs <;> ring
              _ = 2 * ∑ c ∈ C, rowMarginal G c := by
                  rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ C) = C by ext; simp,
                    Finset.mul_sum]
      _ = 4 * ∑ c ∈ C, rowMarginal G c := by ring
  let γ : ℝ := ∑ i : V, ∑ j ∈ Finset.univ.erase i,
    rowMarginal G i * rowMarginal G j * qcInfoGain M ρ i j C
  have hγ_nn : 0 ≤ γ :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (rowMarginal_nonneg hG_nn i) (rowMarginal_nonneg hG_nn j))
        (qcInfoGain_nonneg hM hρ i j C)
  have htr_nn : 0 ≤ (transitionMatrix G * transitionMatrix G).trace :=
    trace_transitionMatrix_sq_nonneg hG_nn
  have hbulk_nn : 0 ≤ ∑ i : V, ∑ j : V, G i j * δ i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hG_nn i j) (hδ_nn i j)
  have hbulk_lam : ∀ lam : ℝ, 0 < lam →
      ∑ i : V, ∑ j : V, G i j * δ i j ≤
        Real.sqrt (2 * K ^ 2 * γ * lam +
          4 * (transitionMatrix G * transitionMatrix G).trace / lam) := by
    intro lam hlam
    have hcs : ∑ i : V, ∑ j : V, G i j * δ i j ≤
        Real.sqrt (∑ i : V, ∑ j : V, G i j * δ i j ^ 2) := by
      have h1 := sum_mul_sqrt_le_sqrt_sum (Finset.univ : Finset (V × V))
        (w := fun p : V × V ↦ G p.1 p.2) (f := fun p : V × V ↦ δ p.1 p.2 ^ 2)
        (fun p _ ↦ hG_nn p.1 p.2)
        (by rw [Fintype.sum_prod_type]; exact hG_sum.le)
        (fun p _ ↦ sq_nonneg _)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
      simpa [Real.sqrt_sq (hδ_nn _ _)] using h1
    refine hcs.trans (Real.sqrt_le_sqrt ?_)
    have hG_decomp : ∀ i j : V,
        G i j ≤ lam * rowMarginal G i * rowMarginal G j +
          (if G i j > lam * rowMarginal G i * rowMarginal G j then G i j else 0) := by
      intro i j
      have hπ_nn : 0 ≤ lam * rowMarginal G i * rowMarginal G j :=
        mul_nonneg (mul_nonneg hlam.le (rowMarginal_nonneg hG_nn i)) (rowMarginal_nonneg hG_nn j)
      split_ifs with hB
      · linarith
      · linarith [not_lt.mp hB]
    have hsum1 : ∑ i : V, ∑ j : V,
        lam * rowMarginal G i * rowMarginal G j * δ i j ^ 2 ≤ 2 * K ^ 2 * γ * lam := by
      have herase : ∑ i : V, ∑ j : V, rowMarginal G i * rowMarginal G j * δ i j ^ 2 =
          ∑ i : V, ∑ j ∈ Finset.univ.erase i, rowMarginal G i * rowMarginal G j * δ i j ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hδ_self i, zero_pow (by decide),
          mul_zero, zero_add]
      calc ∑ i : V, ∑ j : V, lam * rowMarginal G i * rowMarginal G j * δ i j ^ 2
          = lam * ∑ i : V, ∑ j : V, rowMarginal G i * rowMarginal G j * δ i j ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = lam * ∑ i : V, ∑ j ∈ Finset.univ.erase i,
              rowMarginal G i * rowMarginal G j * δ i j ^ 2 := by rw [herase]
        _ ≤ lam * ∑ i : V, ∑ j ∈ Finset.univ.erase i,
              rowMarginal G i * rowMarginal G j * (2 * K ^ 2 * qcInfoGain M ρ i j C) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
                (hδ_sq_le i j (Finset.ne_of_mem_erase hj).symm)
                (mul_nonneg (rowMarginal_nonneg hG_nn i) (rowMarginal_nonneg hG_nn j))) hlam.le
        _ = 2 * K ^ 2 * γ * lam := by
            dsimp only [γ]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum2 : ∑ i : V, ∑ j : V,
        (if G i j > lam * rowMarginal G i * rowMarginal G j then G i j else 0) * δ i j ^ 2 ≤
          4 * (transitionMatrix G * transitionMatrix G).trace / lam := by
      have hsq4 : ∀ i j : V, δ i j ^ 2 ≤ 4 := fun i j ↦ by
        nlinarith [hδ_nn i j, hδ_le2 i j]
      calc ∑ i : V, ∑ j : V,
            (if G i j > lam * rowMarginal G i * rowMarginal G j then G i j else 0) * δ i j ^ 2
          ≤ ∑ i : V, ∑ j : V,
              (if G i j > lam * rowMarginal G i * rowMarginal G j then G i j else 0) * 4 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hsq4 i j) (by split_ifs; exacts [hG_nn i j, le_rfl])
        _ = 4 * ∑ i : V, ∑ j : V,
              (if G i j > lam * rowMarginal G i * rowMarginal G j then G i j else 0) := by
            simp_rw [← Finset.sum_mul]; ring
        _ ≤ 4 * ((transitionMatrix G * transitionMatrix G).trace / lam) :=
            mul_le_mul_of_nonneg_left (heavy_edge_sum_le hG_symm hG_nn hlam) (by norm_num)
        _ = 4 * (transitionMatrix G * transitionMatrix G).trace / lam := by ring
    calc ∑ i : V, ∑ j : V, G i j * δ i j ^ 2
        ≤ ∑ i : V, ∑ j : V,
            (lam * rowMarginal G i * rowMarginal G j +
              (if G i j > lam * rowMarginal G i * rowMarginal G j then G i j else 0)) *
              δ i j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hG_decomp i j) (sq_nonneg _)
      _ = (∑ i : V, ∑ j : V, lam * rowMarginal G i * rowMarginal G j * δ i j ^ 2) +
            ∑ i : V, ∑ j : V,
              (if G i j > lam * rowMarginal G i * rowMarginal G j then G i j else 0) *
                δ i j ^ 2 := by
          simp_rw [add_mul, Finset.sum_add_distrib]
      _ ≤ 2 * K ^ 2 * γ * lam + 4 * (transitionMatrix G * transitionMatrix G).trace / lam :=
          add_le_add hsum1 hsum2
  have hbulk : ∑ i : V, ∑ j : V, G i j * δ i j ≤
      (32 * K ^ 2 * (transitionMatrix G * transitionMatrix G).trace * γ) ^ ((1 : ℝ) / 4) := by
    have hbal := le_rpow_one_fourth_of_forall_sqrt_balance hbulk_nn (by positivity) (by positivity)
      hbulk_lam
    have heq : 4 * (2 * K ^ 2 * γ) * (4 * (transitionMatrix G * transitionMatrix G).trace) =
        32 * K ^ 2 * (transitionMatrix G * transitionMatrix G).trace * γ := by ring
    rwa [heq] at hbal
  linarith

private lemma swor_avg_general_psa_step {G : Matrix V V ℝ} (hG_symm : G.IsSymm)
    (hG_nn : ∀ i j, 0 ≤ G i j) (hG_sum : ∑ i : V, ∑ j : V, G i j = 1)
    {M : Ω → Matrix S S ℂ} (hM : Matrix.IsPOVM M) {ρ : Matrix (V → S) (V → S) ℂ}
    (hρ : ρ.IsDensityMatrix) {K : ℝ}
    (hdist : ∀ ξ : Matrix (S × S) (S × S) ℂ, ξ.IsHermitian → ξ.partialTraceRight = 0 →
      Matrix.schattenNorm 1 ξ ≤ K * ∑ r : Ω, Matrix.schattenNorm 1 (icOneSidedBlock M ξ r))
    {k : ℕ} (hk1 : 1 ≤ k) (hk_supp : k ≤ suppCard (rowMarginal G)) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
        2 * ((k : ℝ) - 1) * (∑ j : V, rowMarginal G j ^ 2) +
          (32 * K ^ 2 * (transitionMatrix G * transitionMatrix G).trace *
            Real.log (Fintype.card S) / (k : ℝ)) ^ ((1 : ℝ) / 4) := by
  let π : V → ℝ := rowMarginal G
  have hπ_nn : ∀ i : V, 0 ≤ π i := rowMarginal_nonneg hG_nn
  have hπ_sum : ∑ i : V, π i = 1 := sum_rowMarginal hG_sum
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  let I := Σ k' : Fin k, Fin k'.val → V
  let w : I → ℝ := fun p ↦ (k : ℝ)⁻¹ * sworProb π p.1.val p.2
  have hw_nn : ∀ p ∈ (Finset.univ : Finset I), 0 ≤ w p := fun p _ ↦
    mul_nonneg (inv_nonneg.mpr hk_pos.le) (sworProb_nonneg hπ_nn hπ_sum p.1.val p.2)
  have hw_sum : ∑ p : I, w p = 1 := by
    rw [Fintype.sum_sigma]
    calc ∑ k' : Fin k, ∑ t : Fin k'.val → V, (k : ℝ)⁻¹ * sworProb π k'.val t
        = ∑ k' : Fin k, (k : ℝ)⁻¹ * ∑ t : Fin k'.val → V, sworProb π k'.val t :=
          Finset.sum_congr rfl fun k' _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ _k' : Fin k, (k : ℝ)⁻¹ * 1 :=
          Finset.sum_congr rfl fun k' _ ↦ by
            rw [sum_sworProb_eq_one hπ_nn hπ_sum (Nat.le_of_lt (lt_of_lt_of_le k'.isLt hk_supp))]
      _ = 1 := by
          simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_inv_cancel₀ hk_pos.ne'
  let γ : Finset V → ℝ := fun C ↦
    ∑ i : V, ∑ j ∈ Finset.univ.erase i, π i * π j * qcInfoGain M ρ i j C
  let T : ℝ := (transitionMatrix G * transitionMatrix G).trace
  have hT_nn : 0 ≤ T := trace_transitionMatrix_sq_nonneg hG_nn
  have hγ_nn : ∀ C : Finset V, 0 ≤ γ C := fun C ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hπ_nn i) (hπ_nn j)) (qcInfoGain_nonneg hM hρ i j C)
  let err : I → ℝ := fun p ↦
    ∑ i : V, ∑ j : V,
      G i j *
        distinguishablePairDist ρ (sepApproxState M ρ (Finset.univ.image p.2)) i j
  have herr_avg : ∑ p : I, w p * err p ≤
      2 * ((k : ℝ) - 1) * (∑ j : V, π j ^ 2) +
        (32 * K ^ 2 * T * Real.log (Fintype.card S) / (k : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hpt : ∀ p : I, w p * err p ≤
        w p * (4 * ∑ c ∈ Finset.univ.image p.2, π c) +
          w p * (32 * K ^ 2 * T * γ (Finset.univ.image p.2)) ^ ((1 : ℝ) / 4) := by
      intro p
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (fixed_set_general_psa_bound hG_symm hG_nn hG_sum hM hρ hdist
          (Finset.univ.image p.2))
        (hw_nn p (Finset.mem_univ p))
    have hsum_bdry : ∑ p : I, w p * (4 * ∑ c ∈ Finset.univ.image p.2, π c) ≤
        2 * ((k : ℝ) - 1) * (∑ j : V, π j ^ 2) := by
      have hterm : ∀ (k' : ℕ) (t : Fin k' → V),
          sworProb π k' t * (∑ c ∈ Finset.univ.image t, π c) =
            sworProb π k' t * ∑ r : Fin k', π (t r) := by
        intro k' t
        by_cases ht : Function.Injective t
        · rw [Finset.sum_image (fun a _ b _ hab ↦ ht hab)]
        · rw [sworProb_of_not_injective ht, zero_mul, zero_mul]
      have hrew : ∑ p : I, w p * (4 * ∑ c ∈ Finset.univ.image p.2, π c) =
          (4 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ c : V, sworInclProb π k' c * π c := by
        rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun k' ↦
          ∑ t : Fin k' → V, (k : ℝ)⁻¹ * sworProb π k' t * (4 * ∑ c ∈ Finset.univ.image t, π c))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [← sum_sworProb_sum_eval π k' π, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        calc (k : ℝ)⁻¹ * sworProb π k' t * (4 * ∑ c ∈ Finset.univ.image t, π c)
            = (4 / (k : ℝ)) * (sworProb π k' t * ∑ c ∈ Finset.univ.image t, π c) := by ring
          _ = (4 / (k : ℝ)) * (sworProb π k' t * ∑ r : Fin k', π (t r)) := by rw [hterm]
      rw [hrew]
      exact avg_sworInclProb_mul_le hπ_nn hπ_sum hk1 hk_supp
    have hsum_qc : ∑ p : I, w p * (32 * K ^ 2 * T * γ (Finset.univ.image p.2)) ^ ((1 : ℝ) / 4) ≤
        (32 * K ^ 2 * T * Real.log (Fintype.card S) / (k : ℝ)) ^ ((1 : ℝ) / 4) := by
      have hK2 : 0 ≤ 32 * K ^ 2 := mul_nonneg (by norm_num) (sq_nonneg K)
      let gqc : I → ℝ := fun p ↦ 32 * K ^ 2 * T * γ (Finset.univ.image p.2)
      have hgqc_nn : ∀ p ∈ (Finset.univ : Finset I), 0 ≤ gqc p := fun p _ ↦
        mul_nonneg (mul_nonneg hK2 hT_nn) (hγ_nn (Finset.univ.image p.2))
      have hconc := sum_mul_rpow_one_fourth_le (Finset.univ : Finset I) hw_nn hw_sum.le hgqc_nn
      have hsum_nn : 0 ≤ ∑ p : I, w p * gqc p :=
        Finset.sum_nonneg fun p _ ↦
          mul_nonneg (hw_nn p (Finset.mem_univ p)) (hgqc_nn p (Finset.mem_univ p))
      refine hconc.trans (Real.rpow_le_rpow hsum_nn ?_ (by norm_num))
      have hfact : ∑ p : I, w p * (32 * K ^ 2 * T * γ (Finset.univ.image p.2)) =
          32 * K ^ 2 * T *
            ((1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V,
              sworProb π k' t * γ (Finset.univ.image t)) := by
        rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun k' ↦
          ∑ t : Fin k' → V, (k : ℝ)⁻¹ * sworProb π k' t *
            (32 * K ^ 2 * T * γ (Finset.univ.image t)))]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hfact]
      have hdec := qc_decoupling_expectation_le_log hk1 hπ_nn hπ_nn hπ_sum hk_supp hM hρ
      rw [hπ_sum, one_mul] at hdec
      calc 32 * K ^ 2 * T *
              ((1 / (k : ℝ)) * ∑ k' ∈ Finset.range k, ∑ t : Fin k' → V,
                sworProb π k' t * γ (Finset.univ.image t))
          ≤ 32 * K ^ 2 * T * (Real.log (Fintype.card S) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = 32 * K ^ 2 * T * Real.log (Fintype.card S) / (k : ℝ) := by ring
    calc ∑ p : I, w p * err p
        ≤ ∑ p : I, (w p * (4 * ∑ c ∈ Finset.univ.image p.2, π c) +
            w p * (32 * K ^ 2 * T * γ (Finset.univ.image p.2)) ^ ((1 : ℝ) / 4)) :=
          Finset.sum_le_sum fun p _ ↦ hpt p
      _ = (∑ p : I, w p * (4 * ∑ c ∈ Finset.univ.image p.2, π c)) +
            ∑ p : I, w p * (32 * K ^ 2 * T * γ (Finset.univ.image p.2)) ^ ((1 : ℝ) / 4) :=
          Finset.sum_add_distrib
      _ ≤ 2 * ((k : ℝ) - 1) * (∑ j : V, π j ^ 2) +
            (32 * K ^ 2 * T * Real.log (Fintype.card S) / (k : ℝ)) ^ ((1 : ℝ) / 4) :=
          add_le_add hsum_bdry hsum_qc
  obtain ⟨p₀, _, hp₀⟩ := exists_mem_le_of_sum_mul_le Finset.univ hw_nn hw_sum herr_avg
  exact ⟨sepApproxState M ρ (Finset.univ.image p₀.2),
    sepApproxState_isSeparableState hM hρ (Finset.univ.image p₀.2), hp₀⟩

end GeneralPSACore

/-! ### 4. Theorem 8, Sharp Bound, and Appendix A Brandão–Harrow Bound -/

section MainMatrixTheorems
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

/-- **Sharpened general product-state approximation (`d^2` scaling, constant `7`)**: for any
symmetric nonnegative weight matrix `G` with `∑ i, ∑ j, G i j = 1` and density matrix `ρ`,
one-sided quantum-classical decoupling yields a globally separable state `σ` with
`∑ i, ∑ j, G i j * distinguishablePairDist ρ σ i j ≤ 7 * (d^2 * ln d * tr(A^2) * ‖π‖₂²)^(1/5)`. -/
theorem distinguishable_psa_general_sharp_sq {G : Matrix V V ℝ} (hG_symm : G.IsSymm)
    (hG_nn : ∀ i j, 0 ≤ G i j) (hG_sum : ∑ i : V, ∑ j : V, G i j = 1)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
        7 * ((Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) *
          (transitionMatrix G * transitionMatrix G).trace *
          (∑ j : V, rowMarginal G j ^ 2)) ^ ((1 : ℝ) / 5) := by
  have hV_ne : Nonempty V := nonempty_of_sum_eq_one hG_sum
  have hS_ne : Nonempty S := ⟨hρ.nonempty.some hV_ne.some⟩
  by_cases hcard : Fintype.card S ≤ 1
  · refine ⟨ρ, isSeparableState_self_of_card_le_one hcard hρ, ?_⟩
    simp only [distinguishablePairDist_same, mul_zero, Finset.sum_const_zero]
    have hlog_nn : 0 ≤ Real.log (Fintype.card S) := log_card_nonneg_of_nonempty S
    have htr_nn : 0 ≤ (transitionMatrix G * transitionMatrix G).trace :=
      trace_transitionMatrix_sq_nonneg hG_nn
    have hP_nn : 0 ≤ ∑ j : V, rowMarginal G j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  · push Not at hcard
    have hd1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card S)
    have hlog_pos : 0 < Real.log (Fintype.card S) :=
      Real.log_pos (by exact_mod_cast hcard)
    have htr_pos : 0 < (transitionMatrix G * transitionMatrix G).trace :=
      trace_transitionMatrix_sq_pos hG_symm hG_nn hG_sum
    let π : V → ℝ := rowMarginal G
    have hπ_sum : ∑ j : V, π j = 1 := sum_rowMarginal hG_sum
    have hcs_supp : 1 ≤ (suppCard π : ℝ) * ∑ j : V, π j ^ 2 := one_le_suppCard_mul_sum_sq hπ_sum
    have hP_pos : 0 < ∑ j : V, π j ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : ∑ j : V, π j ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [h0, mul_zero] at hcs_supp
      linarith
    obtain ⟨R, M, _, _, hM, hdist, _⟩ := exists_icPOVM_distortion S
    let K : ℝ := 3 * Real.sqrt ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1))
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    let α : ℝ := 2 * ∑ j : V, π j ^ 2
    let C₀ : ℝ := 32 * K ^ 2 * (transitionMatrix G * transitionMatrix G).trace *
      Real.log (Fintype.card S)
    let β : ℝ := C₀ ^ ((1 : ℝ) / 4)
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos hC₀_pos _
    have hαM : 2 ≤ α * (suppCard π : ℝ) := by dsimp only [α]; linarith
    have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ suppCard π →
        ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
          ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
            α * ((k : ℝ) - 1) + β / (k : ℝ) ^ ((1 : ℝ) / 4) := by
      intro k hk1 hkM
      obtain ⟨σ, hσ, hle⟩ := swor_avg_general_psa_step hG_symm hG_nn hG_sum hM hρ hdist hk1 hkM
      refine ⟨σ, hσ, hle.trans (le_of_eq ?_)⟩
      congr 1
      · dsimp only [α, π]; ring
      · dsimp only [β, C₀]
        exact Real.div_rpow hC₀_pos.le (Nat.cast_nonneg k) ((1 : ℝ) / 4)
    obtain ⟨σ, B_val, hσ, _, hB_le, hB_five⟩ :=
      exists_separable_of_swor_tradeoff_fifth hG_nn hG_sum hρ hα_pos hβ_pos hαM hstep
    have hβ4 : β ^ 4 = C₀ := by
      dsimp only [β]
      rw [← Real.rpow_natCast (C₀ ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hC₀_pos.le,
        show (1 : ℝ) / 4 * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hK_sq : K ^ 2 ≤ 18 * (Fintype.card S : ℝ) ^ 2 := by
      have hK_le := oneSided_distortion_le_sqrt_two hd1
      calc K ^ 2 ≤ (3 * Real.sqrt 2 * (Fintype.card S : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hK_pos.le hK_le 2
        _ = 9 * Real.sqrt 2 ^ 2 * (Fintype.card S : ℝ) ^ 2 := by ring
        _ = 18 * (Fintype.card S : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
    let Z : ℝ := (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) *
      (transitionMatrix G * transitionMatrix G).trace * (∑ j : V, π j ^ 2)
    have hZ_nn : 0 ≤ Z := by dsimp only [Z]; positivity
    have hB_pow5 : B_val ^ 5 ≤ (7 : ℝ) ^ 5 * Z := by
      rw [hB_five, hβ4]
      have hfac : (3125 / 256 : ℝ) * α * C₀ =
          (3125 / 4 : ℝ) * K ^ 2 * (Real.log (Fintype.card S) *
            (transitionMatrix G * transitionMatrix G).trace * (∑ j : V, π j ^ 2)) := by
        dsimp only [α, C₀]; ring
      rw [hfac]
      calc (3125 / 4 : ℝ) * K ^ 2 * (Real.log (Fintype.card S) *
              (transitionMatrix G * transitionMatrix G).trace * (∑ j : V, π j ^ 2))
          ≤ (3125 / 4 : ℝ) * (18 * (Fintype.card S : ℝ) ^ 2) * (Real.log (Fintype.card S) *
              (transitionMatrix G * transitionMatrix G).trace * (∑ j : V, π j ^ 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK_sq (by norm_num)) (by positivity)
        _ = (28125 / 2 : ℝ) * Z := by dsimp only [Z]; ring
        _ ≤ (7 : ℝ) ^ 5 * Z := mul_le_mul_of_nonneg_right (by norm_num) hZ_nn
    exact ⟨σ, hσ, hB_le.trans (le_mul_rpow_one_fifth_of_pow_five_le (by norm_num) hZ_nn hB_pow5)⟩

/-- **Sharpened general product-state approximation (`d^4` scaling, constant `7`)**: for any
symmetric nonnegative weight matrix `G` with `∑ i, ∑ j, G i j = 1` and density matrix `ρ`,
there exists a globally separable state `σ` with
`∑ i, ∑ j, G i j * distinguishablePairDist ρ σ i j ≤ 7 * (d^4 * ln d * tr(A^2) * ‖π‖₂²)^(1/5)`. -/
theorem distinguishable_psa_general_sharp {G : Matrix V V ℝ} (hG_symm : G.IsSymm)
    (hG_nn : ∀ i j, 0 ≤ G i j) (hG_sum : ∑ i : V, ∑ j : V, G i j = 1)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
        7 * ((Fintype.card S : ℝ) ^ 4 * Real.log (Fintype.card S) *
          (transitionMatrix G * transitionMatrix G).trace *
          (∑ j : V, rowMarginal G j ^ 2)) ^ ((1 : ℝ) / 5) := by
  have hV_ne : Nonempty V := nonempty_of_sum_eq_one hG_sum
  have hS_ne : Nonempty S := ⟨hρ.nonempty.some hV_ne.some⟩
  have hd1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog_nn : 0 ≤ Real.log (Fintype.card S) := log_card_nonneg_of_nonempty S
  have htr_nn : 0 ≤ (transitionMatrix G * transitionMatrix G).trace :=
    trace_transitionMatrix_sq_nonneg hG_nn
  have hP_nn : 0 ≤ ∑ j : V, rowMarginal G j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_general_sharp_sq hG_symm hG_nn hG_sum hρ
  refine ⟨σ, hσ, hle.trans ?_⟩
  refine mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) (by norm_num)
  have hd_sq : (1 : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by nlinarith
  have hd24 : (Fintype.card S : ℝ) ^ 2 ≤ (Fintype.card S : ℝ) ^ 4 := by nlinarith
  have hrest_nn : 0 ≤ Real.log (Fintype.card S) *
      (transitionMatrix G * transitionMatrix G).trace * (∑ j : V, rowMarginal G j ^ 2) := by
    positivity
  calc (Fintype.card S : ℝ) ^ 2 * Real.log (Fintype.card S) *
          (transitionMatrix G * transitionMatrix G).trace * (∑ j : V, rowMarginal G j ^ 2)
      = (Fintype.card S : ℝ) ^ 2 * (Real.log (Fintype.card S) *
          (transitionMatrix G * transitionMatrix G).trace * (∑ j : V, rowMarginal G j ^ 2)) := by
        ring
    _ ≤ (Fintype.card S : ℝ) ^ 4 * (Real.log (Fintype.card S) *
          (transitionMatrix G * transitionMatrix G).trace * (∑ j : V, rowMarginal G j ^ 2)) :=
        mul_le_mul_of_nonneg_right hd24 hrest_nn
    _ = (Fintype.card S : ℝ) ^ 4 * Real.log (Fintype.card S) *
          (transitionMatrix G * transitionMatrix G).trace * (∑ j : V, rowMarginal G j ^ 2) := by
        ring

/-- **General product-state approximation for distinguishable particles** (Theorem 8,
`thm:gen_distinguish_psa`): for any symmetric nonnegative matrix `G` with `∑ i, ∑ j, G i j = 1`
and any multipartite density matrix `ρ`, there exists a globally separable state `σ` with
`∑ i, ∑ j, G i j * distinguishablePairDist ρ σ i j ≤ 47 * (d^4 * ln d * tr(A^2) * ‖π‖₂²)^(1/5) +
2 * ‖π‖₂²`. -/
theorem distinguishable_psa_general {G : Matrix V V ℝ} (hG_symm : G.IsSymm)
    (hG_nn : ∀ i j, 0 ≤ G i j) (hG_sum : ∑ i : V, ∑ j : V, G i j = 1)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
        47 * ((Fintype.card S : ℝ) ^ 4 * Real.log (Fintype.card S) *
          (transitionMatrix G * transitionMatrix G).trace *
          (∑ j : V, rowMarginal G j ^ 2)) ^ ((1 : ℝ) / 5) +
          2 * ∑ j : V, rowMarginal G j ^ 2 := by
  have hV_ne : Nonempty V := nonempty_of_sum_eq_one hG_sum
  have hS_ne : Nonempty S := ⟨hρ.nonempty.some hV_ne.some⟩
  have hlog_nn : 0 ≤ Real.log (Fintype.card S) := log_card_nonneg_of_nonempty S
  have htr_nn : 0 ≤ (transitionMatrix G * transitionMatrix G).trace :=
    trace_transitionMatrix_sq_nonneg hG_nn
  have hP_nn : 0 ≤ ∑ j : V, rowMarginal G j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrpow_nn : 0 ≤ ((Fintype.card S : ℝ) ^ 4 * Real.log (Fintype.card S) *
      (transitionMatrix G * transitionMatrix G).trace *
      (∑ j : V, rowMarginal G j ^ 2)) ^ ((1 : ℝ) / 5) :=
    Real.rpow_nonneg (by positivity) _
  obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_general_sharp hG_symm hG_nn hG_sum hρ
  exact ⟨σ, hσ, by linarith⟩

/-- **Brandão–Harrow product-state approximation comparison bound** (Appendix A): under the same
hypotheses as `distinguishable_psa_general`, there exists a globally separable state `σ` with
`∑ i, ∑ j, G i j * distinguishablePairDist ρ σ i j ≤ 14 * (d^4 * ln d * tr(A^2) * ‖π‖₂²)^(1/8) +
‖π‖₂²`. -/
theorem distinguishable_psa_brandao_harrow {G : Matrix V V ℝ} (hG_symm : G.IsSymm)
    (hG_nn : ∀ i j, 0 ≤ G i j) (hG_sum : ∑ i : V, ∑ j : V, G i j = 1)
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
        14 * ((Fintype.card S : ℝ) ^ 4 * Real.log (Fintype.card S) *
          (transitionMatrix G * transitionMatrix G).trace *
          (∑ j : V, rowMarginal G j ^ 2)) ^ ((1 : ℝ) / 8) +
          ∑ j : V, rowMarginal G j ^ 2 := by
  have hV_ne : Nonempty V := nonempty_of_sum_eq_one hG_sum
  have hS_ne : Nonempty S := ⟨hρ.nonempty.some hV_ne.some⟩
  have hlog_nn : 0 ≤ Real.log (Fintype.card S) := log_card_nonneg_of_nonempty S
  have htr_nn : 0 ≤ (transitionMatrix G * transitionMatrix G).trace :=
    trace_transitionMatrix_sq_nonneg hG_nn
  have hP_nn : 0 ≤ ∑ j : V, rowMarginal G j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let X : ℝ := (Fintype.card S : ℝ) ^ 4 * Real.log (Fintype.card S) *
    (transitionMatrix G * transitionMatrix G).trace * (∑ j : V, rowMarginal G j ^ 2)
  have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
  obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_general_sharp hG_symm hG_nn hG_sum hρ
  refine ⟨σ, hσ, ?_⟩
  by_cases hX1 : X ≤ 1
  · rcases eq_or_lt_of_le hX_nn with hX0 | hX_pos
    · have h5 : X ^ ((1 : ℝ) / 5) = 0 := by rw [← hX0, Real.zero_rpow (by norm_num)]
      have h8 : X ^ ((1 : ℝ) / 8) = 0 := by rw [← hX0, Real.zero_rpow (by norm_num)]
      change ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
        14 * X ^ ((1 : ℝ) / 8) + ∑ j : V, rowMarginal G j ^ 2
      change ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
        7 * X ^ ((1 : ℝ) / 5) at hle
      linarith
    · have hexp : X ^ ((1 : ℝ) / 5) ≤ X ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_ge hX_pos hX1 (by norm_num)
      have hr8_nn : 0 ≤ X ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hX_nn _
      change ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
        14 * X ^ ((1 : ℝ) / 8) + ∑ j : V, rowMarginal G j ^ 2
      change ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
        7 * X ^ ((1 : ℝ) / 5) at hle
      linarith
  · push Not at hX1
    have h1_le : (1 : ℝ) ≤ X ^ ((1 : ℝ) / 8) := by
      simpa using Real.rpow_le_rpow (by norm_num) hX1.le (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have hle2 : ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤ 2 := by
      calc ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j
          ≤ ∑ i : V, ∑ j : V, G i j * 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left
                (distinguishablePairDist_le_two hρ hσ.isDensityMatrix i j) (hG_nn i j)
        _ = (∑ i : V, ∑ j : V, G i j) * 2 := by simp_rw [← Finset.sum_mul]
        _ = 2 := by rw [hG_sum, one_mul]
    change ∑ i : V, ∑ j : V, G i j * distinguishablePairDist ρ σ i j ≤
      14 * X ^ ((1 : ℝ) / 8) + ∑ j : V, rowMarginal G j ^ 2
    linarith

end MainMatrixTheorems

/-! ### 5. General Simple Graphs (Corollary 9) -/

section GeneralGraphCorollary
variable {V : Type*} [Fintype V]

/-- Sum of inverse degree products `∑_{e = {u, v} ∈ E(G)} (deg(u) * deg(v))⁻¹` over the
unordered edges of a simple graph `G`. -/
def edgeInvDegSum (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) * (G.degree v : ℝ))⁻¹,
      fun u v ↦ by dsimp only; rw [mul_comm]⟩ e

/-- Definitional expansion of `edgeInvDegSum`. -/
theorem edgeInvDegSum_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeInvDegSum G =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) * (G.degree v : ℝ))⁻¹,
          fun u v ↦ by dsimp only; rw [mul_comm]⟩ e := by
  rw [edgeInvDegSum]

/-- Nonnegativity of `edgeInvDegSum`. -/
theorem edgeInvDegSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ edgeInvDegSum G := by
  rw [edgeInvDegSum_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Handshake identity relating `edgeInvDegSum G` to half the sum over all directed edges (darts)
`(i, j)` with `j ∈ G.neighborFinset i`. -/
theorem edgeInvDegSum_eq_half_dart_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeInvDegSum G =
      (2 : ℝ)⁻¹ * ∑ i : V, ∑ j ∈ G.neighborFinset i,
        ((G.degree i : ℝ) * (G.degree j : ℝ))⁻¹ := by
  classical
  have hprod :
      (∑ i : V, ∑ j ∈ G.neighborFinset i, ((G.degree i : ℝ) * (G.degree j : ℝ))⁻¹) =
        ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter fun q : V × V ↦ G.Adj q.1 q.2,
          ((G.degree q.1 : ℝ) * (G.degree q.2 : ℝ))⁻¹ := by
    let g : V × V → ℝ := fun q ↦
      if G.Adj q.1 q.2 then ((G.degree q.1 : ℝ) * (G.degree q.2 : ℝ))⁻¹ else 0
    have h1 : (∑ i : V, ∑ j ∈ G.neighborFinset i, ((G.degree i : ℝ) * (G.degree j : ℝ))⁻¹) =
        ∑ i : V, ∑ j : V, g (i, j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show G.neighborFinset i = Finset.univ.filter (G.Adj i) by
          ext j; simp [SimpleGraph.mem_neighborFinset], Finset.sum_filter]
    rw [h1, ← Finset.sum_product (Finset.univ : Finset V) (Finset.univ : Finset V) g,
      Finset.sum_filter]
  have htwo :
      (∑ i : V, ∑ j ∈ G.neighborFinset i, ((G.degree i : ℝ) * (G.degree j : ℝ))⁻¹) =
        2 * edgeInvDegSum G := by
    rw [hprod, edgeInvDegSum_def,
      ← Finset.sum_fiberwise_of_maps_to (g := fun q : V × V ↦ s(q.1, q.2)) (t := G.edgeFinset)
        (fun q hq ↦ by simpa [SimpleGraph.mem_edgeFinset] using (Finset.mem_filter.mp hq).2),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have hfib : ((Finset.univ ×ˢ Finset.univ).filter fun q : V × V ↦ G.Adj q.1 q.2).filter
          (fun q ↦ s(q.1, q.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        exact ⟨fun h ↦ h.2, fun h ↦
          ⟨by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [huv, huv.symm], h⟩⟩
      rw [hfib, Finset.sum_pair (fun h ↦ G.ne_of_adj huv (Prod.mk.inj h).1),
        Sym2.lift_mk, mul_comm (G.degree v : ℝ) (G.degree u : ℝ), two_mul]
  rw [htwo]; ring

/-- **Product-state approximation for distinguishable particles on general simple graphs**
(Corollary 9): for any simple graph `G : SimpleGraph V` and multipartite density matrix `ρ`,
there exists a globally separable state `σ` with
`distinguishableEdgeAvg G ρ σ ≤ 47 * (d^4 * ln d * edgeInvDegSum G * ∑_i deg(i)^2 / (4 |E|^2))^(1/5)
+ ∑_i deg(i)^2 / (2 |E|^2)`. -/
theorem distinguishable_psa_general_graph {S : Type*} [DecidableEq V] [Fintype S] [DecidableEq S]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ρ : Matrix (V → S) (V → S) ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ σ : Matrix (V → S) (V → S) ℂ, IsSeparableState σ ∧
      distinguishableEdgeAvg G ρ σ ≤
        47 * ((Fintype.card S : ℝ) ^ 4 * Real.log (Fintype.card S) * edgeInvDegSum G *
          (∑ i : V, (G.degree i : ℝ) ^ 2 / (4 * (G.edgeFinset.card : ℝ) ^ 2))) ^ ((1 : ℝ) / 5) +
          ∑ i : V, (G.degree i : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ) ^ 2) := by
  rcases eq_or_ne G.edgeFinset.card 0 with hE0 | hE_ne
  · have hRHS_nn : 0 ≤ 47 * ((Fintype.card S : ℝ) ^ 4 * Real.log (Fintype.card S) *
          edgeInvDegSum G *
          (∑ i : V, (G.degree i : ℝ) ^ 2 / (4 * (G.edgeFinset.card : ℝ) ^ 2))) ^ ((1 : ℝ) / 5) +
          ∑ i : V, (G.degree i : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ) ^ 2) := by
      have hlog_nn : 0 ≤ Real.log (Fintype.card S) := by
        rcases eq_or_ne (Fintype.card S) 0 with h0 | hne
        · rw [h0, Nat.cast_zero, Real.log_zero]
        · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne))
      have hinv_nn : 0 ≤ edgeInvDegSum G := edgeInvDegSum_nonneg G
      have hsum4_nn : 0 ≤ ∑ i : V, (G.degree i : ℝ) ^ 2 / (4 * (G.edgeFinset.card : ℝ) ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hsum2_nn : 0 ≤ ∑ i : V, (G.degree i : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ) ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      exact add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)) hsum2_nn
    by_cases hV : Nonempty V
    · have hS_ne : Nonempty S := ⟨hρ.nonempty.some hV.some⟩
      let σ₀ : Matrix (V → S) (V → S) ℂ :=
        Matrix.piKronecker fun _ : V ↦ (Fintype.card S : ℝ)⁻¹ • (1 : Matrix S S ℂ)
      have hσ₀_sep : IsSeparableState σ₀ :=
        IsProductState.isSeparableState
          ⟨fun _ ↦ (Fintype.card S : ℝ)⁻¹ • 1,
            fun _ ↦ Matrix.isDensityMatrix_inv_card_smul_one, rfl⟩
      refine ⟨σ₀, hσ₀_sep, ?_⟩
      have h0 : distinguishableEdgeAvg G ρ σ₀ = 0 := by
        rw [distinguishableEdgeAvg_def, hE0, Nat.cast_zero, inv_zero, zero_mul]
      rw [h0]
      exact hRHS_nn
    · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
      exact ⟨ρ, isSeparableState_self_of_isEmpty hEmpty hρ,
        by rw [distinguishableEdgeAvg_same]; exact hRHS_nn⟩
  · have hE_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE_ne)
    have h2E_pos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by positivity
    let W : Matrix V V ℝ :=
      Matrix.of fun i j ↦ if G.Adj i j then (2 * (G.edgeFinset.card : ℝ))⁻¹ else 0
    have hW_symm : W.IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, W, Matrix.of_apply, G.adj_comm]
    have hW_nn : ∀ i j : V, 0 ≤ W i j := fun i j ↦ by
      dsimp only [W]; simp only [Matrix.of_apply]; split_ifs <;> positivity
    have hW_marg : ∀ j : V, rowMarginal W j = (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
      intro j
      rw [rowMarginal_apply]
      calc ∑ i : V, W i j
          = ∑ i : V, if G.Adj j i then (2 * (G.edgeFinset.card : ℝ))⁻¹ else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              simp only [W, Matrix.of_apply, G.adj_comm]
        _ = ∑ _i ∈ G.neighborFinset j, (2 * (G.edgeFinset.card : ℝ))⁻¹ := by
            rw [← Finset.sum_filter, show Finset.univ.filter (G.Adj j) = G.neighborFinset j by
              ext i; simp [SimpleGraph.mem_neighborFinset]]
        _ = (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
              div_eq_mul_inv]
    have hW_sum : ∑ i : V, ∑ j : V, W i j = 1 := by
      have hhs : (∑ j : V, (G.degree j : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      calc ∑ i : V, ∑ j : V, W i j
          = ∑ j : V, ∑ i : V, W i j := Finset.sum_comm
        _ = ∑ j : V, rowMarginal W j :=
            Finset.sum_congr rfl fun j _ ↦ (rowMarginal_apply W j).symm
        _ = ∑ j : V, (G.degree j : ℝ) / (2 * (G.edgeFinset.card : ℝ)) :=
            Finset.sum_congr rfl fun j _ ↦ hW_marg j
        _ = (∑ j : V, (G.degree j : ℝ)) / (2 * (G.edgeFinset.card : ℝ)) := by
            rw [Finset.sum_div]
        _ = 1 := by rw [hhs, div_self h2E_pos.ne']
    have hW_A : ∀ i j : V,
        transitionMatrix W i j = if G.Adj i j then (G.degree j : ℝ)⁻¹ else 0 := by
      intro i j
      rw [transitionMatrix_apply, hW_marg j]
      simp only [W, Matrix.of_apply]
      split_ifs with hadj
      · have hmem : i ∈ G.neighborFinset j := (G.mem_neighborFinset j i).mpr hadj.symm
        have hdeg_pos_nat : 0 < G.degree j := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨i, hmem⟩
        have hdeg_pos : (0 : ℝ) < (G.degree j : ℝ) := Nat.cast_pos.mpr hdeg_pos_nat
        field_simp [h2E_pos.ne', hdeg_pos.ne']
      · rw [zero_div]
    have hW_tr : (transitionMatrix W * transitionMatrix W).trace = 2 * edgeInvDegSum G := by
      rw [edgeInvDegSum_eq_half_dart_sum G, show 2 * ((2 : ℝ)⁻¹ * ∑ i : V,
        ∑ j ∈ G.neighborFinset i, ((G.degree i : ℝ) * (G.degree j : ℝ))⁻¹) =
        ∑ i : V, ∑ j ∈ G.neighborFinset i, ((G.degree i : ℝ) * (G.degree j : ℝ))⁻¹ by ring]
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply,
        show G.neighborFinset i = Finset.univ.filter (G.Adj i) by
          ext j; simp [SimpleGraph.mem_neighborFinset], Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hW_A i j, hW_A j i]
      by_cases hadj : G.Adj i j
      · have hadj' : G.Adj j i := hadj.symm
        simp only [hadj, hadj', ↓reduceIte, mul_inv_rev]
      · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
        simp [hadj, hadj']
    have hW_sq : ∑ j : V, rowMarginal W j ^ 2 =
        ∑ i : V, (G.degree i : ℝ) ^ 2 / (4 * (G.edgeFinset.card : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hW_marg i]; ring
    have hW_avg : ∀ σ : Matrix (V → S) (V → S) ℂ,
        ∑ i : V, ∑ j : V, W i j * distinguishablePairDist ρ σ i j =
          distinguishableEdgeAvg G ρ σ := by
      intro σ
      rw [distinguishableEdgeAvg_eq_dart_avg G ρ σ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, show G.neighborFinset i = Finset.univ.filter (G.Adj i) by
        ext j; simp [SimpleGraph.mem_neighborFinset], Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [W, Matrix.of_apply]
      split_ifs <;> ring
    obtain ⟨σ, hσ, hle⟩ := distinguishable_psa_general_sharp hW_symm hW_nn hW_sum hρ
    rw [hW_avg σ, hW_tr, hW_sq] at hle
    have hV_ne : Nonempty V := nonempty_of_sum_eq_one hW_sum
    have hS_ne : Nonempty S := ⟨hρ.nonempty.some hV_ne.some⟩
    have hlog_nn : 0 ≤ Real.log (Fintype.card S) :=
      Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
    have hinv_nn : 0 ≤ edgeInvDegSum G := edgeInvDegSum_nonneg G
    have hsum4_nn : 0 ≤ ∑ i : V, (G.degree i : ℝ) ^ 2 / (4 * (G.edgeFinset.card : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum2_nn : 0 ≤ ∑ i : V, (G.degree i : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    let Y : ℝ := (Fintype.card S : ℝ) ^ 4 * Real.log (Fintype.card S) * edgeInvDegSum G *
      (∑ i : V, (G.degree i : ℝ) ^ 2 / (4 * (G.edgeFinset.card : ℝ) ^ 2))
    have hY_nn : 0 ≤ Y := by dsimp only [Y]; positivity
    have h2Y : (Fintype.card S : ℝ) ^ 4 * Real.log (Fintype.card S) * (2 * edgeInvDegSum G) *
        (∑ i : V, (G.degree i : ℝ) ^ 2 / (4 * (G.edgeFinset.card : ℝ) ^ 2)) = 2 * Y := by
      dsimp only [Y]; ring
    rw [h2Y, Real.mul_rpow (by norm_num) hY_nn] at hle
    have h2rpow : (2 : ℝ) ^ ((1 : ℝ) / 5) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : ((1 : ℝ) / 5) ≤ 1)
    have hY5_nn : 0 ≤ Y ^ ((1 : ℝ) / 5) := Real.rpow_nonneg hY_nn _
    refine ⟨σ, hσ, ?_⟩
    calc distinguishableEdgeAvg G ρ σ
        ≤ 7 * ((2 : ℝ) ^ ((1 : ℝ) / 5) * Y ^ ((1 : ℝ) / 5)) := hle
      _ ≤ 7 * (2 * Y ^ ((1 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2rpow hY5_nn) (by norm_num)
      _ ≤ 47 * Y ^ ((1 : ℝ) / 5) +
            ∑ i : V, (G.degree i : ℝ) ^ 2 / (2 * (G.edgeFinset.card : ℝ) ^ 2) := by
          linarith

end GeneralGraphCorollary

end Papers.arxiv_2410_08322
