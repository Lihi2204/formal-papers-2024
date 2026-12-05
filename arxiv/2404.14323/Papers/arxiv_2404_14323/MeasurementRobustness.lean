module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiping Liu, Chengkai Zhu, Hua-Lei Yin, Xin
   Wang, "Quantum Coherence and Distinguishability as Complementary Resources: A
   Resource-Theoretic Perspective from Wave-Particle Duality", arXiv:2404.14323 (v1),
   https://arxiv.org/abs/2404.14323, DOI: https://doi.org/10.1103/PhysRevA.111.062215. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14323.Discrimination

import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Ancilla-Assistance Invariance and Robustness of Incoherent Measurements

Formalization of ancilla-assistance invariance for incoherent POVM, DIO, and SIO quantum state
discrimination, the robustness of incoherent measurements $\mathcal{R}_{\mathcal{M}_{\mathcal{I}}}$
quantifying the maximal operational advantage of unrestricted (IO/MIO) measurements over incoherent
(SIO/DIO) measurements, its dimension bounds and faithfulness, and the strict operational gap
between DIO/SIO and IO/MIO in minimum-error state discrimination.

## Main declarations

- `Papers.arxiv_2404_14323.incoherentPovmSuccessProb_tensorAncilla`,
  `Papers.arxiv_2404_14323.dioChannelSuccessProb_tensorAncilla`,
  `Papers.arxiv_2404_14323.sioChannelSuccessProb_tensorAncilla`,
  `Papers.arxiv_2404_14323.bipartiteDioChannelSuccessProb_tensorAncilla`,
  `Papers.arxiv_2404_14323.bipartiteSioChannelSuccessProb_tensorAncilla`
- `Papers.arxiv_2404_14323.one_div_card_le_incoherentPovmSuccessProb`,
  `Papers.arxiv_2404_14323.incoherentPovmSuccessProb_pos`,
  `Papers.arxiv_2404_14323.povmDiscProb_le_card_mul_incoherentPovmSuccessProb`
- `Papers.arxiv_2404_14323.incoherentMeasurementRobustness`,
  `Papers.arxiv_2404_14323.incoherentMeasurementRobustness_nonneg`,
  `Papers.arxiv_2404_14323.incoherentMeasurementRobustness_le_card_sub_one`,
  `Papers.arxiv_2404_14323.incoherentMeasurementRobustness_pos_iff`,
  `Papers.arxiv_2404_14323.incoherentMeasurementRobustness_eq_zero_iff`
- `Papers.arxiv_2404_14323.exists_ensemble_dioSuccessProb_lt_ioSuccessProb`

## Source correspondence

- `Main.tex` (`arXiv:2404.14323v1`), Section III (Proposition 2
  `\label{prop:QSD_cost}`, lines 484–490) and Appendix C (`\label{appendix: coherence_qsd}`,
  Proposition 2 `\label{Prop: POVM_DIO_Cost}` and Remark 1, lines 780–808).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder
open QuantumInformation

namespace Papers.arxiv_2404_14323

/-! ### 1. Ancilla-assistance invariance under incoherent measurements, DIO, and SIO -/

section AncillaInvariance

/-- For positive semidefinite `σ` and diagonal positive semidefinite `M`, the real part of
`trace (σ * M)` reduces to the inner product of their real diagonals. -/
theorem trace_mul_incoherent_re {d : Type*} [Fintype d] [DecidableEq d]
    {σ M : CStarMatrix d d ℂ} (hσ : 0 ≤ σ) (hM : 0 ≤ M) (hdiag : dephasingChannel d M = M) :
    (CStarMatrix.trace (σ * M)).re = ∑ x : d, (σ x x).re * (M x x).re := by
  have htr : CStarMatrix.trace (σ * M) = ∑ x : d, σ x x * M x x := by
    rw [← hdiag, CStarMatrix.trace_def, Matrix.trace]
    simp only [CStarMatrix.ofMatrix_symm_apply, Matrix.diag_apply, CStarMatrix.mul_apply,
      dephasingChannel_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.mul_re, diag_im_eq_zero_of_nonneg hσ x, diag_im_eq_zero_of_nonneg hM x,
    mul_zero, sub_zero]

private def mkIncoherentObservable {d κ : Type*} [Fintype d] [Fintype κ] [DecidableEq d]
    (w : κ → d → ℝ) (hw_nn : ∀ q x, 0 ≤ w q x) (hw_sum : ∀ x, ∑ q, w q x = 1) :
    QuantumObservable d κ :=
  QuantumObservable.mk (fun q ↦ ∑ x : d, (w q x : ℂ) • CStarMatrix.stdBasis x x)
    (fun q ↦ Finset.sum_nonneg fun x _ ↦ by
      change 0 ≤ w q x • CStarMatrix.stdBasis x x
      exact smul_nonneg (hw_nn q x) (CStarMatrix.stdBasis_diag_nonneg x))
    (by rw [Finset.sum_comm]
        have hsmul (x : d) : (∑ q : κ, (w q x : ℂ) • CStarMatrix.stdBasis x x) =
            CStarMatrix.stdBasis x x := by
          rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw_sum x, Complex.ofReal_one, one_smul]
        simp_rw [hsmul, ← CStarMatrix.one_eq_sum_stdBasis])

private lemma isIncoherentObservable_mkIncoherentObservable {d κ : Type*}
    [Fintype d] [Fintype κ] [DecidableEq d] (w : κ → d → ℝ)
    (hw_nn : ∀ q x, 0 ≤ w q x) (hw_sum : ∀ x, ∑ q, w q x = 1) :
    IsIncoherentObservable (mkIncoherentObservable w hw_nn hw_sum) := fun q ↦ by
  simp only [mkIncoherentObservable, QuantumObservable.mk_apply, map_sum, map_smul,
    dephasingChannel_stdBasis, ↓reduceIte]

private lemma mkIncoherentObservable_diag_re {d κ : Type*}
    [Fintype d] [Fintype κ] [DecidableEq d] (w : κ → d → ℝ)
    (hw_nn : ∀ q x, 0 ≤ w q x) (hw_sum : ∀ x, ∑ q, w q x = 1) (q : κ) (x : d) :
    (mkIncoherentObservable w hw_nn hw_sum q x x).re = w q x := by
  simp only [mkIncoherentObservable, QuantumObservable.mk_apply, CStarMatrix.sum_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [hyx]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Assistance by any ancillary density matrix $\tau$ leaves `incoherentPovmSuccessProb`
unchanged. -/
theorem incoherentPovmSuccessProb_tensorAncilla {n κ m : Type*}
    [Fintype n] [Fintype κ] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Ω : StateEnsemble n κ) (τ : CStarMatrix m m ℂ) (hτ : CStarMatrix.IsDensityMatrix τ) :
    incoherentPovmSuccessProb (Ω.tensorAncilla τ hτ) = incoherentPovmSuccessProb Ω := by
  have htr_τ : ∑ b : m, (τ b b).re = 1 := by
    simpa [CStarMatrix.trace_def, Matrix.trace, Complex.re_sum] using
      congrArg Complex.re hτ.trace_eq_one
  have hdiag_kron (j : κ) (i : n) (b : m) :
      (((Ω.tensorAncilla τ hτ).state j) (i, b) (i, b)).re = (Ω.state j i i).re * (τ b b).re := by
    change (Ω.state j i i * τ b b).re = _
    rw [Complex.mul_re, diag_im_eq_zero_of_nonneg (Ω.isDensityMatrix j).nonneg i,
      diag_im_eq_zero_of_nonneg hτ.nonneg b, mul_zero, sub_zero]
  refine congrArg sSup (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨E, hE, rfl⟩
    let w (q : κ) (i : n) : ℝ := ∑ b : m, (E q (i, b) (i, b)).re * (τ b b).re
    have hw_nn (q : κ) (i : n) : 0 ≤ w q i :=
      Finset.sum_nonneg fun b _ ↦ mul_nonneg (diag_re_nonneg_of_nonneg (E.nonneg q) (i, b))
        (diag_re_nonneg_of_nonneg hτ.nonneg b)
    have hw_sum (i : n) : ∑ q : κ, w q i = 1 := by
      dsimp [w]; rw [Finset.sum_comm]
      have hq_sum (b : m) : ∑ q : κ, (E q (i, b) (i, b)).re = 1 := by
        simpa [CStarMatrix.sum_apply, Complex.re_sum] using
          congrArg (fun M : CStarMatrix (n × m) (n × m) ℂ ↦ (M (i, b) (i, b)).re) E.sum_eq_one
      simp_rw [← Finset.sum_mul, hq_sum, one_mul]; exact htr_τ
    let E' := mkIncoherentObservable w hw_nn hw_sum
    have hE'_inc := isIncoherentObservable_mkIncoherentObservable w hw_nn hw_sum
    refine ⟨E', hE'_inc, ?_⟩
    rw [povmDiscProb_def, povmDiscProb_def]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (Ω.prob j * ·) ?_
    rw [trace_mul_incoherent_re ((Ω.tensorAncilla τ hτ).isDensityMatrix j).nonneg (E.nonneg j)
      (hE j), trace_mul_incoherent_re (Ω.isDensityMatrix j).nonneg (E'.nonneg j) (hE'_inc j),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mkIncoherentObservable_diag_re]; dsimp only [w]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hdiag_kron]; ring
  · rintro _ ⟨F, hF, rfl⟩
    let w (q : κ) (p : n × m) : ℝ := (F q p.1 p.1).re
    have hw_nn (q : κ) (p : n × m) : 0 ≤ w q p := diag_re_nonneg_of_nonneg (F.nonneg q) p.1
    have hw_sum (p : n × m) : ∑ q : κ, w q p = 1 := by
      simpa [w, CStarMatrix.sum_apply, Complex.re_sum] using
        congrArg (fun M : CStarMatrix n n ℂ ↦ (M p.1 p.1).re) F.sum_eq_one
    let F_ext := mkIncoherentObservable w hw_nn hw_sum
    have hF_ext_inc := isIncoherentObservable_mkIncoherentObservable w hw_nn hw_sum
    refine ⟨F_ext, hF_ext_inc, ?_⟩
    rw [povmDiscProb_def, povmDiscProb_def]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (Ω.prob j * ·) ?_
    rw [trace_mul_incoherent_re ((Ω.tensorAncilla τ hτ).isDensityMatrix j).nonneg (F_ext.nonneg j)
      (hF_ext_inc j), trace_mul_incoherent_re (Ω.isDensityMatrix j).nonneg (F.nonneg j) (hF j),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb_eq : (∑ b : m, (((Ω.tensorAncilla τ hτ).state j) (i, b) (i, b)).re *
        (F_ext j (i, b) (i, b)).re) =
        (Ω.state j i i).re * (F j i i).re * ∑ b : m, (τ b b).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hdiag_kron, mkIncoherentObservable_diag_re]; dsimp only [w]; ring
    rw [hb_eq, htr_τ, mul_one]

/-- Assistance by any ancillary density matrix $\tau$ leaves optimal DIO discrimination
unchanged. -/
theorem dioChannelSuccessProb_tensorAncilla {n κ m : Type*}
    [Fintype n] [Fintype κ] [Fintype m] [DecidableEq n] [DecidableEq κ] [DecidableEq m]
    (Ω : StateEnsemble n κ) (τ : CStarMatrix m m ℂ) (hτ : CStarMatrix.IsDensityMatrix τ) :
    freeChannelSuccessProb (Ω.tensorAncilla τ hτ) { Φ | IsDIO Φ } =
      freeChannelSuccessProb Ω { Φ | IsDIO Φ } := by
  rw [dioChannelSuccessProb_eq_incoherentPovmSuccessProb,
    dioChannelSuccessProb_eq_incoherentPovmSuccessProb, incoherentPovmSuccessProb_tensorAncilla]

/-- Assistance by any ancillary density matrix $\tau$ leaves optimal SIO discrimination
unchanged. -/
theorem sioChannelSuccessProb_tensorAncilla {n κ m : Type*}
    [Fintype n] [Fintype κ] [Fintype m] [DecidableEq n] [DecidableEq κ] [DecidableEq m]
    (Ω : StateEnsemble n κ) (τ : CStarMatrix m m ℂ) (hτ : CStarMatrix.IsDensityMatrix τ) :
    freeChannelSuccessProb (Ω.tensorAncilla τ hτ) { Φ | IsSIO Φ } =
      freeChannelSuccessProb Ω { Φ | IsSIO Φ } := by
  rw [sioChannelSuccessProb_eq_incoherentPovmSuccessProb,
    sioChannelSuccessProb_eq_incoherentPovmSuccessProb, incoherentPovmSuccessProb_tensorAncilla]

/-- Assistance by any ancillary density matrix $\tau$ leaves bipartite optimal DIO discrimination
unchanged. -/
theorem bipartiteDioChannelSuccessProb_tensorAncilla {n κ m : Type*}
    [Fintype n] [Fintype κ] [Fintype m] [DecidableEq n] [DecidableEq κ] [DecidableEq m]
    (Ω : StateEnsemble n κ) (τ : CStarMatrix m m ℂ) (hτ : CStarMatrix.IsDensityMatrix τ) :
    bipartiteFreeChannelSuccessProb (Ω.tensorAncilla τ hτ) { Φ | IsDIO Φ } =
      bipartiteFreeChannelSuccessProb Ω { Φ | IsDIO Φ } := by
  rw [bipartiteDioChannelSuccessProb_eq_incoherentPovmSuccessProb,
    bipartiteDioChannelSuccessProb_eq_incoherentPovmSuccessProb,
    incoherentPovmSuccessProb_tensorAncilla]

/-- Assistance by any ancillary density matrix $\tau$ leaves bipartite optimal SIO discrimination
unchanged. -/
theorem bipartiteSioChannelSuccessProb_tensorAncilla {n κ m : Type*}
    [Fintype n] [Fintype κ] [Fintype m] [DecidableEq n] [DecidableEq κ] [DecidableEq m]
    (Ω : StateEnsemble n κ) (τ : CStarMatrix m m ℂ) (hτ : CStarMatrix.IsDensityMatrix τ) :
    bipartiteFreeChannelSuccessProb (Ω.tensorAncilla τ hτ) { Φ | IsSIO Φ } =
      bipartiteFreeChannelSuccessProb Ω { Φ | IsSIO Φ } := by
  rw [bipartiteSioChannelSuccessProb_eq_incoherentPovmSuccessProb,
    bipartiteSioChannelSuccessProb_eq_incoherentPovmSuccessProb,
    incoherentPovmSuccessProb_tensorAncilla]

end AncillaInvariance

/-! ### 2. Robustness of incoherent measurements -/

section MeasurementRobustness

private lemma trace_mul_re_nonneg_of_nonneg {d : Type*} [Fintype d]
    {A B : CStarMatrix d d ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ (CStarMatrix.trace (A * B)).re := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  have htr : CStarMatrix.trace ((star S * S) * (star R * R)) =
      CStarMatrix.trace (star (R * star S) * (R * star S)) := by
    rw [mul_assoc (star S) S (star R * R), CStarMatrix.trace_mul_comm (star S),
      star_mul, star_star]
    simp only [mul_assoc]
  rw [htr]
  exact (trace_re_nonneg_of_nonneg (star_mul_self_nonneg (R * star S))).1

private lemma bddAbove_incoherentPovmSet {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) :
    BddAbove { p : ℝ | ∃ E : QuantumObservable n κ,
      IsIncoherentObservable E ∧ p = povmDiscProb Ω E } :=
  ⟨1, by rintro _ ⟨E, _, rfl⟩; exact (povmDiscProb_mem_Icc Ω E).2⟩

private lemma nonempty_incoherentPovmSet {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) :
    { p : ℝ | ∃ E : QuantumObservable n κ,
      IsIncoherentObservable E ∧ p = povmDiscProb Ω E }.Nonempty :=
  ⟨_, QuantumObservable.trivial n Ω.prob Ω.prob_nonneg Ω.sum_prob_eq_one,
    isIncoherentObservable_trivial n Ω.prob Ω.prob_nonneg Ω.sum_prob_eq_one, rfl⟩

/-- Uniform random guessing gives an incoherent POVM lower bound
$1 / |\kappa| \le P_{\mathrm{suc}, \mathcal{M}_{\mathcal{I}}}(\Omega)$. -/
theorem one_div_card_le_incoherentPovmSuccessProb {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] (Ω : StateEnsemble n κ) :
    1 / (Fintype.card κ : ℝ) ≤ incoherentPovmSuccessProb Ω := by
  have := Ω.nonempty_index
  let w : κ → n → ℝ := fun _ _ ↦ 1 / (Fintype.card κ : ℝ)
  have hw_nn (q : κ) (x : n) : 0 ≤ w q x := by positivity
  have hw_sum (x : n) : ∑ q : κ, w q x = 1 := by simp [w, div_eq_inv_mul]
  let N := mkIncoherentObservable w hw_nn hw_sum
  have hN_inc := isIncoherentObservable_mkIncoherentObservable w hw_nn hw_sum
  have hval : povmDiscProb Ω N = 1 / (Fintype.card κ : ℝ) := by
    rw [povmDiscProb_def]
    have htr_j (j : κ) : (CStarMatrix.trace (Ω.state j * N j)).re = 1 / (Fintype.card κ : ℝ) := by
      rw [trace_mul_incoherent_re (Ω.isDensityMatrix j).nonneg (N.nonneg j) (hN_inc j)]
      have hsum_eq : (∑ x : n, (Ω.state j x x).re * (N j x x).re) =
          (∑ x : n, (Ω.state j x x).re) * (1 / (Fintype.card κ : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [mkIncoherentObservable_diag_re]
      have hdiag1 : ∑ x : n, (Ω.state j x x).re = 1 := by
        simpa [CStarMatrix.trace_def, Matrix.trace, Complex.re_sum] using
          congrArg Complex.re (Ω.isDensityMatrix j).trace_eq_one
      rw [hsum_eq, hdiag1, one_mul]
    simp_rw [htr_j, ← Finset.sum_mul, Ω.sum_prob_eq_one, one_mul]
  rw [← hval]
  exact le_csSup (bddAbove_incoherentPovmSet Ω) ⟨N, hN_inc, rfl⟩

/-- Optimal incoherent POVM discrimination probability is strictly positive. -/
theorem incoherentPovmSuccessProb_pos {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (Ω : StateEnsemble n κ) : 0 < incoherentPovmSuccessProb Ω := by
  have := Ω.nonempty_index
  have hk_pos : (0 : ℝ) < 1 / (Fintype.card κ : ℝ) :=
    div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  exact hk_pos.trans_le (one_div_card_le_incoherentPovmSuccessProb Ω)

/-- Optimal incoherent POVM discrimination probability is at most `povmSuccessProb Ω`. -/
theorem incoherentPovmSuccessProb_le_povmSuccessProb {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] (Ω : StateEnsemble n κ) :
    incoherentPovmSuccessProb Ω ≤ povmSuccessProb Ω :=
  csSup_le (nonempty_incoherentPovmSet Ω) fun _ ⟨E, _, hE⟩ ↦
    hE ▸ le_csSup (bddAbove_range_povmDiscProb Ω).2 ⟨E, rfl⟩

/-- Diagonal domination bounds any POVM discrimination probability by `|n|` times the optimal
incoherent POVM discrimination probability. -/
theorem povmDiscProb_le_card_mul_incoherentPovmSuccessProb {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] (Ω : StateEnsemble n κ) (M : QuantumObservable n κ) :
    povmDiscProb Ω M ≤ (Fintype.card n : ℝ) * incoherentPovmSuccessProb Ω := by
  let M_inc : QuantumObservable n κ :=
    QuantumObservable.mk (fun q ↦ dephasingChannel n (M q))
      (fun q ↦ _root_.map_nonneg (dephasingChannel n) (M.nonneg q))
      (by rw [← map_sum, M.sum_eq_one]
          ext a b; by_cases hab : a = b <;>
            simp [dephasingChannel_apply, CStarMatrix.one_apply, hab])
  have hM_inc : IsIncoherentObservable M_inc := fun _ ↦ dephasingChannel_dephasingChannel _
  have hterm (j : κ) : (CStarMatrix.trace (Ω.state j * M j)).re ≤
      (Fintype.card n : ℝ) * (CStarMatrix.trace (Ω.state j * M_inc j)).re := by
    have hdom := sub_nonneg.mpr (le_card_smul_dephasingChannel_of_nonneg
      (Ω.isDensityMatrix j).nonneg)
    have hnn := trace_mul_re_nonneg_of_nonneg hdom (M.nonneg j)
    rw [sub_mul, trace_sub, smul_mul_assoc, trace_real_smul, ← trace_mul_dephasingChannel] at hnn
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hnn
    dsimp only [M_inc, QuantumObservable.mk_apply]
    linarith
  calc povmDiscProb Ω M
      ≤ ∑ j : κ, Ω.prob j *
          ((Fintype.card n : ℝ) * (CStarMatrix.trace (Ω.state j * M_inc j)).re) := by
        rw [povmDiscProb_def]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j) (Ω.prob_nonneg j)
    _ = (Fintype.card n : ℝ) * povmDiscProb Ω M_inc := by
        rw [povmDiscProb_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (Fintype.card n : ℝ) * incoherentPovmSuccessProb Ω :=
        mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_incoherentPovmSet Ω) ⟨M_inc, hM_inc, rfl⟩) (Nat.cast_nonneg _)

/-- Optimal unrestricted POVM discrimination probability is at most `|n|` times
`incoherentPovmSuccessProb Ω`. -/
theorem povmSuccessProb_le_card_mul_incoherentPovmSuccessProb {n κ : Type*}
    [Fintype n] [Fintype κ] [DecidableEq n] (Ω : StateEnsemble n κ) :
    povmSuccessProb Ω ≤ (Fintype.card n : ℝ) * incoherentPovmSuccessProb Ω :=
  csSup_le (bddAbove_range_povmDiscProb Ω).1 <| by
    rintro _ ⟨M, rfl⟩; exact povmDiscProb_le_card_mul_incoherentPovmSuccessProb Ω M

/-- Robustness for incoherent measurements
$$\mathcal{R}_{\mathcal{M}_{\mathcal{I}}}(M) =
\sup_{\Omega_0} \frac{p_{\mathrm{suc}}(\Omega_0, M)}
{P_{\mathrm{suc}, \mathcal{M}_{\mathcal{I}}}(\Omega_0)} - 1,$$
quantifying the maximal discrimination advantage of POVM `M` over all incoherent POVMs. -/
def incoherentMeasurementRobustness {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (M : QuantumObservable n κ) : ℝ :=
  sSup { r : ℝ | ∃ Ω : StateEnsemble n κ,
    r = povmDiscProb Ω M / incoherentPovmSuccessProb Ω } - 1

/-- Definitional unfolding of `incoherentMeasurementRobustness`. -/
theorem incoherentMeasurementRobustness_def {n κ : Type*} [Fintype n] [Fintype κ] [DecidableEq n]
    (M : QuantumObservable n κ) :
    incoherentMeasurementRobustness M =
      sSup { r : ℝ | ∃ Ω : StateEnsemble n κ,
        r = povmDiscProb Ω M / incoherentPovmSuccessProb Ω } - 1 := rfl

private lemma bddAbove_measurementRobustnessRatioSet {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] (M : QuantumObservable n κ) :
    BddAbove { r : ℝ | ∃ Ω : StateEnsemble n κ,
      r = povmDiscProb Ω M / incoherentPovmSuccessProb Ω } :=
  ⟨Fintype.card n, by
    rintro _ ⟨Ω, rfl⟩
    exact (div_le_iff₀ (incoherentPovmSuccessProb_pos Ω)).mpr
      (povmDiscProb_le_card_mul_incoherentPovmSuccessProb Ω M)⟩

private lemma constantBasisEnsemble_povmDiscProb {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [Nonempty κ] (i₀ : n) :
    ∃ Ω₀ : StateEnsemble n κ,
      (∀ E : QuantumObservable n κ, povmDiscProb Ω₀ E = 1 / (Fintype.card κ : ℝ)) ∧
      incoherentPovmSuccessProb Ω₀ = 1 / (Fintype.card κ : ℝ) := by
  let Ω₀ : StateEnsemble n κ :=
    ⟨fun _ ↦ 1 / (Fintype.card κ : ℝ), fun _ ↦ CStarMatrix.stdBasis i₀ i₀,
     fun _ ↦ by positivity, by simp [div_eq_inv_mul],
     fun _ ↦ CStarMatrix.isDensityMatrix_pure_stdBasis i₀⟩
  have hdisc (E : QuantumObservable n κ) : povmDiscProb Ω₀ E = 1 / (Fintype.card κ : ℝ) := by
    rw [povmDiscProb_def]; dsimp only [Ω₀]
    simp_rw [CStarMatrix.trace_stdBasis_mul, ← Finset.mul_sum, ← Complex.re_sum]
    have hsum1 : ∑ j : κ, E j i₀ i₀ = 1 := by
      simpa [CStarMatrix.sum_apply, CStarMatrix.one_apply] using
        congrArg (fun X : CStarMatrix n n ℂ ↦ X i₀ i₀) E.sum_eq_one
    rw [hsum1, Complex.one_re, mul_one]
  refine ⟨Ω₀, hdisc, le_antisymm ?_ (one_div_card_le_incoherentPovmSuccessProb Ω₀)⟩
  exact csSup_le (nonempty_incoherentPovmSet Ω₀) (by rintro _ ⟨E, _, rfl⟩; rw [hdisc E])

/-- Nonnegativity: $0 \le \mathcal{R}_{\mathcal{M}_{\mathcal{I}}}(M)$ for every POVM `M`. -/
theorem incoherentMeasurementRobustness_nonneg {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [Nonempty n] [Nonempty κ] (M : QuantumObservable n κ) :
    0 ≤ incoherentMeasurementRobustness M := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  obtain ⟨Ω₀, hdisc, hinc⟩ := constantBasisEnsemble_povmDiscProb (κ := κ) i₀
  have hk_pos : (0 : ℝ) < 1 / (Fintype.card κ : ℝ) :=
    div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have h1 : (1 : ℝ) ≤ sSup { r : ℝ | ∃ Ω : StateEnsemble n κ,
      r = povmDiscProb Ω M / incoherentPovmSuccessProb Ω } :=
    le_csSup (bddAbove_measurementRobustnessRatioSet M)
      ⟨Ω₀, by rw [hdisc M, hinc, div_self (ne_of_gt hk_pos)]⟩
  rw [incoherentMeasurementRobustness_def]; linarith

/-- Dimension upper bound: $\mathcal{R}_{\mathcal{M}_{\mathcal{I}}}(M) \le |n| - 1$. -/
theorem incoherentMeasurementRobustness_le_card_sub_one {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [Nonempty n] [Nonempty κ] (M : QuantumObservable n κ) :
    incoherentMeasurementRobustness M ≤ (Fintype.card n : ℝ) - 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  obtain ⟨Ω₀, _, _⟩ := constantBasisEnsemble_povmDiscProb (κ := κ) i₀
  have hle : sSup { r : ℝ | ∃ Ω : StateEnsemble n κ,
      r = povmDiscProb Ω M / incoherentPovmSuccessProb Ω } ≤ Fintype.card n :=
    csSup_le ⟨_, ⟨Ω₀, rfl⟩⟩ fun _ ⟨Ω, hΩ⟩ ↦ hΩ ▸
      (div_le_iff₀ (incoherentPovmSuccessProb_pos Ω)).mpr
        (povmDiscProb_le_card_mul_incoherentPovmSuccessProb Ω M)
  rw [incoherentMeasurementRobustness_def]; linarith

/-- Every incoherent POVM has zero measurement robustness. -/
theorem incoherentMeasurementRobustness_eq_zero_of_isIncoherentObservable {n κ : Type*}
    [Fintype n] [Fintype κ] [DecidableEq n] [Nonempty n] [Nonempty κ]
    {M : QuantumObservable n κ} (hM : IsIncoherentObservable M) :
    incoherentMeasurementRobustness M = 0 := by
  refine le_antisymm ?_ (incoherentMeasurementRobustness_nonneg M)
  obtain ⟨i₀⟩ := ‹Nonempty n›
  obtain ⟨Ω₀, _, _⟩ := constantBasisEnsemble_povmDiscProb (κ := κ) i₀
  have hle1 : sSup { r : ℝ | ∃ Ω : StateEnsemble n κ,
      r = povmDiscProb Ω M / incoherentPovmSuccessProb Ω } ≤ 1 :=
    csSup_le ⟨_, ⟨Ω₀, rfl⟩⟩ fun _ ⟨Ω, hΩ⟩ ↦ hΩ ▸
      (div_le_one (incoherentPovmSuccessProb_pos Ω)).mpr
        (le_csSup (bddAbove_incoherentPovmSet Ω) ⟨M, hM, rfl⟩)
  rw [incoherentMeasurementRobustness_def]; linarith

/-- Every POVM that is not incoherent has strictly positive measurement robustness, witnessed by an
explicit state ensemble achieving ratio strictly greater than `1`. -/
theorem incoherentMeasurementRobustness_pos_of_not_isIncoherentObservable {n κ : Type*}
    [Fintype n] [Fintype κ] [DecidableEq n] [Nonempty κ]
    {M : QuantumObservable n κ} (hM : ¬ IsIncoherentObservable M) :
    0 < incoherentMeasurementRobustness M := by
  classical
  have hex : ∃ (q₀ : κ) (i j : n), i ≠ j ∧ M q₀ i j ≠ 0 := by
    by_contra h
    apply hM; intro q; ext i j
    rw [dephasingChannel_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      by_contra hne; exact h ⟨q, i, j, hij, Ne.symm hne⟩
  obtain ⟨q₀, i, j, hij, hz⟩ := hex
  set z : ℂ := M q₀ i j
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set w : ℂ := star z / (‖z‖ : ℂ)
  have hw_norm : ‖w‖ = 1 := by simp [w, div_self (ne_of_gt hnorm_pos)]
  have hw_unit : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm, one_pow,
      Complex.ofReal_one]
  have hpsd := CStarMatrix.nonneg_iff_posSemidef.mp (M.nonneg q₀)
  have hji : M q₀ j i = star z := by simpa [z] using congrArg star (hpsd.isHermitian.apply i j)
  have hwz : w * z = (‖z‖ : ℂ) := by
    dsimp [w]
    rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) z) z, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos))]
  have hsw_ji : star w * M q₀ j i = (‖z‖ : ℂ) := by
    rw [hji, ← star_mul, mul_comm z w, hwz, Complex.star_def, Complex.conj_ofReal]
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc_sq : c * c = 1 / 2 := by
    have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [c]; field_simp; linarith
  have hc_sq_c : (c : ℂ) * (c : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, hc_sq]; norm_num
  let δi (a : n) : ℂ := if a = i then 1 else 0
  let δj (a : n) : ℂ := if a = j then 1 else 0
  let ψ (u : ℂ) (a : n) : ℂ := (c : ℂ) * (δi a + u * δj a)
  have hψ_unit (u : ℂ) (hu : u * star u = 1) : ∑ a : n, ψ u a * star (ψ u a) = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ a ∈ (Finset.univ.erase i).erase j, ψ u a * star (ψ u a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have haj : a ≠ j := (Finset.mem_erase.mp ha).1
        have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        simp [ψ, δi, δj, hai, haj]
    rw [hrest, add_zero]
    simp only [ψ, δi, δj, ↓reduceIte, hij, hij.symm, mul_zero, add_zero, zero_add,
      star_mul, map_one, Complex.star_def, Complex.conj_ofReal]
    have hu' : u * (starRingEnd ℂ) u = 1 := hu
    calc _ = ((c : ℂ) * (c : ℂ)) * (1 + u * (starRingEnd ℂ) u) := by ring
      _ = 1 := by rw [hc_sq_c, hu']; norm_num
  let ρp := CStarMatrix.pureState (ψ w)
  let ρm := CStarMatrix.pureState (ψ (-w))
  have hρp : CStarMatrix.IsDensityMatrix ρp :=
    CStarMatrix.isDensityMatrix_pureState (hψ_unit w hw_unit)
  have hρm : CStarMatrix.IsDensityMatrix ρm :=
    CStarMatrix.isDensityMatrix_pureState (hψ_unit (-w) (by simpa using hw_unit))
  have hdeph_eq : dephasingChannel n ρp = dephasingChannel n ρm := by
    ext a b; rw [dephasingChannel_apply, dephasingChannel_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, ρp, ρm, CStarMatrix.pureState_apply, ψ, δi, δj]
      by_cases hai : a = i
      · subst hai; simp [hij]
      · by_cases haj : a = j
        · subst haj; simp [hai]
        · simp [hai, haj]
    · simp [hab]
  have hdiff : ρp - ρm = star w • CStarMatrix.stdBasis i j + w • CStarMatrix.stdBasis j i := by
    ext a b
    have hsi : star (δi b) = δi b := by dsimp [δi]; split_ifs <;> simp
    have hsj : star (δj b) = δj b := by dsimp [δj]; split_ifs <;> simp
    have hprod_ij : δi a * δj b = (CStarMatrix.stdBasis i j : CStarMatrix n n ℂ) a b := by
      dsimp only [δi, δj]; rw [CStarMatrix.stdBasis_apply]
      by_cases ha : a = i <;> by_cases hb : b = j
      · subst ha hb; simp
      · subst ha; simp [hb, Ne.symm hb]
      · simp [ha, Ne.symm ha]
      · simp [ha, Ne.symm ha]
    have hprod_ji : δj a * δi b = (CStarMatrix.stdBasis j i : CStarMatrix n n ℂ) a b := by
      dsimp only [δi, δj]; rw [CStarMatrix.stdBasis_apply]
      by_cases ha : a = j <;> by_cases hb : b = i
      · subst ha hb; simp
      · subst ha; simp [hb, Ne.symm hb]
      · simp [ha, Ne.symm ha]
      · simp [ha, Ne.symm ha]
    simp only [CStarMatrix.sub_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, smul_eq_mul,
      ρp, ρm, CStarMatrix.pureState_apply, ψ, star_mul, star_add, star_neg, hsi, hsj,
      ← hprod_ij, ← hprod_ji]
    have hc_star : star (c : ℂ) = (c : ℂ) := by simp
    rw [hc_star]
    calc _ = (2 * ((c : ℂ) * (c : ℂ))) * (star w * (δi a * δj b) + w * (δj a * δi b)) := by ring
      _ = star w * (δi a * δj b) + w * (δj a * δi b) := by rw [hc_sq_c]; ring
  have hk_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let Ω_wit : StateEnsemble n κ :=
    ⟨fun _ ↦ 1 / (Fintype.card κ : ℝ), fun q ↦ if q = q₀ then ρp else ρm,
     fun _ ↦ by positivity, by simp [div_eq_inv_mul],
     fun q ↦ by
       by_cases hq : q = q₀
       · subst hq; simpa using hρp
       · simp only [hq, ↓reduceIte]; exact hρm⟩
  have hinc_val : incoherentPovmSuccessProb Ω_wit = 1 / (Fintype.card κ : ℝ) := by
    refine le_antisymm ?_ (one_div_card_le_incoherentPovmSuccessProb Ω_wit)
    refine csSup_le (nonempty_incoherentPovmSet Ω_wit) ?_
    rintro _ ⟨N, hN, rfl⟩
    have hdeph_q (q : κ) : dephasingChannel n (Ω_wit.state q) = dephasingChannel n ρm := by
      dsimp [Ω_wit]; by_cases hq : q = q₀ <;> simp [hq, hdeph_eq]
    have hN_disc : povmDiscProb Ω_wit N = 1 / (Fintype.card κ : ℝ) := by
      rw [povmDiscProb_def]
      have hterm (q : κ) : CStarMatrix.trace (Ω_wit.state q * N q) =
          CStarMatrix.trace (dephasingChannel n ρm * N q) := by
        rw [← hN q, trace_mul_dephasingChannel, hdeph_q q, hN q]
      simp_rw [hterm, show Ω_wit.prob = fun _ ↦ 1 / (Fintype.card κ : ℝ) from rfl,
        ← Finset.mul_sum, ← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, N.sum_eq_one, mul_one,
        (dephasingChannel n).trace_map ρm, hρm.trace_eq_one, Complex.one_re, mul_one]
    linarith
  have hM_disc : povmDiscProb Ω_wit M = (1 / (Fintype.card κ : ℝ)) * (1 + 2 * ‖z‖) := by
    rw [povmDiscProb_def]; dsimp only [Ω_wit]
    rw [← Finset.mul_sum, ← Complex.re_sum, ← trace_sum]
    have hsplit (q : κ) : (if q = q₀ then ρp else ρm) * M q =
        ρm * M q + if q = q₀ then (ρp - ρm) * M q else 0 := by
      by_cases hq : q = q₀ <;> simp [hq, sub_mul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, M.sum_eq_one, mul_one,
      Finset.sum_ite_eq' Finset.univ q₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [trace_add, hρm.trace_eq_one, hdiff, add_mul, smul_mul_assoc, smul_mul_assoc, trace_add,
      trace_smul_complex, trace_smul_complex, CStarMatrix.trace_stdBasis_mul,
      CStarMatrix.trace_stdBasis_mul, hsw_ji, hwz]
    simp only [z, Complex.add_re, Complex.one_re, Complex.ofReal_re]; ring
  have hratio : povmDiscProb Ω_wit M / incoherentPovmSuccessProb Ω_wit = 1 + 2 * ‖z‖ := by
    rw [hM_disc, hinc_val, mul_div_cancel_left₀ _
      (ne_of_gt (div_pos one_pos hk_pos))]
  have hle_sup : 1 + 2 * ‖z‖ ≤ sSup { r : ℝ | ∃ Ω : StateEnsemble n κ,
      r = povmDiscProb Ω M / incoherentPovmSuccessProb Ω } :=
    le_csSup (bddAbove_measurementRobustnessRatioSet M) ⟨Ω_wit, hratio.symm⟩
  rw [incoherentMeasurementRobustness_def]; linarith

/-- Strict positivity characterization: $\mathcal{R}_{\mathcal{M}_{\mathcal{I}}}(M) > 0$ iff `M` is
not an incoherent POVM. -/
theorem incoherentMeasurementRobustness_pos_iff {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [Nonempty n] [Nonempty κ] (M : QuantumObservable n κ) :
    0 < incoherentMeasurementRobustness M ↔ ¬ IsIncoherentObservable M :=
  ⟨fun hpos hinc ↦ by
     linarith [incoherentMeasurementRobustness_eq_zero_of_isIncoherentObservable hinc],
   incoherentMeasurementRobustness_pos_of_not_isIncoherentObservable⟩

/-- Faithfulness characterization: $\mathcal{R}_{\mathcal{M}_{\mathcal{I}}}(M) = 0$ iff `M` is an
incoherent POVM. -/
theorem incoherentMeasurementRobustness_eq_zero_iff {n κ : Type*} [Fintype n] [Fintype κ]
    [DecidableEq n] [Nonempty n] [Nonempty κ] (M : QuantumObservable n κ) :
    incoherentMeasurementRobustness M = 0 ↔ IsIncoherentObservable M := by
  refine ⟨fun hzero ↦ ?_, incoherentMeasurementRobustness_eq_zero_of_isIncoherentObservable⟩
  by_contra hnot
  linarith [incoherentMeasurementRobustness_pos_of_not_isIncoherentObservable hnot]

end MeasurementRobustness

/-! ### 3. Strict operational gap between DIO/SIO and IO/MIO in state discrimination -/

section OperationalSeparation

/-- Minimum-error quantum state discrimination strictly separates DIO/SIO from IO/MIO: on the
uniform Hadamard qubit ensemble $\Omega = \{(\tfrac{1}{2}, |+\rangle\langle +|),
(\tfrac{1}{2}, |-\rangle\langle -|)\}$, DIO and SIO achieve at most `1 / 2`, whereas IO and MIO
achieve `1`. -/
theorem exists_ensemble_dioSuccessProb_lt_ioSuccessProb :
    ∃ Ω : StateEnsemble (Fin 2) (Fin 2),
      incoherentPovmSuccessProb Ω = 1 / 2 ∧
      povmSuccessProb Ω = 1 ∧
      freeChannelSuccessProb Ω { Φ | IsSIO Φ } = 1 / 2 ∧
      freeChannelSuccessProb Ω { Φ | IsDIO Φ } = 1 / 2 ∧
      freeChannelSuccessProb Ω { Φ | IsIO Φ } = 1 ∧
      freeChannelSuccessProb Ω { Φ | IsMIO Φ } = 1 ∧
      freeChannelSuccessProb Ω { Φ | IsDIO Φ } < freeChannelSuccessProb Ω { Φ | IsIO Φ } ∧
      bipartiteFreeChannelSuccessProb Ω { Φ | IsDIO Φ } <
        bipartiteFreeChannelSuccessProb Ω { Φ | IsIO Φ } := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc_sq : c * c = 1 / 2 := by
    have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [c]; field_simp; linarith
  let ψ₀ : Fin 2 → ℂ := ![(c : ℂ), (c : ℂ)]
  let ψ₁ : Fin 2 → ℂ := ![(c : ℂ), -(c : ℂ)]
  have hρ₀ : CStarMatrix.IsDensityMatrix (CStarMatrix.pureState ψ₀) :=
    CStarMatrix.isDensityMatrix_pureState <| by
      rw [Fin.sum_univ_two]
      simp only [ψ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, hc_sq]
      norm_num
  have hρ₁ : CStarMatrix.IsDensityMatrix (CStarMatrix.pureState ψ₁) :=
    CStarMatrix.isDensityMatrix_pureState <| by
      rw [Fin.sum_univ_two]
      simp only [ψ₁, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, neg_mul_neg,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, hc_sq]
      norm_num
  let Ω : StateEnsemble (Fin 2) (Fin 2) :=
    ⟨fun _ ↦ 1 / 2, ![CStarMatrix.pureState ψ₀, CStarMatrix.pureState ψ₁],
     fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num,
     fun j ↦ by fin_cases j <;> [exact hρ₀; exact hρ₁]⟩
  have hsum_one : CStarMatrix.pureState ψ₀ + CStarMatrix.pureState ψ₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ψ₀, ψ₁, CStarMatrix.pureState_apply, ← Complex.ofReal_mul, hc_sq] <;> norm_num
  have hdeph (j : Fin 2) : dephasingChannel (Fin 2) (Ω.state j) = (1 / 2 : ℂ) • 1 := by
    fin_cases j <;> (ext a b; fin_cases a <;> fin_cases b <;>
      simp [Ω, ψ₀, ψ₁, dephasingChannel_apply, CStarMatrix.pureState_apply,
        ← Complex.ofReal_mul, hc_sq])
  have hinc : incoherentPovmSuccessProb Ω = 1 / 2 := by
    refine le_antisymm ?_ (by simpa using one_div_card_le_incoherentPovmSuccessProb Ω)
    refine csSup_le (nonempty_incoherentPovmSet Ω) ?_
    rintro _ ⟨N, hN, rfl⟩
    have htr (j : Fin 2) :
        CStarMatrix.trace (Ω.state j * N j) = (1 / 2 : ℂ) * CStarMatrix.trace (N j) := by
      rw [← hN j, trace_mul_dephasingChannel, hdeph j, smul_mul_assoc, one_mul,
        trace_smul_complex, hN j]
    rw [povmDiscProb_def]
    simp_rw [htr, show Ω.prob = fun _ ↦ (1 / 2 : ℝ) from rfl, ← Finset.mul_sum, ← Complex.re_sum,
      ← Finset.mul_sum, ← trace_sum, N.sum_eq_one, CStarMatrix.trace_one]
    norm_num
  let M : QuantumObservable (Fin 2) (Fin 2) :=
    QuantumObservable.mk ![CStarMatrix.pureState ψ₀, CStarMatrix.pureState ψ₁]
      (fun j ↦ by fin_cases j <;> [exact hρ₀.nonneg; exact hρ₁.nonneg])
      (by rw [Fin.sum_univ_two]; exact hsum_one)
  have hM_disc : povmDiscProb Ω M = 1 := by
    have hp0 : CStarMatrix.trace (CStarMatrix.pureState ψ₀ * CStarMatrix.pureState ψ₀) = 1 := by
      have hmul :
          CStarMatrix.pureState ψ₀ * CStarMatrix.pureState ψ₀ = CStarMatrix.pureState ψ₀ := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [ψ₀, CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.pureState_apply,
            ← Complex.ofReal_mul, hc_sq] <;> norm_num
      rw [hmul, hρ₀.trace_eq_one]
    have hp1 : CStarMatrix.trace (CStarMatrix.pureState ψ₁ * CStarMatrix.pureState ψ₁) = 1 := by
      have hmul :
          CStarMatrix.pureState ψ₁ * CStarMatrix.pureState ψ₁ = CStarMatrix.pureState ψ₁ := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [ψ₁, CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.pureState_apply,
            ← Complex.ofReal_mul, hc_sq] <;> norm_num
      rw [hmul, hρ₁.trace_eq_one]
    rw [povmDiscProb_def]
    simp [Ω, M, Fin.sum_univ_two, hp0, hp1]; norm_num
  have hpovm : povmSuccessProb Ω = 1 :=
    le_antisymm (csSup_le (bddAbove_range_povmDiscProb Ω).1
      (by rintro _ ⟨E, rfl⟩; exact (povmDiscProb_mem_Icc Ω E).2))
      (hM_disc ▸ le_csSup (bddAbove_range_povmDiscProb Ω).2 ⟨M, rfl⟩)
  refine ⟨Ω, hinc, hpovm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sioChannelSuccessProb_eq_incoherentPovmSuccessProb, hinc]
  · rw [dioChannelSuccessProb_eq_incoherentPovmSuccessProb, hinc]
  · rw [ioChannelSuccessProb_eq_povmSuccessProb, hpovm]
  · rw [mioChannelSuccessProb_eq_povmSuccessProb, hpovm]
  · rw [dioChannelSuccessProb_eq_incoherentPovmSuccessProb,
      ioChannelSuccessProb_eq_povmSuccessProb, hinc, hpovm]; norm_num
  · rw [bipartiteDioChannelSuccessProb_eq_incoherentPovmSuccessProb,
      bipartiteIoChannelSuccessProb_eq_povmSuccessProb, hinc, hpovm]; norm_num

end OperationalSeparation

end Papers.arxiv_2404_14323
