module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10884.SimplifiedIOC
public import Papers.arxiv_2409_10884.SpectralPerturbation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Noise-Corrupted 3DIOC and Spectral Estimator Sensitivity Analysis

This module formalizes under standard Lean axioms the noise-corrupted convex SDP inverse optimal
control formulation and the relaxed unit-sphere Rayleigh-quotient spectral estimator sensitivity
analysis, together with an intended-domain minimal-realization counterexample to the literal
uncorrected perturbation bound (`arXiv:2409.10884`):

1. **Noise-corrupted convex KKT-residual minimization over a trace-normalized spectrahedron**:
   `noisySpectrahedron`, `noisyKKTObjective`, exact regressor-norm reformulation via
   `simplifiedPhiMatrix` and `weightVech`, nonemptiness characterization, convexity, closedness,
   and compactness of the spectrahedron, convexity of the squared residual objective, and
   existence of global minimizers (`exists_isNoisyKKTOptimal`).
2. **Relaxed unit-sphere spectral estimator sensitivity and genuine LTI counterexample**:
   existence of unit-sphere Rayleigh minimizers on `simplifiedPhiMatrix`, squared singular-value
   identities for `gramMinEig` and `gramSecondEig`, repaired signed perturbation bounds
   (`simplifiedPhi_davis_kahan_perturbed_gap`, `simplifiedPhi_weyl_davis_kahan`,
   `simplifiedPhi_yu_wang_samworth`), and a concrete minimal observable/controllable LTI
   realization (`corollary2_literal_bound_counterexample`) showing that omitting the quadratic
   Gram perturbation term $\Delta^T \Delta$ makes the literal bound false for every sign choice
   $s \in \{1, -1\}$ and every noise level $\varepsilon > 0$.

## Source correspondence

Corresponds to `main.tex` (lines 588–622 and 1185–1224):
- Problem 4 (`\label{inf_qr_pro}`, `\eqref{inf_qr}`, lines 588–606) and Appendix C (lines
  1188–1191): `noisySpectrahedron`, `noisyKKTObjective`,
  `noisyKKTObjective_eq_norm_simplifiedPhiMatrix_sq`, `noisySpectrahedron_nonempty_iff`,
  `convex_noisySpectrahedron`, `isClosed_noisySpectrahedron`, `isCompact_noisySpectrahedron`,
  `convexOn_noisyKKTObjective`, `IsNoisyKKTOptimal`, `exists_isNoisyKKTOptimal`.
- Corollary 2 (`\label{per-ana}`, lines 607–622) and Appendix C (`\label{thm3-prf}`, lines
  1185–1224): `card_simplifiedPhiParam`, `two_le_card_simplifiedPhiParam_of_pos`,
  `exists_simplifiedPhi_spectralEstimator`, `gramMinEig_simplifiedPhi_eq_singularValue_sq`,
  `gramSecondEig_simplifiedPhi_eq_singularValue_sq`, `simplifiedPhi_davis_kahan_perturbed_gap`,
  `simplifiedPhi_weyl_davis_kahan`, `simplifiedPhi_yu_wang_samworth`,
  `corollary2_literal_bound_counterexample`.

## Formalization Notes

In `arXiv:2409.10884` (Corollary 2, and Appendix C), the
stated perturbation inequality omits the $\pm 1$ sign ambiguity of unit eigenvectors, drops the
$\sqrt{2}$ chord-vs-sine factor, writes $|\sigma_1 - \sigma_2|$ instead of the Gram eigengap
$\sigma_2^2 - \sigma_1^2$, and drops the quadratic perturbation term $\Delta^T \Delta$ from
$E = (\tilde{\Phi}^p + \Delta)^T(\tilde{\Phi}^p + \Delta) - (\tilde{\Phi}^p)^T \tilde{\Phi}^p$.
Theorem `corollary2_literal_bound_counterexample` constructs a genuine minimal LTI realization
with full generalized PE rank and strictly distinct positive singular values $0 < \sigma_1 <
\sigma_2$ where $\Delta^T \tilde{\Phi}^p + (\tilde{\Phi}^p)^T \Delta = 0$ for arbitrarily small
nonzero $\Delta$, making the literal right-hand side vanish while $\|\rho(\tilde{\Phi}^p) -
s \rho(\tilde{\Phi}^p + \Delta)\| > 0$ for both signs $s \in \{1, -1\}$. Theorems
`simplifiedPhi_weyl_davis_kahan` and `simplifiedPhi_yu_wang_samworth` establish the sharp repaired
bounds.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2409_10884

/-! ### 1. Noise-Corrupted Convex SDP Formulation and Global Optimum Existence -/

/-- Trace-normalized positive-semidefinite spectrahedron
$\{(Q, R) \mid Q = Q^T,\, R = R^T,\, Q \succeq \varepsilon I_p,\, R \succeq \varepsilon I_m,\,
\mathrm{tr}(Q) + \mathrm{tr}(R) = 1\}$ for noise-corrupted inverse optimal control. -/
def noisySpectrahedron (p m : ℕ) (ε : ℝ) :
    Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ) :=
  {P | P.1.IsSymm ∧ P.2.IsSymm ∧ ε • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ P.1 ∧
    ε • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ P.2 ∧ P.1.trace + P.2.trace = 1}

/-- Definitional unfolding of `noisySpectrahedron`. -/
theorem noisySpectrahedron_def (p m : ℕ) (ε : ℝ) :
    noisySpectrahedron p m ε =
      {P | P.1.IsSymm ∧ P.2.IsSymm ∧ ε • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ P.1 ∧
        ε • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ P.2 ∧ P.1.trace + P.2.trace = 1} := by rfl

/-- Membership characterization for `noisySpectrahedron`. -/
@[simp, grind =]
theorem mem_noisySpectrahedron_iff {p m : ℕ} {ε : ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ} :
    P ∈ noisySpectrahedron p m ε ↔
      P.1.IsSymm ∧ P.2.IsSymm ∧ ε • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ P.1 ∧
        ε • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ P.2 ∧ P.1.trace + P.2.trace = 1 := by rfl

/-- Squared Euclidean KKT residual objective
$\|(K_f^T \mathcal{Q} K_f + \mathcal{R}) \tilde{u}^p +
  K_f^T \mathcal{Q}^T K_p z_{\mathrm{ini}}\|_2^2$
for noise-corrupted input measurements $\tilde{u}^p$. -/
noncomputable def noisyKKTObjective {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖WithLp.toLp 2 (simplifiedResidual Q R K_p K_f z_ini u_p)‖ ^ 2

/-- Unapplied definitional unfolding of `noisyKKTObjective`. -/
theorem noisyKKTObjective_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ) :
    noisyKKTObjective K_p K_f z_ini u_p =
      fun Q R ↦ ‖WithLp.toLp 2 (simplifiedResidual Q R K_p K_f z_ini u_p)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `noisyKKTObjective`. -/
@[simp, grind =]
theorem noisyKKTObjective_apply {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    noisyKKTObjective K_p K_f z_ini u_p Q R =
      ‖WithLp.toLp 2 (simplifiedResidual Q R K_p K_f z_ini u_p)‖ ^ 2 := by rfl

/-- Exact regressor reformulation of the noise-corrupted KKT objective for symmetric weighting
matrices: `noisyKKTObjective` equals $\|\tilde{\Phi}^p \mathrm{col}(\mathrm{vech}(Q),
\mathrm{vech}(R))\|_2^2$. -/
theorem noisyKKTObjective_eq_norm_simplifiedPhiMatrix_sq {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ)
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) :
    noisyKKTObjective K_p K_f z_ini u_p Q R =
      ‖(simplifiedPhiMatrix K_p K_f z_ini u_p).toEuclideanLin
        (WithLp.toLp 2 (weightVech Q R))‖ ^ 2 := by
  rw [noisyKKTObjective_apply, ← simplifiedPhiMatrix_mulVec_weightVech hQ hR K_p K_f z_ini u_p]
  rfl

private lemma diag_nonneg_of_posSemidef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) (i : Fin k) : 0 ≤ M i i := by
  let e : Fin k → ℝ := fun j ↦ if j = i then 1 else 0
  simpa [e, Matrix.mulVec, dotProduct] using hM.dotProduct_mulVec_nonneg e

private lemma trace_nonneg_of_posSemidef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) : 0 ≤ M.trace :=
  Finset.sum_nonneg fun i _ ↦ diag_nonneg_of_posSemidef hM i

private lemma diag_le_trace_of_posSemidef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) (i : Fin k) : M i i ≤ M.trace :=
  Finset.single_le_sum (fun j _ ↦ diag_nonneg_of_posSemidef hM j) (Finset.mem_univ i)

private lemma abs_entry_le_trace_of_posSemidef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) (i j : Fin k) : |M i j| ≤ M.trace := by
  have hMs : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.1
  have hii : 0 ≤ M i i := diag_nonneg_of_posSemidef hM i
  have hti : M i i ≤ M.trace := diag_le_trace_of_posSemidef hM i
  have htj : M j j ≤ M.trace := diag_le_trace_of_posSemidef hM j
  by_cases hij : i = j
  · subst hij
    rwa [abs_of_nonneg hii]
  · let u_pos : Fin k → ℝ := Pi.single i 1 + Pi.single j 1
    let u_neg : Fin k → ℝ := Pi.single i 1 - Pi.single j 1
    have hp := hM.dotProduct_mulVec_nonneg u_pos
    have hn := hM.dotProduct_mulVec_nonneg u_neg
    simp only [star_trivial, u_pos, u_neg, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, single_dotProduct, one_mul, Matrix.col_apply] at hp hn
    rw [hMs.apply i j] at hp hn
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact nonemptiness characterization of `noisySpectrahedron p m ε`: the spectrahedron is
nonempty if and only if $0 < p + m$ and $(p + m)\varepsilon \le 1$. -/
theorem noisySpectrahedron_nonempty_iff (p m : ℕ) (ε : ℝ) :
    (noisySpectrahedron p m ε).Nonempty ↔ 0 < p + m ∧ ((p + m : ℕ) : ℝ) * ε ≤ 1 := by
  constructor
  · rintro ⟨⟨Q, R⟩, _, _, hQ_le, hR_le, htr⟩
    have hpm : 0 < p + m := by
      by_contra h0
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ m = 0 := ⟨by omega, by omega⟩
      simp [Matrix.trace] at htr
    have hA : 0 ≤ (Q - ε • (1 : Matrix (Fin p) (Fin p) ℝ)).trace :=
      trace_nonneg_of_posSemidef (Matrix.le_iff.mp hQ_le)
    have hB : 0 ≤ (R - ε • (1 : Matrix (Fin m) (Fin m) ℝ)).trace :=
      trace_nonneg_of_posSemidef (Matrix.le_iff.mp hR_le)
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul] at hA hB
    refine ⟨hpm, ?_⟩
    push_cast
    linarith
  · rintro ⟨hpm, hε⟩
    have hpm_pos : (0 : ℝ) < ((p + m : ℕ) : ℝ) := Nat.cast_pos.mpr hpm
    let c : ℝ := 1 / ((p + m : ℕ) : ℝ)
    have hcε : 0 ≤ c - ε := by
      have hle : ε ≤ c := (le_div_iff₀' hpm_pos).mpr hε
      linarith
    refine ⟨(c • (1 : Matrix (Fin p) (Fin p) ℝ), c • (1 : Matrix (Fin m) (Fin m) ℝ)), ?_⟩
    rw [mem_noisySpectrahedron_iff]
    refine ⟨Matrix.isSymm_one.smul c, Matrix.isSymm_one.smul c, ?_, ?_, ?_⟩
    · rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul hcε
    · rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul hcε
    · simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have hsum : (p : ℝ) + (m : ℝ) = ((p + m : ℕ) : ℝ) := by push_cast; ring
      calc c * (p : ℝ) + c * (m : ℝ) = c * ((p : ℝ) + (m : ℝ)) := by ring
        _ = (1 / ((p + m : ℕ) : ℝ)) * ((p + m : ℕ) : ℝ) := by rw [hsum]
        _ = 1 := one_div_mul_cancel hpm_pos.ne'

/-- Convexity of the trace-normalized positive-semidefinite spectrahedron
`noisySpectrahedron p m ε`. -/
theorem convex_noisySpectrahedron (p m : ℕ) (ε : ℝ) :
    Convex ℝ (noisySpectrahedron p m ε) := by
  intro P₁ h₁ P₂ h₂ a b ha hb hab
  rw [mem_noisySpectrahedron_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hQ₁s, hR₁s, hQ₁le, hR₁le, htr₁⟩
  rcases h₂ with ⟨hQ₂s, hR₂s, hQ₂le, hR₂le, htr₂⟩
  refine ⟨(hQ₁s.smul a).add (hQ₂s.smul b), (hR₁s.smul a).add (hR₂s.smul b), ?_, ?_, ?_⟩
  · rw [Matrix.le_iff]
    have hsplit : (a • P₁ + b • P₂).1 - ε • (1 : Matrix (Fin p) (Fin p) ℝ) =
        a • (P₁.1 - ε • 1) + b • (P₂.1 - ε • 1) := by
      ext i j
      simp only [Prod.fst_add, Prod.smul_fst, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      calc a * P₁.1 i j + b * P₂.1 i j - ε * (1 : Matrix (Fin p) (Fin p) ℝ) i j
          = a * P₁.1 i j + b * P₂.1 i j -
              (a + b) * (ε * (1 : Matrix (Fin p) (Fin p) ℝ) i j) := by rw [hab, one_mul]
        _ = a * (P₁.1 i j - ε * (1 : Matrix (Fin p) (Fin p) ℝ) i j) +
            b * (P₂.1 i j - ε * (1 : Matrix (Fin p) (Fin p) ℝ) i j) := by ring
    rw [hsplit]
    exact ((Matrix.le_iff.mp hQ₁le).smul ha).add ((Matrix.le_iff.mp hQ₂le).smul hb)
  · rw [Matrix.le_iff]
    have hsplit : (a • P₁ + b • P₂).2 - ε • (1 : Matrix (Fin m) (Fin m) ℝ) =
        a • (P₁.2 - ε • 1) + b • (P₂.2 - ε • 1) := by
      ext i j
      simp only [Prod.snd_add, Prod.smul_snd, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      calc a * P₁.2 i j + b * P₂.2 i j - ε * (1 : Matrix (Fin m) (Fin m) ℝ) i j
          = a * P₁.2 i j + b * P₂.2 i j -
              (a + b) * (ε * (1 : Matrix (Fin m) (Fin m) ℝ) i j) := by rw [hab, one_mul]
        _ = a * (P₁.2 i j - ε * (1 : Matrix (Fin m) (Fin m) ℝ) i j) +
            b * (P₂.2 i j - ε * (1 : Matrix (Fin m) (Fin m) ℝ) i j) := by ring
    rw [hsplit]
    exact ((Matrix.le_iff.mp hR₁le).smul ha).add ((Matrix.le_iff.mp hR₂le).smul hb)
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
    calc a * P₁.1.trace + b * P₂.1.trace + (a * P₁.2.trace + b * P₂.2.trace)
        = a * (P₁.1.trace + P₁.2.trace) + b * (P₂.1.trace + P₂.2.trace) := by ring
      _ = a * 1 + b * 1 := by rw [htr₁, htr₂]
      _ = 1 := by linarith

/-- Closedness of the trace-normalized positive-semidefinite spectrahedron
`noisySpectrahedron p m ε`. -/
theorem isClosed_noisySpectrahedron (p m : ℕ) (ε : ℝ) :
    IsClosed (noisySpectrahedron p m ε) := by
  rw [noisySpectrahedron_def]
  have hsymm₁ : IsClosed
      {P : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ | P.1.IsSymm} := by
    simpa only [Matrix.IsSymm] using isClosed_eq continuous_fst.matrix_transpose continuous_fst
  have hsymm₂ : IsClosed
      {P : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ | P.2.IsSymm} := by
    simpa only [Matrix.IsSymm] using isClosed_eq continuous_snd.matrix_transpose continuous_snd
  have hpsd₁ : IsClosed {P : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ |
      ε • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ P.1} := by
    simp only [Matrix.le_iff]
    exact isClosed_setOfPred_posSemidef.preimage (continuous_fst.sub continuous_const)
  have hpsd₂ : IsClosed {P : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ |
      ε • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ P.2} := by
    simp only [Matrix.le_iff]
    exact isClosed_setOfPred_posSemidef.preimage (continuous_snd.sub continuous_const)
  have htr : IsClosed {P : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ |
      P.1.trace + P.2.trace = 1} :=
    isClosed_eq (continuous_fst.matrix_trace.add continuous_snd.matrix_trace) continuous_const
  exact hsymm₁.inter (hsymm₂.inter (hpsd₁.inter (hpsd₂.inter htr)))

/-- Compactness of the trace-normalized positive-semidefinite spectrahedron
`noisySpectrahedron p m ε`. -/
theorem isCompact_noisySpectrahedron (p m : ℕ) (ε : ℝ) :
    IsCompact (noisySpectrahedron p m ε) := by
  let C : ℝ := |1 - ((p + m : ℕ) : ℝ) * ε| + |ε|
  let box₁ : Set (Fin p → Fin p → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-C) C
  let box₂ : Set (Fin m → Fin m → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-C) C
  have hbox₁ : IsCompact (Matrix.of '' box₁) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (by fun_prop : Continuous (Matrix.of : (Fin p → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ))
  have hbox₂ : IsCompact (Matrix.of '' box₂) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (by fun_prop : Continuous (Matrix.of : (Fin m → Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ))
  refine (hbox₁.prod hbox₂).of_isClosed_subset (isClosed_noisySpectrahedron p m ε) ?_
  rintro ⟨Q, R⟩ hP; rw [mem_noisySpectrahedron_iff] at hP
  rcases hP with ⟨_, _, hQ_le, hR_le, htr⟩
  have hQ_psd : (Q - ε • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := Matrix.le_iff.mp hQ_le
  have hR_psd : (R - ε • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := Matrix.le_iff.mp hR_le
  have hQ_tr_nn := trace_nonneg_of_posSemidef hQ_psd
  have hR_tr_nn := trace_nonneg_of_posSemidef hR_psd
  have hsum_tr : (Q - ε • (1 : Matrix (Fin p) (Fin p) ℝ)).trace +
      (R - ε • (1 : Matrix (Fin m) (Fin m) ℝ)).trace = 1 - ((p + m : ℕ) : ℝ) * ε := by
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]; push_cast; linarith
  have hε_one_p : ∀ i j : Fin p, |(ε • (1 : Matrix (Fin p) (Fin p) ℝ)) i j| ≤ |ε| :=
    fun i j ↦ by by_cases hij : i = j <;> simp [hij]
  have hε_one_m : ∀ i j : Fin m, |(ε • (1 : Matrix (Fin m) (Fin m) ℝ)) i j| ≤ |ε| :=
    fun i j ↦ by by_cases hij : i = j <;> simp [hij]
  refine ⟨⟨fun i j ↦ Q i j, fun i _ j _ ↦ ?_, rfl⟩, ⟨fun i j ↦ R i j, fun i _ j _ ↦ ?_, rfl⟩⟩
  · have hent := abs_entry_le_trace_of_posSemidef hQ_psd i j
    have hsplit : Q i j = (Q - ε • (1 : Matrix (Fin p) (Fin p) ℝ)) i j +
        (ε • (1 : Matrix (Fin p) (Fin p) ℝ)) i j := by simp
    dsimp only; refine abs_le.mp ?_; rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (hent.trans
      ((by linarith : _ ≤ 1 - ((p + m : ℕ) : ℝ) * ε).trans (le_abs_self _))) (hε_one_p i j))
  · have hent := abs_entry_le_trace_of_posSemidef hR_psd i j
    have hsplit : R i j = (R - ε • (1 : Matrix (Fin m) (Fin m) ℝ)) i j +
        (ε • (1 : Matrix (Fin m) (Fin m) ℝ)) i j := by simp
    dsimp only; refine abs_le.mp ?_; rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (hent.trans
      ((by linarith : _ ≤ 1 - ((p + m : ℕ) : ℝ) * ε).trans (le_abs_self _))) (hε_one_m i j))

/-- Convexity of the noise-corrupted squared KKT residual objective over
`noisySpectrahedron p m ε`. -/
theorem convexOn_noisyKKTObjective {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ) (ε : ℝ) :
    ConvexOn ℝ (noisySpectrahedron p m ε)
      (fun P ↦ noisyKKTObjective K_p K_f z_ini u_p P.1 P.2) := by
  refine ⟨convex_noisySpectrahedron p m ε, fun P₁ h₁ P₂ h₂ a b ha hb hab ↦ ?_⟩
  have hP := convex_noisySpectrahedron p m ε h₁ h₂ ha hb hab
  let Φ := simplifiedPhiMatrix K_p K_f z_ini u_p
  let x₁ := Φ.toEuclideanLin (WithLp.toLp 2 (weightVech P₁.1 P₁.2))
  let x₂ := Φ.toEuclideanLin (WithLp.toLp 2 (weightVech P₂.1 P₂.2))
  dsimp only; simp only [smul_eq_mul]
  rw [noisyKKTObjective_eq_norm_simplifiedPhiMatrix_sq K_p K_f z_ini u_p hP.1 hP.2.1,
    noisyKKTObjective_eq_norm_simplifiedPhiMatrix_sq K_p K_f z_ini u_p h₁.1 h₁.2.1,
    noisyKKTObjective_eq_norm_simplifiedPhiMatrix_sq K_p K_f z_ini u_p h₂.1 h₂.2.1]
  have hlin : (simplifiedPhiMatrix K_p K_f z_ini u_p).toEuclideanLin
      (WithLp.toLp 2 (weightVech (a • P₁ + b • P₂).1 (a • P₁ + b • P₂).2)) = a • x₁ + b • x₂ := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, weightVech_add,
      weightVech_smul, WithLp.toLp_add, WithLp.toLp_smul, map_add, map_smul, Φ, x₁, x₂]
  rw [hlin]; change ‖a • x₁ + b • x₂‖ ^ 2 ≤ a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2
  have hdiff : a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - ‖a • x₁ + b • x₂‖ ^ 2 = a * b * ‖x₁ - x₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, show b = 1 - a by linarith]
    ring
  linarith [show 0 ≤ a * b * ‖x₁ - x₂‖ ^ 2 by positivity]

/-- Global optimality of $(Q, R)$ for the noise-corrupted KKT residual minimization over
`noisySpectrahedron p m ε`. -/
def IsNoisyKKTOptimal {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ) (ε : ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (Q, R) ∈ noisySpectrahedron p m ε ∧ ∀ Q' R', (Q', R') ∈ noisySpectrahedron p m ε →
    noisyKKTObjective K_p K_f z_ini u_p Q R ≤ noisyKKTObjective K_p K_f z_ini u_p Q' R'

/-- Definitional unfolding of `IsNoisyKKTOptimal`. -/
theorem isNoisyKKTOptimal_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ) (ε : ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    IsNoisyKKTOptimal K_p K_f z_ini u_p ε Q R = ((Q, R) ∈ noisySpectrahedron p m ε ∧
      ∀ Q' R', (Q', R') ∈ noisySpectrahedron p m ε →
        noisyKKTObjective K_p K_f z_ini u_p Q R ≤
          noisyKKTObjective K_p K_f z_ini u_p Q' R') := by rfl

/-- Characterization of `IsNoisyKKTOptimal`. -/
@[simp, grind =]
theorem isNoisyKKTOptimal_iff {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_p : Fin N × Fin m → ℝ} {ε : ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} :
    IsNoisyKKTOptimal K_p K_f z_ini u_p ε Q R ↔ (Q, R) ∈ noisySpectrahedron p m ε ∧
      ∀ Q' R', (Q', R') ∈ noisySpectrahedron p m ε →
        noisyKKTObjective K_p K_f z_ini u_p Q R ≤
          noisyKKTObjective K_p K_f z_ini u_p Q' R' := by rfl

private lemma continuous_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Existence of a global minimizer $(Q^*, R^*)$ for the noise-corrupted KKT residual minimization
problem whenever $0 < p + m$ and $(p + m)\varepsilon \le 1$. -/
theorem exists_isNoisyKKTOptimal {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ) {ε : ℝ}
    (hpm : 0 < p + m) (hε : ((p + m : ℕ) : ℝ) * ε ≤ 1) :
    ∃ Q R, IsNoisyKKTOptimal K_p K_f z_ini u_p ε Q R := by
  have hne := (noisySpectrahedron_nonempty_iff p m ε).mpr ⟨hpm, hε⟩
  let Φ := simplifiedPhiMatrix K_p K_f z_ini u_p
  let g : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ → ℝ := fun P ↦
    ∑ r : Fin N × Fin m, (∑ col : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m,
      Φ r col * weightVech P.1 P.2 col) ^ 2
  have hcoord : ∀ col : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m,
      Continuous (fun P : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin m) ℝ ↦
        weightVech P.1 P.2 col) := by
    rintro (ij | ij)
    · simpa only [weightVech_inl, matVech_apply] using continuous_fst.matrix_elem ij.1.1 ij.1.2
    · simpa only [weightVech_inr, matVech_apply] using continuous_snd.matrix_elem ij.1.1 ij.1.2
  have hg : Continuous g := continuous_sum_real _ fun r _ ↦
    (continuous_sum_real _ fun col _ ↦ continuous_const.mul (hcoord col)).pow 2
  have hcont : ContinuousOn (fun P ↦ noisyKKTObjective K_p K_f z_ini u_p P.1 P.2)
      (noisySpectrahedron p m ε) := hg.continuousOn.congr fun P hP ↦ by
    rw [noisyKKTObjective_apply,
      ← simplifiedPhiMatrix_mulVec_weightVech hP.1 hP.2.1 K_p K_f z_ini u_p,
      EuclideanSpace.norm_sq_eq]; dsimp only [g, Φ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]; simp only [Matrix.mulVec, dotProduct]
  obtain ⟨⟨Q, R⟩, hmem, hmin⟩ := (isCompact_noisySpectrahedron p m ε).exists_isMinOn hne hcont
  have hmin' := isMinOn_iff.mp hmin
  exact ⟨Q, R, isNoisyKKTOptimal_iff.mpr ⟨hmem, fun Q' R' hmem' ↦ hmin' (Q', R') hmem'⟩⟩

/-! ### 2. Unit-Sphere Spectral Estimator Sensitivity and LTI Counterexample -/

local instance instNonemptyUpperTriangleSucc (k : ℕ) :
    Nonempty (TauCeti.upperTriangle (k + 1)) :=
  ⟨⟨(0, 0), le_rfl⟩⟩

/-- Dimension identity for the symmetric half-vectorized weight parameter index
`TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m`. -/
theorem card_simplifiedPhiParam (p m : ℕ) :
    Fintype.card (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) =
      p * (p + 1) / 2 + m * (m + 1) / 2 := by
  rw [Fintype.card_sum, card_upperTriangle_eq, card_upperTriangle_eq]

/-- Whenever $0 < p$ and $0 < m$, the parameter space
`TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m` has dimension at least $2$. -/
theorem two_le_card_simplifiedPhiParam_of_pos {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    2 ≤ Fintype.card (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) := by
  rw [card_simplifiedPhiParam]
  have hp2 : 2 ≤ p * (p + 1) := by nlinarith
  have hm2 : 2 ≤ m * (m + 1) := by nlinarith
  omega

private lemma nonempty_simplifiedPhiParam_of_add_pos {p m : ℕ} (hpm : 0 < p + m) :
    Nonempty (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) := by
  by_cases hp : 0 < p
  · exact ⟨Sum.inl ⟨(⟨0, hp⟩, ⟨0, hp⟩), le_rfl⟩⟩
  · have hm : 0 < m := by omega
    exact ⟨Sum.inr ⟨(⟨0, hm⟩, ⟨0, hm⟩), le_rfl⟩⟩

/-- Existence of a unit-sphere Rayleigh-quotient spectral estimator for
`simplifiedPhiMatrix K_p K_f z_ini u_p` whenever $0 < p + m$. -/
theorem exists_simplifiedPhi_spectralEstimator {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (hpm : 0 < p + m)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ) :
    ∃ θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m),
      IsSpectralEstimator (simplifiedPhiMatrix K_p K_f z_ini u_p) θ := by
  have : Nonempty (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :=
    nonempty_simplifiedPhiParam_of_add_pos hpm
  exact exists_isSpectralEstimator (simplifiedPhiMatrix K_p K_f z_ini u_p)

/-- Identification of `gramMinEig` of `simplifiedPhiMatrix` with the square of its smallest
singular value at index $p(p+1)/2 + m(m+1)/2 - 1$. -/
theorem gramMinEig_simplifiedPhi_eq_singularValue_sq {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} [Nonempty (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)]
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ) :
    gramMinEig (simplifiedPhiMatrix K_p K_f z_ini u_p) =
      (simplifiedPhiMatrix K_p K_f z_ini u_p).singularValue
        (p * (p + 1) / 2 + m * (m + 1) / 2 - 1) ^ 2 := by
  rw [gramMinEig_eq_singularValue_sq, card_simplifiedPhiParam]

/-- Identification of `gramSecondEig` of `simplifiedPhiMatrix` with the square of its
second-smallest singular value at index $p(p+1)/2 + m(m+1)/2 - 2$ when $0 < p$ and $0 < m$. -/
theorem gramSecondEig_simplifiedPhi_eq_singularValue_sq {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} [Nonempty (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)]
    (hp : 0 < p) (hm : 0 < m)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_p : Fin N × Fin m → ℝ) :
    gramSecondEig (simplifiedPhiMatrix K_p K_f z_ini u_p) =
      (simplifiedPhiMatrix K_p K_f z_ini u_p).singularValue
        (p * (p + 1) / 2 + m * (m + 1) / 2 - 2) ^ 2 := by
  rw [gramSecondEig_eq_singularValue_sq _ (two_le_card_simplifiedPhiParam_of_pos hp hm),
    card_simplifiedPhiParam]

/-- Perturbed-gap Davis–Kahan sensitivity bound for unit-sphere spectral estimators of
`simplifiedPhiMatrix` under regressor perturbation $\Delta$, retaining the full Gram perturbation
$E = \Delta^T \tilde{\Phi}^p + (\tilde{\Phi}^p)^T \Delta + \Delta^T \Delta$. -/
theorem simplifiedPhi_davis_kahan_perturbed_gap {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} [Nonempty (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)]
    (hp : 0 < p) (hm : 0 < m)
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_p : Fin N × Fin m → ℝ}
    {Δ : Matrix (Fin N × Fin m) (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) ℝ}
    (hgap : gramMinEig (simplifiedPhiMatrix K_p K_f z_ini u_p) <
      gramSecondEig (simplifiedPhiMatrix K_p K_f z_ini u_p))
    {θ θ' : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : IsSpectralEstimator (simplifiedPhiMatrix K_p K_f z_ini u_p) θ)
    (hθ' : IsSpectralEstimator (simplifiedPhiMatrix K_p K_f z_ini u_p + Δ) θ')
    (hpert : ‖(simplifiedPhiMatrix K_p K_f z_ini u_p + Δ).toEuclideanLin θ'‖ ^ 2 <
      gramSecondEig (simplifiedPhiMatrix K_p K_f z_ini u_p)) :
    let Φ := simplifiedPhiMatrix K_p K_f z_ini u_p; let E := (Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ
    E = Δᵀ * Φ + Φᵀ * Δ + Δᵀ * Δ ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖θ - s • θ'‖ ≤
        Real.sqrt 2 * Matrix.spectralNorm E / (gramSecondEig Φ - ‖(Φ + Δ).toEuclideanLin θ'‖ ^ 2) ∧
      ‖θ - s • θ'‖ ≤
        Real.sqrt 2 * (Matrix.spectralNorm (Δᵀ * Φ + Φᵀ * Δ) + Matrix.spectralNorm Δ ^ 2) /
          (gramSecondEig Φ - ‖(Φ + Δ).toEuclideanLin θ'‖ ^ 2) := by
  intro Φ E
  obtain ⟨hE_eq, hE_norm⟩ := gram_perturbation_eq_and_spectralNorm_le Φ Δ
  obtain ⟨s, hs, hdk⟩ := davis_kahan_perturbed_gap_spectralEstimator
    (two_le_card_simplifiedPhiParam_of_pos hp hm) hgap hθ hθ' hpert
  have hden_pos : 0 < gramSecondEig Φ - ‖(Φ + Δ).toEuclideanLin θ'‖ ^ 2 := sub_pos.mpr hpert
  have hnum_le := mul_le_mul_of_nonneg_left hE_norm (Real.sqrt_nonneg 2)
  exact ⟨hE_eq, s, hs, hdk, hdk.trans (div_le_div_of_nonneg_right hnum_le hden_pos.le)⟩

/-- Weyl–Davis–Kahan sensitivity bound for unit-sphere spectral estimators of
`simplifiedPhiMatrix` whenever the Gram perturbation norm $\|E\|_2$ is strictly smaller than the
unperturbed squared singular-value gap $\sigma_2^2 - \sigma_1^2$. -/
theorem simplifiedPhi_weyl_davis_kahan {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} [Nonempty (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)]
    (hp : 0 < p) (hm : 0 < m)
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_p : Fin N × Fin m → ℝ}
    {Δ : Matrix (Fin N × Fin m) (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) ℝ}
    {θ θ' : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : IsSpectralEstimator (simplifiedPhiMatrix K_p K_f z_ini u_p) θ)
    (hθ' : IsSpectralEstimator (simplifiedPhiMatrix K_p K_f z_ini u_p + Δ) θ')
    (hE_lt : Matrix.spectralNorm
        ((simplifiedPhiMatrix K_p K_f z_ini u_p + Δ)ᵀ *
            (simplifiedPhiMatrix K_p K_f z_ini u_p + Δ) -
          (simplifiedPhiMatrix K_p K_f z_ini u_p)ᵀ * simplifiedPhiMatrix K_p K_f z_ini u_p) <
      gramSecondEig (simplifiedPhiMatrix K_p K_f z_ini u_p) -
        gramMinEig (simplifiedPhiMatrix K_p K_f z_ini u_p)) :
    let Φ := simplifiedPhiMatrix K_p K_f z_ini u_p; let E := (Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ
    E = Δᵀ * Φ + Φᵀ * Δ + Δᵀ * Δ ∧
      Matrix.spectralNorm E ≤ Matrix.spectralNorm (Δᵀ * Φ + Φᵀ * Δ) + Matrix.spectralNorm Δ ^ 2 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖θ - s • θ'‖ ≤
        Real.sqrt 2 * Matrix.spectralNorm E /
          (gramSecondEig Φ - gramMinEig Φ - Matrix.spectralNorm E) := by
  intro Φ E
  obtain ⟨hE_eq, hE_norm⟩ := gram_perturbation_eq_and_spectralNorm_le Φ Δ
  obtain ⟨s, hs, hwdk⟩ := weyl_davis_kahan_spectralEstimator
    (two_le_card_simplifiedPhiParam_of_pos hp hm) hθ hθ' hE_lt
  exact ⟨hE_eq, hE_norm, s, hs, hwdk⟩

/-- Unconditional Yu–Wang–Samworth sensitivity bound for unit-sphere spectral estimators of
`simplifiedPhiMatrix` whenever $\sigma_1^2 < \sigma_2^2$, bounded both in terms of $\|E\|_2$ and
$\|\Delta^T \tilde{\Phi}^p + (\tilde{\Phi}^p)^T \Delta\|_2 + \|\Delta\|_2^2$. -/
theorem simplifiedPhi_yu_wang_samworth {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} [Nonempty (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)]
    (hp : 0 < p) (hm : 0 < m)
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_p : Fin N × Fin m → ℝ}
    {Δ : Matrix (Fin N × Fin m) (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) ℝ}
    (hgap : gramMinEig (simplifiedPhiMatrix K_p K_f z_ini u_p) <
      gramSecondEig (simplifiedPhiMatrix K_p K_f z_ini u_p))
    {θ θ' : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : IsSpectralEstimator (simplifiedPhiMatrix K_p K_f z_ini u_p) θ)
    (hθ' : IsSpectralEstimator (simplifiedPhiMatrix K_p K_f z_ini u_p + Δ) θ') :
    let Φ := simplifiedPhiMatrix K_p K_f z_ini u_p; let E := (Φ + Δ)ᵀ * (Φ + Δ) - Φᵀ * Φ
    E = Δᵀ * Φ + Φᵀ * Δ + Δᵀ * Δ ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖θ - s • θ'‖ ≤ 2 * Real.sqrt 2 * Matrix.spectralNorm E / (gramSecondEig Φ - gramMinEig Φ) ∧
      ‖θ - s • θ'‖ ≤ 2 * Real.sqrt 2 *
        (Matrix.spectralNorm (Δᵀ * Φ + Φᵀ * Δ) + Matrix.spectralNorm Δ ^ 2) /
          (gramSecondEig Φ - gramMinEig Φ) := by
  intro Φ E
  obtain ⟨hE_eq, hE_norm⟩ := gram_perturbation_eq_and_spectralNorm_le Φ Δ
  obtain ⟨s, hs, hyws⟩ := yu_wang_samworth_spectralEstimator
    (two_le_card_simplifiedPhiParam_of_pos hp hm) hgap hθ hθ'
  have hden_pos : 0 < gramSecondEig Φ - gramMinEig Φ := sub_pos.mpr hgap
  have hnum_le := mul_le_mul_of_nonneg_left hE_norm (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
  exact ⟨hE_eq, s, hs, hyws, hyws.trans (div_le_div_of_nonneg_right hnum_le hden_pos.le)⟩

private def q0One : TauCeti.upperTriangle 1 := ⟨(0, 0), le_rfl⟩

private lemma upperTriangle_one_eq_q0 (ij : TauCeti.upperTriangle 1) : ij = q0One := by
  rcases ij with ⟨⟨i, j⟩, _⟩; fin_cases i; fin_cases j; rfl

private lemma sum_param_one_one
    (f : TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1 → ℝ) :
    (∑ x, f x) = f (Sum.inl q0One) + f (Sum.inr q0One) := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_single q0One, Finset.sum_eq_single q0One]
  · intro ij _ hij; exact False.elim (hij (upperTriangle_one_eq_q0 ij))
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ q0One))
  · intro ij _ hij; exact False.elim (hij (upperTriangle_one_eq_q0 ij))
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ q0One))

private lemma ofLp_toEuclideanLin {μ ν : Type*} [Fintype ν] [DecidableEq ν]
    (M : Matrix μ ν ℝ) (x : EuclideanSpace ℝ ν) : (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := rfl

private lemma threeByTwo_counterexample_of_entries
    {Φ : Matrix (Fin 3 × Fin 1) (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1) ℝ}
    (hΦ_inl : ∀ (r : Fin 3 × Fin 1) (ij : TauCeti.upperTriangle 1),
      Φ r (Sum.inl ij) = if (r.1 : ℕ) = 0 then 2 else if (r.1 : ℕ) = 1 then 1 else 0)
    (hΦ_inr : ∀ (r : Fin 3 × Fin 1) (ij : TauCeti.upperTriangle 1),
      Φ r (Sum.inr ij) = if (r.1 : ℕ) = 2 then 1 else 0) :
    0 < Φ.singularValue 1 ∧ Φ.singularValue 1 < Φ.singularValue 0 ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ Δ : Matrix (Fin 3 × Fin 1) (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1) ℝ,
          0 < Matrix.spectralNorm Δ ∧ Matrix.spectralNorm Δ ≤ ε ∧ Δᵀ * Φ + Φᵀ * Δ = 0 ∧
            ∀ (θ θ' : EuclideanSpace ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1))
              (s : ℝ), IsSpectralEstimator Φ θ → IsSpectralEstimator (Φ + Δ) θ' →
              (s = 1 ∨ s = -1) → Matrix.spectralNorm (Δᵀ * Φ + Φᵀ * Δ) /
                |Φ.singularValue 1 - Φ.singularValue 0| < ‖θ - s • θ'‖ := by
  let ν := TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1
  have hnorm_sq : ∀ η : EuclideanSpace ℝ ν,
      ‖η‖ ^ 2 = η.ofLp (Sum.inl q0One) ^ 2 + η.ofLp (Sum.inr q0One) ^ 2 := fun η ↦ by
    rw [EuclideanSpace.norm_sq_eq, sum_param_one_one]; simp only [Real.norm_eq_abs, sq_abs]
  have hray : ∀ η : EuclideanSpace ℝ ν, ‖Φ.toEuclideanLin η‖ ^ 2 =
      5 * η.ofLp (Sum.inl q0One) ^ 2 + η.ofLp (Sum.inr q0One) ^ 2 := fun η ↦ by
    rw [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanLin, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, sum_param_one_one,
      hΦ_inl, hΦ_inr, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  let e₂ : EuclideanSpace ℝ ν := WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by simp [hnorm_sq, e₂]
    nlinarith [norm_nonneg e₂]
  obtain ⟨θ₀, hθ₀⟩ := exists_isSpectralEstimator Φ
  have hmin1 : gramMinEig Φ = 1 := by
    have hval := (isSpectralEstimator_rayleigh_and_eigenvector hθ₀).1
    have hle : gramMinEig Φ ≤ 1 := by
      have hb := hθ₀.2 e₂ he₂_norm
      have hr2 : ‖Φ.toEuclideanLin e₂‖ ^ 2 = 1 := by rw [hray]; simp [e₂]
      linarith
    have hge : 1 ≤ gramMinEig Φ := by
      have hn0 : ‖θ₀‖ ^ 2 = 1 := by rw [hθ₀.1, one_pow]
      rw [hnorm_sq] at hn0; nlinarith [hray θ₀]
    linarith
  have htr6 : (Φᵀ * Φ).trace = 6 := by
    rw [Matrix.trace, sum_param_one_one]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one, hΦ_inl, hΦ_inr,
      Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
  have htr_eig : (Φᵀ * Φ).trace = gramSecondEig Φ + gramMinEig Φ := by
    classical
    let hG := gram_isHermitian Φ
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ν))).symm
    let fc : Fin 2 ≃ Fin (Fintype.card ν) := finCongr (card_simplifiedPhiParam 1 1).symm
    rw [hG.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hs1 : (∑ i : ν, hG.eigenvalues i) = ∑ k : Fin (Fintype.card ν), hG.eigenvalues₀ k :=
      e.sum_comp hG.eigenvalues₀
    have hs2 : (∑ k : Fin 2, hG.eigenvalues₀ (fc k)) =
        ∑ k : Fin (Fintype.card ν), hG.eigenvalues₀ k := fc.sum_comp hG.eigenvalues₀
    rw [hs1, ← hs2, Fin.sum_univ_two, gramSecondEig_def, gramMinEig_def]
    congr 1
  have hsec5 : gramSecondEig Φ = 5 := by linarith
  have hsv1_sq : Φ.singularValue 1 ^ 2 = 1 := by
    have h := gramMinEig_eq_singularValue_sq Φ; rw [card_simplifiedPhiParam] at h
    simpa [hmin1] using h.symm
  have hsv0_sq : Φ.singularValue 0 ^ 2 = 5 := by
    have h := gramSecondEig_eq_singularValue_sq Φ
      (two_le_card_simplifiedPhiParam_of_pos zero_lt_one zero_lt_one)
    rw [card_simplifiedPhiParam] at h; simpa [hsec5] using h.symm
  have hsv1_nn := Matrix.singularValue_nonneg Φ 1
  have hsv0_nn := Matrix.singularValue_nonneg Φ 0
  refine ⟨by nlinarith, by nlinarith, fun ε hε ↦ ?_⟩
  let M₀ : Matrix (Fin 3 × Fin 1) ν ℝ :=
    Matrix.of fun r _ ↦ if (r.1 : ℕ) = 0 then 1 else if (r.1 : ℕ) = 1 then -2 else 0
  have hM₀_norm : 1 ≤ Matrix.spectralNorm M₀ := by
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm M₀ e₂
    rw [he₂_norm, mul_one] at hle
    have hsq : 1 ≤ ‖M₀.toEuclideanLin e₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanLin, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_one]
      simp only [M₀, e₂, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
      dsimp only [ν]; rw [sum_param_one_one, sum_param_one_one]; norm_num
    have h1 : 1 ≤ ‖M₀.toEuclideanLin e₂‖ := by nlinarith [norm_nonneg (M₀.toEuclideanLin e₂)]
    linarith
  let c : ℝ := ε / Matrix.spectralNorm M₀
  have hc_pos : 0 < c := div_pos hε (by linarith)
  let Δ : Matrix (Fin 3 × Fin 1) ν ℝ := c • M₀
  have hΔ_norm : Matrix.spectralNorm Δ = ε := by
    rw [Matrix.spectralNorm_smul, abs_of_pos hc_pos]; exact div_mul_cancel₀ ε (by linarith)
  have hM₀_orth : M₀ᵀ * Φ = 0 := by
    ext col₁ col₂
    rcases col₁ with ij₁ | ij₁ <;> rcases col₂ with ij₂ | ij₂ <;>
      simp [M₀, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, hΦ_inl, hΦ_inr,
        Function.swap]
  have hcross0 : Δᵀ * Φ + Φᵀ * Δ = 0 := by
    have h1 : Δᵀ * Φ = 0 := by simp [Δ, Matrix.transpose_smul, Matrix.smul_mul, hM₀_orth]
    have h2 : Φᵀ * Δ = 0 := by
      rw [← Matrix.transpose_transpose (Φᵀ * Δ), Matrix.transpose_mul,
        Matrix.transpose_transpose, h1, Matrix.transpose_zero]
    rw [h1, h2, add_zero]
  refine ⟨Δ, by linarith, by linarith, hcross0, fun θ θ' s hθ hθ' hs ↦ ?_⟩
  rw [hcross0, Matrix.spectralNorm_zero, zero_div]
  by_contra hnot
  have hnorm0 : ‖θ - s • θ'‖ = 0 := le_antisymm (not_lt.mp hnot) (norm_nonneg _)
  have hθ_eq : θ = s • θ' := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hθ'_eq : θ' = s • θ := by rcases hs with rfl | rfl <;> simp [hθ_eq]
  have hθ_ray : ‖Φ.toEuclideanLin θ‖ ^ 2 = 1 :=
    (isSpectralEstimator_rayleigh_and_eigenvector hθ).1.trans hmin1
  have hθ_n1 : ‖θ‖ ^ 2 = 1 := by rw [hθ.1, one_pow]
  rw [hray] at hθ_ray; rw [hnorm_sq] at hθ_n1
  have hθ_inl : θ.ofLp (Sum.inl q0One) = 0 := by nlinarith
  have hθ_inr_ne : θ.ofLp (Sum.inr q0One) ≠ 0 := by
    intro hz; rw [hθ_inl, hz] at hθ_n1; norm_num at hθ_n1
  have hθ'_inl : θ'.ofLp (Sum.inl q0One) = 0 := by rw [hθ'_eq]; simp [hθ_inl]
  have hθ'_inr_ne : θ'.ofLp (Sum.inr q0One) ≠ 0 := by
    rcases hs with rfl | rfl <;> simpa [hθ'_eq] using hθ_inr_ne
  have heig' := congrFun (congrArg WithLp.ofLp
    (isSpectralEstimator_rayleigh_and_eigenvector hθ').2) (Sum.inl q0One)
  rw [ofLp_toEuclideanLin] at heig'
  have hgram_pert : (Φ + Δ)ᵀ * (Φ + Δ) = Φᵀ * Φ + Δᵀ * Δ := by
    have hexp := (gram_perturbation_eq_and_spectralNorm_le Φ Δ).1
    rw [hcross0, zero_add] at hexp; exact eq_add_of_sub_eq' hexp
  rw [hgram_pert] at heig'
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hθ'_inl, mul_zero,
    Matrix.mulVec, dotProduct, sum_param_one_one, zero_add] at heig'
  have hentry : (Φᵀ * Φ + Δᵀ * Δ) (Sum.inl q0One) (Sum.inr q0One) = 5 * c ^ 2 := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one, hΦ_inl, hΦ_inr,
      Δ, M₀, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.val_zero, Fin.val_one,
      Fin.val_two]; norm_num; ring
  rw [hentry] at heig'
  exact mul_ne_zero (by positivity) hθ'_inr_ne heig'

private lemma integrator_predictedOutput_steps {u_d y_d : Fin 9 → Fin 1 → ℝ}
    (hObs : Matrix.IsObservable (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (hTraj : IsLTITrajectory (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 9 u_d y_d)
    (hLag : systemLag (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1)
    (hLT : 1 + 3 ≤ 9) (hPE : (offlineDataMatrix 1 3 9 hLT u_d y_d).rank = 1 * (1 + 3) + 1)
    (x₀ : Fin 1 → ℝ) (u : Fin 3 × Fin 1 → ℝ) :
    let y_es := predictedOutput (predictorKp 1 3 9 hLT u_d y_d)
      (predictorKf 1 3 9 hLT u_d y_d) (stackInitIO 0 (fun _ ↦ x₀)) u
    y_es (0, 0) = x₀ 0 ∧ y_es (1, 0) = x₀ 0 + u (0, 0) ∧
      y_es (2, 0) = x₀ 0 + u (0, 0) + u (1, 0) := by
  intro y_es
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1; let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  let u_ini : Fin 1 → Fin 1 → ℝ := 0; let y_ini : Fin 1 → Fin 1 → ℝ := fun _ ↦ x₀
  have hIni : IsLTITrajectory A B C D 1 u_ini y_ini := ⟨x₀, fun k ↦ by
    fin_cases k; ext i; fin_cases i
    simp [A, B, C, D, y_ini, ltiOutput_def, Matrix.controlTrajectory_zero]⟩
  let y_cand : Fin 3 → Fin 1 → ℝ :=
    fun t ↦ ltiOutput A B C D x₀ (extendFinSeq (unstackSeq u)) t
  have hTraj_cand : IsLTITrajectory A B C D (1 + 3)
      (concatSeq u_ini (unstackSeq u)) (concatSeq y_ini y_cand) := ⟨x₀, fun k ↦ by
    refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) k
    · rw [concatSeq_castAdd]; fin_cases t; ext i; fin_cases i
      simp [A, B, C, D, y_ini, ltiOutput_def, Matrix.controlTrajectory_zero]
    · rw [concatSeq_natAdd, ltiOutput_extendFinSeq_concatSeq_natAdd]
      have hx1 : Matrix.controlTrajectory A B x₀ (extendFinSeq u_ini) 1 = x₀ := by
        ext i; fin_cases i
        simp [A, B, u_ini, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]
      rw [hx1]⟩
  have hTraj_es := (predictedOutput_eq_ltiOutput_and_minNorm hObs hTraj hLag hLT hPE hIni u).2.1
  obtain ⟨_, _, huniq⟩ := existsUnique_futureOutput_of_prefix hObs hLag hIni (unstackSeq u)
  have heq : unstackSeq y_es = y_cand := (huniq _ hTraj_es).trans (huniq _ hTraj_cand).symm
  have hy0 := congrFun (congrFun heq 0) 0; have hy1 := congrFun (congrFun heq 1) 0
  have hy2 := congrFun (congrFun heq 2) 0
  simp only [unstackSeq_apply, y_cand, A, B, C, D, ltiOutput_def,
    Fin.val_zero, Fin.val_one, Fin.val_two] at hy0 hy1 hy2
  have hct0 := Matrix.controlTrajectory_zero (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
    x₀ (extendFinSeq (unstackSeq u))
  have hct1 := Matrix.controlTrajectory_succ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
    x₀ (extendFinSeq (unstackSeq u)) 0
  have hct2 := Matrix.controlTrajectory_succ (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
    x₀ (extendFinSeq (unstackSeq u)) 1
  rw [hct0] at hy0; rw [hct1, hct0, extendFinSeq_of_lt _ (by omega)] at hy1
  rw [hct2, hct1, hct0, extendFinSeq_of_lt _ (by omega), extendFinSeq_of_lt _ (by omega)] at hy2
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, add_zero,
    unstackSeq_apply] at hy0 hy1 hy2
  exact ⟨hy0, by simpa using hy1, by simpa [add_assoc] using hy2⟩

/-- Minimal-realization LTI counterexample demonstrating that omitting the quadratic perturbation
term $\Delta^T \Delta$ makes the literal perturbation quotient vanish while every signed
unit-sphere spectral estimator error remains strictly positive. -/
theorem corollary2_literal_bound_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (u_d : Fin 9 → Fin 1 → ℝ) (y_d : Fin 9 → Fin 1 → ℝ)
      (u_ini : Fin 1 → Fin 1 → ℝ) (y_ini : Fin 1 → Fin 1 → ℝ)
      (u_p : Fin 3 × Fin 1 → ℝ),
      let hLT : 1 + 3 ≤ 9 := by omega
      let K_p := predictorKp 1 3 9 hLT u_d y_d
      let K_f := predictorKf 1 3 9 hLT u_d y_d
      let z_ini := stackInitIO u_ini y_ini
      let Φ := simplifiedPhiMatrix K_p K_f z_ini u_p
      IsMinimalRealization A B C ∧
        systemLag A C = 1 ∧
        IsLTITrajectory A B C D 9 u_d y_d ∧
        IsPersistentlyExciting 5 9 (by omega) (by omega) u_d ∧
        (offlineDataMatrix 1 3 9 hLT u_d y_d).rank = 1 * (1 + 3) + 1 ∧
        IsLTITrajectory A B C D 1 u_ini y_ini ∧
        0 < Φ.singularValue 1 ∧
        Φ.singularValue 1 < Φ.singularValue 0 ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ Δ : Matrix (Fin 3 × Fin 1) (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1) ℝ,
            0 < Matrix.spectralNorm Δ ∧
              Matrix.spectralNorm Δ ≤ ε ∧
              Δᵀ * Φ + Φᵀ * Δ = 0 ∧
              ∀ (θ θ' : EuclideanSpace ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1))
                (s : ℝ),
                IsSpectralEstimator Φ θ →
                IsSpectralEstimator (Φ + Δ) θ' →
                (s = 1 ∨ s = -1) →
                Matrix.spectralNorm (Δᵀ * Φ + Φᵀ * Δ) /
                    |Φ.singularValue 1 - Φ.singularValue 0| <
                  ‖θ - s • θ'‖ := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1; let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  let u_d : Fin 9 → Fin 1 → ℝ := fun t _ ↦ if (t : ℕ) = 4 then 1 else 0
  let y_d : Fin 9 → Fin 1 → ℝ := fun k ↦ ltiOutput A B C D 0 (extendFinSeq u_d) k
  let u_ini : Fin 1 → Fin 1 → ℝ := 0; let y_ini : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let u_p : Fin 3 × Fin 1 → ℝ := fun r ↦ if (r.1 : ℕ) = 2 then 1 else 0
  have hLT : 1 + 3 ≤ 9 := by omega
  have hCtrl : Matrix.IsControllable A B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank, Matrix.rank_eq_card_iff_vecMul_injective,
      Function.Injective]
    intro v₁ v₂ hv; have hv0 := congrFun hv (0, 0); ext i; fin_cases i
    simpa [A, B, Matrix.vecMul, dotProduct] using hv0
  have hObs : Matrix.IsObservable A C := by
    rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
      Matrix.observabilityRank_eq_rank, Matrix.rank_eq_card_iff_mulVec_injective,
      Function.Injective]
    intro v₁ v₂ hv; have hv0 := congrFun hv (0, 0); ext i; fin_cases i
    simpa [A, C, Matrix.mulVec, dotProduct] using hv0
  have hLag : systemLag A C = 1 :=
    le_antisymm (systemLag_le_dim hObs (by omega)) (one_le_systemLag hObs)
  have hTraj : IsLTITrajectory A B C D 9 u_d y_d := ⟨0, fun _ ↦ rfl⟩
  have hPE5 : IsPersistentlyExciting 5 9 (by omega) (by omega) u_d := by
    rw [isPersistentlyExciting_iff_vecMul_injective, Function.Injective]
    intro v₁ v₂ hv
    have hc0 := congrFun hv 0; have hc1 := congrFun hv 1; have hc2 := congrFun hv 2
    have hc3 := congrFun hv 3; have hc4 := congrFun hv 4
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_five,
      Fin.sum_univ_one, inputHankel_apply, u_d] at hc0 hc1 hc2 hc3 hc4
    ext ⟨t, i⟩; fin_cases i; fin_cases t
    · simpa using hc4
    · simpa using hc3
    · simpa using hc2
    · simpa using hc1
    · simpa using hc0
  have hRange := willems_fundamental_lemma hCtrl hTraj (L := 4) (by omega) (by omega) hPE5
  have hRank_off : (offlineDataMatrix 1 3 9 hLT u_d y_d).rank = 1 * (1 + 3) + 1 := by
    rw [rank_offlineDataMatrix]
    exact (generalized_fundamental_lemma hObs hTraj (by omega) hLT).mp hRange
  have hIni : IsLTITrajectory A B C D 1 u_ini y_ini := ⟨fun _ ↦ 1, fun k ↦ by
    fin_cases k; ext i; fin_cases i
    simp [A, B, C, D, y_ini, ltiOutput_def, Matrix.controlTrajectory_zero]⟩
  let K_p := predictorKp 1 3 9 hLT u_d y_d; let K_f := predictorKf 1 3 9 hLT u_d y_d
  let z_ini := stackInitIO u_ini y_ini; let Φ := simplifiedPhiMatrix K_p K_f z_ini u_p
  have hy_es : ∀ q : Fin 3 × Fin 1, predictedOutput K_p K_f z_ini u_p q = 1 := by
    obtain ⟨hy0, hy1, hy2⟩ := integrator_predictedOutput_steps hObs hTraj hLag.le hLT
      hRank_off (fun _ ↦ 1) u_p
    rintro ⟨t, j⟩; fin_cases j; fin_cases t
    · exact hy0
    · simpa [u_p] using hy1
    · simpa [u_p] using hy2
  have hKf : ∀ r : Fin 3 × Fin 1, K_f (0, 0) r = 0 ∧
      K_f (1, 0) r = (if r = (0, 0) then 1 else 0) ∧
      K_f (2, 0) r = (if r = (0, 0) then 1 else 0) + (if r = (1, 0) then 1 else 0) := fun r ↦ by
    let δ : Fin 3 × Fin 1 → ℝ := fun c ↦ if c = r then 1 else 0
    have hz0 : stackInitIO (0 : Fin 1 → Fin 1 → ℝ) (fun _ : Fin 1 ↦ (0 : Fin 1 → ℝ)) = 0 := by
      ext (q | q) <;> simp
    have hpred_δ : predictedOutput K_p K_f
        (stackInitIO (0 : Fin 1 → Fin 1 → ℝ) (fun _ : Fin 1 ↦ (0 : Fin 1 → ℝ))) δ =
        fun q ↦ K_f q r := by
      rw [predictedOutput_def, hz0, Matrix.mulVec_zero, zero_add]
      ext q; simp [δ, Matrix.mulVec, dotProduct]
    obtain ⟨hk0, hk1, hk2⟩ :=
      integrator_predictedOutput_steps hObs hTraj hLag.le hLT hRank_off 0 δ
    rw [hpred_δ] at hk0 hk1 hk2
    exact ⟨by simpa using hk0, by simpa [δ, eq_comm] using hk1, by simpa [δ, eq_comm] using hk2⟩
  have hΦ_inl : ∀ (r : Fin 3 × Fin 1) (ij : TauCeti.upperTriangle 1),
      Φ r (Sum.inl ij) = if (r.1 : ℕ) = 0 then 2 else if (r.1 : ℕ) = 1 then 1 else 0 := by
    rintro ⟨t, k⟩ ij; rw [upperTriangle_one_eq_q0 ij]
    simp only [Φ, simplifiedPhiMatrix_inl, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, duplicationMatrix_apply, q0One, simplifiedPhiY_apply,
      Fin.sum_univ_three, hy_es, one_mul]
    fin_cases k; fin_cases t
    · obtain ⟨hk0, hk1, hk2⟩ := hKf (0, 0); simp [hk0, hk1, hk2]; norm_num
    · obtain ⟨hk0, hk1, hk2⟩ := hKf (1, 0); simp [hk0, hk1, hk2]
    · obtain ⟨hk0, hk1, hk2⟩ := hKf (2, 0); simp [hk0, hk1, hk2]
  have hΦ_inr : ∀ (r : Fin 3 × Fin 1) (ij : TauCeti.upperTriangle 1),
      Φ r (Sum.inr ij) = if (r.1 : ℕ) = 2 then 1 else 0 := by
    rintro ⟨t, k⟩ ij; rw [upperTriangle_one_eq_q0 ij]
    simp only [Φ, simplifiedPhiMatrix_inr, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, duplicationMatrix_apply, q0One, simplifiedPhiU_apply]
    fin_cases k; fin_cases t <;> simp [u_p]
  obtain ⟨hsv1_pos, hsv_lt, hpert⟩ := threeByTwo_counterexample_of_entries hΦ_inl hΦ_inr
  exact ⟨A, B, C, D, u_d, y_d, u_ini, y_ini, u_p, ⟨hCtrl, hObs⟩, hLag, hTraj, hPE5,
    hRank_off, hIni, hsv1_pos, hsv_lt, hpert⟩

end Papers.arxiv_2409_10884
