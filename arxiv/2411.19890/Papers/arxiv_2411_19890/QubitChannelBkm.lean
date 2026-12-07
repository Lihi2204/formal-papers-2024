module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890v3,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19890.Defs
public import Papers.arxiv_2411_19890.QubitBkm
public import Papers.arxiv_2411_19890.Channels
public import PaperLib.InformationTheory.QuantumChannel.BkmMetric
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Qubit Channel Affine Bloch Calculus and BKM Comparison (`arXiv:2411.19890v3`)

Normalized angular BKM factor `qubitAngleFactor`, canonical affine Bloch representation
`(qubitChannelMatrix, qubitChannelShift)` of qubit quantum channels, uniqueness of affine
Bloch representations, and the general qubit BKM comparison criteria (Lemma 4.5).

## Source correspondence

- `Final.tex:713-747`:
  `qubitChannelMatrix`, `qubitChannelShift`, `map_pauli_eq_pauli_qubitChannelMatrix_mulVec`,
  `map_blochState_eq_blochState_qubitChannel`, `qubitChannel_bloch_ball`,
  `map_pauli_of_map_blochState`, `qubitChannelShift_eq_of_map_blochState`,
  `qubitChannelMatrix_eq_of_map_blochState`.
- `Final.tex:748-752, 793`: `qubitAngleFactor`,
  `bkmMetric_blochState_eq_angle`, `bkmMetric_map_blochState_eq_angle`, `qubitAngleFactor_trig`.
- `Final.tex:771-811`: `bkmMetric_le_of_qubitAffine`,
  `le_bkmMetric_of_qubitAffine`, `qubit_relContractionCoeff_le`, `qubit_le_relExpansionCoeff`,
  `qubit_relContraction_and_le_relExpansion`, `qubit_id_relContraction_and_le_relExpansion`,
  `bkmMetric_map_blochState_eq_top_and_ne_top`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set
open scoped ComplexOrder ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

/-! ### Normalized Angular BKM Factor -/

section AngleFactor

private lemma fin3_dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity

private lemma fin3_dotProduct_self_pos_iff (v : Fin 3 → ℝ) : 0 < v ⬝ᵥ v ↔ v ≠ 0 := by
  refine ⟨fun h h0 ↦ by subst h0; simp at h, fun hne ↦
    lt_of_le_of_ne (fin3_dotProduct_self_nonneg v) fun h0 ↦ hne ?_⟩
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using h0.symm
  ext i; simp only [Pi.zero_apply]
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma fin3_cross_dot_self (w y : Fin 3 → ℝ) :
    (w ⨯₃ y) ⬝ᵥ (w ⨯₃ y) = (w ⬝ᵥ w) * (y ⬝ᵥ y) - (w ⬝ᵥ y) ^ 2 := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring

private lemma fin3_dotProduct_sq_le (w y : Fin 3 → ℝ) : (w ⬝ᵥ y) ^ 2 ≤ (w ⬝ᵥ w) * (y ⬝ᵥ y) := by
  linarith [fin3_dotProduct_self_nonneg (w ⨯₃ y), fin3_cross_dot_self w y]

/-- Normalized angular factor $\tilde{f}(u, v) = \cos^2 \theta + \sin^2 \theta \, f(|u|)$
between Bloch vector `u` and tangent vector `v` (`Final.tex:793`). -/
def qubitAngleFactor (u v : Fin 3 → ℝ) : ℝ :=
  if u = 0 then 1
  else if v = 0 then 1
  else (u ⬝ᵥ v) ^ 2 / ((u ⬝ᵥ u) * (v ⬝ᵥ v)) +
    (1 - (u ⬝ᵥ v) ^ 2 / ((u ⬝ᵥ u) * (v ⬝ᵥ v))) * qubitAuxF (Real.sqrt (u ⬝ᵥ u))

theorem qubitAngleFactor_def (u v : Fin 3 → ℝ) :
    qubitAngleFactor u v =
      if u = 0 then 1
      else if v = 0 then 1
      else (u ⬝ᵥ v) ^ 2 / ((u ⬝ᵥ u) * (v ⬝ᵥ v)) +
        (1 - (u ⬝ᵥ v) ^ 2 / ((u ⬝ᵥ u) * (v ⬝ᵥ v))) * qubitAuxF (Real.sqrt (u ⬝ᵥ u)) := by rfl

@[simp]
theorem qubitAngleFactor_zero_left (v : Fin 3 → ℝ) : qubitAngleFactor 0 v = 1 := by
  simp [qubitAngleFactor_def]

@[simp]
theorem qubitAngleFactor_zero_right (u : Fin 3 → ℝ) : qubitAngleFactor u 0 = 1 := by
  by_cases hu : u = 0 <;> simp [qubitAngleFactor_def, hu]

theorem dotProduct_mul_qubitAngleFactor_eq_qubitBkmFactor (u v : Fin 3 → ℝ) :
    (v ⬝ᵥ v) * qubitAngleFactor u v = qubitBkmFactor u v := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hu_pos : 0 < u ⬝ᵥ u := (fin3_dotProduct_self_pos_iff u).mpr hu
  have hv_pos : 0 < v ⬝ᵥ v := (fin3_dotProduct_self_pos_iff v).mpr hv
  simp only [qubitAngleFactor_def, qubitBkmFactor_def, hu, hv, ↓reduceIte]
  field_simp [hu_pos.ne', hv_pos.ne']

theorem qubitAngleFactor_of_ne_zero {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    qubitAngleFactor u v =
      (u ⬝ᵥ v) ^ 2 / ((u ⬝ᵥ u) * (v ⬝ᵥ v)) * (1 - qubitAuxF (Real.sqrt (u ⬝ᵥ u))) +
        qubitAuxF (Real.sqrt (u ⬝ᵥ u)) := by
  simp only [qubitAngleFactor_def, hu, hv, ↓reduceIte]
  ring

/-- Trigonometric expression for `qubitAngleFactor` (`Final.tex:751, 793`):
when $u \ne 0$, $v \ne 0$, and $u \cdot v = |u| |v| \cos \theta$,
$\tilde{f}(u, v) = \cos^2 \theta + \sin^2 \theta \, f(|u|)$. -/
theorem qubitAngleFactor_trig {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) {θ : ℝ}
    (hθ : u ⬝ᵥ v = Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) * Real.cos θ) :
    qubitAngleFactor u v =
      Real.cos θ ^ 2 + Real.sin θ ^ 2 * qubitAuxF (Real.sqrt (u ⬝ᵥ u)) := by
  have hu_pos : 0 < u ⬝ᵥ u := (fin3_dotProduct_self_pos_iff u).mpr hu
  have hv_pos : 0 < v ⬝ᵥ v := (fin3_dotProduct_self_pos_iff v).mpr hv
  have huv : (u ⬝ᵥ v) ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v) * Real.cos θ ^ 2 := by
    rw [hθ, mul_pow, mul_pow, Real.sq_sqrt hu_pos.le, Real.sq_sqrt hv_pos.le]
  simp only [qubitAngleFactor_def, hu, hv, ↓reduceIte, huv, Real.sin_sq]
  field_simp [hu_pos.ne', hv_pos.ne']

theorem qubitAuxF_le_qubitAngleFactor {u v : Fin 3 → ℝ} (_hu : u ⬝ᵥ u ≤ 1) :
    qubitAuxF (Real.sqrt (u ⬝ᵥ u)) ≤ qubitAngleFactor u v := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hv0 : v = 0
  · simpa [hv0] using qubitAuxF_le_one (Real.sqrt (u ⬝ᵥ u))
  rw [qubitAngleFactor_of_ne_zero hu0 hv0]
  have h1 : 0 ≤ 1 - qubitAuxF (Real.sqrt (u ⬝ᵥ u)) := sub_nonneg.mpr (qubitAuxF_le_one _)
  have h2 : 0 ≤ (u ⬝ᵥ v) ^ 2 / ((u ⬝ᵥ u) * (v ⬝ᵥ v)) :=
    div_nonneg (sq_nonneg _)
      (mul_nonneg (fin3_dotProduct_self_nonneg u) (fin3_dotProduct_self_nonneg v))
  nlinarith

theorem qubitAngleFactor_pos {u v : Fin 3 → ℝ} (hu : u ⬝ᵥ u < 1) :
    0 < qubitAngleFactor u v := by
  have hrt_nn : 0 ≤ Real.sqrt (u ⬝ᵥ u) := Real.sqrt_nonneg _
  have hrt_lt : Real.sqrt (u ⬝ᵥ u) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hu)
  exact lt_of_lt_of_le (qubitAuxF_pos_of_mem_Ico ⟨hrt_nn, hrt_lt⟩)
    (qubitAuxF_le_qubitAngleFactor hu.le)

theorem qubitAngleFactor_le_one (u v : Fin 3 → ℝ) : qubitAngleFactor u v ≤ 1 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hv0 : v = 0
  · simp [hv0]
  have hu_pos : 0 < u ⬝ᵥ u := (fin3_dotProduct_self_pos_iff u).mpr hu0
  have hv_pos : 0 < v ⬝ᵥ v := (fin3_dotProduct_self_pos_iff v).mpr hv0
  have hcs : (u ⬝ᵥ v) ^ 2 / ((u ⬝ᵥ u) * (v ⬝ᵥ v)) ≤ 1 :=
    (div_le_one (mul_pos hu_pos hv_pos)).mpr (fin3_dotProduct_sq_le u v)
  have hf_le : qubitAuxF (Real.sqrt (u ⬝ᵥ u)) ≤ 1 := qubitAuxF_le_one _
  have hc_nn : 0 ≤ 1 - (u ⬝ᵥ v) ^ 2 / ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := sub_nonneg.mpr hcs
  simp only [qubitAngleFactor_def, hu0, hv0, ↓reduceIte]
  nlinarith

/-- **Lemma 4.4, angular-factor form** (`Final.tex:751`): for `w ⬝ᵥ w < 1`,
$g_{\rho}(\vec{y}\cdot\vec{\sigma}) =
\frac{4 |\vec{y}|^2}{1 - |\vec{w}|^2}\,\mathrm{qubitAngleFactor}(w, y)$. -/
theorem bkmMetric_blochState_eq_angle {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w < 1) (y : Fin 3 → ℝ) :
    Matrix.bkmMetric (blochState w) (TauCeti.pauli y) =
      ENNReal.ofReal (4 * (y ⬝ᵥ y) / (1 - w ⬝ᵥ w) * qubitAngleFactor w y) := by
  rw [bkmMetric_blochState_eq hw y, ← dotProduct_mul_qubitAngleFactor_eq_qubitBkmFactor w y]
  congr 1; ring

end AngleFactor

/-! ### Canonical Affine Bloch Representation of Qubit Channels -/

section QubitAffine

/-- Injectivity of the Bloch parameterization `blochState`. -/
theorem blochState_injective : Function.Injective blochState := by
  intro u v h
  have h1 : ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli u) =
      ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli v) := by
    simpa only [blochState_def] using h
  have h2 := smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ)
    (by norm_num : ((1 / 2 : ℝ) : ℂ) ≠ 0) h1
  exact TauCeti.pauli_injective (add_left_cancel h2)

/-- Canonical $3 \times 3$ Bloch matrix $T_{\mathcal{N}}$ of a qubit quantum channel
$\mathcal{N}$ (`Final.tex:728`). -/
def qubitChannelMatrix (N : QuantumChannel (Fin 2) (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ TauCeti.pauliCoord (N (TauCeti.pauli (Pi.single j (1 : ℝ)))) i

theorem qubitChannelMatrix_def (N : QuantumChannel (Fin 2) (Fin 2)) :
    qubitChannelMatrix N =
      Matrix.of fun i j ↦ TauCeti.pauliCoord (N (TauCeti.pauli (Pi.single j (1 : ℝ)))) i := by
  rfl

@[simp]
theorem qubitChannelMatrix_apply (N : QuantumChannel (Fin 2) (Fin 2)) (i j : Fin 3) :
    qubitChannelMatrix N i j =
      TauCeti.pauliCoord (N (TauCeti.pauli (Pi.single j (1 : ℝ)))) i := by rfl

/-- Canonical Bloch shift vector $\vec{t}_{\mathcal{N}}$ of a qubit quantum channel
$\mathcal{N}$ (`Final.tex:732`). -/
def qubitChannelShift (N : QuantumChannel (Fin 2) (Fin 2)) : Fin 3 → ℝ :=
  TauCeti.pauliCoord (N (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1)

theorem qubitChannelShift_def (N : QuantumChannel (Fin 2) (Fin 2)) :
    qubitChannelShift N = TauCeti.pauliCoord (N (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1) := by rfl

/-- Action of a qubit quantum channel on traceless Hermitian operators via its canonical
$3 \times 3$ Bloch matrix: $\mathcal{N}(\vec{y}\cdot\vec{\sigma}) = (T_{\mathcal{N}}\vec{y})
\cdot\vec{\sigma}$. -/
theorem map_pauli_eq_pauli_qubitChannelMatrix_mulVec (N : QuantumChannel (Fin 2) (Fin 2))
    (y : Fin 3 → ℝ) :
    N (TauCeti.pauli y) = TauCeti.pauli (qubitChannelMatrix N *ᵥ y) := by
  have hy : y = ∑ j : Fin 3, y j • Pi.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hN_basis (j : Fin 3) :
      N (TauCeti.pauli (Pi.single j (1 : ℝ))) =
        TauCeti.pauli (TauCeti.pauliCoord (N (TauCeti.pauli (Pi.single j (1 : ℝ))))) := by
    refine (TauCeti.pauli_pauliCoord ?_ ?_).symm
    · exact N.map_isHermitian (TauCeti.isHermitian_pauli _)
    · rw [N.map_trace, TauCeti.trace_pauli]
  have hmul : qubitChannelMatrix N *ᵥ y =
      ∑ j : Fin 3, y j • TauCeti.pauliCoord (N (TauCeti.pauli (Pi.single j (1 : ℝ)))) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      qubitChannelMatrix_apply, mul_comm]
  conv_lhs => rw [hy, ← N.toLinearMap_apply, map_sum, map_sum]
  rw [hmul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [N.toLinearMap_apply, TauCeti.pauli.map_smul, N.map_smul_real, hN_basis]
  rw [TauCeti.pauli.map_smul]

/-- Action of a qubit quantum channel on Bloch states (`Final.tex:740`):
$\mathcal{N}(\rho(\vec{w})) = \rho(T_{\mathcal{N}}\vec{w} + \vec{t}_{\mathcal{N}})$. -/
theorem map_blochState_eq_blochState_qubitChannel (N : QuantumChannel (Fin 2) (Fin 2))
    (w : Fin 3 → ℝ) :
    N (blochState w) = blochState (qubitChannelMatrix N *ᵥ w + qubitChannelShift N) := by
  have h1 : N (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = TauCeti.pauli (qubitChannelShift N) := by
    rw [qubitChannelShift_def]
    refine (TauCeti.pauli_pauliCoord ?_ ?_).symm
    · exact (N.map_isHermitian Matrix.isHermitian_one).sub Matrix.isHermitian_one
    · simp [Matrix.trace_sub, N.map_trace]
  have hN1 : N (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 + TauCeti.pauli (qubitChannelShift N) := by
    rw [← h1, add_sub_cancel]
  rw [blochState_def, blochState_def, N.map_smul, N.map_add, hN1,
    map_pauli_eq_pauli_qubitChannelMatrix_mulVec, TauCeti.pauli.map_add]
  abel_nf

/-- Bloch-ball preservation (`Final.tex:742`): if $|\vec{w}|^2 \le 1$ then
$|T_{\mathcal{N}}\vec{w} + \vec{t}_{\mathcal{N}}|^2 \le 1$. -/
theorem qubitChannel_bloch_ball (N : QuantumChannel (Fin 2) (Fin 2))
    {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w ≤ 1) :
    (qubitChannelMatrix N *ᵥ w + qubitChannelShift N) ⬝ᵥ
        (qubitChannelMatrix N *ᵥ w + qubitChannelShift N) ≤ 1 := by
  rw [← blochState_isDensityMatrix_iff, ← map_blochState_eq_blochState_qubitChannel]
  exact N.map_isDensityMatrix ((blochState_isDensityMatrix_iff w).mpr hw)

/-- Any affine Bloch-ball representation $(T, \vec{t})$ of a qubit quantum channel `N`
on `blochState` determines its action on all traceless Hermitian operators
`TauCeti.pauli y` as $\mathcal{N}(\vec{y}\cdot\vec{\sigma}) = (T\vec{y})\cdot\vec{\sigma}$. -/
theorem map_pauli_of_map_blochState (N : QuantumChannel (Fin 2) (Fin 2))
    (T : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ)
    (hN : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → N (blochState w) = blochState (T *ᵥ w + t))
    (y : Fin 3 → ℝ) :
    N (TauCeti.pauli y) = TauCeti.pauli (T *ᵥ y) := by
  by_cases hy : y = 0
  · subst hy; simp
  have h0 : N (blochState 0) = blochState t := by simpa using hN 0 (by simp)
  have hy_pos : 0 < y ⬝ᵥ y := (fin3_dotProduct_self_pos_iff y).mpr hy
  let r : ℝ := Real.sqrt (y ⬝ᵥ y)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hy_pos
  let u : Fin 3 → ℝ := r⁻¹ • y
  have hu : u ⬝ᵥ u ≤ 1 := by
    have heq : u ⬝ᵥ u = 1 := by
      simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hy_pos.le, inv_mul_cancel₀ hy_pos.ne']
    exact heq.le
  have hdiff : N (blochState u) - N (blochState 0) =
      ((1 / 2 : ℝ) : ℂ) • N (TauCeti.pauli u) := by
    rw [blochState_def, blochState_def, N.map_smul, N.map_smul, N.map_add, map_zero, add_zero,
      ← smul_sub, add_sub_cancel_left]
  have hdiffR : blochState (T *ᵥ u + t) - blochState t =
      ((1 / 2 : ℝ) : ℂ) • TauCeti.pauli (T *ᵥ u) := by
    rw [blochState_def, blochState_def, TauCeti.pauli.map_add, ← smul_sub,
      add_sub_add_left_eq_sub, add_sub_cancel_right]
  have hNu_pauli : ((1 / 2 : ℝ) : ℂ) • N (TauCeti.pauli u) =
      ((1 / 2 : ℝ) : ℂ) • TauCeti.pauli (T *ᵥ u) := by
    rw [← hdiff, ← hdiffR, hN u hu, h0]
  have hu_pauli : N (TauCeti.pauli u) = TauCeti.pauli (T *ᵥ u) :=
    smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (by norm_num : ((1 / 2 : ℝ) : ℂ) ≠ 0)
      hNu_pauli
  have hy_eq : y = r • u := by simp [u, r, smul_smul, mul_inv_cancel₀ hr_pos.ne']
  conv_lhs => rw [hy_eq]
  rw [TauCeti.pauli.map_smul, N.map_smul_real, hu_pauli, ← TauCeti.pauli.map_smul,
    ← Matrix.mulVec_smul, ← hy_eq]

/-- Uniqueness of the Bloch shift vector $\vec{t}_{\mathcal{N}}$ in any affine Bloch-ball
representation of `N` (`Final.tex:713`). -/
theorem qubitChannelShift_eq_of_map_blochState (N : QuantumChannel (Fin 2) (Fin 2))
    (T : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ)
    (hN : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → N (blochState w) = blochState (T *ᵥ w + t)) :
    qubitChannelShift N = t := by
  apply blochState_injective
  have h0 := hN 0 (by simp)
  rw [Matrix.mulVec_zero, zero_add] at h0
  have hc := map_blochState_eq_blochState_qubitChannel N 0
  rw [Matrix.mulVec_zero, zero_add] at hc
  exact hc.symm.trans h0

/-- Uniqueness of the Bloch matrix $T_{\mathcal{N}}$ in any affine Bloch-ball
representation of `N` (`Final.tex:713`). -/
theorem qubitChannelMatrix_eq_of_map_blochState (N : QuantumChannel (Fin 2) (Fin 2))
    (T : Matrix (Fin 3) (Fin 3) ℝ) (t : Fin 3 → ℝ)
    (hN : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → N (blochState w) = blochState (T *ᵥ w + t)) :
    qubitChannelMatrix N = T := by
  ext i j
  have hpauli : TauCeti.pauli (qubitChannelMatrix N *ᵥ Pi.single j (1 : ℝ)) =
      TauCeti.pauli (T *ᵥ Pi.single j (1 : ℝ)) := by
    rw [← map_pauli_eq_pauli_qubitChannelMatrix_mulVec,
      map_pauli_of_map_blochState N T t hN]
  have hvec := congrFun (TauCeti.pauli_injective hpauli) i
  simpa [Matrix.mulVec_single] using hvec

/-- Channel-output BKM metric in affine Bloch form (`Final.tex:751`): if
$|T_{\mathcal{N}}\vec{w} + \vec{t}_{\mathcal{N}}|^2 < 1$, then
$g_{\mathcal{N}(\rho)}(\mathcal{N}(\vec{y}\cdot\vec{\sigma})) =
\frac{4|T_{\mathcal{N}}\vec{y}|^2}{1 - |T_{\mathcal{N}}\vec{w} + \vec{t}_{\mathcal{N}}|^2}
\tilde{f}(T_{\mathcal{N}}\vec{w} + \vec{t}_{\mathcal{N}}, T_{\mathcal{N}}\vec{y})$. -/
theorem bkmMetric_map_blochState_eq_angle (N : QuantumChannel (Fin 2) (Fin 2))
    {w : Fin 3 → ℝ}
    (hNw : (qubitChannelMatrix N *ᵥ w + qubitChannelShift N) ⬝ᵥ
      (qubitChannelMatrix N *ᵥ w + qubitChannelShift N) < 1)
    (y : Fin 3 → ℝ) :
    Matrix.bkmMetric (N (blochState w)) (N (TauCeti.pauli y)) =
      ENNReal.ofReal (4 * ((qubitChannelMatrix N *ᵥ y) ⬝ᵥ (qubitChannelMatrix N *ᵥ y)) /
        (1 - (qubitChannelMatrix N *ᵥ w + qubitChannelShift N) ⬝ᵥ
          (qubitChannelMatrix N *ᵥ w + qubitChannelShift N)) *
        qubitAngleFactor (qubitChannelMatrix N *ᵥ w + qubitChannelShift N)
          (qubitChannelMatrix N *ᵥ y)) := by
  rw [map_blochState_eq_blochState_qubitChannel, map_pauli_eq_pauli_qubitChannelMatrix_mulVec]
  exact bkmMetric_blochState_eq_angle hNw (qubitChannelMatrix N *ᵥ y)

end QubitAffine

/-! ### Lemma 4.5: General Qubit BKM Comparison Criteria -/

section Lemma45

private lemma le_relExpansionCoeff_of_bkmMetric
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {c : ℝ} (hc : 0 ≤ c)
    (hbkm : ∀ ω X : Matrix m m ℂ,
      ω.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
      ENNReal.ofReal c * Matrix.bkmMetric (M ω) (M X) ≤ Matrix.bkmMetric (N ω) (N X)) :
    ENNReal.ofReal c ≤ relExpansionCoeff N M := by
  refine le_relExpansionCoeff_of_forall N M hc fun ρ σ hρ hσ hker ↦ ?_
  have hNrel := (N.map_posSemidef hρ.posSemidef).relativeEntropy_eq_lintegral_bkmMetric
    (N.map_posSemidef hσ.posSemidef) (by simp [hρ.trace, hσ.trace])
    (N.ker_le_map hρ.posSemidef hσ.posSemidef hker)
  have hMrel := (M.map_posSemidef hρ.posSemidef).relativeEntropy_eq_lintegral_bkmMetric
    (M.map_posSemidef hσ.posSemidef) (by simp [hρ.trace, hσ.trace])
    (M.ker_le_map hρ.posSemidef hσ.posSemidef hker)
  rw [hNrel, hMrel, ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff,
    ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo
    (Filter.Eventually.of_forall fun t ht ↦ ?_)
  have hω : (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ).IsDensityMatrix := by
    rw [Complex.coe_smul, Complex.coe_smul]
    exact hσ.convexComb hρ ⟨ht.1.le, ht.2.le⟩
  have hstep := hbkm _ _ hω (hρ.isHermitian.sub hσ.isHermitian) (by simp [hρ.trace, hσ.trace])
  simp only [N.map_add, N.map_smul, N.map_sub, M.map_add, M.map_smul, M.map_sub] at hstep
  calc ENNReal.ofReal c * (ENNReal.ofReal (1 - t) *
        Matrix.bkmMetric (((1 - t : ℝ) : ℂ) • M σ + (t : ℂ) • M ρ) (M ρ - M σ))
      = ENNReal.ofReal (1 - t) * (ENNReal.ofReal c *
          Matrix.bkmMetric (((1 - t : ℝ) : ℂ) • M σ + (t : ℂ) • M ρ) (M ρ - M σ)) :=
        mul_left_comm _ _ _
    _ ≤ ENNReal.ofReal (1 - t) *
          Matrix.bkmMetric (((1 - t : ℝ) : ℂ) • N σ + (t : ℂ) • N ρ) (N ρ - N σ) :=
        mul_le_mul_of_nonneg_left hstep zero_le

private lemma relContractionCoeff_le_of_bkmMetric
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (N : QuantumChannel m n₁) (M : QuantumChannel m n₂)
    {C : ℝ} (hC : 0 ≤ C)
    (hbkm : ∀ ω X : Matrix m m ℂ,
      ω.IsDensityMatrix → X.IsHermitian → X.trace = 0 →
      Matrix.bkmMetric (N ω) (N X) ≤ ENNReal.ofReal C * Matrix.bkmMetric (M ω) (M X)) :
    relContractionCoeff N M ≤ ENNReal.ofReal C := by
  refine relContractionCoeff_le_of_forall N M hC fun ρ σ hρ hσ hker ↦ ?_
  have hNrel := (N.map_posSemidef hρ.posSemidef).relativeEntropy_eq_lintegral_bkmMetric
    (N.map_posSemidef hσ.posSemidef) (by simp [hρ.trace, hσ.trace])
    (N.ker_le_map hρ.posSemidef hσ.posSemidef hker)
  have hMrel := (M.map_posSemidef hρ.posSemidef).relativeEntropy_eq_lintegral_bkmMetric
    (M.map_posSemidef hσ.posSemidef) (by simp [hρ.trace, hσ.trace])
    (M.ker_le_map hρ.posSemidef hσ.posSemidef hker)
  rw [hNrel, hMrel, ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff,
    ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo
    (Filter.Eventually.of_forall fun t ht ↦ ?_)
  have hω : (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ).IsDensityMatrix := by
    rw [Complex.coe_smul, Complex.coe_smul]
    exact hσ.convexComb hρ ⟨ht.1.le, ht.2.le⟩
  have hstep := hbkm _ _ hω (hρ.isHermitian.sub hσ.isHermitian) (by simp [hρ.trace, hσ.trace])
  simp only [N.map_add, N.map_smul, N.map_sub, M.map_add, M.map_smul, M.map_sub] at hstep
  calc ENNReal.ofReal (1 - t) *
        Matrix.bkmMetric (((1 - t : ℝ) : ℂ) • N σ + (t : ℂ) • N ρ) (N ρ - N σ)
      ≤ ENNReal.ofReal (1 - t) * (ENNReal.ofReal C *
          Matrix.bkmMetric (((1 - t : ℝ) : ℂ) • M σ + (t : ℂ) • M ρ) (M ρ - M σ)) :=
        mul_le_mul_of_nonneg_left hstep zero_le
    _ = ENNReal.ofReal C * (ENNReal.ofReal (1 - t) *
          Matrix.bkmMetric (((1 - t : ℝ) : ℂ) • M σ + (t : ℂ) • M ρ) (M ρ - M σ)) :=
        mul_left_comm _ _ _

/-- Pointwise BKM metric upper bound for qubit channels in affine Bloch representation
(`Final.tex:780-803`, one-sided contraction part). -/
theorem bkmMetric_le_of_qubitAffine
    (N M : QuantumChannel (Fin 2) (Fin 2))
    (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) (t₁ t₂ : Fin 3 → ℝ)
    (hN : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → N (blochState w) = blochState (T₁ *ᵥ w + t₁))
    (hM : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → M (blochState w) = blochState (T₂ *ᵥ w + t₂))
    {c₂ c₃ c₆ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₆ : 0 < c₆)
    (h1 : ∀ y : Fin 3 → ℝ,
      c₂ * Real.sqrt ((T₁ *ᵥ y) ⬝ᵥ (T₁ *ᵥ y)) ≤ Real.sqrt ((T₂ *ᵥ y) ⬝ᵥ (T₂ *ᵥ y)))
    (h2 : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 →
      1 - (T₂ *ᵥ w + t₂) ⬝ᵥ (T₂ *ᵥ w + t₂) ≤ c₃ * (1 - (T₁ *ᵥ w + t₁) ⬝ᵥ (T₁ *ᵥ w + t₁)))
    (h3 : ∀ w y : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → T₁ *ᵥ y ≠ 0 →
      c₆ * qubitAngleFactor (T₁ *ᵥ w + t₁) (T₁ *ᵥ y) ≤
        qubitAngleFactor (T₂ *ᵥ w + t₂) (T₂ *ᵥ y))
    {ω X : Matrix (Fin 2) (Fin 2) ℂ} (hω : ω.IsDensityMatrix)
    (hX : X.IsHermitian) (hXtr : X.trace = 0) :
    Matrix.bkmMetric (N ω) (N X) ≤
      ENNReal.ofReal (c₃ / (c₂ ^ 2 * c₆)) * Matrix.bkmMetric (M ω) (M X) := by
  obtain ⟨w, hw, rfl⟩ := (isDensityMatrix_fin_two_iff_exists_blochState ω).mp hω
  let y := TauCeti.pauliCoord X
  have hXeq : X = TauCeti.pauli y := (TauCeti.pauli_pauliCoord hX hXtr).symm
  rw [hXeq, hN w hw, hM w hw,
    map_pauli_of_map_blochState N T₁ t₁ hN y,
    map_pauli_of_map_blochState M T₂ t₂ hM y]
  set u₁ := T₁ *ᵥ w + t₁; set u₂ := T₂ *ᵥ w + t₂
  set v₁ := T₁ *ᵥ y; set v₂ := T₂ *ᵥ y
  have hu₁_le : u₁ ⬝ᵥ u₁ ≤ 1 := by
    rw [← blochState_isDensityMatrix_iff, ← hN w hw]
    exact N.map_isDensityMatrix ((blochState_isDensityMatrix_iff w).mpr hw)
  have hu₂_le : u₂ ⬝ᵥ u₂ ≤ 1 := by
    rw [← blochState_isDensityMatrix_iff, ← hM w hw]
    exact M.map_isDensityMatrix ((blochState_isDensityMatrix_iff w).mpr hw)
  by_cases hv₁ : v₁ = 0
  · simp [hv₁]
  have hv₁_pos : 0 < v₁ ⬝ᵥ v₁ := (fin3_dotProduct_self_pos_iff v₁).mpr hv₁
  have hv₂_sqrt : 0 < Real.sqrt (v₂ ⬝ᵥ v₂) :=
    lt_of_lt_of_le (mul_pos hc₂ (Real.sqrt_pos.mpr hv₁_pos)) (h1 y)
  have hv₂_pos : 0 < v₂ ⬝ᵥ v₂ := by
    by_contra hle; push Not at hle; linarith [Real.sqrt_eq_zero'.mpr hle]
  have hv₂ : v₂ ≠ 0 := (fin3_dotProduct_self_pos_iff v₂).mp hv₂_pos
  have hC_pos : 0 < c₃ / (c₂ ^ 2 * c₆) := by positivity
  rcases hu₁_le.eq_or_lt with hu₁_eq | hu₁_lt
  · have hu₂_eq : u₂ ⬝ᵥ u₂ = 1 := by
      have hsub := h2 w hw; rw [hu₁_eq, sub_self, mul_zero] at hsub; linarith
    rw [bkmMetric_blochState_pure_eq_top hu₁_eq hv₁,
      bkmMetric_blochState_pure_eq_top hu₂_eq hv₂,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
  · rcases hu₂_le.eq_or_lt with hu₂_eq | hu₂_lt
    · rw [bkmMetric_blochState_pure_eq_top hu₂_eq hv₂,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
      exact le_top
    · rw [bkmMetric_blochState_eq_angle hu₁_lt v₁, bkmMetric_blochState_eq_angle hu₂_lt v₂,
        ← ENNReal.ofReal_mul hC_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hv_sq : c₂ ^ 2 * (v₁ ⬝ᵥ v₁) ≤ v₂ ⬝ᵥ v₂ := by
        have h1y := h1 y
        have hnn1 : 0 ≤ c₂ * Real.sqrt (v₁ ⬝ᵥ v₁) := mul_nonneg hc₂.le (Real.sqrt_nonneg _)
        have hsq : (c₂ * Real.sqrt (v₁ ⬝ᵥ v₁)) ^ 2 ≤ (Real.sqrt (v₂ ⬝ᵥ v₂)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (v₂ ⬝ᵥ v₂)]
        rwa [mul_pow, Real.sq_sqrt hv₁_pos.le,
          Real.sq_sqrt (fin3_dotProduct_self_nonneg v₂)] at hsq
      have h1u₁ : 0 < 1 - u₁ ⬝ᵥ u₁ := sub_pos.mpr hu₁_lt
      have h1u₂ : 0 < 1 - u₂ ⬝ᵥ u₂ := sub_pos.mpr hu₂_lt
      have h2' := h2 w hw
      have h3' := h3 w y hw hv₁
      have hf₁ : 0 < qubitAngleFactor u₁ v₁ := qubitAngleFactor_pos hu₁_lt
      have hf₂ : 0 < qubitAngleFactor u₂ v₂ := qubitAngleFactor_pos hu₂_lt
      have hratio_v : v₁ ⬝ᵥ v₁ ≤ v₂ ⬝ᵥ v₂ / c₂ ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hc₂)).mpr (by linarith)
      have hratio_u : (1 - u₁ ⬝ᵥ u₁)⁻¹ ≤ c₃ * (1 - u₂ ⬝ᵥ u₂)⁻¹ := by
        rw [inv_eq_one_div, le_mul_inv_iff₀ h1u₂, div_mul_eq_mul_div, div_le_iff₀ h1u₁]
        linarith
      have hratio_f : qubitAngleFactor u₁ v₁ ≤ qubitAngleFactor u₂ v₂ / c₆ :=
        (le_div_iff₀ hc₆).mpr (by linarith)
      calc 4 * (v₁ ⬝ᵥ v₁) / (1 - u₁ ⬝ᵥ u₁) * qubitAngleFactor u₁ v₁
          = 4 * (v₁ ⬝ᵥ v₁) * (1 - u₁ ⬝ᵥ u₁)⁻¹ * qubitAngleFactor u₁ v₁ := by ring
        _ ≤ 4 * (v₂ ⬝ᵥ v₂ / c₂ ^ 2) * (c₃ * (1 - u₂ ⬝ᵥ u₂)⁻¹) *
              (qubitAngleFactor u₂ v₂ / c₆) := by gcongr
        _ = c₃ / (c₂ ^ 2 * c₆) * (4 * (v₂ ⬝ᵥ v₂) / (1 - u₂ ⬝ᵥ u₂) *
              qubitAngleFactor u₂ v₂) := by ring

/-- Pointwise BKM metric lower bound for qubit channels in affine Bloch representation
(`Final.tex:780-803`, one-sided expansion part). -/
theorem le_bkmMetric_of_qubitAffine
    (N M : QuantumChannel (Fin 2) (Fin 2))
    (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) (t₁ t₂ : Fin 3 → ℝ)
    (hN : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → N (blochState w) = blochState (T₁ *ᵥ w + t₁))
    (hM : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → M (blochState w) = blochState (T₂ *ᵥ w + t₂))
    {c₁ c₄ c₅ : ℝ} (hc₁ : 0 < c₁) (hc₄ : 0 < c₄) (hc₅ : 0 < c₅)
    (h1 : ∀ y : Fin 3 → ℝ,
      Real.sqrt ((T₂ *ᵥ y) ⬝ᵥ (T₂ *ᵥ y)) ≤ c₁ * Real.sqrt ((T₁ *ᵥ y) ⬝ᵥ (T₁ *ᵥ y)))
    (h2 : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 →
      c₄ * (1 - (T₁ *ᵥ w + t₁) ⬝ᵥ (T₁ *ᵥ w + t₁)) ≤ 1 - (T₂ *ᵥ w + t₂) ⬝ᵥ (T₂ *ᵥ w + t₂))
    (h3 : ∀ w y : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → T₂ *ᵥ y ≠ 0 →
      qubitAngleFactor (T₂ *ᵥ w + t₂) (T₂ *ᵥ y) ≤
        c₅ * qubitAngleFactor (T₁ *ᵥ w + t₁) (T₁ *ᵥ y))
    {ω X : Matrix (Fin 2) (Fin 2) ℂ} (hω : ω.IsDensityMatrix)
    (hX : X.IsHermitian) (hXtr : X.trace = 0) :
    ENNReal.ofReal (c₄ / (c₁ ^ 2 * c₅)) * Matrix.bkmMetric (M ω) (M X) ≤
      Matrix.bkmMetric (N ω) (N X) := by
  obtain ⟨w, hw, rfl⟩ := (isDensityMatrix_fin_two_iff_exists_blochState ω).mp hω
  let y := TauCeti.pauliCoord X
  have hXeq : X = TauCeti.pauli y := (TauCeti.pauli_pauliCoord hX hXtr).symm
  rw [hXeq, hN w hw, hM w hw,
    map_pauli_of_map_blochState N T₁ t₁ hN y,
    map_pauli_of_map_blochState M T₂ t₂ hM y]
  set u₁ := T₁ *ᵥ w + t₁; set u₂ := T₂ *ᵥ w + t₂
  set v₁ := T₁ *ᵥ y; set v₂ := T₂ *ᵥ y
  have hu₁_le : u₁ ⬝ᵥ u₁ ≤ 1 := by
    rw [← blochState_isDensityMatrix_iff, ← hN w hw]
    exact N.map_isDensityMatrix ((blochState_isDensityMatrix_iff w).mpr hw)
  have hu₂_le : u₂ ⬝ᵥ u₂ ≤ 1 := by
    rw [← blochState_isDensityMatrix_iff, ← hM w hw]
    exact M.map_isDensityMatrix ((blochState_isDensityMatrix_iff w).mpr hw)
  by_cases hv₂ : v₂ = 0
  · simp [hv₂]
  have hv₂_pos : 0 < v₂ ⬝ᵥ v₂ := (fin3_dotProduct_self_pos_iff v₂).mpr hv₂
  have hv₁_sqrt : 0 < Real.sqrt (v₁ ⬝ᵥ v₁) :=
    (mul_pos_iff_of_pos_left hc₁).mp (lt_of_lt_of_le (Real.sqrt_pos.mpr hv₂_pos) (h1 y))
  have hv₁_pos : 0 < v₁ ⬝ᵥ v₁ := by
    by_contra hle; push Not at hle; linarith [Real.sqrt_eq_zero'.mpr hle]
  have hv₁ : v₁ ≠ 0 := (fin3_dotProduct_self_pos_iff v₁).mp hv₁_pos
  rcases hu₁_le.eq_or_lt with hu₁_eq | hu₁_lt
  · rw [bkmMetric_blochState_pure_eq_top hu₁_eq hv₁]; exact le_top
  rcases hu₂_le.eq_or_lt with hu₂_eq | hu₂_lt
  · have hsub := h2 w hw; rw [hu₂_eq, sub_self] at hsub
    have h1u₁ : 0 < 1 - u₁ ⬝ᵥ u₁ := sub_pos.mpr hu₁_lt
    linarith [mul_pos hc₄ h1u₁]
  · have hc_pos : 0 < c₄ / (c₁ ^ 2 * c₅) := by positivity
    rw [bkmMetric_blochState_eq_angle hu₁_lt v₁, bkmMetric_blochState_eq_angle hu₂_lt v₂,
      ← ENNReal.ofReal_mul hc_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv_sq : v₂ ⬝ᵥ v₂ ≤ c₁ ^ 2 * (v₁ ⬝ᵥ v₁) := by
      have h1y := h1 y
      have hnn1 : 0 ≤ c₁ * Real.sqrt (v₁ ⬝ᵥ v₁) := mul_nonneg hc₁.le (Real.sqrt_nonneg _)
      have hsq : (Real.sqrt (v₂ ⬝ᵥ v₂)) ^ 2 ≤ (c₁ * Real.sqrt (v₁ ⬝ᵥ v₁)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (v₂ ⬝ᵥ v₂)]
      rwa [mul_pow, Real.sq_sqrt hv₂_pos.le,
        Real.sq_sqrt (fin3_dotProduct_self_nonneg v₁)] at hsq
    have h1u₁ : 0 < 1 - u₁ ⬝ᵥ u₁ := sub_pos.mpr hu₁_lt
    have h1u₂ : 0 < 1 - u₂ ⬝ᵥ u₂ := sub_pos.mpr hu₂_lt
    have h2' := h2 w hw
    have h3' := h3 w y hw hv₂
    have hf₁ : 0 < qubitAngleFactor u₁ v₁ := qubitAngleFactor_pos hu₁_lt
    have hf₂ : 0 < qubitAngleFactor u₂ v₂ := qubitAngleFactor_pos hu₂_lt
    have hratio_v : v₂ ⬝ᵥ v₂ / c₁ ^ 2 ≤ v₁ ⬝ᵥ v₁ :=
      (div_le_iff₀ (sq_pos_of_pos hc₁)).mpr (by linarith)
    have hratio_u : c₄ * (1 - u₂ ⬝ᵥ u₂)⁻¹ ≤ (1 - u₁ ⬝ᵥ u₁)⁻¹ := by
      rw [inv_eq_one_div (1 - u₂ ⬝ᵥ u₂), inv_eq_one_div (1 - u₁ ⬝ᵥ u₁), mul_one_div,
        div_le_div_iff₀ h1u₂ h1u₁]
      linarith
    have hratio_f : qubitAngleFactor u₂ v₂ / c₅ ≤ qubitAngleFactor u₁ v₁ :=
      (div_le_iff₀ hc₅).mpr (by linarith)
    calc c₄ / (c₁ ^ 2 * c₅) * (4 * (v₂ ⬝ᵥ v₂) / (1 - u₂ ⬝ᵥ u₂) * qubitAngleFactor u₂ v₂)
        = 4 * (v₂ ⬝ᵥ v₂ / c₁ ^ 2) * (c₄ * (1 - u₂ ⬝ᵥ u₂)⁻¹) *
            (qubitAngleFactor u₂ v₂ / c₅) := by ring
      _ ≤ 4 * (v₁ ⬝ᵥ v₁) * (1 - u₁ ⬝ᵥ u₁)⁻¹ * qubitAngleFactor u₁ v₁ := by gcongr
      _ = 4 * (v₁ ⬝ᵥ v₁) / (1 - u₁ ⬝ᵥ u₁) * qubitAngleFactor u₁ v₁ := by ring

/-- **Lemma 4.5 (contraction upper bound)** (`Final.tex:771-803`):
$\eta_{\mathcal{N}, \mathcal{M}} \le \frac{c_3}{c_2^2 c_6}$ from one-sided affine Bloch
estimates. -/
theorem qubit_relContractionCoeff_le
    (N M : QuantumChannel (Fin 2) (Fin 2))
    (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) (t₁ t₂ : Fin 3 → ℝ)
    (hN : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → N (blochState w) = blochState (T₁ *ᵥ w + t₁))
    (hM : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → M (blochState w) = blochState (T₂ *ᵥ w + t₂))
    {c₂ c₃ c₆ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₆ : 0 < c₆)
    (h1 : ∀ y : Fin 3 → ℝ,
      c₂ * Real.sqrt ((T₁ *ᵥ y) ⬝ᵥ (T₁ *ᵥ y)) ≤ Real.sqrt ((T₂ *ᵥ y) ⬝ᵥ (T₂ *ᵥ y)))
    (h2 : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 →
      1 - (T₂ *ᵥ w + t₂) ⬝ᵥ (T₂ *ᵥ w + t₂) ≤ c₃ * (1 - (T₁ *ᵥ w + t₁) ⬝ᵥ (T₁ *ᵥ w + t₁)))
    (h3 : ∀ w y : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → T₁ *ᵥ y ≠ 0 →
      c₆ * qubitAngleFactor (T₁ *ᵥ w + t₁) (T₁ *ᵥ y) ≤
        qubitAngleFactor (T₂ *ᵥ w + t₂) (T₂ *ᵥ y)) :
    relContractionCoeff N M ≤ ENNReal.ofReal (c₃ / (c₂ ^ 2 * c₆)) :=
  relContractionCoeff_le_of_bkmMetric N M (by positivity) fun _ _ hω hX hXtr ↦
    bkmMetric_le_of_qubitAffine N M T₁ T₂ t₁ t₂ hN hM hc₂ hc₃ hc₆ h1 h2 h3 hω hX hXtr

/-- **Lemma 4.5 (expansion lower bound)** (`Final.tex:771-803`):
$\widecheck{\eta}_{\mathcal{N}, \mathcal{M}} \ge \frac{c_4}{c_1^2 c_5}$ from one-sided affine
Bloch estimates. -/
theorem qubit_le_relExpansionCoeff
    (N M : QuantumChannel (Fin 2) (Fin 2))
    (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) (t₁ t₂ : Fin 3 → ℝ)
    (hN : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → N (blochState w) = blochState (T₁ *ᵥ w + t₁))
    (hM : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → M (blochState w) = blochState (T₂ *ᵥ w + t₂))
    {c₁ c₄ c₅ : ℝ} (hc₁ : 0 < c₁) (hc₄ : 0 < c₄) (hc₅ : 0 < c₅)
    (h1 : ∀ y : Fin 3 → ℝ,
      Real.sqrt ((T₂ *ᵥ y) ⬝ᵥ (T₂ *ᵥ y)) ≤ c₁ * Real.sqrt ((T₁ *ᵥ y) ⬝ᵥ (T₁ *ᵥ y)))
    (h2 : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 →
      c₄ * (1 - (T₁ *ᵥ w + t₁) ⬝ᵥ (T₁ *ᵥ w + t₁)) ≤ 1 - (T₂ *ᵥ w + t₂) ⬝ᵥ (T₂ *ᵥ w + t₂))
    (h3 : ∀ w y : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → T₂ *ᵥ y ≠ 0 →
      qubitAngleFactor (T₂ *ᵥ w + t₂) (T₂ *ᵥ y) ≤
        c₅ * qubitAngleFactor (T₁ *ᵥ w + t₁) (T₁ *ᵥ y)) :
    ENNReal.ofReal (c₄ / (c₁ ^ 2 * c₅)) ≤ relExpansionCoeff N M :=
  le_relExpansionCoeff_of_bkmMetric N M (by positivity) fun _ _ hω hX hXtr ↦
    le_bkmMetric_of_qubitAffine N M T₁ T₂ t₁ t₂ hN hM hc₁ hc₄ hc₅ h1 h2 h3 hω hX hXtr

/-- **Lemma 4.5** (`Final.tex:771-803`):
general qubit relative contraction and expansion coefficient bounds via affine Bloch
comparison. -/
theorem qubit_relContraction_and_le_relExpansion
    (N M : QuantumChannel (Fin 2) (Fin 2))
    (T₁ T₂ : Matrix (Fin 3) (Fin 3) ℝ) (t₁ t₂ : Fin 3 → ℝ)
    (hN : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → N (blochState w) = blochState (T₁ *ᵥ w + t₁))
    (hM : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → M (blochState w) = blochState (T₂ *ᵥ w + t₂))
    {c₁ c₂ c₃ c₄ c₅ c₆ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hc₄ : 0 < c₄) (hc₅ : 0 < c₅) (hc₆ : 0 < c₆)
    (h1 : ∀ y : Fin 3 → ℝ,
      c₂ * Real.sqrt ((T₁ *ᵥ y) ⬝ᵥ (T₁ *ᵥ y)) ≤ Real.sqrt ((T₂ *ᵥ y) ⬝ᵥ (T₂ *ᵥ y)) ∧
        Real.sqrt ((T₂ *ᵥ y) ⬝ᵥ (T₂ *ᵥ y)) ≤ c₁ * Real.sqrt ((T₁ *ᵥ y) ⬝ᵥ (T₁ *ᵥ y)))
    (h2 : ∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 →
      c₄ * (1 - (T₁ *ᵥ w + t₁) ⬝ᵥ (T₁ *ᵥ w + t₁)) ≤ 1 - (T₂ *ᵥ w + t₂) ⬝ᵥ (T₂ *ᵥ w + t₂) ∧
        1 - (T₂ *ᵥ w + t₂) ⬝ᵥ (T₂ *ᵥ w + t₂) ≤ c₃ * (1 - (T₁ *ᵥ w + t₁) ⬝ᵥ (T₁ *ᵥ w + t₁)))
    (h3 : ∀ w y : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → T₁ *ᵥ y ≠ 0 →
      c₆ * qubitAngleFactor (T₁ *ᵥ w + t₁) (T₁ *ᵥ y) ≤
        qubitAngleFactor (T₂ *ᵥ w + t₂) (T₂ *ᵥ y) ∧
      qubitAngleFactor (T₂ *ᵥ w + t₂) (T₂ *ᵥ y) ≤
        c₅ * qubitAngleFactor (T₁ *ᵥ w + t₁) (T₁ *ᵥ y)) :
    relContractionCoeff N M ≤ ENNReal.ofReal (c₃ / (c₂ ^ 2 * c₆)) ∧
      ENNReal.ofReal (c₄ / (c₁ ^ 2 * c₅)) ≤ relExpansionCoeff N M := by
  refine ⟨qubit_relContractionCoeff_le N M T₁ T₂ t₁ t₂ hN hM hc₂ hc₃ hc₆
      (fun y ↦ (h1 y).1) (fun w hw ↦ (h2 w hw).2) (fun w y hw hy ↦ (h3 w y hw hy).1),
    qubit_le_relExpansionCoeff N M T₁ T₂ t₁ t₂ hN hM hc₁ hc₄ hc₅
      (fun y ↦ (h1 y).2) (fun w hw ↦ (h2 w hw).1) (fun w y hw hy ↦ ?_)⟩
  have hy₁ : T₁ *ᵥ y ≠ 0 := fun h0 ↦ by
    have hle := (h1 y).2
    rw [h0, dotProduct_zero, Real.sqrt_zero, mul_zero] at hle
    have hpos : 0 < Real.sqrt ((T₂ *ᵥ y) ⬝ᵥ (T₂ *ᵥ y)) :=
      Real.sqrt_pos.mpr ((fin3_dotProduct_self_pos_iff _).mpr hy)
    linarith
  exact (h3 w y hw hy₁).2

/-- Pure-vs-mixed BKM blowup separation (`Final.tex:808-810`): if $\mathcal{N}(\rho(\vec{w}))$
is pure while $\mathcal{M}(\rho(\vec{w}))$ lies in the interior of the Bloch ball, then for any
$\vec{y}$ with $T_{\mathcal{N}}\vec{y} \ne 0$, the output BKM metric under $\mathcal{N}$ is
$\infty$ whereas under $\mathcal{M}$ it is finite. -/
theorem bkmMetric_map_blochState_eq_top_and_ne_top (N M : QuantumChannel (Fin 2) (Fin 2))
    {w y : Fin 3 → ℝ}
    (hN_pure : (qubitChannelMatrix N *ᵥ w + qubitChannelShift N) ⬝ᵥ
      (qubitChannelMatrix N *ᵥ w + qubitChannelShift N) = 1)
    (hM_int : (qubitChannelMatrix M *ᵥ w + qubitChannelShift M) ⬝ᵥ
      (qubitChannelMatrix M *ᵥ w + qubitChannelShift M) < 1)
    (hy : qubitChannelMatrix N *ᵥ y ≠ 0) :
    Matrix.bkmMetric (N (blochState w)) (N (TauCeti.pauli y)) = ⊤ ∧
      Matrix.bkmMetric (M (blochState w)) (M (TauCeti.pauli y)) ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [map_blochState_eq_blochState_qubitChannel, map_pauli_eq_pauli_qubitChannelMatrix_mulVec]
    exact bkmMetric_blochState_pure_eq_top hN_pure hy
  · rw [bkmMetric_map_blochState_eq_angle M hM_int y]
    exact ENNReal.ofReal_ne_top

/-- Non-vacuity witness for Lemma 4.5 on the qubit identity channel:
$\eta_{\mathrm{id}, \mathrm{id}} \le 1$ and $1 \le \widecheck{\eta}_{\mathrm{id}, \mathrm{id}}$. -/
theorem qubit_id_relContraction_and_le_relExpansion :
    relContractionCoeff (QuantumChannel.id (Fin 2)) (QuantumChannel.id (Fin 2)) ≤ 1 ∧
      1 ≤ relExpansionCoeff (QuantumChannel.id (Fin 2)) (QuantumChannel.id (Fin 2)) := by
  simpa using qubit_relContraction_and_le_relExpansion
    (QuantumChannel.id (Fin 2)) (QuantumChannel.id (Fin 2))
    1 1 0 0
    (fun w _ ↦ by simp) (fun w _ ↦ by simp)
    one_pos one_pos one_pos one_pos one_pos one_pos
    (fun y ↦ by simp) (fun w _ ↦ by simp) (fun w y _ _ ↦ by simp)

end Lemma45

end Papers.arxiv_2411_19890

end
