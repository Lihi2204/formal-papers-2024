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

public import PaperLib.InformationTheory.QuantumChannel.MatrixChannel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import TauCeti.Analysis.Matrix.Entropy

/-!
# Explicit Quantum Channel Families and Bloch Parameterization (`arXiv:2411.19890v3`)

Canonical definitions, Stinespring dilations, and basic identities for the channel families and
qubit parameterization used in `arXiv:2411.19890v3`:
- `posSemidef_fin_two_iff`, `posDef_fin_two_iff`: $2 \times 2$ Hermitian positivity criteria.
- `blochState`, `qubitAuxF`: qubit Bloch-ball states and the auxiliary BKM function $f(x)$.
- `depolarizingChannel`: $d$-dimensional depolarizing channel $\mathcal{D}_p$.
- `dephasingChannel`, `qubitDephasingChannel`: generalized and qubit dephasing channels
  $\Phi_\Gamma$ and $\Phi_p$.
- `ampDampChannel`, `ampDampIsometry`, `flaggedAmpDamp`: qubit amplitude damping
  $\mathcal{A}_\gamma$, its Stinespring isometry (complement $\mathcal{A}_{1-\gamma}$), and
  flagged mixture $\Psi_{p,\gamma_1,\gamma_2}$.
- `erasureChannel`: $d$-to-$(d+1)$ erasure channel $\mathcal{E}_\nu$.

## Source correspondence

- `Final.tex:338-340`: `erasureChannel`.
- `Final.tex:648-655, 754-756`: `blochState`, `blochState_isDensityMatrix_iff`, `qubitAuxF`.
- `Final.tex:823-828, 869`: `depolarizingChannel`, `depolarizingChannel_comp`,
  `depolarizingChannel_unitary_conj`.
- `Final.tex:973-984, 1046-1049`: `dephasingChannel`, `qubitDephasingMatrix`,
  `qubitDephasingChannel`.
- `Final.tex:1165-1172, 1571, 1597`: `ampDampChannel`, `ampDampIsometry`,
  `complementary_ampDampIsometry`, `ampDampChannel_comp_of_le_half`, `flaggedAmpDamp`.
-/

public section

noncomputable section

open InformationTheory Set
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

/-! ### Two-by-Two Hermitian Positivity and Bloch Representation -/

section FinTwoPositivity

private lemma herm_fin_two_quad (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian)
    (v : Fin 2 → ℂ) :
    (star v ⬝ᵥ M *ᵥ v).re =
      (M 0 0).re * ‖v 0‖ ^ 2 + 2 * (star (v 0) * M 0 1 * v 1).re +
        (M 1 1).re * ‖v 1‖ ^ 2 ∧
      (star v ⬝ᵥ M *ᵥ v).im = 0 := by
  have h00_im : (M 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hM.eq 0) 0)
    simp [Matrix.conjTranspose_apply] at this; linarith
  have h11_im : (M 1 1).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hM.eq 1) 1)
    simp [Matrix.conjTranspose_apply] at this; linarith
  have h10 : M 1 0 = star (M 0 1) := by
    have := congrFun (congrFun hM.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  constructor
  · simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Fin.sum_univ_two, Pi.star_apply,
      Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply, h00_im, h11_im, h10]
    ring
  · simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Fin.sum_univ_two, Pi.star_apply,
      Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, h00_im, h11_im, h10]
    ring

private lemma complex_nonneg_of_re_im {z : ℂ} (hre : 0 ≤ z.re) (him : z.im = 0) : 0 ≤ z :=
  Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

private lemma complex_pos_of_re_im {z : ℂ} (hre : 0 < z.re) (him : z.im = 0) : 0 < z :=
  lt_of_le_of_ne (complex_nonneg_of_re_im hre.le him) fun hz ↦ by
    have := congrArg Complex.re hz; simp at this; linarith

private lemma complex_re_pos_of_pos {z : ℂ} (hz : 0 < z) : 0 < z.re := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hz.le
  refine lt_of_le_of_ne hre fun h0 ↦ hz.ne' (Complex.ext h0.symm him.symm)

/-- A $2 \times 2$ Hermitian matrix `M` is positive semidefinite iff its diagonal entries are
nonnegative and `‖M 0 1‖ ^ 2 ≤ (M 0 0).re * (M 1 1).re`. -/
theorem posSemidef_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    M.PosSemidef ↔
      0 ≤ (M 0 0).re ∧ 0 ≤ (M 1 1).re ∧ ‖M 0 1‖ ^ 2 ≤ (M 0 0).re * (M 1 1).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, hpsd⟩
    have ha : 0 ≤ (M 0 0).re := by
      have h0 := (Complex.nonneg_iff.mp (hpsd ![1, 0])).1
      rw [(herm_fin_two_quad M hM ![1, 0]).1] at h0
      simpa using h0
    have hc : 0 ≤ (M 1 1).re := by
      have h1 := (Complex.nonneg_iff.mp (hpsd ![0, 1])).1
      rw [(herm_fin_two_quad M hM ![0, 1]).1] at h1
      simpa using h1
    refine ⟨ha, hc, ?_⟩
    rcases ha.eq_or_lt with ha0 | hapos
    · by_contra hgt
      push Not at hgt
      rw [← ha0, zero_mul] at hgt
      let t : ℝ := ‖M 0 1‖ ^ 2 / ((M 1 1).re + 1)
      have htpos : 0 < t := div_pos hgt (by linarith)
      let v : Fin 2 → ℂ := ![-(M 0 1), (t : ℂ)]
      have hv := (Complex.nonneg_iff.mp (hpsd v)).1
      rw [(herm_fin_two_quad M hM v).1] at hv
      have hre : (star (-(M 0 1)) * M 0 1 * (t : ℂ)).re = -t * ‖M 0 1‖ ^ 2 := by
        simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
          Complex.conj_im]
        ring
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
        Real.norm_of_nonneg htpos.le, ← ha0, zero_mul, zero_add] at hv
      rw [hre] at hv
      have hval : 2 * (-t * ‖M 0 1‖ ^ 2) + (M 1 1).re * t ^ 2 =
          t * ‖M 0 1‖ ^ 2 * (-2 + (M 1 1).re / ((M 1 1).re + 1)) := by
        dsimp [t]; field_simp
      rw [hval] at hv
      have hlt : (M 1 1).re / ((M 1 1).re + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hneg : t * ‖M 0 1‖ ^ 2 * (-2 + (M 1 1).re / ((M 1 1).re + 1)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos htpos hgt) (by linarith)
      linarith
    · let v : Fin 2 → ℂ := ![-(M 0 1), ((M 0 0).re : ℂ)]
      have hv := (Complex.nonneg_iff.mp (hpsd v)).1
      rw [(herm_fin_two_quad M hM v).1] at hv
      have hre : (star (-(M 0 1)) * M 0 1 * ((M 0 0).re : ℂ)).re =
          -(M 0 0).re * ‖M 0 1‖ ^ 2 := by
        simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
          Complex.conj_im]
        ring
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hapos.le] at hv
      rw [hre] at hv
      nlinarith
  · rintro ⟨ha, hc, hdet⟩
    refine ⟨hM, fun v ↦ complex_nonneg_of_re_im ?_ (herm_fin_two_quad M hM v).2⟩
    rw [(herm_fin_two_quad M hM v).1]
    have hcs : |(star (v 0) * M 0 1 * v 1).re| ≤ ‖v 0‖ * ‖M 0 1‖ * ‖v 1‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by simp only [norm_mul, norm_star])
    have hlin : -((star (v 0) * M 0 1 * v 1).re) ≤ ‖v 0‖ * ‖M 0 1‖ * ‖v 1‖ :=
      (neg_le_abs _).trans hcs
    have hsq : 0 ≤ (Real.sqrt (M 0 0).re * ‖v 0‖ - Real.sqrt (M 1 1).re * ‖v 1‖) ^ 2 :=
      sq_nonneg _
    have hrt : ‖M 0 1‖ ≤ Real.sqrt (M 0 0).re * Real.sqrt (M 1 1).re := by
      rw [← Real.sqrt_mul ha]; exact Real.le_sqrt_of_sq_le hdet
    have hnn : 0 ≤ ‖v 0‖ * ‖v 1‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hmid : ‖v 0‖ * ‖M 0 1‖ * ‖v 1‖ ≤
        Real.sqrt (M 0 0).re * ‖v 0‖ * (Real.sqrt (M 1 1).re * ‖v 1‖) := by
      nlinarith
    nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hc]

/-- A $2 \times 2$ Hermitian matrix `M` is positive definite iff `0 < (M 0 0).re` and
`‖M 0 1‖ ^ 2 < (M 0 0).re * (M 1 1).re`. -/
theorem posDef_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian) :
    M.PosDef ↔ 0 < (M 0 0).re ∧ ‖M 0 1‖ ^ 2 < (M 0 0).re * (M 1 1).re := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, hpd⟩
    have ha : 0 < (M 0 0).re := by
      have h0 := complex_re_pos_of_pos
        (hpd (fun h ↦ by simpa using congrFun h 0 : (![1, 0] : Fin 2 → ℂ) ≠ 0))
      rw [(herm_fin_two_quad M hM ![1, 0]).1] at h0
      simpa using h0
    let v : Fin 2 → ℂ := ![-(M 0 1), ((M 0 0).re : ℂ)]
    have hvne : v ≠ 0 := fun hv ↦ by
      have := congrFun hv 1
      simp [v, ha.ne'] at this
    have hv := complex_re_pos_of_pos (hpd hvne)
    rw [(herm_fin_two_quad M hM v).1] at hv
    have hre : (star (-(M 0 1)) * M 0 1 * ((M 0 0).re : ℂ)).re = -(M 0 0).re * ‖M 0 1‖ ^ 2 := by
      simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ha.le] at hv
    rw [hre] at hv
    refine ⟨ha, ?_⟩
    nlinarith
  · rintro ⟨ha, hdet⟩
    have hc : 0 < (M 1 1).re := by
      have hnn : 0 ≤ ‖M 0 1‖ ^ 2 := sq_nonneg _
      nlinarith
    refine ⟨hM, fun v hv ↦ complex_pos_of_re_im ?_ (herm_fin_two_quad M hM v).2⟩
    rw [(herm_fin_two_quad M hM v).1]
    have hcs : |(star (v 0) * M 0 1 * v 1).re| ≤ ‖v 0‖ * ‖M 0 1‖ * ‖v 1‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by simp only [norm_mul, norm_star])
    have hlin : -((star (v 0) * M 0 1 * v 1).re) ≤ ‖v 0‖ * ‖M 0 1‖ * ‖v 1‖ :=
      (neg_le_abs _).trans hcs
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0, hv1])
      simp [hv1, mul_pos ha (pow_pos (norm_pos_iff.mpr hv0) 2)]
    · have hv1pos : 0 < ‖v 1‖ := norm_pos_iff.mpr hv1
      have hsplit : (M 0 0).re * ‖v 0‖ ^ 2 - 2 * (‖v 0‖ * ‖M 0 1‖ * ‖v 1‖) +
          (M 1 1).re * ‖v 1‖ ^ 2 =
          ((M 0 0).re * ‖v 0‖ - ‖M 0 1‖ * ‖v 1‖) ^ 2 / (M 0 0).re +
            ((M 0 0).re * (M 1 1).re - ‖M 0 1‖ ^ 2) * ‖v 1‖ ^ 2 / (M 0 0).re := by
        field_simp; ring
      have hterm1 : 0 ≤ ((M 0 0).re * ‖v 0‖ - ‖M 0 1‖ * ‖v 1‖) ^ 2 / (M 0 0).re :=
        div_nonneg (sq_nonneg _) ha.le
      have hterm2 : 0 < ((M 0 0).re * (M 1 1).re - ‖M 0 1‖ ^ 2) * ‖v 1‖ ^ 2 / (M 0 0).re :=
        div_pos (mul_pos (sub_pos.mpr hdet) (pow_pos hv1pos 2)) ha
      linarith

end FinTwoPositivity

section Bloch

/-- Bloch representation of a qubit operator $\frac{1}{2}(I_2 + \vec{w} \cdot \vec{\sigma})$. -/
def blochState (w : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli w)

theorem blochState_def (w : Fin 3 → ℝ) :
    blochState w = ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli w) := by
  rfl

@[simp, grind =]
theorem blochState_apply (w : Fin 3 → ℝ) :
    blochState w =
      !![((1 + w 2) / 2 : ℂ), (((w 0 : ℂ) - w 1 * Complex.I) / 2);
        (((w 0 : ℂ) + w 1 * Complex.I) / 2), ((1 - w 2) / 2 : ℂ)] := by
  ext i j
  rw [blochState_def]
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, div_eq_inv_mul] ; ring

theorem blochState_isHermitian (w : Fin 3 → ℝ) : (blochState w).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem blochState_trace (w : Fin 3 → ℝ) : (blochState w).trace = 1 := by
  rw [blochState_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, TauCeti.trace_pauli,
    add_zero, Fintype.card_fin, smul_eq_mul]
  norm_num

/-- A Bloch operator $\frac{1}{2}(I_2 + \vec{w} \cdot \vec{\sigma})$ is a density matrix iff
$|\vec{w}|^2 \le 1$. -/
theorem blochState_isDensityMatrix_iff (w : Fin 3 → ℝ) :
    (blochState w).IsDensityMatrix ↔ w ⬝ᵥ w ≤ 1 := by
  rw [Matrix.isDensityMatrix_iff, and_iff_left (blochState_trace w),
    posSemidef_fin_two_iff (blochState_isHermitian w)]
  have hre0 : ((blochState w) 0 0).re = (1 + w 2) / 2 := by simp
  have hre1 : ((blochState w) 1 1).re = (1 - w 2) / 2 := by simp
  have hnorm01 : ‖(blochState w) 0 1‖ ^ 2 = (w 0 ^ 2 + w 1 ^ 2) / 4 := by
    simp only [blochState_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_div, Complex.norm_ofNat, div_pow]
    have hz : (w 0 : ℂ) - w 1 * Complex.I = ⟨w 0, -w 1⟩ := by apply Complex.ext <;> simp
    rw [hz, Complex.sq_norm, Complex.normSq_apply]; ring
  have hdot : w ⬝ᵥ w = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hre0, hre1, hnorm01, hdot]
  constructor
  · rintro ⟨_, _, hdet⟩; linarith
  · intro hle
    have hw2 : w 2 ^ 2 ≤ 1 := by
      have h0 : 0 ≤ w 0 ^ 2 + w 1 ^ 2 := by positivity
      linarith
    have hlow : -1 ≤ w 2 := by by_contra h; push Not at h; nlinarith
    have hhigh : w 2 ≤ 1 := by by_contra h; push Not at h; nlinarith
    refine ⟨by linarith, by linarith, by linarith⟩

/-- A Bloch operator $\frac{1}{2}(I_2 + \vec{w} \cdot \vec{\sigma})$ is positive definite iff
$|\vec{w}|^2 < 1$. -/
theorem blochState_posDef_iff (w : Fin 3 → ℝ) : (blochState w).PosDef ↔ w ⬝ᵥ w < 1 := by
  rw [posDef_fin_two_iff (blochState_isHermitian w)]
  have hre0 : ((blochState w) 0 0).re = (1 + w 2) / 2 := by simp
  have hre1 : ((blochState w) 1 1).re = (1 - w 2) / 2 := by simp
  have hnorm01 : ‖(blochState w) 0 1‖ ^ 2 = (w 0 ^ 2 + w 1 ^ 2) / 4 := by
    simp only [blochState_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_div, Complex.norm_ofNat, div_pow]
    have hz : (w 0 : ℂ) - w 1 * Complex.I = ⟨w 0, -w 1⟩ := by apply Complex.ext <;> simp
    rw [hz, Complex.sq_norm, Complex.normSq_apply]; ring
  have hdot : w ⬝ᵥ w = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hre0, hre1, hnorm01, hdot]
  constructor
  · rintro ⟨_, hdet⟩; linarith
  · intro hlt
    have hw2 : w 2 ^ 2 < 1 := by
      have h0 : 0 ≤ w 0 ^ 2 + w 1 ^ 2 := by positivity
      linarith
    have hlow : -1 < w 2 := by by_contra h; push Not at h; nlinarith
    exact ⟨by linarith, by linarith⟩

/-- Every qubit density matrix admits a Bloch representation $\frac{1}{2}(I_2 + \vec{w}\cdot
\vec{\sigma})$ with $|\vec{w}|^2 \le 1$. -/
theorem isDensityMatrix_fin_two_iff_exists_blochState (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ρ.IsDensityMatrix ↔ ∃ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 ∧ ρ = blochState w := by
  constructor
  · intro hρ
    let X : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • ρ - (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hX : X.IsHermitian := by
      change Xᴴ = X
      simp [X, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hρ.isHermitian.eq]
    have hXtr : X.trace = 0 := by
      simp [X, Matrix.trace_sub, Matrix.trace_smul, hρ.trace, Fintype.card_fin]
    let w := TauCeti.pauliCoord X
    have hpauli : TauCeti.pauli w = X := TauCeti.pauli_pauliCoord hX hXtr
    have hρeq : ρ = blochState w := by
      rw [blochState_def, hpauli]
      ext i j; simp [X]
    exact ⟨w, (blochState_isDensityMatrix_iff w).mp (hρeq ▸ hρ), hρeq⟩
  · rintro ⟨w, hw, rfl⟩
    exact (blochState_isDensityMatrix_iff w).mpr hw

/-- Auxiliary function $f(x) = \frac{1 - x^2}{2x} \ln \frac{1 + x}{1 - x}$ on $(0, 1)$, extended
continuously to $f(0) = 1$ and $f(1) = 0$. -/
def qubitAuxF (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else if 1 ≤ x then 0 else (1 - x ^ 2) / (2 * x) * Real.log ((1 + x) / (1 - x))

theorem qubitAuxF_def (x : ℝ) :
    qubitAuxF x =
      if x ≤ 0 then 1
      else if 1 ≤ x then 0
      else (1 - x ^ 2) / (2 * x) * Real.log ((1 + x) / (1 - x)) := by
  rfl

@[simp]
theorem qubitAuxF_zero : qubitAuxF 0 = 1 := by simp [qubitAuxF_def]

@[simp]
theorem qubitAuxF_one : qubitAuxF 1 = 0 := by simp [qubitAuxF_def]

theorem qubitAuxF_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    qubitAuxF x = (1 - x ^ 2) / (2 * x) * Real.log ((1 + x) / (1 - x)) := by
  simp [qubitAuxF_def, hx.1.not_ge, hx.2.not_ge]

end Bloch

/-! ### Explicit Quantum Channel Families -/

section Depolarizing

theorem mem_Icc_one_sub {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 1 - p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩

/-- The $d$-dimensional depolarizing channel $\mathcal{D}_p(X) = (1 - p) X +
\frac{p}{d} \mathrm{Tr}(X) I_d$ for $p \in [0, 1]$. -/
def depolarizingChannel (m : Type*) [Fintype m] [DecidableEq m] [Nonempty m]
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : QuantumChannel m m :=
  QuantumChannel.convexComb (1 - p) (mem_Icc_one_sub hp)
    (QuantumChannel.id m)
    (QuantumChannel.replacer ((Fintype.card m : ℝ)⁻¹ • 1)
      Matrix.isDensityMatrix_inv_card_smul_one)

theorem depolarizingChannel_def (m : Type*) [Fintype m] [DecidableEq m] [Nonempty m]
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    depolarizingChannel m p hp =
      QuantumChannel.convexComb (1 - p) (mem_Icc_one_sub hp)
        (QuantumChannel.id m)
        (QuantumChannel.replacer ((Fintype.card m : ℝ)⁻¹ • 1)
          Matrix.isDensityMatrix_inv_card_smul_one) := by
  rfl

@[simp, grind =]
theorem depolarizingChannel_apply {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (X : Matrix m m ℂ) :
    depolarizingChannel m p hp X =
      (1 - p : ℝ) • X + (p / (Fintype.card m : ℝ) : ℝ) • (X.trace • (1 : Matrix m m ℂ)) := by
  rw [depolarizingChannel_def, QuantumChannel.convexComb_apply, QuantumChannel.id_apply,
    QuantumChannel.replacer_apply, sub_sub_cancel]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, div_eq_mul_inv]
  push_cast
  ring

theorem depolarizingChannel_sub {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) {ρ σ : Matrix m m ℂ} (htr : ρ.trace = σ.trace) :
    depolarizingChannel m p hp (ρ - σ) = (1 - p : ℝ) • (ρ - σ) := by
  simp [depolarizingChannel_apply, htr, smul_sub]

theorem depolarizingChannel_unitary_conj {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (U : Matrix.unitaryGroup m ℂ) (X : Matrix m m ℂ) :
    (U : Matrix m m ℂ) * depolarizingChannel m p hp X * (U : Matrix m m ℂ)ᴴ =
      depolarizingChannel m p hp ((U : Matrix m m ℂ) * X * (U : Matrix m m ℂ)ᴴ) := by
  have hUU : (U : Matrix m m ℂ) * (U : Matrix m m ℂ)ᴴ = 1 :=
    by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have htr : ((U : Matrix m m ℂ) * X * (U : Matrix m m ℂ)ᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_cycle, show (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 from
      by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2, one_mul]
  simp only [depolarizingChannel_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hUU, htr]

theorem depolarizingChannel_comp {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1)
    (hp3 : 1 - (1 - p₁) * (1 - p₂) ∈ Set.Icc (0 : ℝ) 1) :
    (depolarizingChannel m p₁ hp₁).comp (depolarizingChannel m p₂ hp₂) =
      depolarizingChannel m (1 - (1 - p₁) * (1 - p₂)) hp3 := by
  ext X i j
  have htr2 : (depolarizingChannel m p₂ hp₂ X).trace = X.trace :=
    (depolarizingChannel m p₂ hp₂).map_trace X
  rw [QuantumChannel.comp_apply, depolarizingChannel_apply, htr2, depolarizingChannel_apply,
    depolarizingChannel_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hcard : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp [hcard]
  ring

theorem depolarizingChannel_posDef {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) {σ : Matrix m m ℂ} (hσ : σ.IsDensityMatrix) :
    (depolarizingChannel m p ⟨hp.1.le, hp.2⟩ σ).PosDef := by
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2⟩
  change (depolarizingChannel m p hp' σ).PosDef
  rw [depolarizingChannel_apply, hσ.trace, one_smul]
  have h1 : ((1 - p : ℝ) • σ).PosSemidef := hσ.posSemidef.smul (sub_nonneg.mpr hp.2)
  have h2 : ((p / (Fintype.card m : ℝ) : ℝ) • (1 : Matrix m m ℂ)).PosDef :=
    Matrix.PosDef.one.smul (div_pos hp.1 (Nat.cast_pos.mpr Fintype.card_pos))
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨h1.isHermitian.add h2.isHermitian, fun v hv ↦ ?_⟩
  simp only [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (h1.dotProduct_mulVec_nonneg v) (h2.dotProduct_mulVec_pos hv)

end Depolarizing

section Dephasing

/-- Generalized dephasing channel $\Phi_\Gamma(X) = \Gamma \odot X$ associated to a PSD matrix
$\Gamma$ with diagonal entries $\Gamma_{ii} = 1$. -/
def dephasingChannel {m : Type*} [Fintype m] [DecidableEq m]
    (Γ : Matrix m m ℂ) (hΓ_psd : Γ.PosSemidef) (hΓ_diag : ∀ i, Γ i i = 1) :
    QuantumChannel m m where
  toLinearMap :=
    { toFun := fun X ↦ Γ.hadamard X
      map_add' := fun X Y ↦ by ext i j; simp [Matrix.hadamard_apply, mul_add]
      map_smul' := fun c X ↦ by ext i j; simp [Matrix.hadamard_apply]; ring }
  isCompletelyPositive' := by
    rw [isCompletelyPositive_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext ⟨i, α⟩ ⟨j, β⟩
      simp only [Matrix.conjTranspose_apply, LinearMap.coe_mk, AddHom.coe_mk,
        choiMatrix_apply, Matrix.hadamard_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
      by_cases h : i = α ∧ j = β
      · have h' : j = β ∧ i = α := ⟨h.2, h.1⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
        rw [← h.1, ← h.2]
        exact congrFun (congrFun hΓ_psd.isHermitian.eq i) j
      · have h' : ¬ (j = β ∧ i = α) := fun h1 ↦ h ⟨h1.2, h1.1⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false h'),
          ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]
    · let w : m → ℂ := fun i ↦ v (i, i)
      have hquad : star v ⬝ᵥ choiMatrix
          { toFun := fun X ↦ Γ.hadamard X
            map_add' := fun X Y ↦ by ext i j; simp [Matrix.hadamard_apply, mul_add]
            map_smul' := fun c X ↦ by ext i j; simp [Matrix.hadamard_apply]; ring } *ᵥ v =
          star w ⬝ᵥ Γ *ᵥ w := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, choiMatrix_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.hadamard_apply, Matrix.single_apply,
          mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun α _ hα ↦ by simp [hα.symm]) (by simp)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun β _ hβ ↦ by simp [hβ.symm]) (by simp)]
        simp [w]
      rw [hquad]
      exact hΓ_psd.dotProduct_mulVec_nonneg w
  isTracePreserving' := by
    rw [isTracePreserving_iff]
    intro X
    change (Γ.hadamard X).trace = X.trace
    simp [Matrix.trace, Matrix.hadamard_apply, hΓ_diag]

theorem dephasingChannel_def {m : Type*} [Fintype m] [DecidableEq m]
    (Γ : Matrix m m ℂ) (hΓ_psd : Γ.PosSemidef) (hΓ_diag : ∀ i, Γ i i = 1) :
    ⇑(dephasingChannel Γ hΓ_psd hΓ_diag) = fun X ↦ Γ.hadamard X := by
  rfl

@[simp, grind =]
theorem dephasingChannel_apply {m : Type*} [Fintype m] [DecidableEq m]
    (Γ : Matrix m m ℂ) (hΓ_psd : Γ.PosSemidef) (hΓ_diag : ∀ i, Γ i i = 1)
    (X : Matrix m m ℂ) :
    dephasingChannel Γ hΓ_psd hΓ_diag X = Γ.hadamard X := by
  rfl

theorem dephasingChannel_comp {m : Type*} [Fintype m] [DecidableEq m]
    {Γ₁ Γ₂ : Matrix m m ℂ} (hΓ₁ : Γ₁.PosSemidef) (hd₁ : ∀ i, Γ₁ i i = 1)
    (hΓ₂ : Γ₂.PosSemidef) (hd₂ : ∀ i, Γ₂ i i = 1) :
    (dephasingChannel Γ₁ hΓ₁ hd₁).comp (dephasingChannel Γ₂ hΓ₂ hd₂) =
      dephasingChannel (Γ₁.hadamard Γ₂) (hΓ₁.hadamard hΓ₂)
        (fun i ↦ by simp [Matrix.hadamard_apply, hd₁ i, hd₂ i]) := by
  ext X i j
  simp [Matrix.hadamard_apply, mul_assoc]

/-- Qubit dephasing matrix $\Gamma_p = \begin{pmatrix} 1 & 1-p \\ 1-p & 1 \end{pmatrix}$. -/
def qubitDephasingMatrix (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), ((1 - p : ℝ) : ℂ); ((1 - p : ℝ) : ℂ), (1 : ℂ)]

theorem qubitDephasingMatrix_posSemidef {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 2) :
    (qubitDephasingMatrix p).PosSemidef := by
  have hH : (qubitDephasingMatrix p).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qubitDephasingMatrix]
  rw [posSemidef_fin_two_iff hH]
  refine ⟨by simp [qubitDephasingMatrix], by simp [qubitDephasingMatrix], ?_⟩
  simp only [qubitDephasingMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.one_re, mul_one]
  nlinarith [hp.1, hp.2]

theorem qubitDephasingMatrix_diag (p : ℝ) (i : Fin 2) : qubitDephasingMatrix p i i = 1 := by
  fin_cases i <;> simp [qubitDephasingMatrix]

/-- Qubit dephasing channel $\Phi_p = \Phi_{\Gamma_p}$ for $p \in [0, 2]$. -/
def qubitDephasingChannel (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 2) :
    QuantumChannel (Fin 2) (Fin 2) :=
  dephasingChannel (qubitDephasingMatrix p) (qubitDephasingMatrix_posSemidef hp)
    (qubitDephasingMatrix_diag p)

theorem qubitDephasingChannel_def (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 2) :
    qubitDephasingChannel p hp =
      dephasingChannel (qubitDephasingMatrix p) (qubitDephasingMatrix_posSemidef hp)
        (qubitDephasingMatrix_diag p) := by
  rfl

@[simp, grind =]
theorem qubitDephasingChannel_apply (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 2)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDephasingChannel p hp X =
      !![X 0 0, ((1 - p : ℝ) : ℂ) * X 0 1; ((1 - p : ℝ) : ℂ) * X 1 0, X 1 1] := by
  rw [qubitDephasingChannel_def, dephasingChannel_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [qubitDephasingMatrix, Matrix.hadamard_apply]

end Dephasing

section AmplitudeDamping

/-- First Kraus operator $K_0 = \begin{pmatrix} 1 & 0 \\ 0 & \sqrt{1-\gamma} \end{pmatrix}$ of
$\mathcal{A}_\gamma$. -/
def ampDampK0 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, (Real.sqrt (1 - γ) : ℂ)]

/-- Second Kraus operator $K_1 = \begin{pmatrix} 0 & \sqrt{\gamma} \\ 0 & 0 \end{pmatrix}$ of
$\mathcal{A}_\gamma$. -/
def ampDampK1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (Real.sqrt γ : ℂ); 0, 0]

private lemma ampDamp_sqrt_one_sub_sq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (Real.sqrt (1 - γ) : ℂ) * (Real.sqrt (1 - γ) : ℂ) = 1 - (γ : ℂ) := by
  have h := congrArg ((↑) : ℝ → ℂ) (Real.mul_self_sqrt (sub_nonneg.mpr hγ.2))
  simpa [Complex.ofReal_mul, Complex.ofReal_sub] using h

private lemma ampDamp_sqrt_sq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt hγ.1

theorem ampDamp_kraus_sum {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ s : Fin 2, (![ampDampK0 γ, ampDampK1 γ] s)ᴴ * ![ampDampK0 γ, ampDampK1 γ] s = 1 := by
  ext i j
  have h1 := ampDamp_sqrt_one_sub_sq hγ
  have h2 := ampDamp_sqrt_sq hγ
  fin_cases i <;> fin_cases j <;>
    simp [Fin.isValue, ampDampK0, ampDampK1, Matrix.conjTranspose_apply, Matrix.mul_apply,
      Fin.sum_univ_two, h1, h2]

/-- The qubit amplitude damping channel $\mathcal{A}_\gamma$ (`Final.tex:1166-1172`) for
$\gamma \in [0, 1]$. -/
def ampDampChannel (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : QuantumChannel (Fin 2) (Fin 2) :=
  QuantumChannel.ofKraus ![ampDampK0 γ, ampDampK1 γ] (ampDamp_kraus_sum hγ)

theorem ampDampChannel_def (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ampDampChannel γ hγ =
      QuantumChannel.ofKraus ![ampDampK0 γ, ampDampK1 γ] (ampDamp_kraus_sum hγ) := by
  rfl

@[simp, grind =]
theorem ampDampChannel_apply (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ampDampChannel γ hγ X =
      !![X 0 0 + (γ : ℂ) * X 1 1, (Real.sqrt (1 - γ) : ℂ) * X 0 1;
        (Real.sqrt (1 - γ) : ℂ) * X 1 0, ((1 - γ : ℝ) : ℂ) * X 1 1] := by
  rw [ampDampChannel_def, QuantumChannel.ofKraus_apply, Fin.sum_univ_two]
  have h1 := ampDamp_sqrt_one_sub_sq hγ
  have h2 := ampDamp_sqrt_sq hγ
  have hm00 : X 0 0 + (Real.sqrt γ : ℂ) * (X 1 1 * (Real.sqrt γ : ℂ)) =
      X 0 0 + (γ : ℂ) * X 1 1 := by
    rw [mul_left_comm, h2, mul_comm]
  have hm01 : X 0 1 * (Real.sqrt (1 - γ) : ℂ) = (Real.sqrt (1 - γ) : ℂ) * X 0 1 :=
    mul_comm _ _
  have hm11 : (Real.sqrt (1 - γ) : ℂ) * (X 1 1 * (Real.sqrt (1 - γ) : ℂ)) =
      (1 - (γ : ℂ)) * X 1 1 := by
    rw [mul_left_comm, h1, mul_comm]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Fin.isValue, ampDampK0, ampDampK1, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] using hm00
  · simpa [Fin.isValue, ampDampK0, ampDampK1, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] using hm01
  · simp [Fin.isValue, ampDampK0, ampDampK1, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · simpa [Fin.isValue, ampDampK0, ampDampK1, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] using hm11

/-- Canonical Stinespring isometry $V_\gamma$ of $\mathcal{A}_\gamma$. -/
def ampDampIsometry (γ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p j ↦ ![ampDampK0 γ, ampDampK1 γ] p.2 p.1 j

theorem ampDampIsometry_isStinespring {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (ampDampIsometry γ)ᴴ * ampDampIsometry γ = 1 ∧
      IsStinespringIsometry (ampDampChannel γ hγ) (ampDampIsometry γ) := by
  have hiso : (ampDampIsometry γ)ᴴ * ampDampIsometry γ = 1 := by
    ext i j
    rw [← ampDamp_kraus_sum hγ, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [ampDampIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine ⟨hiso, ?_⟩
  rw [isStinespringIsometry_iff]
  refine ⟨hiso, fun X ↦ ?_⟩
  rw [ampDampChannel_def, QuantumChannel.ofKraus_apply]
  ext α β
  rw [Matrix.sum_apply, Matrix.partialTraceRight_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by
    simp [ampDampIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The complementary channel of $\mathcal{A}_\gamma$ with respect to `ampDampIsometry γ` is
$\mathcal{A}_{1-\gamma}$ (`Final.tex:1597`). -/
theorem complementary_ampDampIsometry {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    complementaryOfIsometry (ampDampIsometry γ) (ampDampIsometry_isStinespring hγ).1 =
      ampDampChannel (1 - γ) (mem_Icc_one_sub hγ) := by
  have h1 := ampDamp_sqrt_one_sub_sq hγ
  have h2 := ampDamp_sqrt_sq hγ
  ext X i j
  have hm00 : X 0 0 + (Real.sqrt (1 - γ) : ℂ) * X 1 1 * (Real.sqrt (1 - γ) : ℂ) =
      X 0 0 + (1 - (γ : ℂ)) * X 1 1 := by
    rw [mul_comm (Real.sqrt (1 - γ) : ℂ) (X 1 1), mul_assoc, h1, mul_comm (X 1 1) (1 - (γ : ℂ))]
  have hm01 : X 0 1 * (Real.sqrt γ : ℂ) = (Real.sqrt γ : ℂ) * X 0 1 := mul_comm _ _
  have hm11 : (Real.sqrt γ : ℂ) * X 1 1 * (Real.sqrt γ : ℂ) = (γ : ℂ) * X 1 1 := by
    rw [mul_comm (Real.sqrt γ : ℂ) (X 1 1), mul_assoc, h2, mul_comm (X 1 1) (γ : ℂ)]
  rw [complementaryOfIsometry_apply, ampDampChannel_apply]
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, ampDampIsometry, Matrix.of_apply, Fin.isValue, ampDampK0, ampDampK1]
  fin_cases i <;> fin_cases j
  · simpa [Fin.isValue] using hm00
  · simpa [Fin.isValue] using hm01
  · simp [Fin.isValue]
  · simpa [Fin.isValue] using hm11

/-- Degrading composition for amplitude damping: for $\gamma \in [0, 1/2]$ and
$\tilde\gamma = \frac{1 - 2\gamma}{1 - \gamma} \in [0, 1]$,
$\mathcal{A}_{\tilde\gamma} \circ \mathcal{A}_\gamma = \mathcal{A}_{1 - \gamma}$. -/
theorem ampDampChannel_comp_of_le_half {γ : ℝ} (hγ0 : 0 ≤ γ) (hγh : γ ≤ 1 / 2) :
    let hγ : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ0, by linarith⟩
    let tg := (1 - 2 * γ) / (1 - γ)
    let htg : tg ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    (ampDampChannel tg htg).comp (ampDampChannel γ hγ) =
      ampDampChannel (1 - γ) (mem_Icc_one_sub hγ) := by
  intro hγ tg htg
  have hden : 0 < 1 - γ := by linarith
  have htg_sub : 1 - tg = γ / (1 - γ) := by dsimp [tg]; field_simp [hden.ne']; ring
  have hsqrt_mul : Real.sqrt (1 - tg) * Real.sqrt (1 - γ) = Real.sqrt γ := by
    rw [htg_sub, ← Real.sqrt_mul (div_nonneg hγ0 hden.le)]
    congr 1; field_simp [hden.ne']
  have h1r : tg * (1 - γ) + γ = 1 - γ := by dsimp [tg]; field_simp [hden.ne']; ring
  have hcoeff1 : (tg : ℂ) * (1 - (γ : ℂ)) + (γ : ℂ) = 1 - (γ : ℂ) := by
    exact_mod_cast h1r
  have h2r : (1 - tg) * (1 - γ) = γ := by rw [htg_sub]; field_simp [hden.ne']
  have hcoeff2 : (1 - (tg : ℂ)) * (1 - (γ : ℂ)) = (γ : ℂ) := by
    exact_mod_cast h2r
  have hsqrtC : (Real.sqrt (1 - tg) : ℂ) * (Real.sqrt (1 - γ) : ℂ) = (Real.sqrt γ : ℂ) := by
    exact_mod_cast hsqrt_mul
  ext X i j
  rw [QuantumChannel.comp_apply, ampDampChannel_apply, ampDampChannel_apply, ampDampChannel_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.isValue]
  · linear_combination (X 1 1) * hcoeff1
  · linear_combination (X 0 1) * hsqrtC
  · linear_combination (X 1 0) * hsqrtC
  · linear_combination (X 1 1) * hcoeff2

/-- Flagged convex mixture $\Psi_{p,\gamma_1,\gamma_2} =
p |0\rangle\langle 0| \otimes \mathcal{A}_{\gamma_1} +
(1-p) |1\rangle\langle 1| \otimes \mathcal{A}_{\gamma_2}$ (`Final.tex:218, 1571`). -/
def flaggedAmpDamp (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (γ₁ : ℝ) (hγ₁ : γ₁ ∈ Set.Icc (0 : ℝ) 1)
    (γ₂ : ℝ) (hγ₂ : γ₂ ∈ Set.Icc (0 : ℝ) 1) : QuantumChannel (Fin 2) (Fin 2 × Fin 2) :=
  QuantumChannel.flaggedMixture p hp (ampDampChannel γ₁ hγ₁) (ampDampChannel γ₂ hγ₂)

theorem flaggedAmpDamp_def (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (γ₁ : ℝ) (hγ₁ : γ₁ ∈ Set.Icc (0 : ℝ) 1)
    (γ₂ : ℝ) (hγ₂ : γ₂ ∈ Set.Icc (0 : ℝ) 1) :
    flaggedAmpDamp p hp γ₁ hγ₁ γ₂ hγ₂ =
      QuantumChannel.flaggedMixture p hp (ampDampChannel γ₁ hγ₁) (ampDampChannel γ₂ hγ₂) := by
  rfl

@[simp, grind =]
theorem flaggedAmpDamp_apply (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (γ₁ : ℝ) (hγ₁ : γ₁ ∈ Set.Icc (0 : ℝ) 1)
    (γ₂ : ℝ) (hγ₂ : γ₂ ∈ Set.Icc (0 : ℝ) 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    flaggedAmpDamp p hp γ₁ hγ₁ γ₂ hγ₂ X =
      p • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ ampDampChannel γ₁ hγ₁ X +
        (1 - p) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) ⊗ₖ ampDampChannel γ₂ hγ₂ X := by
  rw [flaggedAmpDamp_def, QuantumChannel.flaggedMixture_apply]

end AmplitudeDamping

section Erasure

/-- Isometric embedding `m → Option m` sending `j ↦ some j`. -/
def someIso (m : Type*) [DecidableEq m] : Matrix (Option m) m ℂ :=
  Matrix.of fun o j ↦ if o = some j then 1 else 0

@[simp, grind =]
theorem someIso_apply (m : Type*) [DecidableEq m] (o : Option m) (j : m) :
    someIso m o j = if o = some j then 1 else 0 := by rfl

theorem someIso_conjTranspose_mul_self (m : Type*) [Fintype m] [DecidableEq m] :
    (someIso m)ᴴ * someIso m = 1 := by
  ext i j
  simp only [someIso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Fintype.sum_option, ite_eq_right_iff.mpr (by simp), star_zero, zero_mul, zero_add]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp)]
  by_cases hij : i = j <;> simp [hij]

theorem isPureState_single_none (m : Type*) [Fintype m] [DecidableEq m] :
    (Matrix.single (none : Option m) none (1 : ℂ)).IsDensityMatrix := by
  let ψ : Option m → ℂ := fun o ↦ if o = none then 1 else 0
  have hψ : star ψ ⬝ᵥ ψ = 1 := by simp [ψ, dotProduct]
  have heq : Matrix.single (none : Option m) none (1 : ℂ) = Matrix.vecMulVec ψ (star ψ) := by
    ext a b; simp [ψ, Matrix.vecMulVec_apply]; split_ifs <;>
      simp_all [Matrix.single_apply] <;> grind
  exact heq ▸ (Matrix.isPureState_vecMulVec hψ).isDensityMatrix

/-- The $d$-to-$(d+1)$ erasure channel $\mathcal{E}_\nu(\rho) =
(1 - \nu) \iota(\rho) + \nu |e\rangle\langle e|$ (`Final.tex:339`). -/
def erasureChannel (m : Type*) [Fintype m] [DecidableEq m] (ν : ℝ)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) : QuantumChannel m (Option m) :=
  QuantumChannel.convexComb (1 - ν) (mem_Icc_one_sub hν)
    (QuantumChannel.ofIsometry (someIso m) (someIso_conjTranspose_mul_self m))
    (QuantumChannel.replacer (Matrix.single (none : Option m) none 1) (isPureState_single_none m))

theorem erasureChannel_def (m : Type*) [Fintype m] [DecidableEq m] (ν : ℝ)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    erasureChannel m ν hν =
      QuantumChannel.convexComb (1 - ν) (mem_Icc_one_sub hν)
        (QuantumChannel.ofIsometry (someIso m) (someIso_conjTranspose_mul_self m))
        (QuantumChannel.replacer (Matrix.single (none : Option m) none 1)
          (isPureState_single_none m)) := by
  rfl

@[simp, grind =]
theorem erasureChannel_apply {m : Type*} [Fintype m] [DecidableEq m] (ν : ℝ)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (X : Matrix m m ℂ) :
    erasureChannel m ν hν X =
      (1 - ν : ℝ) • (someIso m * X * (someIso m)ᴴ) +
        ν • (X.trace • Matrix.single (none : Option m) none (1 : ℂ)) := by
  rw [erasureChannel_def, QuantumChannel.convexComb_apply, QuantumChannel.ofIsometry_apply,
    QuantumChannel.replacer_apply, sub_sub_cancel]

end Erasure

end Papers.arxiv_2411_19890

end
