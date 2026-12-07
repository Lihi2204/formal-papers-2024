module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Physically
   Consistent Modeling of Stacked Intelligent Metasurfaces Implemented with Beyond Diagonal
   RIS", arXiv:2402.12602 (v1), https://arxiv.org/abs/2402.12602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12602.NetworkModel
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# SISO Optimization and Circuit Complexity of D-RIS and BD-RIS SIMs

This module formalizes Section V and Section VI of Nerini and Clerckx (`arXiv:2402.12602v2`),
analyzing SISO channel gain optimization, upper bounds, exact achievability, circuit
complexity, and Rayleigh-Sommerfeld diffraction channel entries for stacked intelligent
metasurfaces (SIMs) implemented with diagonal RIS (D-RIS) and beyond diagonal RIS (BD-RIS).

All proofs are established unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2402_12602.sisoCascadeMatrix`, `Papers.arxiv_2402_12602.sisoChannelGain`,
  `Papers.arxiv_2402_12602.normalizedChannelGain`: SISO SIM cascade channel, channel gain
  `|h|²` (equation `(30)`), and normalized channel gain `G` (Section VI).
- `Papers.arxiv_2402_12602.dris_channelGain_le`: spectral-norm upper bound on `L`-layer D-RIS
  SISO channel gain (equation `(31)`).
- `Papers.arxiv_2402_12602.drisOptimalPhase`,
  `Papers.arxiv_2402_12602.dris_singleLayer_phase_optimal`: closed-form globally optimal
  per-layer phase update `θ_n^{(ℓ)} = -arg([u^{(ℓ)}]_n [v^{(ℓ)}]_n)`.
- `Papers.arxiv_2402_12602.bdris_oneLayer_block_eq`,
  `Papers.arxiv_2402_12602.exists_symm_unitary_vector_align`,
  `Papers.arxiv_2402_12602.bdris_oneLayer_channelGain_le`,
  `Papers.arxiv_2402_12602.exists_bdris_oneLayer_achieving_bound`: 1-layer BD-RIS block
  reformulation, global upper bound `‖h^R‖² ‖h^{(1)}‖²` (equation `(32)`), and exact
  achievability by a reciprocal lossless BD-RIS.
- `Papers.arxiv_2402_12602.bdris_multilayer_channelGain_le`,
  `Papers.arxiv_2402_12602.bdris_multilayer_channelGain_lt`,
  `Papers.arxiv_2402_12602.dris_le_bdris_channelGain`,
  `Papers.arxiv_2402_12602.dris_strictly_lt_bdris_channelGain`: optimality of `L = 1` BD-RIS
  and strict dominance over every `L`-layer D-RIS when `L ≥ 2` and `‖H^{(ℓ)}‖ < 1`.
- `Papers.arxiv_2402_12602.drisCircuitComplexity`,
  `Papers.arxiv_2402_12602.treeBdrisCircuitComplexity`,
  `Papers.arxiv_2402_12602.treeBdrisCircuitComplexity_lt_dris`: tunable impedance counts `3NL`
  versus `4N - 1`.
- `Papers.arxiv_2402_12602.rayleighSommerfeldEntry`,
  `Papers.arxiv_2402_12602.norm_rayleighSommerfeldEntry`: Rayleigh-Sommerfeld diffraction
  channel coefficient (equation `(34)`) and its modulus.

## Source correspondence

- Section V (`\label{eq:gain}`–`\label{eq:BDRIS-UB}`, equations `(30)`–`(33)`): D-RIS upper
  bound, alternating coordinate optimization, 1-layer BD-RIS bound and achievability,
  multi-layer optimality, and circuit complexity.
- Section VI (`\label{fig:results}`, equation `(34)`): Rayleigh-Sommerfeld diffraction entry,
  normalized channel gain `G`, and architectural observations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_12602

open Matrix
open scoped Matrix.Norms.L2Operator

section SisoCascade

/-- Effective `N × 1` signal vector `Θ^{(m+1)} * H^{(m+1)} * ... * Θ^{(2)} * H^{(2)} * Θ^{(1)} * h1`
emerging from the `(m + 1)`-th SIM layer in a SISO system. -/
@[expose] def sisoLayerOutput {N : ℕ} :
    (m : ℕ) → Matrix (Fin N) (Fin 1) ℂ →
      (Fin m → Matrix (Fin N) (Fin N) ℂ) →
      (Fin (m + 1) → Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin 1) ℂ
  | 0, h1, _, Θ => Θ 0 * h1
  | m + 1, h1, H, Θ =>
      Θ (Fin.last (m + 1)) * H (Fin.last m) *
        sisoLayerOutput m h1 (fun k ↦ H k.castSucc) (fun ℓ ↦ Θ ℓ.castSucc)

@[simp]
theorem sisoLayerOutput_zero {N : ℕ} (h1 : Matrix (Fin N) (Fin 1) ℂ)
    (H : Fin 0 → Matrix (Fin N) (Fin N) ℂ) (Θ : Fin 1 → Matrix (Fin N) (Fin N) ℂ) :
    sisoLayerOutput 0 h1 H Θ = Θ 0 * h1 := rfl

@[simp]
theorem sisoLayerOutput_succ {N m : ℕ} (h1 : Matrix (Fin N) (Fin 1) ℂ)
    (H : Fin (m + 1) → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (m + 2) → Matrix (Fin N) (Fin N) ℂ) :
    sisoLayerOutput (m + 1) h1 H Θ =
      Θ (Fin.last (m + 1)) * H (Fin.last m) *
        sisoLayerOutput m h1 (fun k ↦ H k.castSucc) (fun ℓ ↦ Θ ℓ.castSucc) := rfl

/-- Simplified `1 × 1` SISO channel matrix
`hR * Θ^{(L)} * H^{(L)} * ... * Θ^{(2)} * H^{(2)} * Θ^{(1)} * h1` for an `L`-layer (`L ≥ 1`)
`N`-element SIM (equation `(30)`). -/
@[expose] def sisoCascadeMatrix {N L : ℕ} (hL : 1 ≤ L)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ)
    (H : Fin (L - 1) → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin L → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  hR * sisoLayerOutput (L - 1) h1 H (fun ℓ ↦ Θ (ℓ.cast (Nat.sub_add_cancel hL)))

/-- Definitional unfolding lemma for `sisoCascadeMatrix`. -/
theorem sisoCascadeMatrix_def {N L : ℕ} (hL : 1 ≤ L)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ)
    (H : Fin (L - 1) → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    sisoCascadeMatrix hL hR h1 H Θ =
      hR * sisoLayerOutput (L - 1) h1 H (fun ℓ ↦ Θ (ℓ.cast (Nat.sub_add_cancel hL))) := rfl

@[simp]
theorem sisoCascadeMatrix_one {N : ℕ} (hR : Matrix (Fin 1) (Fin N) ℂ)
    (h1 : Matrix (Fin N) (Fin 1) ℂ) (H : Fin 0 → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin 1 → Matrix (Fin N) (Fin N) ℂ) :
    sisoCascadeMatrix (le_refl 1) hR h1 H Θ = hR * Θ 0 * h1 :=
  (Matrix.mul_assoc hR (Θ 0) h1).symm

/-- SISO channel gain `|h|² = ‖H 0 0‖ ^ 2` (equation `(30)`). -/
@[expose] noncomputable def sisoChannelGain (H : Matrix (Fin 1) (Fin 1) ℂ) : ℝ := ‖H 0 0‖ ^ 2

/-- Definitional unfolding lemma for `sisoChannelGain`. -/
theorem sisoChannelGain_def (H : Matrix (Fin 1) (Fin 1) ℂ) : sisoChannelGain H = ‖H 0 0‖ ^ 2 := rfl

/-- SISO channel gain is always nonnegative. -/
theorem sisoChannelGain_nonneg (H : Matrix (Fin 1) (Fin 1) ℂ) : 0 ≤ sisoChannelGain H := sq_nonneg _

/-- SISO channel gain is bounded by the squared `L²` operator norm of the `1 × 1` channel. -/
theorem sisoChannelGain_le_l2_opNorm_sq (H : Matrix (Fin 1) (Fin 1) ℂ) :
    sisoChannelGain H ≤ ‖H‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_l2_opNorm H 0 0) 2

/-- Normalized SISO channel gain `G = |h|² / (‖h^R‖² ‖h^{(1)}‖²)` (Section VI). -/
@[expose] noncomputable def normalizedChannelGain {N : ℕ} (hGain : ℝ)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ) : ℝ :=
  hGain / (‖hR‖ ^ 2 * ‖h1‖ ^ 2)

/-- Definitional unfolding lemma for `normalizedChannelGain`. -/
theorem normalizedChannelGain_def {N : ℕ} (hGain : ℝ)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ) :
    normalizedChannelGain hGain hR h1 = hGain / (‖hR‖ ^ 2 * ‖h1‖ ^ 2) := rfl

/-- Any channel gain bounded by `‖h^R‖² ‖h^{(1)}‖²` yields normalized gain `G ≤ 1`. -/
theorem normalizedChannelGain_le_one {N : ℕ} {hGain : ℝ}
    {hR : Matrix (Fin 1) (Fin N) ℂ} {h1 : Matrix (Fin N) (Fin 1) ℂ}
    (hhR : ‖hR‖ ≠ 0) (hh1 : ‖h1‖ ≠ 0) (hBound : hGain ≤ ‖hR‖ ^ 2 * ‖h1‖ ^ 2) :
    normalizedChannelGain hGain hR h1 ≤ 1 :=
  (div_le_one (mul_pos (sq_pos_of_ne_zero hhR) (sq_pos_of_ne_zero hh1))).mpr hBound

/-- Achieving `|h|² = ‖h^R‖² ‖h^{(1)}‖²` yields unit normalized channel gain `G = 1`
(Section VI, first observation). -/
theorem normalizedChannelGain_eq_one {N : ℕ} {hGain : ℝ}
    {hR : Matrix (Fin 1) (Fin N) ℂ} {h1 : Matrix (Fin N) (Fin 1) ℂ}
    (hhR : ‖hR‖ ≠ 0) (hh1 : ‖h1‖ ≠ 0) (hEq : hGain = ‖hR‖ ^ 2 * ‖h1‖ ^ 2) :
    normalizedChannelGain hGain hR h1 = 1 := by
  rw [normalizedChannelGain_def, hEq,
    div_self (mul_ne_zero (pow_ne_zero 2 hhR) (pow_ne_zero 2 hh1))]

end SisoCascade

section SpectralBoundsAndDris

/-- The `L²` operator norm of a diagonal phase-shift matrix on a nonempty index set equals `1`. -/
theorem diagonalPhaseMatrix_l2_opNorm_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (θ : n → ℝ) :
    ‖diagonalPhaseMatrix θ‖ = 1 := by
  rw [diagonalPhaseMatrix_def, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : (Finset.univ.sup fun i : n ↦ ‖Complex.exp (Complex.I * (θ i : ℂ))‖₊) = 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Complex.norm_exp_I_mul_ofReal]
    · obtain ⟨i₀⟩ := ‹Nonempty n›
      have h1 : ‖Complex.exp (Complex.I * (θ i₀ : ℂ))‖₊ = 1 := by
        rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one, Complex.norm_exp_I_mul_ofReal]
      exact h1 ▸ Finset.le_sup (f := fun i : n ↦ ‖Complex.exp (Complex.I * (θ i : ℂ))‖₊)
        (Finset.mem_univ i₀)
  rw [hsup, NNReal.coe_one]

/-- Every unitary matrix has `L²` operator norm at most `1`. -/
theorem unitaryGroup_l2_opNorm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖U‖ ≤ 1 := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hmul : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hUU]; exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma sisoLayerOutput_l2_opNorm_le {N : ℕ} :
    ∀ (m : ℕ) (h1 : Matrix (Fin N) (Fin 1) ℂ) (H : Fin m → Matrix (Fin N) (Fin N) ℂ)
      (Θ : Fin (m + 1) → Matrix (Fin N) (Fin N) ℂ),
      ‖sisoLayerOutput m h1 H Θ‖ ≤ (∏ ℓ : Fin (m + 1), ‖Θ ℓ‖) * (∏ k : Fin m, ‖H k‖) * ‖h1‖
  | 0, h1, _, Θ => by
      rw [sisoLayerOutput_zero, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
      exact Matrix.l2_opNorm_mul (Θ 0) h1
  | m + 1, h1, H, Θ => by
      rw [sisoLayerOutput_succ]
      have hIH := sisoLayerOutput_l2_opNorm_le m h1 (fun k ↦ H k.castSucc) (fun ℓ ↦ Θ ℓ.castSucc)
      have hstep : ‖Θ (Fin.last (m + 1)) * H (Fin.last m) *
          sisoLayerOutput m h1 (fun k ↦ H k.castSucc) (fun ℓ ↦ Θ ℓ.castSucc)‖ ≤
          ‖Θ (Fin.last (m + 1))‖ * ‖H (Fin.last m)‖ *
            ‖sisoLayerOutput m h1 (fun k ↦ H k.castSucc) (fun ℓ ↦ Θ ℓ.castSucc)‖ :=
        le_trans (Matrix.l2_opNorm_mul _ _)
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      calc ‖Θ (Fin.last (m + 1)) * H (Fin.last m) * _‖
          ≤ ‖Θ (Fin.last (m + 1))‖ * ‖H (Fin.last m)‖ *
              ((∏ ℓ : Fin (m + 1), ‖Θ ℓ.castSucc‖) * (∏ k : Fin m, ‖H k.castSucc‖) * ‖h1‖) :=
            le_trans hstep (mul_le_mul_of_nonneg_left hIH
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ = ((∏ ℓ : Fin (m + 1), ‖Θ ℓ.castSucc‖) * ‖Θ (Fin.last (m + 1))‖) *
              ((∏ k : Fin m, ‖H k.castSucc‖) * ‖H (Fin.last m)‖) * ‖h1‖ := by ring
        _ = (∏ ℓ : Fin (m + 2), ‖Θ ℓ‖) * (∏ k : Fin (m + 1), ‖H k‖) * ‖h1‖ := by
            rw [← Fin.prod_univ_castSucc (fun ℓ : Fin (m + 2) ↦ ‖Θ ℓ‖),
              ← Fin.prod_univ_castSucc (fun k : Fin (m + 1) ↦ ‖H k‖)]

private lemma sisoCascadeMatrix_channelGain_le {N L : ℕ} (hL : 1 ≤ L)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ)
    (H : Fin (L - 1) → Matrix (Fin N) (Fin N) ℂ) (Θ : Fin L → Matrix (Fin N) (Fin N) ℂ) :
    sisoChannelGain (sisoCascadeMatrix hL hR h1 H Θ) ≤
      ‖hR‖ ^ 2 * (∏ ℓ : Fin L, ‖Θ ℓ‖ ^ 2) * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 := by
  have hSub : L - 1 + 1 = L := Nat.sub_add_cancel hL
  have hProdΘ : (∏ ℓ : Fin (L - 1 + 1), ‖Θ (ℓ.cast hSub)‖) = ∏ ℓ : Fin L, ‖Θ ℓ‖ :=
    Fintype.prod_bijective (Fin.cast hSub) (finCongr hSub).bijective _ _ fun _ ↦ rfl
  have hNorm : ‖sisoCascadeMatrix hL hR h1 H Θ‖ ≤
      ‖hR‖ * (∏ ℓ : Fin L, ‖Θ ℓ‖) * (∏ k : Fin (L - 1), ‖H k‖) * ‖h1‖ := by
    rw [sisoCascadeMatrix_def]
    calc ‖hR * sisoLayerOutput (L - 1) h1 H (fun ℓ ↦ Θ (ℓ.cast hSub))‖
        ≤ ‖hR‖ * ‖sisoLayerOutput (L - 1) h1 H (fun ℓ ↦ Θ (ℓ.cast hSub))‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ ‖hR‖ * ((∏ ℓ : Fin (L - 1 + 1), ‖Θ (ℓ.cast hSub)‖) *
            (∏ k : Fin (L - 1), ‖H k‖) * ‖h1‖) :=
          mul_le_mul_of_nonneg_left (sisoLayerOutput_l2_opNorm_le _ _ _ _) (norm_nonneg _)
      _ = ‖hR‖ * (∏ ℓ : Fin L, ‖Θ ℓ‖) * (∏ k : Fin (L - 1), ‖H k‖) * ‖h1‖ := by rw [hProdΘ]; ring
  calc sisoChannelGain (sisoCascadeMatrix hL hR h1 H Θ)
      ≤ ‖sisoCascadeMatrix hL hR h1 H Θ‖ ^ 2 := sisoChannelGain_le_l2_opNorm_sq _
    _ ≤ (‖hR‖ * (∏ ℓ : Fin L, ‖Θ ℓ‖) * (∏ k : Fin (L - 1), ‖H k‖) * ‖h1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ = ‖hR‖ ^ 2 * (∏ ℓ : Fin L, ‖Θ ℓ‖ ^ 2) * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 := by
        simp only [mul_pow, Finset.prod_pow]

/-- Upper bound on the achievable SISO channel gain of an `L`-layer `N`-element SIM implemented
with D-RIS (equation `(31)`). -/
theorem dris_channelGain_le {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ)
    (H : Fin (L - 1) → Matrix (Fin N) (Fin N) ℂ) (θ : Fin L → Fin N → ℝ) :
    sisoChannelGain (sisoCascadeMatrix hL hR h1 H (fun ℓ ↦ diagonalPhaseMatrix (θ ℓ))) ≤
      ‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hBase := sisoCascadeMatrix_channelGain_le hL hR h1 H (fun ℓ ↦ diagonalPhaseMatrix (θ ℓ))
  have hProd : (∏ ℓ : Fin L, ‖diagonalPhaseMatrix (θ ℓ)‖ ^ 2) = 1 := by
    simp [diagonalPhaseMatrix_l2_opNorm_eq_one]
  rwa [hProd, mul_one] at hBase

/-- Closed-form globally optimal per-element D-RIS phase update
`θ_n^{(ℓ)} = -arg([u^{(ℓ)}]_n [v^{(ℓ)}]_n)` (Section V). -/
@[expose] noncomputable def drisOptimalPhase {N : ℕ} (u v : Fin N → ℂ) (n : Fin N) : ℝ :=
  -Complex.arg (u n * v n)

/-- Definitional unfolding lemma for `drisOptimalPhase`. -/
theorem drisOptimalPhase_def {N : ℕ} (u v : Fin N → ℂ) (n : Fin N) :
    drisOptimalPhase u v n = -Complex.arg (u n * v n) := rfl

private lemma mul_exp_I_neg_arg (z : ℂ) :
    z * Complex.exp (Complex.I * (-Complex.arg z : ℂ)) = (‖z‖ : ℂ) := by
  calc z * Complex.exp (Complex.I * (-Complex.arg z : ℂ))
      = (‖z‖ : ℂ) * (Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (-Complex.arg z : ℂ))) := by
        rw [← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
    _ = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I +
          Complex.I * (-Complex.arg z : ℂ)) := by rw [← Complex.exp_add]
    _ = (‖z‖ : ℂ) := by
        have hz : (Complex.arg z : ℂ) * Complex.I + Complex.I * (-Complex.arg z : ℂ) = 0 := by ring
        rw [hz, Complex.exp_zero, mul_one]

/-- Coherent alignment identity and global optimality of `drisOptimalPhase` over all D-RIS
phase vectors `φ : Fin N → ℝ` (Section V alternating coordinate optimization). -/
theorem dris_singleLayer_phase_optimal {N : ℕ} (u v : Fin N → ℂ) (φ : Fin N → ℝ) :
    ‖∑ n, u n * Complex.exp (Complex.I * (φ n : ℂ)) * v n‖ ^ 2 ≤
      ‖∑ n, u n * Complex.exp (Complex.I * (drisOptimalPhase u v n : ℂ)) * v n‖ ^ 2 ∧
    ‖∑ n, u n * Complex.exp (Complex.I * (drisOptimalPhase u v n : ℂ)) * v n‖ ^ 2 =
      (∑ n, ‖u n * v n‖) ^ 2 := by
  have hOptSum : (∑ n, u n * Complex.exp (Complex.I * (drisOptimalPhase u v n : ℂ)) * v n) =
      ((∑ n, ‖u n * v n‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [drisOptimalPhase_def, mul_right_comm, Complex.ofReal_neg]
    exact mul_exp_I_neg_arg (u n * v n)
  have hOptNorm : ‖∑ n, u n * Complex.exp (Complex.I * (drisOptimalPhase u v n : ℂ)) * v n‖ ^ 2 =
      (∑ n, ‖u n * v n‖) ^ 2 := by
    rw [hOptSum, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have hTri : ‖∑ n, u n * Complex.exp (Complex.I * (φ n : ℂ)) * v n‖ ≤ ∑ n, ‖u n * v n‖ :=
    le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun n _ ↦ by
      rw [mul_right_comm, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]))
  exact ⟨hOptNorm ▸ pow_le_pow_left₀ (norm_nonneg _) hTri 2, hOptNorm⟩

end SpectralBoundsAndDris

section BdRisSingleLayer

/-- Block-matrix reformulation of the `L = 1` SISO BD-RIS product
`h^R Θ_{21}^{(1)} h^{(1)} = [0, h^R] Θ^{(1)} [h^{(1)T}, 0]^T` (Section V). -/
theorem bdris_oneLayer_block_eq {N : ℕ}
    (Θ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ) :
    (hR * Θ.toBlocks₂₁ * h1) 0 0 =
      ((Matrix.fromBlocks 0 hR (0 : Matrix (Fin N) (Fin N) ℂ) 0 :
          Matrix (Fin 1 ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) * Θ *
        (Matrix.fromBlocks h1 (0 : Matrix (Fin N) (Fin N) ℂ) 0 0 :
          Matrix (Fin N ⊕ Fin N) (Fin 1 ⊕ Fin N) ℂ)) (Sum.inl 0) (Sum.inl 0) := by
  have hExpand : Θ = Matrix.fromBlocks Θ.toBlocks₁₁ Θ.toBlocks₁₂ Θ.toBlocks₂₁ Θ.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks Θ).symm
  rw [hExpand, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp

private lemma sum_star_mul_self_eq {d : ℕ} (z : Fin d → ℂ) :
    (∑ i, star (z i) * z i) = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma eq_zero_of_sum_norm_sq_eq_zero {d : ℕ} {z : Fin d → ℂ}
    (hz : ∑ i, ‖z i‖ ^ 2 = 0) (i : Fin d) : z i = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (hz ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)) (sq_nonneg _)))

private lemma norm_sub_sq_sum {d : ℕ} (a b : Fin d → ℂ) :
    (∑ i, ‖a i - b i‖ ^ 2) =
      (∑ i, ‖a i‖ ^ 2) + (∑ i, ‖b i‖ ^ 2) - 2 * (∑ i, star (b i) * a i).re := by
  have hpt : ∀ i : Fin d, ‖a i - b i‖ ^ 2 = ‖a i‖ ^ 2 + ‖b i‖ ^ 2 - 2 * (star (b i) * a i).re :=
    fun i ↦ by simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, RCLike.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Complex.re_sum, Finset.mul_sum]

private lemma norm_add_sq_sum {d : ℕ} (a b : Fin d → ℂ) :
    (∑ i, ‖a i + b i‖ ^ 2) =
      (∑ i, ‖a i‖ ^ 2) + (∑ i, ‖b i‖ ^ 2) + 2 * (∑ i, star (b i) * a i).re := by
  have hpt : ∀ i : Fin d, ‖a i + b i‖ ^ 2 = ‖a i‖ ^ 2 + ‖b i‖ ^ 2 + 2 * (star (b i) * a i).re :=
    fun i ↦ by simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, RCLike.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  simp only [hpt, Finset.sum_add_distrib, Complex.re_sum, Finset.mul_sum]

private lemma exists_unitary_map_orth_pair {d : ℕ} {idx0 idx1 : Fin d} (h01 : idx0 ≠ idx1)
    {e₁ e₂ f₁ f₂ : Fin d → ℂ}
    (he₁ : ∑ i, ‖e₁ i‖ ^ 2 = 1) (he₂ : ∑ i, ‖e₂ i‖ ^ 2 = 1)
    (he12 : (∑ i, star (e₁ i) * e₂ i) = 0)
    (hf₁ : ∑ i, ‖f₁ i‖ ^ 2 = 1) (hf₂ : ∑ i, ‖f₂ i‖ ^ 2 = 1)
    (hf12 : (∑ i, star (f₁ i) * f₂ i) = 0) :
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, U *ᵥ e₁ = f₁ ∧ U *ᵥ e₂ = f₂ := by
  let s : Set (Fin d) := {idx0, idx1}
  have hOr : ∀ (g₁ g₂ : Fin d → ℂ),
      (∑ i, ‖g₁ i‖ ^ 2 = 1) → (∑ i, ‖g₂ i‖ ^ 2 = 1) → (∑ i, star (g₁ i) * g₂ i) = 0 →
      Orthonormal ℂ (s.domRestrict fun i ↦ WithLp.toLp 2 (if i = idx0 then g₁ else g₂)) := by
    intro g₁ g₂ hg₁ hg₂ hg12
    rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, Set.domRestrict_apply, EuclideanSpace.inner_toLp_toLp,
        dotProduct]
      by_cases ha0 : a = idx0
      · simp only [ha0, ↓reduceIte, Pi.star_apply, mul_comm (g₁ _), sum_star_mul_self_eq,
          hg₁, Complex.ofReal_one]
      · simp only [ha0, ↓reduceIte, Pi.star_apply, mul_comm (g₂ _), sum_star_mul_self_eq,
          hg₂, Complex.ofReal_one]
    · have habSub : (⟨a, ha⟩ : s) ≠ ⟨b, hb⟩ := fun h ↦ hab (congr_arg Subtype.val h)
      simp only [habSub, ↓reduceIte, Set.domRestrict_apply, EuclideanSpace.inner_toLp_toLp,
        dotProduct]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · simp only [↓reduceIte, h01.symm]
        calc (∑ x, g₂ x * star (g₁ x)) = ∑ x, star (g₁ x) * g₂ x :=
              Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = 0 := hg12
      · simp only [↓reduceIte, h01.symm]
        have hconj := congr_arg star hg12
        simp only [star_sum, star_mul', star_star, star_zero] at hconj; exact hconj
      · exact absurd rfl hab
  obtain ⟨be, hbe⟩ :=
    (hOr e₁ e₂ he₁ he₂ he12).exists_orthonormalBasis_extension_of_card_eq (by simp)
  obtain ⟨bf, hbf⟩ :=
    (hOr f₁ f₂ hf₁ hf₂ hf12).exists_orthonormalBasis_extension_of_card_eq (by simp)
  let φ : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
    be.equiv bf (Equiv.refl (Fin d))
  let b0 := EuclideanSpace.basisFun (Fin d) ℂ
  let U : Matrix (Fin d) (Fin d) ℂ := φ.toMatrix b0.toBasis b0.toBasis
  have hAction : ∀ w : Fin d → ℂ, U *ᵥ w = (φ (WithLp.toLp 2 w)).ofLp := by
    intro w; ext i
    have hLin : Matrix.toLin b0.toBasis b0.toBasis U (WithLp.toLp 2 w) = φ (WithLp.toLp 2 w) :=
      Matrix.toLin_toMatrix b0.toBasis b0.toBasis φ.toLinearEquiv.toLinearMap ▸ rfl
    have hComp := congr_arg (fun z : EuclideanSpace ℂ (Fin d) ↦ b0.toBasis.repr z i) hLin
    rw [Matrix.toLin_apply] at hComp
    simpa [b0, EuclideanSpace.basisFun_repr, Matrix.mulVec, dotProduct] using hComp
  refine ⟨U, LinearIsometryEquiv.toMatrix_mem_unitaryGroup φ b0 b0, ?_, ?_⟩
  · have hbe0 : be idx0 = WithLp.toLp 2 e₁ := by
      have h1 := hbe idx0 (by simp [s]); simp only [↓reduceIte] at h1; exact h1
    have hbf0 : bf idx0 = WithLp.toLp 2 f₁ := by
      have h1 := hbf idx0 (by simp [s]); simp only [↓reduceIte] at h1; exact h1
    rw [hAction, ← hbe0]; simp [φ, hbf0]
  · have hbe1 : be idx1 = WithLp.toLp 2 e₂ := by
      have h1 := hbe idx1 (by simp [s]); simp only [h01.symm, ↓reduceIte] at h1; exact h1
    have hbf1 : bf idx1 = WithLp.toLp 2 f₂ := by
      have h1 := hbf idx1 (by simp [s]); simp only [h01.symm, ↓reduceIte] at h1; exact h1
    rw [hAction, ← hbe1]; simp [φ, hbf1]

private lemma unitary_transpose_mulVec_star {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (w : Fin d → ℂ) :
    Uᵀ *ᵥ (fun k ↦ star ((U *ᵥ w) k)) = fun i ↦ star (w i) := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, star_sum, star_mul',
    Finset.mul_sum]
  rw [Finset.sum_comm]
  calc (∑ j : Fin d, ∑ k : Fin d, U k i * (star (U k j) * star (w j)))
      = ∑ j : Fin d, (∑ k : Fin d, star (U k j) * U k i) * star (w j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : Fin d, (if j = i then (1 : ℂ) else 0) * star (w j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hentry : (∑ k : Fin d, star (U k j) * U k i) = if j = i then 1 else 0 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
            congr_fun (congr_fun hUU j) i
        rw [hentry]
    _ = star (w i) := by simp

private lemma transpose_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    Uᵀ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  ext i j
  have hentry := congr_fun (congr_fun hUU j) i
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.transpose_apply,
    Matrix.one_apply, mul_comm, eq_comm] using hentry

private lemma scaled_vec_norm_sq {d : ℕ} {a : ℝ} (ha : 0 < a) {z : Fin d → ℂ}
    (hz : ∑ i, ‖z i‖ ^ 2 = a ^ 2) :
    (∑ i, ‖((1 / a : ℝ) : ℂ) * z i‖ ^ 2) = 1 := by
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr ha.le),
    mul_pow, ← Finset.mul_sum, hz]
  rw [_root_.one_div_pow, one_div_mul_cancel (pow_ne_zero 2 ha.ne')]

/-- For any two complex vectors `u, v : Fin d → ℂ`, there exists a complex symmetric unitary
matrix `Θ` achieving the Cauchy-Schwarz upper bound `‖∑ i, u i * (Θ *ᵥ v) i‖² = ‖u‖₂² ‖v‖₂²`. -/
theorem exists_symm_unitary_vector_align {d : ℕ} (u v : Fin d → ℂ) :
    ∃ Θ : Matrix (Fin d) (Fin d) ℂ,
      Θ.IsSymm ∧ Θ ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      ‖∑ i, u i * (Θ *ᵥ v) i‖ ^ 2 = (∑ i, ‖u i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) := by
  by_cases hu : ∑ i, ‖u i‖ ^ 2 = 0
  · exact ⟨1, Matrix.isSymm_one, Submonoid.one_mem _, by simp [eq_zero_of_sum_norm_sq_eq_zero hu]⟩
  by_cases hv : ∑ i, ‖v i‖ ^ 2 = 0
  · exact ⟨1, Matrix.isSymm_one, Submonoid.one_mem _, by simp [eq_zero_of_sum_norm_sq_eq_zero hv]⟩
  have huPos : 0 < ∑ i, ‖u i‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hu)
  have hvPos : 0 < ∑ i, ‖v i‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hv)
  by_cases hd0 : d = 0
  · subst hd0; simp at hu
  let nu : ℝ := Real.sqrt (∑ i, ‖u i‖ ^ 2)
  let nv : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)
  have hnuPos : 0 < nu := Real.sqrt_pos.mpr huPos
  have hnvPos : 0 < nv := Real.sqrt_pos.mpr hvPos
  let x : Fin d → ℂ := fun i ↦ ((1 / nv : ℝ) : ℂ) * v i
  let y : Fin d → ℂ := fun i ↦ ((1 / nu : ℝ) : ℂ) * star (u i)
  have hxNorm : ∑ i, ‖x i‖ ^ 2 = 1 := scaled_vec_norm_sq hnvPos (Real.sq_sqrt hvPos.le).symm
  have hyNorm : ∑ i, ‖y i‖ ^ 2 = 1 :=
    scaled_vec_norm_sq hnuPos (by simp only [norm_star]; exact (Real.sq_sqrt huPos.le).symm)
  suffices hUnit : ∃ Θ : Matrix (Fin d) (Fin d) ℂ,
      Θ.IsSymm ∧ Θ ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ Θ *ᵥ x = y by
    obtain ⟨Θ, hSymm, hUnitMem, hΘx⟩ := hUnit
    refine ⟨Θ, hSymm, hUnitMem, ?_⟩
    have hvEq : v = fun i ↦ (nv : ℂ) * x i := by
      ext i; simp only [x]; push_cast; field_simp [hnvPos.ne']
    have huEq : u = fun i ↦ (nu : ℂ) * star (y i) := by
      ext i; simp only [y, star_mul', star_star]
      simp only [RCLike.star_def, Complex.conj_ofReal]; push_cast; field_simp [hnuPos.ne']
    have hΘv : Θ *ᵥ v = fun i ↦ (nv : ℂ) * y i := by
      rw [← hΘx, hvEq]; ext i; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hSum : (∑ i, u i * (Θ *ᵥ v) i) = ((nu * nv : ℝ) : ℂ) := by
      calc (∑ i, u i * (Θ *ᵥ v) i)
          = ((nu * nv : ℝ) : ℂ) * (∑ i, star (y i) * y i) := by
            rw [huEq, hΘv, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
        _ = ((nu * nv : ℝ) : ℂ) := by
            rw [sum_star_mul_self_eq, hyNorm, Complex.ofReal_one, mul_one]
    rw [hSum, Complex.norm_of_nonneg (mul_nonneg hnuPos.le hnvPos.le)]
    calc (nu * nv) ^ 2 = nu ^ 2 * nv ^ 2 := by ring
      _ = (∑ i, ‖u i‖ ^ 2) * (∑ i, ‖v i‖ ^ 2) := by
          rw [Real.sq_sqrt huPos.le, Real.sq_sqrt hvPos.le]
  by_cases hd1 : d = 1
  · subst hd1
    have hx0 : ‖x 0‖ = 1 := by
      have h : ‖x 0‖ ^ 2 = 1 := by simpa using hxNorm
      nlinarith [norm_nonneg (x 0)]
    have hy0 : ‖y 0‖ = 1 := by
      have h : ‖y 0‖ ^ 2 = 1 := by simpa using hyNorm
      nlinarith [norm_nonneg (y 0)]
    have hxNe : x 0 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let Θ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ y 0 / x 0
    have hΘNorm : ‖y 0 / x 0‖ = 1 := by rw [norm_div, hy0, hx0, div_one]
    refine ⟨Θ, by ext i j; fin_cases i; fin_cases j; rfl, ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']; ext i j; fin_cases i; fin_cases j
      simp only [Θ, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq]
      rw [RCLike.star_def, Complex.conj_mul', hΘNorm]; norm_num
    · ext i; fin_cases i; simp [Θ, Matrix.mulVec, dotProduct, div_mul_cancel₀ _ hxNe]
  · have hd2 : 2 ≤ d := by omega
    let idx0 : Fin d := ⟨0, by omega⟩
    let idx1 : Fin d := ⟨1, by omega⟩
    have h01 : idx0 ≠ idx1 := by simp [idx0, idx1, Fin.ext_iff]
    set β : ℂ := ∑ i, y i * x i
    let α : ℂ := Complex.exp (Complex.I * (Complex.arg β : ℂ))
    have hαNorm : ‖α‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    have hStarαβ : star α * β = (‖β‖ : ℂ) := by
      have hStarα : star α = Complex.exp (Complex.I * (-Complex.arg β : ℂ)) := by
        simp only [α, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal]; congr 1; ring
      rw [hStarα, mul_comm, mul_exp_I_neg_arg β]
    let y' : Fin d → ℂ := fun i ↦ α * star (y i)
    have hy'Norm : ∑ i, ‖y' i‖ ^ 2 = 1 := by
      simp only [y', norm_mul, hαNorm, norm_star, one_mul, hyNorm]
    let r : ℝ := ‖β‖
    have hr0 : 0 ≤ r := norm_nonneg β
    have hy'x : (∑ i, star (y' i) * x i) = (r : ℂ) := by
      calc (∑ i, star (y' i) * x i) = star α * β := by
            simp only [y', β, star_mul', star_star, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (r : ℂ) := hStarαβ
    have hr1 : r ≤ 1 := by
      have hsub := norm_sub_sq_sum x y'; rw [hxNorm, hy'Norm, hy'x, Complex.ofReal_re] at hsub
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖x i - y' i‖]
    let c : ℝ := Real.sqrt ((1 + r) / 2)
    let s : ℝ := Real.sqrt ((1 - r) / 2)
    have hcPos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hcSq : c ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
    have hsSq : s ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
    let e₁ : Fin d → ℂ := fun i ↦ ((1 / (2 * c) : ℝ) : ℂ) * (x i + y' i)
    have he₁Norm : ∑ i, ‖e₁ i‖ ^ 2 = 1 := by
      refine scaled_vec_norm_sq (mul_pos two_pos hcPos) ?_
      have hadd := norm_add_sq_sum x y'; rw [hxNorm, hy'Norm, hy'x, Complex.ofReal_re] at hadd
      linarith [hcSq]
    have hPair : ∃ e₂ : Fin d → ℂ, (∑ i, ‖e₂ i‖ ^ 2 = 1) ∧ (∑ i, star (e₁ i) * e₂ i) = 0 ∧
        (∀ i, x i = (c : ℂ) * e₁ i + (s : ℂ) * e₂ i) ∧
        (∀ i, y' i = (c : ℂ) * e₁ i - (s : ℂ) * e₂ i) := by
      by_cases hs0 : s = 0
      · have hrEq1 : r = 1 := by
          have hsq0 : s ^ 2 = 0 := by simp [hs0]
          linarith [hsSq]
        have hcEq1 : c = 1 := by simp only [c, hrEq1]; norm_num
        have hxy'Eq : x = y' := by
          have hsub := norm_sub_sq_sum x y'
          rw [hxNorm, hy'Norm, hy'x, Complex.ofReal_re, hrEq1] at hsub
          ext i; exact sub_eq_zero.mp (eq_zero_of_sum_norm_sq_eq_zero (by linarith) i)
        let w₀ : Fin d → ℂ := fun i ↦ Pi.single (M := fun _ ↦ ℂ) idx0 1 i - star (e₁ idx0) * e₁ i
        let w₁ : Fin d → ℂ := fun i ↦ Pi.single (M := fun _ ↦ ℂ) idx1 1 i - star (e₁ idx1) * e₁ i
        have horthW : ∀ k : Fin d,
            (∑ i, star (e₁ i) * (Pi.single (M := fun _ ↦ ℂ) k 1 i - star (e₁ k) * e₁ i)) = 0 :=
          fun k ↦ by
            calc (∑ i, star (e₁ i) * (Pi.single (M := fun _ ↦ ℂ) k 1 i - star (e₁ k) * e₁ i))
                = (∑ i, star (e₁ i) * Pi.single (M := fun _ ↦ ℂ) k 1 i) -
                    star (e₁ k) * (∑ i, star (e₁ i) * e₁ i) := by
                  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
                  congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
              _ = star (e₁ k) - star (e₁ k) * 1 := by
                  rw [sum_star_mul_self_eq, he₁Norm, Complex.ofReal_one, Finset.sum_eq_single k]
                  · simp
                  · intro i _ hik; simp [Pi.single_eq_of_ne hik]
                  · intro hmem; exact absurd (Finset.mem_univ k) hmem
              _ = 0 := by ring
        have hwNonzero : (∑ i, ‖w₀ i‖ ^ 2) ≠ 0 ∨ (∑ i, ‖w₁ i‖ ^ 2) ≠ 0 := by
          by_contra hBoth; push Not at hBoth
          have hA := eq_zero_of_sum_norm_sq_eq_zero hBoth.1 idx0
          have hB := eq_zero_of_sum_norm_sq_eq_zero hBoth.1 idx1
          have hC := eq_zero_of_sum_norm_sq_eq_zero hBoth.2 idx1
          simp only [w₀, w₁, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm,
            sub_eq_zero] at hA hB hC
          have he1i0 : e₁ idx0 ≠ 0 := fun hz ↦ by simp [hz] at hA
          have he1i1 : e₁ idx1 = 0 := by
            rcases mul_eq_zero.mp hB.symm with hst | hval
            · exact absurd (star_eq_zero.mp hst) he1i0
            · exact hval
          simp [he1i1] at hC
        obtain ⟨w, hwNe, hwOrth⟩ : ∃ w : Fin d → ℂ,
            (∑ i, ‖w i‖ ^ 2) ≠ 0 ∧ (∑ i, star (e₁ i) * w i) = 0 := by
          rcases hwNonzero with h0 | h1
          · exact ⟨w₀, h0, horthW idx0⟩
          · exact ⟨w₁, h1, horthW idx1⟩
        let nw : ℝ := ∑ i, ‖w i‖ ^ 2
        have hnwPos : 0 < nw :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hwNe)
        let e₂ : Fin d → ℂ := fun i ↦ ((1 / Real.sqrt nw : ℝ) : ℂ) * w i
        refine ⟨e₂, scaled_vec_norm_sq (Real.sqrt_pos.mpr hnwPos) (Real.sq_sqrt hnwPos.le).symm,
          ?_, ?_, ?_⟩
        · calc (∑ i, star (e₁ i) * e₂ i)
              = ((1 / Real.sqrt nw : ℝ) : ℂ) * (∑ i, star (e₁ i) * w i) := by
                simp only [e₂, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = 0 := by rw [hwOrth, mul_zero]
        · intro i; simp only [e₁, hcEq1, hs0, hxy'Eq]; push_cast; ring
        · intro i; simp only [e₁, hcEq1, hs0, hxy'Eq]; push_cast; ring
      · have hsPos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        let e₂ : Fin d → ℂ := fun i ↦ ((1 / (2 * s) : ℝ) : ℂ) * (x i - y' i)
        refine ⟨e₂, ?_, ?_, ?_, ?_⟩
        · refine scaled_vec_norm_sq (mul_pos two_pos hsPos) ?_
          have hsub := norm_sub_sq_sum x y'; rw [hxNorm, hy'Norm, hy'x, Complex.ofReal_re] at hsub
          linarith [hsSq]
        · have hcross : (∑ i, star (x i + y' i) * (x i - y' i)) = 0 := by
            have hxyConj : (∑ i, star (x i) * y' i) = (r : ℂ) := by
              have hconj := congr_arg star hy'x
              simp only [star_sum, star_mul', star_star] at hconj
              simp only [RCLike.star_def, Complex.conj_ofReal] at hconj
              calc (∑ i, star (x i) * y' i) = ∑ i, y' i * star (x i) :=
                    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
                _ = (r : ℂ) := hconj
            calc (∑ i, star (x i + y' i) * (x i - y' i))
                = (∑ i, star (x i) * x i) - (∑ i, star (y' i) * y' i) +
                    (∑ i, star (y' i) * x i) - (∑ i, star (x i) * y' i) := by
                  simp only [star_add, add_mul, mul_sub, Finset.sum_add_distrib,
                    Finset.sum_sub_distrib]; ring
              _ = 1 - 1 + (r : ℂ) - (r : ℂ) := by
                  rw [sum_star_mul_self_eq, hxNorm, sum_star_mul_self_eq, hy'Norm, hy'x, hxyConj]
                  simp
              _ = 0 := by ring
          calc (∑ i, star (e₁ i) * e₂ i)
              = (((1 / (2 * c)) * (1 / (2 * s)) : ℝ) : ℂ) *
                  (∑ i, star (x i + y' i) * (x i - y' i)) := by
                simp only [e₁, e₂, star_mul', RCLike.star_def, Complex.conj_ofReal,
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
            _ = 0 := by rw [hcross, mul_zero]
        · intro i; simp only [e₁, e₂]; push_cast; field_simp [hcPos.ne', hsPos.ne']; ring
        · intro i; simp only [e₁, e₂]; push_cast; field_simp [hcPos.ne', hsPos.ne']; ring
    obtain ⟨e₂, he₂Norm, he12, hxDecomp, hy'Decomp⟩ := hPair
    let f₁ : Fin d → ℂ := Pi.single idx0 1
    let f₂ : Fin d → ℂ := Complex.I • Pi.single idx1 1
    have hf₁Norm : ∑ i, ‖f₁ i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single idx0]; · simp [f₁]
      · intro i _ hi0; simp [f₁, Pi.single_eq_of_ne hi0]
      · intro hmem; exact absurd (Finset.mem_univ idx0) hmem
    have hf₂Norm : ∑ i, ‖f₂ i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single idx1]; · simp [f₂]
      · intro i _ hi1; simp [f₂, Pi.single_eq_of_ne hi1]
      · intro hmem; exact absurd (Finset.mem_univ idx1) hmem
    have hf12 : (∑ i, star (f₁ i) * f₂ i) = 0 := by
      rw [Finset.sum_eq_single idx0]; · simp [f₁, f₂, Pi.single_eq_of_ne h01]
      · intro i _ hi0; simp [f₁, Pi.single_eq_of_ne hi0]
      · intro hmem; exact absurd (Finset.mem_univ idx0) hmem
    obtain ⟨U, hUMem, hUe₁, hUe₂⟩ :=
      exists_unitary_map_orth_pair h01 he₁Norm he₂Norm he12 hf₁Norm hf₂Norm hf12
    have hUtUe₁ : (Uᵀ * U) *ᵥ e₁ = fun i ↦ star (e₁ i) := by
      rw [← Matrix.mulVec_mulVec, hUe₁]
      have hStarF1 : (fun k ↦ star ((U *ᵥ e₁) k)) = f₁ := by
        ext k; rw [hUe₁]; by_cases hk0 : k = idx0
        · subst hk0; simp [f₁]
        · simp [f₁, Pi.single_eq_of_ne hk0]
      calc Uᵀ *ᵥ f₁ = Uᵀ *ᵥ (fun k ↦ star ((U *ᵥ e₁) k)) := by rw [hStarF1]
        _ = fun i ↦ star (e₁ i) := unitary_transpose_mulVec_star hUMem e₁
    have hUtUe₂ : (Uᵀ * U) *ᵥ e₂ = fun i ↦ -star (e₂ i) := by
      rw [← Matrix.mulVec_mulVec, hUe₂]
      have hStarF2 : (fun k ↦ star ((U *ᵥ e₂) k)) = -f₂ := by
        ext k; rw [hUe₂]; by_cases hk1 : k = idx1
        · subst hk1; simp [f₂]
        · simp [f₂, Pi.single_eq_of_ne hk1]
      calc Uᵀ *ᵥ f₂ = -(Uᵀ *ᵥ (-f₂)) := by
            ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
        _ = -(Uᵀ *ᵥ (fun k ↦ star ((U *ᵥ e₂) k))) := by rw [hStarF2]
        _ = fun i ↦ -star (e₂ i) := by rw [unitary_transpose_mulVec_star hUMem e₂]; rfl
    let Θ : Matrix (Fin d) (Fin d) ℂ := α • (Uᵀ * U)
    refine ⟨Θ, ?_, ?_, ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
    · rw [Matrix.mem_unitaryGroup_iff']
      have hUtU : (Uᵀ * U)ᴴ * (Uᵀ * U) = 1 := Matrix.mem_unitaryGroup_iff'.mp
        (Submonoid.mul_mem _ (transpose_mem_unitaryGroup hUMem) hUMem)
      calc Θᴴ * Θ = (star α * α) • ((Uᵀ * U)ᴴ * (Uᵀ * U)) := by
            simp only [Θ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            rw [mul_comm α]
        _ = 1 := by rw [hUtU, RCLike.star_def, Complex.conj_mul', hαNorm]; norm_num
    · have hUtUx : (Uᵀ * U) *ᵥ x = fun i ↦ star (y' i) := by
        ext i; have hxvec : x = (c : ℂ) • e₁ + (s : ℂ) • e₂ := by ext j; exact hxDecomp j
        rw [hxvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hUtUe₁, hUtUe₂]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy'Decomp i, star_sub, star_mul',
          RCLike.star_def, Complex.conj_ofReal]; ring
      ext i
      simp only [Θ, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hUtUx, y', star_mul',
        star_star]
      calc α * (star α * y i) = (star α * α) * y i := by ring
        _ = y i := by rw [RCLike.star_def, Complex.conj_mul', hαNorm]; norm_num

private lemma isLosslessBdRis_l2_opNorm_le_one {N : ℕ}
    {Θ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hΘ : IsLosslessBdRis Θ) :
    ‖Θ‖ ≤ 1 := by
  have hmul : ‖Θ‖ * ‖Θ‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
      (isLosslessBdRis_iff_conjTranspose_mul_self Θ).mp hΘ]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg Θ]

private lemma isLosslessBdRis_toBlocks₂₁_l2_opNorm_le_one {N : ℕ}
    {Θ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hΘ : IsLosslessBdRis Θ) :
    ‖Θ.toBlocks₂₁‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  let xExt : EuclideanSpace ℂ (Fin N ⊕ Fin N) :=
    (EuclideanSpace.equiv (Fin N ⊕ Fin N) ℂ).symm (Sum.elim x.ofLp 0)
  have hElem : ∀ i : Fin N,
      ‖((EuclideanSpace.equiv (Fin N) ℂ).symm (Θ.toBlocks₂₁ *ᵥ x.ofLp)).ofLp i‖ ^ 2 =
        ‖((EuclideanSpace.equiv (Fin N ⊕ Fin N) ℂ).symm (Θ *ᵥ xExt.ofLp)).ofLp (Sum.inr i)‖ ^ 2 :=
    fun i ↦ by
      have hxExtOf : xExt.ofLp = Sum.elim x.ofLp 0 := rfl
      have hvec : (Θ.toBlocks₂₁ *ᵥ x.ofLp) i = (Θ *ᵥ xExt.ofLp) (Sum.inr i) := by
        simp [hxExtOf, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₂₁]
      change ‖(Θ.toBlocks₂₁ *ᵥ x.ofLp) i‖ ^ 2 = ‖(Θ *ᵥ xExt.ofLp) (Sum.inr i)‖ ^ 2; rw [hvec]
  have hSubSum :
      (∑ i : Fin N,
        ‖((EuclideanSpace.equiv (Fin N) ℂ).symm (Θ.toBlocks₂₁ *ᵥ x.ofLp)).ofLp i‖ ^ 2) ≤
        ∑ z : Fin N ⊕ Fin N,
          ‖((EuclideanSpace.equiv (Fin N ⊕ Fin N) ℂ).symm (Θ *ᵥ xExt.ofLp)).ofLp z‖ ^ 2 := by
    simp only [hElem, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hOp := Matrix.l2_opNorm_mulVec Θ xExt
  have hXNorm : ‖xExt‖ = ‖x‖ := by
    simp only [xExt, EuclideanSpace.norm_eq]; congr 1; simp [Fintype.sum_sum_type]
  have hSq : ‖(EuclideanSpace.equiv (Fin N ⊕ Fin N) ℂ).symm (Θ *ᵥ xExt.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    calc ‖(EuclideanSpace.equiv (Fin N ⊕ Fin N) ℂ).symm (Θ *ᵥ xExt.ofLp)‖ ^ 2
        ≤ (‖Θ‖ * ‖xExt‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hOp 2
      _ ≤ (1 * ‖x‖) ^ 2 := by
          rw [hXNorm]
          exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (isLosslessBdRis_l2_opNorm_le_one hΘ) (norm_nonneg _)) 2
      _ = ‖x‖ ^ 2 := by ring
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hSq
  exact hSubSum.trans hSq

/-- Global upper bound `|h|^2 ≤ ‖h^R‖² ‖h^{(1)}‖²` on the SISO channel gain of any 1-layer
lossless BD-RIS (equation `(32)`). -/
theorem bdris_oneLayer_channelGain_le {N : ℕ}
    {Θ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hΘ : IsLosslessBdRis Θ)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ) :
    sisoChannelGain (hR * Θ.toBlocks₂₁ * h1) ≤ ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := by
  have hNorm : ‖hR * Θ.toBlocks₂₁ * h1‖ ≤ ‖hR‖ * ‖h1‖ := by
    calc ‖hR * Θ.toBlocks₂₁ * h1‖ ≤ ‖hR * Θ.toBlocks₂₁‖ * ‖h1‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖hR‖ * ‖Θ.toBlocks₂₁‖ * ‖h1‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ‖hR‖ * 1 * ‖h1‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (isLosslessBdRis_toBlocks₂₁_l2_opNorm_le_one hΘ)
            (norm_nonneg _)) (norm_nonneg _)
      _ = ‖hR‖ * ‖h1‖ := by ring
  calc sisoChannelGain (hR * Θ.toBlocks₂₁ * h1)
      ≤ ‖hR * Θ.toBlocks₂₁ * h1‖ ^ 2 := sisoChannelGain_le_l2_opNorm_sq _
    _ ≤ (‖hR‖ * ‖h1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ = ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := by ring

private lemma l2_opNorm_finOne (A : Matrix (Fin 1) (Fin 1) ℂ) : ‖A‖ = ‖A 0 0‖ := by
  have hDiag : A = Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hDiag, Matrix.l2_opNorm_diagonal, Pi.norm_def]; simp

private lemma l2_opNorm_col_sq {N : ℕ} (h1 : Matrix (Fin N) (Fin 1) ℂ) :
    ‖h1‖ ^ 2 = ∑ i : Fin N, ‖h1 i 0‖ ^ 2 := by
  have hsq : ‖h1‖ ^ 2 = ‖h1ᴴ * h1‖ := by rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
  rw [hsq, l2_opNorm_finOne]
  have hentry : (h1ᴴ * h1) 0 0 = ((∑ i : Fin N, ‖h1 i 0‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      sum_star_mul_self_eq (fun i ↦ h1 i 0)
  rw [hentry, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma l2_opNorm_row_sq {N : ℕ} (hR : Matrix (Fin 1) (Fin N) ℂ) :
    ‖hR‖ ^ 2 = ∑ i : Fin N, ‖hR 0 i‖ ^ 2 := by
  rw [← Matrix.l2_opNorm_conjTranspose hR, l2_opNorm_col_sq]; simp [Matrix.conjTranspose_apply]

/-- Exact achievability of the upper bound `|h|^2 = ‖h^R‖² ‖h^{(1)}‖²` by a 1-layer reciprocal
lossless BD-RIS `Θ^{(1)}` (equation `(32)`). -/
theorem exists_bdris_oneLayer_achieving_bound {N : ℕ}
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ) :
    ∃ Θ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ,
      IsReciprocalBdRis Θ ∧
      sisoChannelGain (hR * Θ.toBlocks₂₁ * h1) = ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := by
  let e : Fin N ⊕ Fin N ≃ Fin (N + N) := finSumFinEquiv
  let u : Fin (N + N) → ℂ := fun k ↦ Sum.elim 0 (fun i ↦ hR 0 i) (e.symm k)
  let v : Fin (N + N) → ℂ := fun k ↦ Sum.elim (fun i ↦ h1 i 0) 0 (e.symm k)
  obtain ⟨Θ₀, hΘ₀Symm, hΘ₀Unit, hΘ₀Align⟩ := exists_symm_unitary_vector_align u v
  let Θ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := Θ₀.submatrix e e
  have hSymm : Θ.IsSymm := by ext a b; exact congr_fun (congr_fun hΘ₀Symm (e a)) (e b)
  have hLossless : Θ ∈ Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hUU : Θ₀ᴴ * Θ₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hΘ₀Unit
    ext a b; simp only [Θ, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    calc (∑ z : Fin N ⊕ Fin N, star (Θ₀ (e z) (e a)) * Θ₀ (e z) (e b))
        = ∑ k : Fin (N + N), star (Θ₀ k (e a)) * Θ₀ k (e b) :=
          e.sum_comp fun k ↦ star (Θ₀ k (e a)) * Θ₀ k (e b)
      _ = (Θ₀ᴴ * Θ₀) (e a) (e b) := rfl
      _ = if a = b then 1 else 0 := by rw [hUU]; simp [Matrix.one_apply, e.injective.eq_iff]
  have hProdEq : (hR * Θ.toBlocks₂₁ * h1) 0 0 = ∑ k : Fin (N + N), u k * (Θ₀ *ᵥ v) k := by
    rw [← e.sum_comp fun k ↦ u k * (Θ₀ *ᵥ v) k, Fintype.sum_sum_type]
    simp only [u, v, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add]
    have hRhs : (∑ x : Fin N, hR 0 x * (Θ₀ *ᵥ v) (e (Sum.inr x))) =
        ∑ i : Fin N, hR 0 i * ∑ j : Fin N, Θ₀ (e (Sum.inr i)) (e (Sum.inl j)) * h1 j 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      simp only [Matrix.mulVec, dotProduct]
      rw [← e.sum_comp fun k ↦ Θ₀ (e (Sum.inr i)) k * v k, Fintype.sum_sum_type]; simp [v]
    rw [hRhs]; simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Θ, Matrix.submatrix_apply, Matrix.toBlocks₂₁, Matrix.of_apply]; ring
  have huSum : (∑ k : Fin (N + N), ‖u k‖ ^ 2) = ‖hR‖ ^ 2 := by
    rw [← e.sum_comp fun k ↦ ‖u k‖ ^ 2, Fintype.sum_sum_type, l2_opNorm_row_sq]; simp [u]
  have hvSum : (∑ k : Fin (N + N), ‖v k‖ ^ 2) = ‖h1‖ ^ 2 := by
    rw [← e.sum_comp fun k ↦ ‖v k‖ ^ 2, Fintype.sum_sum_type, l2_opNorm_col_sq]; simp [v]
  refine ⟨Θ, (isReciprocalBdRis_iff Θ).mpr ⟨(isReciprocalRis_iff Θ).mpr hSymm,
    (isLosslessBdRis_iff Θ).mpr hLossless⟩, ?_⟩
  rw [sisoChannelGain_def, hProdEq, hΘ₀Align, huSum, hvSum]

end BdRisSingleLayer

section MultiLayerAndComplexity

private lemma prod_norm_sq_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    (∏ i ∈ s, f i ^ 2) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : f a ^ 2 ≤ 1 := by nlinarith [hf0 a, hf1 a]
      have hs0 : 0 ≤ ∏ i ∈ s, f i ^ 2 := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith

private lemma prod_norm_sq_lt_one_of_lt_one {N m : ℕ} (hm : 0 < m)
    {H : Fin m → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ k, ‖H k‖ < 1) :
    (∏ k : Fin m, ‖H k‖ ^ 2) < 1 := by
  let k₀ : Fin m := ⟨0, hm⟩
  have hk₀ : ‖H k₀‖ ^ 2 < 1 := by have h := hH k₀; nlinarith [norm_nonneg (H k₀)]
  have hRest : (∏ k ∈ Finset.univ.erase k₀, ‖H k‖ ^ 2) ≤ 1 :=
    prod_norm_sq_le_one _ (fun _ ↦ norm_nonneg _) (fun k ↦ (hH k).le)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  nlinarith [Finset.prod_nonneg (s := Finset.univ.erase k₀) fun k _ ↦ sq_nonneg ‖H k‖]

private lemma cascade_prod_le_oneLayer {N L : ℕ}
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ)
    (H : Fin (L - 1) → Matrix (Fin N) (Fin N) ℂ) (hH : ∀ k, ‖H k‖ ≤ 1) :
    ‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 ≤ ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := by
  have hProdH : (∏ k : Fin (L - 1), ‖H k‖ ^ 2) ≤ 1 :=
    prod_norm_sq_le_one _ (fun _ ↦ norm_nonneg _) hH
  calc ‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2
      = (‖hR‖ ^ 2 * ‖h1‖ ^ 2) * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) := by ring
    _ ≤ (‖hR‖ ^ 2 * ‖h1‖ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hProdH (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := mul_one _

private lemma cascade_prod_lt_oneLayer {N L : ℕ} (hL2 : 2 ≤ L)
    {hR : Matrix (Fin 1) (Fin N) ℂ} {h1 : Matrix (Fin N) (Fin 1) ℂ}
    (hhR : ‖hR‖ ≠ 0) (hh1 : ‖h1‖ ≠ 0)
    (H : Fin (L - 1) → Matrix (Fin N) (Fin N) ℂ) (hH : ∀ k, ‖H k‖ < 1) :
    ‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 < ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := by
  have hProdH : (∏ k : Fin (L - 1), ‖H k‖ ^ 2) < 1 := prod_norm_sq_lt_one_of_lt_one (by omega) hH
  have hPos : 0 < ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := mul_pos (sq_pos_of_ne_zero hhR) (sq_pos_of_ne_zero hh1)
  calc ‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2
      = (‖hR‖ ^ 2 * ‖h1‖ ^ 2) * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) := by ring
    _ < (‖hR‖ ^ 2 * ‖h1‖ ^ 2) * 1 := mul_lt_mul_of_pos_left hProdH hPos
    _ = ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := mul_one _

/-- Multi-layer upper bound: for any `L ≥ 1`, any lossless BD-RIS layers `Θ^{(ℓ)}`, and any
inter-layer channels with `‖H^{(ℓ)}‖ ≤ 1`, the `L`-layer SISO BD-RIS gain never exceeds the
1-layer upper bound `‖h^R‖² ‖h^{(1)}‖²` (Section V). -/
theorem bdris_multilayer_channelGain_le {N L : ℕ} (hL : 1 ≤ L)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ)
    (H : Fin (L - 1) → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin L → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hΘ : ∀ ℓ, IsLosslessBdRis (Θ ℓ)) (hH : ∀ k, ‖H k‖ ≤ 1) :
    sisoChannelGain (sisoCascadeMatrix hL hR h1 H (fun ℓ ↦ (Θ ℓ).toBlocks₂₁)) ≤
      ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := by
  have hBase := sisoCascadeMatrix_channelGain_le hL hR h1 H (fun ℓ ↦ (Θ ℓ).toBlocks₂₁)
  have hProdΘ : (∏ ℓ : Fin L, ‖(Θ ℓ).toBlocks₂₁‖ ^ 2) ≤ 1 :=
    prod_norm_sq_le_one _ (fun _ ↦ norm_nonneg _)
      (fun ℓ ↦ isLosslessBdRis_toBlocks₂₁_l2_opNorm_le_one (hΘ ℓ))
  have hStep : ‖hR‖ ^ 2 * (∏ ℓ : Fin L, ‖(Θ ℓ).toBlocks₂₁‖ ^ 2) *
      (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 ≤
      ‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 := by
    calc ‖hR‖ ^ 2 * (∏ ℓ : Fin L, ‖(Θ ℓ).toBlocks₂₁‖ ^ 2) *
          (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2
        = (∏ ℓ : Fin L, ‖(Θ ℓ).toBlocks₂₁‖ ^ 2) *
            (‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2) := by ring
      _ ≤ 1 * (‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hProdΘ (mul_nonneg
            (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _))
      _ = ‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 := one_mul _
  exact hBase.trans (hStep.trans (cascade_prod_le_oneLayer hR h1 H hH))

/-- Strict suboptimality of `L ≥ 2` BD-RIS layers whenever `‖h^R‖ ≠ 0`, `‖h^{(1)}‖ ≠ 0`, and
`‖H^{(ℓ)}‖ < 1` (Section V). -/
theorem bdris_multilayer_channelGain_lt {N L : ℕ} (hL2 : 2 ≤ L)
    {hR : Matrix (Fin 1) (Fin N) ℂ} {h1 : Matrix (Fin N) (Fin 1) ℂ}
    (hhR : ‖hR‖ ≠ 0) (hh1 : ‖h1‖ ≠ 0)
    (H : Fin (L - 1) → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin L → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hΘ : ∀ ℓ, IsLosslessBdRis (Θ ℓ)) (hH : ∀ k, ‖H k‖ < 1) :
    sisoChannelGain (sisoCascadeMatrix (by omega : 1 ≤ L) hR h1 H (fun ℓ ↦ (Θ ℓ).toBlocks₂₁)) <
      ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := by
  calc sisoChannelGain (sisoCascadeMatrix (by omega : 1 ≤ L) hR h1 H (fun ℓ ↦ (Θ ℓ).toBlocks₂₁))
      ≤ ‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 := by
          have hBase :=
            sisoCascadeMatrix_channelGain_le (by omega : 1 ≤ L) hR h1 H (fun ℓ ↦ (Θ ℓ).toBlocks₂₁)
          have hProdΘ : (∏ ℓ : Fin L, ‖(Θ ℓ).toBlocks₂₁‖ ^ 2) ≤ 1 :=
            prod_norm_sq_le_one _ (fun _ ↦ norm_nonneg _)
              (fun ℓ ↦ isLosslessBdRis_toBlocks₂₁_l2_opNorm_le_one (hΘ ℓ))
          have hNonneg : 0 ≤ ‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 :=
            mul_nonneg (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
              (sq_nonneg _)
          calc _ ≤ ‖hR‖ ^ 2 * (∏ ℓ : Fin L, ‖(Θ ℓ).toBlocks₂₁‖ ^ 2) *
                    (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 := hBase
            _ = (∏ ℓ : Fin L, ‖(Θ ℓ).toBlocks₂₁‖ ^ 2) *
                  (‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2) := by ring
            _ ≤ 1 * (‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hProdΘ hNonneg
            _ = ‖hR‖ ^ 2 * (∏ k : Fin (L - 1), ‖H k‖ ^ 2) * ‖h1‖ ^ 2 := one_mul _
    _ < ‖hR‖ ^ 2 * ‖h1‖ ^ 2 := cascade_prod_lt_oneLayer hL2 hhR hh1 H hH

/-- Dominance of 1-layer BD-RIS over any `L`-layer D-RIS (`|h^{D-RIS}|² ≤ |h^{BD-RIS}|²`,
equation `(33)`). -/
theorem dris_le_bdris_channelGain {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hR : Matrix (Fin 1) (Fin N) ℂ) (h1 : Matrix (Fin N) (Fin 1) ℂ)
    (H : Fin (L - 1) → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ k, ‖H k‖ ≤ 1) (θ : Fin L → Fin N → ℝ) :
    ∃ Θ₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ,
      IsReciprocalBdRis Θ₁ ∧
      sisoChannelGain (sisoCascadeMatrix hL hR h1 H (fun ℓ ↦ diagonalPhaseMatrix (θ ℓ))) ≤
        sisoChannelGain (hR * Θ₁.toBlocks₂₁ * h1) := by
  obtain ⟨Θ₁, hRecip, hAchieve⟩ := exists_bdris_oneLayer_achieving_bound hR h1
  refine ⟨Θ₁, hRecip, ?_⟩; rw [hAchieve]
  exact (dris_channelGain_le hN hL hR h1 H θ).trans (cascade_prod_le_oneLayer hR h1 H hH)

/-- Strict dominance of 1-layer BD-RIS over any `L`-layer D-RIS (`|h^{D-RIS}|² < |h^{BD-RIS}|²`,
equation `(33)`) when `L ≥ 2`, `‖h^R‖ ≠ 0`, `‖h^{(1)}‖ ≠ 0`, and `‖H^{(ℓ)}‖ < 1`. -/
theorem dris_strictly_lt_bdris_channelGain {N L : ℕ} (hN : 1 ≤ N) (hL2 : 2 ≤ L)
    {hR : Matrix (Fin 1) (Fin N) ℂ} {h1 : Matrix (Fin N) (Fin 1) ℂ}
    (hhR : ‖hR‖ ≠ 0) (hh1 : ‖h1‖ ≠ 0)
    (H : Fin (L - 1) → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ k, ‖H k‖ < 1) (θ : Fin L → Fin N → ℝ) :
    ∃ Θ₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ,
      IsReciprocalBdRis Θ₁ ∧
      sisoChannelGain
          (sisoCascadeMatrix (by omega : 1 ≤ L) hR h1 H (fun ℓ ↦ diagonalPhaseMatrix (θ ℓ))) <
        sisoChannelGain (hR * Θ₁.toBlocks₂₁ * h1) := by
  obtain ⟨Θ₁, hRecip, hAchieve⟩ := exists_bdris_oneLayer_achieving_bound hR h1
  refine ⟨Θ₁, hRecip, ?_⟩; rw [hAchieve]
  exact lt_of_le_of_lt (dris_channelGain_le hN (by omega : 1 ≤ L) hR h1 H θ)
    (cascade_prod_lt_oneLayer hL2 hhR hh1 H hH)

/-- Total number of tunable impedance components `3NL` in an `L`-layer `N`-element transmissive
D-RIS SIM architecture (Section V). -/
@[expose] def drisCircuitComplexity (N L : ℕ) : ℕ := 3 * N * L

/-- Definitional unfolding lemma for `drisCircuitComplexity`. -/
theorem drisCircuitComplexity_def (N L : ℕ) : drisCircuitComplexity N L = 3 * N * L := rfl

/-- Total number of tunable impedance components `4N - 1` in a 1-layer `N`-element
tree-connected BD-RIS SIM architecture (Section V). -/
@[expose] def treeBdrisCircuitComplexity (N : ℕ) : ℕ := 4 * N - 1

/-- Definitional unfolding lemma for `treeBdrisCircuitComplexity`. -/
theorem treeBdrisCircuitComplexity_def (N : ℕ) : treeBdrisCircuitComplexity N = 4 * N - 1 := rfl

/-- For every `N ≥ 1` and `L ≥ 2`, a 1-layer tree-connected BD-RIS SIM requires strictly fewer
tunable impedances than an `L`-layer D-RIS SIM (`4N - 1 < 3NL`, Section V & VI). -/
theorem treeBdrisCircuitComplexity_lt_dris {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) :
    treeBdrisCircuitComplexity N < drisCircuitComplexity N L := by
  rw [treeBdrisCircuitComplexity_def, drisCircuitComplexity_def]
  have hMul : 6 * N ≤ 3 * N * L :=
    calc 6 * N = 3 * N * 2 := by ring
      _ ≤ 3 * N * L := Nat.mul_le_mul_left (3 * N) hL
  omega

/-- Rayleigh-Sommerfeld diffraction channel entry
`[H^{(ℓ)}]_{i,j} = (A cos(α) / d) (1 / (2π d) - j / λ) exp(j 2π d / λ)` with element area
`A = (λ / 2)²` (equation `(34)`). -/
@[expose] noncomputable def rayleighSommerfeldEntry (wavelength α d : ℝ) : ℂ :=
  let A : ℝ := (wavelength / 2) ^ 2
  ((A * Real.cos α / d : ℝ) : ℂ) *
    (((1 / (2 * Real.pi * d) : ℝ) : ℂ) - Complex.I * ((1 / wavelength : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((2 * Real.pi * d / wavelength : ℝ) : ℂ))

/-- Definitional unfolding lemma for `rayleighSommerfeldEntry`. -/
theorem rayleighSommerfeldEntry_def (wavelength α d : ℝ) :
    rayleighSommerfeldEntry wavelength α d =
      (((wavelength / 2) ^ 2 * Real.cos α / d : ℝ) : ℂ) *
        (((1 / (2 * Real.pi * d) : ℝ) : ℂ) - Complex.I * ((1 / wavelength : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * d / wavelength : ℝ) : ℂ)) := rfl

/-- Exact modulus of the Rayleigh-Sommerfeld diffraction entry (equation `(34)`) for positive
wavelength `wavelength > 0` and positive propagation distance `d > 0`. -/
theorem norm_rayleighSommerfeldEntry {wavelength d : ℝ} (hwl : 0 < wavelength) (hd : 0 < d)
    (α : ℝ) :
    ‖rayleighSommerfeldEntry wavelength α d‖ =
      ((wavelength / 2) ^ 2 * |Real.cos α| / d) *
        Real.sqrt ((1 / (2 * Real.pi * d)) ^ 2 + (1 / wavelength) ^ 2) := by
  rw [rayleighSommerfeldEntry_def, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have habs : |(wavelength / 2) ^ 2 * Real.cos α / d| =
      (wavelength / 2) ^ 2 * |Real.cos α| / d := by
    rw [abs_div, abs_mul, abs_of_nonneg (pow_pos (half_pos hwl) 2).le, abs_of_pos hd]
  rw [habs]; congr 1
  set z : ℂ := ((1 / (2 * Real.pi * d) : ℝ) : ℂ) - Complex.I * ((1 / wavelength : ℝ) : ℂ)
  have hre : z.re = 1 / (2 * Real.pi * d) := by simp [z]
  have him : z.im = -(1 / wavelength) := by simp [z]
  rw [Complex.norm_def, Complex.normSq_apply, hre, him]; ring_nf

end MultiLayerAndComplexity

end Papers.arxiv_2402_12602
