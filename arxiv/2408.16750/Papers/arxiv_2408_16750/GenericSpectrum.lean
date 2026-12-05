module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v1), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FreeGroup.UnitaryGeneric
public import Papers.arxiv_2408_16750.QubitTransferGap

import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Generic Dual-Unitary Transfer Spectrum and Dynamical Correlation Decay

This module formalizes Theorem 1 of `arXiv:2408.16750v1` for both the left
and right generic dual-unitary families $\mathcal{S}_{\leftarrow}$ and $\mathcal{S}_{\rightarrow}$
in every local dimension $d \ge 1$ simultaneously for all transfer widths $z \in \mathbb{N}$, as
well as exponential decay of infinite-temperature dynamical correlation functions for
finite-support traceless operators and almost-sure qubit ($d = 2$) ergodic mixing, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16750.theorem1_generic_leftTransferMatrix`,
  `Papers.arxiv_2408_16750.theorem1_generic_rightTransferMatrix`:
  Theorem 1 for $\mathcal{S}_{\leftarrow}$ and $\mathcal{S}_{\rightarrow}$, establishing almost
  surely and simultaneously for all $z \in \mathbb{N}$ that $d$ is the unique peripheral eigenvalue
  with one-dimensional left/right eigenspaces spanned by $|\circ\rangle^{\otimes z}$ and
  exponential relaxation $(T_z)^x = d^x P_{\circ,z} + O(\lambda_2^x)$ with $\lambda_2 < d$.
* `Papers.arxiv_2408_16750.opToFolded`,
  `Papers.arxiv_2408_16750.leftDynamicalCorr`,
  `Papers.arxiv_2408_16750.rightDynamicalCorr`:
  operator vectorization to folded space and infinite-temperature left- and right-moving
  dynamical correlation functions.
* `Papers.arxiv_2408_16750.ae_leftDynamicalCorr_tendsto_zero`,
  `Papers.arxiv_2408_16750.ae_rightDynamicalCorr_tendsto_zero`,
  `Papers.arxiv_2408_16750.ae_qubit_ergodic_mixing`:
  almost-sure exponential decay of finite-support traceless dynamical correlations for
  $\mathcal{S}_{\leftarrow}$ and $\mathcal{S}_{\rightarrow}$, and simultaneous left/right ergodic
  mixing for generic two-qubit dual-unitary circuits.

## Source correspondence

* Theorem 1 and exponential transfer-matrix replacement: `\label{sec:entanglementchaotic}`,
  `\label{eq:replacementchaos}`.
* Finite-support dynamical correlations and qubit ergodicity: Section 3.1, paragraph after Eq. (19).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16750

open Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Projector Range, Spatial Reflection, and Dimension-One Identities -/

private lemma inv_sqrt_pow_sq (d z : ℕ) :
    ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹) * ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹) =
      ((d : ℂ) ^ z)⁻¹ := by
  have hsq : ((Real.sqrt d : ℝ) ^ z) ^ 2 = (d : ℝ) ^ z := by
    rw [← pow_mul, mul_comm z 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [← mul_inv, ← sq, ← Complex.ofReal_pow, hsq, Complex.ofReal_pow, Complex.ofReal_natCast]

/-- Applying the normalized projector `bulletProj d z` on the right projects onto the line spanned
by `bulletTensorVec d z`. -/
theorem bulletProj_mulVec (d z : ℕ) (v : (Fin z → FoldedSite d) → ℂ) :
    bulletProj d z *ᵥ v =
      ((((d : ℂ) ^ z)⁻¹) * (star (bulletTensorVec d z) ⬝ᵥ v)) • bulletTensorVec d z := by
  ext σ
  simp only [Matrix.mulVec, dotProduct, bulletProj_apply, inv_sqrt_pow_sq, Pi.smul_apply,
    smul_eq_mul, star_bulletTensorVec, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun τ _ ↦ by ring

/-- Applying the normalized projector `bulletProj d z` on the left projects onto the line spanned
by `bulletTensorVec d z`. -/
theorem vecMul_bulletProj (d z : ℕ) (Ψ : (Fin z → FoldedSite d) → ℂ) :
    Ψ ᵥ* bulletProj d z =
      ((((d : ℂ) ^ z)⁻¹) * (Ψ ⬝ᵥ bulletTensorVec d z)) • bulletTensorVec d z := by
  ext τ
  simp only [Matrix.vecMul, dotProduct, bulletProj_apply, inv_sqrt_pow_sq, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- For `1 ≤ d`, `bulletProj d z` fixes `bulletTensorVec d z` on the right. -/
@[simp] theorem bulletProj_mulVec_bulletTensorVec {d : ℕ} (hd : 1 ≤ d) (z : ℕ) :
    bulletProj d z *ᵥ bulletTensorVec d z = bulletTensorVec d z := by
  rw [bulletProj_mulVec, star_bulletTensorVec, dotProduct_bulletTensorVec_self,
    inv_mul_cancel₀ (pow_ne_zero z (Nat.cast_ne_zero.mpr (by omega))), one_smul]

/-- For `1 ≤ d`, `bulletProj d z` fixes `bulletTensorVec d z` on the left. -/
@[simp] theorem vecMul_bulletProj_bulletTensorVec {d : ℕ} (hd : 1 ≤ d) (z : ℕ) :
    bulletTensorVec d z ᵥ* bulletProj d z = bulletTensorVec d z := by
  rw [vecMul_bulletProj, dotProduct_bulletTensorVec_self,
    inv_mul_cancel₀ (pow_ne_zero z (Nat.cast_ne_zero.mpr (by omega))), one_smul]

/-- For `1 ≤ d`, a vector is fixed by `bulletProj d z *ᵥ ·` if and only if it is a scalar multiple
of `bulletTensorVec d z`. -/
theorem bulletProj_mulVec_eq_self_iff {d : ℕ} (hd : 1 ≤ d) (z : ℕ)
    (v : (Fin z → FoldedSite d) → ℂ) :
    bulletProj d z *ᵥ v = v ↔ ∃ c : ℂ, v = c • bulletTensorVec d z := by
  constructor
  · intro hv
    refine ⟨((d : ℂ) ^ z)⁻¹ * (star (bulletTensorVec d z) ⬝ᵥ v), ?_⟩
    calc v = bulletProj d z *ᵥ v := hv.symm
      _ = _ := bulletProj_mulVec d z v
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, bulletProj_mulVec_bulletTensorVec hd z]

/-- For `1 ≤ d`, a covector is fixed by `· ᵥ* bulletProj d z` if and only if it is a scalar
multiple of `bulletTensorVec d z`. -/
theorem vecMul_bulletProj_eq_self_iff {d : ℕ} (hd : 1 ≤ d) (z : ℕ)
    (Ψ : (Fin z → FoldedSite d) → ℂ) :
    Ψ ᵥ* bulletProj d z = Ψ ↔ ∃ c : ℂ, Ψ = c • bulletTensorVec d z := by
  constructor
  · intro hΨ
    refine ⟨((d : ℂ) ^ z)⁻¹ * (Ψ ⬝ᵥ bulletTensorVec d z), ?_⟩
    calc Ψ = Ψ ᵥ* bulletProj d z := hΨ.symm
      _ = _ := vecMul_bulletProj d z Ψ
  · rintro ⟨c, rfl⟩
    rw [Matrix.smul_vecMul, vecMul_bulletProj_bulletTensorVec hd z]

/-- Spatial reflection intertwines `rightTransferMatrix (rightDUGate p) z` with
`leftTransferMatrix (leftDUGate p) z`. -/
@[simp] theorem rightTransferMatrix_rightDUGate {d : ℕ} (p : DUParams d) (z : ℕ) :
    rightTransferMatrix (rightDUGate p) z = leftTransferMatrix (leftDUGate p) z := by
  rw [rightTransferMatrix_def, rightDUGate_def, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (swapGate d) (swapGate d), swapGate_mul_self, one_mul,
    Matrix.mul_assoc, swapGate_mul_self, Matrix.mul_one]

/-- Spatial reflection intertwines `leftTransferMatrix (rightDUGate p) z` with
`rightTransferMatrix (leftDUGate p) z`. -/
@[simp] theorem leftTransferMatrix_rightDUGate {d : ℕ} (p : DUParams d) (z : ℕ) :
    leftTransferMatrix (rightDUGate p) z = rightTransferMatrix (leftDUGate p) z := by
  rw [rightTransferMatrix_def, rightDUGate_def]

private lemma bulletTensorVec_one (z : ℕ) (σ : Fin z → FoldedSite 1) :
    bulletTensorVec 1 z σ = 1 := by
  rw [bulletTensorVec_apply]
  exact Finset.prod_eq_one fun a _ ↦ by
    simp [bulletVec_apply, Subsingleton.elim (σ a).1 (σ a).2]

private lemma bulletProj_one (z : ℕ) : bulletProj 1 z = 1 := by
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    rw [bulletProj_apply, inv_sqrt_pow_sq, bulletTensorVec_one]
    simp
  · exact absurd (Subsingleton.elim σ τ) hστ

private lemma leftTransferMatrix_one_eq_one {U : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 1 × Fin 1) ℂ) (z : ℕ) :
    leftTransferMatrix U z = 1 := by
  have hmul := leftTransferMatrix_mulVec_bulletTensorVec hU z
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    have hσ := congr_fun hmul σ
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Nat.cast_one,
      bulletTensorVec_one, mul_one] at hσ
    rw [Fintype.sum_eq_single σ (fun ρ hρ ↦ absurd (Subsingleton.elim ρ σ) hρ)] at hσ
    simpa [Matrix.one_apply] using hσ
  · exact absurd (Subsingleton.elim σ τ) hστ

private lemma spectralGap_leftTransferMatrix_dim_one {p : DUParams 1} (z : ℕ) :
    (∀ (μ : ℂ) (v : (Fin z → FoldedSite 1) → ℂ), v ≠ 0 →
      leftTransferMatrix (leftDUGate p) z *ᵥ v = μ • v → (1 : ℝ) ≤ ‖μ‖ →
      μ = (1 : ℂ) ∧ (∃ c : ℂ, c ≠ 0 ∧ v = c • bulletTensorVec 1 z) ∧
        bulletProj 1 z *ᵥ v = v) ∧
    (∀ (μ : ℂ) (Ψ : (Fin z → FoldedSite 1) → ℂ), Ψ ≠ 0 →
      Ψ ᵥ* leftTransferMatrix (leftDUGate p) z = μ • Ψ → (1 : ℝ) ≤ ‖μ‖ →
      μ = (1 : ℂ) ∧ (∃ c : ℂ, c ≠ 0 ∧ Ψ = c • bulletTensorVec 1 z) ∧
        Ψ ᵥ* bulletProj 1 z = Ψ) ∧
    (∃ lam₂ ∈ Set.Ico (0 : ℝ) 1, ∃ C > 0, ∀ x : ℕ,
      ‖(leftTransferMatrix (leftDUGate p) z) ^ x - (1 : ℂ) ^ x • bulletProj 1 z‖ ≤
        C * lam₂ ^ x) ∧
    Tendsto (fun x : ℕ ↦ (((1 : ℂ)⁻¹ • leftTransferMatrix (leftDUGate p) z) ^ x))
      atTop (𝓝 (bulletProj 1 z)) := by
  have hT : leftTransferMatrix (leftDUGate p) z = 1 :=
    leftTransferMatrix_one_eq_one (isDualUnitary_leftDUGate p).mem_unitaryGroup z
  have hP : bulletProj 1 z = 1 := bulletProj_one z
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ v hv hMv _
    rw [hT, Matrix.one_mulVec] at hMv
    obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.mp hv
    have hμ : μ = 1 := mul_right_cancel₀ hσ₀
      (by simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hMv σ₀).symm)
    refine ⟨hμ, ⟨v σ₀, hσ₀, funext fun σ ↦ ?_⟩, by rw [hP, Matrix.one_mulVec]⟩
    rw [Pi.smul_apply, smul_eq_mul, bulletTensorVec_one, mul_one, Subsingleton.elim σ σ₀]
  · intro μ Ψ hΨ hΨM _
    rw [hT, Matrix.vecMul_one] at hΨM
    obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.mp hΨ
    have hμ : μ = 1 := mul_right_cancel₀ hσ₀
      (by simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hΨM σ₀).symm)
    refine ⟨hμ, ⟨Ψ σ₀, hσ₀, funext fun σ ↦ ?_⟩, by rw [hP, Matrix.vecMul_one]⟩
    rw [Pi.smul_apply, smul_eq_mul, bulletTensorVec_one, mul_one, Subsingleton.elim σ σ₀]
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, 1, zero_lt_one, fun x ↦ ?_⟩
    rw [hT, hP, one_pow, one_pow, one_smul, sub_self, norm_zero]
    positivity
  · rw [hT, hP, inv_one, one_smul]
    simp_rw [one_pow]
    exact tendsto_const_nhds

/-! ### 2. Theorem 1: Generic Transfer-Matrix Spectrum for $\mathcal{S}_{\leftarrow}$ and
$\mathcal{S}_{\rightarrow}$ -/

private lemma list_ofFn_freeGroup_of_inj {ι : Type*} {z : ℕ} {f g : Fin z → ι}
    (h : (List.ofFn fun a : Fin z ↦ FreeGroup.of (f a)).prod =
      (List.ofFn fun a : Fin z ↦ FreeGroup.of (g a)).prod) : f = g := by
  classical
  have hmk : ∀ (n : ℕ) (k : Fin n → ι),
      (List.ofFn fun a : Fin n ↦ FreeGroup.of (k a)).prod =
        FreeGroup.mk (List.ofFn fun a : Fin n ↦ (k a, true)) := fun n ↦ by
    induction n with
    | zero => intro _; simp [FreeGroup.one_eq_mk]
    | succ n ih =>
      intro k
      rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ k i.succ), FreeGroup.of, List.ofFn_succ,
        ← List.singleton_append, FreeGroup.mul_mk]
      rfl
  have hred : ∀ (n : ℕ) (k : Fin n → ι),
      FreeGroup.reduce (List.ofFn fun a : Fin n ↦ (k a, true)) =
        List.ofFn fun a : Fin n ↦ (k a, true) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro k
      rw [List.ofFn_succ, FreeGroup.reduce.cons, ih (fun i ↦ k i.succ)]
      cases n with
      | zero => simp
      | succ n => simp [List.ofFn_succ]
  have hw := congr_arg FreeGroup.toWord h
  rw [hmk z f, hmk z g, FreeGroup.toWord_mk, FreeGroup.toWord_mk, hred z f, hred z g] at hw
  have hmap : List.map (fun x ↦ (x, true)) (List.ofFn f) =
      List.map (fun x ↦ (x, true)) (List.ofFn g) := by
    rw [List.map_ofFn, List.map_ofFn]; exact hw
  exact List.ofFn_inj.mp (List.map_injective_iff.mpr (fun _ _ hab ↦ (Prod.mk.inj hab).1) hmap)

private lemma freeGroup_lift_wordProd_eq {d : ℕ}
    (u : Fin d → Matrix.unitaryGroup (Fin d) ℂ) :
    ∀ (n : ℕ) (f : Fin n → Fin d),
      ((FreeGroup.lift u (List.ofFn fun a : Fin n ↦ FreeGroup.of (f a)).prod :
        Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      (List.ofFn fun a : Fin n ↦ (u (f a) : Matrix (Fin d) (Fin d) ℂ)).prod
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, map_mul, Submonoid.coe_mul, List.ofFn_succ,
      List.prod_cons, freeGroup_lift_wordProd_eq u n (fun i ↦ f i.succ)]
    simp

private lemma freeGroup_lift_wordProd_mul_inv {d : ℕ}
    (u : Fin d → Matrix.unitaryGroup (Fin d) ℂ) {z : ℕ} (σ : Fin z → FoldedSite d) :
    let w₁ := (List.ofFn fun a : Fin z ↦ FreeGroup.of (σ a).1).prod
    let w₂ := (List.ofFn fun a : Fin z ↦ FreeGroup.of (σ a).2).prod
    ((FreeGroup.lift u (w₁ * w₂⁻¹) : Matrix.unitaryGroup (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ) =
      (List.ofFn fun a : Fin z ↦ (u (σ a).1 : Matrix (Fin d) (Fin d) ℂ)).prod *
        ((List.ofFn fun a : Fin z ↦ (u (σ a).2 : Matrix (Fin d) (Fin d) ℂ)).prod)ᴴ := by
  intro w₁ w₂
  rw [map_mul, map_inv, Submonoid.coe_mul, freeGroup_lift_wordProd_eq u z (fun a ↦ (σ a).1),
    Matrix.UnitaryGroup.inv_val, freeGroup_lift_wordProd_eq u z (fun a ↦ (σ a).2)]
  rfl

/-- **Theorem 1, Left Family $\mathcal{S}_{\leftarrow}$**: for every
dimension `1 ≤ d`, `genericDUMeasure d`-almost every gate `leftDUGate p` simultaneously for all
transfer widths `z : ℕ` has `d` as its unique peripheral eigenvalue of `leftTransferMatrix` with
one-dimensional right and left eigenspaces spanned by `bulletTensorVec d z`, and satisfies the
exponential relaxation `(T_z)^x = d^x P_{\circ,z} + O(\lambda_2^x)` with `0 ≤ \lambda_2 < d` and
`(d⁻¹ • T_z)^x → P_{\circ,z}`. -/
theorem theorem1_generic_leftTransferMatrix {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ p : DUParams d ∂genericDUMeasure d, ∀ z : ℕ,
      (∀ (μ : ℂ) (v : (Fin z → FoldedSite d) → ℂ), v ≠ 0 →
        leftTransferMatrix (leftDUGate p) z *ᵥ v = μ • v → (d : ℝ) ≤ ‖μ‖ →
        μ = (d : ℂ) ∧ (∃ c : ℂ, c ≠ 0 ∧ v = c • bulletTensorVec d z) ∧
          bulletProj d z *ᵥ v = v) ∧
      (∀ (μ : ℂ) (Ψ : (Fin z → FoldedSite d) → ℂ), Ψ ≠ 0 →
        Ψ ᵥ* leftTransferMatrix (leftDUGate p) z = μ • Ψ → (d : ℝ) ≤ ‖μ‖ →
        μ = (d : ℂ) ∧ (∃ c : ℂ, c ≠ 0 ∧ Ψ = c • bulletTensorVec d z) ∧
          Ψ ᵥ* bulletProj d z = Ψ) ∧
      (∃ lam₂ ∈ Set.Ico (0 : ℝ) (d : ℝ), ∃ C > 0, ∀ x : ℕ,
        ‖(leftTransferMatrix (leftDUGate p) z) ^ x - (d : ℂ) ^ x • bulletProj d z‖ ≤
          C * lam₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦ (((d : ℂ)⁻¹ • leftTransferMatrix (leftDUGate p) z) ^ x))
        atTop (𝓝 (bulletProj d z)) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · exact Filter.Eventually.of_forall fun _ z ↦ by
      simpa using spectralGap_leftTransferMatrix_dim_one z
  · have hv_ae : ∀ᵐ p : DUParams d ∂genericDUMeasure d,
        ∀ i j : Fin d, (p.1 : Matrix (Fin d) (Fin d) ℂ) i j ≠ 0 := by
      rw [genericDUMeasure_def]
      exact MeasureTheory.Measure.quasiMeasurePreserving_fst.ae
        (Matrix.UnitaryGroup.ae_forall_entry_ne_zero d)
    have hu_ae : ∀ᵐ p : DUParams d ∂genericDUMeasure d,
        ∀ w : FreeGroup (Fin d), w ≠ 1 → ¬∃ c : ℂ,
          ((FreeGroup.lift p.2 w : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) = c • 1 := by
      rw [genericDUMeasure_def]
      exact MeasureTheory.Measure.quasiMeasurePreserving_snd.ae
        (Matrix.UnitaryGroup.ae_forall_lift_ne_smul_one hd2 (Fin d))
    filter_upwards [hv_ae, hu_ae] with p hpv hpu z
    have hfree : ∀ σ : Fin z → FoldedSite d, (∃ a : Fin z, (σ a).1 ≠ (σ a).2) →
        ¬∃ c : ℂ,
          (List.ofFn fun a : Fin z ↦ (p.2 (σ a).1 : Matrix (Fin d) (Fin d) ℂ)).prod *
            ((List.ofFn fun a : Fin z ↦ (p.2 (σ a).2 : Matrix (Fin d) (Fin d) ℂ)).prod)ᴴ =
              c • 1 := by
      intro σ ⟨a₀, ha₀⟩ ⟨c, hc⟩
      let w₁ := (List.ofFn fun a : Fin z ↦ FreeGroup.of (σ a).1).prod
      let w₂ := (List.ofFn fun a : Fin z ↦ FreeGroup.of (σ a).2).prod
      have hw_ne : w₁ * w₂⁻¹ ≠ 1 := fun heq ↦
        ha₀ (congr_fun (list_ofFn_freeGroup_of_inj (mul_inv_eq_one.mp heq)) a₀)
      have hsc : ((FreeGroup.lift p.2 (w₁ * w₂⁻¹) : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) = c • 1 := by
        rw [freeGroup_lift_wordProd_mul_inv p.2 σ]; exact hc
      exact hpu (w₁ * w₂⁻¹) hw_ne ⟨c, hsc⟩
    have hrem : ‖remLeftTransferMatrix p.2 z‖ < (d : ℝ) :=
      norm_remLeftTransferMatrix_lt hd hfree
    obtain ⟨hright, hleft, ⟨lam₂, hlam₂_nn, hlam₂_lt, C, hC_pos, hbound⟩, htend⟩ :=
      spectralGap_leftTransferMatrix_of_rem_lt_of_entry_ne_zero hd hrem hpv
    refine ⟨fun μ v hv hMv hμ ↦ ?_, fun μ Ψ hΨ hΨM hμ ↦ ?_, ?_, ?_⟩
    · obtain ⟨rfl, c, hc_ne, hc⟩ := hright μ v hv hMv hμ
      exact ⟨rfl, ⟨c, hc_ne, hc⟩, (bulletProj_mulVec_eq_self_iff hd z v).mpr ⟨c, hc⟩⟩
    · obtain ⟨rfl, c, hc_ne, hc⟩ := hleft μ Ψ hΨ hΨM hμ
      exact ⟨rfl, ⟨c, hc_ne, hc⟩, (vecMul_bulletProj_eq_self_iff hd z Ψ).mpr ⟨c, hc⟩⟩
    · exact ⟨lam₂, ⟨hlam₂_nn, hlam₂_lt⟩, C, hC_pos, fun x ↦ by
        simpa [bulletProj_def] using hbound x⟩
    · simpa [bulletProj_def] using htend

/-- **Theorem 1, Right Family $\mathcal{S}_{\rightarrow}$**: for every
dimension `1 ≤ d`, `genericDUMeasure d`-almost every gate `rightDUGate p` simultaneously for all
transfer widths `z : ℕ` has `d` as its unique peripheral eigenvalue of `rightTransferMatrix` with
one-dimensional right and left eigenspaces spanned by `bulletTensorVec d z`, and satisfies the
exponential relaxation `(T_z)^x = d^x P_{\circ,z} + O(\lambda_2^x)` with `0 ≤ \lambda_2 < d` and
`(d⁻¹ • T_z)^x → P_{\circ,z}`. -/
theorem theorem1_generic_rightTransferMatrix {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ p : DUParams d ∂genericDUMeasure d, ∀ z : ℕ,
      (∀ (μ : ℂ) (v : (Fin z → FoldedSite d) → ℂ), v ≠ 0 →
        rightTransferMatrix (rightDUGate p) z *ᵥ v = μ • v → (d : ℝ) ≤ ‖μ‖ →
        μ = (d : ℂ) ∧ (∃ c : ℂ, c ≠ 0 ∧ v = c • bulletTensorVec d z) ∧
          bulletProj d z *ᵥ v = v) ∧
      (∀ (μ : ℂ) (Ψ : (Fin z → FoldedSite d) → ℂ), Ψ ≠ 0 →
        Ψ ᵥ* rightTransferMatrix (rightDUGate p) z = μ • Ψ → (d : ℝ) ≤ ‖μ‖ →
        μ = (d : ℂ) ∧ (∃ c : ℂ, c ≠ 0 ∧ Ψ = c • bulletTensorVec d z) ∧
          Ψ ᵥ* bulletProj d z = Ψ) ∧
      (∃ lam₂ ∈ Set.Ico (0 : ℝ) (d : ℝ), ∃ C > 0, ∀ x : ℕ,
        ‖(rightTransferMatrix (rightDUGate p) z) ^ x - (d : ℂ) ^ x • bulletProj d z‖ ≤
          C * lam₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦ (((d : ℂ)⁻¹ • rightTransferMatrix (rightDUGate p) z) ^ x))
        atTop (𝓝 (bulletProj d z)) := by
  filter_upwards [theorem1_generic_leftTransferMatrix hd] with p hp z
  simpa only [rightTransferMatrix_rightDUGate] using hp z

/-! ### 3. Operator Vectorization and Infinite-Temperature Dynamical Correlations -/

/-- Vectorization of a `z`-site local operator `A` into the `z`-fold folded space
`Fin z → FoldedSite d`. -/
def opToFolded {d z : ℕ} (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    (Fin z → FoldedSite d) → ℂ :=
  fun σ ↦ A (fun a ↦ (σ a).1) (fun a ↦ (σ a).2)

theorem opToFolded_def {d z : ℕ} (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    opToFolded A = fun σ ↦ A (fun a ↦ (σ a).1) (fun a ↦ (σ a).2) := by rfl

@[simp] theorem opToFolded_apply {d z : ℕ} (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ)
    (σ : Fin z → FoldedSite d) :
    opToFolded A σ = A (fun a ↦ (σ a).1) (fun a ↦ (σ a).2) := by rfl

/-- Vectorization of the identity operator recovers `bulletTensorVec d z`. -/
@[simp] theorem opToFolded_one (d z : ℕ) :
    opToFolded (1 : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) = bulletTensorVec d z := by
  ext σ
  simp only [opToFolded_apply, Matrix.one_apply, bulletTensorVec_apply, bulletVec_apply]
  by_cases h : (fun a : Fin z ↦ (σ a).1) = (fun a : Fin z ↦ (σ a).2)
  · have h' : ∀ a : Fin z, (σ a).1 = (σ a).2 := congr_fun h
    simp only [h, ↓reduceIte]
    exact (Finset.prod_eq_one fun a _ ↦ by simp [h' a]).symm
  · have h' : ∃ a : Fin z, (σ a).1 ≠ (σ a).2 := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨a₀, ha₀⟩ := h'
    simp only [h, ↓reduceIte]
    exact (Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])).symm

/-- Contracting `|∘⟩^{⊗ z}` against `opToFolded A` recovers `A.trace`. -/
@[simp] theorem dotProduct_bulletTensorVec_opToFolded {d z : ℕ}
    (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    bulletTensorVec d z ⬝ᵥ opToFolded A = A.trace := by
  let e : (Fin z → FoldedSite d) ≃ ((Fin z → Fin d) × (Fin z → Fin d)) :=
    Equiv.arrowProdEquivProdArrow (Fin z) (fun _ ↦ Fin d) (fun _ ↦ Fin d)
  change ∑ σ : Fin z → FoldedSite d, bulletTensorVec d z σ * opToFolded A σ = A.trace
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hdiag : ∀ i j : Fin z → Fin d,
      bulletTensorVec d z (e.symm (i, j)) * opToFolded A (e.symm (i, j)) =
        if i = j then A i j else 0 := fun i j ↦ by
    have he : ∀ a : Fin z, e.symm (i, j) a = (i a, j a) := fun _ ↦ rfl
    by_cases hij : i = j
    · subst hij
      have hbul : bulletTensorVec d z (e.symm (i, i)) = 1 := by
        rw [bulletTensorVec_apply]
        exact Finset.prod_eq_one fun a _ ↦ by simp [he, bulletVec_apply]
      simp only [hbul, one_mul, ↓reduceIte, opToFolded_apply, he]
    · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hij
      have hbul : bulletTensorVec d z (e.symm (i, j)) = 0 := by
        rw [bulletTensorVec_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [he, bulletVec_apply, ha₀])
      simp only [hbul, zero_mul, hij, ↓reduceIte]
  simp_rw [hdiag]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Contracting `star (bulletTensorVec d z)` against `opToFolded A` recovers `A.trace`. -/
theorem star_bulletTensorVec_dotProduct_opToFolded {d z : ℕ}
    (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    star (bulletTensorVec d z) ⬝ᵥ opToFolded A = A.trace := by
  rw [star_bulletTensorVec, dotProduct_bulletTensorVec_opToFolded]

/-- Contracting `star (opToFolded A)` against `|∘⟩^{⊗ z}` recovers `star A.trace`. -/
@[simp] theorem dotProduct_opToFolded_bulletTensorVec {d z : ℕ}
    (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    star (opToFolded A) ⬝ᵥ bulletTensorVec d z = star A.trace := by
  have hst := congr_arg star (dotProduct_bulletTensorVec_opToFolded A)
  have hlhs : star (opToFolded A) ⬝ᵥ bulletTensorVec d z =
      star (bulletTensorVec d z ⬝ᵥ opToFolded A) := by
    conv_lhs => rw [← star_bulletTensorVec]
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', mul_comm]
  rw [hlhs, hst]

/-- The Hilbert–Schmidt inner product of vectorized operators `A` and `B` equals
`(Aᴴ * B).trace`. -/
@[simp] theorem dotProduct_opToFolded {d z : ℕ}
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    star (opToFolded A) ⬝ᵥ opToFolded B = (Aᴴ * B).trace := by
  let e : (Fin z → FoldedSite d) ≃ ((Fin z → Fin d) × (Fin z → Fin d)) :=
    Equiv.arrowProdEquivProdArrow (Fin z) (fun _ ↦ Fin d) (fun _ ↦ Fin d)
  change ∑ σ : Fin z → FoldedSite d, star (opToFolded A σ) * opToFolded B σ = (Aᴴ * B).trace
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, e]

/-- Projecting `opToFolded A` onto `bulletProj d z` yields
`((d : ℂ) ^ z)⁻¹ * A.trace • |∘⟩^{⊗ z}`. -/
theorem bulletProj_mulVec_opToFolded {d z : ℕ}
    (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    bulletProj d z *ᵥ opToFolded A =
      ((((d : ℂ) ^ z)⁻¹) * A.trace) • bulletTensorVec d z := by
  rw [bulletProj_mulVec, star_bulletTensorVec_dotProduct_opToFolded]

/-- Any traceless finite-support operator `A` is annihilated by `bulletProj d z`. -/
theorem bulletProj_mulVec_opToFolded_eq_zero {d z : ℕ}
    {A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ} (hA : A.trace = 0) :
    bulletProj d z *ᵥ opToFolded A = 0 := by
  rw [bulletProj_mulVec_opToFolded, hA, mul_zero, zero_smul]

/-- Projector overlap between two vectorized finite-support operators `A` and `B`. -/
theorem dotProduct_opToFolded_bulletProj_mulVec {d z : ℕ}
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    star (opToFolded A) ⬝ᵥ (bulletProj d z *ᵥ opToFolded B) =
      (((d : ℂ) ^ z)⁻¹) * star A.trace * B.trace := by
  rw [bulletProj_mulVec_opToFolded, dotProduct_smul, dotProduct_opToFolded_bulletTensorVec,
    smul_eq_mul]
  ring

/-- If either `A` or `B` is traceless, their `bulletProj d z` overlap vanishes. -/
theorem dotProduct_opToFolded_bulletProj_mulVec_eq_zero {d z : ℕ}
    {A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ} (hAB : A.trace = 0 ∨ B.trace = 0) :
    star (opToFolded A) ⬝ᵥ (bulletProj d z *ᵥ opToFolded B) = 0 := by
  rw [dotProduct_opToFolded_bulletProj_mulVec]
  rcases hAB with hA | hB
  · simp [hA]
  · simp [hB]

/-- Left-moving infinite-temperature dynamical correlation function
$d^{-z} \langle A | (d^{-1} T^{\mathrm{L}}_z)^x | B \rangle$ of two `z`-site operators `A`, `B`
at time `x`. -/
noncomputable def leftDynamicalCorr {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ)
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) (x : ℕ) : ℂ :=
  ((d : ℂ) ^ z)⁻¹ *
    (star (opToFolded A) ⬝ᵥ ((((d : ℂ)⁻¹ • leftTransferMatrix U z) ^ x) *ᵥ opToFolded B))

theorem leftDynamicalCorr_def {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ)
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) (x : ℕ) :
    leftDynamicalCorr U z A B x = ((d : ℂ) ^ z)⁻¹ *
      (star (opToFolded A) ⬝ᵥ ((((d : ℂ)⁻¹ • leftTransferMatrix U z) ^ x) *ᵥ opToFolded B)) := by
  rfl

/-- At `x = 0`, `leftDynamicalCorr U z A B 0` equals the infinite-temperature inner product
$d^{-z} \mathrm{tr}(A^\dagger B)$. -/
@[simp] theorem leftDynamicalCorr_zero {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ)
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    leftDynamicalCorr U z A B 0 = ((d : ℂ) ^ z)⁻¹ * (Aᴴ * B).trace := by
  simp [leftDynamicalCorr_def]

/-- Right-moving infinite-temperature dynamical correlation function
$d^{-z} \langle A | (d^{-1} T^{\mathrm{R}}_z)^x | B \rangle$ of two `z`-site operators `A`, `B`
at time `x`. -/
noncomputable def rightDynamicalCorr {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ)
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) (x : ℕ) : ℂ :=
  ((d : ℂ) ^ z)⁻¹ *
    (star (opToFolded A) ⬝ᵥ ((((d : ℂ)⁻¹ • rightTransferMatrix U z) ^ x) *ᵥ opToFolded B))

theorem rightDynamicalCorr_def {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ)
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) (x : ℕ) :
    rightDynamicalCorr U z A B x = ((d : ℂ) ^ z)⁻¹ *
      (star (opToFolded A) ⬝ᵥ ((((d : ℂ)⁻¹ • rightTransferMatrix U z) ^ x) *ᵥ opToFolded B)) := by
  rfl

/-- At `x = 0`, `rightDynamicalCorr U z A B 0` equals the infinite-temperature inner product
$d^{-z} \mathrm{tr}(A^\dagger B)$. -/
@[simp] theorem rightDynamicalCorr_zero {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ)
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    rightDynamicalCorr U z A B 0 = ((d : ℂ) ^ z)⁻¹ * (Aᴴ * B).trace := by
  simp [rightDynamicalCorr_def]

/-- Right-moving dynamical correlations for `rightDUGate p` coincide with left-moving dynamical
correlations for `leftDUGate p`. -/
@[simp] theorem rightDynamicalCorr_rightDUGate {d : ℕ} (p : DUParams d) (z : ℕ)
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) (x : ℕ) :
    rightDynamicalCorr (rightDUGate p) z A B x = leftDynamicalCorr (leftDUGate p) z A B x := by
  simp only [rightDynamicalCorr_def, leftDynamicalCorr_def, rightTransferMatrix_rightDUGate]

private lemma norm_star_dotProduct_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℂ) (u v : ι → ℂ) :
    ‖star u ⬝ᵥ (E *ᵥ v)‖ ≤ ‖WithLp.toLp 2 u‖ * ‖E‖ * ‖WithLp.toLp 2 v‖ := by
  let xu : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  let xv : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hinner : inner ℂ xu (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) E xv) =
      star u ⬝ᵥ (E *ᵥ v) := by
    simp [PiLp.inner_apply, dotProduct, xu, xv, mul_comm]
  rw [← hinner]
  calc ‖inner ℂ xu (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) E xv)‖
      ≤ ‖xu‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) E xv‖ := norm_inner_le_norm _ _
    _ ≤ ‖xu‖ * (‖E‖ * ‖xv‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg xu)
        rw [Matrix.cstar_norm_def]
        exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) E).le_opNorm xv
    _ = ‖xu‖ * ‖E‖ * ‖xv‖ := by ring

private lemma dynamicalCorr_tendsto_zero_of_gap {d z : ℕ} (hd : 1 ≤ d)
    (M : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ)
    (hgap : ∃ lam₂ ∈ Set.Ico (0 : ℝ) (d : ℝ), ∃ C > 0, ∀ x : ℕ,
      ‖M ^ x - (d : ℂ) ^ x • bulletProj d z‖ ≤ C * lam₂ ^ x)
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) (hAB : A.trace = 0 ∨ B.trace = 0) :
    Tendsto (fun x : ℕ ↦ ((d : ℂ) ^ z)⁻¹ *
      (star (opToFolded A) ⬝ᵥ ((((d : ℂ)⁻¹ • M) ^ x) *ᵥ opToFolded B))) atTop (𝓝 0) ∧
      ∃ r ∈ Set.Ico (0 : ℝ) 1, ∃ C > 0, ∀ x : ℕ,
        ‖((d : ℂ) ^ z)⁻¹ *
          (star (opToFolded A) ⬝ᵥ ((((d : ℂ)⁻¹ • M) ^ x) *ᵥ opToFolded B))‖ ≤ C * r ^ x := by
  obtain ⟨lam₂, ⟨hlam₂_nn, hlam₂_lt⟩, C₀, hC₀_pos, hbound⟩ := hgap
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set r : ℝ := lam₂ / (d : ℝ)
  have hr_nn : 0 ≤ r := div_nonneg hlam₂_nn hd_pos.le
  have hr_lt : r < 1 := (div_lt_one hd_pos).mpr hlam₂_lt
  set xu : EuclideanSpace ℂ (Fin z → FoldedSite d) := WithLp.toLp 2 (opToFolded A)
  set xv : EuclideanSpace ℂ (Fin z → FoldedSite d) := WithLp.toLp 2 (opToFolded B)
  set K : ℝ := ((d : ℝ)⁻¹ ^ z * ‖xu‖ * ‖xv‖ + 1) * C₀
  have hK_pos : 0 < K := by positivity
  have hexp : ∀ x : ℕ, ‖((d : ℂ) ^ z)⁻¹ *
      (star (opToFolded A) ⬝ᵥ ((((d : ℂ)⁻¹ • M) ^ x) *ᵥ opToFolded B))‖ ≤ K * r ^ x := by
    intro x
    set E := ((d : ℂ)⁻¹ • M) ^ x - bulletProj d z
    have hsub : star (opToFolded A) ⬝ᵥ ((((d : ℂ)⁻¹ • M) ^ x) *ᵥ opToFolded B) =
        star (opToFolded A) ⬝ᵥ (E *ᵥ opToFolded B) := by
      have h0 := dotProduct_opToFolded_bulletProj_mulVec_eq_zero hAB
      rw [Matrix.sub_mulVec, dotProduct_sub, h0, sub_zero]
    have hE_eq : E = ((d : ℂ)⁻¹ ^ x) • (M ^ x - (d : ℂ) ^ x • bulletProj d z) := by
      simp only [E, smul_pow, smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ hd_ne, one_pow,
        one_smul]
    have hE_norm : ‖E‖ ≤ C₀ * r ^ x := by
      rw [hE_eq, norm_smul, norm_pow, norm_inv, Complex.norm_natCast]
      calc (d : ℝ)⁻¹ ^ x * ‖M ^ x - (d : ℂ) ^ x • bulletProj d z‖
          ≤ (d : ℝ)⁻¹ ^ x * (C₀ * lam₂ ^ x) :=
            mul_le_mul_of_nonneg_left (hbound x) (pow_nonneg (inv_nonneg.mpr hd_pos.le) x)
        _ = C₀ * r ^ x := by
            rw [show r = lam₂ * (d : ℝ)⁻¹ from div_eq_mul_inv lam₂ (d : ℝ), mul_pow]; ring
    have hpre : ‖((d : ℂ) ^ z)⁻¹ * (star (opToFolded A) ⬝ᵥ (E *ᵥ opToFolded B))‖ ≤
        ((d : ℝ)⁻¹ ^ z * ‖xu‖ * ‖xv‖) * (C₀ * r ^ x) := by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← inv_pow]
      have hdot := norm_star_dotProduct_mulVec_le E (opToFolded A) (opToFolded B)
      calc (d : ℝ)⁻¹ ^ z * ‖star (opToFolded A) ⬝ᵥ (E *ᵥ opToFolded B)‖
          ≤ (d : ℝ)⁻¹ ^ z * (‖xu‖ * ‖E‖ * ‖xv‖) :=
            mul_le_mul_of_nonneg_left hdot (pow_nonneg (inv_nonneg.mpr hd_pos.le) z)
        _ = (d : ℝ)⁻¹ ^ z * ‖xu‖ * ‖xv‖ * ‖E‖ := by ring
        _ ≤ (d : ℝ)⁻¹ ^ z * ‖xu‖ * ‖xv‖ * (C₀ * r ^ x) :=
            mul_le_mul_of_nonneg_left hE_norm (by positivity)
    rw [hsub]
    calc ‖((d : ℂ) ^ z)⁻¹ * (star (opToFolded A) ⬝ᵥ (E *ᵥ opToFolded B))‖
        ≤ ((d : ℝ)⁻¹ ^ z * ‖xu‖ * ‖xv‖) * (C₀ * r ^ x) := hpre
      _ ≤ ((d : ℝ)⁻¹ ^ z * ‖xu‖ * ‖xv‖ + 1) * (C₀ * r ^ x) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = K * r ^ x := by simp only [K]; ring
  have htend_rhs : Tendsto (fun x : ℕ ↦ K * r ^ x) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul K
  have htend : Tendsto (fun x : ℕ ↦ ((d : ℂ) ^ z)⁻¹ *
      (star (opToFolded A) ⬝ᵥ ((((d : ℂ)⁻¹ • M) ^ x) *ᵥ opToFolded B))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hexp htend_rhs)
  exact ⟨htend, r, ⟨hr_nn, hr_lt⟩, K, hK_pos, hexp⟩

/-- **Dynamical correlation decay for $\mathcal{S}_{\leftarrow}$**: for every dimension `1 ≤ d`,
`genericDUMeasure d`-almost every gate `leftDUGate p` has all infinite-temperature dynamical
correlations of finite-support operators `A, B` (with `A.trace = 0 ∨ B.trace = 0`) converging
exponentially to `0` as `x → ∞`. -/
theorem ae_leftDynamicalCorr_tendsto_zero {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ p : DUParams d ∂genericDUMeasure d,
      ∀ (z : ℕ) (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ),
        A.trace = 0 ∨ B.trace = 0 →
        Tendsto (leftDynamicalCorr (leftDUGate p) z A B) atTop (𝓝 0) ∧
          ∃ r ∈ Set.Ico (0 : ℝ) 1, ∃ C > 0, ∀ x : ℕ,
            ‖leftDynamicalCorr (leftDUGate p) z A B x‖ ≤ C * r ^ x := by
  filter_upwards [theorem1_generic_leftTransferMatrix hd] with p hp z A B hAB
  exact dynamicalCorr_tendsto_zero_of_gap hd (leftTransferMatrix (leftDUGate p) z) (hp z).2.2.1
    A B hAB

/-- **Dynamical correlation decay for $\mathcal{S}_{\rightarrow}$**: for every dimension `1 ≤ d`,
`genericDUMeasure d`-almost every gate `rightDUGate p` has all infinite-temperature dynamical
correlations of finite-support operators `A, B` (with `A.trace = 0 ∨ B.trace = 0`) converging
exponentially to `0` as `x → ∞`. -/
theorem ae_rightDynamicalCorr_tendsto_zero {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ p : DUParams d ∂genericDUMeasure d,
      ∀ (z : ℕ) (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ),
        A.trace = 0 ∨ B.trace = 0 →
        Tendsto (rightDynamicalCorr (rightDUGate p) z A B) atTop (𝓝 0) ∧
          ∃ r ∈ Set.Ico (0 : ℝ) 1, ∃ C > 0, ∀ x : ℕ,
            ‖rightDynamicalCorr (rightDUGate p) z A B x‖ ≤ C * r ^ x := by
  filter_upwards [ae_leftDynamicalCorr_tendsto_zero hd] with p hp z A B hAB
  have heq : rightDynamicalCorr (rightDUGate p) z A B = leftDynamicalCorr (leftDUGate p) z A B :=
    funext fun x ↦ rightDynamicalCorr_rightDUGate p z A B x
  rw [heq]; exact hp z A B hAB

/-- **Almost-sure qubit ($d = 2$) ergodic mixing**: for `genericDUMeasure 2`-almost every
parameter `p : DUParams 2`, both left-moving and right-moving infinite-temperature dynamical
correlations of every pair of finite-support operators `A, B` with `A.trace = 0 ∨ B.trace = 0`
converge exponentially to `0` as `x → ∞`. -/
theorem ae_qubit_ergodic_mixing :
    ∀ᵐ p : DUParams 2 ∂genericDUMeasure 2,
      ∀ (z : ℕ) (A B : Matrix (Fin z → Fin 2) (Fin z → Fin 2) ℂ),
        A.trace = 0 ∨ B.trace = 0 →
        (Tendsto (leftDynamicalCorr (leftDUGate p) z A B) atTop (𝓝 0) ∧
          ∃ r₁ ∈ Set.Ico (0 : ℝ) 1, ∃ C₁ > 0, ∀ x : ℕ,
            ‖leftDynamicalCorr (leftDUGate p) z A B x‖ ≤ C₁ * r₁ ^ x) ∧
        (Tendsto (rightDynamicalCorr (leftDUGate p) z A B) atTop (𝓝 0) ∧
          ∃ r₂ ∈ Set.Ico (0 : ℝ) 1, ∃ C₂ > 0, ∀ x : ℕ,
            ‖rightDynamicalCorr (leftDUGate p) z A B x‖ ≤ C₂ * r₂ ^ x) := by
  filter_upwards [ae_leftDynamicalCorr_tendsto_zero (by decide : 1 ≤ 2),
    ae_spectralGap_rightTransferMatrix_qubit] with p hpL hpR z A B hAB
  exact ⟨hpL z A B hAB, dynamicalCorr_tendsto_zero_of_gap (by decide : 1 ≤ 2)
    (rightTransferMatrix (leftDUGate p) z) (hpR z).2.2.1 A B hAB⟩

end Papers.arxiv_2408_16750
