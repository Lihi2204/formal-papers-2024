module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08642.HilbertProjection

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Operator Factorizations of `P_τ`, `P_τ⁻¹`, and `T_τ`

Formalizes the spectral operator factorizations (Section 4, Part A) of Maksym Luz and Mikhail
Moklyachuk, *Prediction problem for continuous time stochastic processes with periodically
correlated increments observed with noise*, `arXiv:2401.08642v1`
(`main.tex`, L999–1077), on the shared sequence Hilbert space
`HVec ι` and bounded operator algebra `HOp ι` under standard Lean axioms.

## Main declarations

- **Self-adjointness and transpose-conjugate coincidence**: `isSelfAdjoint_inv_of_isSelfAdjoint`,
  `remark_density_adjoint`, `isSelfAdjoint_comp_adjoint` (together with
  `transposeOp_eq_conjOp_of_isSelfAdjoint` from `Defs`).
- **Causal operator Fourier series & canonical factorization inversion**: `causalSeries`,
  `continuous_causalSeries`, `norm_causalSeries_le`, `conjOp_causalSeries`,
  `transposeOp_causalSeries`, `causalSeries_adjoint`, `causalSeries_comp_eq_one`,
  `inv_incWeight_smul_inv_eq_adjoint_comp`.
- **Block-Toeplitz factorizations of `P_τ` and `P_τ⁻¹`**: `psiBlock`, `thetaBlock`,
  `pBlockFactored`, `pInvBlockFactored`, `pBlockFactored_eq_integral_transpose_adjoint_comp`,
  `pBlockFactored_eq_pBlock`, `pInvBlockFactored_left_inv`, `pInvBlockFactored_right_inv`.
- **Factorization of `T_τ` and `P_τ⁻¹ T_τ a^τ`**: `gFourierCoeff`,
  `causalSeries_comp_adjoint_eq`, `zBlock`, `tBlockFactored`,
  `tBlockFactored_eq_integral_transpose_g_comp`, `tBlockFactored_eq_tBlock`, `zAction`,
  `tAction`, `pInvAction`, `thetaBarAction`, `pInvAction_tAction_eq_thetaBarAction_zAction`.

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`):
`\label{fakt1_e_n_c}`, `\label{fakt3_e_n_c}`, `\label{fakt2_e_n_c}` (L1001–1029);
`\label{remark_density_adjoint_e_n_c}` (L1031–1033); `\label{lema_fact_2_e_n_c}` (L1038–1054);
`\label{lema_fact_1_e_n_c}` (L1056–1067); `\label{remark_operator_PTa_e_n_c}` (L1070–1077).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate

/-! ### 1. Self-Adjointness and Transpose-Conjugate Coincidence -/

section Remark41

variable {ι : Type*}

/-- A bounded right inverse of a self-adjoint operator on `HVec ι` is self-adjoint. -/
theorem isSelfAdjoint_inv_of_isSelfAdjoint {A B : HOp ι} (hA : IsSelfAdjoint A)
    (hAB : A ∘L B = 1) : IsSelfAdjoint B := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  calc B.adjoint = B.adjoint ∘L (A ∘L B) := by rw [hAB]; ext1 v; simp
    _ = (A ∘L B).adjoint ∘L B := by
        rw [ContinuousLinearMap.adjoint_comp, IsSelfAdjoint.adjoint_eq hA,
          ContinuousLinearMap.comp_assoc]
    _ = B := by rw [hAB, ContinuousLinearMap.adjoint_one]; ext1 v; simp

/-- A self-adjoint spectral density operator and its inverse are self-adjoint and satisfy
`transposeOp = conjOp`. -/
theorem remark_density_adjoint {f fInv : HOp ι} (hf : IsSelfAdjoint f) (hfInv : f ∘L fInv = 1) :
    IsSelfAdjoint f ∧ transposeOp f = conjOp f ∧
      IsSelfAdjoint fInv ∧ transposeOp fInv = conjOp fInv :=
  let hInv := isSelfAdjoint_inv_of_isSelfAdjoint hf hfInv
  ⟨hf, transposeOp_eq_conjOp_of_isSelfAdjoint hf,
    hInv, transposeOp_eq_conjOp_of_isSelfAdjoint hInv⟩

/-- A Gram-type factor product `A ∘L A.adjoint` is self-adjoint and satisfies
`transposeOp = conjOp`. -/
theorem isSelfAdjoint_comp_adjoint (A : HOp ι) :
    IsSelfAdjoint (A ∘L A.adjoint) ∧
      transposeOp (A ∘L A.adjoint) = conjOp (A ∘L A.adjoint) := by
  have h : IsSelfAdjoint (A ∘L A.adjoint) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  exact ⟨h, transposeOp_eq_conjOp_of_isSelfAdjoint h⟩

end Remark41

/-! ### 2. Private Series and Fourier Orthogonality Helpers -/

section Helpers

private lemma norm_exp_mul_I_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ℝ) (k : ℤ) (u : E) : ‖cexp (I * x * k) • u‖ = ‖u‖ := by
  rw [norm_smul, show I * (x : ℂ) * (k : ℂ) = ((x * k : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul]

private lemma norm_exp_nat_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ℝ) (k : ℕ) (u : E) : ‖cexp (I * x * k) • u‖ = ‖u‖ := by
  simpa using norm_exp_mul_I_smul x (k : ℤ) u

private lemma norm_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ℝ) (k : ℕ) (u : E) : ‖cexp (-I * x * k) • u‖ = ‖u‖ := by
  simpa using norm_exp_mul_I_smul x (-(k : ℤ)) u

private lemma smul_tsum_eq {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {f : α → E} (hf : Summable f) : c • ∑' a, f a = ∑' a, c • f a :=
  (c • ContinuousLinearMap.id ℂ E).map_tsum hf

private lemma tsum_apply_clm {α ι : Type*} {A : α → HOp ι} (hA : Summable A) (x : HVec ι) :
    (∑' a, A a) x = ∑' a, A a x :=
  (ContinuousLinearMap.apply ℂ (HVec ι) x).map_tsum hA

private lemma comp_tsum_clm {α ι : Type*} (A : HOp ι) {f : α → HOp ι} (hf : Summable f) :
    A ∘L (∑' a, f a) = ∑' a, A ∘L f a :=
  (HasSum.mul_left A hf.hasSum).tsum_eq.symm

private lemma tsum_adjoint_clm {α ι : Type*} {f : α → HOp ι} (hf : Summable f) :
    (∑' a, f a).adjoint = ∑' a, (f a).adjoint :=
  (HasSum.map hf.hasSum ContinuousLinearMap.adjoint.toAddMonoidHom
    ContinuousLinearMap.adjoint.continuous).tsum_eq.symm

private lemma norm_op_op_vec_le {ι : Type*} (A B : HOp ι) (v : HVec ι) :
    ‖A (B v)‖ ≤ ‖A‖ * ‖B‖ * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm A (B v)).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm B v) (norm_nonneg _)

private lemma prod_tsum_facts {α β E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : α → β → E} {g : α × β → ℝ} (hg : Summable g) (hfg : ∀ p, ‖f p.1 p.2‖ ≤ g p) :
    Summable (Function.uncurry f) ∧ (∀ a, Summable (f a)) ∧ (∀ b, Summable fun a ↦ f a b) ∧
      Summable fun a ↦ ‖∑' b, f a b‖ := by
  have hfs : Summable (Function.uncurry f) := hg.of_norm_bounded hfg
  have hrg : ∀ a, Summable fun b ↦ g (a, b) := fun a ↦
    hg.comp_injective (i := Prod.mk a) fun _ _ h ↦ (Prod.ext_iff.mp h).2
  refine ⟨hfs, fun a ↦ hfs.comp_injective (i := Prod.mk a) fun _ _ h ↦ (Prod.ext_iff.mp h).2,
    fun b ↦ hfs.comp_injective (i := fun a ↦ (a, b)) fun _ _ h ↦ (Prod.ext_iff.mp h).1,
    ((hg.hasSum.prod_fiberwise fun a ↦ (hrg a).hasSum).summable).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun a ↦ ?_⟩
  have hfn := (hrg a).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun b ↦ hfg (a, b)
  exact (norm_tsum_le_tsum_norm hfn).trans
    (Summable.tsum_le_tsum (fun b ↦ hfg (a, b)) hfn (hrg a))

private lemma tsum_shift_nat {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (f : ℕ → E)
    (m : ℕ) (h0 : ∀ r < m, f r = 0) : ∑' r : ℕ, f r = ∑' s : ℕ, f (s + m) := by
  have hi : Function.Injective (fun s : ℕ ↦ s + m) := fun _ _ h ↦ by dsimp at h; omega
  rw [← hi.tsum_eq]
  intro r hr
  simp only [Function.mem_support, ne_eq] at hr
  have hge : m ≤ r := by by_contra hlt; exact hr (h0 r (lt_of_not_ge hlt))
  exact ⟨r - m, by dsimp; omega⟩

private lemma integral_exp_mul_I_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [CompleteSpace E] (k : ℤ) (u : E) :
    (2 * Real.pi : ℂ)⁻¹ • ∫ x in (-Real.pi)..Real.pi, cexp (I * x * k) • u =
      if k = 0 then u else 0 := by
  rw [intervalIntegral.integral_smul_const, integral_cexp_int_mul]
  split_ifs with hk
  · rw [smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]
  · simp

private lemma integral_tsum_exp_mul_I_smul {α E : Type*} [Countable α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [CompleteSpace E] (k : α → ℤ) (c : α → E) (hc : Summable fun a ↦ ‖c a‖) :
    (2 * Real.pi : ℂ)⁻¹ • ∫ x in (-Real.pi)..Real.pi,
      ∑' a : α, cexp (I * x * k a) • c a =
      ∑' a : α, if k a = 0 then c a else 0 := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle]
  have hnorm : Summable fun a : α ↦ ∫ x in Ioc (-Real.pi) Real.pi,
      ‖cexp (I * x * k a) • c a‖ := by
    rw [show (fun a : α ↦ ∫ x in Ioc (-Real.pi) Real.pi, ‖cexp (I * x * k a) • c a‖) =
      fun a ↦ (2 * Real.pi) * ‖c a‖ from funext fun a ↦ by
        simp_rw [norm_exp_mul_I_smul, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le hle]; ring_nf]
    exact hc.mul_left (2 * Real.pi)
  have hsi : Summable fun a : α ↦ ∫ x in Ioc (-Real.pi) Real.pi, cexp (I * x * k a) • c a :=
    hnorm.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _
  rw [← integral_tsum_of_summable_integral_norm
    (fun _ ↦ Continuous.integrableOn_Ioc (by fun_prop)) hnorm, smul_tsum_eq _ hsi]
  exact tsum_congr fun a ↦ by
    rw [← intervalIntegral.integral_of_le hle]
    exact integral_exp_mul_I_smul (k a) (c a)

end Helpers

/-! ### 3. Causal Operator Series and Block-Toeplitz Factorization of `P_τ` and `P_τ⁻¹` -/

/-- Causal operator Fourier series `∑' k : ℕ, e^{-i x k} • ψ k`. -/
def causalSeries {ι : Type*} (ψ : ℕ → HOp ι) (x : ℝ) : HOp ι :=
  ∑' k : ℕ, cexp (-I * x * k) • ψ k

theorem causalSeries_def {ι : Type*} (ψ : ℕ → HOp ι) (x : ℝ) :
    causalSeries ψ x = ∑' k : ℕ, cexp (-I * x * k) • ψ k := by rfl

section Lemma41

variable {ι : Type*} {ψ θ : ℕ → HOp ι}

/-- Absolute summability of the causal operator series terms `e^{-i x k} • ψ k`. -/
theorem summable_cexp_neg_smul_norm (hψ : Summable fun k ↦ ‖ψ k‖) (x : ℝ) :
    Summable fun k : ℕ ↦ ‖cexp (-I * x * k) • ψ k‖ :=
  hψ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ (norm_exp_neg_smul x k (ψ k)).le

/-- Continuity of `causalSeries ψ` for an `ℓ¹`-summable operator sequence `ψ`. -/
theorem continuous_causalSeries (hψ : Summable fun k ↦ ‖ψ k‖) :
    Continuous (causalSeries ψ) :=
  continuous_tsum (fun _ ↦ by fun_prop) hψ fun k x ↦ (norm_exp_neg_smul x k (ψ k)).le

/-- Uniform operator-norm bound `‖causalSeries ψ x‖ ≤ ∑' k, ‖ψ k‖`. -/
theorem norm_causalSeries_le (hψ : Summable fun k ↦ ‖ψ k‖) (x : ℝ) :
    ‖causalSeries ψ x‖ ≤ ∑' k, ‖ψ k‖ :=
  (norm_tsum_le_tsum_norm (summable_cexp_neg_smul_norm hψ x)).trans_eq
    (tsum_congr fun k ↦ norm_exp_neg_smul x k (ψ k))

/-- Entrywise conjugation of `causalSeries ψ x`. -/
theorem conjOp_causalSeries (hψ : Summable fun k ↦ ‖ψ k‖) (x : ℝ) :
    conjOp (causalSeries ψ x) = ∑' k : ℕ, cexp (I * x * k) • conjOp (ψ k) := by
  rw [causalSeries_def, conjOp_tsum (summable_cexp_neg_smul_norm hψ x).of_norm]
  exact tsum_congr fun _ ↦ by
    rw [conjOp_smul, RCLike.star_def, ← exp_conj]; congr 2; simp [conj_I]

/-- Operator transpose of `causalSeries ψ x`. -/
theorem transposeOp_causalSeries (hψ : Summable fun k ↦ ‖ψ k‖) (x : ℝ) :
    transposeOp (causalSeries ψ x) = ∑' k : ℕ, cexp (-I * x * k) • transposeOp (ψ k) := by
  rw [causalSeries_def, transposeOp_tsum (summable_cexp_neg_smul_norm hψ x).of_norm]
  exact tsum_congr fun _ ↦ transposeOp_smul _ _

/-- Hilbert-space adjoint of `causalSeries ψ x`. -/
theorem causalSeries_adjoint (hψ : Summable fun k ↦ ‖ψ k‖) (x : ℝ) :
    (causalSeries ψ x).adjoint = ∑' k : ℕ, cexp (I * x * k) • (ψ k).adjoint := by
  rw [causalSeries_def, tsum_adjoint_clm (summable_cexp_neg_smul_norm hψ x).of_norm]
  exact tsum_congr fun _ ↦ by
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, starRingEnd_apply, RCLike.star_def, ← exp_conj]
    congr 1; congr 1; simp [conj_I]

/-- Cauchy-product identity `causalSeries ψ x ∘L causalSeries θ x = 1` from discrete convolution
orthogonality of `ψ` and `θ`. -/
theorem causalSeries_comp_eq_one (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hconv : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (x : ℝ) : causalSeries ψ x ∘L causalSeries θ x = 1 := by
  classical
  change causalSeries ψ x * causalSeries θ x = 1
  rw [causalSeries_def, causalSeries_def, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (summable_cexp_neg_smul_norm hψ x) (summable_cexp_neg_smul_norm hθ x)]
  have ht : ∀ n : ℕ, (∑ r ∈ Finset.range (n + 1),
      (cexp (-I * x * r) • ψ r) * (cexp (-I * x * (n - r : ℕ)) • θ (n - r))) =
      if n = 0 then (1 : HOp ι) else 0 := fun n ↦ by
    have hin : ∀ r ∈ Finset.range (n + 1),
        (cexp (-I * x * r) • ψ r) * (cexp (-I * x * (n - r : ℕ)) • θ (n - r)) =
        cexp (-I * x * n) • (ψ r ∘L θ (n - r)) := fun r hr ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hr
      rw [smul_mul_smul_comm, ← exp_add]
      have ha : (r : ℂ) + ((n - r : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast Nat.add_sub_of_le hr
      congr 1
      rw [show -I * (x : ℂ) * (r : ℂ) + -I * (x : ℂ) * ((n - r : ℕ) : ℂ) =
        -I * (x : ℂ) * ((r : ℂ) + ((n - r : ℕ) : ℂ)) by ring, ha]
    rw [Finset.sum_congr rfl hin, ← Finset.smul_sum, hconv n]
    split_ifs with hn <;> simp [hn]
  simp_rw [ht]
  exact (hasSum_ite_eq 0 (1 : HOp ι)).tsum_eq

/-- Canonical inverse spectral factorization `w(x)⁻¹ • F₀⁻¹ = Ψ(e^{-ix})† ∘L Ψ(e^{-ix})` derived
from `w(x) • F₀ = Θ(e^{-ix}) ∘L Θ(e^{-ix})†` and two-sided causal factor inversion. -/
theorem inv_incWeight_smul_inv_eq_adjoint_comp {d τ : ℕ} {F0 F0Inv : HOp ι} {x : ℝ}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hx : x ≠ 0) (hexp : cexp (I * x * τ) ≠ 1)
    (hfact : (incWeight d τ x : ℂ) • F0 = causalSeries θ x ∘L (causalSeries θ x).adjoint)
    (hinv : F0 ∘L F0Inv = 1) :
    ((incWeight d τ x)⁻¹ : ℂ) • F0Inv = (causalSeries ψ x).adjoint ∘L causalSeries ψ x := by
  have h1 := causalSeries_comp_eq_one hψ hθ hψθ x
  have h1a : (causalSeries ψ x).adjoint ∘L (causalSeries θ x).adjoint = 1 := by
    simpa [ContinuousLinearMap.adjoint_one] using
      congrArg ContinuousLinearMap.adjoint (causalSeries_comp_eq_one hθ hψ hθψ x)
  have hprod : ((causalSeries ψ x).adjoint ∘L causalSeries ψ x) ∘L
      (causalSeries θ x ∘L (causalSeries θ x).adjoint) = 1 := by
    calc _ = (causalSeries ψ x).adjoint ∘L ((causalSeries ψ x ∘L causalSeries θ x) ∘L
            (causalSeries θ x).adjoint) := by simp only [ContinuousLinearMap.comp_assoc]
      _ = 1 := by
        rw [h1, show (1 : HOp ι) ∘L (causalSeries θ x).adjoint =
          (causalSeries θ x).adjoint by ext1 w; simp, h1a]
  have hmul := congrArg (fun T : HOp ι ↦
    ((causalSeries ψ x).adjoint ∘L causalSeries ψ x) ∘L (T ∘L F0Inv)) hfact
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hinv] at hmul
  rw [← ContinuousLinearMap.comp_assoc, hprod] at hmul
  simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp] at hmul
  have hsc := congrArg (fun T : HOp ι ↦ ((incWeight d τ x)⁻¹ : ℂ) • T) hmul.symm
  rw [smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.mpr (incWeight_ne_zero hx hexp)),
    one_smul] at hsc
  exact hsc

end Lemma41

/-- Lower-triangular block-Toeplitz entry `(Ψ_τ)_{k,j} = ψ(k - j)` for `j ≤ k`, else `0`. -/
def psiBlock {ι : Type*} (ψ : ℕ → HOp ι) (k j : ℕ) : HOp ι :=
  if j ≤ k then ψ (k - j) else 0

theorem psiBlock_def {ι : Type*} (ψ : ℕ → HOp ι) (k j : ℕ) :
    psiBlock ψ k j = if j ≤ k then ψ (k - j) else 0 := by rfl

/-- Lower-triangular block-Toeplitz entry `(Θ_τ)_{k,j} = θ(k - j)` for `j ≤ k`, else `0`. -/
def thetaBlock {ι : Type*} (θ : ℕ → HOp ι) (k j : ℕ) : HOp ι :=
  if j ≤ k then θ (k - j) else 0

theorem thetaBlock_def {ι : Type*} (θ : ℕ → HOp ι) (k j : ℕ) :
    thetaBlock θ k j = if j ≤ k then θ (k - j) else 0 := by rfl

/-- Factored `(l, j)` block of `P_τ = Ψ_τᵀ \overline{Ψ}_τ`. -/
def pBlockFactored {ι : Type*} (ψ : ℕ → HOp ι) (l j : ℕ) : HOp ι :=
  ∑' r : ℕ, transposeOp (psiBlock ψ r l) ∘L conjOp (psiBlock ψ r j)

theorem pBlockFactored_def {ι : Type*} (ψ : ℕ → HOp ι) (l j : ℕ) :
    pBlockFactored ψ l j =
      ∑' r : ℕ, transposeOp (psiBlock ψ r l) ∘L conjOp (psiBlock ψ r j) := by rfl

/-- Factored `(l, j)` block of `P_τ⁻¹ = \overline{Θ}_τ Θ_τᵀ`. -/
def pInvBlockFactored {ι : Type*} (θ : ℕ → HOp ι) (l j : ℕ) : HOp ι :=
  ∑ r ∈ Finset.range (min l j + 1), conjOp (θ (l - r)) ∘L transposeOp (θ (j - r))

theorem pInvBlockFactored_def {ι : Type*} (θ : ℕ → HOp ι) (l j : ℕ) :
    pInvBlockFactored θ l j =
      ∑ r ∈ Finset.range (min l j + 1), conjOp (θ (l - r)) ∘L transposeOp (θ (j - r)) := by rfl

section BlockToeplitzProofs

variable {ι : Type*} {ψ θ : ℕ → HOp ι}

@[simp] theorem psiBlock_of_le {k j : ℕ} (h : j ≤ k) : psiBlock ψ k j = ψ (k - j) := by
  simp [psiBlock, h]

@[simp] theorem psiBlock_of_lt {k j : ℕ} (h : k < j) : psiBlock ψ k j = 0 := by
  simp [psiBlock, Nat.not_le_of_gt h]

@[simp] theorem thetaBlock_of_le {k j : ℕ} (h : j ≤ k) : thetaBlock θ k j = θ (k - j) := by
  simp [thetaBlock, h]

@[simp] theorem thetaBlock_of_lt {k j : ℕ} (h : k < j) : thetaBlock θ k j = 0 := by
  simp [thetaBlock, Nat.not_le_of_gt h]

/-- Uniform norm bound on `psiBlock ψ k j` by the `ℓ¹`-norm of `ψ`. -/
theorem norm_psiBlock_le (hψ : Summable fun k ↦ ‖ψ k‖) (k j : ℕ) :
    ‖psiBlock ψ k j‖ ≤ ∑' n, ‖ψ n‖ := by
  by_cases h : j ≤ k
  · rw [psiBlock_of_le h]; exact hψ.le_tsum (k - j) fun _ _ ↦ norm_nonneg _
  · rw [psiBlock_of_lt (lt_of_not_ge h), norm_zero]; exact tsum_nonneg fun _ ↦ norm_nonneg _

/-- Representation of `pInvBlockFactored θ l j` over `Finset.range (l + 1)` via `thetaBlock`. -/
theorem pInvBlockFactored_eq_sum_left (l j : ℕ) :
    pInvBlockFactored θ l j =
      ∑ r ∈ Finset.range (l + 1), conjOp (thetaBlock θ l r) ∘L transposeOp (thetaBlock θ j r) := by
  rw [pInvBlockFactored]; symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left l j)))]
  · exact Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hr
      rw [thetaBlock_of_le (le_trans hr (min_le_left _ _)),
        thetaBlock_of_le (le_trans hr (min_le_right _ _))]
  · intro r hr hnot
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr hnot
    simp [thetaBlock_of_lt (by omega : j < r)]

private lemma causalSeries_adjoint_comp_causalSeries (hψ : Summable fun k ↦ ‖ψ k‖) (x : ℝ) :
    (causalSeries ψ x).adjoint ∘L causalSeries ψ x =
      ∑' p : ℕ × ℕ, cexp (I * x * ((p.1 : ℤ) - (p.2 : ℤ))) • ((ψ p.1).adjoint ∘L ψ p.2) := by
  have ha : Summable fun a : ℕ ↦ ‖cexp (I * x * a) • (ψ a).adjoint‖ :=
    hψ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ by
      rw [norm_exp_nat_smul, ContinuousLinearMap.adjoint.norm_map]
  rw [causalSeries_adjoint hψ x, causalSeries_def]
  change (∑' k : ℕ, cexp (I * x * k) • (ψ k).adjoint) *
    (∑' k : ℕ, cexp (-I * x * k) • ψ k) = _
  rw [tsum_mul_tsum_of_summable_norm ha (summable_cexp_neg_smul_norm hψ x)]
  refine tsum_congr fun p ↦ ?_
  change (cexp (I * x * p.1) • (ψ p.1).adjoint) ∘L (cexp (-I * x * p.2) • ψ p.2) = _
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul, ← exp_add]
  congr 2; push_cast; ring

/-- Fourier integral representation of `pBlockFactored ψ l j` as the `(l, j)` Fourier block of
`transposeOp ((causalSeries ψ x).adjoint ∘L causalSeries ψ x)`. -/
theorem pBlockFactored_eq_integral_transpose_adjoint_comp (hψ : Summable fun k ↦ ‖ψ k‖)
    (l j : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ • ∫ x in (-Real.pi)..Real.pi,
      cexp (I * x * ((j : ℤ) - (l : ℤ))) •
        transposeOp ((causalSeries ψ x).adjoint ∘L causalSeries ψ x) = pBlockFactored ψ l j := by
  classical
  let T : ℕ × ℕ → HOp ι := fun p ↦ transposeOp (ψ p.2) ∘L conjOp (ψ p.1)
  have hnorm : Summable fun p ↦ ‖T p‖ :=
    (hψ.mul_of_nonneg hψ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun _ ↦
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp [mul_comm])
  let idx : ℕ × ℕ → ℤ := fun p ↦ (j : ℤ) - l + p.1 - p.2
  have hexp : ∀ x : ℝ, cexp (I * x * ((j : ℤ) - (l : ℤ))) •
      transposeOp ((causalSeries ψ x).adjoint ∘L causalSeries ψ x) =
      ∑' p : ℕ × ℕ, cexp (I * x * idx p) • T p := fun x ↦ by
    have hsc : Summable fun p : ℕ × ℕ ↦ cexp (I * x * ((p.1 : ℤ) - (p.2 : ℤ))) •
        ((ψ p.1).adjoint ∘L ψ p.2) := hnorm.of_norm_bounded fun p ↦ by
      rw [← Int.cast_sub, norm_exp_mul_I_smul, ← norm_transposeOp ((ψ p.1).adjoint ∘L ψ p.2),
        transposeOp_comp, transposeOp_adjoint]
    rw [causalSeries_adjoint_comp_causalSeries hψ x, transposeOp_tsum hsc,
      smul_tsum_eq _ (summable_transposeOp hsc)]
    refine tsum_congr fun p ↦ ?_
    simp only [transposeOp_smul, transposeOp_comp, transposeOp_adjoint, smul_smul, ← exp_add]
    congr 1; congr 1; dsimp [idx]; push_cast; ring
  simp_rw [hexp]; rw [integral_tsum_exp_mul_I_smul idx T hnorm]
  let m := max l j
  have hi : Function.Injective (fun s : ℕ ↦ (s + m - j, s + m - l)) := fun _ _ h ↦ by
    have h1 : _ + m - j = _ + m - j := (Prod.ext_iff.mp h).1; omega
  have hsum_s : (∑' p : ℕ × ℕ, if idx p = 0 then T p else 0) =
      ∑' s : ℕ, T (s + m - j, s + m - l) := by
    rw [← hi.tsum_eq]
    · exact tsum_congr fun s ↦ by
        have h1 : ((s + m - j : ℕ) : ℤ) = s + m - j := Int.ofNat_sub (by omega)
        have h2 : ((s + m - l : ℕ) : ℤ) = s + m - l := Int.ofNat_sub (by omega)
        simp [show idx (s + m - j, s + m - l) = 0 by dsimp [idx]; omega]
    · rintro ⟨a, b⟩ hab
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hab
      have heq : (j : ℤ) - l + a - b = 0 := hab.1
      refine ⟨b + l - m, ?_⟩; dsimp only; exact Prod.ext (by omega) (by omega)
  rw [hsum_s, pBlockFactored]; symm
  rw [tsum_shift_nat _ m fun r hr ↦ by
    rcases lt_max_iff.mp hr with hl | hj
    · rw [psiBlock_of_lt hl]; simp
    · rw [psiBlock_of_lt hj]; simp]
  exact tsum_congr fun _ ↦ by
    dsimp only [T]; rw [psiBlock_of_le (by omega), psiBlock_of_le (by omega)]

/-- Bridge to `pBlock`: under the a.e. canonical factorization
`((incWeight d τ ω)⁻¹ : ℂ) • pInv ω = (causalSeries ψ ω).adjoint ∘L causalSeries ψ ω` on
`(-π, π]`, `pBlockFactored ψ l j` coincides with `pBlock d τ pInv l j`. -/
theorem pBlockFactored_eq_pBlock {d τ : ℕ} {pInv : ℝ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖)
    (hfact : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω = (causalSeries ψ ω).adjoint ∘L causalSeries ψ ω)
    (l j : ℕ) :
    pBlockFactored ψ l j = pBlock d τ pInv l j := by
  rw [pBlock_def, ← pBlockFactored_eq_integral_transpose_adjoint_comp hψ l j]
  congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  filter_upwards [hfact] with ω hω
  rw [← hω, transposeOp_smul, smul_smul]

private lemma psiBlock_comp_thetaBlock
    (hconv : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (k r : ℕ) :
    ∑ j ∈ Finset.range (k + 1), psiBlock ψ k j ∘L thetaBlock θ j r =
      if k = r then 1 else 0 := by
  classical
  by_cases hrk : r ≤ k
  · have hsplit : ∑ j ∈ Finset.range (k + 1), psiBlock ψ k j ∘L thetaBlock θ j r =
        ∑ j ∈ Finset.Icc r k, ψ (k - j) ∘L θ (j - r) := by
      rw [← Finset.sum_filter_of_ne (p := fun j ↦ r ≤ j)]
      · refine Finset.sum_congr (by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff]
          exact ⟨fun ⟨a, b⟩ ↦ ⟨b, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a⟩⟩)
          fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [psiBlock_of_le hj.2, thetaBlock_of_le hj.1]
      · intro j _ hne
        by_cases hrj : r ≤ j
        · exact hrj
        · exact False.elim (hne (by simp [thetaBlock_of_lt (lt_of_not_ge hrj)]))
    have hsub : ∑ j ∈ Finset.Icc r k, ψ (k - j) ∘L θ (j - r) =
        ∑ s ∈ Finset.range (k - r + 1), ψ s ∘L θ ((k - r) - s) := by
      refine Finset.sum_bij (fun j _ ↦ k - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range, Nat.lt_succ_iff]; omega
      · intro j₁ hj₁ j₂ hj₂ _; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro s hs; rw [Finset.mem_range, Nat.lt_succ_iff] at hs
        exact ⟨k - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; congr 2; omega
    rw [hsplit, hsub, hconv (k - r)]
    simp [show k - r = 0 ↔ k = r from ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩]
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      simp [thetaBlock_of_lt (by omega : j < r)]]
    simp [show k ≠ r from fun h ↦ hrk (h ▸ le_rfl)]

private lemma summable_block_norm_prod {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (r : ℕ) :
    Summable fun p : ℕ × ℕ ↦
      (if p.1 ≤ p.2 then f (p.2 - p.1) else 0) * (if r ≤ p.1 then g (p.1 - r) else 0) := by
  let emb : ℕ × ℕ → ℕ × ℕ := fun q ↦ (r + q.1, r + q.1 + q.2)
  have hemb : Function.Injective emb := fun _ _ h ↦ by
    dsimp [emb] at h
    have h1 := (Prod.ext_iff.mp h).1; have h2 := (Prod.ext_iff.mp h).2
    exact Prod.ext (by omega) (by omega)
  refine (hemb.summable_iff ?_).mp ?_
  · rintro ⟨j, k⟩ hnot
    by_cases hjk : j ≤ k
    · by_cases hrj : r ≤ j
      · exact False.elim (hnot ⟨(j - r, k - j), Prod.ext (by dsimp [emb]; omega)
          (by dsimp [emb]; omega)⟩)
      · simp [hrj]
    · simp [hjk]
  · convert hg.mul_of_nonneg hf hg0 hf0 using 1
    exact funext fun q ↦ by simp [emb, mul_comm]

private lemma summable_psiBlock_col (hψ : Summable fun k ↦ ‖ψ k‖) (j : ℕ) :
    Summable fun k : ℕ ↦ ‖psiBlock ψ k j‖ := by
  let emb : ℕ → ℕ := fun a ↦ a + j
  have hi : Function.Injective emb := fun _ _ h ↦ by dsimp [emb] at h; omega
  refine (hi.summable_iff ?_).mp (by convert hψ using 1; funext a; simp [emb])
  intro k hk
  have hlt : k < j := by by_contra hge; exact hk ⟨k - j, by dsimp [emb]; omega⟩
  simp [psiBlock_of_lt hlt]

/-- Row-wise operator-norm summability of `pInvBlockFactored θ l`. -/
theorem summable_norm_pInvBlockFactored (hθ : Summable fun k ↦ ‖θ k‖) (l : ℕ) :
    Summable fun j : ℕ ↦ ‖pInvBlockFactored θ l j‖ :=
  (summable_sum fun r (_ : r ∈ Finset.range (l + 1)) ↦
    (summable_psiBlock_col hθ r).mul_left ‖thetaBlock θ l r‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ by
      rw [pInvBlockFactored_eq_sum_left]
      exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          simp only [norm_conjOp, norm_transposeOp]; exact le_rfl)

private lemma pInvBlockFactored_comp_psiTranspose (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (W : ℕ → HOp ι) (C : ℝ) (hC : 0 ≤ C) (hW : ∀ k, ‖W k‖ ≤ C) (l : ℕ) :
    (Summable fun j : ℕ ↦ pInvBlockFactored θ l j ∘L
      (∑' k : ℕ, transposeOp (psiBlock ψ k j) ∘L W k)) ∧
    (∑' j : ℕ, pInvBlockFactored θ l j ∘L (∑' k : ℕ, transposeOp (psiBlock ψ k j) ∘L W k)) =
      ∑ r ∈ Finset.range (l + 1), conjOp (thetaBlock θ l r) ∘L W r := by
  classical
  let A : ℕ → ℕ → HOp ι := fun r j ↦ conjOp (thetaBlock θ l r) ∘L transposeOp (thetaBlock θ j r)
  let S : ℕ → HOp ι := fun j ↦ ∑' k : ℕ, transposeOp (psiBlock ψ k j) ∘L W k
  let F : ℕ → ℕ → ℕ → HOp ι := fun r j k ↦ A r j ∘L (transposeOp (psiBlock ψ k j) ∘L W k)
  have hWsum : ∀ j, Summable fun k ↦ transposeOp (psiBlock ψ k j) ∘L W k := fun j ↦
    ((summable_psiBlock_col hψ j).mul_right C).of_norm_bounded fun k ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by rw [norm_transposeOp]; exact mul_le_mul_of_nonneg_left (hW k) (norm_nonneg _))
  have hF : ∀ r, Summable (Function.uncurry (F r)) ∧ (∀ j, Summable (F r j)) ∧
      (∀ k, Summable fun j ↦ F r j k) ∧ Summable fun j ↦ ‖∑' k, F r j k‖ := fun r ↦
    prod_tsum_facts ((summable_block_norm_prod hψ hθ (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _) r).mul_left (‖thetaBlock θ l r‖ * C)) fun p ↦ by
        dsimp only [F, A]
        have h1 : ‖psiBlock ψ p.2 p.1‖ ≤ if p.1 ≤ p.2 then ‖ψ (p.2 - p.1)‖ else 0 := by
          by_cases h : p.1 ≤ p.2 <;> simp [h, psiBlock]
        have h2 : ‖thetaBlock θ p.1 r‖ ≤ if r ≤ p.1 then ‖θ (p.1 - r)‖ else 0 := by
          by_cases h : r ≤ p.1 <;> simp [h, thetaBlock]
        calc ‖(conjOp (thetaBlock θ l r) ∘L transposeOp (thetaBlock θ p.1 r)) ∘L
              (transposeOp (psiBlock ψ p.2 p.1) ∘L W p.2)‖
            ≤ (‖conjOp (thetaBlock θ l r)‖ * ‖transposeOp (thetaBlock θ p.1 r)‖) *
              (‖transposeOp (psiBlock ψ p.2 p.1)‖ * ‖W p.2‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _)
                  (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity))
          _ = ‖thetaBlock θ l r‖ * ‖W p.2‖ * (‖psiBlock ψ p.2 p.1‖ * ‖thetaBlock θ p.1 r‖) := by
              simp only [norm_transposeOp, norm_conjOp]; ring
          _ ≤ ‖thetaBlock θ l r‖ * C * ((if p.1 ≤ p.2 then ‖ψ (p.2 - p.1)‖ else 0) *
                (if r ≤ p.1 then ‖θ (p.1 - r)‖ else 0)) := by gcongr; exact hW p.2
  have hcomp : ∀ r j, A r j ∘L S j = ∑' k, F r j k := fun r j ↦ comp_tsum_clm _ (hWsum j)
  have hr_sum : ∀ r, Summable fun j ↦ A r j ∘L S j := fun r ↦ by
    simp_rw [hcomp r]; exact (hF r).2.2.2.of_norm
  have hsplit : (fun j ↦ pInvBlockFactored θ l j ∘L S j) =
      fun j ↦ ∑ r ∈ Finset.range (l + 1), A r j ∘L S j := funext fun j ↦ by
    rw [pInvBlockFactored_eq_sum_left]; exact Finset.sum_mul _ _ _
  refine ⟨by
    change Summable fun j ↦ pInvBlockFactored θ l j ∘L S j
    rw [hsplit]; exact summable_sum fun r _ ↦ hr_sum r, ?_⟩
  change (∑' j, pInvBlockFactored θ l j ∘L S j) = _
  rw [hsplit, Summable.tsum_finsetSum fun r _ ↦ hr_sum r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [hcomp r]; rw [← (hF r).1.tsum_comm' (hF r).2.1 (hF r).2.2.1]
  have hrow : ∀ k, (∑' j, F r j k) = if k = r then conjOp (thetaBlock θ l r) ∘L W r else 0 :=
    fun k ↦ by
      rw [tsum_eq_sum (s := Finset.range (k + 1))]
      · have htr : transposeOp (∑ j ∈ Finset.range (k + 1), psiBlock ψ k j ∘L thetaBlock θ j r) =
            ∑ j ∈ Finset.range (k + 1),
              transposeOp (thetaBlock θ j r) ∘L transposeOp (psiBlock ψ k j) := by
          rw [← transposeOpCLM_apply, map_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [transposeOpCLM_apply, transposeOp_comp]
        have hsi : ∑ j ∈ Finset.range (k + 1), F r j k = conjOp (thetaBlock θ l r) ∘L
            (transposeOp (∑ j ∈ Finset.range (k + 1), psiBlock ψ k j ∘L thetaBlock θ j r) ∘L
              W k) := by
          rw [htr]
          change _ = conjOp (thetaBlock θ l r) * ((∑ j ∈ Finset.range (k + 1), _) * W k)
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [F, A, ContinuousLinearMap.comp_assoc]; rfl
        rw [hsi, psiBlock_comp_thetaBlock hψθ k r]
        split_ifs with hkr
        · subst hkr; rw [transposeOp_one]; ext1 v; simp
        · simp
      · intro j hj
        rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hj
        simp [F, psiBlock_of_lt hj]
  simp_rw [hrow]; exact (hasSum_ite_eq r _).tsum_eq

/-- Blockwise left inverse identity `P_τ⁻¹ P_τ = I`. -/
theorem pInvBlockFactored_left_inv (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (l m : ℕ) :
    ∑' j : ℕ, pInvBlockFactored θ l j ∘L pBlockFactored ψ j m = if l = m then 1 else 0 := by
  have h := (pInvBlockFactored_comp_psiTranspose hψ hθ hψθ
    (fun k ↦ conjOp (psiBlock ψ k m)) (∑' n, ‖ψ n‖) (tsum_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ by rw [norm_conjOp]; exact norm_psiBlock_le hψ k m) l).2
  rw [show pBlockFactored ψ = fun j m ↦ ∑' k, transposeOp (psiBlock ψ k j) ∘L
    conjOp (psiBlock ψ k m) from rfl, h]
  have hconj : ∑ r ∈ Finset.range (l + 1), conjOp (thetaBlock θ l r) ∘L conjOp (psiBlock ψ r m) =
      conjOp (∑ r ∈ Finset.range (l + 1), psiBlock θ l r ∘L thetaBlock ψ r m) := by
    let conjHom : HOp ι →+ HOp ι := ⟨⟨conjOp, conjOp_zero⟩, conjOp_add⟩
    change _ = conjHom (∑ r ∈ Finset.range (l + 1), _)
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (conjOp_comp _ _).symm
  rw [hconj, psiBlock_comp_thetaBlock hθψ l m]
  split_ifs <;> simp

/-- Blockwise right inverse identity `P_τ P_τ⁻¹ = I`. -/
theorem pInvBlockFactored_right_inv (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (l m : ℕ) :
    ∑' j : ℕ, pBlockFactored ψ l j ∘L pInvBlockFactored θ j m = if l = m then 1 else 0 := by
  have hsum : Summable fun j : ℕ ↦ pInvBlockFactored θ m j ∘L pBlockFactored ψ j l :=
    (pInvBlockFactored_comp_psiTranspose hψ hθ hψθ
      (fun k ↦ conjOp (psiBlock ψ k l)) (∑' n, ‖ψ n‖) (tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [norm_conjOp]; exact norm_psiBlock_le hψ k l) m).1
  have hadj := congrArg ContinuousLinearMap.adjoint (pInvBlockFactored_left_inv hψ hθ hψθ hθψ m l)
  rw [tsum_adjoint_clm hsum] at hadj
  have hp_adj : ∀ a b, (pBlockFactored ψ a b).adjoint = pBlockFactored ψ b a := fun a b ↦ by
    have hpt : Summable fun k ↦ transposeOp (psiBlock ψ k a) ∘L conjOp (psiBlock ψ k b) :=
      ((summable_psiBlock_col hψ b).mul_left (∑' n, ‖ψ n‖)).of_norm_bounded fun k ↦
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          rw [norm_transposeOp, norm_conjOp]
          exact mul_le_mul_of_nonneg_right (norm_psiBlock_le hψ k a) (norm_nonneg _))
    rw [pBlockFactored, tsum_adjoint_clm hpt, pBlockFactored]
    exact tsum_congr fun _ ↦ by
      rw [ContinuousLinearMap.adjoint_comp, ← conjOp_adjoint, transposeOp_def, ← conjOp_adjoint,
        ContinuousLinearMap.adjoint_adjoint, ← transposeOp_def]
  have hpi_adj : ∀ a b, (pInvBlockFactored θ a b).adjoint = pInvBlockFactored θ b a :=
    fun a b ↦ by
      rw [pInvBlockFactored, pInvBlockFactored, min_comm, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [ContinuousLinearMap.adjoint_comp, ← conjOp_adjoint, transposeOp_def, ← conjOp_adjoint,
          ContinuousLinearMap.adjoint_adjoint, ← transposeOp_def]
  simp_rw [show ∀ j, (pInvBlockFactored θ m j ∘L pBlockFactored ψ j l).adjoint =
    pBlockFactored ψ l j ∘L pInvBlockFactored θ j m from fun j ↦ by
      rw [ContinuousLinearMap.adjoint_comp, hp_adj, hpi_adj]] at hadj
  rw [hadj]
  by_cases hlm : l = m
  · subst hlm; simp [ContinuousLinearMap.adjoint_one]
  · simp [hlm, Ne.symm hlm]

end BlockToeplitzProofs

/-! ### 4. Factorization of `T_τ` and `P_τ⁻¹ T_τ a^τ` -/

/-- Fourier coefficient `g(k) = ∑_{m ≥ max(0, -k)} φ(m) φ(k + m)†` of the noise density `g`. -/
def gFourierCoeff {ι : Type*} (φ : ℕ → HOp ι) (k : ℤ) : HOp ι :=
  ∑' m : ℕ, if 0 ≤ k + m then φ m ∘L (φ (Int.toNat (k + m))).adjoint else 0

theorem gFourierCoeff_def {ι : Type*} (φ : ℕ → HOp ι) (k : ℤ) :
    gFourierCoeff φ k =
      ∑' m : ℕ, if 0 ≤ k + m then φ m ∘L (φ (Int.toNat (k + m))).adjoint else 0 := by rfl

/-- Matrix entry `(Z_τ)_{k,j} = ∑' l, \overline{ψ(l)} \overline{g(l + j - k)}` of `Z_τ`. -/
def zBlock {ι : Type*} (ψ φ : ℕ → HOp ι) (k j : ℕ) : HOp ι :=
  ∑' l : ℕ, conjOp (ψ l) ∘L conjOp (gFourierCoeff φ ((l + j : ℤ) - k))

theorem zBlock_def {ι : Type*} (ψ φ : ℕ → HOp ι) (k j : ℕ) :
    zBlock ψ φ k j =
      ∑' l : ℕ, conjOp (ψ l) ∘L conjOp (gFourierCoeff φ ((l + j : ℤ) - k)) := by rfl

/-- Factored `(l, j)` block of `T_τ = Ψ_τᵀ Z_τ`. -/
def tBlockFactored {ι : Type*} (ψ φ : ℕ → HOp ι) (l j : ℕ) : HOp ι :=
  ∑' k : ℕ, transposeOp (psiBlock ψ k l) ∘L zBlock ψ φ k j

theorem tBlockFactored_def {ι : Type*} (ψ φ : ℕ → HOp ι) (l j : ℕ) :
    tBlockFactored ψ φ l j =
      ∑' k : ℕ, transposeOp (psiBlock ψ k l) ∘L zBlock ψ φ k j := by rfl

/-- Sequence action `(Z_τ a^τ)_k = ∑' j, (Z_τ)_{k,j} a^τ_j`. -/
def zAction {ι : Type*} (ψ φ : ℕ → HOp ι) (a_tau : ℕ → HVec ι) (k : ℕ) : HVec ι :=
  ∑' j : ℕ, zBlock ψ φ k j (a_tau j)

theorem zAction_def {ι : Type*} (ψ φ : ℕ → HOp ι) (a_tau : ℕ → HVec ι) (k : ℕ) :
    zAction ψ φ a_tau k = ∑' j : ℕ, zBlock ψ φ k j (a_tau j) := by rfl

/-- Sequence action `(T_τ a^τ)_l = ∑' j, (T_τ)_{l,j} a^τ_j`. -/
def tAction {ι : Type*} (ψ φ : ℕ → HOp ι) (a_tau : ℕ → HVec ι) (l : ℕ) : HVec ι :=
  ∑' j : ℕ, tBlockFactored ψ φ l j (a_tau j)

theorem tAction_def {ι : Type*} (ψ φ : ℕ → HOp ι) (a_tau : ℕ → HVec ι) (l : ℕ) :
    tAction ψ φ a_tau l = ∑' j : ℕ, tBlockFactored ψ φ l j (a_tau j) := by rfl

/-- Sequence action `(P_τ⁻¹ v)_l = ∑' j, (P_τ⁻¹)_{l,j} v_j`. -/
def pInvAction {ι : Type*} (θ : ℕ → HOp ι) (v : ℕ → HVec ι) (l : ℕ) : HVec ι :=
  ∑' j : ℕ, pInvBlockFactored θ l j (v j)

theorem pInvAction_def {ι : Type*} (θ : ℕ → HOp ι) (v : ℕ → HVec ι) (l : ℕ) :
    pInvAction θ v l = ∑' j : ℕ, pInvBlockFactored θ l j (v j) := by rfl

/-- Lower-triangular causal convolution `(\overline{Θ}_τ v)_l = ∑_{r ≤ l} \overline{θ(l - r)} v_r`.
-/
def thetaBarAction {ι : Type*} (θ : ℕ → HOp ι) (v : ℕ → HVec ι) (l : ℕ) : HVec ι :=
  ∑ r ∈ Finset.range (l + 1), conjOp (θ (l - r)) (v r)

theorem thetaBarAction_def {ι : Type*} (θ : ℕ → HOp ι) (v : ℕ → HVec ι) (l : ℕ) :
    thetaBarAction θ v l = ∑ r ∈ Finset.range (l + 1), conjOp (θ (l - r)) (v r) := by rfl

section Lemma42AndRemark42

variable {ι : Type*} {ψ θ φ : ℕ → HOp ι} {a_tau : ℕ → HVec ι}

private lemma summable_gFourier_prod (hφ : Summable fun m ↦ ‖φ m‖) :
    Summable fun q : ℤ × ℕ ↦
      if 0 ≤ q.1 + q.2 then ‖φ q.2‖ * ‖φ (Int.toNat (q.1 + q.2))‖ else 0 := by
  let emb : ℕ × ℕ → ℤ × ℕ := fun p ↦ ((p.2 : ℤ) - p.1, p.1)
  have hemb : Function.Injective emb := fun _ _ h ↦ by
    dsimp [emb] at h
    have h1 := (Prod.ext_iff.mp h).1; have h2 := (Prod.ext_iff.mp h).2
    exact Prod.ext h2 (by omega)
  refine (hemb.summable_iff ?_).mp ?_
  · rintro ⟨k, m⟩ hnot
    by_cases hkm : 0 ≤ k + m
    · exact False.elim (hnot ⟨(m, Int.toNat (k + m)), Prod.ext (by dsimp [emb]; omega) rfl⟩)
    · simp [hkm]
  · convert hφ.mul_of_nonneg hφ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) using 1
    funext ⟨m, n⟩; simp [emb]

/-- Termwise summability of the series defining `gFourierCoeff φ k`. -/
theorem summable_gFourierCoeff_term (hφ : Summable fun m ↦ ‖φ m‖) (k : ℤ) :
    Summable fun m : ℕ ↦
      if 0 ≤ k + m then φ m ∘L (φ (Int.toNat (k + m))).adjoint else 0 :=
  (prod_tsum_facts (summable_gFourier_prod hφ)
    (f := fun (k : ℤ) (m : ℕ) ↦ if 0 ≤ k + m then φ m ∘L (φ (Int.toNat (k + m))).adjoint else 0)
    fun ⟨k, m⟩ ↦ by
      by_cases h : 0 ≤ k + m
      · simp only [h, ↓reduceIte]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)
      · simp [h]).2.1 k

/-- Operator-norm summability of `gFourierCoeff φ` over `ℤ`. -/
theorem summable_norm_gFourierCoeff (hφ : Summable fun m ↦ ‖φ m‖) :
    Summable fun k : ℤ ↦ ‖gFourierCoeff φ k‖ :=
  (prod_tsum_facts (summable_gFourier_prod hφ)
    (f := fun (k : ℤ) (m : ℕ) ↦ if 0 ≤ k + m then φ m ∘L (φ (Int.toNat (k + m))).adjoint else 0)
    fun ⟨k, m⟩ ↦ by
      by_cases h : 0 ≤ k + m
      · simp only [h, ↓reduceIte]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)
      · simp [h]).2.2.2

/-- Two-sided Fourier series expansion `Φ(e^{-ix}) Φ(e^{-ix})† = ∑' k : ℤ, e^{i x k} • g(k)`. -/
theorem causalSeries_comp_adjoint_eq (hφ : Summable fun m ↦ ‖φ m‖) (x : ℝ) :
    causalSeries φ x ∘L (causalSeries φ x).adjoint =
      ∑' k : ℤ, cexp (I * x * k) • gFourierCoeff φ k := by
  have hb : Summable fun n : ℕ ↦ ‖cexp (I * x * n) • (φ n).adjoint‖ :=
    hφ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_exp_nat_smul, ContinuousLinearMap.adjoint.norm_map]
  rw [causalSeries_adjoint hφ x, causalSeries_def]
  change (∑' m : ℕ, cexp (-I * x * m) • φ m) *
    (∑' n : ℕ, cexp (I * x * n) • (φ n).adjoint) = _
  rw [tsum_mul_tsum_of_summable_norm (summable_cexp_neg_smul_norm hφ x) hb]
  let F : ℤ → ℕ → HOp ι := fun k m ↦
    if 0 ≤ k + m then cexp (I * x * k) • (φ m ∘L (φ (Int.toNat (k + m))).adjoint) else 0
  have hF := prod_tsum_facts (summable_gFourier_prod hφ) (f := F) fun ⟨k, m⟩ ↦ by
    dsimp only [F]
    by_cases h : 0 ≤ k + m
    · simp only [h, ↓reduceIte, norm_exp_mul_I_smul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)
    · simp [h]
  let emb : ℕ × ℕ → ℤ × ℕ := fun p ↦ ((p.2 : ℤ) - p.1, p.1)
  have hemb : Function.Injective emb := fun _ _ h ↦ by
    dsimp [emb] at h
    have h1 := (Prod.ext_iff.mp h).1; have h2 := (Prod.ext_iff.mp h).2
    exact Prod.ext h2 (by omega)
  have hbij : (∑' p : ℕ × ℕ, (cexp (-I * x * p.1) • φ p.1) *
      (cexp (I * x * p.2) • (φ p.2).adjoint)) = ∑' q : ℤ × ℕ, Function.uncurry F q := by
    rw [← hemb.tsum_eq]
    · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
      have h0 : 0 ≤ ((n : ℤ) - m) + m := by omega
      have hnat : Int.toNat (((n : ℤ) - m) + m) = n := by omega
      change (cexp (-I * x * m) • φ m) ∘L (cexp (I * x * n) • (φ n).adjoint) = _
      simp only [Function.uncurry, F, emb, h0, ↓reduceIte, hnat, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.smul_comp, smul_smul, ← exp_add]
      congr 2; push_cast; ring
    · rintro ⟨k, m⟩ hs
      simp only [Function.mem_support, ne_eq, Function.uncurry, F, ite_eq_right_iff,
        Classical.not_imp] at hs
      exact ⟨(m, Int.toNat (k + m)), Prod.ext (by dsimp [emb]; omega) rfl⟩
  rw [hbij, hF.1.tsum_prod' hF.2.1]
  refine tsum_congr fun k ↦ ?_
  rw [gFourierCoeff, smul_tsum_eq _ (summable_gFourierCoeff_term hφ k)]
  exact tsum_congr fun m ↦ by dsimp only [Function.uncurry, F]; split_ifs <;> simp

private lemma transposeOp_gFourierCoeff_neg (hφ : Summable fun m ↦ ‖φ m‖) (k : ℤ) :
    transposeOp (gFourierCoeff φ (-k)) = conjOp (gFourierCoeff φ k) := by
  rw [transposeOp_def]; congr 1
  rw [gFourierCoeff, tsum_adjoint_clm (summable_gFourierCoeff_term hφ (-k)), gFourierCoeff]
  have hshift : ∀ a : ℕ, (∑' m : ℕ, (if 0 ≤ -(a : ℤ) + m then
      φ m ∘L (φ (Int.toNat (-(a : ℤ) + m))).adjoint else 0).adjoint) =
      ∑' n : ℕ, if 0 ≤ (a : ℤ) + n then φ n ∘L (φ (Int.toNat ((a : ℤ) + n))).adjoint else 0 := by
    intro a
    rw [tsum_shift_nat _ a fun m hm ↦ by simp [show ¬(0 ≤ -(a : ℤ) + m) by omega]]
    refine tsum_congr fun n ↦ ?_
    have h1 : 0 ≤ -(a : ℤ) + (n + a : ℕ) := by omega
    have h2 : 0 ≤ (a : ℤ) + n := by omega
    have hn1 : Int.toNat (-(a : ℤ) + (n + a : ℕ)) = n := by omega
    have hn2 : Int.toNat ((a : ℤ) + n) = n + a := by omega
    simp only [h1, h2, ↓reduceIte, hn1, hn2, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hk; exact hshift a
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (neg_pos.mpr hk))
    have hk' : k = -(a : ℤ) := by omega
    subst hk'; simp only [neg_neg]
    have h2 := congrArg ContinuousLinearMap.adjoint (hshift a)
    rw [tsum_adjoint_clm (summable_gFourierCoeff_term hφ a),
      ← tsum_adjoint_clm (summable_gFourierCoeff_term hφ (-(a : ℤ))),
      ContinuousLinearMap.adjoint_adjoint] at h2
    exact h2.symm

private lemma norm_zBlock_le (hψ : Summable fun k ↦ ‖ψ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (k j : ℕ) :
    ‖zBlock ψ φ k j‖ ≤ (∑' n, ‖ψ n‖) * (∑' r : ℤ, ‖gFourierCoeff φ r‖) := by
  have hg := summable_norm_gFourierCoeff hφ
  have hbd : ∀ l : ℕ, ‖conjOp (ψ l) ∘L conjOp (gFourierCoeff φ ((l + j : ℤ) - k))‖ ≤
      ‖ψ l‖ * (∑' r : ℤ, ‖gFourierCoeff φ r‖) := fun l ↦
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [norm_conjOp, norm_conjOp]
      exact mul_le_mul_of_nonneg_left (hg.le_tsum _ fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
  have hs := (hψ.mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  exact (norm_tsum_le_tsum_norm hs).trans <|
    (Summable.tsum_le_tsum hbd hs (hψ.mul_right _)).trans_eq tsum_mul_right

/-- Uniform operator-norm bound on `tBlockFactored ψ φ l j`. -/
theorem norm_tBlockFactored_le (hψ : Summable fun k ↦ ‖ψ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (l j : ℕ) :
    ‖tBlockFactored ψ φ l j‖ ≤
      (∑' n, ‖ψ n‖) * ((∑' n, ‖ψ n‖) * (∑' r : ℤ, ‖gFourierCoeff φ r‖)) := by
  let Cz : ℝ := (∑' n, ‖ψ n‖) * (∑' r : ℤ, ‖gFourierCoeff φ r‖)
  have hcol := (summable_psiBlock_col hψ l).mul_right Cz
  have hbd : ∀ k, ‖transposeOp (psiBlock ψ k l) ∘L zBlock ψ φ k j‖ ≤ ‖psiBlock ψ k l‖ * Cz :=
    fun k ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [norm_transposeOp]
      exact mul_le_mul_of_nonneg_left (norm_zBlock_le hψ hφ k j) (norm_nonneg _))
  have hs := hcol.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  have hsc : ∑' k, ‖psiBlock ψ k l‖ = ∑' n, ‖ψ n‖ := by
    rw [tsum_shift_nat _ l fun k hk ↦ by rw [psiBlock_of_lt hk]; simp]
    exact tsum_congr fun _ ↦ by simp
  exact (norm_tsum_le_tsum_norm hs).trans <|
    (Summable.tsum_le_tsum hbd hs hcol).trans_eq (by rw [tsum_mul_right, hsc])

/-- Fourier integral representation of `tBlockFactored ψ φ l j` as the `(l, j)` Fourier block of
`transposeOp ((causalSeries φ x ∘L (causalSeries φ x)†) ∘L`
`(causalSeries ψ x)† ∘L causalSeries ψ x)`. -/
theorem tBlockFactored_eq_integral_transpose_g_comp (hψ : Summable fun k ↦ ‖ψ k‖)
    (hφ : Summable fun m ↦ ‖φ m‖) (l j : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ • ∫ x in (-Real.pi)..Real.pi,
      cexp (I * x * ((j : ℤ) - (l : ℤ))) •
        transposeOp ((causalSeries φ x ∘L (causalSeries φ x).adjoint) ∘L
          (causalSeries ψ x).adjoint ∘L causalSeries ψ x) = tBlockFactored ψ φ l j := by
  classical
  have hg := summable_norm_gFourierCoeff hφ
  let T : ℤ × (ℕ × ℕ) → HOp ι := fun q ↦
    transposeOp (ψ q.2.2) ∘L conjOp (ψ q.2.1) ∘L transposeOp (gFourierCoeff φ q.1)
  have hp : Summable fun p : ℕ × ℕ ↦ ‖(ψ p.1).adjoint ∘L ψ p.2‖ :=
    (hψ.mul_of_nonneg hψ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun _ ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)
  have hnt : Summable fun q ↦ ‖T q‖ :=
    (hg.mul_of_nonneg hp (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun q ↦ by
        rw [show T q = transposeOp (gFourierCoeff φ q.1 ∘L (ψ q.2.1).adjoint ∘L ψ q.2.2) by
          simp [T, ContinuousLinearMap.comp_assoc], norm_transposeOp]
        exact ContinuousLinearMap.opNorm_comp_le _ _
  let idx : ℤ × (ℕ × ℕ) → ℤ := fun q ↦ (j : ℤ) - l + q.1 + q.2.1 - q.2.2
  have hexp : ∀ x : ℝ, cexp (I * x * ((j : ℤ) - (l : ℤ))) •
      transposeOp ((causalSeries φ x ∘L (causalSeries φ x).adjoint) ∘L
        (causalSeries ψ x).adjoint ∘L causalSeries ψ x) =
      ∑' q : ℤ × (ℕ × ℕ), cexp (I * x * idx q) • T q := fun x ↦ by
    have h1 : Summable fun r : ℤ ↦ ‖cexp (I * x * r) • gFourierCoeff φ r‖ := by
      simpa [norm_exp_mul_I_smul] using hg
    have h2 : Summable fun p : ℕ × ℕ ↦
        ‖cexp (I * x * ((p.1 : ℤ) - (p.2 : ℤ))) • ((ψ p.1).adjoint ∘L ψ p.2)‖ :=
      hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
        rw [← Int.cast_sub]; exact (norm_exp_mul_I_smul x ((p.1 : ℤ) - p.2) _).le
    have hsc := summable_mul_of_summable_norm h1 h2
    rw [causalSeries_comp_adjoint_eq hφ x, causalSeries_adjoint_comp_causalSeries hψ x]
    change cexp _ • transposeOp ((∑' r, _) * (∑' p, _)) = _
    rw [tsum_mul_tsum_of_summable_norm h1 h2, transposeOp_tsum hsc,
      smul_tsum_eq _ (summable_transposeOp hsc)]
    refine tsum_congr fun q ↦ ?_
    change cexp _ • transposeOp ((_ • gFourierCoeff φ q.1) ∘L
      (_ • ((ψ q.2.1).adjoint ∘L ψ q.2.2))) = _
    simp only [T, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, transposeOp_smul,
      transposeOp_comp, transposeOp_adjoint, ContinuousLinearMap.comp_assoc, smul_smul, ← exp_add]
    congr 1; congr 1; dsimp [idx]; push_cast; ring
  simp_rw [hexp]; rw [integral_tsum_exp_mul_I_smul idx T hnt]
  let emb : ℕ × ℕ → ℤ × (ℕ × ℕ) := fun p ↦ ((l + p.2 : ℤ) - (p.1 + j), p)
  have hemb : Function.Injective emb := fun _ _ h ↦ (Prod.ext_iff.mp h).2
  let G : ℕ → ℕ → HOp ι := fun s m ↦
    transposeOp (ψ s) ∘L conjOp (ψ m) ∘L conjOp (gFourierCoeff φ ((m + j : ℤ) - (l + s)))
  have hcol : (∑' q : ℤ × (ℕ × ℕ), if idx q = 0 then T q else 0) = ∑' p : ℕ × ℕ, G p.2 p.1 := by
    rw [← hemb.tsum_eq]
    · refine tsum_congr fun p ↦ ?_
      have h0 : idx (emb p) = 0 := by dsimp [idx, emb]; omega
      simp only [h0, ↓reduceIte, T, G, emb]
      rw [show (l + p.2 : ℤ) - (p.1 + j : ℤ) = -((p.1 + j : ℤ) - (l + p.2 : ℤ)) by ring,
        transposeOp_gFourierCoeff_neg hφ]
    · rintro ⟨r, m, s⟩ hs
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hs
      have heq : (j : ℤ) - l + r + m - s = 0 := hs.1
      exact ⟨(m, s), Prod.ext (by dsimp [emb]; omega) rfl⟩
  rw [hcol]
  have hf := prod_tsum_facts ((hψ.mul_of_nonneg hψ (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)).mul_right (∑' r : ℤ, ‖gFourierCoeff φ r‖)) (f := G) fun ⟨s, m⟩ ↦ by
      dsimp only [G]
      calc ‖transposeOp (ψ s) ∘L conjOp (ψ m) ∘L
              conjOp (gFourierCoeff φ ((m + j : ℤ) - (l + s)))‖
          ≤ ‖ψ s‖ * (‖ψ m‖ * ‖gFourierCoeff φ ((m + j : ℤ) - (l + s))‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
              rw [norm_transposeOp]
              exact mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)) (norm_nonneg _)
        _ ≤ ‖ψ s‖ * ‖ψ m‖ * (∑' r : ℤ, ‖gFourierCoeff φ r‖) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (hg.le_tsum _ fun _ _ ↦ norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  change (∑' p : ℕ × ℕ, Function.uncurry G p) = _
  rw [hf.1.tsum_prod' hf.2.1, tBlockFactored]; symm
  rw [tsum_shift_nat _ l fun k hk ↦ by rw [psiBlock_of_lt hk]; simp]
  refine tsum_congr fun s ↦ ?_
  have hzs : Summable fun m : ℕ ↦
      conjOp (ψ m) ∘L conjOp (gFourierCoeff φ ((m + j : ℤ) - (s + l : ℕ))) :=
    (hψ.mul_right (∑' r : ℤ, ‖gFourierCoeff φ r‖)).of_norm_bounded fun m ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [norm_conjOp, norm_conjOp]
        exact mul_le_mul_of_nonneg_left (hg.le_tsum _ fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
  rw [psiBlock_of_le (Nat.le_add_left l s), Nat.add_sub_cancel, zBlock, comp_tsum_clm _ hzs]
  exact tsum_congr fun _ ↦ by dsimp only [Function.uncurry, G]; simp [Nat.cast_add, add_comm]

/-- Bridge to `tBlock`: under the a.e. canonical factorizations of `g` and `pInv` on `(-π, π]`,
`tBlockFactored ψ φ l j` coincides with `tBlock d τ g pInv l j`. -/
theorem tBlockFactored_eq_tBlock {d τ : ℕ} {g pInv : ℝ → HOp ι}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (hg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      g ω = causalSeries φ ω ∘L (causalSeries φ ω).adjoint)
    (hpInv : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω = (causalSeries ψ ω).adjoint ∘L causalSeries ψ ω)
    (l j : ℕ) :
    tBlockFactored ψ φ l j = tBlock d τ g pInv l j := by
  rw [tBlock_def, ← tBlockFactored_eq_integral_transpose_g_comp hψ hφ l j]
  congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  filter_upwards [hg, hpInv] with ω hgω hpω
  rw [← hpω, ← hgω, ContinuousLinearMap.comp_smul, transposeOp_smul, smul_smul]

/-- Factorization `P_τ⁻¹ T_τ a^τ = \overline{Θ}_τ Z_τ a^τ`. -/
theorem pInvAction_tAction_eq_thetaBarAction_zAction (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖) (ha : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0) (l : ℕ) :
    pInvAction θ (tAction ψ φ a_tau) l = thetaBarAction θ (zAction ψ φ a_tau) l := by
  let Cz : ℝ := (∑' n, ‖ψ n‖) * (∑' r : ℤ, ‖gFourierCoeff φ r‖)
  have hCz : 0 ≤ Cz := mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)
    (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hpInv_sum := summable_norm_pInvBlockFactored hθ l
  have hG := prod_tsum_facts
    ((hpInv_sum.mul_of_nonneg ha (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right
      ((∑' n, ‖ψ n‖) * Cz))
    (f := fun j m ↦ pInvBlockFactored θ l j (tBlockFactored ψ φ j m (a_tau m))) fun ⟨j, m⟩ ↦
      (norm_op_op_vec_le _ _ _).trans <| by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left (norm_tBlockFactored_le hψ hφ j m)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hmap : ∀ j, pInvBlockFactored θ l j (tAction ψ φ a_tau j) =
      ∑' m, pInvBlockFactored θ l j (tBlockFactored ψ φ j m (a_tau m)) := fun j ↦
    (pInvBlockFactored θ l j).map_tsum ((ha.mul_left ((∑' n, ‖ψ n‖) * Cz)).of_norm_bounded
      fun m ↦ (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_tBlockFactored_le hψ hφ j m) (norm_nonneg _)))
  rw [pInvAction]; simp_rw [hmap]; rw [← hG.1.tsum_comm' hG.2.1 hG.2.2.1]
  have hblk : ∀ m : ℕ, (∑' j : ℕ, pInvBlockFactored θ l j (tBlockFactored ψ φ j m (a_tau m))) =
      ∑ r ∈ Finset.range (l + 1), conjOp (θ (l - r)) (zBlock ψ φ r m (a_tau m)) := fun m ↦ by
    have hcomp := pInvBlockFactored_comp_psiTranspose hψ hθ hψθ
      (fun k ↦ zBlock ψ φ k m) Cz hCz (fun k ↦ norm_zBlock_le hψ hφ k m) l
    have heq := congrArg (fun T : HOp ι ↦ T (a_tau m)) hcomp.2
    rw [tsum_apply_clm hcomp.1 (a_tau m)] at heq
    change (∑' j : ℕ, (pInvBlockFactored θ l j ∘L
      (∑' k : ℕ, transposeOp (psiBlock ψ k j) ∘L zBlock ψ φ k m)) (a_tau m)) = _
    rw [heq, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hr; simp [thetaBlock_of_le hr]
  simp_rw [hblk]
  rw [Summable.tsum_finsetSum fun r _ ↦
    (ha.mul_left (‖θ (l - r)‖ * Cz)).of_norm_bounded fun m ↦
      (norm_op_op_vec_le _ _ _).trans <| by
        rw [norm_conjOp]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_zBlock_le hψ hφ r m) (norm_nonneg _)) (norm_nonneg _)]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [zAction, (conjOp (θ (l - r))).map_tsum ((ha.mul_left Cz).of_norm_bounded fun m ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_zBlock_le hψ hφ r m) (norm_nonneg _)))]

end Lemma42AndRemark42

end Papers.arxiv_2401_08642
