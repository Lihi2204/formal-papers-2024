module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Denis Sidorov, "A note on spectral theory of integral-functional Volterra operators",
arXiv:2404.07041, https://arxiv.org/abs/2404.07041. Original paper copyright (c) 2024
Denis Sidorov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integral-Functional Volterra Operators: Foundations and Classical Volterra Spectrum

This module defines the symmetric Volterra integration wedge, the pointwise integral-functional
Volterra operator `Papers.arxiv_2404_07041.volterraFunctionalApply`, and the corresponding bounded
linear operator `Papers.arxiv_2404_07041.volterraFunctionalCLM` on $C([-T, T], \mathbb{k})$ for
`RCLike 𝕜`, together with domain and solvability witnesses and the spectral characterization of the
conventional Volterra case ($a \equiv 0$).

## Main declarations

* `Papers.arxiv_2404_07041.volterraWedge`, `Papers.arxiv_2404_07041.volterraWedge_def`,
  `Papers.arxiv_2404_07041.mem_volterraWedge`, `Papers.arxiv_2404_07041.volterraWedge_subset_prod`,
  `Papers.arxiv_2404_07041.isCompact_volterraWedge`.
* `Papers.arxiv_2404_07041.exists_mem_volterraWedge_not_le`,
  `Papers.arxiv_2404_07041.volterraIntegral_ne_of_eqOn_lowerTriangle`.
* `Papers.arxiv_2404_07041.volterraFunctionalApply`,
  `Papers.arxiv_2404_07041.volterraFunctionalApply_def`,
  `Papers.arxiv_2404_07041.volterraFunctionalApply_apply`,
  `Papers.arxiv_2404_07041.volterraFunctionalApply_zero`,
  `Papers.arxiv_2404_07041.volterraFunctionalApply_add`,
  `Papers.arxiv_2404_07041.volterraFunctionalApply_smul`.
* `Papers.arxiv_2404_07041.continuousOn_volterraIntegral_symm`.
* `Papers.arxiv_2404_07041.mul_mem_Icc_neg_self`,
  `Papers.arxiv_2404_07041.volterraFunctionalCLM`,
  `Papers.arxiv_2404_07041.volterraFunctionalCLM_apply`,
  `Papers.arxiv_2404_07041.volterraFunctionalCLM_apply_of_continuousOn`,
  `Papers.arxiv_2404_07041.volterraFunctionalCLM_zero_kernel_zero_coeff`,
  `Papers.arxiv_2404_07041.norm_volterraFunctionalCLM_le`,
  `Papers.arxiv_2404_07041.volterraFunctionalCLM_hasEigenvalue_iff`.
* `Papers.arxiv_2404_07041.not_exists_sol_eq6_lambda_one_at_zero`.
* `Papers.arxiv_2404_07041.not_hasEigenvalue_volterraFunctionalCLM_zero_of_ne_zero`,
  `Papers.arxiv_2404_07041.mem_resolventSet_volterraFunctionalCLM_zero_of_ne_zero`,
  `Papers.arxiv_2404_07041.zero_mem_spectrum_volterraFunctionalCLM_zero`,
  `Papers.arxiv_2404_07041.spectrum_volterraFunctionalCLM_zero_eq`.

## Source correspondence

* `templateArxiv.tex`, lines 79–89 (eq. (1)):
  `Papers.arxiv_2404_07041.volterraWedge`, `Papers.arxiv_2404_07041.volterraFunctionalApply`,
  `Papers.arxiv_2404_07041.continuousOn_volterraIntegral_symm`,
  `Papers.arxiv_2404_07041.volterraFunctionalCLM`,
  `Papers.arxiv_2404_07041.norm_volterraFunctionalCLM_le`.
* `templateArxiv.tex`, lines 90–93 (eigenvalue definition):
  `Papers.arxiv_2404_07041.volterraFunctionalCLM_hasEigenvalue_iff`.
* `templateArxiv.tex`, lines 95–97 (conventional Volterra case):
  `Papers.arxiv_2404_07041.not_hasEigenvalue_volterraFunctionalCLM_zero_of_ne_zero`,
  `Papers.arxiv_2404_07041.mem_resolventSet_volterraFunctionalCLM_zero_of_ne_zero`,
  `Papers.arxiv_2404_07041.zero_mem_spectrum_volterraFunctionalCLM_zero`,
  `Papers.arxiv_2404_07041.spectrum_volterraFunctionalCLM_zero_eq`.
* `templateArxiv.tex`, lines 173–178 (eq. (6)):
  `Papers.arxiv_2404_07041.not_exists_sol_eq6_lambda_one_at_zero`.
-/

@[expose] public section

open Set Filter intervalIntegral MeasureTheory
open scoped Topology

namespace Papers.arxiv_2404_07041

/-! ### 1. Symmetric Volterra Wedge and Domain Discrepancy -/

section Wedge

/-- The symmetric Volterra integration domain
`{(t, s) ∈ ℝ × ℝ | t ∈ [-T, T] ∧ s ∈ uIcc 0 t}` over which `∫ s in 0..t, K t s * x s`
evaluates the kernel `K`. -/
def volterraWedge (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-T) T ∧ p.2 ∈ uIcc 0 p.1}

/-- Definitional equality for `MeasureTheory.volterraWedge`. -/
theorem volterraWedge_def (T : ℝ) :
    volterraWedge T = {p : ℝ × ℝ | p.1 ∈ Icc (-T) T ∧ p.2 ∈ uIcc 0 p.1} := rfl

/-- Membership characterization for `MeasureTheory.volterraWedge`. -/
theorem mem_volterraWedge {T : ℝ} {p : ℝ × ℝ} :
    p ∈ volterraWedge T ↔ p.1 ∈ Icc (-T) T ∧ p.2 ∈ uIcc 0 p.1 := Iff.rfl

/-- The symmetric Volterra wedge `volterraWedge T` is contained in `[-T, T] × [-T, T]`. -/
theorem volterraWedge_subset_prod (T : ℝ) :
    volterraWedge T ⊆ Icc (-T) T ×ˢ Icc (-T) T := by
  intro p hp
  have hT : 0 ≤ T := by linarith [hp.1.1, hp.1.2]
  exact ⟨hp.1, uIcc_subset_Icc ⟨neg_nonpos.mpr hT, hT⟩ hp.1 hp.2⟩

/-- The symmetric Volterra wedge `volterraWedge T` is compact in `ℝ × ℝ`. -/
theorem isCompact_volterraWedge (T : ℝ) : IsCompact (volterraWedge T) := by
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ (volterraWedge_subset_prod T)
  have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc (-T) T} := isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | min 0 p.1 ≤ p.2} :=
    isClosed_le (continuous_const.min continuous_fst) continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.2 ≤ max 0 p.1} :=
    isClosed_le continuous_snd (continuous_const.max continuous_fst)
  have heq : volterraWedge T =
      {p : ℝ × ℝ | p.1 ∈ Icc (-T) T} ∩
        ({p : ℝ × ℝ | min 0 p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ max 0 p.1}) := by
    ext p
    change (p.1 ∈ Icc (-T) T ∧ p.2 ∈ Icc (0 ⊓ p.1) (0 ⊔ p.1)) ↔ _
    simp [Set.mem_Icc, and_assoc]
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- For `0 < T`, `volterraWedge T` contains points `(t, s)` violating `s ≤ t`, namely `(-T, 0)`. -/
theorem exists_mem_volterraWedge_not_le {T : ℝ} (hT : 0 < T) :
    ∃ p ∈ volterraWedge T, ¬ p.2 ≤ p.1 := by
  refine ⟨(-T, 0), ⟨⟨le_rfl, by linarith⟩, ?_⟩, by linarith⟩
  rw [uIcc_of_ge (neg_nonpos.mpr hT.le)]
  exact ⟨neg_nonpos.mpr hT.le, le_rfl⟩

/-- Two globally continuous kernels agreeing everywhere on the lower triangle `{(t, s) | s ≤ t}`
can yield different Volterra integrals at `t = -1`. -/
theorem volterraIntegral_ne_of_eqOn_lowerTriangle :
    ∃ K₁ K₂ : ℝ → ℝ → ℝ,
      Continuous K₁.uncurry ∧ Continuous K₂.uncurry ∧
      EqOn K₁.uncurry K₂.uncurry {p : ℝ × ℝ | p.2 ≤ p.1} ∧
      (∫ s in (0 : ℝ)..(-1), K₁ (-1) s * 1) ≠ ∫ s in (0 : ℝ)..(-1), K₂ (-1) s * 1 := by
  refine ⟨fun _ _ ↦ 0, fun t s ↦ max 0 (s - t), continuous_const, ?_, fun p hp ↦ ?_, ?_⟩
  · exact continuous_const.max (continuous_snd.sub continuous_fst)
  · simp [Function.uncurry, sub_nonpos.mpr hp]
  · have h1 : (∫ s in (0 : ℝ)..(-1), (0 : ℝ) * 1) = 0 := by simp
    have hcongr : (∫ s in (0 : ℝ)..(-1), max (0 : ℝ) (s - (-1)) * 1) =
        ∫ s in (0 : ℝ)..(-1), (s + 1) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 0)] at hs
      have hnonneg : 0 ≤ s + 1 := by linarith [hs.1]
      rw [mul_one, show s - (-1 : ℝ) = s + 1 by ring, max_eq_right hnonneg]
    have h2 : (∫ s in (0 : ℝ)..(-1), max (0 : ℝ) (s - (-1)) * 1) = -(1 / 2 : ℝ) := by
      rw [hcongr, intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
      norm_num
    rw [h1, h2]
    norm_num

end Wedge

/-! ### 2. Pointwise Integral-Functional Operator and Parametric Continuity -/

section Pointwise

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Pointwise evaluation of the integral-functional Volterra operator
`(A x)(t) = ∫ s in 0..t, K t s * x s + a t * x (α * t)`. -/
noncomputable def volterraFunctionalApply (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α : ℝ)
    (x : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  (∫ s in (0 : ℝ)..t, K t s * x s) + a t * x (α * t)

/-- Function-level definitional equality for `MeasureTheory.volterraFunctionalApply`. -/
theorem volterraFunctionalApply_def (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α : ℝ) (x : ℝ → 𝕜) :
    volterraFunctionalApply K a α x =
      fun t ↦ (∫ s in (0 : ℝ)..t, K t s * x s) + a t * x (α * t) := rfl

@[simp, grind =]
theorem volterraFunctionalApply_apply (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α : ℝ)
    (x : ℝ → 𝕜) (t : ℝ) :
    volterraFunctionalApply K a α x t =
      (∫ s in (0 : ℝ)..t, K t s * x s) + a t * x (α * t) := rfl

/-- Applying `MeasureTheory.volterraFunctionalApply` to the zero function gives `0`. -/
theorem volterraFunctionalApply_zero (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α t : ℝ) :
    volterraFunctionalApply K a α 0 t = 0 := by
  simp

/-- Additivity of `MeasureTheory.volterraFunctionalApply` under interval integrability. -/
theorem volterraFunctionalApply_add {K : ℝ → ℝ → 𝕜} (a : ℝ → 𝕜) (α : ℝ) {x y : ℝ → 𝕜} {t : ℝ}
    (hx : IntervalIntegrable (fun s ↦ K t s * x s) volume 0 t)
    (hy : IntervalIntegrable (fun s ↦ K t s * y s) volume 0 t) :
    volterraFunctionalApply K a α (x + y) t =
      volterraFunctionalApply K a α x t + volterraFunctionalApply K a α y t := by
  simp only [volterraFunctionalApply_apply, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add hx hy]
  ring

/-- Scalar-multiplication equivariance of `MeasureTheory.volterraFunctionalApply`. -/
theorem volterraFunctionalApply_smul (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α : ℝ) (c : 𝕜)
    (x : ℝ → 𝕜) (t : ℝ) :
    volterraFunctionalApply K a α (c • x) t = c • volterraFunctionalApply K a α x t := by
  have hmul : (fun s ↦ K t s * (c • x) s) = fun s ↦ c • (K t s * x s) := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [volterraFunctionalApply_apply, volterraFunctionalApply_apply, hmul,
    intervalIntegral.integral_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

end Pointwise

/-- Continuity on `[-T, T]` of `t ↦ ∫ s in 0..t, K t s * x s` when `0 ≤ T`, `K` is jointly
continuous on `[-T, T] × [-T, T]`, and `x` is continuous on `[-T, T]`. -/
theorem continuousOn_volterraIntegral_symm {𝕜 : Type*} [NormedRing 𝕜] [NormedSpace ℝ 𝕜]
    {K : ℝ → ℝ → 𝕜} {T : ℝ} (hT : 0 ≤ T)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    {x : ℝ → 𝕜} (hx : ContinuousOn x (Icc (-T) T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, K t s * x s) (Icc (-T) T) := by
  have hTT : -T ≤ T := neg_le_self hT
  let proj := Set.projIcc (-T) T hTT
  let G : ℝ → ℝ → 𝕜 := fun t s ↦ K (proj t) (proj s) * x (proj s)
  have hproj_fst : Continuous fun p : ℝ × ℝ ↦ (proj p.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hproj_snd : Continuous fun p : ℝ × ℝ ↦ (proj p.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  have hK_cont : Continuous fun p : ℝ × ℝ ↦ K (proj p.1) (proj p.2) :=
    hK.comp_continuous (hproj_fst.prodMk hproj_snd) fun p ↦ ⟨(proj p.1).2, (proj p.2).2⟩
  have hx_cont : Continuous fun p : ℝ × ℝ ↦ x (proj p.2) :=
    hx.comp_continuous hproj_snd fun p ↦ (proj p.2).2
  have hG : Continuous G.uncurry := hK_cont.mul hx_cont
  have hint_cont : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, G t s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG continuous_id
  refine hint_cont.continuousOn.congr fun t ht ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hs_mem : s ∈ Icc (-T) T := uIcc_subset_Icc h0 ht hs
  simp [G, proj, Set.projIcc_of_mem hTT ht, Set.projIcc_of_mem hTT hs_mem]

/-! ### 3. Bounded Linear Operator on `C([-T, T], 𝕜)` and Eigenvalue Characterization -/

section BoundedOperator

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If `0 ≤ α ≤ 1` and `t ∈ [-T, T]`, then `α * t ∈ [-T, T]`. -/
theorem mul_mem_Icc_neg_self {T α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ht : t ∈ Icc (-T) T) : α * t ∈ Icc (-T) T := by
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  have habs : |α * t| ≤ T := by
    rw [abs_mul, abs_of_nonneg hα0]
    exact (mul_le_of_le_one_left (abs_nonneg t) hα1).trans (abs_le.mpr ht)
  exact abs_le.mp habs

private lemma norm_volterraFunctionalApply_ext_le {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {α T M A : ℝ}
    (hT : 0 ≤ T)
    (hKM : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, ‖K t s‖ ≤ M)
    (haA : ∀ t ∈ Icc (-T) T, ‖a t‖ ≤ A)
    (x : C(Icc (-T) T, 𝕜)) (t : Icc (-T) T) :
    ‖volterraFunctionalApply K a α (fun s ↦ x (Set.projIcc (-T) T (neg_le_self hT) s)) t‖ ≤
      (M * T + A) * ‖x‖ := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hM0 : 0 ≤ M := (norm_nonneg (K 0 0)).trans (hKM 0 h0 0 h0)
  let proj := Set.projIcc (-T) T (neg_le_self hT)
  have hint : ‖∫ s in (0 : ℝ)..(t : ℝ), K t s * x (proj s)‖ ≤ (M * ‖x‖) * |(t : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_mem : s ∈ Icc (-T) T := uIcc_subset_Icc h0 t.2 (uIoc_subset_uIcc hs)
    calc ‖K t s * x (proj s)‖
        = ‖K t s‖ * ‖x (proj s)‖ := norm_mul _ _
      _ ≤ M * ‖x‖ := mul_le_mul (hKM t.1 t.2 s hs_mem) (x.norm_coe_le_norm (proj s))
          (norm_nonneg _) hM0
  have hintT : ‖∫ s in (0 : ℝ)..(t : ℝ), K t s * x (proj s)‖ ≤ M * T * ‖x‖ := by
    have ht_abs : |(t : ℝ) - 0| ≤ T := by
      rw [sub_zero]
      exact abs_le.mpr t.2
    calc ‖∫ s in (0 : ℝ)..(t : ℝ), K t s * x (proj s)‖
        ≤ (M * ‖x‖) * |(t : ℝ) - 0| := hint
      _ ≤ (M * ‖x‖) * T := mul_le_mul_of_nonneg_left ht_abs (mul_nonneg hM0 (norm_nonneg x))
      _ = M * T * ‖x‖ := by ring
  have hterm : ‖a t * x (proj (α * t))‖ ≤ A * ‖x‖ := by
    calc ‖a t * x (proj (α * t))‖
        = ‖a t‖ * ‖x (proj (α * t))‖ := norm_mul _ _
      _ ≤ A * ‖x‖ := mul_le_mul (haA t.1 t.2) (x.norm_coe_le_norm _) (norm_nonneg _)
          ((norm_nonneg (a 0)).trans (haA 0 h0))
  calc ‖volterraFunctionalApply K a α (fun s ↦ x (proj s)) t‖
      ≤ ‖∫ s in (0 : ℝ)..(t : ℝ), K t s * x (proj s)‖ + ‖a t * x (proj (α * t))‖ :=
        norm_add_le _ _
    _ ≤ M * T * ‖x‖ + A * ‖x‖ := add_le_add hintT hterm
    _ = (M * T + A) * ‖x‖ := by ring

private lemma volterraFunctionalCLM_map_add_aux {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {α T : ℝ}
    (hT : 0 ≤ T) (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    (x y : C(Icc (-T) T, 𝕜)) (t : Icc (-T) T) :
    volterraFunctionalApply K a α (fun s ↦ (x + y) (Set.projIcc (-T) T (neg_le_self hT) s)) t =
      volterraFunctionalApply K a α (fun s ↦ x (Set.projIcc (-T) T (neg_le_self hT) s)) t +
        volterraFunctionalApply K a α (fun s ↦ y (Set.projIcc (-T) T (neg_le_self hT) s)) t := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hsub : uIcc 0 (t : ℝ) ⊆ Icc (-T) T := uIcc_subset_Icc h0 t.2
  have hKt : ContinuousOn (K t) (uIcc 0 (t : ℝ)) :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨t.2, hs⟩).mono hsub
  let extX : ℝ → 𝕜 := fun s ↦ x (Set.projIcc (-T) T (neg_le_self hT) s)
  let extY : ℝ → 𝕜 := fun s ↦ y (Set.projIcc (-T) T (neg_le_self hT) s)
  have hix : IntervalIntegrable (fun s ↦ K t s * extX s) volume 0 t :=
    (hKt.mul (x.continuous.comp continuous_projIcc).continuousOn).intervalIntegrable
  have hiy : IntervalIntegrable (fun s ↦ K t s * extY s) volume 0 t :=
    (hKt.mul (y.continuous.comp continuous_projIcc).continuousOn).intervalIntegrable
  change volterraFunctionalApply K a α (extX + extY) t =
    volterraFunctionalApply K a α extX t + volterraFunctionalApply K a α extY t
  exact volterraFunctionalApply_add a α hix hiy

private lemma volterraFunctionalCLM_map_smul_aux {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {α T : ℝ}
    (hT : 0 ≤ T) (c : 𝕜) (x : C(Icc (-T) T, 𝕜)) (t : Icc (-T) T) :
    volterraFunctionalApply K a α (fun s ↦ (c • x) (Set.projIcc (-T) T (neg_le_self hT) s)) t =
      c * volterraFunctionalApply K a α
        (fun s ↦ x (Set.projIcc (-T) T (neg_le_self hT) s)) t := by
  let extX : ℝ → 𝕜 := fun s ↦ x (Set.projIcc (-T) T (neg_le_self hT) s)
  change volterraFunctionalApply K a α (c • extX) t =
    c • volterraFunctionalApply K a α extX t
  exact volterraFunctionalApply_smul K a α c extX t

/-- The integral-functional Volterra operator
`(A x)(t) = ∫ s in 0..t, K t s * x s + a t * x (α * t)` as a bounded `𝕜`-linear operator
`C(Icc (-T) T, 𝕜) →L[𝕜] C(Icc (-T) T, 𝕜)`. -/
noncomputable def volterraFunctionalCLM (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α T : ℝ)
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    (ha : ContinuousOn a (Icc (-T) T)) :
    C(Icc (-T) T, 𝕜) →L[𝕜] C(Icc (-T) T, 𝕜) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun x ↦
        ⟨fun t ↦
            (∫ s in (0 : ℝ)..(t : ℝ), K t s * x (Set.projIcc (-T) T (neg_le_self hT) s)) +
              a t * x ⟨α * t, mul_mem_Icc_neg_self hα0 hα1 t.2⟩,
          by
            have hint : Continuous fun t : Icc (-T) T ↦
                ∫ s in (0 : ℝ)..(t : ℝ), K t s * x (Set.projIcc (-T) T (neg_le_self hT) s) :=
              (continuousOn_volterraIntegral_symm hT hK
                (x.continuous.comp continuous_projIcc).continuousOn).domRestrict
            have hmul_cont : Continuous fun t : Icc (-T) T ↦
                (⟨α * t, mul_mem_Icc_neg_self hα0 hα1 t.2⟩ : Icc (-T) T) :=
              (continuous_const.mul continuous_subtype_val).subtype_mk _
            exact hint.add (ha.domRestrict.mul (x.continuous.comp hmul_cont))⟩
      map_add' := fun x y ↦ by
        ext t
        have h := volterraFunctionalCLM_map_add_aux (a := a) (α := α) hT hK x y t
        simpa [volterraFunctionalApply_apply, Set.projIcc_of_mem (neg_le_self hT)
          (mul_mem_Icc_neg_self hα0 hα1 t.2)] using h
      map_smul' := fun c x ↦ by
        ext t
        have h := volterraFunctionalCLM_map_smul_aux (K := K) (a := a) (α := α) hT c x t
        simpa [volterraFunctionalApply_apply, Set.projIcc_of_mem (neg_le_self hT)
          (mul_mem_Icc_neg_self hα0 hα1 t.2)] using h }
    (by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
      obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
      have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
      have hM0 : 0 ≤ M := (norm_nonneg (K 0 0)).trans (hM (0, 0) ⟨h0, h0⟩)
      have hA0 : 0 ≤ A := (norm_nonneg (a 0)).trans (hA 0 h0)
      refine ⟨M * T + A, fun x ↦ ?_⟩
      rw [ContinuousMap.norm_le _
        (mul_nonneg (add_nonneg (mul_nonneg hM0 hT) hA0) (norm_nonneg x))]
      intro t
      have hle := norm_volterraFunctionalApply_ext_le (K := K) (a := a) (α := α) hT
        (fun s hs r hr ↦ hM (s, r) ⟨hs, hr⟩) hA x t
      simpa [volterraFunctionalApply_apply, Set.projIcc_of_mem (neg_le_self hT)
        (mul_mem_Icc_neg_self hα0 hα1 t.2)] using hle)

@[simp, grind =]
theorem volterraFunctionalCLM_apply (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α T : ℝ)
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    (ha : ContinuousOn a (Icc (-T) T))
    (x : C(Icc (-T) T, 𝕜)) (t : Icc (-T) T) :
    volterraFunctionalCLM K a α T hT hα0 hα1 hK ha x t =
      (∫ s in (0 : ℝ)..(t : ℝ), K t s * x (Set.projIcc (-T) T (neg_le_self hT) s)) +
        a t * x ⟨α * t, mul_mem_Icc_neg_self hα0 hα1 t.2⟩ := rfl

/-- On a function `u : ℝ → 𝕜` continuous on `[-T, T]`, `MeasureTheory.volterraFunctionalCLM`
matches `MeasureTheory.volterraFunctionalApply`. -/
theorem volterraFunctionalCLM_apply_of_continuousOn (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α T : ℝ)
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    (ha : ContinuousOn a (Icc (-T) T))
    {u : ℝ → 𝕜} (hu : ContinuousOn u (Icc (-T) T)) (t : Icc (-T) T) :
    volterraFunctionalCLM K a α T hT hα0 hα1 hK ha
        ⟨(Icc (-T) T).domRestrict u, hu.domRestrict⟩ t =
      volterraFunctionalApply K a α u t := by
  have hTT : -T ≤ T := neg_le_self hT
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  rw [volterraFunctionalCLM_apply, volterraFunctionalApply_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_mem : s ∈ Icc (-T) T := uIcc_subset_Icc h0 t.2 hs
  simp [Set.projIcc_of_mem hTT hs_mem]

/-- When both kernel `K` and coefficient `a` vanish, `MeasureTheory.volterraFunctionalCLM`
is the zero operator. -/
theorem volterraFunctionalCLM_zero_kernel_zero_coeff (α T : ℝ)
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {hK : ContinuousOn (0 : ℝ → ℝ → 𝕜).uncurry (Icc (-T) T ×ˢ Icc (-T) T)}
    {ha : ContinuousOn (0 : ℝ → 𝕜) (Icc (-T) T)} :
    volterraFunctionalCLM (0 : ℝ → ℝ → 𝕜) 0 α T hT hα0 hα1 hK ha = 0 := by
  ext x t
  simp

/-- Operator-norm bound `‖A‖ ≤ M * T + A_coeff` for `MeasureTheory.volterraFunctionalCLM`
whenever `‖K t s‖ ≤ M` on `[-T, T] × [-T, T]` and `‖a t‖ ≤ A_coeff` on `[-T, T]`. -/
theorem norm_volterraFunctionalCLM_le (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α T : ℝ) {M A : ℝ}
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    (ha : ContinuousOn a (Icc (-T) T))
    (hKM : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, ‖K t s‖ ≤ M)
    (haA : ∀ t ∈ Icc (-T) T, ‖a t‖ ≤ A) :
    ‖volterraFunctionalCLM K a α T hT hα0 hα1 hK ha‖ ≤ M * T + A := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  have hM0 : 0 ≤ M := (norm_nonneg (K 0 0)).trans (hKM 0 h0 0 h0)
  have hA0 : 0 ≤ A := (norm_nonneg (a 0)).trans (haA 0 h0)
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (mul_nonneg hM0 hT) hA0) fun x ↦ ?_
  rw [ContinuousMap.norm_le _ (mul_nonneg (add_nonneg (mul_nonneg hM0 hT) hA0) (norm_nonneg x))]
  intro t
  have hle := norm_volterraFunctionalApply_ext_le hT hKM haA (α := α) x t
  simpa [volterraFunctionalApply_apply, Set.projIcc_of_mem (neg_le_self hT)
    (mul_mem_Icc_neg_self hα0 hα1 t.2)] using hle

/-- A scalar `lam` is an eigenvalue of `(volterraFunctionalCLM ...).toLinearMap` if and only if
there is a nonzero continuous function `x : C(Icc (-T) T, 𝕜)` satisfying
`lam * x t = (volterraFunctionalCLM ... x) t` pointwise. -/
theorem volterraFunctionalCLM_hasEigenvalue_iff (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α T : ℝ)
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    (ha : ContinuousOn a (Icc (-T) T)) (lam : 𝕜) :
    Module.End.HasEigenvalue (volterraFunctionalCLM K a α T hT hα0 hα1 hK ha).toLinearMap lam ↔
      ∃ x : C(Icc (-T) T, 𝕜), x ≠ 0 ∧
        ∀ t : Icc (-T) T, lam * x t = volterraFunctionalCLM K a α T hT hα0 hα1 hK ha x t := by
  constructor
  · intro hlam
    obtain ⟨x, hx⟩ := hlam.exists_hasEigenvector
    refine ⟨x, hx.2, fun t ↦ ?_⟩
    have hfun := congrArg (fun f : C(Icc (-T) T, 𝕜) ↦ f t) hx.apply_eq_smul
    simpa [ContinuousMap.smul_apply, smul_eq_mul] using hfun.symm
  · rintro ⟨x, hx0, hxt⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hx0⟩
    rw [Module.End.mem_eigenspace_iff]
    ext t
    simpa [ContinuousMap.smul_apply, smul_eq_mul] using (hxt t).symm

end BoundedOperator

/-! ### 4. Obstruction at Zero for the Inhomogeneous Example and Classical Volterra Spectrum -/

/-- No function `x : ℝ → ℝ` satisfies the inhomogeneous equation `x t = ∫ s in 0..t, x s +
x (t / 2) + 2` at `t = 0`. -/
theorem not_exists_sol_eq6_lambda_one_at_zero :
    ¬ ∃ x : ℝ → ℝ, x 0 = (∫ s in (0 : ℝ)..0, x s) + x (0 / 2) + 2 := by
  rintro ⟨x, hx⟩
  simp only [intervalIntegral.integral_same, zero_div, zero_add] at hx
  linarith

section ClassicalVolterraCase

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma mem_Icc_neg_self_of_mem_Icc_zero {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    t ∈ Icc (-T) T :=
  ⟨(neg_nonpos.mpr hT).trans ht.1, ht.2⟩

private lemma neg_mem_Icc_neg_self_of_mem_Icc_zero {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) :
    -t ∈ Icc (-T) T :=
  ⟨neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hT⟩

private lemma intervalIntegral_reflect (g : ℝ → 𝕜) (t : ℝ) :
    (∫ s in (0 : ℝ)..(-t), g s) = -∫ τ in (0 : ℝ)..t, g (-τ) := by
  have h : (∫ τ in (0 : ℝ)..t, g (-τ)) = ∫ s in (-t)..0, g s := by
    simp [intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) g]
  rw [h, intervalIntegral.integral_symm 0 (-t), neg_neg]

private lemma volterraFunctionalCLM_zero_apply {K : ℝ → ℝ → 𝕜} {α T : ℝ}
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    (x : C(Icc (-T) T, 𝕜)) (t : Icc (-T) T) :
    volterraFunctionalCLM K 0 α T hT hα0 hα1 hK continuousOn_const x t =
      ∫ s in (0 : ℝ)..(t : ℝ), K t s * x (Set.projIcc (-T) T (neg_le_self hT) s) := by
  have h := volterraFunctionalCLM_apply K (0 : ℝ → 𝕜) α T hT hα0 hα1 hK continuousOn_const x t
  simpa using h

private lemma eq_zero_of_volterraFunctionalCLM_zero_eigenvector {K : ℝ → ℝ → 𝕜} {α T : ℝ}
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    {lam : 𝕜} (hlam : lam ≠ 0) {x : C(Icc (-T) T, 𝕜)}
    (hx : ∀ t : Icc (-T) T,
      lam * x t = volterraFunctionalCLM K 0 α T hT hα0 hα1 hK continuousOn_const x t) :
    x = 0 := by
  have hTT : -T ≤ T := neg_le_self hT
  let proj := Set.projIcc (-T) T hTT
  let extX : ℝ → 𝕜 := fun s ↦ x (proj s)
  have hextX : Continuous extX := x.continuous.comp continuous_projIcc
  let Kpos : ℝ → ℝ → 𝕜 →L[𝕜] 𝕜 := fun t s ↦ (lam⁻¹ * K t s) • ContinuousLinearMap.id 𝕜 𝕜
  have hKpos : ContinuousOn Kpos.uncurry (Icc 0 T ×ˢ Icc 0 T) := by
    have hKsub : ContinuousOn K.uncurry (Icc 0 T ×ˢ Icc 0 T) :=
      hK.mono (Set.prod_mono (fun _ ht ↦ mem_Icc_neg_self_of_mem_Icc_zero hT ht)
        (fun _ ht ↦ mem_Icc_neg_self_of_mem_Icc_zero hT ht))
    exact (continuousOn_const.mul hKsub).smul continuousOn_const
  have hsol_pos : IsVolterraSecondKindSolutionOn Kpos 0 T 0 extX := by
    refine ⟨hextX.continuousOn, fun t ht ↦ ?_⟩
    have ht' : t ∈ Icc (-T) T := mem_Icc_neg_self_of_mem_Icc_zero hT ht
    have hxt := (hx ⟨t, ht'⟩).trans (volterraFunctionalCLM_zero_apply hT hα0 hα1 hK x ⟨t, ht'⟩)
    have heq : extX t = lam⁻¹ * (∫ s in (0 : ℝ)..t, K t s * extX s) := by
      have hxt' : lam * extX t = ∫ s in (0 : ℝ)..t, K t s * extX s := by
        simpa [extX, proj, Set.projIcc_of_mem hTT ht'] using hxt
      rw [← hxt', inv_mul_cancel_left₀ hlam]
    have hvol : volterraOp Kpos 0 extX t = lam⁻¹ * ∫ s in (0 : ℝ)..t, K t s * extX s := by
      rw [volterraOp_apply]
      have hcongr : (∫ s in (0 : ℝ)..t, Kpos t s (extX s)) =
          ∫ s in (0 : ℝ)..t, lam⁻¹ * (K t s * extX s) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [Kpos, smul_apply, smul_eq_mul, mul_assoc]
      rw [hcongr, intervalIntegral.integral_const_mul]
    rw [heq, hvol, sub_self, Pi.zero_apply]
  have hzero_pos : IsVolterraSecondKindSolutionOn Kpos 0 T 0 0 := by
    refine ⟨continuousOn_const, fun t _ ↦ by simp⟩
  have heq_pos : EqOn extX 0 (Icc 0 T) := hsol_pos.eqOn hKpos hzero_pos
  let Kneg : ℝ → ℝ → 𝕜 →L[𝕜] 𝕜 := fun t τ ↦ (-(lam⁻¹ * K (-t) (-τ))) • ContinuousLinearMap.id 𝕜 𝕜
  have hKneg : ContinuousOn Kneg.uncurry (Icc 0 T ×ˢ Icc 0 T) := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) (Icc 0 T ×ˢ Icc 0 T) :=
      (continuous_fst.neg.prodMk continuous_snd.neg).continuousOn
    have hKsub : ContinuousOn (fun p : ℝ × ℝ ↦ K (-p.1) (-p.2)) (Icc 0 T ×ˢ Icc 0 T) :=
      hK.comp hmap fun p hp ↦
        ⟨neg_mem_Icc_neg_self_of_mem_Icc_zero hT hp.1,
          neg_mem_Icc_neg_self_of_mem_Icc_zero hT hp.2⟩
    exact (continuousOn_const.mul hKsub).neg.smul continuousOn_const
  let u : ℝ → 𝕜 := fun t ↦ extX (-t)
  have hsol_neg : IsVolterraSecondKindSolutionOn Kneg 0 T 0 u := by
    refine ⟨(hextX.comp continuous_neg).continuousOn, fun t ht ↦ ?_⟩
    have ht' : -t ∈ Icc (-T) T := neg_mem_Icc_neg_self_of_mem_Icc_zero hT ht
    have hxt := (hx ⟨-t, ht'⟩).trans (volterraFunctionalCLM_zero_apply hT hα0 hα1 hK x ⟨-t, ht'⟩)
    have hxt' : lam * u t = ∫ s in (0 : ℝ)..(-t), K (-t) s * extX s := by
      simpa [u, extX, proj, Set.projIcc_of_mem hTT ht'] using hxt
    have heq : u t = -(lam⁻¹ * ∫ τ in (0 : ℝ)..t, K (-t) (-τ) * u τ) := by
      rw [intervalIntegral_reflect (fun s ↦ K (-t) s * extX s) t] at hxt'
      rw [← mul_neg, ← hxt', inv_mul_cancel_left₀ hlam]
    have hvol : volterraOp Kneg 0 u t = -(lam⁻¹ * ∫ τ in (0 : ℝ)..t, K (-t) (-τ) * u τ) := by
      rw [volterraOp_apply]
      have hcongr : (∫ τ in (0 : ℝ)..t, Kneg t τ (u τ)) =
          ∫ τ in (0 : ℝ)..t, -(lam⁻¹ * (K (-t) (-τ) * u τ)) := by
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp [Kneg, smul_apply, smul_eq_mul, mul_assoc]
      rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    rw [heq, hvol, sub_self, Pi.zero_apply]
  have hzero_neg : IsVolterraSecondKindSolutionOn Kneg 0 T 0 0 := by
    refine ⟨continuousOn_const, fun t _ ↦ by simp⟩
  have heq_neg : EqOn u 0 (Icc 0 T) := hsol_neg.eqOn hKneg hzero_neg
  ext t
  rcases le_total (t : ℝ) 0 with ht0 | ht0
  · have hnt : -(t : ℝ) ∈ Icc 0 T := ⟨neg_nonneg.mpr ht0, neg_le.mp t.2.1⟩
    have hut := heq_neg hnt
    simpa [u, extX, proj, Set.projIcc_val hTT t] using hut
  · have hpt : (t : ℝ) ∈ Icc 0 T := ⟨ht0, t.2.2⟩
    have hpt0 := heq_pos hpt
    simpa [extX, proj, Set.projIcc_val hTT t] using hpt0

/-- When `a = 0`, the Volterra operator has no nonzero eigenvalues. -/
theorem not_hasEigenvalue_volterraFunctionalCLM_zero_of_ne_zero {K : ℝ → ℝ → 𝕜} {α T : ℝ}
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    {lam : 𝕜} (hlam : lam ≠ 0) :
    ¬ Module.End.HasEigenvalue
        (volterraFunctionalCLM K 0 α T hT hα0 hα1 hK continuousOn_const).toLinearMap lam := by
  intro heig
  obtain ⟨x, hx0, hxt⟩ :=
    (volterraFunctionalCLM_hasEigenvalue_iff K 0 α T hT hα0 hα1 hK continuousOn_const lam).mp heig
  exact hx0 (eq_zero_of_volterraFunctionalCLM_zero_eigenvector hT hα0 hα1 hK hlam hxt)

/-- When `a = 0`, every nonzero scalar `lam ≠ 0` belongs to the resolvent set of
`MeasureTheory.volterraFunctionalCLM`. -/
theorem mem_resolventSet_volterraFunctionalCLM_zero_of_ne_zero {K : ℝ → ℝ → 𝕜} {α T : ℝ}
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    {lam : 𝕜} (hlam : lam ≠ 0) :
    lam ∈ resolventSet 𝕜 (volterraFunctionalCLM K 0 α T hT hα0 hα1 hK continuousOn_const) := by
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.isUnit_iff_bijective]
  set A₀ := volterraFunctionalCLM K 0 α T hT hα0 hα1 hK continuousOn_const
  set L := lam • (1 : C(Icc (-T) T, 𝕜) →L[𝕜] C(Icc (-T) T, 𝕜)) - A₀
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine eq_zero_of_volterraFunctionalCLM_zero_eigenvector hT hα0 hα1 hK hlam fun t ↦ ?_
    have hxt := congrArg (fun f : C(Icc (-T) T, 𝕜) ↦ f t) hx
    simp only [L, sub_apply, smul_apply, one_apply_eq_self, ContinuousMap.coe_sub, Pi.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.zero_apply, sub_eq_zero] at hxt
    exact hxt
  refine ⟨hinj, fun y ↦ ?_⟩
  have hTT : -T ≤ T := neg_le_self hT
  let proj := Set.projIcc (-T) T hTT
  let Kpos : ℝ → ℝ → 𝕜 →L[𝕜] 𝕜 := fun t s ↦ (lam⁻¹ * K t s) • ContinuousLinearMap.id 𝕜 𝕜
  have hKpos : ContinuousOn Kpos.uncurry (Icc 0 T ×ˢ Icc 0 T) := by
    have hKsub : ContinuousOn K.uncurry (Icc 0 T ×ˢ Icc 0 T) :=
      hK.mono (Set.prod_mono (fun _ ht ↦ mem_Icc_neg_self_of_mem_Icc_zero hT ht)
        (fun _ ht ↦ mem_Icc_neg_self_of_mem_Icc_zero hT ht))
    exact (continuousOn_const.mul hKsub).smul continuousOn_const
  let fpos : ℝ → 𝕜 := fun t ↦ lam⁻¹ * y (proj t)
  have hfpos : ContinuousOn fpos (Icc 0 T) :=
    (continuous_const.mul (y.continuous.comp continuous_projIcc)).continuousOn
  obtain ⟨upos, hupos, _⟩ := exists_isVolterraSecondKindSolutionOn_and_eqOn hT hKpos hfpos
  let Kneg : ℝ → ℝ → 𝕜 →L[𝕜] 𝕜 :=
    fun t τ ↦ (-(lam⁻¹ * K (-t) (-τ))) • ContinuousLinearMap.id 𝕜 𝕜
  have hKneg : ContinuousOn Kneg.uncurry (Icc 0 T ×ˢ Icc 0 T) := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) (Icc 0 T ×ˢ Icc 0 T) :=
      (continuous_fst.neg.prodMk continuous_snd.neg).continuousOn
    have hKsub : ContinuousOn (fun p : ℝ × ℝ ↦ K (-p.1) (-p.2)) (Icc 0 T ×ˢ Icc 0 T) :=
      hK.comp hmap fun p hp ↦
        ⟨neg_mem_Icc_neg_self_of_mem_Icc_zero hT hp.1,
          neg_mem_Icc_neg_self_of_mem_Icc_zero hT hp.2⟩
    exact (continuousOn_const.mul hKsub).neg.smul continuousOn_const
  let fneg : ℝ → 𝕜 := fun t ↦ lam⁻¹ * y (proj (-t))
  have hfneg : ContinuousOn fneg (Icc 0 T) :=
    (continuous_const.mul (y.continuous.comp (continuous_projIcc.comp continuous_neg))).continuousOn
  obtain ⟨uneg, huneg, _⟩ := exists_isVolterraSecondKindSolutionOn_and_eqOn hT hKneg hfneg
  have h0_eq : upos 0 = uneg 0 := by
    have h1 := hupos.eq_at_left hT
    have h2 := huneg.eq_at_left hT
    simp only [fpos, fneg, neg_zero] at h1 h2
    exact h1.trans h2.symm
  let xFun : ℝ → 𝕜 := fun t ↦ if 0 ≤ t then upos t else uneg (-t)
  have hxFun_pos : ContinuousOn xFun (Icc 0 T) :=
    hupos.1.congr fun t ht ↦ by simp [xFun, ht.1]
  have hxFun_neg : ContinuousOn xFun (Icc (-T) 0) := by
    have hcomp : ContinuousOn (fun t ↦ uneg (-t)) (Icc (-T) 0) :=
      huneg.1.comp continuous_neg.continuousOn fun t ht ↦ ⟨neg_nonneg.mpr ht.2, neg_le.mp ht.1⟩
    refine hcomp.congr fun t ht ↦ ?_
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · simp [xFun, not_le.mpr hlt]
    · simp [xFun, h0_eq]
  have hxFun_cont : ContinuousOn xFun (Icc (-T) T) := by
    have hunion : Icc (-T) 0 ∪ Icc 0 T = Icc (-T) T :=
      Set.Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT) hT
    rw [← hunion]
    exact hxFun_neg.union_of_isClosed hxFun_pos isClosed_Icc isClosed_Icc
  let x : C(Icc (-T) T, 𝕜) := ⟨(Icc (-T) T).domRestrict xFun, hxFun_cont.domRestrict⟩
  refine ⟨x, ?_⟩
  ext t
  have hA0x : A₀ x t = ∫ s in (0 : ℝ)..(t : ℝ), K t s * xFun s := by
    have h := volterraFunctionalCLM_apply_of_continuousOn K 0 α T hT hα0 hα1 hK
      continuousOn_const hxFun_cont t
    simpa [A₀, x, volterraFunctionalApply_apply] using h
  simp only [L, sub_apply, smul_apply, one_apply_eq_self, ContinuousMap.coe_sub, Pi.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul, hA0x]
  rcases le_total (t : ℝ) 0 with ht0 | ht0
  · have hnt : -(t : ℝ) ∈ Icc 0 T := ⟨neg_nonneg.mpr ht0, neg_le.mp t.2.1⟩
    have hvol_neg := huneg.2 (-t) hnt
    have hcongr_neg : (∫ s in (0 : ℝ)..(t : ℝ), K t s * xFun s) =
        -∫ τ in (0 : ℝ)..(-(t : ℝ)), K t (-τ) * uneg τ := by
      have h1 : (∫ s in (0 : ℝ)..(t : ℝ), K t s * xFun s) =
          ∫ s in (0 : ℝ)..(t : ℝ), K t s * uneg (-s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs0 : s ≤ 0 := (uIcc_of_ge ht0 ▸ hs).2
        rcases lt_or_eq_of_le hs0 with hlt | rfl
        · simp [xFun, not_le.mpr hlt]
        · simp [xFun, h0_eq]
      rw [h1, ← neg_neg (t : ℝ), intervalIntegral_reflect (fun s ↦ K (-(-(t : ℝ))) s * uneg (-s))
        (-(t : ℝ))]
      simp
    have hvol_eq : volterraOp Kneg 0 uneg (-t) =
        -(lam⁻¹ * ∫ τ in (0 : ℝ)..(-(t : ℝ)), K t (-τ) * uneg τ) := by
      rw [volterraOp_apply]
      have hcongr : (∫ τ in (0 : ℝ)..(-(t : ℝ)), Kneg (-t) τ (uneg τ)) =
          ∫ τ in (0 : ℝ)..(-(t : ℝ)), -(lam⁻¹ * (K t (-τ) * uneg τ)) := by
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        simp [Kneg, smul_apply, smul_eq_mul, mul_assoc]
      rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    rw [hvol_eq] at hvol_neg
    have hxt_val : x t = uneg (-t) := by
      rcases lt_or_eq_of_le ht0 with hlt | h0eq
      · simp [x, xFun, not_le.mpr hlt]
      · simp [x, xFun, h0eq, h0_eq]
    have hyt_val : fneg (-t) = lam⁻¹ * y t := by
      simp [fneg, proj, Set.projIcc_val hTT t]
    rw [hxt_val, hcongr_neg]
    have hmul := congrArg (lam * ·) hvol_neg
    rw [hyt_val, mul_sub, mul_neg, mul_inv_cancel_left₀ hlam, mul_inv_cancel_left₀ hlam] at hmul
    exact hmul
  · have hpt : (t : ℝ) ∈ Icc 0 T := ⟨ht0, t.2.2⟩
    have hvol_pos := hupos.2 t hpt
    have hcongr_pos : (∫ s in (0 : ℝ)..(t : ℝ), K t s * xFun s) =
        ∫ s in (0 : ℝ)..(t : ℝ), K t s * upos s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs0 : 0 ≤ s := (uIcc_of_le ht0 ▸ hs).1
      simp [xFun, hs0]
    have hvol_eq : volterraOp Kpos 0 upos t = lam⁻¹ * ∫ s in (0 : ℝ)..(t : ℝ), K t s * upos s := by
      rw [volterraOp_apply]
      have hcongr : (∫ s in (0 : ℝ)..(t : ℝ), Kpos t s (upos s)) =
          ∫ s in (0 : ℝ)..(t : ℝ), lam⁻¹ * (K t s * upos s) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [Kpos, smul_apply, smul_eq_mul, mul_assoc]
      rw [hcongr, intervalIntegral.integral_const_mul]
    rw [hvol_eq] at hvol_pos
    have hxt_val : x t = upos t := by simp [x, xFun, ht0]
    have hyt_val : fpos t = lam⁻¹ * y t := by simp [fpos, proj, Set.projIcc_val hTT t]
    rw [hxt_val, hcongr_pos]
    have hmul := congrArg (lam * ·) hvol_pos
    rw [hyt_val, mul_sub, mul_inv_cancel_left₀ hlam, mul_inv_cancel_left₀ hlam] at hmul
    exact hmul

/-- When `a = 0`, `0` always lies in the spectrum of `MeasureTheory.volterraFunctionalCLM`. -/
theorem zero_mem_spectrum_volterraFunctionalCLM_zero {K : ℝ → ℝ → 𝕜} {α T : ℝ}
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T)) :
    (0 : 𝕜) ∈ spectrum 𝕜 (volterraFunctionalCLM K 0 α T hT hα0 hα1 hK continuousOn_const) := by
  rw [spectrum.zero_mem_iff]
  intro hunit
  obtain ⟨u, hu⟩ := hunit
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
  let one : C(Icc (-T) T, 𝕜) := ContinuousMap.const (Icc (-T) T) 1
  have hmul : (u : C(Icc (-T) T, 𝕜) →L[𝕜] C(Icc (-T) T, 𝕜)) (u.inv one) = one := by
    change ((u : C(Icc (-T) T, 𝕜) →L[𝕜] C(Icc (-T) T, 𝕜)) * u.inv) one = one
    rw [u.val_inv]
    rfl
  rw [hu] at hmul
  have hval := congrArg (fun f : C(Icc (-T) T, 𝕜) ↦ f ⟨0, h0⟩) hmul
  have hzero := volterraFunctionalCLM_zero_apply hT hα0 hα1 hK (u.inv one) ⟨0, h0⟩
  simp only [intervalIntegral.integral_same] at hzero
  rw [hzero] at hval
  simp only [one, ContinuousMap.const_apply] at hval
  exact zero_ne_one hval

/-- When `a = 0`, the spectrum of `MeasureTheory.volterraFunctionalCLM` equals `{0}`. -/
theorem spectrum_volterraFunctionalCLM_zero_eq {K : ℝ → ℝ → 𝕜} {α T : ℝ}
    (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T)) :
    spectrum 𝕜 (volterraFunctionalCLM K 0 α T hT hα0 hα1 hK continuousOn_const) = {0} := by
  ext lam
  rw [Set.mem_singleton_iff]
  constructor
  · intro hlam
    by_contra hne
    exact hlam (mem_resolventSet_volterraFunctionalCLM_zero_of_ne_zero hT hα0 hα1 hK hne)
  · rintro rfl
    exact zero_mem_spectrum_volterraFunctionalCLM_zero hT hα0 hα1 hK

end ClassicalVolterraCase

end Papers.arxiv_2404_07041
