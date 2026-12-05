module

/- Source paper attribution (adapted work):
   Adapted from: Ali Hasan Ali and Zsolt Páles, "Hermite-type interpolation in terms of
   exponential polynomials", arXiv:2412.07925 (v1, 2024-12-10), https://arxiv.org/abs/2412.07925.
   Copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.ODE.ConstCoeffODE.Companion
public import Papers.arxiv_2412_07925.HermiteInterpolation

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Hyperbolic and Trigonometric Standard Hermite Bases

This module formalizes the five hyperbolic and trigonometric standard-base examples from Section 3
of Ali and Páles, "Hermite-type interpolation in terms of exponential polynomials"
(`arXiv:2412.07925v1`): Examples 1H, 1T, 2HT, 5H, and 5T.

## Main declarations

* Example 1H (two-node hyperbolic base for `y'' - y = 0`):
  `HermiteInterp.hyperbolicTwoNodeBase` (`_def`, `_apply`), `HermiteInterp.exa_1H`,
  `HermiteInterp.exa_1H_linearIndependent`, `HermiteInterp.exa_1H_span_eq`.
* Example 1T (two-node trigonometric base for `y'' + y = 0`):
  `HermiteInterp.trigTwoNodeBase` (`_def`, `_apply`), `HermiteInterp.exa_1T`,
  `HermiteInterp.exa_1T_linearIndependent`, `HermiteInterp.exa_1T_span_eq`.
* Example 2HT (two-node Hermite hyperbolic-trigonometric base for `y^(4) - y = 0`):
  `HermiteInterp.hyperbolicTrigFourBasis` (`_def`, `_apply`, `_mem`, `_linearIndependent`,
  `_span_eq`), `HermiteInterp.exa_2HT_wronskian`, `HermiteInterp.exa_2HT_wronskian_ne_zero`,
  `HermiteInterp.hyperbolicTrigTwoNodeBase` (`_def`, `_apply`), `HermiteInterp.exa_2HT`,
  `HermiteInterp.exa_2HT_linearIndependent`, `HermiteInterp.exa_2HT_span_eq`.
* Example 5H (three-node hyperbolic base for `y''' - y' = 0`):
  `HermiteInterp.hyperbolicThreeBasis` (`_def`, `_apply`, `_mem`, `_linearIndependent`, `_span_eq`),
  `HermiteInterp.exa_5H_wronskian`, `HermiteInterp.hyperbolicThreeNodeBase` (`_def`, `_apply`),
  `HermiteInterp.exa_5H`, `HermiteInterp.exa_5H_linearIndependent`,
  `HermiteInterp.exa_5H_span_eq`.
* Example 5T (three-node trigonometric base for `y''' + y' = 0`):
  `HermiteInterp.trigThreeBasis` (`_def`, `_apply`, `_mem`, `_linearIndependent`, `_span_eq`),
  `HermiteInterp.exa_5T_wronskian`, `HermiteInterp.trigThreeNodeBase` (`_def`, `_apply`),
  `HermiteInterp.exa_5T`, `HermiteInterp.exa_5T_linearIndependent`,
  `HermiteInterp.exa_5T_span_eq`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2412.07925v1`), Section 3:
  - `\Exa{1H}` with `\eqref{E1H}` (lines 460–470).
  - `\Exa{1T}` with `\eqref{E1T}` (lines 472–478).
  - `\Exa{2HT}` with `\eqref{E2HT}` (lines 480–564).
  - `\Exa{5H}` with `\eqref{E5H}` (lines 566–599).
  - `\Exa{5T}` with `\eqref{E5T}` (lines 601–627).

## Formalization Notes

In `main.tex` (`arXiv:2412.07925v1`), `\Exa{5T}`:
1. Line 604 writes $W_{a_1,a_2,a_3}^{1,1,1}(1,\cosh,\sinh)$ instead of
   $W_{a_1,a_2,a_3}^{1,1,1}(1,\cos,\sin)$ for the trigonometric Wronskian.
2. Line 611 writes $+4\sin(\frac{a_1-a_3}{2})\sin(\frac{a_2-a_1}{2})\sin(\frac{a_3-a_2}{2})$ for
   $\sin(a_3-a_2)+\sin(a_1-a_3)+\sin(a_2-a_1)$; the exact identity has a minus sign,
   $-4\sin(\frac{a_1-a_3}{2})\sin(\frac{a_2-a_1}{2})\sin(\frac{a_3-a_2}{2})$ (formalized in
   `HermiteInterp.exa_5T_wronskian`).
-/

@[expose] public section

open Filter Set PaperLib

namespace Papers.arxiv_2412_07925.HermiteInterp

/-! ### 1. Calculus, Solvability, and Basis Helpers -/

section Helpers

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

private lemma deriv_ofReal (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s : ℝ ↦ (f s : ℂ)) t = ((deriv f t : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (hf.hasDerivAt.ofReal_comp).deriv
  · have hcf : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (f s : ℂ)) t := by
      intro hc
      have hre : DifferentiableAt ℝ (fun s : ℝ ↦ ((f s : ℂ)).re) t :=
        Complex.reCLM.differentiableAt.comp t hc
      exact hf (by simpa using hre)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hcf,
      Complex.ofReal_zero]

private lemma iteratedDeriv_ofReal (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (f s : ℂ)) t = ((iteratedDeriv k f t : ℝ) : ℂ) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun s : ℝ ↦ (f s : ℂ)) = fun s ↦ ((iteratedDeriv k f s : ℝ) : ℂ)
        from funext ih, deriv_ofReal]

private lemma iteratedDerivOn_ofReal_restrict {I : Set ℝ} (hI : IsOpen I) (k : ℕ)
    (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ I) :
    ODE.iteratedDerivOn I k (I.domRestrict fun s : ℝ ↦ (f s : ℂ)) t =
      ((iteratedDeriv k f t : ℝ) : ℂ) := by
  rw [ODE.iteratedDerivOn_restrict hI k _ ht, iteratedDeriv_ofReal]

private lemma iteratedDeriv_sub_const_eval (k : ℕ) (f : ℝ → ℝ) (a t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ f (s - a)) t = iteratedDeriv k f (t - a) :=
  congrFun (iteratedDeriv_comp_sub_const k f a) t

private lemma isConstCoeffSol_congr {n : ℕ} {c : Fin (n + 1) → ℝ} {f g : ℝ → ℝ}
    (hfg : f = g) (hf : ODE.IsConstCoeffSol n c f) : ODE.IsConstCoeffSol n c g := hfg ▸ hf

private lemma isConstCoeffSol_shift {n : ℕ} {c : Fin (n + 1) → ℝ} {f : ℝ → ℝ}
    (hf : ODE.IsConstCoeffSol n c f) (a : ℝ) :
    ODE.IsConstCoeffSol n c (fun t ↦ f (t - a)) := by
  simpa [sub_eq_add_neg] using hf.comp_add_const (-a)

private lemma sol_two {c₀ : ℝ} {f : ℝ → ℝ} (hcd : ContDiff ℝ ⊤ f)
    (h2 : ∀ t, iteratedDeriv 2 f t = -c₀ * f t) : ODE.IsConstCoeffSol 2 ![c₀, 0, (1 : ℝ)] f :=
  ⟨hcd.of_le le_top, fun t ↦ by rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_three]; simp [h2]⟩

private lemma sol_four {f : ℝ → ℝ} (hcd : ContDiff ℝ ⊤ f)
    (h4 : ∀ t, iteratedDeriv 4 f t = f t) :
    ODE.IsConstCoeffSol 4 ![-1, 0, 0, 0, (1 : ℝ)] f :=
  ⟨hcd.of_le le_top, fun t ↦ by rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_five]; simp [h4]⟩

private lemma sol_three {c₁ : ℝ} {f : ℝ → ℝ} (hcd : ContDiff ℝ ⊤ f)
    (h3 : ∀ t, iteratedDeriv 3 f t = -c₁ * deriv f t) :
    ODE.IsConstCoeffSol 3 ![0, c₁, 0, (1 : ℝ)] f :=
  ⟨hcd.of_le le_top, fun t ↦ by
    rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_four]; simp [iteratedDeriv_one, h3]⟩

private lemma restrict_mem_sol_of_real {I : Set ℝ} (hI : IsOpen I) {n : ℕ}
    {c : Fin (n + 1) → ℝ} {cℂ : Fin (n + 1) → ℂ} (hc : cℂ = fun k ↦ (c k : ℂ))
    {f : ℝ → ℝ} (hf : ODE.IsConstCoeffSol n c f) :
    I.domRestrict (fun t : ℝ ↦ (f t : ℂ)) ∈ ODE.constCoeffSolSpaceOn n cℂ I := by
  subst hc; exact (ODE.mem_constCoeffSolSpaceOn_restrict_iff n _ hI _).mpr ((hf.ofReal).on I)

private lemma linearIndependent_of_hermiteWronskian_ne_zero {I : Set ℝ} (hI : IsOpen I)
    {ℓ n N : ℕ} {a : Fin ℓ → ℝ} (ha : ∀ i, a i ∈ I) {m : Fin ℓ → ℕ} (hm : ∑ i, m i = n)
    (hN : ∀ i, m i - 1 ≤ N) {Ω : Submodule ℂ (I → ℂ)} (hΩ : Ω ≤ ODE.contDiffOnSpace ℂ N I)
    {u : Fin n → (I → ℂ)} (hu : ∀ α, u α ∈ Ω) (hW : hermiteWronskian I a m hm u ≠ 0) :
    LinearIndependent ℂ u := by
  rw [Fintype.linearIndependent_iff]; intro μ hμ
  let M := hermiteWronskianMatrix I a m hm u
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hW)
  have hvec : M.vecMul μ = M.vecMul 0 := by
    rw [Matrix.zero_vecMul]; ext β; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    let p := hermiteIndexEquiv m hm β
    have hcd : ∀ α ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt ℝ p.2.1 (ODE.extZero I (μ α • u α)) (a p.1) := fun α _ ↦ by
      rw [ODE.extZero_smul]
      exact (ODE.contDiffAt_extZero_of_mem_contDiffOnSpace hI (hΩ (hu α)) (ha p.1)
        ((Nat.le_sub_one_of_lt p.2.isLt).trans (hN p.1))).const_smul (μ α)
    have hsum : ∑ α : Fin n, μ α * ODE.iteratedDerivOn I p.2.1 (u α) (a p.1) =
        ODE.iteratedDerivOn I p.2.1 (∑ α : Fin n, μ α • u α) (a p.1) := by
      rw [ODE.iteratedDerivOn_sum I p.2.1 Finset.univ hcd]
      exact Finset.sum_congr rfl fun α _ ↦
        (ODE.iteratedDerivOn_smul I p.2.1 (μ α) (u α) (a p.1)).symm
    change ∑ α : Fin n, μ α * ODE.iteratedDerivOn I p.2.1 (u α) (a p.1) = 0
    rw [hsum, hμ, ODE.iteratedDerivOn_zero_fun]
  exact congrFun (Matrix.vecMul_injective_iff_isUnit.mpr hunit hvec)

private lemma span_eq_of_li_solSpace {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (hIc : Convex ℝ I) {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    (hlast : c (Fin.last n) = 1) {u : Fin n → (I → ℂ)}
    (hu_mem : ∀ α, u α ∈ ODE.constCoeffSolSpaceOn n c I) (hu_li : LinearIndependent ℂ u) :
    Submodule.span ℂ (Set.range u) = ODE.constCoeffSolSpaceOn n c I := by
  let Ω := ODE.constCoeffSolSpaceOn n c I; let u' : Fin n → Ω := fun α ↦ ⟨u α, hu_mem α⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hli' : LinearIndependent ℂ u' := hu_li.of_comp Ω.subtype
  have hcard : Fintype.card (Fin n) = Module.finrank ℂ Ω := by
    rw [Fintype.card_fin, ODE.finrank_constCoeffSolSpaceOn hn hlast hI hIc hIne]
  have hmap := congrArg (Submodule.map Ω.subtype) (hli'.span_eq_top_of_card_eq_finrank hcard)
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at hmap; exact hmap

private lemma linearIndependent_constMult {I : Set ℝ} (hI : IsOpen I) {ℓ n k : ℕ}
    {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ} (hm_eq : ∀ α, m α = k)
    (hs : IsHermiteInterpSystem I n a m) {Ω : Submodule ℂ (I → ℂ)}
    (hΩ : Ω ≤ ODE.contDiffOnSpace ℂ n I) {χ : Fin ℓ → Fin k → (I → ℂ)}
    (hb : IsStandardHermiteBase I a m Ω (fun α β ↦ χ α ⟨β.1, (hm_eq α) ▸ β.2⟩)) :
    LinearIndependent ℂ (fun p : Σ _ : Fin ℓ, Fin k ↦ χ p.1 p.2) := by
  let e : (Σ _ : Fin ℓ, Fin k) ≃ (Σ α : Fin ℓ, Fin (m α)) :=
    Equiv.sigmaCongrRight fun α ↦ finCongr (hm_eq α).symm
  have hli := hb.linearIndependent hI hs.mem (fun i ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i)
    rw [hs.sum_eq] at hle; omega) hΩ
  have hcomp : ((fun p : Σ α : Fin ℓ, Fin (m α) ↦ χ p.1 ⟨p.2.1, (hm_eq p.1) ▸ p.2.2⟩) ∘ e) =
      fun p : Σ _ : Fin ℓ, Fin k ↦ χ p.1 p.2 := by ext ⟨α, β⟩ : 1; rfl
  exact hcomp ▸ (linearIndependent_equiv e).mpr hli

private lemma span_eq_constMult {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {ℓ n k : ℕ}
    {a : Fin ℓ → ℝ} {m : Fin ℓ → ℕ} (hm_eq : ∀ α, m α = k)
    (hs : IsHermiteInterpSystem I n a m) {c : Fin (n + 1) → ℂ} (hlast : c (Fin.last n) = 1)
    {χ : Fin ℓ → Fin k → (I → ℂ)}
    (hb : IsStandardHermiteBase I a m (ODE.constCoeffSolSpaceOn n c I)
      (fun α β ↦ χ α ⟨β.1, (hm_eq α) ▸ β.2⟩)) :
    Submodule.span ℂ (Set.range fun p : Σ _ : Fin ℓ, Fin k ↦ χ p.1 p.2) =
      ODE.constCoeffSolSpaceOn n c I := by
  have hrange : (Set.range fun p : Σ _ : Fin ℓ, Fin k ↦ χ p.1 p.2) =
      Set.range fun p : Σ α : Fin ℓ, Fin (m α) ↦ χ p.1 ⟨p.2.1, (hm_eq p.1) ▸ p.2.2⟩ := by
    ext x; simp only [Set.mem_range]; constructor <;> rintro ⟨⟨α, β⟩, rfl⟩
    · exact ⟨⟨α, ⟨β.1, (hm_eq α).symm ▸ β.2⟩⟩, rfl⟩
    · exact ⟨⟨α, ⟨β.1, (hm_eq α) ▸ β.2⟩⟩, rfl⟩
  rw [hrange]
  refine hb.span_eq hI hs.mem (fun i ↦ ?_) (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace n c I)
    hs.one_le_dim hs.sum_eq ?_
  · have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i)
    rw [hs.sum_eq] at hle; omega
  · exact ODE.finrank_constCoeffSolSpaceOn hs.one_le_dim hlast hI
      (convex_iff_ordConnected.mpr hIc) ⟨a ⟨0, hs.one_le_nodes⟩, hs.mem _⟩

private lemma hermiteIndexEquiv_eq_of_symm_val {ℓ n : ℕ} {m : Fin ℓ → ℕ} (hm : ∑ i, m i = n)
    (β : Fin n) (i : Fin ℓ) (j : Fin (m i))
    (hval : (finSigmaFinEquiv (⟨i, j⟩ : Σ α : Fin ℓ, Fin (m α)) : ℕ) = β.1) :
    hermiteIndexEquiv m hm β = ⟨i, j⟩ := by
  have hsymm : (hermiteIndexEquiv m hm).symm ⟨i, j⟩ = β :=
    Fin.ext (by rw [hermiteIndexEquiv_symm_apply, hval])
  rw [← hsymm, Equiv.apply_symm_apply]

private lemma hermiteWronskian_eq_ofReal_det {I : Set ℝ} {ℓ n : ℕ} {a : Fin ℓ → ℝ}
    {m : Fin ℓ → ℕ} (hm : ∑ i, m i = n) {u : Fin n → (I → ℂ)} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ α β : Fin n, ODE.iteratedDerivOn I (hermiteIndexEquiv m hm β).2.1 (u α)
      (a (hermiteIndexEquiv m hm β).1) = (M α β : ℂ)) :
    hermiteWronskian I a m hm u = (M.det : ℂ) := by
  have hmap : hermiteWronskianMatrix I a m hm u = Complex.ofRealHom.mapMatrix M := by
    ext α β; exact h α β
  rw [hermiteWronskian_def, hmap, ← RingHom.map_det]; rfl

private lemma det_four_of_matrix {M : Matrix (Fin 4) (Fin 4) ℝ} :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
        M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
        M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
        M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
        M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, Fin.isValue, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h1 : (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧
      (0 : Fin 4).succAbove 2 = 3 ∧ (1 : Fin 4).succAbove 0 = 0 ∧
      (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h2 : (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧
      (2 : Fin 4).succAbove 2 = 3 ∧ (3 : Fin 4).succAbove 0 = 0 ∧
      (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2 ∧
      (2 : Fin 3).succ = 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2]
  norm_num; ring

private lemma hyperbolicTrig_det_id (d : ℝ) :
    (Real.cosh d - Real.cos d) ^ 2 - (Real.sinh d + Real.sin d) * (Real.sinh d - Real.sin d) =
      2 - 2 * Real.cosh d * Real.cos d := by
  calc _ = (Real.cosh d ^ 2 - Real.sinh d ^ 2) + (Real.sin d ^ 2 + Real.cos d ^ 2) -
          2 * Real.cosh d * Real.cos d := by ring
    _ = 2 - 2 * Real.cosh d * Real.cos d := by
      rw [Real.cosh_sq_sub_sinh_sq, Real.sin_sq_add_cos_sq]; ring

private lemma cosh_sub_cosh_eq (A B : ℝ) :
    Real.cosh A - Real.cosh B = 2 * Real.sinh ((A + B) / 2) * Real.sinh ((A - B) / 2) := by
  have hA : Real.cosh A = Real.cosh ((A + B) / 2 + (A - B) / 2) := by ring_nf
  have hB : Real.cosh B = Real.cosh ((A + B) / 2 - (A - B) / 2) := by ring_nf
  rw [hA, hB, Real.cosh_add, Real.cosh_sub]; ring

private lemma threeNode_kronecker_aux (φ : ℝ → ℝ) (hneg : ∀ x, φ (-x) = φ x) {a₁ a₂ a₃ : ℝ}
    (hd1 : φ (a₁ - (a₂ + a₃) / 2) - φ ((a₂ - a₃) / 2) ≠ 0)
    (hd2 : φ (a₂ - (a₁ + a₃) / 2) - φ ((a₁ - a₃) / 2) ≠ 0)
    (hd3 : φ (a₃ - (a₁ + a₂) / 2) - φ ((a₁ - a₂) / 2) ≠ 0) (i α : Fin 3) :
    (if α = 0 then (((φ (![a₁, a₂, a₃] i - (a₂ + a₃) / 2) - φ ((a₂ - a₃) / 2)) /
        (φ (a₁ - (a₂ + a₃) / 2) - φ ((a₂ - a₃) / 2)) : ℝ) : ℂ)
      else if α = 1 then (((φ (![a₁, a₂, a₃] i - (a₁ + a₃) / 2) - φ ((a₁ - a₃) / 2)) /
        (φ (a₂ - (a₁ + a₃) / 2) - φ ((a₁ - a₃) / 2)) : ℝ) : ℂ)
      else (((φ (![a₁, a₂, a₃] i - (a₁ + a₂) / 2) - φ ((a₁ - a₂) / 2)) /
        (φ (a₃ - (a₁ + a₂) / 2) - φ ((a₁ - a₂) / 2)) : ℝ) : ℂ)) =
    if i = α then 1 else 0 := by
  have ha0 : ![a₁, a₂, a₃] 0 = a₁ := rfl
  have ha1 : ![a₁, a₂, a₃] 1 = a₂ := rfl; have ha2 : ![a₁, a₂, a₃] 2 = a₃ := rfl
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases α with rfl | rfl | rfl <;>
    simp only [ha0, ha1, ha2, ↓reduceIte, Fin.reduceEq, zero_ne_one, one_ne_zero]
  · rw [div_self hd1, Complex.ofReal_one]
  · simp [show a₁ - (a₁ + a₃) / 2 = (a₁ - a₃) / 2 by ring]
  · simp [show a₁ - (a₁ + a₂) / 2 = (a₁ - a₂) / 2 by ring]
  · simp [show a₂ - (a₂ + a₃) / 2 = (a₂ - a₃) / 2 by ring]
  · rw [div_self hd2, Complex.ofReal_one]
  · simp [show a₂ - (a₁ + a₂) / 2 = -((a₁ - a₂) / 2) by ring, hneg]
  · simp [show a₃ - (a₂ + a₃) / 2 = -((a₂ - a₃) / 2) by ring, hneg]
  · simp [show a₃ - (a₁ + a₃) / 2 = -((a₁ - a₃) / 2) by ring, hneg]
  · rw [div_self hd3, Complex.ofReal_one]

private lemma threeBasis_wronskian_aux {I : Set ℝ} {a₁ a₂ a₃ : ℝ}
    {hm : ∑ i : Fin 3, ![1, 1, 1] i = 3} {u : Fin 3 → (I → ℂ)} {φ ψ : ℝ → ℝ}
    (h0 : ∀ β : Fin 3, ODE.iteratedDerivOn I 0 (u 0) (![a₁, a₂, a₃] β) = 1)
    (h1 : ∀ β : Fin 3, ODE.iteratedDerivOn I 0 (u 1) (![a₁, a₂, a₃] β) =
      ((if β = 0 then φ (a₁ - a₃) else if β = 1 then φ (a₂ - a₃) else 1 : ℝ) : ℂ))
    (h2 : ∀ β : Fin 3, ODE.iteratedDerivOn I 0 (u 2) (![a₁, a₂, a₃] β) =
      ((if β = 0 then ψ (a₁ - a₃) else if β = 1 then ψ (a₂ - a₃) else 0 : ℝ) : ℂ)) :
    hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hm u =
      ((φ (a₁ - a₃) * ψ (a₂ - a₃) - φ (a₂ - a₃) * ψ (a₁ - a₃) -
        ψ (a₂ - a₃) + ψ (a₁ - a₃) : ℝ) : ℂ) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun α β ↦
    if α = 0 then 1
    else if α = 1 then (if β = 0 then φ (a₁ - a₃) else if β = 1 then φ (a₂ - a₃) else 1)
    else (if β = 0 then ψ (a₁ - a₃) else if β = 1 then ψ (a₂ - a₃) else 0)
  rw [hermiteWronskian_eq_ofReal_det hm (M := M) fun α β ↦ ?_]
  · congr 1; rw [Matrix.det_fin_three]
    simp only [M, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]; ring
  · rcases fin3_cases β with rfl | rfl | rfl
    · rw [hermiteIndexEquiv_eq_of_symm_val hm 0 0 ⟨0, by decide⟩ rfl]
      rcases fin3_cases α with rfl | rfl | rfl <;>
        [simpa [M] using h0 0; simpa [M] using h1 0; simpa [M] using h2 0]
    · rw [hermiteIndexEquiv_eq_of_symm_val hm 1 1 ⟨0, by decide⟩ rfl]
      rcases fin3_cases α with rfl | rfl | rfl <;>
        [simpa [M] using h0 1; simpa [M] using h1 1; simpa [M] using h2 1]
    · rw [hermiteIndexEquiv_eq_of_symm_val hm 2 2 ⟨0, by decide⟩ rfl]
      rcases fin3_cases α with rfl | rfl | rfl <;>
        [simpa [M] using h0 2; simpa [M] using h1 2; simpa [M] using h2 2]

private lemma threeBasis_singlePoint_li_aux {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    {c : Fin 4 → ℂ} {u : Fin 3 → (I → ℂ)} (hu : ∀ α, u α ∈ ODE.constCoeffSolSpaceOn 3 c I)
    (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (hM_ne : ∀ t₀, (M t₀).det ≠ 0)
    (hval : ∀ t₀ ∈ I, ∀ α β : Fin 3, ODE.iteratedDerivOn I β.1 (u α) t₀ = (M t₀ α β : ℂ)) :
    LinearIndependent ℂ u := by
  obtain ⟨t₀, ht₀⟩ := hIne; have hm : ∑ _ : Fin 1, (3 : ℕ) = 3 := by norm_num
  have hW : hermiteWronskian I (fun _ : Fin 1 ↦ t₀) (fun _ : Fin 1 ↦ 3) hm u ≠ 0 := by
    rw [hermiteWronskian_eq_ofReal_det hm (M := M t₀) fun α β ↦ by
      rw [hermiteIndexEquiv_eq_of_symm_val hm β 0 ⟨β.1, β.isLt⟩ (by simp)]
      exact hval t₀ ht₀ α β, ne_eq, Complex.ofReal_eq_zero]
    exact hM_ne t₀
  exact linearIndependent_of_hermiteWronskian_ne_zero hI (fun _ ↦ ht₀) hm (fun _ ↦ by omega)
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace 3 _ I) hu hW

end Helpers

/-! ### 2. Example 1H: Two-Node Hyperbolic Standard Base -/

section Example1H

/-- The two-node hyperbolic standard base functions for `y'' - y = 0` on `I ⊆ ℝ`:
`χ 0 0 t = sinh(t - a₂) / sinh(a₁ - a₂)` and `χ 1 0 t = sinh(t - a₁) / sinh(a₂ - a₁)`. -/
noncomputable def hyperbolicTwoNodeBase (I : Set ℝ) (a₁ a₂ : ℝ) : Fin 2 → Fin 1 → (I → ℂ) :=
  fun i _ t ↦
    if i = 0 then ((Real.sinh (t.1 - a₂) / Real.sinh (a₁ - a₂) : ℝ) : ℂ)
    else ((Real.sinh (t.1 - a₁) / Real.sinh (a₂ - a₁) : ℝ) : ℂ)

theorem hyperbolicTwoNodeBase_def (I : Set ℝ) (a₁ a₂ : ℝ) :
    hyperbolicTwoNodeBase I a₁ a₂ = fun i _ t ↦
      if i = 0 then ((Real.sinh (t.1 - a₂) / Real.sinh (a₁ - a₂) : ℝ) : ℂ)
      else ((Real.sinh (t.1 - a₁) / Real.sinh (a₂ - a₁) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem hyperbolicTwoNodeBase_apply (I : Set ℝ) (a₁ a₂ : ℝ) (i : Fin 2) (β : Fin 1) (t : I) :
    hyperbolicTwoNodeBase I a₁ a₂ i β t =
      if i = 0 then ((Real.sinh (t.1 - a₂) / Real.sinh (a₁ - a₂) : ℝ) : ℂ)
      else ((Real.sinh (t.1 - a₁) / Real.sinh (a₂ - a₁) : ℝ) : ℂ) := rfl

/-- **Example 1H**: for distinct nodes `a₁ < a₂` in an open set `I`,
`hyperbolicTwoNodeBase I a₁ a₂` forms the standard Hermite base of `ker (f ↦ f'' - f)` on `I`
with respect to `(![a₁, a₂], ![1, 1])`. -/
theorem exa_1H {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ : ℝ}
    (hs : IsHermiteInterpSystem I 2 ![a₁, a₂] ![1, 1]) :
    IsStandardHermiteBase I ![a₁, a₂] ![1, 1] (ODE.constCoeffSolSpaceOn 2 ![-1, 0, (1 : ℂ)] I)
      (fun α _ ↦ hyperbolicTwoNodeBase I a₁ a₂ α 0) := by
  have hc : (![-1, 0, (1 : ℂ)] : Fin 3 → ℂ) = fun k ↦ ((![-1, 0, (1 : ℝ)] k : ℝ) : ℂ) := by
    ext k; fin_cases k <;> simp
  have hs0 : ODE.IsConstCoeffSol 2 ![-1, 0, (1 : ℝ)] Real.sinh :=
    sol_two Real.contDiff_sinh fun t ↦ by simp
  have hlt : a₁ < a₂ := hs.strictMono (by decide : (0 : Fin 2) < 1)
  have hne1 : Real.sinh (a₁ - a₂) ≠ 0 := Real.sinh_ne_zero.mpr (sub_ne_zero.mpr hlt.ne)
  have hne2 : Real.sinh (a₂ - a₁) ≠ 0 := Real.sinh_ne_zero.mpr (sub_ne_zero.mpr hlt.ne')
  refine ⟨fun α _ ↦ ?_, fun i j α β ↦ ?_⟩
  · dsimp only; rcases fin2_cases α with rfl | rfl
    · rw [show hyperbolicTwoNodeBase I a₁ a₂ 0 0 = I.domRestrict fun t : ℝ ↦
        ((Real.sinh (t - a₂) / Real.sinh (a₁ - a₂) : ℝ) : ℂ) from rfl]
      exact restrict_mem_sol_of_real hI hc
        (isConstCoeffSol_congr (funext fun t ↦ by simp [div_eq_inv_mul])
          ((isConstCoeffSol_shift hs0 a₂).smul (Real.sinh (a₁ - a₂))⁻¹))
    · rw [show hyperbolicTwoNodeBase I a₁ a₂ 1 0 = I.domRestrict fun t : ℝ ↦
        ((Real.sinh (t - a₁) / Real.sinh (a₂ - a₁) : ℝ) : ℂ) from rfl]
      exact restrict_mem_sol_of_real hI hc
        (isConstCoeffSol_congr (funext fun t ↦ by simp [div_eq_inv_mul])
          ((isConstCoeffSol_shift hs0 a₁).smul (Real.sinh (a₂ - a₁))⁻¹))
  · have hj0 : j.1 = 0 := by have := j.isLt; fin_cases i <;> simp_all
    have hβ0 : β.1 = 0 := by have := β.isLt; fin_cases α <;> simp_all
    rw [hj0, hβ0, ODE.iteratedDerivOn_zero_mem _ (hs.mem i)]; dsimp only
    rw [hyperbolicTwoNodeBase_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases α with rfl | rfl <;> simp [hne1, hne2]

/-- **Linear independence** of the two-node hyperbolic standard base on any open set `I`. -/
theorem exa_1H_linearIndependent {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ : ℝ}
    (hs : IsHermiteInterpSystem I 2 ![a₁, a₂] ![1, 1]) :
    LinearIndependent ℂ (fun p : Σ _ : Fin 2, Fin 1 ↦ hyperbolicTwoNodeBase I a₁ a₂ p.1 p.2) :=
  linearIndependent_constMult hI (fun α ↦ by fin_cases α <;> rfl) hs
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace 2 _ I) (exa_1H hI hs)

/-- **Spanning property** of the two-node hyperbolic standard base on an open order-connected
set `I`. -/
theorem exa_1H_span_eq {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {a₁ a₂ : ℝ}
    (hs : IsHermiteInterpSystem I 2 ![a₁, a₂] ![1, 1]) :
    Submodule.span ℂ
        (Set.range fun p : Σ _ : Fin 2, Fin 1 ↦ hyperbolicTwoNodeBase I a₁ a₂ p.1 p.2) =
      ODE.constCoeffSolSpaceOn 2 ![-1, 0, (1 : ℂ)] I :=
  span_eq_constMult hI hIc (fun α ↦ by fin_cases α <;> rfl) hs
    (rfl : (![-1, 0, (1 : ℂ)] : Fin 3 → ℂ) 2 = 1) (exa_1H hI hs)

end Example1H

/-! ### 3. Example 1T: Two-Node Trigonometric Standard Base -/

section Example1T

/-- The two-node trigonometric standard base functions for `y'' + y = 0` on `I ⊆ ℝ`:
`χ 0 0 t = sin(t - a₂) / sin(a₁ - a₂)` and `χ 1 0 t = sin(t - a₁) / sin(a₂ - a₁)`. -/
noncomputable def trigTwoNodeBase (I : Set ℝ) (a₁ a₂ : ℝ) : Fin 2 → Fin 1 → (I → ℂ) :=
  fun i _ t ↦
    if i = 0 then ((Real.sin (t.1 - a₂) / Real.sin (a₁ - a₂) : ℝ) : ℂ)
    else ((Real.sin (t.1 - a₁) / Real.sin (a₂ - a₁) : ℝ) : ℂ)

theorem trigTwoNodeBase_def (I : Set ℝ) (a₁ a₂ : ℝ) :
    trigTwoNodeBase I a₁ a₂ = fun i _ t ↦
      if i = 0 then ((Real.sin (t.1 - a₂) / Real.sin (a₁ - a₂) : ℝ) : ℂ)
      else ((Real.sin (t.1 - a₁) / Real.sin (a₂ - a₁) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem trigTwoNodeBase_apply (I : Set ℝ) (a₁ a₂ : ℝ) (i : Fin 2) (β : Fin 1) (t : I) :
    trigTwoNodeBase I a₁ a₂ i β t =
      if i = 0 then ((Real.sin (t.1 - a₂) / Real.sin (a₁ - a₂) : ℝ) : ℂ)
      else ((Real.sin (t.1 - a₁) / Real.sin (a₂ - a₁) : ℝ) : ℂ) := rfl

/-- **Example 1T**: for nodes `a₁ < a₂` in an open set `I` with `sin(a₁ - a₂) ≠ 0`,
`trigTwoNodeBase I a₁ a₂` forms the standard Hermite base of `ker (f ↦ f'' + f)` on `I` with
respect to `(![a₁, a₂], ![1, 1])`. -/
theorem exa_1T {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ : ℝ}
    (hs : IsHermiteInterpSystem I 2 ![a₁, a₂] ![1, 1]) (hsin : Real.sin (a₁ - a₂) ≠ 0) :
    IsStandardHermiteBase I ![a₁, a₂] ![1, 1] (ODE.constCoeffSolSpaceOn 2 ![1, 0, (1 : ℂ)] I)
      (fun α _ ↦ trigTwoNodeBase I a₁ a₂ α 0) := by
  have hc : (![1, 0, (1 : ℂ)] : Fin 3 → ℂ) = fun k ↦ ((![1, 0, (1 : ℝ)] k : ℝ) : ℂ) := by
    ext k; fin_cases k <;> simp
  have hs0 : ODE.IsConstCoeffSol 2 ![1, 0, (1 : ℝ)] Real.sin :=
    sol_two Real.contDiff_sin fun t ↦ by simp
  have hsin2 : Real.sin (a₂ - a₁) ≠ 0 := by
    rw [show a₂ - a₁ = -(a₁ - a₂) by ring, Real.sin_neg, neg_ne_zero]; exact hsin
  refine ⟨fun α _ ↦ ?_, fun i j α β ↦ ?_⟩
  · dsimp only; rcases fin2_cases α with rfl | rfl
    · rw [show trigTwoNodeBase I a₁ a₂ 0 0 = I.domRestrict fun t : ℝ ↦
        ((Real.sin (t - a₂) / Real.sin (a₁ - a₂) : ℝ) : ℂ) from rfl]
      exact restrict_mem_sol_of_real hI hc
        (isConstCoeffSol_congr (funext fun t ↦ by simp [div_eq_inv_mul])
          ((isConstCoeffSol_shift hs0 a₂).smul (Real.sin (a₁ - a₂))⁻¹))
    · rw [show trigTwoNodeBase I a₁ a₂ 1 0 = I.domRestrict fun t : ℝ ↦
        ((Real.sin (t - a₁) / Real.sin (a₂ - a₁) : ℝ) : ℂ) from rfl]
      exact restrict_mem_sol_of_real hI hc
        (isConstCoeffSol_congr (funext fun t ↦ by simp [div_eq_inv_mul])
          ((isConstCoeffSol_shift hs0 a₁).smul (Real.sin (a₂ - a₁))⁻¹))
  · have hj0 : j.1 = 0 := by have := j.isLt; fin_cases i <;> simp_all
    have hβ0 : β.1 = 0 := by have := β.isLt; fin_cases α <;> simp_all
    rw [hj0, hβ0, ODE.iteratedDerivOn_zero_mem _ (hs.mem i)]; dsimp only
    rw [trigTwoNodeBase_apply]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases α with rfl | rfl <;> simp [hsin, hsin2]

/-- **Linear independence** of the two-node trigonometric standard base on any open set `I`. -/
theorem exa_1T_linearIndependent {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ : ℝ}
    (hs : IsHermiteInterpSystem I 2 ![a₁, a₂] ![1, 1]) (hsin : Real.sin (a₁ - a₂) ≠ 0) :
    LinearIndependent ℂ (fun p : Σ _ : Fin 2, Fin 1 ↦ trigTwoNodeBase I a₁ a₂ p.1 p.2) :=
  linearIndependent_constMult hI (fun α ↦ by fin_cases α <;> rfl) hs
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace 2 _ I) (exa_1T hI hs hsin)

/-- **Spanning property** of the two-node trigonometric standard base on an open order-connected
set `I`. -/
theorem exa_1T_span_eq {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {a₁ a₂ : ℝ}
    (hs : IsHermiteInterpSystem I 2 ![a₁, a₂] ![1, 1]) (hsin : Real.sin (a₁ - a₂) ≠ 0) :
    Submodule.span ℂ
        (Set.range fun p : Σ _ : Fin 2, Fin 1 ↦ trigTwoNodeBase I a₁ a₂ p.1 p.2) =
      ODE.constCoeffSolSpaceOn 2 ![1, 0, (1 : ℂ)] I :=
  span_eq_constMult hI hIc (fun α ↦ by fin_cases α <;> rfl) hs
    (rfl : (![1, 0, (1 : ℂ)] : Fin 3 → ℂ) 2 = 1) (exa_1T hI hs hsin)

end Example1T

/-! ### 4. Example 2HT: Two-Node Hermite Hyperbolic-Trigonometric Base -/

section Example2HT

/-- Fundamental system `(sinh(t - a₂), cosh(t - a₂), sin(t - a₂), cos(t - a₂))` for
`y^(4) - y = 0` on `I ⊆ ℝ`. -/
noncomputable def hyperbolicTrigFourBasis (I : Set ℝ) (a₂ : ℝ) : Fin 4 → (I → ℂ) :=
  fun k t ↦
    if k = 0 then (Real.sinh (t.1 - a₂) : ℂ)
    else if k = 1 then (Real.cosh (t.1 - a₂) : ℂ)
    else if k = 2 then (Real.sin (t.1 - a₂) : ℂ) else (Real.cos (t.1 - a₂) : ℂ)

theorem hyperbolicTrigFourBasis_def (I : Set ℝ) (a₂ : ℝ) :
    hyperbolicTrigFourBasis I a₂ = fun k t ↦
      if k = 0 then (Real.sinh (t.1 - a₂) : ℂ)
      else if k = 1 then (Real.cosh (t.1 - a₂) : ℂ)
      else if k = 2 then (Real.sin (t.1 - a₂) : ℂ) else (Real.cos (t.1 - a₂) : ℂ) := rfl

@[simp, grind =]
theorem hyperbolicTrigFourBasis_apply (I : Set ℝ) (a₂ : ℝ) (k : Fin 4) (t : I) :
    hyperbolicTrigFourBasis I a₂ k t =
      if k = 0 then (Real.sinh (t.1 - a₂) : ℂ)
      else if k = 1 then (Real.cosh (t.1 - a₂) : ℂ)
      else if k = 2 then (Real.sin (t.1 - a₂) : ℂ) else (Real.cos (t.1 - a₂) : ℂ) := rfl

/-- Every function in `hyperbolicTrigFourBasis I a₂` belongs to `ker (f ↦ f^(4) - f)` on open
`I`. -/
theorem hyperbolicTrigFourBasis_mem {I : Set ℝ} (hI : IsOpen I) (a₂ : ℝ) (k : Fin 4) :
    hyperbolicTrigFourBasis I a₂ k ∈ ODE.constCoeffSolSpaceOn 4 ![-1, 0, 0, 0, (1 : ℂ)] I := by
  have hc : (![-1, 0, 0, 0, (1 : ℂ)] : Fin 5 → ℂ) =
      fun j ↦ ((![-1, 0, 0, 0, (1 : ℝ)] j : ℝ) : ℂ) := by ext j; fin_cases j <;> simp
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · exact restrict_mem_sol_of_real hI hc
      (isConstCoeffSol_shift (sol_four Real.contDiff_sinh fun t ↦ by simp) a₂)
  · exact restrict_mem_sol_of_real hI hc
      (isConstCoeffSol_shift (sol_four Real.contDiff_cosh fun t ↦ by simp) a₂)
  · exact restrict_mem_sol_of_real hI hc
      (isConstCoeffSol_shift (sol_four Real.contDiff_sin fun t ↦ by simp) a₂)
  · exact restrict_mem_sol_of_real hI hc
      (isConstCoeffSol_shift (sol_four Real.contDiff_cos fun t ↦ by simp) a₂)

private lemma hyperbolicTrigFourBasis_iteratedDerivOn {I : Set ℝ} (hI : IsOpen I) (a₂ : ℝ)
    (α : Fin 4) {t : ℝ} (ht : t ∈ I) (j : ℕ) :
    ODE.iteratedDerivOn I j (hyperbolicTrigFourBasis I a₂ α) t =
      if α = 0 then ((iteratedDeriv j Real.sinh (t - a₂) : ℝ) : ℂ)
      else if α = 1 then ((iteratedDeriv j Real.cosh (t - a₂) : ℝ) : ℂ)
      else if α = 2 then ((iteratedDeriv j Real.sin (t - a₂) : ℝ) : ℂ)
      else ((iteratedDeriv j Real.cos (t - a₂) : ℝ) : ℂ) := by
  rcases fin4_cases α with rfl | rfl | rfl | rfl <;> simp only [↓reduceIte, Fin.reduceEq]
  · exact (iteratedDerivOn_ofReal_restrict hI j (fun s ↦ Real.sinh (s - a₂)) ht).trans
      (congrArg Complex.ofReal (iteratedDeriv_sub_const_eval j Real.sinh a₂ t))
  · exact (iteratedDerivOn_ofReal_restrict hI j (fun s ↦ Real.cosh (s - a₂)) ht).trans
      (congrArg Complex.ofReal (iteratedDeriv_sub_const_eval j Real.cosh a₂ t))
  · exact (iteratedDerivOn_ofReal_restrict hI j (fun s ↦ Real.sin (s - a₂)) ht).trans
      (congrArg Complex.ofReal (iteratedDeriv_sub_const_eval j Real.sin a₂ t))
  · exact (iteratedDerivOn_ofReal_restrict hI j (fun s ↦ Real.cos (s - a₂)) ht).trans
      (congrArg Complex.ofReal (iteratedDeriv_sub_const_eval j Real.cos a₂ t))

/-- **Generalized Hermite Wronskian** of `hyperbolicTrigFourBasis I a₂` at `(![a₁, a₂], ![2, 2])`:
`W_{a₁,a₂}^{2,2}(ω₁, ω₂, ω₃, ω₄) = 2 - 2 * cosh(a₁ - a₂) * cos(a₁ - a₂)`. -/
theorem exa_2HT_wronskian {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ : ℝ}
    (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) :
    hermiteWronskian I ![a₁, a₂] ![2, 2] (by norm_num) (hyperbolicTrigFourBasis I a₂) =
      ((2 - 2 * Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂) : ℝ) : ℂ) := by
  have hm : ∑ i : Fin 2, ![2, 2] i = 4 := by norm_num
  let S := Real.sinh (a₁ - a₂); let C := Real.cosh (a₁ - a₂)
  let s := Real.sin (a₁ - a₂); let c := Real.cos (a₁ - a₂)
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun α β ↦
    if α = 0 then (if β = 0 then S else if β = 1 then C else if β = 2 then 0 else 1)
    else if α = 1 then (if β = 0 then C else if β = 1 then S else if β = 2 then 1 else 0)
    else if α = 2 then (if β = 0 then s else if β = 1 then c else if β = 2 then 0 else 1)
    else (if β = 0 then c else if β = 1 then -s else if β = 2 then 1 else 0)
  rw [hermiteWronskian_eq_ofReal_det hm (M := M) fun α β ↦ ?_]
  · congr 1; rw [det_four_of_matrix]; simp only [M, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
    calc _ = (C ^ 2 - S ^ 2) + (s ^ 2 + c ^ 2) - 2 * C * c := by ring
      _ = 2 - 2 * C * c := by rw [Real.cosh_sq_sub_sinh_sq, Real.sin_sq_add_cos_sq]; ring
  · rcases fin4_cases β with rfl | rfl | rfl | rfl <;> [
      (rw [hermiteIndexEquiv_eq_of_symm_val hm 0 0 ⟨0, by decide⟩ rfl]; dsimp
       rw [hyperbolicTrigFourBasis_iteratedDerivOn hI a₂ α ha₁ 0]);
      (rw [hermiteIndexEquiv_eq_of_symm_val hm 1 0 ⟨1, by decide⟩ rfl]; dsimp
       rw [hyperbolicTrigFourBasis_iteratedDerivOn hI a₂ α ha₁ 1]);
      (rw [hermiteIndexEquiv_eq_of_symm_val hm 2 1 ⟨0, by decide⟩ rfl]; dsimp
       rw [hyperbolicTrigFourBasis_iteratedDerivOn hI a₂ α ha₂ 0]);
      (rw [hermiteIndexEquiv_eq_of_symm_val hm 3 1 ⟨1, by decide⟩ rfl]; dsimp
       rw [hyperbolicTrigFourBasis_iteratedDerivOn hI a₂ α ha₂ 1])] <;>
      rcases fin4_cases α with rfl | rfl | rfl | rfl <;> simp [M, S, C, s, c]

/-- Nonvanishing of `hermiteWronskian` of `hyperbolicTrigFourBasis I a₂` at `(![a₁, a₂], ![2, 2])`
under `cosh(a₁ - a₂) * cos(a₁ - a₂) ≠ 1`. -/
theorem exa_2HT_wronskian_ne_zero {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ : ℝ}
    (ha₁ : a₁ ∈ I) (ha₂ : a₂ ∈ I) (hcc : Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂) ≠ 1) :
    hermiteWronskian I ![a₁, a₂] ![2, 2] (by norm_num) (hyperbolicTrigFourBasis I a₂) ≠ 0 := by
  rw [exa_2HT_wronskian hI ha₁ ha₂, ne_eq, Complex.ofReal_eq_zero]; intro h; exact hcc (by linarith)

/-- **Linear independence** of `hyperbolicTrigFourBasis I a₂` on any nonempty open set `I`. -/
theorem hyperbolicTrigFourBasis_linearIndependent {I : Set ℝ} (hI : IsOpen I)
    (hIne : I.Nonempty) (a₂ : ℝ) :
    LinearIndependent ℂ (hyperbolicTrigFourBasis I a₂) := by
  obtain ⟨t₀, ht₀⟩ := hIne; have hm : ∑ _ : Fin 1, (4 : ℕ) = 4 := by norm_num
  have hW : hermiteWronskian I (fun _ : Fin 1 ↦ t₀) (fun _ : Fin 1 ↦ 4) hm
      (hyperbolicTrigFourBasis I a₂) ≠ 0 := by
    let S := Real.sinh (t₀ - a₂); let C := Real.cosh (t₀ - a₂)
    let s := Real.sin (t₀ - a₂); let c := Real.cos (t₀ - a₂)
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun α β ↦
      if α = 0 then (if β = 0 then S else if β = 1 then C else if β = 2 then S else C)
      else if α = 1 then (if β = 0 then C else if β = 1 then S else if β = 2 then C else S)
      else if α = 2 then (if β = 0 then s else if β = 1 then c else if β = 2 then -s else -c)
      else (if β = 0 then c else if β = 1 then -s else if β = 2 then -c else s)
    rw [hermiteWronskian_eq_ofReal_det hm (M := M) fun α β ↦ ?_, ne_eq, Complex.ofReal_eq_zero,
      det_four_of_matrix]
    · simp only [M, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
      calc _ = 4 * (C ^ 2 - S ^ 2) * (s ^ 2 + c ^ 2) := by ring
        _ ≠ 0 := by rw [Real.cosh_sq_sub_sinh_sq, Real.sin_sq_add_cos_sq]; norm_num
    · rw [hermiteIndexEquiv_eq_of_symm_val hm β 0 ⟨β.1, β.isLt⟩ (by simp)]; dsimp
      rw [hyperbolicTrigFourBasis_iteratedDerivOn hI a₂ α ht₀ β.1]
      rcases fin4_cases β with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases α with rfl | rfl | rfl | rfl <;> simp [M, S, C, s, c]
  exact linearIndependent_of_hermiteWronskian_ne_zero hI (fun _ ↦ ht₀) hm (fun _ ↦ by omega)
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace 4 _ I) (hyperbolicTrigFourBasis_mem hI a₂) hW

/-- **Spanning property** of `hyperbolicTrigFourBasis I a₂` on any nonempty convex open set `I`. -/
theorem hyperbolicTrigFourBasis_span_eq {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (hIc : Convex ℝ I) (a₂ : ℝ) :
    Submodule.span ℂ (Set.range (hyperbolicTrigFourBasis I a₂)) =
      ODE.constCoeffSolSpaceOn 4 ![-1, 0, 0, 0, (1 : ℂ)] I :=
  span_eq_of_li_solSpace hI hIne hIc (by decide) rfl
    (hyperbolicTrigFourBasis_mem hI a₂) (hyperbolicTrigFourBasis_linearIndependent hI hIne a₂)

/-- The two-node Hermite hyperbolic-trigonometric standard base functions for `y^(4) - y = 0` on
`I ⊆ ℝ`, defined via `2 × 2` matrix determinants. -/
noncomputable def hyperbolicTrigTwoNodeBase (I : Set ℝ) (a₁ a₂ : ℝ) :
    Fin 2 → Fin 2 → (I → ℂ) :=
  fun i j t ↦
    let W := 2 - 2 * Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂)
    let A := Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)
    let B := Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)
    let B' := Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)
    let d := if i = 0 then
      if j = 0 then (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
        Real.sinh (t.1 - a₂) - Real.sin (t.1 - a₂)) else (if k = 0 then B else
        Real.cosh (t.1 - a₂) - Real.cos (t.1 - a₂))).det
      else (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
        Real.cosh (t.1 - a₂) - Real.cos (t.1 - a₂)) else (if k = 0 then B' else
        Real.sinh (t.1 - a₂) - Real.sin (t.1 - a₂))).det
    else
      if j = 0 then (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
        -Real.sinh (t.1 - a₁) + Real.sin (t.1 - a₁)) else (if k = 0 then B else
        Real.cosh (t.1 - a₁) - Real.cos (t.1 - a₁))).det
      else (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
        -Real.cosh (t.1 - a₁) + Real.cos (t.1 - a₁)) else (if k = 0 then B' else
        Real.sinh (t.1 - a₁) - Real.sin (t.1 - a₁))).det
    ((d / W : ℝ) : ℂ)

theorem hyperbolicTrigTwoNodeBase_def (I : Set ℝ) (a₁ a₂ : ℝ) :
    hyperbolicTrigTwoNodeBase I a₁ a₂ = fun i j t ↦
      let W := 2 - 2 * Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂)
      let A := Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)
      let B := Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)
      let B' := Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)
      let d := if i = 0 then
        if j = 0 then (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          Real.sinh (t.1 - a₂) - Real.sin (t.1 - a₂)) else (if k = 0 then B else
          Real.cosh (t.1 - a₂) - Real.cos (t.1 - a₂))).det
        else (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          Real.cosh (t.1 - a₂) - Real.cos (t.1 - a₂)) else (if k = 0 then B' else
          Real.sinh (t.1 - a₂) - Real.sin (t.1 - a₂))).det
      else
        if j = 0 then (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          -Real.sinh (t.1 - a₁) + Real.sin (t.1 - a₁)) else (if k = 0 then B else
          Real.cosh (t.1 - a₁) - Real.cos (t.1 - a₁))).det
        else (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          -Real.cosh (t.1 - a₁) + Real.cos (t.1 - a₁)) else (if k = 0 then B' else
          Real.sinh (t.1 - a₁) - Real.sin (t.1 - a₁))).det
      ((d / W : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem hyperbolicTrigTwoNodeBase_apply (I : Set ℝ) (a₁ a₂ : ℝ) (i j : Fin 2) (t : I) :
    hyperbolicTrigTwoNodeBase I a₁ a₂ i j t =
      let W := 2 - 2 * Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂)
      let A := Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)
      let B := Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)
      let B' := Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)
      let d := if i = 0 then
        if j = 0 then (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          Real.sinh (t.1 - a₂) - Real.sin (t.1 - a₂)) else (if k = 0 then B else
          Real.cosh (t.1 - a₂) - Real.cos (t.1 - a₂))).det
        else (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          Real.cosh (t.1 - a₂) - Real.cos (t.1 - a₂)) else (if k = 0 then B' else
          Real.sinh (t.1 - a₂) - Real.sin (t.1 - a₂))).det
      else
        if j = 0 then (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          -Real.sinh (t.1 - a₁) + Real.sin (t.1 - a₁)) else (if k = 0 then B else
          Real.cosh (t.1 - a₁) - Real.cos (t.1 - a₁))).det
        else (Matrix.of fun r k : Fin 2 ↦ if r = 0 then (if k = 0 then A else
          -Real.cosh (t.1 - a₁) + Real.cos (t.1 - a₁)) else (if k = 0 then B' else
          Real.sinh (t.1 - a₁) - Real.sin (t.1 - a₁))).det
      ((d / W : ℝ) : ℂ) := rfl

private noncomputable def twoNodeHTReal (a₁ a₂ : ℝ) (i j : Fin 2) (t : ℝ) : ℝ :=
  let W := 2 - 2 * Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂)
  let A := Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)
  let B := Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)
  let B' := Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)
  if i = 0 then
    if j = 0 then (A * (Real.cosh (t - a₂) - Real.cos (t - a₂)) -
      B * (Real.sinh (t - a₂) - Real.sin (t - a₂))) / W
    else (A * (Real.sinh (t - a₂) - Real.sin (t - a₂)) -
      B' * (Real.cosh (t - a₂) - Real.cos (t - a₂))) / W
  else
    if j = 0 then (A * (Real.cosh (t - a₁) - Real.cos (t - a₁)) -
      B * (-Real.sinh (t - a₁) + Real.sin (t - a₁))) / W
    else (A * (Real.sinh (t - a₁) - Real.sin (t - a₁)) -
      B' * (-Real.cosh (t - a₁) + Real.cos (t - a₁))) / W

private lemma hyperbolicTrigTwoNodeBase_eq_restrict (I : Set ℝ) (a₁ a₂ : ℝ) (i j : Fin 2) :
    hyperbolicTrigTwoNodeBase I a₁ a₂ i j =
      I.domRestrict fun t : ℝ ↦ (twoNodeHTReal a₁ a₂ i j t : ℂ) := by
  ext ⟨t, ht⟩; rw [hyperbolicTrigTwoNodeBase_apply, Set.domRestrict_apply]; dsimp only; congr 1
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp [twoNodeHTReal, Matrix.det_fin_two] <;> ring

private lemma isConstCoeffSol_twoNodeHTReal (a₁ a₂ : ℝ) (i j : Fin 2) :
    ODE.IsConstCoeffSol 4 ![-1, 0, 0, 0, (1 : ℝ)] (twoNodeHTReal a₁ a₂ i j) := by
  let W := 2 - 2 * Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂)
  let A := Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)
  let B := Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)
  let B' := Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)
  have hsh := sol_four Real.contDiff_sinh fun t ↦ by simp
  have hch := sol_four Real.contDiff_cosh fun t ↦ by simp
  have hsn := sol_four Real.contDiff_sin fun t ↦ by simp
  have hcs := sol_four Real.contDiff_cos fun t ↦ by simp
  have h1 (b : ℝ) := (isConstCoeffSol_shift hch b).sub (isConstCoeffSol_shift hcs b)
  have h2 (b : ℝ) := (isConstCoeffSol_shift hsh b).sub (isConstCoeffSol_shift hsn b)
  have h3 (b : ℝ) := (isConstCoeffSol_shift hsh b).neg.add (isConstCoeffSol_shift hsn b)
  have h4 (b : ℝ) := (isConstCoeffSol_shift hch b).neg.add (isConstCoeffSol_shift hcs b)
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · exact isConstCoeffSol_congr (by ext t; simp [twoNodeHTReal, div_eq_inv_mul]; ring)
      ((((h1 a₂).smul A).sub ((h2 a₂).smul B)).smul W⁻¹)
  · exact isConstCoeffSol_congr (by ext t; simp [twoNodeHTReal, div_eq_inv_mul]; ring)
      ((((h2 a₂).smul A).sub ((h1 a₂).smul B')).smul W⁻¹)
  · exact isConstCoeffSol_congr (by ext t; simp [twoNodeHTReal, div_eq_inv_mul]; ring)
      ((((h1 a₁).smul A).sub ((h3 a₁).smul B)).smul W⁻¹)
  · exact isConstCoeffSol_congr (by ext t; simp [twoNodeHTReal, div_eq_inv_mul]; ring)
      ((((h2 a₁).smul A).sub ((h4 a₁).smul B')).smul W⁻¹)

private lemma deriv_twoNodeHTReal (a₁ a₂ : ℝ) (i j : Fin 2) (t : ℝ) :
    deriv (twoNodeHTReal a₁ a₂ i j) t =
      let W := 2 - 2 * Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂)
      let A := Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)
      let B := Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)
      let B' := Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)
      if i = 0 then
        if j = 0 then (A * (Real.sinh (t - a₂) + Real.sin (t - a₂)) -
          B * (Real.cosh (t - a₂) - Real.cos (t - a₂))) / W
        else (A * (Real.cosh (t - a₂) - Real.cos (t - a₂)) -
          B' * (Real.sinh (t - a₂) + Real.sin (t - a₂))) / W
      else
        if j = 0 then (A * (Real.sinh (t - a₁) + Real.sin (t - a₁)) -
          B * (-Real.cosh (t - a₁) + Real.cos (t - a₁))) / W
        else (A * (Real.cosh (t - a₁) - Real.cos (t - a₁)) -
          B' * (-Real.sinh (t - a₁) - Real.sin (t - a₁))) / W := by
  have hd (b : ℝ) : DifferentiableAt ℝ (fun s : ℝ ↦ s - b) t :=
    differentiableAt_id.sub (differentiableAt_const b)
  have hdv (b : ℝ) : deriv (fun s : ℝ ↦ s - b) t = 1 := by rw [deriv_sub_const, deriv_id'']
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    simp only [↓reduceIte, Fin.reduceEq] <;> unfold twoNodeHTReal <;>
    simp only [↓reduceIte, Fin.reduceEq]
  · rw [deriv_div_const, deriv_fun_sub (by fun_prop) (by fun_prop),
      deriv_const_mul _ (by fun_prop), deriv_const_mul _ (by fun_prop),
      deriv_fun_sub (hd a₂).cosh (hd a₂).cos, deriv_fun_sub (hd a₂).sinh (hd a₂).sin,
      deriv_cosh (hd a₂), deriv_cos (hd a₂), deriv_sinh (hd a₂), deriv_sin (hd a₂), hdv a₂]; ring
  · rw [deriv_div_const, deriv_fun_sub (by fun_prop) (by fun_prop),
      deriv_const_mul _ (by fun_prop), deriv_const_mul _ (by fun_prop),
      deriv_fun_sub (hd a₂).sinh (hd a₂).sin, deriv_fun_sub (hd a₂).cosh (hd a₂).cos,
      deriv_sinh (hd a₂), deriv_sin (hd a₂), deriv_cosh (hd a₂), deriv_cos (hd a₂), hdv a₂]; ring
  · rw [deriv_div_const, deriv_fun_sub (by fun_prop) (by fun_prop),
      deriv_const_mul _ (by fun_prop), deriv_const_mul _ (by fun_prop),
      deriv_fun_sub (hd a₁).cosh (hd a₁).cos, deriv_fun_add (by fun_prop) (by fun_prop),
      show (fun t : ℝ ↦ -Real.sinh (t - a₁)) = -(fun t ↦ Real.sinh (t - a₁)) from rfl,
      deriv.neg, deriv_cosh (hd a₁), deriv_cos (hd a₁), deriv_sinh (hd a₁),
      deriv_sin (hd a₁), hdv a₁]; ring
  · rw [deriv_div_const, deriv_fun_sub (by fun_prop) (by fun_prop),
      deriv_const_mul _ (by fun_prop), deriv_const_mul _ (by fun_prop),
      deriv_fun_sub (hd a₁).sinh (hd a₁).sin, deriv_fun_add (by fun_prop) (by fun_prop),
      show (fun t : ℝ ↦ -Real.cosh (t - a₁)) = -(fun t ↦ Real.cosh (t - a₁)) from rfl,
      deriv.neg, deriv_sinh (hd a₁), deriv_sin (hd a₁), deriv_cosh (hd a₁),
      deriv_cos (hd a₁), hdv a₁]; ring

private lemma twoNodeHTReal_kronecker (a₁ a₂ : ℝ)
    (hcc : Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂) ≠ 1) (i j α β : Fin 2) :
    iteratedDeriv j.1 (twoNodeHTReal a₁ a₂ α β) (![a₁, a₂] i) =
      if i = α ∧ j.1 = β.1 then 1 else 0 := by
  have hWne : 2 - 2 * Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂) ≠ 0 := fun h ↦ hcc (by linarith)
  have hneg : a₂ - a₁ = -(a₁ - a₂) := by ring
  have ha1 : ![a₁, a₂] 0 = a₁ := rfl; have ha2 : ![a₁, a₂] 1 = a₂ := rfl
  rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;>
    rcases fin2_cases α with rfl | rfl <;> rcases fin2_cases β with rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one,
      deriv_twoNodeHTReal, ha1, ha2, twoNodeHTReal, ↓reduceIte, and_self, zero_ne_one, one_ne_zero]
  · rw [show (Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)) *
        (Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)) - (Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)) *
        (Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)) = 2 - 2 * Real.cosh (a₁ - a₂) *
        Real.cos (a₁ - a₂) by rw [← hyperbolicTrig_det_id]; ring, div_self hWne]
  · simp [show ∀ x y : ℝ, x * y - y * x = 0 from fun _ _ ↦ by ring]
  · simp
  · simp
  · simp
  · simp
  · rw [hneg, Real.cosh_neg, Real.cos_neg, Real.sinh_neg, Real.sin_neg,
      show (Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)) *
        (Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)) - (Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)) *
        (-(-Real.sinh (a₁ - a₂)) + -Real.sin (a₁ - a₂)) = 2 - 2 * Real.cosh (a₁ - a₂) *
        Real.cos (a₁ - a₂) by rw [← hyperbolicTrig_det_id]; ring, div_self hWne]
  · rw [hneg, Real.cosh_neg, Real.cos_neg, Real.sinh_neg, Real.sin_neg,
      show (Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)) *
        (-Real.sinh (a₁ - a₂) - -Real.sin (a₁ - a₂)) - (Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)) *
        (-Real.cosh (a₁ - a₂) + Real.cos (a₁ - a₂)) = 0 by ring, zero_div]; simp
  · simp [show ∀ x y : ℝ, x * y - y * x = 0 from fun _ _ ↦ by ring]
  · rw [show (Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)) *
        (Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)) - (Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)) *
        (Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)) = 2 - 2 * Real.cosh (a₁ - a₂) *
        Real.cos (a₁ - a₂) by rw [← hyperbolicTrig_det_id]; ring, div_self hWne]
  · simp
  · simp
  · simp
  · simp
  · rw [hneg, Real.cosh_neg, Real.cos_neg, Real.sinh_neg, Real.sin_neg,
      show (Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)) *
        (-Real.sinh (a₁ - a₂) + -Real.sin (a₁ - a₂)) - (Real.sinh (a₁ - a₂) + Real.sin (a₁ - a₂)) *
        (-Real.cosh (a₁ - a₂) + Real.cos (a₁ - a₂)) = 0 by ring, zero_div]; simp
  · rw [hneg, Real.cosh_neg, Real.cos_neg, Real.sinh_neg, Real.sin_neg,
      show (Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)) *
        (Real.cosh (a₁ - a₂) - Real.cos (a₁ - a₂)) - (Real.sinh (a₁ - a₂) - Real.sin (a₁ - a₂)) *
        (-(-Real.sinh (a₁ - a₂)) - -Real.sin (a₁ - a₂)) = 2 - 2 * Real.cosh (a₁ - a₂) *
        Real.cos (a₁ - a₂) by rw [← hyperbolicTrig_det_id]; ring, div_self hWne]

/-- **Example 2HT**: for nodes `a₁ < a₂` in an open set `I` with
`cosh(a₁ - a₂) * cos(a₁ - a₂) ≠ 1`, `hyperbolicTrigTwoNodeBase I a₁ a₂` forms the standard
Hermite base of `ker (f ↦ f^(4) - f)` on `I` with respect to `(![a₁, a₂], ![2, 2])`. -/
theorem exa_2HT {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ : ℝ}
    (hs : IsHermiteInterpSystem I 4 ![a₁, a₂] ![2, 2])
    (hcc : Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂) ≠ 1) :
    IsStandardHermiteBase I ![a₁, a₂] ![2, 2]
      (ODE.constCoeffSolSpaceOn 4 ![-1, 0, 0, 0, (1 : ℂ)] I)
      (fun α β ↦ hyperbolicTrigTwoNodeBase I a₁ a₂ α ⟨β.1, by fin_cases α <;> exact β.2⟩) := by
  have hc : (![-1, 0, 0, 0, (1 : ℂ)] : Fin 5 → ℂ) =
      fun j ↦ ((![-1, 0, 0, 0, (1 : ℝ)] j : ℝ) : ℂ) := by ext j; fin_cases j <;> simp
  refine ⟨fun α β ↦ ?_, fun i j α β ↦ ?_⟩
  · dsimp only; rw [hyperbolicTrigTwoNodeBase_eq_restrict]
    exact restrict_mem_sol_of_real hI hc (isConstCoeffSol_twoNodeHTReal a₁ a₂ α _)
  · let j' : Fin 2 := ⟨j.1, by fin_cases i <;> exact j.isLt⟩
    let β' : Fin 2 := ⟨β.1, by fin_cases α <;> exact β.2⟩
    change ODE.iteratedDerivOn I j'.1 (hyperbolicTrigTwoNodeBase I a₁ a₂ α β') (![a₁, a₂] i) =
      if i = α ∧ j'.1 = β'.1 then 1 else 0
    rw [hyperbolicTrigTwoNodeBase_eq_restrict, iteratedDerivOn_ofReal_restrict hI j'.1 _ (hs.mem i),
      twoNodeHTReal_kronecker a₁ a₂ hcc i j' α β']; split_ifs <;> simp

/-- **Linear independence** of `hyperbolicTrigTwoNodeBase I a₁ a₂` on any open set `I`. -/
theorem exa_2HT_linearIndependent {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ : ℝ}
    (hs : IsHermiteInterpSystem I 4 ![a₁, a₂] ![2, 2])
    (hcc : Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂) ≠ 1) :
    LinearIndependent ℂ
      (fun p : Σ _ : Fin 2, Fin 2 ↦ hyperbolicTrigTwoNodeBase I a₁ a₂ p.1 p.2) :=
  linearIndependent_constMult hI (fun α ↦ by fin_cases α <;> rfl) hs
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace 4 _ I) (exa_2HT hI hs hcc)

/-- **Spanning property** of `hyperbolicTrigTwoNodeBase I a₁ a₂` on an open order-connected
set `I`. -/
theorem exa_2HT_span_eq {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {a₁ a₂ : ℝ}
    (hs : IsHermiteInterpSystem I 4 ![a₁, a₂] ![2, 2])
    (hcc : Real.cosh (a₁ - a₂) * Real.cos (a₁ - a₂) ≠ 1) :
    Submodule.span ℂ
        (Set.range fun p : Σ _ : Fin 2, Fin 2 ↦ hyperbolicTrigTwoNodeBase I a₁ a₂ p.1 p.2) =
      ODE.constCoeffSolSpaceOn 4 ![-1, 0, 0, 0, (1 : ℂ)] I :=
  span_eq_constMult hI hIc (fun α ↦ by fin_cases α <;> rfl) hs
    (rfl : (![-1, 0, 0, 0, (1 : ℂ)] : Fin 5 → ℂ) 4 = 1) (exa_2HT hI hs hcc)

end Example2HT

/-! ### 5. Example 5H: Three-Node Hyperbolic Standard Base -/

section Example5H

/-- Fundamental system `(1, cosh(t - a₃), sinh(t - a₃))` for `y''' - y' = 0` on `I ⊆ ℝ`. -/
noncomputable def hyperbolicThreeBasis (I : Set ℝ) (a₃ : ℝ) : Fin 3 → (I → ℂ) :=
  fun k t ↦ if k = 0 then 1
    else if k = 1 then (Real.cosh (t.1 - a₃) : ℂ) else (Real.sinh (t.1 - a₃) : ℂ)

theorem hyperbolicThreeBasis_def (I : Set ℝ) (a₃ : ℝ) :
    hyperbolicThreeBasis I a₃ = fun k t ↦ if k = 0 then 1
      else if k = 1 then (Real.cosh (t.1 - a₃) : ℂ) else (Real.sinh (t.1 - a₃) : ℂ) := rfl

@[simp, grind =]
theorem hyperbolicThreeBasis_apply (I : Set ℝ) (a₃ : ℝ) (k : Fin 3) (t : I) :
    hyperbolicThreeBasis I a₃ k t = if k = 0 then 1
      else if k = 1 then (Real.cosh (t.1 - a₃) : ℂ) else (Real.sinh (t.1 - a₃) : ℂ) := rfl

/-- Every function in `hyperbolicThreeBasis I a₃` belongs to `ker (f ↦ f''' - f')` on open `I`. -/
theorem hyperbolicThreeBasis_mem {I : Set ℝ} (hI : IsOpen I) (a₃ : ℝ) (k : Fin 3) :
    hyperbolicThreeBasis I a₃ k ∈ ODE.constCoeffSolSpaceOn 3 ![0, -1, 0, (1 : ℂ)] I := by
  have hc : (![0, -1, 0, (1 : ℂ)] : Fin 4 → ℂ) = fun j ↦ ((![0, -1, 0, (1 : ℝ)] j : ℝ) : ℂ) := by
    ext j; fin_cases j <;> simp
  rcases fin3_cases k with rfl | rfl | rfl
  · exact restrict_mem_sol_of_real hI hc
      (sol_three contDiff_const fun t ↦ by simp [iteratedDeriv_const])
  · exact restrict_mem_sol_of_real hI hc
      (isConstCoeffSol_shift (sol_three Real.contDiff_cosh fun t ↦ by simp) a₃)
  · exact restrict_mem_sol_of_real hI hc
      (isConstCoeffSol_shift (sol_three Real.contDiff_sinh fun t ↦ by simp) a₃)

private lemma hyperbolicThreeBasis_iteratedDerivOn {I : Set ℝ} (hI : IsOpen I) (a₃ : ℝ)
    (α : Fin 3) {t : ℝ} (ht : t ∈ I) (j : ℕ) :
    ODE.iteratedDerivOn I j (hyperbolicThreeBasis I a₃ α) t =
      if α = 0 then ((iteratedDeriv j (fun _ : ℝ ↦ (1 : ℝ)) t : ℝ) : ℂ)
      else if α = 1 then ((iteratedDeriv j Real.cosh (t - a₃) : ℝ) : ℂ)
      else ((iteratedDeriv j Real.sinh (t - a₃) : ℝ) : ℂ) := by
  rcases fin3_cases α with rfl | rfl | rfl <;> simp only [↓reduceIte, Fin.reduceEq]
  · exact iteratedDerivOn_ofReal_restrict hI j (fun _ ↦ 1) ht
  · exact (iteratedDerivOn_ofReal_restrict hI j (fun s ↦ Real.cosh (s - a₃)) ht).trans
      (congrArg Complex.ofReal (iteratedDeriv_sub_const_eval j Real.cosh a₃ t))
  · exact (iteratedDerivOn_ofReal_restrict hI j (fun s ↦ Real.sinh (s - a₃)) ht).trans
      (congrArg Complex.ofReal (iteratedDeriv_sub_const_eval j Real.sinh a₃ t))

private lemma sinh_sum_three_eq_prod {x y z : ℝ} (hxyz : x + y + z = 0) :
    Real.sinh (2 * x) + Real.sinh (2 * y) + Real.sinh (2 * z) =
      4 * Real.sinh x * Real.sinh y * Real.sinh z := by
  have hz : z = -(x + y) := by linarith
  subst hz
  rw [show 2 * -(x + y) = -(2 * x + 2 * y) by ring, Real.sinh_neg,
    Real.sinh_add (2 * x) (2 * y), Real.sinh_two_mul, Real.cosh_two_mul,
    Real.sinh_two_mul, Real.cosh_two_mul]
  have h1 : 2 * Real.sinh x * Real.cosh x + 2 * Real.sinh y * Real.cosh y +
      -(2 * Real.sinh x * Real.cosh x * (Real.cosh y ^ 2 + Real.sinh y ^ 2) +
        (Real.cosh x ^ 2 + Real.sinh x ^ 2) * (2 * Real.sinh y * Real.cosh y)) =
      2 * Real.sinh x * Real.cosh x *
        ((Real.cosh y ^ 2 - Real.sinh y ^ 2) - (Real.cosh y ^ 2 + Real.sinh y ^ 2)) +
      2 * Real.sinh y * Real.cosh y *
        ((Real.cosh x ^ 2 - Real.sinh x ^ 2) - (Real.cosh x ^ 2 + Real.sinh x ^ 2)) := by
    rw [Real.cosh_sq_sub_sinh_sq y, Real.cosh_sq_sub_sinh_sq x]; ring
  rw [h1, Real.sinh_neg, Real.sinh_add x y]; ring

/-- **Generalized Hermite Wronskian** of `hyperbolicThreeBasis I a₃` at
`(![a₁, a₂, a₃], ![1, 1, 1])`:
`W_{a₁,a₂,a₃}^{1,1,1} = sinh(a₃ - a₂) + sinh(a₁ - a₃) + sinh(a₂ - a₁)
  = 4 * sinh((a₁ - a₃)/2) * sinh((a₂ - a₁)/2) * sinh((a₃ - a₂)/2) ≠ 0`. -/
theorem exa_5H_wronskian {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ a₃ : ℝ}
    (hs : IsHermiteInterpSystem I 3 ![a₁, a₂, a₃] ![1, 1, 1]) :
    hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (hyperbolicThreeBasis I a₃) =
        ((Real.sinh (a₃ - a₂) + Real.sinh (a₁ - a₃) + Real.sinh (a₂ - a₁) : ℝ) : ℂ) ∧
      hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (hyperbolicThreeBasis I a₃) =
        ((4 * Real.sinh ((a₁ - a₃) / 2) * Real.sinh ((a₂ - a₁) / 2) *
          Real.sinh ((a₃ - a₂) / 2) : ℝ) : ℂ) ∧
      hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (hyperbolicThreeBasis I a₃) ≠ 0 := by
  have hW : hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (hyperbolicThreeBasis I a₃) =
      ((Real.cosh (a₁ - a₃) * Real.sinh (a₂ - a₃) - Real.cosh (a₂ - a₃) * Real.sinh (a₁ - a₃) -
        Real.sinh (a₂ - a₃) + Real.sinh (a₁ - a₃) : ℝ) : ℂ) := by
    refine threeBasis_wronskian_aux (φ := Real.cosh) (ψ := Real.sinh)
      (fun β ↦ by rw [hyperbolicThreeBasis_iteratedDerivOn hI a₃ 0 (hs.mem β) 0]; simp)
      (fun β ↦ by rw [hyperbolicThreeBasis_iteratedDerivOn hI a₃ 1 (hs.mem β) 0]
                  rcases fin3_cases β with rfl | rfl | rfl <;> simp)
      (fun β ↦ by rw [hyperbolicThreeBasis_iteratedDerivOn hI a₃ 2 (hs.mem β) 0]
                  rcases fin3_cases β with rfl | rfl | rfl <;> simp)
  have hW1 : hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (hyperbolicThreeBasis I a₃) =
      ((Real.sinh (a₃ - a₂) + Real.sinh (a₁ - a₃) + Real.sinh (a₂ - a₁) : ℝ) : ℂ) := by
    rw [hW]; congr 1
    rw [show Real.sinh (a₂ - a₁) = Real.sinh (a₂ - a₃) * Real.cosh (a₁ - a₃) -
        Real.cosh (a₂ - a₃) * Real.sinh (a₁ - a₃) by
          rw [show a₂ - a₁ = (a₂ - a₃) - (a₁ - a₃) by ring, Real.sinh_sub],
      show Real.sinh (a₃ - a₂) = -Real.sinh (a₂ - a₃) by
        rw [show a₃ - a₂ = -(a₂ - a₃) by ring, Real.sinh_neg]]; ring
  have hW2 : hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (hyperbolicThreeBasis I a₃) =
      ((4 * Real.sinh ((a₁ - a₃) / 2) * Real.sinh ((a₂ - a₁) / 2) *
        Real.sinh ((a₃ - a₂) / 2) : ℝ) : ℂ) := by
    rw [hW1]; congr 1
    have h := sinh_sum_three_eq_prod (x := (a₁ - a₃) / 2) (y := (a₂ - a₁) / 2)
      (z := (a₃ - a₂) / 2) (by ring)
    rw [show 2 * ((a₁ - a₃) / 2) = a₁ - a₃ by ring, show 2 * ((a₂ - a₁) / 2) = a₂ - a₁ by ring,
      show 2 * ((a₃ - a₂) / 2) = a₃ - a₂ by ring] at h; linarith
  have h12 : a₁ < a₂ := hs.strictMono (by decide : (0 : Fin 3) < 1)
  have h23 : a₂ < a₃ := hs.strictMono (by decide : (1 : Fin 3) < 2)
  refine ⟨hW1, hW2, ?_⟩
  rw [hW2, ne_eq, Complex.ofReal_eq_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Real.sinh_ne_zero.mpr (by linarith)))
    (Real.sinh_ne_zero.mpr (by linarith))) (Real.sinh_ne_zero.mpr (by linarith))

/-- **Linear independence** of `hyperbolicThreeBasis I a₃` on any nonempty open set `I`. -/
theorem hyperbolicThreeBasis_linearIndependent {I : Set ℝ} (hI : IsOpen I)
    (hIne : I.Nonempty) (a₃ : ℝ) :
    LinearIndependent ℂ (hyperbolicThreeBasis I a₃) := by
  let M (t₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun α β ↦
    if α = 0 then (if β = 0 then 1 else 0)
    else if α = 1 then (if β = 1 then Real.sinh (t₀ - a₃) else Real.cosh (t₀ - a₃))
    else (if β = 1 then Real.cosh (t₀ - a₃) else Real.sinh (t₀ - a₃))
  refine threeBasis_singlePoint_li_aux hI hIne (hyperbolicThreeBasis_mem hI a₃) M
    (fun t₀ ↦ ?_) fun t₀ ht₀ α β ↦ ?_
  · rw [Matrix.det_fin_three]; simp only [M, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
    calc _ = -(Real.cosh (t₀ - a₃) ^ 2 - Real.sinh (t₀ - a₃) ^ 2) := by ring
      _ ≠ 0 := by rw [Real.cosh_sq_sub_sinh_sq]; norm_num
  · rw [hyperbolicThreeBasis_iteratedDerivOn hI a₃ α ht₀ β.1]
    rcases fin3_cases β with rfl | rfl | rfl <;> rcases fin3_cases α with rfl | rfl | rfl <;>
      simp [M, iteratedDeriv_const]

/-- **Spanning property** of `hyperbolicThreeBasis I a₃` on any nonempty convex open set `I`. -/
theorem hyperbolicThreeBasis_span_eq {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (hIc : Convex ℝ I) (a₃ : ℝ) :
    Submodule.span ℂ (Set.range (hyperbolicThreeBasis I a₃)) =
      ODE.constCoeffSolSpaceOn 3 ![0, -1, 0, (1 : ℂ)] I :=
  span_eq_of_li_solSpace hI hIne hIc (by decide) rfl
    (hyperbolicThreeBasis_mem hI a₃) (hyperbolicThreeBasis_linearIndependent hI hIne a₃)

/-- The three-node hyperbolic standard base functions for `y''' - y' = 0` on `I ⊆ ℝ`. -/
noncomputable def hyperbolicThreeNodeBase (I : Set ℝ) (a₁ a₂ a₃ : ℝ) :
    Fin 3 → Fin 1 → (I → ℂ) :=
  fun i _ t ↦
    if i = 0 then (((Real.cosh (t.1 - (a₂ + a₃) / 2) - Real.cosh ((a₂ - a₃) / 2)) /
      (Real.cosh (a₁ - (a₂ + a₃) / 2) - Real.cosh ((a₂ - a₃) / 2)) : ℝ) : ℂ)
    else if i = 1 then (((Real.cosh (t.1 - (a₁ + a₃) / 2) - Real.cosh ((a₁ - a₃) / 2)) /
      (Real.cosh (a₂ - (a₁ + a₃) / 2) - Real.cosh ((a₁ - a₃) / 2)) : ℝ) : ℂ)
    else (((Real.cosh (t.1 - (a₁ + a₂) / 2) - Real.cosh ((a₁ - a₂) / 2)) /
      (Real.cosh (a₃ - (a₁ + a₂) / 2) - Real.cosh ((a₁ - a₂) / 2)) : ℝ) : ℂ)

theorem hyperbolicThreeNodeBase_def (I : Set ℝ) (a₁ a₂ a₃ : ℝ) :
    hyperbolicThreeNodeBase I a₁ a₂ a₃ = fun i _ t ↦
      if i = 0 then (((Real.cosh (t.1 - (a₂ + a₃) / 2) - Real.cosh ((a₂ - a₃) / 2)) /
        (Real.cosh (a₁ - (a₂ + a₃) / 2) - Real.cosh ((a₂ - a₃) / 2)) : ℝ) : ℂ)
      else if i = 1 then (((Real.cosh (t.1 - (a₁ + a₃) / 2) - Real.cosh ((a₁ - a₃) / 2)) /
        (Real.cosh (a₂ - (a₁ + a₃) / 2) - Real.cosh ((a₁ - a₃) / 2)) : ℝ) : ℂ)
      else (((Real.cosh (t.1 - (a₁ + a₂) / 2) - Real.cosh ((a₁ - a₂) / 2)) /
        (Real.cosh (a₃ - (a₁ + a₂) / 2) - Real.cosh ((a₁ - a₂) / 2)) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem hyperbolicThreeNodeBase_apply (I : Set ℝ) (a₁ a₂ a₃ : ℝ) (i : Fin 3) (β : Fin 1)
    (t : I) :
    hyperbolicThreeNodeBase I a₁ a₂ a₃ i β t =
      if i = 0 then (((Real.cosh (t.1 - (a₂ + a₃) / 2) - Real.cosh ((a₂ - a₃) / 2)) /
        (Real.cosh (a₁ - (a₂ + a₃) / 2) - Real.cosh ((a₂ - a₃) / 2)) : ℝ) : ℂ)
      else if i = 1 then (((Real.cosh (t.1 - (a₁ + a₃) / 2) - Real.cosh ((a₁ - a₃) / 2)) /
        (Real.cosh (a₂ - (a₁ + a₃) / 2) - Real.cosh ((a₁ - a₃) / 2)) : ℝ) : ℂ)
      else (((Real.cosh (t.1 - (a₁ + a₂) / 2) - Real.cosh ((a₁ - a₂) / 2)) /
        (Real.cosh (a₃ - (a₁ + a₂) / 2) - Real.cosh ((a₁ - a₂) / 2)) : ℝ) : ℂ) := rfl

private lemma isConstCoeffSol_three_hyp_quot (x y z : ℝ) :
    ODE.IsConstCoeffSol 3 ![0, -1, 0, (1 : ℝ)]
      (fun t : ℝ ↦ (Real.cosh (t - y) - Real.cosh z) / (Real.cosh (x - y) - Real.cosh z)) :=
  isConstCoeffSol_congr (by ext t; simp [div_eq_inv_mul])
    (((isConstCoeffSol_shift (sol_three Real.contDiff_cosh fun t ↦ by simp) y).sub
      ((sol_three (f := fun _ ↦ (1 : ℝ)) contDiff_const
        fun t ↦ by simp [iteratedDeriv_const]).smul (Real.cosh z))).smul
      (Real.cosh (x - y) - Real.cosh z)⁻¹)

private lemma cosh_diff_ne_zero {x y z : ℝ} (h1 : x - y ≠ z) (h2 : x - y ≠ -z) :
    Real.cosh (x - y) - Real.cosh z ≠ 0 := by
  rw [cosh_sub_cosh_eq]
  exact mul_ne_zero
    (mul_ne_zero (by norm_num) (Real.sinh_ne_zero.mpr (by intro h; apply h2; linarith)))
    (Real.sinh_ne_zero.mpr (by intro h; apply h1; linarith))

/-- **Example 5H**: for distinct nodes `a₁ < a₂ < a₃` in an open set `I`,
`hyperbolicThreeNodeBase I a₁ a₂ a₃` forms the standard Hermite base of `ker (f ↦ f''' - f')` on
`I` with respect to `(![a₁, a₂, a₃], ![1, 1, 1])`. -/
theorem exa_5H {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ a₃ : ℝ}
    (hs : IsHermiteInterpSystem I 3 ![a₁, a₂, a₃] ![1, 1, 1]) :
    IsStandardHermiteBase I ![a₁, a₂, a₃] ![1, 1, 1]
      (ODE.constCoeffSolSpaceOn 3 ![0, -1, 0, (1 : ℂ)] I)
      (fun α _ ↦ hyperbolicThreeNodeBase I a₁ a₂ a₃ α 0) := by
  have hc : (![0, -1, 0, (1 : ℂ)] : Fin 4 → ℂ) = fun k ↦ ((![0, -1, 0, (1 : ℝ)] k : ℝ) : ℂ) := by
    ext k; fin_cases k <;> simp
  have h12 : a₁ < a₂ := hs.strictMono (by decide : (0 : Fin 3) < 1)
  have h23 : a₂ < a₃ := hs.strictMono (by decide : (1 : Fin 3) < 2)
  have hd1 := cosh_diff_ne_zero (x := a₁) (y := (a₂ + a₃) / 2) (z := (a₂ - a₃) / 2)
    (by linarith) (by linarith)
  have hd2 := cosh_diff_ne_zero (x := a₂) (y := (a₁ + a₃) / 2) (z := (a₁ - a₃) / 2)
    (by linarith) (by linarith)
  have hd3 := cosh_diff_ne_zero (x := a₃) (y := (a₁ + a₂) / 2) (z := (a₁ - a₂) / 2)
    (by linarith) (by linarith)
  refine ⟨fun α _ ↦ ?_, fun i j α β ↦ ?_⟩
  · dsimp only; rcases fin3_cases α with rfl | rfl | rfl <;>
      exact restrict_mem_sol_of_real hI hc (isConstCoeffSol_three_hyp_quot _ _ _)
  · have hj0 : j.1 = 0 := by have := j.isLt; fin_cases i <;> simp_all
    have hβ0 : β.1 = 0 := by have := β.isLt; fin_cases α <;> simp_all
    rw [hj0, hβ0, ODE.iteratedDerivOn_zero_mem _ (hs.mem i)]; dsimp only
    rw [hyperbolicThreeNodeBase_apply]
    simpa only [and_true] using
      threeNode_kronecker_aux Real.cosh Real.cosh_neg hd1 hd2 hd3 i α

/-- **Linear independence** of `hyperbolicThreeNodeBase I a₁ a₂ a₃` on any open set `I`. -/
theorem exa_5H_linearIndependent {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ a₃ : ℝ}
    (hs : IsHermiteInterpSystem I 3 ![a₁, a₂, a₃] ![1, 1, 1]) :
    LinearIndependent ℂ
      (fun p : Σ _ : Fin 3, Fin 1 ↦ hyperbolicThreeNodeBase I a₁ a₂ a₃ p.1 p.2) :=
  linearIndependent_constMult hI (fun α ↦ by fin_cases α <;> rfl) hs
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace 3 _ I) (exa_5H hI hs)

/-- **Spanning property** of `hyperbolicThreeNodeBase I a₁ a₂ a₃` on an open order-connected
set `I`. -/
theorem exa_5H_span_eq {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {a₁ a₂ a₃ : ℝ}
    (hs : IsHermiteInterpSystem I 3 ![a₁, a₂, a₃] ![1, 1, 1]) :
    Submodule.span ℂ
        (Set.range fun p : Σ _ : Fin 3, Fin 1 ↦ hyperbolicThreeNodeBase I a₁ a₂ a₃ p.1 p.2) =
      ODE.constCoeffSolSpaceOn 3 ![0, -1, 0, (1 : ℂ)] I :=
  span_eq_constMult hI hIc (fun α ↦ by fin_cases α <;> rfl) hs
    (rfl : (![0, -1, 0, (1 : ℂ)] : Fin 4 → ℂ) 3 = 1) (exa_5H hI hs)

end Example5H

/-! ### 6. Example 5T: Three-Node Trigonometric Standard Base -/

section Example5T

/-- Fundamental system `(1, cos(t - a₃), sin(t - a₃))` for `y''' + y' = 0` on `I ⊆ ℝ`. -/
noncomputable def trigThreeBasis (I : Set ℝ) (a₃ : ℝ) : Fin 3 → (I → ℂ) :=
  fun k t ↦ if k = 0 then 1
    else if k = 1 then (Real.cos (t.1 - a₃) : ℂ) else (Real.sin (t.1 - a₃) : ℂ)

theorem trigThreeBasis_def (I : Set ℝ) (a₃ : ℝ) :
    trigThreeBasis I a₃ = fun k t ↦ if k = 0 then 1
      else if k = 1 then (Real.cos (t.1 - a₃) : ℂ) else (Real.sin (t.1 - a₃) : ℂ) := rfl

@[simp, grind =]
theorem trigThreeBasis_apply (I : Set ℝ) (a₃ : ℝ) (k : Fin 3) (t : I) :
    trigThreeBasis I a₃ k t = if k = 0 then 1
      else if k = 1 then (Real.cos (t.1 - a₃) : ℂ) else (Real.sin (t.1 - a₃) : ℂ) := rfl

/-- Every function in `trigThreeBasis I a₃` belongs to `ker (f ↦ f''' + f')` on open `I`. -/
theorem trigThreeBasis_mem {I : Set ℝ} (hI : IsOpen I) (a₃ : ℝ) (k : Fin 3) :
    trigThreeBasis I a₃ k ∈ ODE.constCoeffSolSpaceOn 3 ![0, 1, 0, (1 : ℂ)] I := by
  have hc : (![0, 1, 0, (1 : ℂ)] : Fin 4 → ℂ) = fun j ↦ ((![0, 1, 0, (1 : ℝ)] j : ℝ) : ℂ) := by
    ext j; fin_cases j <;> simp
  rcases fin3_cases k with rfl | rfl | rfl
  · exact restrict_mem_sol_of_real hI hc
      (sol_three contDiff_const fun t ↦ by simp [iteratedDeriv_const])
  · exact restrict_mem_sol_of_real hI hc
      (isConstCoeffSol_shift (sol_three Real.contDiff_cos fun t ↦ by simp) a₃)
  · exact restrict_mem_sol_of_real hI hc
      (isConstCoeffSol_shift (sol_three Real.contDiff_sin fun t ↦ by simp) a₃)

private lemma trigThreeBasis_iteratedDerivOn {I : Set ℝ} (hI : IsOpen I) (a₃ : ℝ)
    (α : Fin 3) {t : ℝ} (ht : t ∈ I) (j : ℕ) :
    ODE.iteratedDerivOn I j (trigThreeBasis I a₃ α) t =
      if α = 0 then ((iteratedDeriv j (fun _ : ℝ ↦ (1 : ℝ)) t : ℝ) : ℂ)
      else if α = 1 then ((iteratedDeriv j Real.cos (t - a₃) : ℝ) : ℂ)
      else ((iteratedDeriv j Real.sin (t - a₃) : ℝ) : ℂ) := by
  rcases fin3_cases α with rfl | rfl | rfl <;> simp only [↓reduceIte, Fin.reduceEq]
  · exact iteratedDerivOn_ofReal_restrict hI j (fun _ ↦ 1) ht
  · exact (iteratedDerivOn_ofReal_restrict hI j (fun s ↦ Real.cos (s - a₃)) ht).trans
      (congrArg Complex.ofReal (iteratedDeriv_sub_const_eval j Real.cos a₃ t))
  · exact (iteratedDerivOn_ofReal_restrict hI j (fun s ↦ Real.sin (s - a₃)) ht).trans
      (congrArg Complex.ofReal (iteratedDeriv_sub_const_eval j Real.sin a₃ t))

private lemma sin_sum_three_eq_prod {x y z : ℝ} (hxyz : x + y + z = 0) :
    Real.sin (2 * x) + Real.sin (2 * y) + Real.sin (2 * z) =
      -4 * Real.sin x * Real.sin y * Real.sin z := by
  have hz : z = -(x + y) := by linarith
  subst hz
  rw [show 2 * -(x + y) = -(2 * x + 2 * y) by ring, Real.sin_neg,
    Real.sin_add (2 * x) (2 * y), Real.sin_two_mul, Real.cos_two_mul',
    Real.sin_two_mul, Real.cos_two_mul']
  have h1 : 2 * Real.sin x * Real.cos x + 2 * Real.sin y * Real.cos y +
      -(2 * Real.sin x * Real.cos x * (Real.cos y ^ 2 - Real.sin y ^ 2) +
        (Real.cos x ^ 2 - Real.sin x ^ 2) * (2 * Real.sin y * Real.cos y)) =
      2 * Real.sin x * Real.cos x *
        ((Real.sin y ^ 2 + Real.cos y ^ 2) - (Real.cos y ^ 2 - Real.sin y ^ 2)) +
      2 * Real.sin y * Real.cos y *
        ((Real.sin x ^ 2 + Real.cos x ^ 2) - (Real.cos x ^ 2 - Real.sin x ^ 2)) := by
    rw [Real.sin_sq_add_cos_sq y, Real.sin_sq_add_cos_sq x]; ring
  rw [h1, Real.sin_neg, Real.sin_add x y]; ring

/-- **Generalized Hermite Wronskian** of `trigThreeBasis I a₃` at `(![a₁, a₂, a₃], ![1, 1, 1])`:
`W_{a₁,a₂,a₃}^{1,1,1} = sin(a₃ - a₂) + sin(a₁ - a₃) + sin(a₂ - a₁)
  = -4 * sin((a₁ - a₃)/2) * sin((a₂ - a₁)/2) * sin((a₃ - a₂)/2) ≠ 0`
whenever `sin((a₁ - a₃)/2) * sin((a₂ - a₁)/2) * sin((a₃ - a₂)/2) ≠ 0`. -/
theorem exa_5T_wronskian {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ a₃ : ℝ}
    (hs : IsHermiteInterpSystem I 3 ![a₁, a₂, a₃] ![1, 1, 1])
    (hsin : Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) *
      Real.sin ((a₃ - a₂) / 2) ≠ 0) :
    hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (trigThreeBasis I a₃) =
        ((Real.sin (a₃ - a₂) + Real.sin (a₁ - a₃) + Real.sin (a₂ - a₁) : ℝ) : ℂ) ∧
      hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (trigThreeBasis I a₃) =
        ((-4 * Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) *
          Real.sin ((a₃ - a₂) / 2) : ℝ) : ℂ) ∧
      hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (trigThreeBasis I a₃) ≠ 0 := by
  have hW : hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (trigThreeBasis I a₃) =
      ((Real.cos (a₁ - a₃) * Real.sin (a₂ - a₃) - Real.cos (a₂ - a₃) * Real.sin (a₁ - a₃) -
        Real.sin (a₂ - a₃) + Real.sin (a₁ - a₃) : ℝ) : ℂ) := by
    refine threeBasis_wronskian_aux (φ := Real.cos) (ψ := Real.sin)
      (fun β ↦ by rw [trigThreeBasis_iteratedDerivOn hI a₃ 0 (hs.mem β) 0]; simp)
      (fun β ↦ by rw [trigThreeBasis_iteratedDerivOn hI a₃ 1 (hs.mem β) 0]
                  rcases fin3_cases β with rfl | rfl | rfl <;> simp)
      (fun β ↦ by rw [trigThreeBasis_iteratedDerivOn hI a₃ 2 (hs.mem β) 0]
                  rcases fin3_cases β with rfl | rfl | rfl <;> simp)
  have hW1 : hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (trigThreeBasis I a₃) =
      ((Real.sin (a₃ - a₂) + Real.sin (a₁ - a₃) + Real.sin (a₂ - a₁) : ℝ) : ℂ) := by
    rw [hW]; congr 1
    rw [show Real.sin (a₂ - a₁) = Real.sin (a₂ - a₃) * Real.cos (a₁ - a₃) -
        Real.cos (a₂ - a₃) * Real.sin (a₁ - a₃) by
          rw [show a₂ - a₁ = (a₂ - a₃) - (a₁ - a₃) by ring, Real.sin_sub],
      show Real.sin (a₃ - a₂) = -Real.sin (a₂ - a₃) by
        rw [show a₃ - a₂ = -(a₂ - a₃) by ring, Real.sin_neg]]; ring
  have hW2 : hermiteWronskian I ![a₁, a₂, a₃] ![1, 1, 1] hs.sum_eq (trigThreeBasis I a₃) =
      ((-4 * Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) *
        Real.sin ((a₃ - a₂) / 2) : ℝ) : ℂ) := by
    rw [hW1]; congr 1
    have h := sin_sum_three_eq_prod (x := (a₁ - a₃) / 2) (y := (a₂ - a₁) / 2)
      (z := (a₃ - a₂) / 2) (by ring)
    rw [show 2 * ((a₁ - a₃) / 2) = a₁ - a₃ by ring, show 2 * ((a₂ - a₁) / 2) = a₂ - a₁ by ring,
      show 2 * ((a₃ - a₂) / 2) = a₃ - a₂ by ring] at h; linarith
  refine ⟨hW1, hW2, ?_⟩
  rw [hW2, ne_eq, Complex.ofReal_eq_zero,
    show -4 * Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) * Real.sin ((a₃ - a₂) / 2) =
      -4 * (Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) * Real.sin ((a₃ - a₂) / 2))
      by ring]
  exact mul_ne_zero (by norm_num) hsin

/-- **Linear independence** of `trigThreeBasis I a₃` on any nonempty open set `I`. -/
theorem trigThreeBasis_linearIndependent {I : Set ℝ} (hI : IsOpen I)
    (hIne : I.Nonempty) (a₃ : ℝ) :
    LinearIndependent ℂ (trigThreeBasis I a₃) := by
  let M (t₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun α β ↦
    if α = 0 then (if β = 0 then 1 else 0)
    else if α = 1 then (if β = 0 then Real.cos (t₀ - a₃)
      else if β = 1 then -Real.sin (t₀ - a₃) else -Real.cos (t₀ - a₃))
    else (if β = 0 then Real.sin (t₀ - a₃)
      else if β = 1 then Real.cos (t₀ - a₃) else -Real.sin (t₀ - a₃))
  refine threeBasis_singlePoint_li_aux hI hIne (trigThreeBasis_mem hI a₃) M
    (fun t₀ ↦ ?_) fun t₀ ht₀ α β ↦ ?_
  · rw [Matrix.det_fin_three]; simp only [M, Matrix.of_apply, ↓reduceIte, Fin.reduceEq]
    calc _ = Real.sin (t₀ - a₃) ^ 2 + Real.cos (t₀ - a₃) ^ 2 := by ring
      _ ≠ 0 := by rw [Real.sin_sq_add_cos_sq]; norm_num
  · rw [trigThreeBasis_iteratedDerivOn hI a₃ α ht₀ β.1]
    rcases fin3_cases β with rfl | rfl | rfl <;> rcases fin3_cases α with rfl | rfl | rfl <;>
      simp [M, iteratedDeriv_const]

/-- **Spanning property** of `trigThreeBasis I a₃` on any nonempty convex open set `I`. -/
theorem trigThreeBasis_span_eq {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (hIc : Convex ℝ I) (a₃ : ℝ) :
    Submodule.span ℂ (Set.range (trigThreeBasis I a₃)) =
      ODE.constCoeffSolSpaceOn 3 ![0, 1, 0, (1 : ℂ)] I :=
  span_eq_of_li_solSpace hI hIne hIc (by decide) rfl
    (trigThreeBasis_mem hI a₃) (trigThreeBasis_linearIndependent hI hIne a₃)

/-- The three-node trigonometric standard base functions for `y''' + y' = 0` on `I ⊆ ℝ`. -/
noncomputable def trigThreeNodeBase (I : Set ℝ) (a₁ a₂ a₃ : ℝ) :
    Fin 3 → Fin 1 → (I → ℂ) :=
  fun i _ t ↦
    if i = 0 then (((Real.cos (t.1 - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2)) /
      (Real.cos (a₁ - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2)) : ℝ) : ℂ)
    else if i = 1 then (((Real.cos (t.1 - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2)) /
      (Real.cos (a₂ - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2)) : ℝ) : ℂ)
    else (((Real.cos (t.1 - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2)) /
      (Real.cos (a₃ - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2)) : ℝ) : ℂ)

theorem trigThreeNodeBase_def (I : Set ℝ) (a₁ a₂ a₃ : ℝ) :
    trigThreeNodeBase I a₁ a₂ a₃ = fun i _ t ↦
      if i = 0 then (((Real.cos (t.1 - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2)) /
        (Real.cos (a₁ - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2)) : ℝ) : ℂ)
      else if i = 1 then (((Real.cos (t.1 - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2)) /
        (Real.cos (a₂ - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2)) : ℝ) : ℂ)
      else (((Real.cos (t.1 - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2)) /
        (Real.cos (a₃ - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2)) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem trigThreeNodeBase_apply (I : Set ℝ) (a₁ a₂ a₃ : ℝ) (i : Fin 3) (β : Fin 1) (t : I) :
    trigThreeNodeBase I a₁ a₂ a₃ i β t =
      if i = 0 then (((Real.cos (t.1 - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2)) /
        (Real.cos (a₁ - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2)) : ℝ) : ℂ)
      else if i = 1 then (((Real.cos (t.1 - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2)) /
        (Real.cos (a₂ - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2)) : ℝ) : ℂ)
      else (((Real.cos (t.1 - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2)) /
        (Real.cos (a₃ - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2)) : ℝ) : ℂ) := rfl

private lemma isConstCoeffSol_three_trig_quot (x y z : ℝ) :
    ODE.IsConstCoeffSol 3 ![0, 1, 0, (1 : ℝ)]
      (fun t : ℝ ↦ (Real.cos (t - y) - Real.cos z) / (Real.cos (x - y) - Real.cos z)) :=
  isConstCoeffSol_congr (by ext t; simp [div_eq_inv_mul])
    (((isConstCoeffSol_shift (sol_three Real.contDiff_cos fun t ↦ by simp) y).sub
      ((sol_three (f := fun _ ↦ (1 : ℝ)) contDiff_const
        fun t ↦ by simp [iteratedDeriv_const]).smul (Real.cos z))).smul
      (Real.cos (x - y) - Real.cos z)⁻¹)

/-- **Example 5T**: for nodes `a₁ < a₂ < a₃` in an open set `I` with
`sin((a₁ - a₃)/2) * sin((a₂ - a₁)/2) * sin((a₃ - a₂)/2) ≠ 0`, `trigThreeNodeBase I a₁ a₂ a₃`
forms the standard Hermite base of `ker (f ↦ f''' + f')` on `I` with respect to
`(![a₁, a₂, a₃], ![1, 1, 1])`. -/
theorem exa_5T {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ a₃ : ℝ}
    (hs : IsHermiteInterpSystem I 3 ![a₁, a₂, a₃] ![1, 1, 1])
    (hsin : Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) *
      Real.sin ((a₃ - a₂) / 2) ≠ 0) :
    IsStandardHermiteBase I ![a₁, a₂, a₃] ![1, 1, 1]
      (ODE.constCoeffSolSpaceOn 3 ![0, 1, 0, (1 : ℂ)] I)
      (fun α _ ↦ trigThreeNodeBase I a₁ a₂ a₃ α 0) := by
  have hc : (![0, 1, 0, (1 : ℂ)] : Fin 4 → ℂ) = fun k ↦ ((![0, 1, 0, (1 : ℝ)] k : ℝ) : ℂ) := by
    ext k; fin_cases k <;> simp
  have hs1 : Real.sin ((a₁ - a₃) / 2) ≠ 0 := fun h ↦ hsin (by simp [h])
  have hs2 : Real.sin ((a₂ - a₁) / 2) ≠ 0 := fun h ↦ hsin (by simp [h])
  have hs3 : Real.sin ((a₃ - a₂) / 2) ≠ 0 := fun h ↦ hsin (by simp [h])
  have hd1 : Real.cos (a₁ - (a₂ + a₃) / 2) - Real.cos ((a₂ - a₃) / 2) ≠ 0 := by
    rw [Real.cos_sub_cos, show (a₁ - (a₂ + a₃) / 2 + (a₂ - a₃) / 2) / 2 = (a₁ - a₃) / 2 by ring,
      show (a₁ - (a₂ + a₃) / 2 - (a₂ - a₃) / 2) / 2 = -((a₂ - a₁) / 2) by ring, Real.sin_neg]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs1) (neg_ne_zero.mpr hs2)
  have hd2 : Real.cos (a₂ - (a₁ + a₃) / 2) - Real.cos ((a₁ - a₃) / 2) ≠ 0 := by
    rw [Real.cos_sub_cos, show (a₂ - (a₁ + a₃) / 2 + (a₁ - a₃) / 2) / 2 = -((a₃ - a₂) / 2) by ring,
      show (a₂ - (a₁ + a₃) / 2 - (a₁ - a₃) / 2) / 2 = (a₂ - a₁) / 2 by ring, Real.sin_neg]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (neg_ne_zero.mpr hs3)) hs2
  have hd3 : Real.cos (a₃ - (a₁ + a₂) / 2) - Real.cos ((a₁ - a₂) / 2) ≠ 0 := by
    rw [Real.cos_sub_cos, show (a₃ - (a₁ + a₂) / 2 + (a₁ - a₂) / 2) / 2 = (a₃ - a₂) / 2 by ring,
      show (a₃ - (a₁ + a₂) / 2 - (a₁ - a₂) / 2) / 2 = -((a₁ - a₃) / 2) by ring, Real.sin_neg]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs3) (neg_ne_zero.mpr hs1)
  refine ⟨fun α _ ↦ ?_, fun i j α β ↦ ?_⟩
  · dsimp only; rcases fin3_cases α with rfl | rfl | rfl <;>
      exact restrict_mem_sol_of_real hI hc (isConstCoeffSol_three_trig_quot _ _ _)
  · have hj0 : j.1 = 0 := by have := j.isLt; fin_cases i <;> simp_all
    have hβ0 : β.1 = 0 := by have := β.isLt; fin_cases α <;> simp_all
    rw [hj0, hβ0, ODE.iteratedDerivOn_zero_mem _ (hs.mem i)]; dsimp only
    rw [trigThreeNodeBase_apply]
    simpa only [and_true] using
      threeNode_kronecker_aux Real.cos Real.cos_neg hd1 hd2 hd3 i α

/-- **Linear independence** of `trigThreeNodeBase I a₁ a₂ a₃` on any open set `I`. -/
theorem exa_5T_linearIndependent {I : Set ℝ} (hI : IsOpen I) {a₁ a₂ a₃ : ℝ}
    (hs : IsHermiteInterpSystem I 3 ![a₁, a₂, a₃] ![1, 1, 1])
    (hsin : Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) *
      Real.sin ((a₃ - a₂) / 2) ≠ 0) :
    LinearIndependent ℂ
      (fun p : Σ _ : Fin 3, Fin 1 ↦ trigThreeNodeBase I a₁ a₂ a₃ p.1 p.2) :=
  linearIndependent_constMult hI (fun α ↦ by fin_cases α <;> rfl) hs
    (ODE.constCoeffSolSpaceOn_le_contDiffOnSpace 3 _ I) (exa_5T hI hs hsin)

/-- **Spanning property** of `trigThreeNodeBase I a₁ a₂ a₃` on an open order-connected
set `I`. -/
theorem exa_5T_span_eq {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected) {a₁ a₂ a₃ : ℝ}
    (hs : IsHermiteInterpSystem I 3 ![a₁, a₂, a₃] ![1, 1, 1])
    (hsin : Real.sin ((a₁ - a₃) / 2) * Real.sin ((a₂ - a₁) / 2) *
      Real.sin ((a₃ - a₂) / 2) ≠ 0) :
    Submodule.span ℂ
        (Set.range fun p : Σ _ : Fin 3, Fin 1 ↦ trigThreeNodeBase I a₁ a₂ a₃ p.1 p.2) =
      ODE.constCoeffSolSpaceOn 3 ![0, 1, 0, (1 : ℂ)] I :=
  span_eq_constMult hI hIc (fun α ↦ by fin_cases α <;> rfl) hs
    (rfl : (![0, 1, 0, (1 : ℂ)] : Fin 4 → ℂ) 3 = 1) (exa_5T hI hs hsin)

end Example5T

end Papers.arxiv_2412_07925.HermiteInterp
