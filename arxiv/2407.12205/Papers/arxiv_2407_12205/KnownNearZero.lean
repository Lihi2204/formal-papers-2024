module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2407_12205.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2407_12205.Goursat
import Papers.arxiv_2407_12205.GoursatRegularity
import Papers.arxiv_2407_12205.GoursatVolterra
import Papers.arxiv_2407_12205.HyperbolicUniqueness
import Papers.arxiv_2407_12205.Transformation
import Papers.arxiv_2407_12205.TransformationExtension
import Papers.arxiv_2407_12205.UniqueContinuation1D

/-!
# Global Coefficient Uniqueness with Coefficients Known Near `x = 0` (`Theorem 6`)

Formalizes `Theorem 6` (duplicate `\label{AX}` in Section 1, proved in Section 4 of the paper)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a joint
non-vacuity witness having non-zero Neumann boundary flux `∂_x u^k(t, 0) ≠ 0`.

## Main declarations

* `Papers.«arxiv-2407.12205».theorem6_ax`: global uniqueness of `P = Q` on `[0, ℓ]` for
  `N × N` evolution systems without assuming `∂_x u^k(t, 0) = 0`, given matching Cauchy data
  `(u^k, ∂_x u^k)` at `x = 0`, prior agreement `P = Q` on `(0, ε₀)`, and invertible spatial data
  at `t = 0` or `t = T`.
* `Papers.«arxiv-2407.12205».theorem6_ax_nonvacuous`: joint non-vacuity witness with nonzero
  potential `P = Q = 1` and nonzero Neumann flux `∂_x u(t, 0) = exp(-t) ≠ 0`.

## Source correspondence

* `main.tex` (`arXiv:2407.12205v1`):
  - Section 1, Theorem 6 (`\label{AX}`, lines 668–714): `theorem6_ax`.
  - Section 4 (`\label{four}`, lines 1354–1469): proof via `unique_continuation_1d`, spatial
    shift `η = x - ε + x₀`, vanishing of the shifted Goursat kernel via
    `goursatKernel_eq_zero_of_eqOn` and `even_extension_hyperbolic_uniqueness`, and local
    extension via `lemma3_extension`.

## Formalization notes

None. (Note: `main.tex` reuses `\label{AX}` for both `Corollary 2` and `Theorem 6`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix Set Topology

/-! ### 1. Matrix Continuity and Shift Helpers -/

section Helpers

private lemma eqOn_Icc_of_Ioo_matrix {N : ℕ} {ℓ a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ ℓ) {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    (hPQ : ∀ x ∈ Ioo a b, P x = Q x) :
    ∀ x ∈ Icc a b, P x = Q x := by
  open scoped Matrix.Norms.Operator in
  have hPc : ContinuousOn P (Icc a b) :=
    (isC0MatrixOn_iff_continuousOn.mp hP.isC0MatrixOn).mono (Icc_subset_Icc ha hb)
  open scoped Matrix.Norms.Operator in
  have hQc : ContinuousOn Q (Icc a b) :=
    (isC0MatrixOn_iff_continuousOn.mp hQ.isC0MatrixOn).mono (Icc_subset_Icc ha hb)
  open scoped Matrix.Norms.Operator in
  exact EqOn.of_subset_closure hPQ hPc hQc Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])

private lemma isC1MatrixOn_shift {N : ℕ} {ℓ ℓ' a : ℝ} (ha : 0 ≤ a) (haℓ : a + ℓ' ≤ ℓ)
    {P : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) :
    IsC1MatrixOn ℓ' (fun η ↦ P (η + a)) :=
  (isC1MatrixOn_def ℓ' _).mpr fun i j ↦
    ((isC1MatrixOn_def ℓ P).mp hP i j).comp (contDiff_id.add contDiff_const).contDiffOn
      fun η hη ↦ ⟨by linarith [hη.1], by linarith [hη.2]⟩

private lemma isC0MatrixOn_mono {N : ℕ} {ε ℓ : ℝ} (hεℓ : ε ≤ ℓ)
    {Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hQ : IsC0MatrixOn ℓ Q) :
    IsC0MatrixOn ε Q :=
  (isC0MatrixOn_def ε Q).mpr fun i j ↦
    ((isC0MatrixOn_def ℓ Q).mp hQ i j).mono (Icc_subset_Icc_right hεℓ)

end Helpers

/-! ### 2. `Theorem 6` (`\label{AX}` in Section 1 / Section 4) -/

section Theorem6

/-- **Theorem 6** (`\label{AX}` duplicate in Section 1, proved in Section 4): global uniqueness of
`P = Q` on `[0, ℓ]` for `σ ∂_t u^k = ∂_x^2 u^k - P(x) u^k` (`σ : ℂ`, generalizing `σ ≠ 0`)
without assuming `∂_x u^k(t, 0) = 0`, given matching Cauchy data `(u^k(t, 0), ∂_x u^k(t, 0))` on
`(0, T)`, prior agreement `P = Q` on `(0, ε₀)` (`ε₀ ∈ (0, ℓ)`), and invertible spatial data at
`t = 0` or `t = T`. -/
theorem theorem6_ax {N : ℕ} {σ : ℂ} {T ℓ ε₀ : ℝ}
    (hT : 0 < T) (hℓ : 0 < ℓ) (hε₀ : ε₀ ∈ Ioo 0 ℓ)
    {P Q : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : IsC1MatrixOn ℓ P) (hQ : IsC1MatrixOn ℓ Q)
    {u uTilde : Fin N → ℝ → ℝ → (Fin N → ℂ)}
    (hu : ∀ k, IsC12On T ℓ (u k)) (huT : ∀ k, IsC12On T ℓ (uTilde k))
    (hPDE_u : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P (u k) t x = 0)
    (hPDE_uT : ∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q (uTilde k) t x = 0)
    (hPQ_init : ∀ x ∈ Ioo 0 ε₀, P x = Q x)
    (hdir : ∀ k, ∀ t ∈ Ioo 0 T, u k t 0 = uTilde k t 0)
    (hneu : ∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (u k) t 0 = dx ℓ (uTilde k) t 0)
    (hdata : ((∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k 0 x i).det ≠ 0) ∧
        (∀ k, ∀ x ∈ Ioo 0 ℓ, u k 0 x = uTilde k 0 x)) ∨
      ((∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k T x i).det ≠ 0) ∧
        (∀ k, ∀ x ∈ Ioo 0 ℓ, u k T x = uTilde k T x))) :
    ∀ x ∈ Icc 0 ℓ, P x = Q x := by
  rcases Nat.eq_zero_or_pos N with rfl | _hN
  · intro x _; exact Subsingleton.elim _ _
  have hPQ_ε₀_Icc : ∀ x ∈ Icc 0 ε₀, P x = Q x :=
    eqOn_Icc_of_Ioo_matrix le_rfl hε₀.1 hε₀.2.le hP hQ hPQ_init
  let S : Set ℝ := { r ∈ Icc 0 ℓ | ∀ x ∈ Icc 0 r, P x = Q x }
  have hε₀_mem : ε₀ ∈ S := ⟨⟨hε₀.1.le, hε₀.2.le⟩, hPQ_ε₀_Icc⟩
  have hS_ne : S.Nonempty := ⟨ε₀, hε₀_mem⟩
  have hS_bdd : BddAbove S := ⟨ℓ, fun _ hr ↦ hr.1.2⟩
  let ε : ℝ := sSup S
  have hε_pos : 0 < ε := hε₀.1.trans_le (le_csSup hS_bdd hε₀_mem)
  have hε_le : ε ≤ ℓ := csSup_le hS_ne fun _ hr ↦ hr.1.2
  have hPQ_ε_Ioo : ∀ x ∈ Ioo 0 ε, P x = Q x := fun x hx ↦ by
    obtain ⟨r, hr, hxr⟩ := exists_lt_of_lt_csSup hS_ne hx.2
    exact hr.2 x ⟨hx.1.le, hxr.le⟩
  have hPQ_ε_Icc : ∀ x ∈ Icc 0 ε, P x = Q x :=
    eqOn_Icc_of_Ioo_matrix le_rfl hε_pos hε_le hP hQ hPQ_ε_Ioo
  rcases eq_or_lt_of_le hε_le with hε_eq | hε_lt
  · exact eqOn_Icc_of_Ioo_matrix le_rfl hℓ le_rfl hP hQ (hε_eq ▸ hPQ_ε_Ioo)
  · exfalso
    -- Step 1: unique continuation on `[0, T] × [0, ε]` yields `u^k = ũ^k` on `[0, T] × [0, ε]`.
    have hQ_ε : IsC0MatrixOn ε Q := isC0MatrixOn_mono hε_le hQ.isC0MatrixOn
    have hu_eq_ε : ∀ k, ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ε, u k t x = uTilde k t x := by
      intro k
      have hm_u := (hu k).mono_rectangle hT hε_pos le_rfl hε_le
      have hm_uT := (huT k).mono_rectangle hT hε_pos le_rfl hε_le
      let w : ℝ → ℝ → (Fin N → ℂ) := u k - uTilde k
      have hw_c12 : IsC12On T ε w := hm_u.1.sub hT hε_pos hm_uT.1
      have hsol_w : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ε, evolutionOp σ T ε Q w t x = 0 := by
        intro t ht x hx
        have htI := Ioo_subset_Icc_self ht
        have hxI := Ioo_subset_Icc_self hx
        have hx_ℓ : x ∈ Ioo 0 ℓ := ⟨hx.1, hx.2.trans hε_lt⟩
        have hdt_sub : dt T w t x = dt T (u k) t x - dt T (uTilde k) t x := by
          rw [hm_u.1.dt_sub hT hm_uT.1 htI hxI, hm_u.2.1 t htI x hxI, hm_uT.2.1 t htI x hxI]
        have hdxx_sub : dxx ε w t x = dxx ℓ (u k) t x - dxx ℓ (uTilde k) t x := by
          rw [hm_u.1.dxx_sub hε_pos hm_uT.1 htI hxI,
            hm_u.2.2.2 t htI x hxI, hm_uT.2.2.2 t htI x hxI]
        have hPQ_x : P x = Q x := hPQ_ε_Icc x hxI
        have h1 := hPDE_u k t ht x hx_ℓ
        have h2 := hPDE_uT k t ht x hx_ℓ
        rw [evolutionOp_def] at h1 h2 ⊢
        rw [hdt_sub, hdxx_sub]
        simp only [w, Pi.sub_apply, Matrix.mulVec_sub, smul_sub, ← hPQ_x]
        have hdiff :
            (σ • dt T (u k) t x - dxx ℓ (u k) t x + P x *ᵥ u k t x) -
              (σ • dt T (uTilde k) t x - dxx ℓ (uTilde k) t x + P x *ᵥ uTilde k t x) = 0 := by
          rw [hPQ_x, h2, ← hPQ_x, h1, sub_zero]
        rw [← hdiff]
        abel
      have hdir_w : ∀ t ∈ Ioo 0 T, w t 0 = 0 := fun t ht ↦ by
        simp only [w, Pi.sub_apply, hdir k t ht, sub_self]
      have hneu_w : ∀ t ∈ Ioo 0 T, dx ε w t 0 = 0 := fun t ht ↦ by
        have htI := Ioo_subset_Icc_self ht
        have h0 : (0 : ℝ) ∈ Icc 0 ε := left_mem_Icc.mpr hε_pos.le
        rw [hm_u.1.dx_sub hε_pos hm_uT.1 htI h0,
          hm_u.2.2.1 t htI 0 h0, hm_uT.2.2.1 t htI 0 h0, hneu k t ht, sub_self]
      have hw_zero := unique_continuation_1d hT hε_pos hQ_ε hw_c12 hsol_w hdir_w hneu_w
      intro t ht x hx
      exact sub_eq_zero.mp (hw_zero t ht x hx)
    -- Step 2: spatial shift `η = x - a` with `x₀ := ε / 2`, `a := ε - x₀`, `ℓ' := ℓ - a`.
    let x₀ : ℝ := ε / 2
    let a : ℝ := ε - x₀
    let ℓ' : ℝ := ℓ - a
    have hx₀_pos : 0 < x₀ := half_pos hε_pos
    have ha_pos : 0 < a := by dsimp [a, x₀]; linarith
    have ha_mem_ε : a ∈ Icc 0 ε := ⟨ha_pos.le, by dsimp [a, x₀]; linarith⟩
    have hx₀a_eq : x₀ + a = ε := by dsimp [a]; ring
    have haℓ'_eq : a + ℓ' = ℓ := by dsimp [ℓ']; ring
    have hx₀_lt_ℓ' : x₀ < ℓ' := by linarith
    have hℓ'_pos : 0 < ℓ' := hx₀_pos.trans hx₀_lt_ℓ'
    let δ : ℝ := min x₀ ((ℓ' - x₀) / 2)
    have hδ_pos : 0 < δ := lt_min hx₀_pos (half_pos (sub_pos.mpr hx₀_lt_ℓ'))
    have hδ_lt : δ < ℓ' - x₀ :=
      (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hx₀_lt_ℓ'))
    have hδ_le_min : δ ≤ min x₀ (ℓ' - x₀) :=
      le_min (min_le_left _ _) hδ_lt.le
    let P_s : ℝ → Matrix (Fin N) (Fin N) ℂ := fun η ↦ P (η + a)
    let Q_s : ℝ → Matrix (Fin N) (Fin N) ℂ := fun η ↦ Q (η + a)
    let u_s : Fin N → ℝ → ℝ → (Fin N → ℂ) := fun k t η ↦ u k t (η + a)
    let uTilde_s : Fin N → ℝ → ℝ → (Fin N → ℂ) := fun k t η ↦ uTilde k t (η + a)
    have hP_s : IsC1MatrixOn ℓ' P_s := isC1MatrixOn_shift ha_pos.le haℓ'_eq.le hP
    have hQ_s : IsC1MatrixOn ℓ' Q_s := isC1MatrixOn_shift ha_pos.le haℓ'_eq.le hQ
    have hsh_u : ∀ k,
        IsC12On T ℓ' (u_s k) ∧
        (∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dt T (u_s k) t η = dt T (u k) t (η + a)) ∧
        (∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dx ℓ' (u_s k) t η = dx ℓ (u k) t (η + a)) ∧
        (∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dxx ℓ' (u_s k) t η = dxx ℓ (u k) t (η + a)) :=
      fun k ↦ (hu k).shift_x hℓ'_pos ha_pos.le haℓ'_eq.le
    have hsh_uT : ∀ k,
        IsC12On T ℓ' (uTilde_s k) ∧
        (∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dt T (uTilde_s k) t η = dt T (uTilde k) t (η + a)) ∧
        (∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dx ℓ' (uTilde_s k) t η = dx ℓ (uTilde k) t (η + a)) ∧
        (∀ t ∈ Icc 0 T, ∀ η ∈ Icc 0 ℓ', dxx ℓ' (uTilde_s k) t η = dxx ℓ (uTilde k) t (η + a)) :=
      fun k ↦ (huT k).shift_x hℓ'_pos ha_pos.le haℓ'_eq.le
    have hPDE_u_s : ∀ k, ∀ t ∈ Ioo 0 T, ∀ η ∈ Ioo 0 ℓ',
        evolutionOp σ T ℓ' P_s (u_s k) t η = 0 := fun k t ht η hη ↦ by
      have htI := Ioo_subset_Icc_self ht
      have hηI := Ioo_subset_Icc_self hη
      have h := hPDE_u k t ht (η + a) ⟨by linarith [hη.1], by linarith [hη.2]⟩
      rw [evolutionOp_def] at h ⊢
      rwa [(hsh_u k).2.1 t htI η hηI, (hsh_u k).2.2.2 t htI η hηI]
    have hPDE_uT_s : ∀ k, ∀ t ∈ Ioo 0 T, ∀ η ∈ Ioo 0 ℓ',
        evolutionOp σ T ℓ' Q_s (uTilde_s k) t η = 0 := fun k t ht η hη ↦ by
      have htI := Ioo_subset_Icc_self ht
      have hηI := Ioo_subset_Icc_self hη
      have h := hPDE_uT k t ht (η + a) ⟨by linarith [hη.1], by linarith [hη.2]⟩
      rw [evolutionOp_def] at h ⊢
      rwa [(hsh_uT k).2.1 t htI η hηI, (hsh_uT k).2.2.2 t htI η hηI]
    have hPQ_s_Icc : ∀ η ∈ Icc 0 x₀, P_s η = Q_s η := fun η hη ↦
      hPQ_ε_Icc (η + a) ⟨by linarith [hη.1], by linarith [hη.2]⟩
    have hdir_s : ∀ k, ∀ t ∈ Ioo 0 T, u_s k t 0 = uTilde_s k t 0 := fun k t ht ↦ by
      simpa only [u_s, uTilde_s, zero_add] using hu_eq_ε k t (Ioo_subset_Icc_self ht) a ha_mem_ε
    have hneu_s :
        ∀ k, ∀ t ∈ Ioo 0 T, dx ℓ' (u_s k) t 0 = dx ℓ' (uTilde_s k) t 0 := fun k t ht ↦ by
      have htI := Ioo_subset_Icc_self ht
      have h0 : (0 : ℝ) ∈ Icc 0 ℓ' := left_mem_Icc.mpr hℓ'_pos.le
      have hm_u := (hu k).mono_rectangle hT hε_pos le_rfl hε_le
      have hm_uT := (huT k).mono_rectangle hT hε_pos le_rfl hε_le
      rw [(hsh_u k).2.2.1 t htI 0 h0, (hsh_uT k).2.2.1 t htI 0 h0, zero_add,
        ← hm_u.2.2.1 t htI a ha_mem_ε, ← hm_uT.2.2.1 t htI a ha_mem_ε]
      exact dx_congr_Icc (T := T) (ℓ := ε) (hu_eq_ε k) htI ha_mem_ε
    have hdata_s :
        ((∀ η ∈ Icc 0 ℓ', (Matrix.of fun i k ↦ u_s k 0 η i).det ≠ 0) ∧
          (∀ k, ∀ η ∈ Ioo 0 ℓ', u_s k 0 η = uTilde_s k 0 η)) ∨
        ((∀ η ∈ Icc 0 ℓ', (Matrix.of fun i k ↦ u_s k T η i).det ≠ 0) ∧
          (∀ k, ∀ η ∈ Ioo 0 ℓ', u_s k T η = uTilde_s k T η)) := by
      rcases hdata with ⟨hdet0, heq0⟩ | ⟨hdetT, heqT⟩
      · exact Or.inl ⟨fun η hη ↦ hdet0 (η + a) ⟨by linarith [hη.1], by linarith [hη.2]⟩,
          fun k η hη ↦ heq0 k (η + a) ⟨by linarith [hη.1], by linarith [hη.2]⟩⟩
      · exact Or.inr ⟨fun η hη ↦ hdetT (η + a) ⟨by linarith [hη.1], by linarith [hη.2]⟩,
          fun k η hη ↦ heqT k (η + a) ⟨by linarith [hη.1], by linarith [hη.2]⟩⟩
    -- Step 3: vanishing of shifted kernel `K_s = goursatKernel ℓ' P_s Q_s` on `Ω_{x₀}`, then even
    -- extension hyperbolic uniqueness gives `K_s(η, 0) = 0` on `[0, x₀ + δ]`.
    let K_s := goursatKernel ℓ' P_s Q_s
    have hK_sub : ∀ p ∈ omegaSub x₀, K_s p.1 p.2 = 0 :=
      goursatKernel_eq_zero_of_eqOn hℓ'_pos.le hP_s.isC0MatrixOn hQ_s.isC0MatrixOn
        ⟨hx₀_pos.le, hx₀_lt_ℓ'.le⟩ hPQ_s_Icc
    have hK_c2 : ∀ i j : Fin N, ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ K_s p.1 p.2 i j)
        (omegaClosed ℓ') :=
      isC2MatrixOnSet_iff.mp (goursatKernel_isC2 hℓ'_pos hP_s hQ_s)
    have hK_pde : ∀ p ∈ omegaOpen ℓ', ∀ i j : Fin N,
        deriv (deriv (fun ξ ↦ K_s ξ p.2 i j)) p.1 -
          deriv (deriv (fun η ↦ K_s p.1 η i j)) p.2 =
        (Q_s p.1 * K_s p.1 p.2 - K_s p.1 p.2 * P_s p.2) i j :=
      goursatKernel_pde_entrywise hℓ'_pos hP_s hQ_s
    have hKy₀ : ∀ x ∈ Ioo 0 ℓ', ∀ i j : Fin N,
        HasDerivWithinAt (fun y ↦ K_s x y i j) 0 (Icc 0 x) 0 := fun x hx i j ↦
      goursatKernel_boundary_y_zero_entrywise hP_s.isC0MatrixOn hQ_s.isC0MatrixOn
        x (Ioo_subset_Icc_self hx) i j
    have hKs_zero := even_extension_hyperbolic_uniqueness hx₀_pos hx₀_lt_ℓ' hδ_pos hδ_le_min
      hP_s.isC0MatrixOn hQ_s.isC0MatrixOn hK_c2 hK_pde hKy₀ hK_sub
    have hK0_s : ∀ k, ∀ η ∈ Ioo 0 (x₀ + δ), ∀ t ∈ Ioo 0 T,
        K_s η 0 *ᵥ dx ℓ' (u_s k) t 0 = 0 := fun k η hη _ _ ↦ by
      rw [hKs_zero η (Ioo_subset_Icc_self hη), Matrix.zero_mulVec]
    -- Step 4: `lemma3_extension` extends `P_s = Q_s` past `x₀`, contradicting maximality of `ε`.
    obtain ⟨ε₁, hε₁_pos, hx₀ε₁_le, hPQ_s_ext⟩ := lemma3_extension hT hℓ'_pos
      ⟨hx₀_pos.le, hx₀_lt_ℓ'⟩ ⟨hδ_pos, hδ_lt⟩ hP_s hQ_s (fun k ↦ (hsh_u k).1)
      (fun k ↦ (hsh_uT k).1) hPDE_u_s hPDE_uT_s hK0_s
      (fun η hη ↦ hPQ_s_Icc η (Ioo_subset_Icc_self hη)) hdir_s hneu_s hdata_s
    have hPQ_ext_Ioo : ∀ x ∈ Ioo ε (ε + ε₁), P x = Q x := fun x hx ↦ by
      have hη : x - a ∈ Ioo x₀ (x₀ + ε₁) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h := hPQ_s_ext (x - a) hη
      dsimp only [P_s, Q_s] at h
      rwa [sub_add_cancel] at h
    have hεε₁_le : ε + ε₁ ≤ ℓ := by linarith
    have hPQ_ext_Icc : ∀ x ∈ Icc ε (ε + ε₁), P x = Q x :=
      eqOn_Icc_of_Ioo_matrix hε_pos.le (lt_add_of_pos_right ε hε₁_pos) hεε₁_le hP hQ hPQ_ext_Ioo
    have hPQ_union : ∀ x ∈ Icc 0 (ε + ε₁), P x = Q x := fun x hx ↦ by
      rcases le_or_gt x ε with h | h
      · exact hPQ_ε_Icc x ⟨hx.1, h⟩
      · exact hPQ_ext_Icc x ⟨h.le, hx.2⟩
    have hεε₁_mem : ε + ε₁ ∈ S := ⟨⟨by linarith, hεε₁_le⟩, hPQ_union⟩
    linarith [le_csSup hS_bdd hεε₁_mem]

end Theorem6

/-! ### 3. Joint Non-Vacuity Witness with Nonzero Neumann Flux -/

section NonVacuity

/-- Joint non-vacuity witness for `theorem6_ax` with nonzero potentials `P = Q = 1` and strictly
nonzero Neumann boundary flux `∂_x u(t, 0) = exp(-t) ≠ 0` (`u(t, x) = exp(-t) * (2 + x)`). -/
theorem theorem6_ax_nonvacuous :
    ∃ (N : ℕ) (σ : ℂ) (T ℓ ε₀ : ℝ) (_ : σ ≠ 0) (_ : 0 < T) (_ : 0 < ℓ) (_ : ε₀ ∈ Ioo 0 ℓ)
      (P Q : ℝ → Matrix (Fin N) (Fin N) ℂ) (_ : IsC1MatrixOn ℓ P) (_ : IsC1MatrixOn ℓ Q)
      (u uTilde : Fin N → ℝ → ℝ → (Fin N → ℂ))
      (_ : ∀ k, IsC12On T ℓ (u k)) (_ : ∀ k, IsC12On T ℓ (uTilde k)),
      P 0 ≠ 0 ∧ (∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (u k) t 0 ≠ 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ P (u k) t x = 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo 0 ℓ, evolutionOp σ T ℓ Q (uTilde k) t x = 0) ∧
      (∀ x ∈ Ioo 0 ε₀, P x = Q x) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, u k t 0 = uTilde k t 0) ∧
      (∀ k, ∀ t ∈ Ioo 0 T, dx ℓ (u k) t 0 = dx ℓ (uTilde k) t 0) ∧
      (∀ x ∈ Icc 0 ℓ, (Matrix.of fun i k ↦ u k 0 x i).det ≠ 0) ∧
      (∀ k, ∀ x ∈ Ioo 0 ℓ, u k 0 x = uTilde k 0 x) := by
  let P : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let uS : ℝ → ℝ → ℂ := fun t x ↦ ((Real.exp (-t) * (2 + x) : ℝ) : ℂ)
  let utS : ℝ → ℝ → ℂ := fun t x ↦ ((-Real.exp (-t) * (2 + x) : ℝ) : ℂ)
  let uxS : ℝ → ℝ → ℂ := fun t _ ↦ (Real.exp (-t) : ℂ)
  let u1 : ℝ → ℝ → (Fin 1 → ℂ) := toVec1 uS
  have hP : IsC1MatrixOn 1 P := (isC1MatrixOn_def 1 P).mpr fun _ _ ↦ contDiffOn_const
  have hPS : P = toScalarMatrix (fun _ ↦ (1 : ℂ)) := by
    ext _ a b
    simp [P, toScalarMatrix_apply, Subsingleton.elim a b]
  have hu_t : ∀ t x, HasDerivAt (fun τ ↦ uS τ x) (utS t x) t := fun t x ↦ by
    have hd := (hasDerivAt_id t).neg.exp.mul_const (2 + x)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
      (by simp [utS])
  have hu_x : ∀ t x, HasDerivAt (fun y ↦ uS t y) (uxS t x) x := fun t x ↦ by
    have hd := ((hasDerivAt_const x (2 : ℝ)).add (hasDerivAt_id x)).const_mul (Real.exp (-t))
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv
      (by simp [uxS])
  have hdt_S : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, dt 1 uS t x = utS t x := fun t ht _ ↦ by
    rw [dt_def]
    exact (hu_t t _).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)
  have hdx_S : ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, dx 1 uS t x = uxS t x := fun t x hx ↦ by
    rw [dx_def]
    exact (hu_x t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos x hx)
  have hdxx_S : ∀ t x : ℝ, dxx 1 uS t x = 0 := fun t x ↦ by
    rw [dxx_def]
    have heq : ∀ y ∈ Icc (0 : ℝ) 1, dx 1 uS t y = (Real.exp (-t) : ℂ) := fun y hy ↦
      hdx_S t y hy
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (derivWithin_congr heq (heq x hx)).trans
        (congrFun (derivWithin_const (Icc 0 1) (Real.exp (-t) : ℂ)) x)
    · rw [derivWithin_zero_of_notMem_closure (by rwa [closure_Icc])]
  have hu_cont : Continuous (Function.uncurry uS) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp continuous_fst.neg).mul (continuous_const.add continuous_snd))
  have hut_cont : Continuous (Function.uncurry utS) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp continuous_fst.neg).neg.mul
        (continuous_const.add continuous_snd))
  have hux_cont : Continuous (Function.uncurry uxS) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst.neg)
  have huS_c12 : IsC12On 1 1 uS := isC12On_iff.mpr
    ⟨hu_cont.continuousOn,
      fun x _ t _ ↦ (hu_t t x).differentiableAt.differentiableWithinAt,
      fun t _ x _ ↦ (hu_x t x).differentiableAt.differentiableWithinAt,
      fun t _ ↦ (differentiableOn_const (Real.exp (-t) : ℂ)).congr
        fun x hx ↦ hdx_S t x hx,
      hut_cont.continuousOn.congr fun p hp ↦ hdt_S p.1 hp.1 p.2,
      hux_cont.continuousOn.congr fun p hp ↦ hdx_S p.1 p.2 hp.2,
      (continuousOn_const (c := (0 : ℂ))).congr fun p _ ↦ hdxx_S p.1 p.2⟩
  have hu1 : IsC12On 1 1 u1 := huS_c12.toVec1
  have hpi : ∀ j : Fin 1, IsC12On 1 1 (fun τ y ↦ u1 τ y j) :=
    isC12On_pi_iff.mp hu1
  have hdx0 : ∀ k : Fin 1, ∀ t ∈ Ioo (0 : ℝ) 1, dx 1 u1 t 0 ≠ 0 := fun _ t ht h ↦ by
    have htI := Ioo_subset_Icc_self ht
    have h0 := congrFun h 0
    rw [IsC12On.dx_apply hpi htI ⟨le_rfl, zero_le_one⟩ 0,
      dx_congr_Icc (T := 1) (ℓ := 1) (fun τ _ y _ ↦ toVec1_apply uS τ y 0)
        htI ⟨le_rfl, zero_le_one⟩,
      hdx_S t 0 ⟨le_rfl, zero_le_one⟩] at h0
    simp [uxS] at h0
  have hPDE1 : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1,
      evolutionOp (1 : ℂ) 1 1 P u1 t x = 0 := fun t ht x hx ↦ by
    have htI := Ioo_subset_Icc_self ht
    have hxI := Ioo_subset_Icc_self hx
    ext i
    rw [hPS, evolutionOp_toVec1_eq huS_c12 htI hxI i, scalarEvolutionOp_def,
      hdt_S t htI x, hdxx_S t x]
    simp [uS, utS]
  refine ⟨1, 1, 1, 1, (1 / 2 : ℝ), one_ne_zero, one_pos, one_pos, ⟨by norm_num, by norm_num⟩,
    P, P, hP, hP, fun _ ↦ u1, fun _ ↦ u1, fun _ ↦ hu1, fun _ ↦ hu1, ?_, fun k t ht ↦ hdx0 k t ht,
    fun _ ↦ hPDE1, fun _ ↦ hPDE1, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_,
    fun _ _ _ ↦ rfl⟩
  · intro h; have h0 := congrFun (congrFun h 0) 0; simp [P] at h0
  · intro x hx
    simp only [Matrix.det_fin_one, Matrix.of_apply, u1, toVec1_apply, uS]
    simp only [neg_zero, Real.exp_zero, one_mul, ne_eq, Complex.ofReal_eq_zero]
    linarith [hx.1]

end NonVacuity

end Papers.arxiv_2407_12205
