module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2403_14307.StarWalks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Bethe Algebra, Positive Fixed-Point Jacobian Invertibility, and IFT Differentiability

Analytic foundations for differentiating the Bethe free entropy (`arXiv:2403.14307v1`, `Draft2.tex`
Section 4.2, Steps 1 and 3 of Theorem `main:pressure`):
- Evaluation at $\boldsymbol{\beta} = \boldsymbol{0}$ (`bethePressure_zero_beta`) and symmetric
  perturbation matrix `symmIndicator`.
- Cavity identities for $K^{\pm}(\boldsymbol{x}, h)$ and $G(\boldsymbol{x}, h)$
  (`Draft2.tex:1304-1325`).
- Strict contraction $(J(\bar{\boldsymbol{z}})\bar{\boldsymbol{z}})_e < \bar{z}_e$,
  invertibility of $I - J(\bar{\boldsymbol{z}})$, and differentiability of `bpPosFixedPoint` via
  the Implicit Function Theorem.

## Main declarations
- `symmIndicator`, `bethePressure_zero_beta`, `betheKPlus`, `betheKMinus`, `betheG`,
  `betheKPlus_pos`, `betheKPlus_sub_erase`, `betheKMinus_div_betheKPlus`, `betheG_eq_tanh`.
- `bpPosFixedPoint`, `bpJacobian`, `bpJacobian_mulVec_lt`, `bpIdSubJacobianCLM`,
  `isInvertible_id_sub_bpJacobian`.
- `differentiableAt_bpPosFixedPoint_scale`, `differentiableAt_bpPosFixedPoint_betaEntry`,
  `differentiableAt_bpPosFixedPoint_field`.

## Source correspondence (`Draft2.tex`, `arXiv:2403.14307v1`)
- Section 4.2 (`Draft2.tex:1282-1285`, `1302-1343`).
- Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix Set
open scoped Topology

/-! ### 1. Symmetric Entry Perturbation and Zero-Coupling Bethe Pressure -/

section BasicBethe

/-- Symmetric indicator matrix supported on the unordered class pair `{a, b}`: entry `(c, d)` is `1`
iff `s(c, d) = s(a, b)` and `0` otherwise. -/
def symmIndicator {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun c d ↦ if s(c, d) = s(a, b) then 1 else 0

/-- Definitional unfolding of `symmIndicator`. -/
theorem symmIndicator_def {n : ℕ} (a b c d : Fin n) :
    symmIndicator a b c d = if s(c, d) = s(a, b) then 1 else 0 := by
  unfold symmIndicator; rfl

/-- `symmIndicator a b` is a symmetric matrix. -/
theorem symmIndicator_symm {n : ℕ} (a b c d : Fin n) :
    symmIndicator a b c d = symmIndicator a b d c := by
  simp only [symmIndicator_def, Sym2.eq_swap (a := c) (b := d)]

/-- At $\boldsymbol{\beta} = \boldsymbol{0}$, the Bethe pressure evaluates to
$\log 2 + \sum_a \alpha_a \log \cosh(h_a)$ independently of $\boldsymbol{z}$. -/
theorem bethePressure_zero_beta {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α) (h : Fin n → ℝ) (z : EdgeIdx k → ℝ) :
    bethePressure k α 0 h z =
      Real.log 2 + ∑ a : Fin n, (α a : ℝ) * Real.log (Real.cosh (h a)) := by
  have hsumα : (∑ a : Fin n, (α a : ℝ)) = 1 := by exact_mod_cast hf.sum_alpha
  rw [bethePressure_def]
  have h1 : (∑ a : Fin n, (α a : ℝ) * ∑ b : Fin n,
      if hab : k a b ≠ 0 ∧ k b a ≠ 0 then
        (k a b : ℝ) * (Real.log (1 - Real.tanh ((0 : Matrix (Fin n) (Fin n) ℝ) a b) ^ 2) / 2 +
          Real.log (1 + Real.tanh ((0 : Matrix (Fin n) (Fin n) ℝ) a b) *
            Real.tanh (z ⟨(a, b), hab.1⟩) * Real.tanh (z ⟨(b, a), hab.2⟩)))
      else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ by
      split_ifs <;> simp)
  have h2 : ∀ a : Fin n,
      (∏ b : Fin n, if hb : k b a ≠ 0 then
        (1 + Real.tanh ((0 : Matrix (Fin n) (Fin n) ℝ) a b) * Real.tanh (z ⟨(b, a), hb⟩)) ^ k a b
       else 1) = 1 ∧
      (∏ b : Fin n, if hb : k b a ≠ 0 then
        (1 - Real.tanh ((0 : Matrix (Fin n) (Fin n) ℝ) a b) * Real.tanh (z ⟨(b, a), hb⟩)) ^ k a b
       else 1) = 1 := fun a ↦
    ⟨Finset.prod_eq_one fun b _ ↦ by split_ifs <;> simp,
     Finset.prod_eq_one fun b _ ↦ by split_ifs <;> simp⟩
  simp_rw [h1, mul_zero, zero_add, fun a ↦ (h2 a).1, fun a ↦ (h2 a).2, mul_one]
  have hcosh : ∀ a : Fin n, Real.exp (h a) + Real.exp (-h a) = 2 * Real.cosh (h a) := fun a ↦ by
    rw [Real.cosh_eq]; ring
  simp_rw [hcosh, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.cosh_pos _).ne', mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, hsumα, one_mul]

end BasicBethe

/-! ### 2. Bethe Auxiliary Functions `K^±` and `G` -/

section BetheAlgebra

/-- Auxiliary Bethe sum $K^+(\boldsymbol{x}, h) = e^h \prod_{j \in s} (1 + x_j) + e^{-h}
\prod_{j \in s} (1 - x_j)$ (`Draft2.tex:1305`). -/
noncomputable def betheKPlus {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) : ℝ :=
  Real.exp h * (∏ j ∈ s, (1 + x j)) + Real.exp (-h) * (∏ j ∈ s, (1 - x j))

/-- Definitional unfolding of `betheKPlus`. -/
theorem betheKPlus_def {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) :
    betheKPlus s x h =
      Real.exp h * (∏ j ∈ s, (1 + x j)) + Real.exp (-h) * (∏ j ∈ s, (1 - x j)) := by
  unfold betheKPlus; rfl

/-- Auxiliary Bethe difference $K^-(\boldsymbol{x}, h) = e^h \prod_{j \in s} (1 + x_j) - e^{-h}
\prod_{j \in s} (1 - x_j)$ (`Draft2.tex:1305`). -/
noncomputable def betheKMinus {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) : ℝ :=
  Real.exp h * (∏ j ∈ s, (1 + x j)) - Real.exp (-h) * (∏ j ∈ s, (1 - x j))

/-- Definitional unfolding of `betheKMinus`. -/
theorem betheKMinus_def {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) :
    betheKMinus s x h =
      Real.exp h * (∏ j ∈ s, (1 + x j)) - Real.exp (-h) * (∏ j ∈ s, (1 - x j)) := by
  unfold betheKMinus; rfl

/-- Bethe ratio $G(\boldsymbol{x}, h) = K^-(\boldsymbol{x}, h) / K^+(\boldsymbol{x}, h)$
(`Draft2.tex:1308`). -/
noncomputable def betheG {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) : ℝ :=
  betheKMinus s x h / betheKPlus s x h

/-- Definitional unfolding of `betheG`. -/
theorem betheG_def {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) :
    betheG s x h = betheKMinus s x h / betheKPlus s x h := by
  unfold betheG; rfl

/-- Strict positivity of $K^+(\boldsymbol{x}, h)$ whenever $|x_j| < 1$ for all $j \in s$. -/
theorem betheKPlus_pos {ι : Type*} {s : Finset ι} {x : ι → ℝ} (hx : ∀ j ∈ s, |x j| < 1) (h : ℝ) :
    0 < betheKPlus s x h := by
  rw [betheKPlus_def]
  have hp : 0 < ∏ j ∈ s, (1 + x j) :=
    Finset.prod_pos fun j hj ↦ by linarith [(abs_lt.mp (hx j hj)).1]
  have hm : 0 < ∏ j ∈ s, (1 - x j) :=
    Finset.prod_pos fun j hj ↦ by linarith [(abs_lt.mp (hx j hj)).2]
  exact add_pos (mul_pos (Real.exp_pos _) hp) (mul_pos (Real.exp_pos _) hm)

/-- Factor-removal identity $K^+(\boldsymbol{x}, h) - K^+(\boldsymbol{x}_{-i}, h) = x_i \,
K^-(\boldsymbol{x}_{-i}, h)$ (`Draft2.tex:1316`). -/
theorem betheKPlus_sub_erase {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s)
    (x : ι → ℝ) (h : ℝ) :
    betheKPlus s x h - betheKPlus (s.erase i) x h = x i * betheKMinus (s.erase i) x h := by
  rw [betheKPlus_def, betheKPlus_def, betheKMinus_def,
    ← Finset.mul_prod_erase s (fun j ↦ 1 + x j) hi,
    ← Finset.mul_prod_erase s (fun j ↦ 1 - x j) hi]
  ring

/-- Algebraic ratio identity $K^-(\boldsymbol{x}_{-i}, h) / K^+(\boldsymbol{x}, h) =
G(\boldsymbol{x}_{-i}, h) / (1 + x_i G(\boldsymbol{x}_{-i}, h))$ (`Draft2.tex:1313`, Eq.
`property_algebra`). -/
theorem betheKMinus_div_betheKPlus {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s)
    {x : ι → ℝ} (hx : ∀ j ∈ s, |x j| < 1) (h : ℝ) :
    betheKMinus (s.erase i) x h / betheKPlus s x h =
      betheG (s.erase i) x h / (1 + x i * betheG (s.erase i) x h) := by
  have hKP : 0 < betheKPlus s x h := betheKPlus_pos hx h
  have hKPe : 0 < betheKPlus (s.erase i) x h :=
    betheKPlus_pos (fun j hj ↦ hx j (Finset.mem_of_mem_erase hj)) h
  have hsub := betheKPlus_sub_erase hi x h
  have hden : 1 + x i * betheG (s.erase i) x h = betheKPlus s x h / betheKPlus (s.erase i) x h := by
    rw [betheG_def]; field_simp [hKPe.ne']; linarith
  rw [hden, betheG_def]; field_simp [hKP.ne', hKPe.ne']

/-- Exact hyperbolic-tangent identity $G(\boldsymbol{x}, h) = \tanh(h + \sum_{j \in s}
\mathrm{artanh}(x_j))$ for $|x_j| < 1$ (`Draft2.tex:1320-1323`, Eq. `G_x`). -/
theorem betheG_eq_tanh {ι : Type*} {s : Finset ι} {x : ι → ℝ} (hx : ∀ j ∈ s, |x j| < 1) (h : ℝ) :
    betheG s x h = Real.tanh (h + ∑ j ∈ s, Real.artanh (x j)) := by
  let A : ℝ := h + ∑ j ∈ s, Real.artanh (x j)
  let P : ℝ := ∏ j ∈ s, (1 + x j); let Q : ℝ := ∏ j ∈ s, (1 - x j)
  have hP_pos : 0 < P := Finset.prod_pos fun j hj ↦ by linarith [(abs_lt.mp (hx j hj)).1]
  have hQ_pos : 0 < Q := Finset.prod_pos fun j hj ↦ by linarith [(abs_lt.mp (hx j hj)).2]
  have hprod_exp : ∏ j ∈ s, Real.exp (2 * Real.artanh (x j)) = P / Q := by
    rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_ioo := abs_lt.mp (hx j hj)
    rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hj_ioo),
      show 2 * (1 / 2 * Real.log ((1 + x j) / (1 - x j))) =
        Real.log ((1 + x j) / (1 - x j)) by ring,
      Real.exp_log (div_pos (by linarith [hj_ioo.1]) (by linarith [hj_ioo.2]))]
  have hexp2 : Real.exp (2 * A) = (Real.exp h * P) / (Real.exp (-h) * Q) := by
    have hmul2 : 2 * A = (h - (-h)) + ∑ j ∈ s, (2 * Real.artanh (x j)) := by
      simp only [A, mul_add, Finset.mul_sum]; ring
    rw [hmul2, Real.exp_add, Real.exp_sub, Real.exp_sum, hprod_exp, div_mul_div_comm]
  have htanh : Real.tanh A = (Real.exp (2 * A) - 1) / (Real.exp (2 * A) + 1) := by
    rw [Real.tanh_eq,
      show Real.exp (2 * A) = Real.exp A * Real.exp A by rw [← Real.exp_add, two_mul],
      Real.exp_neg A]
    have hden1 : Real.exp A + (Real.exp A)⁻¹ ≠ 0 := (add_pos (Real.exp_pos _) (by positivity)).ne'
    have hden2 : Real.exp A * Real.exp A + 1 ≠ 0 := (by positivity)
    field_simp [(Real.exp_pos A).ne', hden1, hden2]
  rw [betheG_def, betheKMinus_def, betheKPlus_def]
  change (Real.exp h * P - Real.exp (-h) * Q) / (Real.exp h * P + Real.exp (-h) * Q) =
    Real.tanh A
  rw [htanh, hexp2]
  have hden1 : Real.exp h * P + Real.exp (-h) * Q ≠ 0 := (by positivity)
  have hden2 : Real.exp h * P / (Real.exp (-h) * Q) + 1 ≠ 0 := (by positivity)
  field_simp [hden1, hQ_pos.ne', (Real.exp_pos (-h)).ne', hden2]

end BetheAlgebra

/-! ### 3. Positive BP Fixed Point, Jacobian Invertibility, and IFT Differentiability -/

section FixedPointDifferentiability

/-- Canonical positive belief-propagation fixed point $\bar{\boldsymbol{z}}(\boldsymbol{\beta},
\boldsymbol{h}) = \lim_{s \to \infty} \boldsymbol{z}(s, +\boldsymbol{\infty})$. -/
noncomputable def bpPosFixedPoint {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) : EdgeIdx k → ℝ :=
  bpLimit k β h (fun _ ↦ ⊤)

/-- Definitional unfolding of `bpPosFixedPoint`. -/
theorem bpPosFixedPoint_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    bpPosFixedPoint k β h = bpLimit k β h (fun _ ↦ ⊤) := by
  unfold bpPosFixedPoint; rfl

/-- Under Case (i) ($h_a > 0$) or Case (ii) ($h_a \ge 0$, $\exists a_0, h_{a_0} > 0$,
$k_a \ge 2$), `bpPosFixedPoint` coincides with the free-boundary limit `bpLimit k β h 0`. -/
theorem bpPosFixedPoint_eq_zero_limit {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a))) :
    bpPosFixedPoint k β h = bpLimit k β h 0 := by
  rw [bpPosFixedPoint_def]
  rcases hh with hpos | ⟨hnn, hex, hdeg⟩
  · exact bpLimit_eq_of_tendsto k β h
      ((bp_unique_nonneg_of_pos_fields k hf.k_ne_zero_iff hβ hpos).2.2.2 (fun _ ↦ ⊤) fun _ ↦ le_top)
  · exact bpLimit_eq_of_tendsto k β h
      ((bp_unique_nonneg_of_nonneg_one_pos hf hβ hdeg hnn hex).2.2.2 (fun _ ↦ ⊤) fun _ ↦ le_top)

/-- `bpPosFixedPoint k β h` is a fixed point of `bpStep k β h`. -/
theorem isBPFixedPoint_bpPosFixedPoint {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ} (hβ : ∀ a b, 0 ≤ β a b) :
    IsBPFixedPoint k β h (bpPosFixedPoint k β h) :=
  isBPFixedPoint_bpLimit_top k h hβ

/-- Every coordinate of `bpPosFixedPoint k β h` is strictly positive under Case (i) or Case (ii). -/
theorem bpPosFixedPoint_pos {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a)))
    (e : EdgeIdx k) : 0 < bpPosFixedPoint k β h e := by
  rw [bpPosFixedPoint_eq_zero_limit hf hβ hh]
  rcases hh with hpos | ⟨hnn, hex, hdeg⟩
  · exact (hpos e.1.1).trans_le
      ((bp_unique_nonneg_of_pos_fields k hf.k_ne_zero_iff hβ hpos).2.2.1 e)
  · exact (bp_unique_nonneg_of_nonneg_one_pos hf hβ hdeg hnn hex).2.1 e

/-- Every componentwise nonnegative fixed point of `bpStep k β h` equals `bpPosFixedPoint k β h`
under Case (i) or Case (ii). -/
theorem eq_bpPosFixedPoint_of_nonneg {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a)))
    {z : EdgeIdx k → ℝ} (hz_nn : ∀ e, 0 ≤ z e) (hz_fp : IsBPFixedPoint k β h z) :
    z = bpPosFixedPoint k β h := by
  have hfp := isBPFixedPoint_bpPosFixedPoint (k := k) (h := h) hβ.nonneg
  have hpos := bpPosFixedPoint_pos hf hβ hh
  rcases hh with hpos_h | ⟨hnn, hex, hdeg⟩
  · exact (bp_unique_nonneg_of_pos_fields k hf.k_ne_zero_iff hβ hpos_h).1.unique
      ⟨hz_nn, hz_fp⟩ ⟨fun e ↦ (hpos e).le, hfp⟩
  · exact (bp_unique_nonneg_of_nonneg_one_pos hf hβ hdeg hnn hex).1.unique
      ⟨hz_nn, hz_fp⟩ ⟨fun e ↦ (hpos e).le, hfp⟩

/-- Jacobian matrix $J(\boldsymbol{z}) = D_{\boldsymbol{z}}(\mathrm{bpStep})$ indexed by
$\mathcal{E} \times \mathcal{E}$. -/
noncomputable def bpJacobian {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) :
    Matrix (EdgeIdx k) (EdgeIdx k) ℝ :=
  fun e₁ e₂ ↦ if e₁.1.1 = e₂.1.2 then
    ((k e₁.1.1 e₂.1.1 - if e₁.1.2 = e₂.1.1 then 1 else 0 : ℕ) : ℝ) *
      deriv (cavityF (β e₁.1.1 e₂.1.1)) (z e₂)
  else 0

/-- Definitional unfolding of `bpJacobian`. -/
theorem bpJacobian_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) (e₁ e₂ : EdgeIdx k) :
    bpJacobian k β z e₁ e₂ = if e₁.1.1 = e₂.1.2 then
      ((k e₁.1.1 e₂.1.1 - if e₁.1.2 = e₂.1.1 then 1 else 0 : ℕ) : ℝ) *
        deriv (cavityF (β e₁.1.1 e₂.1.1)) (z e₂)
    else 0 := by
  unfold bpJacobian; rfl

private lemma bpJacobian_mulVec {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z w : EdgeIdx k → ℝ) (e : EdgeIdx k) :
    (bpJacobian k β z).mulVec w e =
      ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
          deriv (cavityF (β e.1.1 c)) (z ⟨(c, e.1.1), hc⟩) * w ⟨(c, e.1.1), hc⟩
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, bpJacobian_def, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun e₂ _ _ ↦ e₂.1.1) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun e₂ h₂ _ e₂' h₂' _ hfst ↦ Subtype.ext (Prod.ext hfst
      ((Finset.mem_filter.mp h₂).2.symm.trans (Finset.mem_filter.mp h₂').2)))
    (fun c _ hne ↦ ?_) (fun e₂ h₂ _ ↦ ?_)
  · have hc : k c e.1.1 ≠ 0 := by by_contra h0; exact hne (by simp [h0])
    exact ⟨⟨(c, e.1.1), hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      by simpa [hc] using hne, rfl⟩
  · have hd₂ : e.1.1 = e₂.1.2 := (Finset.mem_filter.mp h₂).2
    have hc : k e₂.1.1 e.1.1 ≠ 0 := hd₂.symm ▸ e₂.2
    have heq : ∀ h : k e₂.1.1 e.1.1 ≠ 0, (⟨(e₂.1.1, e.1.1), h⟩ : EdgeIdx k) = e₂ :=
      fun _ ↦ Subtype.ext (Prod.ext rfl hd₂)
    simp_rw [heq]; simp [hc]

private lemma bpJacobian_nonneg {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, 0 ≤ β a b) (z : EdgeIdx k → ℝ)
    (e₁ e₂ : EdgeIdx k) : 0 ≤ bpJacobian k β z e₁ e₂ := by
  rw [bpJacobian_def]
  by_cases h : e₁.1.1 = e₂.1.2
  · rw [ite_eq_left h]; exact mul_nonneg (Nat.cast_nonneg _) (deriv_cavityF_nonneg (hβ _ _) _)
  · rw [ite_eq_right h]

private lemma exists_pos_rem_deg {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) (e : EdgeIdx k) :
    ∃ c : Fin n, 0 < k e.1.1 c - (if e.1.2 = c then 1 else 0) := by
  by_contra hnone; push Not at hnone
  have hsum : classDeg k e.1.1 ≤ 1 := by
    rw [classDeg_def]
    calc ∑ c : Fin n, k e.1.1 c
        ≤ ∑ c : Fin n, (if e.1.2 = c then 1 else 0) := Finset.sum_le_sum fun c _ ↦
          Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero (hnone c))
      _ = 1 := by simp
  have := hdeg e.1.1; omega

/-- Strict contraction inequality $(J(\bar{\boldsymbol{z}})\bar{\boldsymbol{z}})_e < \bar{z}_e$ for
every directed class edge $e \in \mathcal{E}$. -/
theorem bpJacobian_mulVec_lt {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a)))
    (e : EdgeIdx k) :
    (bpJacobian k β (bpPosFixedPoint k β h)).mulVec (bpPosFixedPoint k β h) e <
      bpPosFixedPoint k β h e := by
  set z := bpPosFixedPoint k β h
  have hz_fp : IsBPFixedPoint k β h z := isBPFixedPoint_bpPosFixedPoint hβ.nonneg
  have hz_pos : ∀ e', 0 < z e' := bpPosFixedPoint_pos hf hβ hh
  have hz_eq : z e = h e.1.1 + ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
      ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
        cavityF (β e.1.1 c) (z ⟨(c, e.1.1), hc⟩) else 0 :=
    ((isBPFixedPoint_iff k β h).mp hz_fp e).symm
  rw [bpJacobian_mulVec, hz_eq]
  have hterm_le : ∀ c : Fin n,
      (if hc : k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
          deriv (cavityF (β e.1.1 c)) (z ⟨(c, e.1.1), hc⟩) * z ⟨(c, e.1.1), hc⟩ else 0) ≤
      (if hc : k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
          cavityF (β e.1.1 c) (z ⟨(c, e.1.1), hc⟩) else 0) := fun c ↦ by
    by_cases hc : k c e.1.1 ≠ 0
    · rw [dite_eq_left hc, dite_eq_left hc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (deriv_cavityF_mul_lt (hβ.pos_of_ne_zero ((hf.k_ne_zero_iff e.1.1 c).mpr hc))
          (hz_pos _)).le (Nat.cast_nonneg _)
    · rw [dite_eq_right hc, dite_eq_right hc]
  rcases hh with hpos | ⟨hnn, _, hdeg⟩
  · exact (Finset.sum_le_sum fun c _ ↦ hterm_le c).trans_lt (lt_add_of_pos_left _ (hpos e.1.1))
  · obtain ⟨c₀, hc₀⟩ := exists_pos_rem_deg hdeg e
    have hke : k e.1.1 c₀ ≠ 0 := fun h0 ↦ by simp [h0] at hc₀
    have hkc : k c₀ e.1.1 ≠ 0 := (hf.k_ne_zero_iff e.1.1 c₀).mp hke
    have hlt_sum : (∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
          ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
            deriv (cavityF (β e.1.1 c)) (z ⟨(c, e.1.1), hc⟩) * z ⟨(c, e.1.1), hc⟩ else 0) <
        ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
          ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
            cavityF (β e.1.1 c) (z ⟨(c, e.1.1), hc⟩) else 0 := by
      refine Finset.sum_lt_sum (fun c _ ↦ hterm_le c) ⟨c₀, Finset.mem_univ c₀, ?_⟩
      rw [dite_eq_left hkc, dite_eq_left hkc, mul_assoc]
      exact mul_lt_mul_of_pos_left
        (deriv_cavityF_mul_lt (hβ.pos_of_ne_zero hke) (hz_pos _)) (Nat.cast_pos.mpr hc₀)
    linarith [hnn e.1.1]

/-- Continuous linear endomorphism $I - J(\boldsymbol{z})$ on $\mathbb{R}^{\mathcal{E}}$ associated
with `bpJacobian`. -/
noncomputable def bpIdSubJacobianCLM {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) :
    (EdgeIdx k → ℝ) →L[ℝ] (EdgeIdx k → ℝ) :=
  ContinuousLinearMap.id ℝ (EdgeIdx k → ℝ) - (bpJacobian k β z).mulVecLin.toContinuousLinearMap

/-- Invertibility of $I - J(\bar{\boldsymbol{z}})$ on $\mathbb{R}^{\mathcal{E}}$ under Case (i)
or Case (ii). -/
theorem isInvertible_id_sub_bpJacobian {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a))) :
    (bpIdSubJacobianCLM k β (bpPosFixedPoint k β h)).IsInvertible := by
  set z := bpPosFixedPoint k β h
  set J := bpJacobian k β z
  set T := bpIdSubJacobianCLM k β z
  have hz_pos : ∀ e, 0 < z e := bpPosFixedPoint_pos hf hβ hh
  have hinj : Function.Injective T.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hne
    have hex : ∃ e : EdgeIdx k, w e ≠ 0 := Function.ne_iff.mp hne
    have hJw : J.mulVec w = w := by
      ext e; have he := congrFun hw e
      change (w - J.mulVec w) e = 0 at he
      simp only [Pi.sub_apply] at he; linarith
    have hneE : (Finset.univ : Finset (EdgeIdx k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr hf.nonempty_edgeIdx
    obtain ⟨e₀, _, he₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun e ↦ |w e| / z e) hneE
    set M : ℝ := |w e₀| / z e₀
    have hM_pos : 0 < M := by
      obtain ⟨e₁, he₁⟩ := hex
      exact lt_of_lt_of_le (div_pos (abs_pos.mpr he₁) (hz_pos e₁))
        (he₀_max e₁ (Finset.mem_univ e₁))
    have hwe₀ : |w e₀| = M * z e₀ := by
      dsimp only [M]; exact (div_mul_cancel₀ _ (hz_pos e₀).ne').symm
    have hle_M : ∀ e₂ : EdgeIdx k, |w e₂| ≤ M * z e₂ := fun e₂ ↦
      (div_le_iff₀ (hz_pos e₂)).mp (he₀_max e₂ (Finset.mem_univ e₂))
    have hchain : M * z e₀ ≤ M * (J.mulVec z e₀) :=
      calc M * z e₀ = |w e₀| := hwe₀.symm
        _ = |(J.mulVec w) e₀| := by rw [hJw]
        _ = |∑ e₂ : EdgeIdx k, J e₀ e₂ * w e₂| := rfl
        _ ≤ ∑ e₂ : EdgeIdx k, |J e₀ e₂ * w e₂| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ e₂ : EdgeIdx k, J e₀ e₂ * |w e₂| := Finset.sum_congr rfl fun e₂ _ ↦ by
              rw [abs_mul, abs_of_nonneg (bpJacobian_nonneg hβ.nonneg z e₀ e₂)]
        _ ≤ ∑ e₂ : EdgeIdx k, J e₀ e₂ * (M * z e₂) := Finset.sum_le_sum fun e₂ _ ↦
              mul_le_mul_of_nonneg_left (hle_M e₂) (bpJacobian_nonneg hβ.nonneg z e₀ e₂)
        _ = M * (J.mulVec z e₀) := by
              rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlt := mul_lt_mul_of_pos_left (bpJacobian_mulVec_lt hf hβ hh e₀) hM_pos
    linarith
  have hbij : Function.Bijective T.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv, by ext w; rfl⟩

private lemma hasStrictDerivAt_tanh (x : ℝ) :
    HasStrictDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have he1 : HasStrictDerivAt Real.exp (Real.exp x) x := Real.hasStrictDerivAt_exp x
  have he2 : HasStrictDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    have h := (Real.hasStrictDerivAt_exp (-x)).comp x (hasStrictDerivAt_id x).neg
    simpa [Function.comp_def] using h
  have hden : Real.exp x + Real.exp (-x) ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hq : HasStrictDerivAt (fun y : ℝ ↦ (Real.exp y - Real.exp (-y)) /
      (Real.exp y + Real.exp (-y))) _ x := (he1.fun_sub he2).div (he1.fun_add he2) hden
  rw [show (fun y : ℝ ↦ (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y))) =
      Real.tanh from funext fun y ↦ (Real.tanh_eq y).symm] at hq
  refine hq.congr_deriv ?_
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.cosh_eq]
  have hc : (Real.exp x + Real.exp (-x)) / 2 ≠ 0 := div_ne_zero hden two_ne_zero
  field_simp [hden, hc]; linear_combination 4 * hprod

private lemma hasStrictDerivAt_artanh {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasStrictDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have hnum : HasStrictDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasStrictDerivAt_id x).const_add 1
  have hden : HasStrictDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasStrictDerivAt_id x).const_sub 1
  have hq : HasStrictDerivAt (fun y : ℝ ↦ Real.log ((1 + y) / (1 - y)))
      ((1 * (1 - x) - (1 + x) * -1) / (1 - x) ^ 2 / ((1 + x) / (1 - x))) x :=
    (hnum.fun_div hden h2.ne').log (div_pos h1 h2).ne'
  have hhalf : HasStrictDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + y) / (1 - y)))
      (1 - x ^ 2)⁻¹ x := by
    refine (hq.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have hf : (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [hf]; field_simp [h1.ne', h2.ne']; ring
  refine hhalf.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hy)).symm

private lemma hasFDerivAt_bpStep_z {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (z : EdgeIdx k → ℝ) :
    HasFDerivAt (bpStep k β h) (bpJacobian k β z).mulVecLin.toContinuousLinearMap z := by
  have hpi : (bpJacobian k β z).mulVecLin.toContinuousLinearMap =
      ContinuousLinearMap.pi fun e ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx k ↦ ℝ) e).comp
          (bpJacobian k β z).mulVecLin.toContinuousLinearMap := by ext w e; rfl
  rw [hpi, hasFDerivAt_pi]
  intro e
  have hfun : (fun w : EdgeIdx k → ℝ ↦ bpStep k β h w e) =
      fun w ↦ h e.1.1 + ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
          cavityF (β e.1.1 c) (w ⟨(c, e.1.1), hc⟩) else 0 :=
    funext fun w ↦ bpStep_def k β h w e
  rw [hfun]
  have hsum : HasFDerivAt
      (fun w : EdgeIdx k → ℝ ↦ ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
        ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
          cavityF (β e.1.1 c) (w ⟨(c, e.1.1), hc⟩) else 0)
      (∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
        (((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
          deriv (cavityF (β e.1.1 c)) (z ⟨(c, e.1.1), hc⟩)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx k ↦ ℝ)
            (⟨(c, e.1.1), hc⟩ : EdgeIdx k)
        else 0) z := by
    refine HasFDerivAt.fun_sum fun c _ ↦ ?_
    by_cases hc : k c e.1.1 ≠ 0
    · simp_rw [dite_eq_left hc]
      have hd : HasDerivAt (cavityF (β e.1.1 c))
          (deriv (cavityF (β e.1.1 c)) (z ⟨(c, e.1.1), hc⟩)) (z ⟨(c, e.1.1), hc⟩) := by
        rw [deriv_cavityF_eq]; exact hasDerivAt_cavityF _ _
      have hcomp := hd.comp_hasFDerivAt z
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx k ↦ ℝ)
          (⟨(c, e.1.1), hc⟩ : EdgeIdx k)).hasFDerivAt
      simpa [mul_smul] using
        hcomp.const_mul ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ)
    · simp_rw [dite_eq_right hc]; exact hasFDerivAt_const 0 z
  have hadd := hsum.const_add (h e.1.1)
  convert hadd using 1
  ext w
  simp only [ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    sum_apply, bpJacobian_mulVec]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : k c e.1.1 ≠ 0
  · simp [hc, smul_eq_mul, mul_assoc]
  · simp [hc]

private lemma exists_implicit_bp_curve {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α)
    (βc : ℝ → Matrix (Fin n) (Fin n) ℝ) (hc : ℝ → Fin n → ℝ) (t₀ : ℝ)
    (hβ₀ : IsFerromagneticCoupling k (βc t₀))
    (hh₀ : (∀ a : Fin n, 0 < hc t₀ a) ∨
      ((∀ a : Fin n, 0 ≤ hc t₀ a) ∧ (∃ a₀ : Fin n, 0 < hc t₀ a₀) ∧
        (∀ a : Fin n, 2 ≤ classDeg k a)))
    (hβ' : ∀ a c, ∃ d, HasStrictDerivAt (fun t ↦ βc t a c) d t₀)
    (hh' : ∀ a, ∃ d, HasStrictDerivAt (fun t ↦ hc t a) d t₀) :
    ∃ ψ : ℝ → EdgeIdx k → ℝ,
      DifferentiableAt ℝ ψ t₀ ∧
      Filter.Tendsto ψ (𝓝 t₀) (𝓝 (bpPosFixedPoint k (βc t₀) (hc t₀))) ∧
      (∀ᶠ t in 𝓝 t₀, IsBPFixedPoint k (βc t) (hc t) (ψ t)) := by
  set z₀ := bpPosFixedPoint k (βc t₀) (hc t₀)
  let F : ℝ × (EdgeIdx k → ℝ) → EdgeIdx k → ℝ := fun p ↦ p.2 - bpStep k (βc p.1) (hc p.1) p.2
  have hsnd : HasStrictFDerivAt (Prod.snd : ℝ × (EdgeIdx k → ℝ) → EdgeIdx k → ℝ)
      (ContinuousLinearMap.snd ℝ ℝ (EdgeIdx k → ℝ)) (t₀, z₀) := hasStrictFDerivAt_snd
  have hfst : HasStrictFDerivAt (Prod.fst : ℝ × (EdgeIdx k → ℝ) → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ (EdgeIdx k → ℝ)) (t₀, z₀) := hasStrictFDerivAt_fst
  have hF_coord : ∀ e : EdgeIdx k, ∃ L : ℝ × (EdgeIdx k → ℝ) →L[ℝ] ℝ,
      HasStrictFDerivAt (fun p ↦ F p e) L (t₀, z₀) := fun e ↦ by
    have hz_e : HasStrictFDerivAt (fun p : ℝ × (EdgeIdx k → ℝ) ↦ p.2 e)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx k ↦ ℝ) e).comp
          (ContinuousLinearMap.snd ℝ ℝ _)) (t₀, z₀) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx k ↦ ℝ) e).hasStrictFDerivAt.comp
        (t₀, z₀) hsnd
    obtain ⟨dh, hdh⟩ := hh' e.1.1
    have hh_e : HasStrictFDerivAt (fun p : ℝ × (EdgeIdx k → ℝ) ↦ hc p.1 e.1.1)
        (dh • ContinuousLinearMap.fst ℝ ℝ (EdgeIdx k → ℝ)) (t₀, z₀) :=
      HasStrictDerivAt.comp_hasStrictFDerivAt (h₂ := fun t ↦ hc t e.1.1) (t₀, z₀) hdh hfst
    have hterm : ∀ c : Fin n, ∃ Lc : ℝ × (EdgeIdx k → ℝ) →L[ℝ] ℝ,
        HasStrictFDerivAt (fun p : ℝ × (EdgeIdx k → ℝ) ↦
          if hc_ne : k c e.1.1 ≠ 0 then
            ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
              cavityF (βc p.1 e.1.1 c) (p.2 ⟨(c, e.1.1), hc_ne⟩)
          else 0) Lc (t₀, z₀) := fun c ↦ by
      by_cases hkc : k c e.1.1 ≠ 0
      · simp_rw [dite_eq_left hkc]
        obtain ⟨db, hdb⟩ := hβ' e.1.1 c
        have hb1 : HasStrictFDerivAt (fun p : ℝ × (EdgeIdx k → ℝ) ↦ βc p.1 e.1.1 c)
            (db • ContinuousLinearMap.fst ℝ ℝ (EdgeIdx k → ℝ)) (t₀, z₀) :=
          HasStrictDerivAt.comp_hasStrictFDerivAt (h₂ := fun t ↦ βc t e.1.1 c) (t₀, z₀) hdb hfst
        have htb := (hasStrictDerivAt_tanh (βc t₀ e.1.1 c)).comp_hasStrictFDerivAt (t₀, z₀) hb1
        have hz1 : HasStrictFDerivAt (fun p : ℝ × (EdgeIdx k → ℝ) ↦ p.2 ⟨(c, e.1.1), hkc⟩)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx k ↦ ℝ)
              ⟨(c, e.1.1), hkc⟩).comp (ContinuousLinearMap.snd ℝ ℝ _)) (t₀, z₀) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EdgeIdx k ↦ ℝ)
            _).hasStrictFDerivAt.comp (t₀, z₀) hsnd
        have htz := (hasStrictDerivAt_tanh (z₀ ⟨(c, e.1.1), hkc⟩)).comp_hasStrictFDerivAt
          (t₀, z₀) hz1
        have hprod := htb.mul htz
        have hcomp := (hasStrictDerivAt_artanh
          (tanh_mul_tanh_mem_Ioo (βc t₀ e.1.1 c) (z₀ ⟨(c, e.1.1), hkc⟩))).comp_hasStrictFDerivAt
          (t₀, z₀) hprod
        exact ⟨_, hcomp.const_mul ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ)⟩
      · simp_rw [dite_eq_right hkc]
        exact ⟨0, hasStrictFDerivAt_const 0 (t₀, z₀)⟩
    choose Lc hLc using hterm
    have hstep : HasStrictFDerivAt
        (fun p : ℝ × (EdgeIdx k → ℝ) ↦ bpStep k (βc p.1) (hc p.1) p.2 e)
        (dh • ContinuousLinearMap.fst ℝ ℝ (EdgeIdx k → ℝ) + ∑ c : Fin n, Lc c) (t₀, z₀) := by
      simp_rw [bpStep_def]; exact hh_e.add (HasStrictFDerivAt.fun_sum fun c _ ↦ hLc c)
    exact ⟨_, hz_e.sub hstep⟩
  choose Le hLe using hF_coord
  have hF_deriv : HasStrictFDerivAt F (ContinuousLinearMap.pi Le) (t₀, z₀) :=
    hasStrictFDerivAt_pi.mpr hLe
  have hF_inr : (ContinuousLinearMap.pi Le).comp (ContinuousLinearMap.inr ℝ ℝ (EdgeIdx k → ℝ)) =
      bpIdSubJacobianCLM k (βc t₀) z₀ := by
    have hd1 : HasFDerivAt (fun z ↦ F (t₀, z))
        ((ContinuousLinearMap.pi Le).comp (ContinuousLinearMap.inr ℝ ℝ (EdgeIdx k → ℝ))) z₀ :=
      hF_deriv.hasFDerivAt.comp z₀ (hasFDerivAt_const t₀ z₀ |>.prodMk (hasFDerivAt_id z₀))
    have hd2 : HasFDerivAt (fun z ↦ F (t₀, z)) (bpIdSubJacobianCLM k (βc t₀) z₀) z₀ :=
      (hasFDerivAt_id z₀).sub (hasFDerivAt_bpStep_z k (βc t₀) (hc t₀) z₀)
    exact hd1.unique hd2
  have hinv : ((ContinuousLinearMap.pi Le).comp (ContinuousLinearMap.inr ℝ ℝ _)).IsInvertible := by
    rw [hF_inr]; exact isInvertible_id_sub_bpJacobian hf hβ₀ hh₀
  refine ⟨hF_deriv.implicitFunctionOfProdDomain hinv,
    (hF_deriv.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.differentiableAt,
    hF_deriv.tendsto_implicitFunctionOfProdDomain hinv, ?_⟩
  have hF0 : F (t₀, z₀) = 0 := by
    dsimp only [F]
    have hfp : bpStep k (βc t₀) (hc t₀) z₀ = z₀ :=
      (isBPFixedPoint_def k (βc t₀) (hc t₀) z₀).mp (isBPFixedPoint_bpPosFixedPoint hβ₀.nonneg)
    rw [hfp, sub_self]
  filter_upwards [hF_deriv.eventually_apply_implicitFunctionOfProdDomain hinv] with t ht
  rw [hF0] at ht
  exact (sub_eq_zero.mp ht).symm

private lemma half_cavityF_lt_cavityF_half {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    (1 / 2 : ℝ) * cavityF b x < cavityF b (x / 2) := by
  have hx2 : 0 < x / 2 := half_pos hx
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope (cavityF b) (deriv (cavityF b)) hx2
    (fun y _ ↦ (hasDerivAt_cavityF b y).continuousAt.continuousWithinAt)
    (fun y _ ↦ by rw [deriv_cavityF_eq]; exact hasDerivAt_cavityF b y)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope (cavityF b) (deriv (cavityF b))
    (show x / 2 < x by linarith)
    (fun y _ ↦ (hasDerivAt_cavityF b y).continuousAt.continuousWithinAt)
    (fun y _ ↦ by rw [deriv_cavityF_eq]; exact hasDerivAt_cavityF b y)
  have h1 : cavityF b (x / 2) = deriv (cavityF b) c₁ * (x / 2) := by
    have h := ((eq_div_iff (sub_pos.mpr hx2).ne').mp hs₁).symm
    simpa [cavityF_zero_right] using h
  have h2 : cavityF b x - cavityF b (x / 2) = deriv (cavityF b) c₂ * (x / 2) := by
    have h := ((eq_div_iff (show x - x / 2 ≠ 0 by linarith)).mp hs₂).symm
    simpa [show x - x / 2 = x / 2 by ring] using h
  have hmono : StrictMonoOn Real.cosh (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun y hy ↦ by
      rw [Real.deriv_cosh]; exact Real.sinh_pos_iff.mpr (by simpa [interior_Ici] using hy)
  have hcosh_lt : Real.cosh (2 * c₁) < Real.cosh (2 * c₂) :=
    hmono (Set.mem_Ici.mpr (by linarith [hc₁.1]))
      (Set.mem_Ici.mpr (by linarith [hc₁.1, hc₁.2, hc₂.1])) (by linarith [hc₁.2, hc₂.1])
  have hd_lt : deriv (cavityF b) c₂ < deriv (cavityF b) c₁ := by
    rw [deriv_cavityF_eq, deriv_cavityF_eq]
    exact div_lt_div_of_pos_left (Real.sinh_pos_iff.mpr (by linarith))
      (add_pos (Real.cosh_pos _) (Real.cosh_pos _)) (add_lt_add_right hcosh_lt _)
  have hmul := mul_lt_mul_of_pos_right hd_lt hx2
  linarith

/-- Differentiability of $t \mapsto \bar{\boldsymbol{z}}(t\boldsymbol{\beta}, \boldsymbol{h})$ at
every $t_0 > 0$. -/
theorem differentiableAt_bpPosFixedPoint_scale {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a)))
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    DifferentiableAt ℝ (fun t : ℝ ↦ bpPosFixedPoint k (t • β) h) t₀ := by
  have hβt : ∀ t : ℝ, 0 < t → IsFerromagneticCoupling k (t • β) := fun t ht ↦
    ⟨fun a b ↦ by simp [hβ.symm a b],
     fun a b hab ↦ mul_pos ht (hβ.pos_of_ne_zero hab),
     fun a b ↦ mul_nonneg ht.le (hβ.nonneg a b)⟩
  obtain ⟨ψ, hψ_diff, hψ_tend, hψ_fp⟩ := exists_implicit_bp_curve hf (fun t ↦ t • β) (fun _ ↦ h) t₀
    (hβt t₀ ht₀) hh
    (fun a c ↦ ⟨β a c, by simpa using (hasStrictDerivAt_id t₀).mul_const (β a c)⟩)
    (fun a ↦ ⟨0, hasStrictDerivAt_const t₀ (h a)⟩)
  have hψ_pos : ∀ᶠ t in 𝓝 t₀, ∀ e : EdgeIdx k, 0 < ψ t e := by
    rw [Filter.eventually_all]; intro e
    exact (tendsto_pi_nhds.mp hψ_tend e).eventually
      (isOpen_Ioi.mem_nhds (bpPosFixedPoint_pos hf (hβt t₀ ht₀) hh e))
  refine hψ_diff.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht₀, hψ_fp, hψ_pos] with t ht hfp hpos
  exact (eq_bpPosFixedPoint_of_nonneg hf (hβt t ht) hh (fun e ↦ (hpos e).le) hfp).symm

/-- Differentiability of $s \mapsto \bar{\boldsymbol{z}}(\boldsymbol{\beta} + s \mathbf{1}_{\{b,
b'\}}, \boldsymbol{h})$ at $s = 0$ for every $(b, b') \in \mathcal{E}$. -/
theorem differentiableAt_bpPosFixedPoint_betaEntry {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a)))
    {b b' : Fin n} (hbb' : k b b' ≠ 0) :
    DifferentiableAt ℝ (fun s : ℝ ↦ bpPosFixedPoint k (β + s • symmIndicator b b') h) 0 := by
  have hβ0 : IsFerromagneticCoupling k (β + (0 : ℝ) • symmIndicator b b') := by simpa using hβ
  obtain ⟨ψ, hψ_diff, hψ_tend, hψ_fp⟩ := exists_implicit_bp_curve hf
    (fun s ↦ β + s • symmIndicator b b') (fun _ ↦ h) 0 hβ0 hh
    (fun a c ↦ ⟨symmIndicator b b' a c, by
      simpa using ((hasStrictDerivAt_id (0 : ℝ)).mul_const (symmIndicator b b' a c)).const_add
        (β a c)⟩)
    (fun a ↦ ⟨0, hasStrictDerivAt_const (0 : ℝ) (h a)⟩)
  have hψ_pos : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ e : EdgeIdx k, 0 < ψ s e := by
    rw [Filter.eventually_all]; intro e
    exact (tendsto_pi_nhds.mp hψ_tend e).eventually
      (isOpen_Ioi.mem_nhds (bpPosFixedPoint_pos hf hβ0 hh e))
  have hpos_bb' : 0 < β b b' := hβ.pos_of_ne_zero hbb'
  have hferro_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), IsFerromagneticCoupling k (β + s • symmIndicator b b') := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-(β b b')) (β b b') from
      ⟨neg_lt_zero.mpr hpos_bb', hpos_bb'⟩)] with s hs
    have hpos_entry : ∀ a c, s(a, c) = s(b, b') → 0 < β a c + s := fun a c heq ↦ by
      have hβeq : β a c = β b b' := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hβ.symm]
      linarith [hs.1]
    refine ⟨fun a c ↦ by simp [hβ.symm a c, symmIndicator_symm b b' a c], fun a c hac ↦ ?_,
      fun a c ↦ ?_⟩
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, symmIndicator_def]
      split_ifs with heq
      · simpa [mul_one] using hpos_entry a c heq
      · simpa using hβ.pos_of_ne_zero hac
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, symmIndicator_def]
      split_ifs with heq
      · simpa [mul_one] using (hpos_entry a c heq).le
      · simpa using hβ.nonneg a c
  refine hψ_diff.congr_of_eventuallyEq ?_
  filter_upwards [hferro_nhds, hψ_fp, hψ_pos] with s hβs hfp hpos
  exact (eq_bpPosFixedPoint_of_nonneg hf hβs hh (fun e ↦ (hpos e).le) hfp).symm

/-- Differentiability of $x \mapsto \bar{\boldsymbol{z}}(\boldsymbol{\beta}, h[a \mapsto x])$ at
$x = h_a$ under Case (i) or Case (ii). -/
theorem differentiableAt_bpPosFixedPoint_field {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ c : Fin n, 0 < h c) ∨
      ((∀ c : Fin n, 0 ≤ h c) ∧ (∃ c₀ : Fin n, 0 < h c₀) ∧ (∀ c : Fin n, 2 ≤ classDeg k c)))
    (a : Fin n) :
    DifferentiableAt ℝ (fun x : ℝ ↦ bpPosFixedPoint k β (Function.update h a x)) (h a) := by
  have hupd0 : Function.update h a (h a) = h := Function.update_eq_self a h
  obtain ⟨ψ, hψ_diff, hψ_tend, hψ_fp⟩ := exists_implicit_bp_curve hf (fun _ ↦ β)
    (fun x ↦ Function.update h a x) (h a) hβ (by rwa [hupd0])
    (fun b c ↦ ⟨0, hasStrictDerivAt_const (h a) (β b c)⟩)
    (fun c ↦ by
      by_cases hca : c = a
      · subst hca; simp only [Function.update_self]; exact ⟨1, hasStrictDerivAt_id (h c)⟩
      · exact ⟨0, by simpa [hca] using hasStrictDerivAt_const (h a) (h c)⟩)
  rw [hupd0] at hψ_tend
  have hψ_pos : ∀ᶠ x in 𝓝 (h a), ∀ e : EdgeIdx k, 0 < ψ x e := by
    rw [Filter.eventually_all]; intro e
    exact (tendsto_pi_nhds.mp hψ_tend e).eventually
      (isOpen_Ioi.mem_nhds (bpPosFixedPoint_pos hf hβ hh e))
  refine hψ_diff.congr_of_eventuallyEq ?_
  rcases hh with hpos_h | ⟨hnn_h, hex_h, hdeg_h⟩
  · filter_upwards [isOpen_Ioi.mem_nhds (hpos_h a), hψ_fp, hψ_pos] with x hx hfp hpos
    have hhx : ∀ c : Fin n, 0 < Function.update h a x c := fun c ↦ by
      by_cases hca : c = a
      · subst hca; simpa using hx
      · simpa [hca] using hpos_h c
    exact (eq_bpPosFixedPoint_of_nonneg hf hβ (Or.inl hhx) (fun e ↦ (hpos e).le) hfp).symm
  · set z₀ := bpPosFixedPoint k β h
    have hz₀_pos : ∀ e, 0 < z₀ e := bpPosFixedPoint_pos hf hβ (Or.inr ⟨hnn_h, hex_h, hdeg_h⟩)
    have hz₀_fp : IsBPFixedPoint k β h z₀ := isBPFixedPoint_bpPosFixedPoint hβ.nonneg
    have hgap : ∀ e : EdgeIdx k,
        (1 / 2 : ℝ) * z₀ e < bpStep k β h (fun e' ↦ (1 / 2 : ℝ) * z₀ e') e := by
      intro e
      have hz_eq : z₀ e = h e.1.1 + ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
          ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
            cavityF (β e.1.1 c) (z₀ ⟨(c, e.1.1), hc⟩) else 0 :=
        ((isBPFixedPoint_iff k β h).mp hz₀_fp e).symm
      rw [bpStep_def, hz_eq]
      obtain ⟨c₀, hc₀⟩ := exists_pos_rem_deg hdeg_h e
      have hke : k e.1.1 c₀ ≠ 0 := fun h0 ↦ by simp [h0] at hc₀
      have hkc : k c₀ e.1.1 ≠ 0 := (hf.k_ne_zero_iff e.1.1 c₀).mp hke
      have hsum_lt : (1 / 2 : ℝ) * (∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
            ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
              cavityF (β e.1.1 c) (z₀ ⟨(c, e.1.1), hc⟩) else 0) <
          ∑ c : Fin n, if hc : k c e.1.1 ≠ 0 then
            ((k e.1.1 c - if e.1.2 = c then 1 else 0 : ℕ) : ℝ) *
              cavityF (β e.1.1 c) ((1 / 2 : ℝ) * z₀ ⟨(c, e.1.1), hc⟩) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_lt_sum (fun c _ ↦ ?_) ⟨c₀, Finset.mem_univ c₀, ?_⟩
        · by_cases hc : k c e.1.1 ≠ 0
          · rw [dite_eq_left hc, dite_eq_left hc]
            have hlt := half_cavityF_lt_cavityF_half
              (hβ.pos_of_ne_zero ((hf.k_ne_zero_iff e.1.1 c).mpr hc)) (hz₀_pos ⟨(c, e.1.1), hc⟩)
            rw [show (1 / 2 : ℝ) * z₀ ⟨(c, e.1.1), hc⟩ = z₀ ⟨(c, e.1.1), hc⟩ / 2 by ring]
            have := mul_le_mul_of_nonneg_left hlt.le
              (Nat.cast_nonneg (k e.1.1 c - if e.1.2 = c then 1 else 0)); linarith
          · rw [dite_eq_right hc, dite_eq_right hc, mul_zero]
        · rw [dite_eq_left hkc, dite_eq_left hkc]
          have hlt := half_cavityF_lt_cavityF_half (hβ.pos_of_ne_zero hke)
            (hz₀_pos ⟨(c₀, e.1.1), hkc⟩)
          rw [show (1 / 2 : ℝ) * z₀ ⟨(c₀, e.1.1), hkc⟩ = z₀ ⟨(c₀, e.1.1), hkc⟩ / 2 by ring]
          have := mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hc₀); linarith
      linarith [hnn_h e.1.1]
    have hgap_nhds : ∀ᶠ x in 𝓝 (h a), ∀ e : EdgeIdx k,
        (1 / 2 : ℝ) * ψ x e <
          bpStep k β (Function.update h a x) (fun e' ↦ (1 / 2 : ℝ) * ψ x e') e := by
      rw [Filter.eventually_all]; intro e
      have hcont_rhs : Filter.Tendsto
          (fun x ↦ bpStep k β (Function.update h a x) (fun e' ↦ (1 / 2 : ℝ) * ψ x e') e)
          (𝓝 (h a)) (𝓝 (bpStep k β h (fun e' ↦ (1 / 2 : ℝ) * z₀ e') e)) := by
        simp_rw [bpStep_def]
        have hhd : Filter.Tendsto (fun x ↦ Function.update h a x e.1.1)
            (𝓝 (h a)) (𝓝 (h e.1.1)) := by
          by_cases he : e.1.1 = a
          · rw [he]; simp only [Function.update_self]; exact tendsto_id
          · simp [he]
        refine hhd.add (tendsto_finsetSum Finset.univ fun c _ ↦ ?_)
        by_cases hc : k c e.1.1 ≠ 0
        · simp_rw [dite_eq_left hc]
          exact ((continuous_cavityF (β e.1.1 c)).continuousAt.tendsto.comp
            ((tendsto_pi_nhds.mp hψ_tend _).const_mul (1 / 2 : ℝ))).const_mul _
        · simp_rw [dite_eq_right hc]; exact tendsto_const_nhds
      exact ((hcont_rhs.sub ((tendsto_pi_nhds.mp hψ_tend e).const_mul (1 / 2 : ℝ))).eventually
        (isOpen_Ioi.mem_nhds (sub_pos.mpr (hgap e)))).mono fun x hx ↦ sub_pos.mp hx
    filter_upwards [hψ_fp, hψ_pos, hgap_nhds] with x hfp hpos hstrict
    let hx := Function.update h a x
    let hUnder : EdgeIdx k → ℝ := fun e ↦ (1 / 2 : ℝ) * ψ x e - hx e.1.1
    have hshift : ∀ e, hx e.1.1 + hUnder e = (1 / 2 : ℝ) * ψ x e := fun e ↦ by
      dsimp only [hUnder]; ring
    have hstep1 : ∀ e, bpIterReal k β hx (fun e' ↦ (hUnder e' : EReal)) 1 e =
        bpStep k β hx (fun e' ↦ (1 / 2 : ℝ) * ψ x e') e := fun e ↦ by
      rw [bpIterReal_coe_succ, show bpIterReal k β hx (fun e' ↦ (hUnder e' : EReal)) 0 =
        fun e' ↦ (1 / 2 : ℝ) * ψ x e' from funext fun e' ↦ by rw [bpIterReal_coe_zero, hshift]]
    obtain ⟨huniq, hconv⟩ := bp_unique_of_strict_subsolution k hx hβ.nonneg (hUnder := hUnder)
      (fun e ↦ by rw [hshift]; linarith [hpos e])
      (fun e ↦ by rw [hshift, hstep1]; exact (hstrict e).le)
      (fun e _ ↦ by rw [hshift, hstep1]; exact hstrict e)
    have hlim_eq : ψ x = bpLimit k β hx (fun e' ↦ (hUnder e' : EReal)) := by
      refine huniq.unique ⟨fun e ↦ by rw [hshift]; linarith [hpos e], hfp⟩ ?_
      have hsubE : ∀ e, (hx e.1.1 : EReal) + (hUnder e : EReal) ≤
          bpIter k β hx (fun e' ↦ (hUnder e' : EReal)) 1 e := fun e ↦
        (subsolution_coe_iff k β hx hUnder e).1.mpr (by rw [hshift, hstep1]; exact (hstrict e).le)
      exact ⟨fun e ↦ by
          have hle := le_bpLimit_of_subsolution k hx hβ.nonneg hsubE e
          rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at hle,
        isBPFixedPoint_bpLimit_of_subsolution k hx hβ.nonneg hsubE⟩
    exact (bpLimit_eq_of_tendsto k β hx (hconv (fun _ ↦ ⊤) fun _ ↦ le_top)).trans hlim_eq.symm

end FixedPointDifferentiability

end Papers.arxiv_2403_14307
