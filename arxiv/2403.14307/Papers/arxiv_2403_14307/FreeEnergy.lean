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

public import Papers.arxiv_2403_14307.BetheDerivative
public import Papers.arxiv_2403_14307.KRegularExistence
public import Papers.arxiv_2403_14307.ThermodynamicLimit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Finite-Volume Pressure Derivatives and Thermodynamic Limit of the Bethe Free Entropy

Formalizes **Theorem `main:pressure`** (`arXiv:2403.14307v1`, `Draft2.tex` Section 2 & Section 4.2)
and the following magnetization-derivative remark (`Draft2.tex:1410-1415`), combining the Bethe
differentiation and IFT theory from `BetheDerivative` with the $L^r$ two-point correlation and
magnetization limits from `ThermodynamicLimit`:

1. Exact non-interacting identity at $\boldsymbol{\beta} = \boldsymbol{0}$ for `graphPressure` and
   `bethePressure`.
2. Two-spin Gibbs representation `twoSpinCorr` matching `edgeCorrelationLimit`, together with exact
   finite-volume coupling and external-field derivatives of `graphPressure`.
3. Fundamental Theorem of Calculus, Jensen inequality, and dominated-convergence bridge proving
   $L^r(\mathbb{P})$ convergence of $p_{G_N}(\boldsymbol{\beta}, \boldsymbol{h})$ to the Bethe
   pressure $p(\boldsymbol{\beta}, \boldsymbol{h})$, as well as $L^r(\mathbb{P})$ convergence of
   $\partial p_{G_N}/\partial \beta_{aa'}$ and $\partial p_{G_N}/\partial h_a$.

## Main declarations
- Step 1 ($\boldsymbol{\beta} = \boldsymbol{0}$): `graphPressure_zero_beta`,
  `graphPressure_zero_beta_eq_bethePressure`.
- Step 2 (finite-volume derivatives & two-spin Gibbs): `twoSpinCorr`, `twoSpinCorr_def`,
  `twoSpinCorr_eq_div`, `twoSpinCorr_eq_edgeCorrelationLimit`,
  `hasDerivAt_graphPressure_coupling_line`, `hasDerivAt_graphPressure_betaEntry`,
  `hasDerivAt_graphPressure_field`.
- Step 4 & main results: `tendsto_eLpNorm_graphPressure_of_edgeCorr_tendsto`,
  `main_pressure_convergence`, `main_pressure_convergence_toReal`,
  `main_pressure_deriv_betaEntry_convergence`, `main_pressure_deriv_field_convergence`.

## Source correspondence (`Draft2.tex`, `arXiv:2403.14307v1`)
- Section 2 (`Draft2.tex:211-227`) & Section 4.2
  (`Draft2.tex:1246-1408`): `main_pressure_convergence`, `main_pressure_convergence_toReal`,
  `main_pressure_deriv_betaEntry_convergence`.
- Section 4.2 Remark (`Draft2.tex:1410-1415`): `hasDerivAt_graphPressure_field`,
  `main_pressure_deriv_field_convergence`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal Topology

/-! ### 1. Exact Non-Interacting Identity at `β = 0` -/

section ZeroBeta

private lemma isingPartition_zero_coupling {V : Type*} [Fintype V] (hV : V → ℝ) :
    isingPartition 1 (0 : Matrix V V ℝ) hV = ∏ v : V, (2 * Real.cosh (hV v)) := by
  classical
  rw [isingPartition_eq_tsum, tsum_fintype]
  have hwt : ∀ σ : V → Bool, isingBoltzmannWeight 1 (0 : Matrix V V ℝ) hV σ =
      ∏ v : V, Real.exp (hV v * isingSpin (σ v)) := fun σ ↦ by
    rw [isingBoltzmannWeight_def, isingHamiltonian_def]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub,
      neg_one_mul, neg_neg, Real.exp_sum]
  simp_rw [hwt]
  rw [← Fintype.prod_sum fun (v : V) (b : Bool) ↦ Real.exp (hV v * isingSpin b)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg_one, Real.cosh_eq]
  ring

/-- At $\boldsymbol{\beta} = \boldsymbol{0}$, the finite-volume pressure of any simple graph on
`VertexSet α N` equals $\log 2 + \sum_a \alpha_a \log \cosh(h_a)$. -/
theorem graphPressure_zero_beta {n N : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α) (hN : IsAdmissibleN k α N)
    (G : SimpleGraph (VertexSet α N)) (h : Fin n → ℝ) :
    graphPressure Sigma.fst G 0 h =
      Real.log 2 + ∑ a : Fin n, (α a : ℝ) * Real.log (Real.cosh (h a)) := by
  have hJ0 : graphCouplingMatrix Sigma.fst G (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    ext u v; by_cases hadj : G.Adj u v
    · simp [graphCouplingMatrix_of_adj _ _ _ hadj]
    · simp [graphCouplingMatrix_of_not_adj _ _ _ hadj]
  have hcard : Fintype.card (VertexSet α N) = N :=
    card_vertexSet hN (fun a ↦ (hf.alpha_pos a).le) hf.sum_alpha
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.1
  have hsumα : (∑ a : Fin n, (α a : ℝ)) = 1 := by exact_mod_cast hf.sum_alpha
  rw [graphPressure_def, isingPressure_def, hJ0, isingPartition_zero_coupling, hcard,
    Fintype.prod_sigma]
  have hprod : (∏ a : Fin n, ∏ _ : Fin (classCard α N a), (2 * Real.cosh (h a))) =
      ∏ a : Fin n, (2 * Real.cosh (h a)) ^ classCard α N a :=
    Finset.prod_congr rfl fun a _ ↦ by simp
  rw [hprod,
    Real.log_prod fun a _ ↦ (pow_pos (mul_pos two_pos (Real.cosh_pos (h a))) _).ne']
  have hcast : ∀ a : Fin n, (classCard α N a : ℝ) = (α a : ℝ) * N :=
    fun a ↦ hN.classCard_cast_real (hf.alpha_pos a).le
  simp_rw [Real.log_pow, hcast,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.cosh_pos _).ne']
  rw [Finset.mul_sum]
  have hterm : ∀ a : Fin n, (N : ℝ)⁻¹ * ((α a : ℝ) * (N : ℝ) *
      (Real.log 2 + Real.log (Real.cosh (h a)))) =
      (α a : ℝ) * Real.log 2 + (α a : ℝ) * Real.log (Real.cosh (h a)) := fun a ↦ by
    field_simp [hNpos.ne']
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsumα, one_mul]

/-- Exact agreement of finite-volume and Bethe pressures at $\boldsymbol{\beta} = \boldsymbol{0}$.
-/
theorem graphPressure_zero_beta_eq_bethePressure {n N : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α) (hN : IsAdmissibleN k α N)
    (G : SimpleGraph (VertexSet α N)) (h : Fin n → ℝ) (z : EdgeIdx k → ℝ) :
    graphPressure Sigma.fst G 0 h = bethePressure k α 0 h z := by
  rw [graphPressure_zero_beta hf hN G h, bethePressure_zero_beta hf h z]

end ZeroBeta

/-! ### 2. Two-Spin Gibbs Representation and Finite-Volume Pressure Derivatives -/

section FiniteVolumeDerivatives

/-- Two-spin Ising correlation $\langle \sigma_1 \sigma_2 \rangle_{aa'}$ under the two-spin
Hamiltonian $H(\sigma_1, \sigma_2) = -(z_1 \sigma_1 + z_2 \sigma_2 + \beta_{12} \sigma_1 \sigma_2)$
on `Fin 2`. -/
noncomputable def twoSpinCorr (β₁₂ z₁ z₂ : ℝ) : ℝ :=
  isingExpect 1 (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else β₁₂) ![z₁, z₂]
    (fun σ ↦ isingSpin (σ 0) * isingSpin (σ 1))

/-- Definitional unfolding of `twoSpinCorr`. -/
theorem twoSpinCorr_def (β₁₂ z₁ z₂ : ℝ) :
    twoSpinCorr β₁₂ z₁ z₂ =
      isingExpect 1 (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else β₁₂) ![z₁, z₂]
        (fun σ ↦ isingSpin (σ 0) * isingSpin (σ 1)) := by
  unfold twoSpinCorr; rfl

/-- Closed-form hyperbolic-tangent identity for `twoSpinCorr` (Eq. `one_edge`). -/
theorem twoSpinCorr_eq_div (β₁₂ z₁ z₂ : ℝ) :
    twoSpinCorr β₁₂ z₁ z₂ =
      (Real.tanh β₁₂ + Real.tanh z₁ * Real.tanh z₂) /
        (1 + Real.tanh β₁₂ * (Real.tanh z₁ * Real.tanh z₂)) := by
  classical
  have hwt : ∀ a b : Bool,
      isingBoltzmannWeight 1 (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else β₁₂) ![z₁, z₂]
        ![a, b] =
      Real.exp (β₁₂ * (isingSpin a * isingSpin b) + z₁ * isingSpin a + z₂ * isingSpin b) := by
    intro a b
    rw [isingBoltzmannWeight_def, isingHamiltonian_def]
    simp only [Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, ↓reduceIte]; congr 1; ring
  let e2 : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  have hsum4 : ∀ f : (Fin 2 → Bool) → ℝ,
      (∑' σ : Fin 2 → Bool, f σ) =
        f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := fun f ↦ by
    rw [tsum_fintype, ← Equiv.sum_comp e2, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e2, Equiv.coe_fn_mk]; ring
  rw [twoSpinCorr_def, isingExpect_eq_tsum, isingPartition_eq_tsum, hsum4, hsum4]
  simp only [hwt, Matrix.cons_val_zero, Matrix.cons_val_one, isingSpin_true, isingSpin_false,
    mul_one, mul_neg_one, neg_neg]
  have hcb : Real.cosh β₁₂ ≠ 0 := (Real.cosh_pos β₁₂).ne'
  have hc1 : Real.cosh z₁ ≠ 0 := (Real.cosh_pos z₁).ne'
  have hc2 : Real.cosh z₂ ≠ 0 := (Real.cosh_pos z₂).ne'
  have hnum :
      Real.exp (β₁₂ + z₁ + z₂) + -(Real.exp (-β₁₂ + z₁ + -z₂)) +
        -(Real.exp (-β₁₂ + -z₁ + z₂)) + Real.exp (β₁₂ + -z₁ + -z₂) =
      4 * (Real.sinh β₁₂ * Real.cosh z₁ * Real.cosh z₂ +
        Real.cosh β₁₂ * Real.sinh z₁ * Real.sinh z₂) := by
    simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_add]; ring
  have hden :
      Real.exp (β₁₂ + z₁ + z₂) + Real.exp (-β₁₂ + z₁ + -z₂) +
        Real.exp (-β₁₂ + -z₁ + z₂) + Real.exp (β₁₂ + -z₁ + -z₂) =
      4 * (Real.cosh β₁₂ * Real.cosh z₁ * Real.cosh z₂ +
        Real.sinh β₁₂ * Real.sinh z₁ * Real.sinh z₂) := by
    simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_add]; ring
  have hden_pos : 0 < Real.cosh β₁₂ * Real.cosh z₁ * Real.cosh z₂ +
      Real.sinh β₁₂ * Real.sinh z₁ * Real.sinh z₂ := by
    have hpos : 0 < Real.exp (β₁₂ + z₁ + z₂) + Real.exp (-β₁₂ + z₁ + -z₂) +
        Real.exp (-β₁₂ + -z₁ + z₂) + Real.exp (β₁₂ + -z₁ + -z₂) := by positivity
    linarith
  have hden_t : 1 + Real.tanh β₁₂ * (Real.tanh z₁ * Real.tanh z₂) ≠ 0 := by
    have ht0 := abs_tanh_lt_one β₁₂
    have ht1 := abs_tanh_lt_one z₁
    have ht2 := abs_tanh_lt_one z₂
    have h12 := mul_le_mul_of_nonneg_left ht2.le (abs_nonneg (Real.tanh z₁))
    have h12' : |Real.tanh z₁| * |Real.tanh z₂| ≤ 1 := by linarith
    have h123 := mul_le_mul_of_nonneg_left h12' (abs_nonneg (Real.tanh β₁₂))
    have hlt : |Real.tanh β₁₂ * (Real.tanh z₁ * Real.tanh z₂)| < 1 := by
      rw [abs_mul, abs_mul]; linarith
    linarith [(abs_lt.mp hlt).1]
  rw [hnum, hden, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh]
  field_simp [hcb, hc1, hc2, hden_pos.ne', hden_t]

/-- Exact match between the two-spin Gibbs expectation `twoSpinCorr` and `edgeCorrelationLimit`
(Eq. `one_edge`). -/
theorem twoSpinCorr_eq_edgeCorrelationLimit {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (z : EdgeIdx k → ℝ) (a b : Fin n)
    (hab : k a b ≠ 0) (hba : k b a ≠ 0) :
    twoSpinCorr (β a b) (z ⟨(a, b), hab⟩) (z ⟨(b, a), hba⟩) =
      edgeCorrelationLimit k β z a b hab hba := by
  rw [twoSpinCorr_eq_div, edgeCorrelationLimit_eq_div]

private lemma sum_edgeFinset_eq_sum_classEdges {n N : ℕ} {α : Fin n → ℚ}
    (G : SimpleGraph (VertexSet α N)) [Fintype G.edgeSet] (f : Sym2 (VertexSet α N) → ℝ) :
    ∑ e ∈ G.edgeFinset, f e =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        ∑ e ∈ classEdges G a b, f e := by
  classical
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  have hPsum : ∀ g : Fin n → Fin n → ℝ,
      ∑ p ∈ P, g p.1 p.2 =
        ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b), g a b := fun g ↦ by
    rw [show P = Finset.univ.biUnion fun a : Fin n ↦
        (Finset.univ.filter fun b : Fin n ↦ a ≤ b).image (a, ·) by
      ext ⟨a, b⟩; simp [P], Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
    · intro a₁ _ a₂ _ hne; refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  rw [← hPsum fun a b ↦ ∑ e ∈ classEdges G a b, f e]
  have hpart : G.edgeFinset = P.biUnion fun p ↦ classEdges G p.1 p.2 := by
    ext e; simp only [Finset.mem_biUnion, mem_classEdges, SimpleGraph.mem_edgeFinset, P,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        refine ⟨(min u.1 v.1, max u.1 v.1), min_le_max, he, ?_⟩
        rw [Sym2.map_mk]; rcases le_total u.1 v.1 with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
        · rw [min_eq_right hle, max_eq_left hle, Sym2.eq_swap]
    · rintro ⟨_, _, he, _⟩; exact he
  rw [hpart, Finset.sum_biUnion]
  intro p₁ hp₁ p₂ hp₂ hne
  refine Finset.disjoint_left.mpr fun e h1 h2 ↦ hne ?_
  have heq : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) :=
    (mem_classEdges.mp h1).2.symm.trans (mem_classEdges.mp h2).2
  have hle1 : p₁.1 ≤ p₁.2 := (Finset.mem_filter.mp hp₁).2
  have hle2 : p₂.1 ≤ p₂.2 := (Finset.mem_filter.mp hp₂).2
  rcases Sym2.eq_iff.mp heq with ⟨h11, h22⟩ | ⟨h12, h21⟩
  · exact Prod.ext h11 h22
  · have ha : p₁.1 = p₂.1 := le_antisymm (by omega) (by omega)
    have hb : p₁.2 = p₂.2 := by omega
    exact Prod.ext ha hb

private lemma hasDerivAt_graphPressure_coupling_dir {n N : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α) (hN : IsAdmissibleN k α N)
    (G : SimpleGraph (VertexSet α N)) {β Δ : Matrix (Fin n) (Fin n) ℝ}
    (hβ : ∀ a b, β a b = β b a) (hΔ : ∀ a b, Δ a b = Δ b a) (h : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ graphPressure Sigma.fst G (β + s • Δ) h)
      ((N : ℝ)⁻¹ * ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        Δ a b * ∑ e ∈ classEdges G a b, edgeTwoPointCorr Sigma.fst G (β + t • Δ) h e) t := by
  classical
  let EΔ : (VertexSet α N → Bool) → ℝ := fun σ ↦ ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ Δ u.1 v.1 * isingSpin (σ u) * isingSpin (σ v),
      fun u v ↦ by dsimp only; rw [hΔ u.1 v.1]; ring⟩ e
  have hwt_line : ∀ (s : ℝ) (σ : VertexSet α N → Bool),
      isingBoltzmannWeight 1 (graphCouplingMatrix Sigma.fst G (β + s • Δ)) (fun v ↦ h v.1) σ =
        isingBoltzmannWeight 1 (graphCouplingMatrix Sigma.fst G β) (fun v ↦ h v.1) σ *
          Real.exp (s * EΔ σ) := fun s σ ↦ by
    have hsym : ∀ a b, (β + s • Δ) a b = (β + s • Δ) b a := fun a b ↦ by
      simp [hβ a b, hΔ a b]
    rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_add,
      isingHamiltonian_graphCouplingMatrix Sigma.fst G hsym,
      isingHamiltonian_graphCouplingMatrix Sigma.fst G hβ]
    congr 1; simp only [neg_one_mul, neg_sub, sub_neg_eq_add, EΔ, Finset.mul_sum]
    rw [show ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦
        (β + s • Δ) u.1 v.1 * isingSpin (σ u) * isingSpin (σ v),
        fun u v ↦ by dsimp only; rw [hsym u.1 v.1]; ring⟩ e =
        (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ β u.1 v.1 * isingSpin (σ u) * isingSpin (σ v),
          fun u v ↦ by dsimp only; rw [hβ u.1 v.1]; ring⟩ e) +
        ∑ e ∈ G.edgeFinset, s * Sym2.lift ⟨fun u v ↦ Δ u.1 v.1 * isingSpin (σ u) * isingSpin (σ v),
          fun u v ↦ by dsimp only; rw [hΔ u.1 v.1]; ring⟩ e by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => simp only [Sym2.lift_mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    ring
  have hd_wt : ∀ σ, HasDerivAt
      (fun s : ℝ ↦ isingBoltzmannWeight 1 (graphCouplingMatrix Sigma.fst G (β + s • Δ))
        (fun v ↦ h v.1) σ)
      (isingBoltzmannWeight 1 (graphCouplingMatrix Sigma.fst G (β + t • Δ))
        (fun v ↦ h v.1) σ * EΔ σ) t := fun σ ↦ by
    rw [funext fun s ↦ hwt_line s σ]
    refine (((hasDerivAt_id' t).mul_const (EΔ σ)).exp.const_mul _).congr_deriv ?_
    rw [hwt_line t σ]; simp only [one_mul]; ring
  have hd_part : HasDerivAt
      (fun s : ℝ ↦ isingPartition 1 (graphCouplingMatrix Sigma.fst G (β + s • Δ)) (fun v ↦ h v.1))
      (∑ σ : VertexSet α N → Bool,
        isingBoltzmannWeight 1 (graphCouplingMatrix Sigma.fst G (β + t • Δ))
          (fun v ↦ h v.1) σ * EΔ σ) t := by
    have hpart_eq : (fun s : ℝ ↦
        isingPartition 1 (graphCouplingMatrix Sigma.fst G (β + s • Δ)) (fun v ↦ h v.1)) =
      fun s : ℝ ↦ ∑ σ : VertexSet α N → Bool,
        isingBoltzmannWeight 1 (graphCouplingMatrix Sigma.fst G (β + s • Δ)) (fun v ↦ h v.1) σ :=
      funext fun s ↦ by rw [isingPartition_eq_tsum, tsum_fintype]
    rw [hpart_eq]
    exact HasDerivAt.fun_sum fun σ _ ↦ hd_wt σ
  have hd_log := hd_part.log (isingPartition_pos 1 _ _).ne'
  have hcard : Fintype.card (VertexSet α N) = N :=
    card_vertexSet hN (fun a ↦ (hf.alpha_pos a).le) hf.sum_alpha
  have hd_pres : HasDerivAt (fun s : ℝ ↦ graphPressure Sigma.fst G (β + s • Δ) h)
      ((N : ℝ)⁻¹ * ((∑ σ : VertexSet α N → Bool,
        isingBoltzmannWeight 1 (graphCouplingMatrix Sigma.fst G (β + t • Δ))
          (fun v ↦ h v.1) σ * EΔ σ) /
        isingPartition 1 (graphCouplingMatrix Sigma.fst G (β + t • Δ)) (fun v ↦ h v.1))) t := by
    simp only [graphPressure_def, isingPressure_def, hcard]
    exact hd_log.const_mul (N : ℝ)⁻¹
  refine hd_pres.congr_deriv ?_
  congr 1
  have hexp_sum : ((∑ σ : VertexSet α N → Bool,
        isingBoltzmannWeight 1 (graphCouplingMatrix Sigma.fst G (β + t • Δ))
          (fun v ↦ h v.1) σ * EΔ σ) /
        isingPartition 1 (graphCouplingMatrix Sigma.fst G (β + t • Δ)) (fun v ↦ h v.1)) =
      isingExpect 1 (graphCouplingMatrix Sigma.fst G (β + t • Δ)) (fun v ↦ h v.1) EΔ := by
    rw [isingExpect_eq_tsum, tsum_fintype]
  refine hexp_sum.trans ?_
  have hexp_edge : isingExpect 1 (graphCouplingMatrix Sigma.fst G (β + t • Δ)) (fun v ↦ h v.1) EΔ =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ Δ u.1 v.1, fun u v ↦ hΔ u.1 v.1⟩ e *
        edgeTwoPointCorr Sigma.fst G (β + t • Δ) h e := by
    simp only [EΔ, isingExpect_def,
      integral_finsetSum G.edgeFinset fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk, edgeTwoPointCorr_mk, graphTwoPointCorr_def, isingExpect_def,
        mul_assoc, integral_const_mul]
  rw [hexp_edge, sum_edgeFinset_eq_sum_classEdges G]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he ↦ ?_
  congr 1; induction e using Sym2.ind with
  | _ u v =>
    have hcls : s(u.1, v.1) = s(a, b) := (mem_classEdges.mp he).2
    rcases Sym2.eq_iff.mp hcls with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2, hΔ b a]

/-- Directional derivative of `graphPressure` along the coupling ray
$s \mapsto s \boldsymbol{\beta}$ (Step 2 of Theorem `main:pressure`). -/
theorem hasDerivAt_graphPressure_coupling_line {n N : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α) (hN : IsAdmissibleN k α N)
    (G : SimpleGraph (VertexSet α N)) {β : Matrix (Fin n) (Fin n) ℝ}
    (hβ : ∀ a b, β a b = β b a) (h : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ graphPressure Sigma.fst G (s • β) h)
      ((N : ℝ)⁻¹ * ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        β a b * ∑ e ∈ classEdges G a b, edgeTwoPointCorr Sigma.fst G (t • β) h e) t := by
  simpa only [zero_add] using
    hasDerivAt_graphPressure_coupling_dir hf hN G (β := 0) (fun _ _ ↦ rfl) hβ h t

/-- Partial derivative of `graphPressure` with respect to a single symmetric coupling entry
$\beta_{aa'}$ (`Draft2.tex:1254`). -/
theorem hasDerivAt_graphPressure_betaEntry {n N : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α) (hN : IsAdmissibleN k α N)
    (G : SimpleGraph (VertexSet α N)) {β : Matrix (Fin n) (Fin n) ℝ}
    (hβ : ∀ a b, β a b = β b a) (h : Fin n → ℝ) (a a' : Fin n) :
    HasDerivAt (fun s : ℝ ↦ graphPressure Sigma.fst G (β + s • symmIndicator a a') h)
      ((N : ℝ)⁻¹ * ∑ e ∈ classEdges G a a', edgeTwoPointCorr Sigma.fst G β h e) (0 : ℝ) := by
  have hd := hasDerivAt_graphPressure_coupling_dir hf hN G hβ (symmIndicator_symm a a') h 0
  simp only [zero_smul, add_zero] at hd
  refine hd.congr_deriv ?_; congr 1
  let p := min a a'; let q := max a a'
  have hpq : p ≤ q := min_le_max
  have hs_pq : s(p, q) = s(a, a') := by
    rcases le_total a a' with hle | hle
    · simp [p, q, min_eq_left hle, max_eq_right hle]
    · simp [p, q, min_eq_right hle, max_eq_left hle, Sym2.eq_swap]
  have huniq : ∀ c d : Fin n, c ≤ d → (s(c, d) = s(a, a') ↔ c = p ∧ d = q) := fun c d hcd ↦ by
    rw [← hs_pq, Sym2.eq_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact ⟨le_antisymm hcd hpq, le_antisymm hpq hcd⟩
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · rw [symmIndicator_def, ite_eq_left hs_pq, one_mul]
      have hce : classEdges G p q = classEdges G a a' := by
        ext e; simp only [mem_classEdges, hs_pq]
      rw [hce]
    · intro d hd hne
      rw [symmIndicator_def,
        ite_eq_right fun heq ↦ hne ((huniq p d (Finset.mem_filter.mp hd).2).mp heq).2, zero_mul]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩) hnot
  · intro c _ hne
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [symmIndicator_def,
      ite_eq_right fun heq ↦ hne ((huniq c d (Finset.mem_filter.mp hd).2).mp heq).1, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ p) hnot

/-- Partial derivative of `graphPressure` with respect to external field $h_a$
(`Draft2.tex:1410-1415`). -/
theorem hasDerivAt_graphPressure_field {n N : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α) (hN : IsAdmissibleN k α N)
    (G : SimpleGraph (VertexSet α N)) (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (a : Fin n) :
    HasDerivAt (fun x : ℝ ↦ graphPressure Sigma.fst G β (Function.update h a x))
      ((N : ℝ)⁻¹ * ∑ i : Fin (classCard α N a), graphMagnetization Sigma.fst G β h ⟨a, i⟩)
      (h a) := by
  let J := graphCouplingMatrix Sigma.fst G β
  let h₀ : VertexSet α N → ℝ := fun v ↦ h v.1
  let v : VertexSet α N → ℝ := fun u ↦ if u.1 = a then 1 else 0
  have hd0 : HasDerivAt (fun t : ℝ ↦ isingPressure 1 J (h₀ + t • v))
      (1 * ∑ u : VertexSet α N, v u * isingExpect 1 J h₀ (isingSpinProd {u})) (0 : ℝ) := by
    have hdiff := ((contDiff_isingPressure_line 1 J h₀ v).differentiable (by simp) 0).hasDerivAt
    rwa [deriv_isingPressure_line_zero] at hdiff
  have hd0' : HasDerivAt (fun t : ℝ ↦ isingPressure 1 J (h₀ + t • v))
      (1 * ∑ u : VertexSet α N, v u * isingExpect 1 J h₀ (isingSpinProd {u})) (h a - h a) := by
    simpa only [sub_self] using hd0
  have hsub : HasDerivAt (fun x : ℝ ↦ x - h a) 1 (h a) :=
    (hasDerivAt_id' (h a)).sub_const (h a)
  have hcomp : HasDerivAt (fun x : ℝ ↦ isingPressure 1 J (h₀ + (x - h a) • v))
      (1 * ∑ u : VertexSet α N, v u * isingExpect 1 J h₀ (isingSpinProd {u})) (h a) := by
    let fLine : ℝ → ℝ := fun t ↦ isingPressure 1 J (h₀ + t • v)
    let gSub : ℝ → ℝ := fun x ↦ x - h a
    have hf0 : HasDerivAt fLine
        (1 * ∑ u : VertexSet α N, v u * isingExpect 1 J h₀ (isingSpinProd {u})) (gSub (h a)) := hd0'
    have hg0 : HasDerivAt gSub 1 (h a) := hsub
    simpa only [fLine, gSub, Function.comp_def, mul_one] using HasDerivAt.comp (h a) hf0 hg0
  have hfun : (fun x : ℝ ↦ isingPressure 1 J (h₀ + (x - h a) • v)) =
      fun x : ℝ ↦ isingPressure 1 J (fun u ↦ Function.update h a x u.1) := funext fun x ↦ by
    congr 1; ext u; dsimp only [h₀, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : u.1 = a
    · subst hu; simp
    · simp [hu]
  rw [hfun] at hcomp
  have hcard : Fintype.card (VertexSet α N) = N :=
    card_vertexSet hN (fun c ↦ (hf.alpha_pos c).le) hf.sum_alpha
  have hd_pres : HasDerivAt (fun x : ℝ ↦ graphPressure Sigma.fst G β (Function.update h a x))
      ((N : ℝ)⁻¹ * (1 * ∑ u : VertexSet α N, v u * isingExpect 1 J h₀ (isingSpinProd {u})))
      (h a) := by
    simp only [graphPressure_def, hcard]
    exact hcomp.const_mul (N : ℝ)⁻¹
  refine hd_pres.congr_deriv ?_; congr 1; rw [one_mul, Fintype.sum_sigma]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v, graphMagnetization_def, J, h₀]
  · intro c _ hne; exact Finset.sum_eq_zero fun i _ ↦ by simp [v, hne]
  · intro hnot; exact absurd (Finset.mem_univ a) hnot

end FiniteVolumeDerivatives

/-! ### 3. Fundamental Theorem of Calculus and Dominated Convergence Bridge -/

section PressureConvergenceBridge

private lemma continuousAt_edgeCorrelationLimit_scale
    {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a)))
    {t : ℝ} (ht : 0 < t) (a b : Fin n) (hab : k a b ≠ 0) (hba : k b a ≠ 0) :
    ContinuousAt (fun s : ℝ ↦
      edgeCorrelationLimit k (s • β) (bpPosFixedPoint k (s • β) h) a b hab hba) t := by
  have heq : (fun s : ℝ ↦
      edgeCorrelationLimit k (s • β) (bpPosFixedPoint k (s • β) h) a b hab hba) =
    fun s : ℝ ↦
      (Real.tanh (s * β a b) +
        Real.tanh (bpPosFixedPoint k (s • β) h ⟨(a, b), hab⟩) *
          Real.tanh (bpPosFixedPoint k (s • β) h ⟨(b, a), hba⟩)) /
      (1 + Real.tanh (s * β a b) *
        (Real.tanh (bpPosFixedPoint k (s • β) h ⟨(a, b), hab⟩) *
          Real.tanh (bpPosFixedPoint k (s • β) h ⟨(b, a), hba⟩))) :=
    funext fun s ↦ by rw [edgeCorrelationLimit_eq_div]; rfl
  rw [heq]
  have hzc : ContinuousAt (fun s : ℝ ↦ bpPosFixedPoint k (s • β) h) t :=
    (differentiableAt_bpPosFixedPoint_scale hf hβ hh ht).continuousAt
  have ht0 : ContinuousAt (fun s : ℝ ↦ Real.tanh (s * β a b)) t :=
    Real.continuous_tanh.continuousAt.comp (continuousAt_id.mul continuousAt_const)
  have ht1 : ContinuousAt (fun s : ℝ ↦
      Real.tanh (bpPosFixedPoint k (s • β) h ⟨(a, b), hab⟩)) t :=
    Real.continuous_tanh.continuousAt.comp ((continuous_apply _).continuousAt.comp hzc)
  have ht2 : ContinuousAt (fun s : ℝ ↦
      Real.tanh (bpPosFixedPoint k (s • β) h ⟨(b, a), hba⟩)) t :=
    Real.continuous_tanh.continuousAt.comp ((continuous_apply _).continuousAt.comp hzc)
  have hden : 1 + Real.tanh (t * β a b) *
      (Real.tanh (bpPosFixedPoint k (t • β) h ⟨(a, b), hab⟩) *
        Real.tanh (bpPosFixedPoint k (t • β) h ⟨(b, a), hba⟩)) ≠ 0 := by
    have h_abs0 := abs_tanh_lt_one (t * β a b)
    have h_abs12 := abs_lt.mpr (tanh_mul_tanh_mem_Ioo
      (bpPosFixedPoint k (t • β) h ⟨(a, b), hab⟩)
      (bpPosFixedPoint k (t • β) h ⟨(b, a), hba⟩))
    have hprod : |Real.tanh (t * β a b) *
        (Real.tanh (bpPosFixedPoint k (t • β) h ⟨(a, b), hab⟩) *
          Real.tanh (bpPosFixedPoint k (t • β) h ⟨(b, a), hba⟩))| < 1 := by
      rw [abs_mul]
      calc |Real.tanh (t * β a b)| * |Real.tanh _ * Real.tanh _|
          ≤ |Real.tanh (t * β a b)| * 1 := mul_le_mul_of_nonneg_left h_abs12.le (abs_nonneg _)
        _ < 1 := by linarith
    linarith [(abs_lt.mp hprod).1]
  exact (ht0.add (ht1.mul ht2)).div (continuousAt_const.add (ht0.mul (ht1.mul ht2))) hden

/-- **Step 4 of Theorem `main:pressure` (`Draft2.tex:1397-1407`)**: if for every $t \in (0, 1)$ and
every class edge $e = (a, b) \in \mathcal{E}$ with $a \le b$, the normalized edge-sum two-point
correlation at coupling $t\boldsymbol{\beta}$ converges in $L^r(\mathbb{P})$ to its Bethe limit,
then the random pressure $p_{G_N}(\boldsymbol{\beta}, \boldsymbol{h})$ converges in
$L^r(\mathbb{P})$ to the Bethe pressure $p(\boldsymbol{\beta}, \boldsymbol{h})$. -/
theorem tendsto_eLpNorm_graphPressure_of_edgeCorr_tendsto
    {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ} {r : ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : (∀ a : Fin n, 0 < h a) ∨
      ((∀ a : Fin n, 0 ≤ h a) ∧ (∃ a₀ : Fin n, 0 < h a₀) ∧ (∀ a : Fin n, 2 ≤ classDeg k a)))
    (hr : 1 ≤ r)
    (hedge : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ e : EdgeIdx k, e.1.1 ≤ e.1.2 →
      Filter.Tendsto (fun N ↦ eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G e.1.1 e.1.2,
              edgeTwoPointCorr Sigma.fst G (t • β) h edge) -
            ((α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) /
                (if e.1.1 = e.1.2 then (2 : ℝ) else 1)) *
              edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h) e.1.1 e.1.2
                e.2 ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2))
          (ENNReal.ofReal r) (randomKRegularMeasure k α N))
        (admissibleFilter k α) (nhds 0)) :
    Filter.Tendsto (fun N ↦ eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
        graphPressure Sigma.fst G β h - bethePressure k α β h (bpPosFixedPoint k β h))
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
  classical
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let E_le : Finset (EdgeIdx k) := Finset.univ.filter fun e : EdgeIdx k ↦ e.1.1 ≤ e.1.2
  let coeff : EdgeIdx k → ℝ := fun e ↦
    (α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) / (if e.1.1 = e.1.2 then (2 : ℝ) else 1)
  let B : ℝ := ∑ e ∈ E_le, β e.1.1 e.1.2 * (2 * coeff e)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun e _ ↦
    mul_nonneg (hβ.nonneg _ _) (mul_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (by exact_mod_cast (hf.alpha_pos _).le) (Nat.cast_nonneg _))
      (by split_ifs <;> norm_num)))
  let gDeriv : ∀ (N : ℕ), SimpleGraph (VertexSet α N) → ℝ → ℝ := fun N G t ↦
    ∑ e ∈ E_le, β e.1.1 e.1.2 *
      ((N : ℝ)⁻¹ * ∑ edge ∈ classEdges G e.1.1 e.1.2,
        edgeTwoPointCorr Sigma.fst G (t • β) h edge)
  let bDeriv : ℝ → ℝ := fun t ↦
    ∑ e ∈ E_le, β e.1.1 e.1.2 *
      (coeff e * edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h) e.1.1 e.1.2
        e.2 ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2))
  let diffDeriv : ∀ (N : ℕ), SimpleGraph (VertexSet α N) → ℝ → ℝ := fun N G t ↦
    gDeriv N G t - bDeriv t
  let rowSet : Fin n → Finset (Fin n) := fun a ↦
    Finset.univ.filter fun b : Fin n ↦ a ≤ b ∧ k a b ≠ 0
  have hrow_ne : ∀ (a : Fin n) (b : rowSet a), k a b.1 ≠ 0 := fun a b ↦ by
    have h := b.2; simp only [rowSet, Finset.mem_filter] at h; exact h.2.2
  let rowImg : Fin n → Finset (EdgeIdx k) := fun a ↦
    (rowSet a).attach.image fun b ↦ (⟨(a, b.1), hrow_ne a b⟩ : EdgeIdx k)
  have hE_eq : E_le = (Finset.univ : Finset (Fin n)).biUnion rowImg := by
    ext ⟨⟨a, b⟩, hab⟩
    simp only [E_le, rowImg, rowSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨fun hle ↦ ⟨a, ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hle, hab⟩⟩, rfl, rfl⟩,
      fun ⟨_, ⟨_, hb⟩, h1, h2⟩ ↦ by
        subst h1; subst h2; simp only [Finset.mem_filter] at hb; exact hb.2.1⟩
  have hE_disj : ∀ a₁ ∈ (Finset.univ : Finset (Fin n)), ∀ a₂ ∈ (Finset.univ : Finset (Fin n)),
      a₁ ≠ a₂ → Disjoint (rowImg a₁) (rowImg a₂) := by
    intro a₁ _ a₂ _ hne; refine Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj (Subtype.mk.inj heq)).1.symm
  have hgDeriv_eq : ∀ {N : ℕ} {G : SimpleGraph (VertexSet α N)}, IsKRegularGraph k α N G →
      ∀ t : ℝ, gDeriv N G t =
        (N : ℝ)⁻¹ * ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
          β a b * ∑ edge ∈ classEdges G a b, edgeTwoPointCorr Sigma.fst G (t • β) h edge := by
    intro N G hG t
    dsimp only [gDeriv]
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum (Finset.univ.filter _)]
    have hsplit : (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        (N : ℝ)⁻¹ * (β a b * ∑ edge ∈ classEdges G a b,
          edgeTwoPointCorr Sigma.fst G (t • β) h edge)) =
      ∑ a : Fin n, ∑ b ∈ rowSet a,
        (N : ℝ)⁻¹ * (β a b * ∑ edge ∈ classEdges G a b,
          edgeTwoPointCorr Sigma.fst G (t • β) h edge) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hrow_eq : rowSet a =
          (Finset.univ.filter fun b : Fin n ↦ a ≤ b).filter (fun b ↦ k a b ≠ 0) := by
        ext b; simp [rowSet]
      symm
      rw [hrow_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : k a b ≠ 0
      · simp [hab]
      · push Not at hab
        have hce0 : classEdges G a b = ∅ := by
          rw [← Finset.card_eq_zero, card_classEdges hG a b, hab, mul_zero, Nat.zero_div]
        simp [hab, hce0]
    rw [hsplit, hE_eq, Finset.sum_biUnion hE_disj]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_image (fun b₁ _ b₂ _ heq ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj heq)).2)]
    conv_rhs => rw [← Finset.sum_attach (s := rowSet a)]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hbDeriv_eq : ∀ t : ℝ, bDeriv t =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        β a b * ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
          (if hab : k a b ≠ 0 then
            edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h) a b hab
              ((hf.k_ne_zero_iff a b).mp hab) else 0) := fun t ↦ by
    dsimp only [bDeriv, coeff]
    have hsplit : (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a ≤ b),
        β a b * ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
          (if hab : k a b ≠ 0 then
            edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h) a b hab
              ((hf.k_ne_zero_iff a b).mp hab) else 0)) =
      ∑ a : Fin n, ∑ b ∈ rowSet a,
        β a b * ((α a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
          (if hab : k a b ≠ 0 then
            edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h) a b hab
              ((hf.k_ne_zero_iff a b).mp hab) else 0) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hrow_eq : rowSet a =
          (Finset.univ.filter fun b : Fin n ↦ a ≤ b).filter (fun b ↦ k a b ≠ 0) := by
        ext b; simp [rowSet]
      symm
      rw [hrow_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : k a b ≠ 0 <;> simp [hab]
    rw [hsplit, hE_eq, Finset.sum_biUnion hE_disj]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_image (fun b₁ _ b₂ _ heq ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj heq)).2)]
    conv_rhs => rw [← Finset.sum_attach (s := rowSet a)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [dite_eq_left (hrow_ne a b), mul_assoc]
  have hdiff_bound : ∀ {N : ℕ}, IsAdmissibleN k α N → ∀ {G : SimpleGraph (VertexSet α N)},
      IsKRegularGraph k α N G → ∀ t : ℝ, |diffDeriv N G t| ≤ B := by
    intro N hN G hG t
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.1
    dsimp only [diffDeriv, gDeriv, bDeriv, B]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hβ.nonneg _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (hβ.nonneg _ _)
    have h1 : |(N : ℝ)⁻¹ * ∑ edge ∈ classEdges G e.1.1 e.1.2,
        edgeTwoPointCorr Sigma.fst G (t • β) h edge| ≤ coeff e := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
      calc (N : ℝ)⁻¹ * |∑ edge ∈ classEdges G e.1.1 e.1.2,
              edgeTwoPointCorr Sigma.fst G (t • β) h edge|
          ≤ (N : ℝ)⁻¹ * ∑ edge ∈ classEdges G e.1.1 e.1.2,
              |edgeTwoPointCorr Sigma.fst G (t • β) h edge| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _ ∈ classEdges G e.1.1 e.1.2, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun edge _ ↦ ?_)
              (inv_nonneg.mpr hNpos.le)
            induction edge using Sym2.ind with
            | _ u v => exact abs_graphTwoPointCorr_le_one Sigma.fst G (t • β) h u v
        _ = coeff e := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_classEdges_cast_real hG,
              hN.classCard_cast_real (hf.alpha_pos e.1.1).le]
            dsimp only [coeff]; field_simp [hNpos.ne']
    have h2 : |coeff e * edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h)
        e.1.1 e.1.2 e.2 ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2)| ≤ coeff e := by
      have hc_nn : 0 ≤ coeff e := div_nonneg
        (mul_nonneg (by exact_mod_cast (hf.alpha_pos _).le) (Nat.cast_nonneg _))
        (by split_ifs <;> norm_num)
      rw [abs_mul, abs_of_nonneg hc_nn]
      exact mul_le_of_le_one_right hc_nn
        (by rw [edgeCorrelationLimit_def]; exact (abs_tanh_lt_one _).le)
    calc |(N : ℝ)⁻¹ * (∑ edge ∈ classEdges G e.1.1 e.1.2,
            edgeTwoPointCorr Sigma.fst G (t • β) h edge) -
          coeff e * edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h)
            e.1.1 e.1.2 e.2 ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2)|
        ≤ |(N : ℝ)⁻¹ * ∑ edge ∈ classEdges G e.1.1 e.1.2,
            edgeTwoPointCorr Sigma.fst G (t • β) h edge| +
          |coeff e * edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h)
            e.1.1 e.1.2 e.2 ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2)| := abs_sub _ _
      _ ≤ coeff e + coeff e := add_le_add h1 h2
      _ = 2 * coeff e := by ring
  have hgDeriv_cont : ∀ (N : ℕ) (G : SimpleGraph (VertexSet α N)), Continuous (gDeriv N G) := by
    intro N G
    have hwt_cont : ∀ σ : VertexSet α N → Bool, Continuous (fun t : ℝ ↦
        isingBoltzmannWeight 1 (graphCouplingMatrix Sigma.fst G (t • β)) (fun v ↦ h v.1) σ) :=
      fun σ ↦ by
        simp_rw [isingBoltzmannWeight_def, isingHamiltonian_def]
        refine Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul
          (continuous_finsetSum _ fun u _ ↦ continuous_finsetSum _ fun v _ ↦ ?_)).sub
          continuous_const))
        by_cases hadj : G.Adj u v
        · simp_rw [graphCouplingMatrix_of_adj Sigma.fst G _ hadj, Matrix.smul_apply, smul_eq_mul]
          exact ((continuous_id.mul continuous_const).mul continuous_const).mul continuous_const
        · simp_rw [graphCouplingMatrix_of_not_adj Sigma.fst G _ hadj, zero_mul]
          exact continuous_const
    have hcorr_cont : ∀ u v : VertexSet α N,
        Continuous (fun t : ℝ ↦ graphTwoPointCorr Sigma.fst G (t • β) h u v) := fun u v ↦ by
      simp_rw [graphTwoPointCorr_def, isingExpect_eq_sum]
      refine (continuous_finsetSum _ fun σ _ ↦ (hwt_cont σ).mul continuous_const).div
        (continuous_finsetSum _ fun σ _ ↦ hwt_cont σ) fun t ↦ (isingPartition_pos 1 _ _).ne'
    refine continuous_finsetSum _ fun e _ ↦ continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun edge _ ↦ ?_))
    induction edge using Sym2.ind with
    | _ u v => exact hcorr_cont u v
  have hbDeriv_cont : ContinuousOn bDeriv (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_finsetSum E_le fun e _ _ ht ↦
      (continuousAt_const.mul (continuousAt_const.mul
        (continuousAt_edgeCorrelationLimit_scale hf hβ hh ht.1 e.1.1 e.1.2 e.2
          ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2)))).continuousWithinAt
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμI_prob : IsProbabilityMeasure μI := ⟨by simp [μI]⟩
  have hIoo_ae : ∀ᵐ t ∂μI, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have h1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [h1] with t ht1 htIoc
    exact ⟨htIoc.1, lt_of_le_of_ne htIoc.2 ht1⟩
  have hdiff_int : ∀ {N : ℕ}, IsAdmissibleN k α N → ∀ {G : SimpleGraph (VertexSet α N)},
      IsKRegularGraph k α N G → Integrable (diffDeriv N G) μI := fun {N} hN {G} hG ↦ by
    have hcont_on : ContinuousOn (diffDeriv N G) (Set.Ioo (0 : ℝ) 1) :=
      (hgDeriv_cont N G).continuousOn.sub hbDeriv_cont
    have hmeas : AEStronglyMeasurable (diffDeriv N G) μI := by
      have hm1 : AEStronglyMeasurable (diffDeriv N G) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        hcont_on.aestronglyMeasurable measurableSet_Ioo
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hm1
    exact Integrable.of_bound hmeas B (Filter.Eventually.of_forall fun t ↦ hdiff_bound hN hG t)
  let I : ℕ → ℝ → ℝ := fun N t ↦
    ((kRegularGraphs k α N).card : ℝ)⁻¹ *
      ∑ G ∈ kRegularGraphs k α N, |diffDeriv N G t| ^ r
  have hI_eq_eLp : ∀ N t, I N t =
      ((eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦ diffDeriv N G t)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal) ^ r := fun N t ↦ by
    rw [randomKRegularMeasure_def, eLpNorm_uniformFinsetMeasure_eq _ _ hr]
    have hnn : 0 ≤ ((kRegularGraphs k α N).card : ℝ)⁻¹ *
        ∑ G ∈ kRegularGraphs k α N, |diffDeriv N G t| ^ r :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hrpos.ne', Real.rpow_one]
  have hjensen : ∀ {N : ℕ}, IsAdmissibleN k α N →
      ((kRegularGraphs k α N).card : ℝ)⁻¹ *
        ∑ G ∈ kRegularGraphs k α N,
          |graphPressure Sigma.fst G β h - bethePressure k α β h (bpPosFixedPoint k β h)| ^ r ≤
      ∫ t, I N t ∂μI := fun {N} hN ↦ by
    have hG_int_r : ∀ G ∈ kRegularGraphs k α N, Integrable (fun t ↦ |diffDeriv N G t| ^ r) μI :=
      fun G hG ↦ by
        have hm : AEStronglyMeasurable (fun t ↦ |diffDeriv N G t| ^ r) μI :=
          (Real.continuous_rpow_const hrpos.le).comp_aestronglyMeasurable
            (hdiff_int hN (mem_kRegularGraphs.mp hG)).aestronglyMeasurable.norm
        refine Integrable.of_bound hm (B ^ r) (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _)
          (hdiff_bound hN (mem_kRegularGraphs.mp hG) t) hrpos.le
    have hpt : ∀ G ∈ kRegularGraphs k α N,
        |graphPressure Sigma.fst G β h - bethePressure k α β h (bpPosFixedPoint k β h)| ^ r ≤
          ∫ t, |diffDeriv N G t| ^ r ∂μI := fun G hG ↦ by
      have hGreg := mem_kRegularGraphs.mp hG
      have hftc : ∫ t in (0 : ℝ)..1, diffDeriv N G t =
          (graphPressure Sigma.fst G ((1 : ℝ) • β) h -
            bethePressure k α ((1 : ℝ) • β) h (bpPosFixedPoint k ((1 : ℝ) • β) h)) -
          (graphPressure Sigma.fst G ((0 : ℝ) • β) h -
            bethePressure k α ((0 : ℝ) • β) h (bpPosFixedPoint k ((0 : ℝ) • β) h)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
          ((ContinuousOn.sub
            (fun t _ ↦ (hasDerivAt_graphPressure_coupling_line hf hN G hβ.symm h t).continuousAt
              |>.continuousWithinAt)
            (continuousOn_bethePressure_scale hf hβ hh)))
          (fun t ht ↦ by
            have hd1 := hasDerivAt_graphPressure_coupling_line hf hN G hβ.symm h t
            have hd2 := hasDerivAt_bethePressure_scale hf hβ hh ht.1
            rw [← hgDeriv_eq hGreg t] at hd1
            rw [← hbDeriv_eq t] at hd2
            exact hd1.sub hd2)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hdiff_int hN hGreg))
      simp only [one_smul, zero_smul,
        graphPressure_zero_beta_eq_bethePressure hf hN G h (bpPosFixedPoint k 0 h),
        sub_self, sub_zero] at hftc
      rw [intervalIntegral.integral_of_le zero_le_one] at hftc
      have habs : |graphPressure Sigma.fst G β h -
            bethePressure k α β h (bpPosFixedPoint k β h)| ≤
          ∫ t, |diffDeriv N G t| ∂μI := by
        have hμeq : ∫ t in Set.Ioc (0 : ℝ) 1, diffDeriv N G t = ∫ t, diffDeriv N G t ∂μI := rfl
        rw [← hftc, hμeq]; exact abs_integral_le_integral_abs
      have hj := (convexOn_rpow hr).map_integral_le
        (Real.continuous_rpow_const hrpos.le).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hdiff_int hN hGreg).abs (hG_int_r G hG)
      exact (Real.rpow_le_rpow (abs_nonneg _) habs hrpos.le).trans hj
    calc ((kRegularGraphs k α N).card : ℝ)⁻¹ *
            ∑ G ∈ kRegularGraphs k α N,
              |graphPressure Sigma.fst G β h - bethePressure k α β h (bpPosFixedPoint k β h)| ^ r
        ≤ ((kRegularGraphs k α N).card : ℝ)⁻¹ *
            ∑ G ∈ kRegularGraphs k α N, ∫ t, |diffDeriv N G t| ^ r ∂μI :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ∫ t, I N t ∂μI := by
          rw [← integral_finsetSum _ hG_int_r, ← integral_const_mul]
  have hI_tend_zero : Filter.Tendsto (fun N ↦ ∫ t, I N t ∂μI) (admissibleFilter k α) (nhds 0) := by
    have _ : (admissibleFilter k α).IsCountablyGenerated := by
      rw [admissibleFilter_def]; infer_instance
    have hmeas_I : ∀ᶠ N in admissibleFilter k α, AEStronglyMeasurable (I N) μI := by
      filter_upwards [eventually_admissibleFilter k α] with N hN
      refine AEStronglyMeasurable.const_mul
        (Finset.aestronglyMeasurable_fun_sum _ fun G hG ↦ ?_) _
      exact (Real.continuous_rpow_const hrpos.le).comp_aestronglyMeasurable
        (hdiff_int hN (mem_kRegularGraphs.mp hG)).aestronglyMeasurable.norm
    have hbound_I : ∀ᶠ N in admissibleFilter k α, ∀ᵐ t ∂μI, ‖I N t‖ ≤ B ^ r := by
      filter_upwards [eventually_admissibleFilter k α, eventually_nonempty_kRegularGraphs hf] with
        N hN hne
      refine Filter.Eventually.of_forall fun t ↦ ?_
      have hInn : 0 ≤ I N t := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      rw [Real.norm_of_nonneg hInn]
      have hcard_pos : (0 : ℝ) < (kRegularGraphs k α N).card := Nat.cast_pos.mpr hne.card_pos
      calc I N t ≤ ((kRegularGraphs k α N).card : ℝ)⁻¹ *
              ∑ _ ∈ kRegularGraphs k α N, B ^ r :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun G hG ↦
              Real.rpow_le_rpow (abs_nonneg _) (hdiff_bound hN (mem_kRegularGraphs.mp hG) t)
                hrpos.le) (inv_nonneg.mpr hcard_pos.le)
        _ = B ^ r := by
            rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
    have hpt_I : ∀ᵐ t ∂μI, Filter.Tendsto (fun N ↦ I N t) (admissibleFilter k α) (nhds 0) := by
      filter_upwards [hIoo_ae] with t ht
      simp_rw [hI_eq_eLp]
      suffices htoReal : Filter.Tendsto (fun N ↦
          (eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦ diffDeriv N G t)
            (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
          (admissibleFilter k α) (nhds 0) by
        simpa only [Function.comp_def, Real.zero_rpow hrpos.ne'] using
          ((Real.continuous_rpow_const hrpos.le).continuousAt.tendsto.comp htoReal)
      have heLp_tend : Filter.Tendsto (fun N ↦
          eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦ diffDeriv N G t)
            (ENNReal.ofReal r) (randomKRegularMeasure k α N))
          (admissibleFilter k α) (nhds 0) := by
        have hle_sum : ∀ N : ℕ,
            eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦ diffDeriv N G t)
              (ENNReal.ofReal r) (randomKRegularMeasure k α N) ≤
            ∑ e ∈ E_le, ENNReal.ofReal (β e.1.1 e.1.2) *
              eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
                (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G e.1.1 e.1.2,
                  edgeTwoPointCorr Sigma.fst G (t • β) h edge) -
                coeff e * edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h)
                  e.1.1 e.1.2 e.2 ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2))
                (ENNReal.ofReal r) (randomKRegularMeasure k α N) := fun N ↦ by
          have hrew : (fun G : SimpleGraph (VertexSet α N) ↦ diffDeriv N G t) =
              ∑ e ∈ E_le, β e.1.1 e.1.2 • fun G : SimpleGraph (VertexSet α N) ↦
                ((N : ℝ)⁻¹ * (∑ edge ∈ classEdges G e.1.1 e.1.2,
                  edgeTwoPointCorr Sigma.fst G (t • β) h edge) -
                coeff e * edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h)
                  e.1.1 e.1.2 e.2 ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2)) := by
            ext G; simp only [diffDeriv, gDeriv, bDeriv, ← Finset.sum_sub_distrib,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
          rw [hrew, randomKRegularMeasure_def]
          refine (eLpNorm_sum_le
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr)).trans
            (Finset.sum_le_sum fun e _ ↦ ?_)
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (hβ.nonneg _ _), ← randomKRegularMeasure_def]
        have hsum_tend : Filter.Tendsto (fun N ↦ ∑ e ∈ E_le, ENNReal.ofReal (β e.1.1 e.1.2) *
              eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
                (N : ℝ)⁻¹ * (∑ edge ∈ classEdges G e.1.1 e.1.2,
                  edgeTwoPointCorr Sigma.fst G (t • β) h edge) -
                coeff e * edgeCorrelationLimit k (t • β) (bpPosFixedPoint k (t • β) h)
                  e.1.1 e.1.2 e.2 ((hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2))
                (ENNReal.ofReal r) (randomKRegularMeasure k α N))
            (admissibleFilter k α) (nhds 0) := by
          have h0 : (0 : ℝ≥0∞) = ∑ _ ∈ E_le, (0 : ℝ≥0∞) := by simp
          rw [h0]
          refine tendsto_finsetSum E_le fun e he ↦ ?_
          simpa using (ENNReal.Tendsto.const_mul (hedge t ht e (Finset.mem_filter.mp he).2)
            (Or.inr ENNReal.ofReal_ne_top))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
          (fun _ ↦ zero_le) hle_sum
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp_tend
    have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ B ^ r) hmeas_I hbound_I (integrable_const _) hpt_I
    simpa only [integral_zero] using hdom
  have hpow_tend : Filter.Tendsto (fun N ↦
      ((kRegularGraphs k α N).card : ℝ)⁻¹ * ∑ G ∈ kRegularGraphs k α N,
        |graphPressure Sigma.fst G β h - bethePressure k α β h (bpPosFixedPoint k β h)| ^ r)
      (admissibleFilter k α) (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      (eventually_admissibleFilter k α |>.mono fun _ hN ↦ hjensen hN)
      hI_tend_zero
  have htoReal_tend : Filter.Tendsto (fun N ↦
      (eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
          graphPressure Sigma.fst G β h - bethePressure k α β h (bpPosFixedPoint k β h))
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
      (admissibleFilter k α) (nhds 0) := by
    simp_rw [randomKRegularMeasure_def, eLpNorm_uniformFinsetMeasure_eq _ _ hr]
    simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hrpos).ne'] using
      ((Real.continuous_rpow_const (one_div_nonneg.mpr hrpos.le)).continuousAt.tendsto.comp
        hpow_tend)
  have hofReal := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htoReal_tend)
  simp_rw [randomKRegularMeasure_def] at hofReal ⊢
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using hofReal.congr fun N ↦
    ENNReal.ofReal_toReal (eLpNorm_uniformFinsetMeasure_ne_top _ _ hr)

end PressureConvergenceBridge

/-! ### 4. Theorem `main:pressure` and Pressure Derivative Convergence -/

section MainPressureTheorems

private lemma isFerromagneticCoupling_smul {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : IsFerromagneticCoupling k β) {t : ℝ} (ht : 0 < t) :
    IsFerromagneticCoupling k (t • β) :=
  ⟨fun a b ↦ by simp [hβ.symm a b],
   fun a b hab ↦ mul_pos ht (hβ.pos_of_ne_zero hab),
   fun a b ↦ mul_nonneg ht.le (hβ.nonneg a b)⟩

/-- **Theorem `main:pressure`** (`Draft2.tex:211-227`, Eqs. `eq_free_en_convergence` and
`free_energy`): under the positive-field hypotheses (`IsPositiveFieldRegime`), the random pressure
per vertex $p_{G_N}(\boldsymbol{\beta}, \boldsymbol{h}) = N^{-1} \log Z_{G_N}$ converges in
$L^r(\mathbb{P})$ ($r \ge 1$) along `admissibleFilter k α` to the Bethe free entropy
$p(\boldsymbol{\beta}, \boldsymbol{h})$ evaluated at the unique nonnegative BP fixed point
$\bar{\boldsymbol{z}}$. -/
theorem main_pressure_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun N ↦ eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
        graphPressure Sigma.fst G β h - bethePressure k α β h (bpPosFixedPoint k β h))
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) :=
  tendsto_eLpNorm_graphPressure_of_edgeCorr_tendsto hf hβ hh hr fun t ht e _ ↦ by
    simpa only [bpPosFixedPoint_def] using
      main_classEdgeTwoPointCorr_convergence hf (isFerromagneticCoupling_smul hβ ht.1) hh e hr

/-- Real-valued `eLpNorm.toReal` form of **Theorem `main:pressure`** (`main_pressure_convergence`).
-/
theorem main_pressure_convergence_toReal {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun N ↦ (eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
        graphPressure Sigma.fst G β h - bethePressure k α β h (bpPosFixedPoint k β h))
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
      (admissibleFilter k α) (nhds 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (main_pressure_convergence hf hβ hh hr)

/-- $L^r(\mathbb{P})$ convergence of coupling partial derivatives
$\partial p_{G_N}/\partial \beta_{aa'} \to \partial p/\partial \beta_{aa'}$ (`Draft2.tex:1254`,
Eq. `eq_edge_covergence` & `derivative_functional`). -/
theorem main_pressure_deriv_betaEntry_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) (e : EdgeIdx k) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun N ↦ eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
        deriv (fun s : ℝ ↦ graphPressure Sigma.fst G (β + s • symmIndicator e.1.1 e.1.2) h) 0 -
        deriv (fun s : ℝ ↦ bethePressure k α (β + s • symmIndicator e.1.1 e.1.2) h
          (bpPosFixedPoint k (β + s • symmIndicator e.1.1 e.1.2) h)) 0)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
  have hba : k e.1.2 e.1.1 ≠ 0 := (hf.k_ne_zero_iff e.1.1 e.1.2).mp e.2
  have hbethe : deriv (fun s : ℝ ↦ bethePressure k α (β + s • symmIndicator e.1.1 e.1.2) h
      (bpPosFixedPoint k (β + s • symmIndicator e.1.1 e.1.2) h)) 0 =
      ((α e.1.1 : ℝ) * (k e.1.1 e.1.2 : ℝ) / (if e.1.1 = e.1.2 then (2 : ℝ) else 1)) *
        edgeCorrelationLimit k β (bpPosFixedPoint k β h) e.1.1 e.1.2 e.2 hba :=
    (hasDerivAt_bethePressure_betaEntry hf hβ hh e.2 hba).deriv
  refine (main_classEdgeTwoPointCorr_convergence hf hβ hh e hr).congr' ?_
  filter_upwards [eventually_admissibleFilter k α] with N hN
  rw [randomKRegularMeasure_def]
  refine eLpNorm_uniformFinsetMeasure_congr hr fun G _ ↦ ?_
  rw [(hasDerivAt_graphPressure_betaEntry hf hN G hβ.symm h e.1.1 e.1.2).deriv, hbethe,
    bpPosFixedPoint_def]

/-- External-field pressure-derivative limit (`Draft2.tex:1410-1415`): under
`IsPositiveFieldRegime`, the external-field partial derivative
$\partial p_{G_N}(\boldsymbol{\beta}, \boldsymbol{h}) / \partial h_a =
N^{-1} \sum_{i \in C_a} \langle \sigma_i \rangle_{G_N}$ converges in $L^r(\mathbb{P})$
($r \ge 1$) to $\partial p(\boldsymbol{\beta}, \boldsymbol{h}) / \partial h_a =
\alpha_a \bar{m}_a$. -/
theorem main_pressure_deriv_field_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hh : IsPositiveFieldRegime k h) (a : Fin n) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun N ↦ eLpNorm (fun G : SimpleGraph (VertexSet α N) ↦
        deriv (fun x : ℝ ↦ graphPressure Sigma.fst G β (Function.update h a x)) (h a) -
        deriv (fun x : ℝ ↦ bethePressure k α β (Function.update h a x)
          (bpPosFixedPoint k β (Function.update h a x))) (h a))
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
  have hbethe : deriv (fun x : ℝ ↦ bethePressure k α β (Function.update h a x)
      (bpPosFixedPoint k β (Function.update h a x))) (h a) =
      (α a : ℝ) * rootMagnetization k β h (bpPosFixedPoint k β h) a :=
    (hasDerivAt_bethePressure_field hf hβ hh a).deriv
  refine (main_classAvgMagnetization_convergence hf hβ hh a hr).congr' ?_
  filter_upwards [eventually_admissibleFilter k α] with N hN
  rw [randomKRegularMeasure_def]
  refine eLpNorm_uniformFinsetMeasure_congr hr fun G _ ↦ ?_
  rw [(hasDerivAt_graphPressure_field hf hN G β h a).deriv, hbethe, bpPosFixedPoint_def]

end MainPressureTheorems

end Papers.arxiv_2403_14307
