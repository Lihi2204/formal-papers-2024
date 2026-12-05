module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maren Hantke, Siegfried Müller, Aleksey
   Sikstel, Ferdinand Thein, "A survey on isothermal and isentropic Baer-Nunziato-type models",
   arXiv:2407.06919 (v1), https://arxiv.org/abs/2407.06919v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06919.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interfacial and Relaxation Entropy Production for Barotropic Baer–Nunziato Models

Formalizes Section 4 entropy production theorems (Theorems 4.2–4.8) of Hantke, Müller, Sikstel,
and Thein (`arXiv:2407.06919v1`) under standard Lean axioms:

* Interfacial closure: balance, vanishing production, positivity, specializations,
  Abgrall–Saurel analysis, fixed-state non-uniqueness, and sharp uniqueness criteria.
* Isothermal relaxation: mechanical relaxation with
  sign-omission witness, $K = 2$ Gibbs relaxation, and $K = 3$ chemical potential relaxation with
  mixture entropy $S_M$ and derivative consistency.
* Isentropic Hérard relaxation: double-sum and
  triangular-sum identities, non-positivity, equilibrium characterizations, and specializations.

## Formalization Notes
* Theorems 4.2 & 4.6 (`arXiv:2407.06919v1`): fixed-state uniqueness of $P_{k,l}$ fails for
  $K = 3, d = 1$ (`not_unique_interfacialPressure_fixedState_witness`); repaired via velocity
  quantification or linear independence of $\mathbf{v}_i - \mathbf{v}_{i+1}$.
* `\eqref{eq:abgrall-saurel-closure}` (lines 2112–2116, `arXiv:2407.06919v1`): printed $P_I$ gives
  zero production (`eq_2113_entropyProd_eq_zero`), whereas volume-weighted
  $P_I = \alpha_1 p_1 + \alpha_2 p_2$ gives nonzero production
  (`abgrallSaurel_entropyProd_ne_zero`).
* Theorem 4.3 (`\eqref{eq:relaxation-entropy-constraints-mechanical-relaxation-isothermal}`, line
  2161, `arXiv:2407.06919v1`): omitting the minus sign yields a strictly positive quantity out of
  equilibrium (`isothermalMechanicalEntropyProd_missing_neg_pos_witness`).
-/

public section
noncomputable section
open Filter Set Topology
namespace Papers.arxiv_2407_06919

/-! ### Interfacial velocity and pressure closure -/

/-- Interfacial velocity $\mathbf{V}_I = \sum_k \beta_k \mathbf{v}_k$. -/
def interfacialVelocity {K d : ℕ} (β : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ∑ k, β k • v k
/-- Unfolding equation for `interfacialVelocity`. -/
theorem interfacialVelocity_def {K d : ℕ} (β : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    interfacialVelocity β v = ∑ k, β k • v k := by rfl

/-- Entropy-conserving interfacial pressure $P_{k,l} = \beta_k p_l + p_k (1 - \beta_k)$. -/
def interfacialPressureClosure {K : ℕ} (β p : Fin K → ℝ) (k l : Fin K) : ℝ :=
  β k * p l + p k * (1 - β k)
/-- Unfolding equation for `interfacialPressureClosure`. -/
theorem interfacialPressureClosure_def {K : ℕ} (β p : Fin K → ℝ) (k l : Fin K) :
    interfacialPressureClosure β p k l = β k * p l + p k * (1 - β k) := by rfl
/-- Common interfacial pressure column sum $P_I = \sum_k p_k (1 - \beta_k)$. -/
def interfacialPressureSum {K : ℕ} (β p : Fin K → ℝ) : ℝ := ∑ k, p k * (1 - β k)
/-- Unfolding equation for `interfacialPressureSum`. -/
theorem interfacialPressureSum_def {K : ℕ} (β p : Fin K → ℝ) :
    interfacialPressureSum β p = ∑ k, p k * (1 - β k) := by rfl
/-- Total interfacial production
$\bar{\Pi} = \sum_k \sum_{l \ne k} (P_{k,l} - p_k) (\mathbf{V}_I - \mathbf{v}_k) \cdot
\mathbf{g}_l$. -/
def interfacialEntropyProd {K d : ℕ} (P : Fin K → Fin K → ℝ) (p : Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (v g : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k, ∑ l ∈ Finset.univ.filter (· ≠ k), (P k l - p k) * inner ℝ (VI - v k) (g l)
/-- Unfolding equation for `interfacialEntropyProd`. -/
theorem interfacialEntropyProd_def {K d : ℕ} (P : Fin K → Fin K → ℝ) (p : Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (v g : Fin K → EuclideanSpace ℝ (Fin d)) :
    interfacialEntropyProd P p VI v g =
      ∑ k, ∑ l ∈ Finset.univ.filter (· ≠ k), (P k l - p k) * inner ℝ (VI - v k) (g l) := by rfl
/-- Isothermal phasic interfacial entropy production $\Pi_k$ at $T_{\mathrm{ref}}$. -/
def isothermalPhasicInterfacialProd {K d : ℕ} (Tref : ℝ) (P : Fin K → Fin K → ℝ) (p : Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (v g : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) : ℝ :=
  (1 / Tref) * ((∑ l ∈ Finset.univ.filter (· ≠ k), P k l * inner ℝ (v k - VI) (g l)) +
    p k * inner ℝ (v k - VI) (g k))
/-- Unfolding equation for `isothermalPhasicInterfacialProd`. -/
theorem isothermalPhasicInterfacialProd_def {K d : ℕ} (Tref : ℝ) (P : Fin K → Fin K → ℝ)
    (p : Fin K → ℝ) (VI : EuclideanSpace ℝ (Fin d)) (v g : Fin K → EuclideanSpace ℝ (Fin d))
    (k : Fin K) : isothermalPhasicInterfacialProd Tref P p VI v g k =
      (1 / Tref) * ((∑ l ∈ Finset.univ.filter (· ≠ k), P k l * inner ℝ (v k - VI) (g l)) +
        p k * inner ℝ (v k - VI) (g k)) := by rfl
/-- Isentropic phasic interfacial energy production $\bar{\Pi}_k$. -/
def isentropicPhasicInterfacialProd {K d : ℕ} (P : Fin K → Fin K → ℝ) (p : Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (v g : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) : ℝ :=
  p k * inner ℝ (VI - v k) (g k) - ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * inner ℝ (v k) (g l)
/-- Unfolding equation for `isentropicPhasicInterfacialProd`. -/
theorem isentropicPhasicInterfacialProd_def {K d : ℕ} (P : Fin K → Fin K → ℝ) (p : Fin K → ℝ)
    (VI : EuclideanSpace ℝ (Fin d)) (v g : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    isentropicPhasicInterfacialProd P p VI v g k = p k * inner ℝ (VI - v k) (g k) -
      ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * inner ℝ (v k) (g l) := by rfl

private theorem eq_neg_sum_filter_ne {K : ℕ} {E : Type*} [AddCommGroup E]
    {g : Fin K → E} (hg : ∑ l, g l = 0) (k : Fin K) :
    g k = - ∑ l ∈ Finset.univ.filter (· ≠ k), g l := by
  have h := Finset.add_sum_erase Finset.univ g (Finset.mem_univ k)
  rw [show Finset.univ.erase k = Finset.univ.filter (· ≠ k) by ext l; simp [Finset.mem_erase],
    hg] at h; exact eq_neg_of_add_eq_zero_left h

/-- Isothermal mathematical interfacial production $-T_{\mathrm{ref}} \sum_k \Pi_k$ equals
`interfacialEntropyProd` for $T_{\mathrm{ref}} \ne 0$ and $\sum_l \mathbf{g}_l = \mathbf{0}$. -/
theorem isothermalPhasicInterfacialProd_sum_eq {K d : ℕ} {Tref : ℝ} (hT : Tref ≠ 0)
    (P : Fin K → Fin K → ℝ) (p : Fin K → ℝ) (VI : EuclideanSpace ℝ (Fin d))
    {v g : Fin K → EuclideanSpace ℝ (Fin d)} (hg : ∑ l, g l = 0) :
    -Tref * ∑ k, isothermalPhasicInterfacialProd Tref P p VI v g k =
      interfacialEntropyProd P p VI v g := by
  rw [interfacialEntropyProd_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [isothermalPhasicInterfacialProd_def, ← mul_assoc, neg_mul, mul_one_div_cancel hT,
    neg_one_mul, eq_neg_sum_filter_ne hg k, inner_neg_right, inner_sum, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← neg_sub VI (v k), inner_neg_left]; ring

/-- Under interfacial pressure balance and $\sum_l \mathbf{g}_l = \mathbf{0}$, the summed
isentropic phasic interfacial production $\sum_k \bar{\Pi}_k$ equals `interfacialEntropyProd`. -/
theorem isentropicPhasicInterfacialProd_sum_eq {K d : ℕ} {P : Fin K → Fin K → ℝ}
    (hBal : InterfacialPressureBalanced P) (p : Fin K → ℝ) (VI : EuclideanSpace ℝ (Fin d))
    {v g : Fin K → EuclideanSpace ℝ (Fin d)} (hg : ∑ l, g l = 0) :
    ∑ k, isentropicPhasicInterfacialProd P p VI v g k = interfacialEntropyProd P p VI v g := by
  have hP0 : (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (· ≠ k), P k l • g l) = 0 := by
    rw [interfacialPressure_smul_sum_eq P hg]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [sub_eq_zero.2 (hBal l), zero_smul]
  have hVI : (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (· ≠ k), P k l * inner ℝ VI (g l)) = 0 := by
    simpa only [inner_sum, inner_smul_right] using (by rw [hP0, inner_zero_right] :
      inner ℝ VI (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (· ≠ k), P k l • g l) = 0)
  rw [← add_zero (∑ k, isentropicPhasicInterfacialProd P p VI v g k), ← hVI,
    ← Finset.sum_add_distrib, interfacialEntropyProd_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [isentropicPhasicInterfacialProd_def, eq_neg_sum_filter_ne hg k, inner_neg_right, inner_sum,
    mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by rw [inner_sub_left]; ring

/-- Every off-diagonal column sum of `interfacialPressureClosure β p` equals
`interfacialPressureSum β p` whenever $\sum_k \beta_k = 1$. -/
theorem sum_interfacialPressureClosure_col {K : ℕ} {β p : Fin K → ℝ} (hβ : ∑ k, β k = 1)
    (l : Fin K) : (∑ k ∈ Finset.univ.filter (· ≠ l), interfacialPressureClosure β p k l) =
      interfacialPressureSum β p := by
  have hβ' : (∑ k ∈ Finset.univ.erase l, β k) = 1 - β l := by
    linarith [Finset.add_sum_erase Finset.univ β (Finset.mem_univ l)]
  rw [show Finset.univ.filter (· ≠ l) = Finset.univ.erase l by ext k; simp [Finset.mem_erase],
    interfacialPressureSum_def]
  simp_rw [interfacialPressureClosure_def, Finset.sum_add_distrib, ← Finset.sum_mul, hβ']
  linarith [Finset.add_sum_erase Finset.univ (fun k ↦ p k * (1 - β k)) (Finset.mem_univ l)]

/-- The closure `interfacialPressureClosure` satisfies `InterfacialPressureBalanced` when
$\sum_k \beta_k = 1$. -/
theorem interfacialPressureBalanced_closure {K : ℕ} {β p : Fin K → ℝ} (hβ : ∑ k, β k = 1) :
    InterfacialPressureBalanced (interfacialPressureClosure β p) := by
  rcases K with _ | N
  · exact fun l ↦ Fin.elim0 l
  · rw [interfacialPressureBalanced_succ_iff]; intro l
    rw [show (∑ k : Fin N, interfacialPressureClosure β p k.castSucc (Fin.last N)) =
        ∑ k ∈ Finset.univ.filter (· ≠ Fin.last N), interfacialPressureClosure β p k (Fin.last N) by
        rw [Finset.sum_filter (· ≠ Fin.last N), Fin.sum_univ_castSucc]; simp,
      sum_interfacialPressureClosure_col hβ l.castSucc,
      sum_interfacialPressureClosure_col hβ (Fin.last N)]

/-- The interfacial closure annihilates `interfacialEntropyProd` for zero-sum gradients. -/
theorem interfacialEntropyProd_closure_eq_zero {K d : ℕ} {β p : Fin K → ℝ} (hβ : ∑ k, β k = 1)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) {g : Fin K → EuclideanSpace ℝ (Fin d)}
    (hg : ∑ l, g l = 0) :
    interfacialEntropyProd (interfacialPressureClosure β p) p
      (interfacialVelocity β v) v g = 0 := by
  set VI := interfacialVelocity β v; rw [interfacialEntropyProd_def]
  have hdiag : ∀ k, (∑ l ∈ Finset.univ.filter (· ≠ k),
      (interfacialPressureClosure β p k l - p k) * inner ℝ (VI - v k) (g l)) =
      ∑ l, (β k * p l * inner ℝ (VI - v k) (g l) - β k * p k * inner ℝ (VI - v k) (g l)) :=
    fun k ↦ by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs with hlk
      · simp only [interfacialPressureClosure_def]; ring
      · rw [not_not.1 hlk]; ring
  have h1 : (∑ k, ∑ l, β k * p l * inner ℝ (VI - v k) (g l)) = 0 := by
    have hi : inner ℝ (∑ k, β k • (VI - v k)) (∑ l, p l • g l) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hβ, one_smul, VI,
        ← interfacialVelocity_def, sub_self, inner_zero_left]
    rw [← hi, sum_inner]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [inner_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [inner_smul_left, inner_smul_right]; simp [mul_assoc]
  simp_rw [hdiag, Finset.sum_sub_distrib]; rw [h1, Finset.sum_eq_zero fun k _ ↦ by
    rw [← Finset.mul_sum, ← inner_sum, hg, inner_zero_right, mul_zero], sub_self]

/-- Isothermal and isentropic interfacial productions vanish under the interfacial closure. -/
theorem phasicInterfacialProd_closure_sum_eq_zero {K d : ℕ} {Tref : ℝ} (hT : Tref ≠ 0)
    {β p : Fin K → ℝ} (hβ : ∑ k, β k = 1) (v : Fin K → EuclideanSpace ℝ (Fin d))
    {g : Fin K → EuclideanSpace ℝ (Fin d)} (hg : ∑ l, g l = 0) :
    (Tref * ∑ k, isothermalPhasicInterfacialProd Tref (interfacialPressureClosure β p) p
        (interfacialVelocity β v) v g k = 0) ∧
      (∑ k, isentropicPhasicInterfacialProd (interfacialPressureClosure β p) p
        (interfacialVelocity β v) v g k = 0) := by
  have h0 := interfacialEntropyProd_closure_eq_zero (p := p) hβ v hg
  have hiso := isothermalPhasicInterfacialProd_sum_eq hT (interfacialPressureClosure β p) p
    (interfacialVelocity β v) (v := v) hg
  exact ⟨by linarith,
    (isentropicPhasicInterfacialProd_sum_eq (interfacialPressureBalanced_closure hβ) p _ hg).trans
      h0⟩

/-- Interfacial pressures $P_{k,l}$ are positive for convex weights $\beta$ and positive $p$. -/
theorem interfacialPressureClosure_pos {K : ℕ} {β p : Fin K → ℝ}
    (hβ0 : ∀ k, 0 ≤ β k) (hβ1 : ∑ k, β k = 1) (hp : ∀ k, 0 < p k) (k l : Fin K) :
    0 < interfacialPressureClosure β p k l := by
  rw [interfacialPressureClosure_def]
  have hle : β k ≤ 1 := hβ1 ▸ Finset.single_le_sum (fun j _ ↦ hβ0 j) (Finset.mem_univ k)
  rcases eq_or_lt_of_le (hβ0 k) with h0 | hpos
  · rw [← h0]; linarith [hp k]
  · exact add_pos_of_pos_of_nonneg (mul_pos hpos (hp l)) (mul_nonneg (hp k).le (sub_nonneg.2 hle))

/-- The pressure sum $P_I = \sum_k p_k (1 - \beta_k)$ is positive for $K \ge 2$, convex $\beta$,
and positive $p$. -/
theorem interfacialPressureSum_pos {K : ℕ} (hK : 2 ≤ K) {β p : Fin K → ℝ}
    (hβ0 : ∀ k, 0 ≤ β k) (hβ1 : ∑ k, β k = 1) (hp : ∀ k, 0 < p k) :
    0 < interfacialPressureSum β p := by
  rw [interfacialPressureSum_def]
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin K, β k < 1 := by
    by_contra h; push Not at h
    have hs : (K : ℝ) ≤ 1 := by simpa [hβ1] using Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ h k
    linarith [show (2 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hp k).le (sub_nonneg.2
      (hβ1 ▸ Finset.single_le_sum (fun j _ ↦ hβ0 j) (Finset.mem_univ k))))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (hp k₀) (sub_pos.2 hk₀)⟩

/-- Mass-weighted interfacial velocity coefficients
$\beta_k = c_k \alpha_k \rho_k / \sum_j c_j \alpha_j \rho_j$. -/
def weightedMassCoeff {K d : ℕ} (c : Fin K → ℝ) (w : PrimitiveState K d) (k : Fin K) : ℝ :=
  c k * w.alpha k * w.rho k / ∑ j, c j * w.alpha j * w.rho j
/-- Unfolding equation for `weightedMassCoeff`. -/
theorem weightedMassCoeff_def {K d : ℕ} (c : Fin K → ℝ) (w : PrimitiveState K d) (k : Fin K) :
    weightedMassCoeff c w k = c k * w.alpha k * w.rho k / ∑ j, c j * w.alpha j * w.rho j := by rfl

/-- Mass-weighted coefficients form a convex combination and yield the general weighted interfacial
velocity and pressure sum formulas. -/
theorem interfacialClosure_weightedMass {K d : ℕ} {c : Fin K → ℝ} {w : PrimitiveState K d}
    (p : Fin K → ℝ) (hc : ∀ k, 0 ≤ c k) (hα : ∀ k, 0 ≤ w.alpha k) (hρ : ∀ k, 0 ≤ w.rho k)
    (hden : (∑ j, c j * w.alpha j * w.rho j) ≠ 0) :
    (∀ k, 0 ≤ weightedMassCoeff c w k) ∧ (∑ k, weightedMassCoeff c w k = 1) ∧
      interfacialVelocity (weightedMassCoeff c w) w.vel =
        (∑ j, c j * w.alpha j * w.rho j)⁻¹ • ∑ k, (c k * w.alpha k * w.rho k) • w.vel k ∧
      interfacialPressureSum (weightedMassCoeff c w) p =
        ∑ k, p k * (1 - c k * w.alpha k * w.rho k / ∑ j, c j * w.alpha j * w.rho j) :=
  ⟨fun k ↦ div_nonneg (mul_nonneg (mul_nonneg (hc k) (hα k)) (hρ k))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hc j) (hα j)) (hρ j)),
    by simp_rw [weightedMassCoeff_def, ← Finset.sum_div]; exact div_self hden,
    by rw [interfacialVelocity_def, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [weightedMassCoeff_def, smul_smul, div_eq_inv_mul], rfl⟩

/-- Single-phase specialization $\mathbf{c} = \mathbf{e}_i$: $\mathbf{V}_I = \mathbf{v}_i$ and
$P_I = \sum_{k \ne i} p_k$. -/
theorem interfacialClosure_singlePhase {K d : ℕ} (w : PrimitiveState K d) (p : Fin K → ℝ)
    (i : Fin K) (hm : w.alpha i * w.rho i ≠ 0) :
    let c : Fin K → ℝ := fun k ↦ if k = i then 1 else 0
    interfacialVelocity (weightedMassCoeff c w) w.vel = w.vel i ∧
      interfacialPressureSum (weightedMassCoeff c w) p =
        ∑ k ∈ Finset.univ.filter (· ≠ i), p k := by
  intro c
  have hβ : ∀ k, weightedMassCoeff c w k = if k = i then 1 else 0 := fun k ↦ by
    rw [weightedMassCoeff_def, show (∑ j : Fin K, c j * w.alpha j * w.rho j) = w.alpha i * w.rho i
      by simp [show ∀ j, c j * w.alpha j * w.rho j = if j = i then w.alpha i * w.rho i else 0 from
        fun j ↦ if h : j = i then by subst h; simp [c] else by simp [c, h]]]
    exact if h : k = i then by subst h; simp [c, div_self hm] else by simp [c, h]
  exact ⟨by rw [interfacialVelocity_def]; simp [hβ], by
    rw [interfacialPressureSum_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hβ k]; by_cases h : k = i <;> simp [h]⟩

/-- Uniform specialization $c_k = 1 / K$: $\mathbf{V}_I = \mathbf{v}$ and
$P_I = \sum_k p_k (1 - \alpha_k \rho_k / \rho)$. -/
theorem interfacialClosure_uniform {K d : ℕ} (hK : K ≠ 0) (w : PrimitiveState K d)
    (p : Fin K → ℝ) (hρ : mixtureDensity w ≠ 0) :
    let c : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    interfacialVelocity (weightedMassCoeff c w) w.vel = mixtureVelocity w ∧
      interfacialPressureSum (weightedMassCoeff c w) p =
        ∑ k, p k * (1 - w.alpha k * w.rho k / mixtureDensity w) ∧
      interfacialPressureSum (weightedMassCoeff c w) p =
        ∑ k, p k * ∑ j ∈ Finset.univ.filter (· ≠ k), w.alpha j * w.rho j / mixtureDensity w := by
  intro c
  have hβ : ∀ k, weightedMassCoeff c w k = w.alpha k * w.rho k / mixtureDensity w := fun k ↦ by
    rw [weightedMassCoeff_def, show (∑ j : Fin K, c j * w.alpha j * w.rho j) =
        (1 / (K : ℝ)) * mixtureDensity w by simp_rw [c, mul_assoc, ← Finset.mul_sum,
          ← mixtureDensity_def]]; simp only [c]; field_simp [Nat.cast_ne_zero.2 hK, hρ]
  refine ⟨by rw [interfacialVelocity_def, mixtureVelocity_def, mixtureMomentum_def, Finset.smul_sum]
             exact Finset.sum_congr rfl fun k _ ↦ by rw [hβ k, smul_smul, div_eq_inv_mul],
    by rw [interfacialPressureSum_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hβ k], ?_⟩
  rw [interfacialPressureSum_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hβ k]; congr 1
  have hs := Finset.add_sum_erase Finset.univ (fun j ↦ w.alpha j * w.rho j) (Finset.mem_univ k)
  rw [show Finset.univ.erase k = Finset.univ.filter (· ≠ k) by ext j; simp [Finset.mem_erase],
    ← mixtureDensity_def] at hs
  rw [← Finset.sum_div, show (∑ j ∈ Finset.univ.filter (· ≠ k), w.alpha j * w.rho j) =
    mixtureDensity w - w.alpha k * w.rho k by linarith, sub_div, div_self hρ]

/-- Mass-weighted pressure $P_I = p_1 (\alpha_2 \rho_2 / \rho) + p_2 (\alpha_1 \rho_1 / \rho)$ with
$\mathbf{V}_I = \mathbf{v}$ coincides with the $K = 2$ closure and gives zero production. -/
theorem eq_2113_entropyProd_eq_zero {d : ℕ} (w : PrimitiveState 2 d) (p : Fin 2 → ℝ)
    (hρ : mixtureDensity w ≠ 0) {g : Fin 2 → EuclideanSpace ℝ (Fin d)} (hg : ∑ l, g l = 0) :
    let PI : ℝ := p 0 * (w.alpha 1 * w.rho 1 / mixtureDensity w) +
      p 1 * (w.alpha 0 * w.rho 0 / mixtureDensity w)
    interfacialEntropyProd (fun _ _ ↦ PI) p (mixtureVelocity w) w.vel g = 0 := by
  intro PI; let β : Fin 2 → ℝ := fun k ↦ w.alpha k * w.rho k / mixtureDensity w
  have hβ : ∑ k : Fin 2, β k = 1 := by
    simp only [β, Fin.sum_univ_two, ← add_div]
    rw [mixtureDensity_def, Fin.sum_univ_two] at hρ ⊢; exact div_self hρ
  have hVI : interfacialVelocity β w.vel = mixtureVelocity w := by
    rw [interfacialVelocity_def, mixtureVelocity_def, mixtureMomentum_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [β, smul_smul, div_eq_inv_mul]
  have hβs : β 0 + β 1 = 1 := by simpa [Fin.sum_univ_two] using hβ
  rw [← interfacialEntropyProd_closure_eq_zero (p := p) hβ w.vel hg, hVI,
    interfacialEntropyProd_def, interfacialEntropyProd_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  have hne : l ≠ k := (Finset.mem_filter.1 hl).2
  rw [show interfacialPressureClosure β p k l = PI by
    fin_cases k <;> fin_cases l <;> dsimp at hne ⊢
    · exact absurd rfl hne
    · rw [interfacialPressureClosure_def, show 1 - β 0 = β 1 by linarith]; simp only [PI, β]; ring
    · rw [interfacialPressureClosure_def, show 1 - β 1 = β 0 by linarith]; simp only [PI, β]; ring
    · exact absurd rfl hne]

/-- Two-component witness showing volume-weighted Abgrall–Saurel $P_I = \alpha_1 p_1 + \alpha_2 p_2$
with mass-weighted $\mathbf{V}_I = \mathbf{v}$ yields nonzero interfacial entropy production. -/
theorem abgrallSaurel_entropyProd_ne_zero :
    ∃ (w : PrimitiveState 2 1) (p : Fin 2 → ℝ) (g : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      IsSaturated w.alpha ∧ (∀ k, 0 < w.rho k) ∧ (∀ k, 0 < p k) ∧ (∑ l, g l = 0) ∧
      InterfacialPressureBalanced (fun _ _ : Fin 2 ↦ mixturePressure w.alpha p) ∧
      interfacialEntropyProd (fun _ _ ↦ mixturePressure w.alpha p) p
        (mixtureVelocity w) w.vel g ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let w : PrimitiveState 2 1 := ⟨![1 / 2, 1 / 2], ![1, 3], ![0, e₀]⟩
  let p : Fin 2 → ℝ := ![2, 1]; let g : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e₀, -e₀]
  refine ⟨w, p, g, (isSaturated_iff _).2 ⟨by simp [w, Fin.sum_univ_two]; norm_num,
      fun k ↦ by fin_cases k <;> simp [w] <;> norm_num⟩,
    fun k ↦ by fin_cases k <;> simp [w], fun k ↦ by fin_cases k <;> simp [p],
    by simp [g, Fin.sum_univ_two], (interfacialPressureBalanced_succ_iff _).2 fun l ↦ by
      fin_cases l; rw [Finset.sum_filter, Fin.sum_univ_two]; simp, ?_⟩
  have hV : mixtureVelocity w = (3 / 4 : ℝ) • e₀ := by
    rw [mixtureVelocity_def, show mixtureDensity w = 2 by
        simp [mixtureDensity_def, w, Fin.sum_univ_two]; norm_num,
      mixtureMomentum_def, Fin.sum_univ_two]; ext i; simp [w, e₀]; norm_num
  have he₀ : inner ℝ e₀ e₀ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e₀, dotProduct]
  rw [show interfacialEntropyProd (fun _ _ ↦ mixturePressure w.alpha p) p
      (mixtureVelocity w) w.vel g = 1 / 4 by
    rw [interfacialEntropyProd_def, show mixturePressure w.alpha p = 3 / 2 by
        simp [mixturePressure_def, w, p, Fin.sum_univ_two]; norm_num, hV, Fin.sum_univ_two,
      show Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} by decide,
      show Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} by decide]
    simp only [Finset.sum_singleton, w, p, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero, inner_neg_right, inner_smul_left, inner_sub_left,
      conj_trivial, he₀]; norm_num]; norm_num

/-- Fixed-state non-uniqueness witness for $K = 3, d = 1$: distinct positive balanced pressure
matrices both give zero interfacial entropy production at distinct velocities and pressures. -/
theorem not_unique_interfacialPressure_fixedState_witness :
    ∃ (β p : Fin 3 → ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 1)) (P' : Fin 3 → Fin 3 → ℝ),
      (∀ k, 0 < β k) ∧ (∑ k, β k = 1) ∧ (∀ k, 0 < p k) ∧ Function.Injective v ∧
      InterfacialPressureBalanced P' ∧ (∀ k l, 0 < P' k l) ∧
      P' 0 2 ≠ interfacialPressureClosure β p 0 2 ∧
      (∀ g : Fin 3 → EuclideanSpace ℝ (Fin 1), ∑ l, g l = 0 →
        interfacialEntropyProd P' p (interfacialVelocity β v) v g = 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let β : Fin 3 → ℝ := fun _ ↦ 1 / 3; let p : Fin 3 → ℝ := ![1, 2, 3]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0, e₀, (2 : ℝ) • e₀]
  let D : Fin 3 → Fin 3 → ℝ := fun k l ↦ (1 / 4) * (((![0, 0, 1] : Fin 3 → ℝ) l -
    (![0, 0, 1] : Fin 3 → ℝ) k) * (![1, -2, 1] : Fin 3 → ℝ) k)
  let P' : Fin 3 → Fin 3 → ℝ := fun k l ↦ interfacialPressureClosure β p k l + D k l
  have hβ1 : ∑ k : Fin 3, β k = 1 := by simp [β]
  refine ⟨β, p, v, P', fun _ ↦ by norm_num [β], hβ1, fun k ↦ by fin_cases k <;> simp [p],
    fun i j hij ↦ by have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) hij
                     fin_cases i <;> fin_cases j <;> simp [v, e₀] at h0 ⊢,
    (interfacialPressureBalanced_succ_iff _).2 fun l ↦ by
      have hCl := (interfacialPressureBalanced_succ_iff _).1
        (interfacialPressureBalanced_closure (p := p) hβ1) l
      have hD : (∑ k ∈ Finset.univ.filter (· ≠ l.castSucc), D k l.castSucc) =
          ∑ k : Fin 2, D k.castSucc (Fin.last 2) := by
        rw [Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_two]
        fin_cases l <;> simp [D] <;> norm_num
      simp only [P', Finset.sum_add_distrib]; linarith,
    fun k l ↦ by fin_cases k <;> fin_cases l <;>
      simp [P', interfacialPressureClosure_def, β, p, D] <;> norm_num,
    by simp [P', D], fun g hg ↦ ?_⟩
  have hg2 : g 2 = -(g 0 + g 1) := by
    rw [Fin.sum_univ_three] at hg; exact eq_neg_of_add_eq_zero_left (by abel_nf at hg ⊢; exact hg)
  rw [interfacialEntropyProd_def, show interfacialVelocity β v = e₀ by
      rw [interfacialVelocity_def, Fin.sum_univ_three]; ext i; simp [β, v, e₀]; ring,
    Fin.sum_univ_three, show Finset.univ.filter (· ≠ (0 : Fin 3)) = {1, 2} by decide,
    show Finset.univ.filter (· ≠ (1 : Fin 3)) = {0, 2} by decide,
    show Finset.univ.filter (· ≠ (2 : Fin 3)) = {0, 1} by decide]
  simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), P', interfacialPressureClosure_def, β, p, D, v,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, sub_zero, sub_self, inner_zero_left,
    show e₀ - (2 : ℝ) • e₀ = -e₀ by ext i; simp [e₀]; ring, hg2, inner_neg_left,
    inner_neg_right, inner_add_right]; ring

private theorem diff_matrix_sum_eq_zero {K d : ℕ} {P : Fin K → Fin K → ℝ}
    (hBal : InterfacialPressureBalanced P) {β p : Fin K → ℝ} (hβ : ∑ k, β k = 1)
    {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hprod : ∀ g : Fin K → EuclideanSpace ℝ (Fin d), ∑ l, g l = 0 →
      interfacialEntropyProd P p (interfacialVelocity β v) v g = 0) :
    let D : Fin K → Fin K → ℝ :=
      fun k l ↦ if k = l then 0 else P k l - interfacialPressureClosure β p k l
    ∀ l m : Fin K, (∑ k, (D k l - D k m)) = 0 ∧ (∑ k, (D k l - D k m) • v k) = 0 := by
  intro D l m; set VI := interfacialVelocity β v
  have hcol : ∀ j, (∑ k, D k j) =
      (∑ k ∈ Finset.univ.filter (· ≠ j), P k j) - interfacialPressureSum β p := fun j ↦ by
    rw [show (∑ k, D k j) = ∑ k ∈ Finset.univ.filter (· ≠ j),
        (P k j - interfacialPressureClosure β p k j) by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by
          by_cases h : k = j <;> simp [D, h],
      Finset.sum_sub_distrib, sum_interfacialPressureClosure_col hβ j]
  have hsum0 : (∑ k, (D k l - D k m)) = 0 := by
    rw [Finset.sum_sub_distrib, hcol l, hcol m, sub_sub_sub_cancel_right]
    rcases K with _ | N
    · exact Fin.elim0 l
    · have ht : ∀ r : Fin (N + 1), (∑ k ∈ Finset.univ.filter (· ≠ r), P k r) =
          ∑ k : Fin N, P k.castSucc (Fin.last N) := fun r ↦ Fin.lastCases
        (by rw [Finset.sum_filter (· ≠ Fin.last N), Fin.sum_univ_castSucc]; simp)
        (fun r' ↦ (interfacialPressureBalanced_succ_iff P).1 hBal r') r
      rw [ht l, ht m, sub_self]
  refine ⟨hsum0, if hlm : l = m then by subst hlm; simp else ?_⟩
  have hinner0 : ∀ u : EuclideanSpace ℝ (Fin d),
      inner ℝ (∑ k, (D k l - D k m) • (VI - v k)) u = 0 := fun u ↦ by
    let g : Fin K → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ (if j = l then u else 0) + (if j = m then -u else 0)
    have hg : ∑ j, g j = 0 := by simp [g, Finset.sum_add_distrib]
    have hsub : (∑ k, ∑ j, D k j * inner ℝ (VI - v k) (g j)) = 0 := by
      rw [show (∑ k, ∑ j, D k j * inner ℝ (VI - v k) (g j)) = interfacialEntropyProd P p VI v g -
          interfacialEntropyProd (interfacialPressureClosure β p) p VI v g by
        rw [interfacialEntropyProd_def, interfacialEntropyProd_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_sub_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hjk
        · simp only [D, Ne.symm hjk, ↓reduceIte]; ring
        · rw [not_not.1 hjk]; simp [D],
        hprod g hg, interfacialEntropyProd_closure_eq_zero hβ v hg, sub_self]
    rw [← hsub, sum_inner]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [g, inner_add_right, mul_add, Finset.sum_add_distrib, apply_ite (inner ℝ (VI - v k)),
      inner_zero_right, inner_neg_right, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, inner_smul_left, conj_trivial]; ring
  have hvec := inner_self_eq_zero.1 (hinner0 _)
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hvec
  rw [hsum0, zero_smul, zero_sub, neg_eq_zero] at hvec; exact hvec

/-- Sharp uniqueness of the velocity-independent interfacial pressure closure: for $d \ge 1$, if a
balanced matrix $P$ yields zero interfacial entropy production for all velocity tuples $\mathbf{v}$
and zero-sum $\mathbf{g}$, then $P_{k,l} = \beta_k p_l + p_k (1 - \beta_k)$ for all $k \ne l$. -/
theorem unique_interfacialPressureClosure_of_forall_velocities {K d : ℕ} (hd : 1 ≤ d)
    {P : Fin K → Fin K → ℝ} (hBal : InterfacialPressureBalanced P)
    {β p : Fin K → ℝ} (hβ : ∑ k, β k = 1)
    (hprod : ∀ (v g : Fin K → EuclideanSpace ℝ (Fin d)), ∑ l, g l = 0 →
      interfacialEntropyProd P p (interfacialVelocity β v) v g = 0)
    {k l : Fin K} (hkl : k ≠ l) : P k l = interfacialPressureClosure β p k l := by
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ if i.val = 0 then (1 : ℝ) else 0)
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    simpa [e₀] using congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⟨0, hd⟩) h0
  have hdiff := (diff_matrix_sum_eq_zero hBal hβ (hprod fun j ↦ if j = k then e₀ else 0) l k).2
  simp_rw [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hdiff
  simp only [hkl, ↓reduceIte, sub_zero] at hdiff
  exact sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_right he₀)

private theorem fin_telescope_sub {N : ℕ} {E : Type*} [AddCommGroup E]
    (v : Fin (N + 1) → E) (k : Fin (N + 1)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ k.val ≤ i.val), (v i.castSucc - v i.succ)) =
      v k - v (Fin.last N) := by
  induction N with
  | zero => rw [show k = Fin.last 0 from Fin.ext (by omega)]; simp
  | succ N ih =>
    refine Fin.lastCases (by rw [Finset.filter_eq_empty_iff.2 fun i _ ↦ not_le.2 i.isLt,
      Finset.sum_empty, sub_self]) (fun k' ↦ ?_) k
    rw [Finset.sum_filter, Fin.sum_univ_castSucc,
      show (∑ i : Fin N, if k'.castSucc.val ≤ i.castSucc.val then
            v i.castSucc.castSucc - v i.castSucc.succ else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ k'.val ≤ i.val),
            (v i.castSucc.castSucc - v i.succ.castSucc) by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]; rfl,
      ih (fun x ↦ v x.castSucc) k',
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp [Fin.val_castSucc, Fin.val_last]; omega) h,
      show (Fin.last N).succ = Fin.last (N + 1) from Fin.ext rfl]; abel

private theorem eq_zero_of_partial_sums_zero {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : ∑ k, a k = 0)
    (hS : ∀ i : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ k.val ≤ i.val), a k = 0)
    (k : Fin (N + 1)) : a k = 0 := by
  have hall : ∀ m ≤ N, ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val ≤ m), a j = 0 :=
    fun m hm ↦ if hlt : m < N then hS ⟨m, hlt⟩ else by
      rw [show m = N by omega, Finset.filter_true_of_mem fun j _ ↦ by omega]; exact ha
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have h0 := hall 0 (Nat.zero_le N)
    rw [show Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val ≤ 0) = {k} by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega, Finset.sum_singleton] at h0; exact h0
  · have h1 := hall k.val (by omega)
    rw [show Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val ≤ k.val) =
          insert k (Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val ≤ k.val - 1)) by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega,
      Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega),
      hall (k.val - 1) (by omega), add_zero] at h1; exact h1

/-- Sharp fixed-state uniqueness of the interfacial pressure closure under linear independence of
consecutive velocity differences $\mathbf{v}_i - \mathbf{v}_{i+1}$ ($i = 0, \ldots, K - 2$). -/
theorem unique_interfacialPressure_of_linearIndependent_velDiff {K d : ℕ}
    {P : Fin K → Fin K → ℝ} (hBal : InterfacialPressureBalanced P)
    {β p : Fin K → ℝ} (hβ : ∑ k, β k = 1) {v : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun i : Fin (K - 1) ↦
      v ⟨i.val, by omega⟩ - v ⟨i.val + 1, by omega⟩))
    (hprod : ∀ g : Fin K → EuclideanSpace ℝ (Fin d), ∑ l, g l = 0 →
      interfacialEntropyProd P p (interfacialVelocity β v) v g = 0)
    {k l : Fin K} (hkl : k ≠ l) : P k l = interfacialPressureClosure β p k l := by
  rcases K with _ | N
  · exact Fin.elim0 k
  · set a : Fin (N + 1) → ℝ := fun j ↦ (if j = l then 0 else P j l -
      interfacialPressureClosure β p j l) - (if j = k then 0 else P j k -
      interfacialPressureClosure β p j k)
    have hpair : (∑ j, a j) = 0 ∧ (∑ j, a j • v j) = 0 := diff_matrix_sum_eq_zero hBal hβ hprod l k
    set S : Fin N → ℝ := fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val ≤ i.val), a j
    have hvec : (∑ i : Fin N, S i • (v i.castSucc - v i.succ)) = 0 := by
      rw [show (∑ i : Fin N, S i • (v i.castSucc - v i.succ)) = ∑ j : Fin (N + 1),
          a j • ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ j.val ≤ i.val),
            (v i.castSucc - v i.succ) by
        simp_rw [S, Finset.sum_filter, Finset.sum_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp]
      simp_rw [fin_telescope_sub v, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hpair.1, zero_smul, sub_zero]; exact hpair.2
    have hak := eq_zero_of_partial_sums_zero hpair.1 (fun i ↦ (linearIndependent_iff'.1
      (hli : LinearIndependent ℝ (fun i : Fin N ↦ v i.castSucc - v i.succ)))
      Finset.univ S hvec i (Finset.mem_univ i)) k
    simp only [a, hkl, ↓reduceIte, sub_zero] at hak; exact sub_eq_zero.1 hak

/-! ### Isothermal mechanical relaxation entropy production -/

/-- Isothermal phasic physical entropy production $S_{\alpha\rho s, k}$ at $T_{\mathrm{ref}}$. -/
def isothermalPhasicEntropyProd {K d : ℕ} (Tref : ℝ) (p g : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (S : RelaxationSources K d) (k : Fin K) : ℝ :=
  (1 / Tref) * (S.sourceEnergy k + (‖v k‖ ^ 2 / 2 - g k) * S.sourceMass k +
    p k * S.sourceAlpha k - inner ℝ (v k) (S.sourceMomentum k))
/-- Unfolding equation for `isothermalPhasicEntropyProd`. -/
theorem isothermalPhasicEntropyProd_def {K d : ℕ} (Tref : ℝ) (p g : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (S : RelaxationSources K d) (k : Fin K) :
    isothermalPhasicEntropyProd Tref p g v S k =
      (1 / Tref) * (S.sourceEnergy k + (‖v k‖ ^ 2 / 2 - g k) * S.sourceMass k +
        p k * S.sourceAlpha k - inner ℝ (v k) (S.sourceMomentum k)) := by rfl

/-- Isothermal entropy production $S_U = -T_{\mathrm{ref}} \sum_k S_{\alpha\rho s, k}$. -/
def isothermalRelaxEntropyProd {K d : ℕ} (Tref : ℝ) (p g : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (S : RelaxationSources K d) : ℝ :=
  -Tref * ∑ k, isothermalPhasicEntropyProd Tref p g v S k
/-- Unfolding equation for `isothermalRelaxEntropyProd`. -/
theorem isothermalRelaxEntropyProd_def {K d : ℕ} (Tref : ℝ) (p g : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (S : RelaxationSources K d) :
    isothermalRelaxEntropyProd Tref p g v S =
      -Tref * ∑ k, isothermalPhasicEntropyProd Tref p g v S k := by rfl

/-- Phasic physical entropy production $S_{\alpha\rho s, k}^p$ for pressure relaxation. -/
theorem isothermalPhasicEntropyProd_pressureRelax {K d : ℕ} (Tref θp : ℝ)
    (α p g : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    isothermalPhasicEntropyProd Tref p g v (pressureRelaxSources θp α p) k =
      θp * (α k / Tref) * (p k - mixturePressure α p) ^ 2 := by
  rw [isothermalPhasicEntropyProd_def, pressureRelaxSources_def]
  simp only [mul_zero, add_zero, inner_zero_right, sub_zero]; ring

/-- Non-negativity of the phasic physical entropy production for pressure relaxation. -/
theorem isothermalPhasicEntropyProd_pressureRelax_nonneg {K d : ℕ} {Tref θp : ℝ}
    (hT : 0 < Tref) (hθp : 0 ≤ θp) {α p g : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    0 ≤ isothermalPhasicEntropyProd Tref p g v (pressureRelaxSources θp α p) k := by
  rw [isothermalPhasicEntropyProd_pressureRelax]
  exact mul_nonneg (mul_nonneg hθp (div_nonneg (hα k) hT.le)) (sq_nonneg _)

/-- Phasic physical entropy production $S_{\alpha\rho s, k}^v$ for velocity relaxation. -/
theorem isothermalPhasicEntropyProd_velocityRelax {K d : ℕ} (Tref θv : ℝ)
    (w : PrimitiveState K d) (p g : Fin K → ℝ) (k : Fin K) :
    isothermalPhasicEntropyProd Tref p g w.vel (velocityRelaxSources θv w) k =
      θv * (w.alpha k * w.rho k / Tref) * ‖mixtureVelocity w - w.vel k‖ ^ 2 := by
  rw [isothermalPhasicEntropyProd_def, velocityRelaxSources_def]
  simp only [mul_zero, add_zero, inner_smul_right]
  rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]; ring

/-- Non-negativity of the phasic physical entropy production for velocity relaxation. -/
theorem isothermalPhasicEntropyProd_velocityRelax_nonneg {K d : ℕ} {Tref θv : ℝ}
    (hT : 0 < Tref) (hθv : 0 ≤ θv) {w : PrimitiveState K d}
    (hα : ∀ k, 0 ≤ w.alpha k) (hρ : ∀ k, 0 ≤ w.rho k) (p g : Fin K → ℝ) (k : Fin K) :
    0 ≤ isothermalPhasicEntropyProd Tref p g w.vel (velocityRelaxSources θv w) k := by
  rw [isothermalPhasicEntropyProd_velocityRelax]
  exact mul_nonneg (mul_nonneg hθv (div_nonneg (mul_nonneg (hα k) (hρ k)) hT.le)) (sq_nonneg _)

/-- Exact total mathematical entropy production for combined isothermal mechanical relaxation. -/
theorem isothermalMechanicalEntropyProd_eq {K d : ℕ} {Tref : ℝ} (hT : Tref ≠ 0)
    (θp θv : ℝ) (w : PrimitiveState K d) (p g : Fin K → ℝ) :
    isothermalRelaxEntropyProd Tref p g w.vel
        (pressureRelaxSources θp w.alpha p + velocityRelaxSources θv w) =
      -(θp * ∑ k, w.alpha k * (p k - mixturePressure w.alpha p) ^ 2 +
        θv * ∑ k, w.alpha k * w.rho k * ‖mixtureVelocity w - w.vel k‖ ^ 2) := by
  rw [isothermalRelaxEntropyProd_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hadd : isothermalPhasicEntropyProd Tref p g w.vel
        (pressureRelaxSources θp w.alpha p + velocityRelaxSources θv w) k =
      isothermalPhasicEntropyProd Tref p g w.vel (pressureRelaxSources θp w.alpha p) k +
        isothermalPhasicEntropyProd Tref p g w.vel (velocityRelaxSources θv w) k := by
    change (1 / Tref) * ((_ + _) + _ * (_ + _) + _ * (_ + _) - inner ℝ _ (_ + _)) = _
    rw [isothermalPhasicEntropyProd_def, isothermalPhasicEntropyProd_def, inner_add_right]; ring
  rw [hadd, isothermalPhasicEntropyProd_pressureRelax, isothermalPhasicEntropyProd_velocityRelax]
  field_simp [hT]

/-- Non-positivity of isothermal mechanical relaxation production for $\theta_p, \theta_v \ge 0$
and $\alpha_k, \rho_k \ge 0$. -/
theorem isothermalMechanicalEntropyProd_nonpos {K d : ℕ} {Tref θp θv : ℝ} (hT : Tref ≠ 0)
    (hθp : 0 ≤ θp) (hθv : 0 ≤ θv) {w : PrimitiveState K d}
    (hα : ∀ k, 0 ≤ w.alpha k) (hρ : ∀ k, 0 ≤ w.rho k) (p g : Fin K → ℝ) :
    isothermalRelaxEntropyProd Tref p g w.vel
        (pressureRelaxSources θp w.alpha p + velocityRelaxSources θv w) ≤ 0 := by
  rw [isothermalMechanicalEntropyProd_eq hT θp θv w p g, neg_nonpos]
  exact add_nonneg (mul_nonneg hθp (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα k) (sq_nonneg _)))
    (mul_nonneg hθv (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hα k) (hρ k)) (sq_nonneg _)))

/-- Witness showing $+T_{\mathrm{ref}} \sum_k S_{\alpha\rho s, k}^{p,v} > 0$ out of equilibrium. -/
theorem isothermalMechanicalEntropyProd_missing_neg_pos_witness :
    ∃ (Tref θp θv : ℝ) (w : PrimitiveState 2 1) (p g : Fin 2 → ℝ),
      0 < Tref ∧ 0 < θp ∧ 0 < θv ∧ IsSaturated w.alpha ∧ (∀ k, 0 < w.rho k) ∧
      0 < Tref * ∑ k, isothermalPhasicEntropyProd Tref p g w.vel
        (pressureRelaxSources θp w.alpha p + velocityRelaxSources θv w) k := by
  let w : PrimitiveState 2 1 := ⟨![1 / 2, 1 / 2], ![1, 1], ![0, 0]⟩
  let p : Fin 2 → ℝ := ![1, 3]; let g : Fin 2 → ℝ := ![0, 0]
  refine ⟨1, 1, 1, w, p, g, zero_lt_one, zero_lt_one, zero_lt_one,
    (isSaturated_iff _).2 ⟨by simp [w, Fin.sum_univ_two]; norm_num,
      fun k ↦ by fin_cases k <;> simp [w] <;> norm_num⟩,
    fun k ↦ by fin_cases k <;> simp [w], ?_⟩
  have hneg := isothermalMechanicalEntropyProd_eq (Tref := 1) one_ne_zero 1 1 w p g
  rw [isothermalRelaxEntropyProd_def, show mixturePressure w.alpha p = 2 by
      simp [mixturePressure_def, w, p, Fin.sum_univ_two]; norm_num,
    show mixtureVelocity w = 0 by simp [mixtureVelocity_def, mixtureMomentum_def, w,
      Fin.sum_univ_two]] at hneg
  simp only [Fin.sum_univ_two, w, p, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero, norm_zero] at hneg ⊢; norm_num at hneg; linarith

/-! ### Isothermal two-component Gibbs free energy relaxation -/

private theorem sq_norm_sub_eq_inner_expand {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y := by
  rw [← real_inner_self_eq_norm_sq (x - y), inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]; ring

/-- General two-component mathematical entropy production for Gibbs free energy relaxation. -/
theorem isothermalGibbsRelaxEntropyProd_eq_general {d : ℕ} {Tref : ℝ} (hT : Tref ≠ 0)
    (θμ mdot varrho eps : ℝ) (p g : Fin 2 → ℝ)
    (v : Fin 2 → EuclideanSpace ℝ (Fin d)) (vhat : EuclideanSpace ℝ (Fin d)) :
    isothermalRelaxEntropyProd Tref p g v (chemRelaxTwoCompSources θμ mdot varrho eps vhat) =
      -θμ * mdot * (g 1 - g 0 + (p 0 - p 1) / varrho +
        (‖vhat - v 0‖ ^ 2 - ‖vhat - v 1‖ ^ 2) / 2) := by
  rw [isothermalRelaxEntropyProd_def, Fin.sum_univ_two, isothermalPhasicEntropyProd_def,
    isothermalPhasicEntropyProd_def, chemRelaxTwoCompSources_def]
  simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, inner_neg_right, inner_smul_right]
  rw [norm_sub_rev vhat (v 0), norm_sub_rev vhat (v 1), sq_norm_sub_eq_inner_expand (v 0) vhat,
    sq_norm_sub_eq_inner_expand (v 1) vhat]; field_simp [hT]; ring

/-- Two-component Gibbs relaxation production with $\hat{\mathbf{v}} = \frac{1}{2}(\mathbf{v}_1 +
\mathbf{v}_2)$, $\dot{m} = a (g_2 - g_1)$, and $(p_2 - p_1) / \varrho = c (g_2 - g_1)$. -/
theorem isothermalGibbsRelaxEntropyProd_eq {d : ℕ} {Tref : ℝ} (hT : Tref ≠ 0)
    (θμ a c varrho eps : ℝ) (p g : Fin 2 → ℝ) (v : Fin 2 → EuclideanSpace ℝ (Fin d))
    (hvarrho : (p 1 - p 0) / varrho = c * (g 1 - g 0)) :
    isothermalRelaxEntropyProd Tref p g v
        (chemRelaxTwoCompSources θμ (a * (g 1 - g 0)) varrho eps ((1 / 2 : ℝ) • (v 0 + v 1))) =
      -θμ * a * (g 1 - g 0) ^ 2 * (1 - c) := by
  rw [isothermalGibbsRelaxEntropyProd_eq_general hT,
    show ((1 / 2 : ℝ) • (v 0 + v 1)) - v 1 = -(((1 / 2 : ℝ) • (v 0 + v 1)) - v 0) by
      ext i; simp; ring, norm_neg, sub_self,
    show (p 0 - p 1) / varrho = -(c * (g 1 - g 0)) by rw [← hvarrho, ← neg_div, neg_sub]]; ring

/-- Non-positivity of two-component Gibbs relaxation production for $\theta_\mu > 0$, $a \ge 0$,
and $c \le 1$. -/
theorem isothermalGibbsRelaxEntropyProd_nonpos {d : ℕ} {Tref θμ a c varrho eps : ℝ}
    (hT : Tref ≠ 0) (hθμ : 0 < θμ) (ha : 0 ≤ a) (hc : c ≤ 1) (p g : Fin 2 → ℝ)
    (v : Fin 2 → EuclideanSpace ℝ (Fin d)) (hvarrho : (p 1 - p 0) / varrho = c * (g 1 - g 0)) :
    isothermalRelaxEntropyProd Tref p g v
        (chemRelaxTwoCompSources θμ (a * (g 1 - g 0)) varrho eps ((1 / 2 : ℝ) • (v 0 + v 1))) ≤
      0 := by
  rw [isothermalGibbsRelaxEntropyProd_eq hT θμ a c varrho eps p g v hvarrho,
    show -θμ * a * (g 1 - g 0) ^ 2 * (1 - c) = -(θμ * a * (g 1 - g 0) ^ 2 * (1 - c)) by ring]
  exact neg_nonpos.2 (mul_nonneg (mul_nonneg (mul_nonneg hθμ.le ha) (sq_nonneg _))
    (sub_nonneg.2 hc))

/-- Exact formula and non-positivity for two-component Gibbs relaxation under the explicit closure
$\varrho = \frac{1}{c} \frac{p_2 - p_1}{g_2 - g_1}$, covering both $g_1 = g_2$ and $g_1 \ne g_2$. -/
theorem isothermalGibbsRelaxEntropyProd_of_varrho {d : ℕ} {Tref : ℝ} (hT : Tref ≠ 0)
    (θμ a c eps : ℝ) (hc0 : c ≠ 0) {p : Fin 2 → ℝ} (hp : p 1 ≠ p 0) (g : Fin 2 → ℝ)
    (v : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    let S := chemRelaxTwoCompSources θμ (a * (g 1 - g 0))
      ((1 / c) * ((p 1 - p 0) / (g 1 - g 0))) eps ((1 / 2 : ℝ) • (v 0 + v 1))
    isothermalRelaxEntropyProd Tref p g v S = -θμ * a * (g 1 - g 0) ^ 2 * (1 - c) ∧
      (0 < θμ → 0 ≤ a → c ≤ 1 → isothermalRelaxEntropyProd Tref p g v S ≤ 0) := by
  intro S
  suffices heq : isothermalRelaxEntropyProd Tref p g v S = -θμ * a * (g 1 - g 0) ^ 2 * (1 - c) from
    ⟨heq, fun hθ ha hc ↦ by
      rw [heq, show -θμ * a * (g 1 - g 0) ^ 2 * (1 - c) =
        -(θμ * a * (g 1 - g 0) ^ 2 * (1 - c)) by ring]
      exact neg_nonpos.2 (mul_nonneg (mul_nonneg (mul_nonneg hθ.le ha) (sq_nonneg _))
        (sub_nonneg.2 hc))⟩
  by_cases hg : g 1 = g 0
  · rw [isothermalGibbsRelaxEntropyProd_eq_general hT, hg]; ring
  · exact isothermalGibbsRelaxEntropyProd_eq hT θμ a c _ eps p g v
      (by have hp' := sub_ne_zero.2 hp; have hg' := sub_ne_zero.2 hg; field_simp [hc0, hp', hg'])

/-! ### Isothermal three-component chemical potential relaxation -/

/-- Exact phasic physical entropy productions for three-component chemical relaxation. -/
theorem isothermalPhasicEntropyProd_chemRelaxThreeComp {d : ℕ}
    (Tref θμ mdot varrho1 varrho2 eps1 eps2 : ℝ) (p g : Fin 3 → ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin d)) (vhat : EuclideanSpace ℝ (Fin d)) :
    let S := chemRelaxThreeCompSources θμ mdot varrho1 varrho2 eps1 eps2 vhat
    isothermalPhasicEntropyProd Tref p g v S 0 =
        θμ * mdot * (1 / Tref) * (eps1 - g 0 + p 0 / varrho1 + ‖vhat - v 0‖ ^ 2 / 2) ∧
      isothermalPhasicEntropyProd Tref p g v S 1 =
        -(θμ * mdot * (1 / Tref) * (eps2 - g 1 - p 1 / varrho2 + ‖vhat - v 1‖ ^ 2 / 2)) ∧
      isothermalPhasicEntropyProd Tref p g v S 2 =
        θμ * mdot * (1 / Tref) * (eps2 - eps1 - p 2 * (1 / varrho1 + 1 / varrho2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [isothermalPhasicEntropyProd_def, chemRelaxThreeCompSources_def]
  · simp only [Fin.val_zero, ↓reduceIte, inner_smul_right]
    rw [norm_sub_rev vhat (v 0), sq_norm_sub_eq_inner_expand (v 0) vhat]; ring
  · simp only [Fin.val_one, one_ne_zero, ↓reduceIte, inner_neg_right, inner_smul_right]
    rw [norm_sub_rev vhat (v 1), sq_norm_sub_eq_inner_expand (v 1) vhat]; ring
  · simp only [Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      mul_zero, add_zero, inner_zero_right, sub_zero]; ring

/-- General three-component mathematical entropy production $S_U^\mu$. -/
theorem isothermalThreeCompRelaxEntropyProd_eq_general {d : ℕ} {Tref : ℝ} (hT : Tref ≠ 0)
    (θμ mdot varrho1 varrho2 eps1 eps2 : ℝ) (p g : Fin 3 → ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin d)) (vhat : EuclideanSpace ℝ (Fin d)) :
    isothermalRelaxEntropyProd Tref p g v
        (chemRelaxThreeCompSources θμ mdot varrho1 varrho2 eps1 eps2 vhat) =
      -θμ * mdot * (g 1 - g 0 + (p 0 - p 2) / varrho1 + (p 1 - p 2) / varrho2 +
        (‖vhat - v 0‖ ^ 2 - ‖vhat - v 1‖ ^ 2) / 2) := by
  have h := isothermalPhasicEntropyProd_chemRelaxThreeComp Tref θμ mdot varrho1 varrho2 eps1 eps2
    p g v vhat
  rw [isothermalRelaxEntropyProd_def, Fin.sum_univ_three, h.1, h.2.1, h.2.2]; field_simp [hT]; ring

/-- Vapor chemical potential $\mu_1 = g_1 + (\gamma_1 - 1) c_{v,1} T_{\mathrm{ref}}
\ln\left(\frac{\alpha_1}{\alpha_1 + \alpha_3}\right)$ in the three-component mixture. -/
def chemPotentialVaporThreeComp (γ₁ cv₁ Tref g₁ α₁ α₃ : ℝ) : ℝ :=
  g₁ + (γ₁ - 1) * cv₁ * Tref * Real.log (α₁ / (α₁ + α₃))
/-- Unfolding equation for `chemPotentialVaporThreeComp`. -/
theorem chemPotentialVaporThreeComp_def (γ₁ cv₁ Tref g₁ α₁ α₃ : ℝ) :
    chemPotentialVaporThreeComp γ₁ cv₁ Tref g₁ α₁ α₃ =
      g₁ + (γ₁ - 1) * cv₁ * Tref * Real.log (α₁ / (α₁ + α₃)) := by rfl

/-- When the inert gas vanishes ($\alpha_3 = 0$), the vapor chemical potential reduces to $g_1$. -/
theorem chemPotentialVaporThreeComp_pure (γ₁ cv₁ Tref g₁ : ℝ) {α₁ α₃ : ℝ}
    (hα₃ : α₃ = 0) (hα₁ : α₁ ≠ 0) : chemPotentialVaporThreeComp γ₁ cv₁ Tref g₁ α₁ α₃ = g₁ := by
  rw [chemPotentialVaporThreeComp_def, hα₃, add_zero, div_self hα₁, Real.log_one]; ring

/-- At $p_1 = p_3 > 0$, `chemPotentialVaporThreeComp` agrees with `idealGasMixtureChemPotential`. -/
theorem chemPotentialVaporThreeComp_eq_idealGasMixture (sg₁ sg₃ : StiffenedGasParams)
    {α₁ ρ₁ α₃ ρ₃ : ℝ} (hp : isothermalPressure sg₁ ρ₁ = isothermalPressure sg₃ ρ₃)
    (hp_pos : 0 < isothermalPressure sg₁ ρ₁) :
    chemPotentialVaporThreeComp sg₁.gamma sg₁.cv sg₁.Tref (isothermalGibbsFreeEnergy sg₁ ρ₁)
        α₁ α₃ = idealGasMixtureChemPotential sg₁ sg₃ α₁ ρ₁ α₃ ρ₃ := by
  rw [chemPotentialVaporThreeComp_def, idealGasMixtureChemPotential_def, ← hp, ← add_mul,
    mul_div_mul_right _ _ hp_pos.ne']

/-- Mixture entropy $S_M = -\sum_{k=1,3} \alpha_k \rho_k (\gamma_k - 1) c_{v,k}
\ln\left(\frac{\alpha_k}{\alpha_1 + \alpha_3}\right)$ of the vapor–inert gas phase. -/
def mixtureEntropyThreeComp (γ₁ cv₁ γ₃ cv₃ α₁ ρ₁ α₃ ρ₃ : ℝ) : ℝ :=
  -(α₁ * ρ₁ * (γ₁ - 1) * cv₁ * Real.log (α₁ / (α₁ + α₃))) -
    α₃ * ρ₃ * (γ₃ - 1) * cv₃ * Real.log (α₃ / (α₁ + α₃))
/-- Unfolding equation for `mixtureEntropyThreeComp`. -/
theorem mixtureEntropyThreeComp_def (γ₁ cv₁ γ₃ cv₃ α₁ ρ₁ α₃ ρ₃ : ℝ) :
    mixtureEntropyThreeComp γ₁ cv₁ γ₃ cv₃ α₁ ρ₁ α₃ ρ₃ =
      -(α₁ * ρ₁ * (γ₁ - 1) * cv₁ * Real.log (α₁ / (α₁ + α₃))) -
        α₃ * ρ₃ * (γ₃ - 1) * cv₃ * Real.log (α₃ / (α₁ + α₃)) := by rfl

/-- Relaxation production $S_{S_M}^\mu = -\dot{m} \theta_\mu (\gamma_1 - 1) c_{v,1}
\ln\left(\frac{\alpha_1}{\alpha_1 + \alpha_3}\right)$ of the mixture entropy $S_M$. -/
def mixtureEntropyThreeCompProd (γ₁ cv₁ θμ mdot α₁ α₃ : ℝ) : ℝ :=
  -mdot * θμ * (γ₁ - 1) * cv₁ * Real.log (α₁ / (α₁ + α₃))
/-- Unfolding equation for `mixtureEntropyThreeCompProd`. -/
theorem mixtureEntropyThreeCompProd_def (γ₁ cv₁ θμ mdot α₁ α₃ : ℝ) :
    mixtureEntropyThreeCompProd γ₁ cv₁ θμ mdot α₁ α₃ =
      -mdot * θμ * (γ₁ - 1) * cv₁ * Real.log (α₁ / (α₁ + α₃)) := by rfl

/-- Derivative consistency: varying $\alpha_1 \rho_1$ at rate $\theta_\mu \dot{m}$ at constant
$\alpha_3 \rho_3$ and equal ideal-gas pressures yields $\frac{d S_M}{dt} = S_{S_M}^\mu$. -/
theorem hasDerivAt_mixtureEntropyThreeComp_mass {γ₁ cv₁ γ₃ cv₃ θμ mdot m₃ t₀ : ℝ}
    {α₁ ρ₁ α₃ ρ₃ : ℝ → ℝ} (hR₁ : 0 < (γ₁ - 1) * cv₁) (hR₃ : 0 < (γ₃ - 1) * cv₃)
    (hpos : ∀ᶠ t in 𝓝 t₀, 0 < α₁ t ∧ 0 < α₃ t ∧ 0 < ρ₁ t ∧ 0 < ρ₃ t ∧
      (γ₁ - 1) * cv₁ * ρ₁ t = (γ₃ - 1) * cv₃ * ρ₃ t ∧ α₃ t * ρ₃ t = m₃)
    (hm₁ : HasDerivAt (fun t ↦ α₁ t * ρ₁ t) (θμ * mdot) t₀) :
    HasDerivAt (fun t ↦ mixtureEntropyThreeComp γ₁ cv₁ γ₃ cv₃ (α₁ t) (ρ₁ t) (α₃ t) (ρ₃ t))
      (mixtureEntropyThreeCompProd γ₁ cv₁ θμ mdot (α₁ t₀) (α₃ t₀)) t₀ := by
  set R₁ := (γ₁ - 1) * cv₁; set R₃ := (γ₃ - 1) * cv₃; set n₃ := R₃ * m₃
  set n₁ : ℝ → ℝ := fun t ↦ R₁ * (α₁ t * ρ₁ t); have ht₀ := hpos.self_of_nhds
  have hn₃ : 0 < n₃ := by dsimp only [n₃]; rw [← ht₀.2.2.2.2.2]; exact mul_pos hR₃
                            (mul_pos ht₀.2.1 ht₀.2.2.2.1)
  have hn₁ : 0 < n₁ t₀ := mul_pos hR₁ (mul_pos ht₀.1 ht₀.2.2.1)
  have hsum : 0 < n₁ t₀ + n₃ := add_pos hn₁ hn₃
  let F : ℝ → ℝ := fun x ↦ -(x * Real.log x) - n₃ * Real.log n₃ + (x + n₃) * Real.log (x + n₃)
  have hF : HasDerivAt F (-Real.log (n₁ t₀ / (n₁ t₀ + n₃))) (n₁ t₀) := by
    have ha : HasDerivAt (· + n₃) 1 (n₁ t₀) := (hasDerivAt_id (n₁ t₀)).add_const n₃
    exact ((((hasDerivAt_id (n₁ t₀)).mul (Real.hasDerivAt_log hn₁.ne')).neg.sub_const
      (n₃ * Real.log n₃)).add (ha.mul (ha.log hsum.ne'))).congr_deriv (by
        rw [Real.log_div hn₁.ne' hsum.ne']; simp only [id_eq]; field_simp [hn₁.ne', hsum.ne']; ring)
  have hratio : ∀ t, 0 < ρ₁ t → R₁ * ρ₁ t = R₃ * ρ₃ t → α₃ t * ρ₃ t = m₃ →
      n₁ t / (n₁ t + n₃) = α₁ t / (α₁ t + α₃ t) ∧ n₃ / (n₁ t + n₃) = α₃ t / (α₁ t + α₃ t) :=
    fun t hρ₁ heq hm₃ ↦ by
      rw [show n₁ t = α₁ t * (R₁ * ρ₁ t) by simp only [n₁]; ring, show n₃ = α₃ t * (R₁ * ρ₁ t) by
        dsimp only [n₃]; rw [← hm₃, show R₃ * (α₃ t * ρ₃ t) = α₃ t * (R₃ * ρ₃ t) by ring, ← heq],
        ← add_mul, mul_div_mul_right _ _ (mul_pos hR₁ hρ₁).ne',
        mul_div_mul_right _ _ (mul_pos hR₁ hρ₁).ne']; exact ⟨rfl, rfl⟩
  have hev : (fun t ↦ mixtureEntropyThreeComp γ₁ cv₁ γ₃ cv₃ (α₁ t) (ρ₁ t) (α₃ t) (ρ₃ t)) =ᶠ[𝓝 t₀]
      fun t ↦ F (n₁ t) := by
    filter_upwards [hpos] with t ht; have hr := hratio t ht.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
    have hx : 0 < n₁ t := mul_pos hR₁ (mul_pos ht.1 ht.2.2.1)
    rw [mixtureEntropyThreeComp_def, ← hr.1, ← hr.2, Real.log_div hx.ne' (add_pos hx hn₃).ne',
      Real.log_div hn₃.ne' (add_pos hx hn₃).ne',
      show α₁ t * ρ₁ t * (γ₁ - 1) * cv₁ = n₁ t by simp only [n₁, R₁]; ring,
      show α₃ t * ρ₃ t * (γ₃ - 1) * cv₃ = n₃ by dsimp only [n₃, R₃]; rw [← ht.2.2.2.2.2]; ring]
    simp only [F]; ring
  refine ((hF.comp t₀ (hm₁.const_mul R₁)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [mixtureEntropyThreeCompProd_def, (hratio t₀ ht₀.2.2.1 ht₀.2.2.2.2.1 ht₀.2.2.2.2.2).1]
  simp only [R₁]; ring

/-- Total production $S_U^\mu - T_{\mathrm{ref}} S_{S_M}^\mu$ for three-component chemical
relaxation in a homogeneous mixture. -/
theorem isothermalThreeCompChemEntropyProd_eq {d : ℕ} {Tref : ℝ} (hT : Tref ≠ 0)
    (γ₁ cv₁ θμ a varrho1 varrho2 eps1 eps2 α₁ α₃ : ℝ) {p : Fin 3 → ℝ} (g : Fin 3 → ℝ)
    {v : Fin 3 → EuclideanSpace ℝ (Fin d)} (vhat : EuclideanSpace ℝ (Fin d))
    (hp : p 0 = p 2 ∧ p 1 = p 2) (hv : v 0 = v 1) :
    let μ₁ := chemPotentialVaporThreeComp γ₁ cv₁ Tref (g 0) α₁ α₃; let mdot := a * (g 1 - μ₁)
    isothermalRelaxEntropyProd Tref p g v
        (chemRelaxThreeCompSources θμ mdot varrho1 varrho2 eps1 eps2 vhat) -
      Tref * mixtureEntropyThreeCompProd γ₁ cv₁ θμ mdot α₁ α₃ = -θμ * a * (g 1 - μ₁) ^ 2 := by
  intro μ₁ mdot; rw [isothermalThreeCompRelaxEntropyProd_eq_general hT, hp.1, hp.2, hv,
    mixtureEntropyThreeCompProd_def,
    show g 1 - g 0 = (g 1 - μ₁) + (γ₁ - 1) * cv₁ * Tref * Real.log (α₁ / (α₁ + α₃)) by
      simp only [μ₁, chemPotentialVaporThreeComp_def]; ring]; simp only [mdot]; ring

/-- Non-positivity $S_U^\mu - T_{\mathrm{ref}} S_{S_M}^\mu \le 0$ for three-component chemical
potential relaxation when $\theta_\mu > 0$, $a \ge 0$, and $T_{\mathrm{ref}} > 0$. -/
theorem isothermalThreeCompChemEntropyProd_nonpos {d : ℕ}
    {Tref γ₁ cv₁ θμ a varrho1 varrho2 eps1 eps2 α₁ α₃ : ℝ}
    (hT : 0 < Tref) (hθμ : 0 < θμ) (ha : 0 ≤ a) {p : Fin 3 → ℝ} (g : Fin 3 → ℝ)
    {v : Fin 3 → EuclideanSpace ℝ (Fin d)} (vhat : EuclideanSpace ℝ (Fin d))
    (hp : p 0 = p 2 ∧ p 1 = p 2) (hv : v 0 = v 1) :
    let μ₁ := chemPotentialVaporThreeComp γ₁ cv₁ Tref (g 0) α₁ α₃; let mdot := a * (g 1 - μ₁)
    isothermalRelaxEntropyProd Tref p g v
        (chemRelaxThreeCompSources θμ mdot varrho1 varrho2 eps1 eps2 vhat) -
      Tref * mixtureEntropyThreeCompProd γ₁ cv₁ θμ mdot α₁ α₃ ≤ 0 := by
  intro μ₁ mdot; rw [isothermalThreeCompChemEntropyProd_eq hT.ne' γ₁ cv₁ θμ a varrho1 varrho2
    eps1 eps2 α₁ α₃ g vhat hp hv]; nlinarith [mul_nonneg hθμ.le ha, sq_nonneg (g 1 - μ₁)]

/-! ### Isentropic Hérard pressure and velocity relaxation -/

/-- Isentropic phasic energy production $\bar{S}_{\alpha\rho E, k}$ due to relaxation sources. -/
def isentropicPhasicEnergyProd {K d : ℕ} (e p ρ : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (S : RelaxationSources K d) (k : Fin K) : ℝ :=
  (e k + p k / ρ k - ‖v k‖ ^ 2 / 2) * S.sourceMass k - p k * S.sourceAlpha k +
    inner ℝ (v k) (S.sourceMomentum k)
/-- Unfolding equation for `isentropicPhasicEnergyProd`. -/
theorem isentropicPhasicEnergyProd_def {K d : ℕ} (e p ρ : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (S : RelaxationSources K d) (k : Fin K) :
    isentropicPhasicEnergyProd e p ρ v S k =
      (e k + p k / ρ k - ‖v k‖ ^ 2 / 2) * S.sourceMass k - p k * S.sourceAlpha k +
        inner ℝ (v k) (S.sourceMomentum k) := by rfl

/-- Hérard pressure production $S_U^p = \sum_k (-\theta_p p_k \sum_l d_{k,l} (p_k - p_l))$. -/
def isentropicHerardPressureEntropyProd {K : ℕ} (θp : ℝ)
    (dCoeff : Fin K → Fin K → ℝ) (p : Fin K → ℝ) : ℝ :=
  ∑ k, -θp * p k * ∑ l, dCoeff k l * (p k - p l)
/-- Unfolding equation for `isentropicHerardPressureEntropyProd`. -/
theorem isentropicHerardPressureEntropyProd_def {K : ℕ} (θp : ℝ)
    (dCoeff : Fin K → Fin K → ℝ) (p : Fin K → ℝ) :
    isentropicHerardPressureEntropyProd θp dCoeff p =
      ∑ k, -θp * p k * ∑ l, dCoeff k l * (p k - p l) := by rfl

/-- Hérard velocity-relaxation production
$S_U^v = \sum_k (-\theta_v \sum_l e_{k,l} \mathbf{v}_k \cdot (\mathbf{v}_k - \mathbf{v}_l))$. -/
def isentropicHerardVelocityEntropyProd {K d : ℕ} (θv : ℝ)
    (eCoeff : Fin K → Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k, -θv * ∑ l, eCoeff k l * inner ℝ (v k) (v k - v l)
/-- Unfolding equation for `isentropicHerardVelocityEntropyProd`. -/
theorem isentropicHerardVelocityEntropyProd_def {K d : ℕ} (θv : ℝ)
    (eCoeff : Fin K → Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    isentropicHerardVelocityEntropyProd θv eCoeff v =
      ∑ k, -θv * ∑ l, eCoeff k l * inner ℝ (v k) (v k - v l) := by rfl

private theorem sum_symm_inner_diff {K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : Fin K → Fin K → ℝ} (hw : ∀ k l, k ≠ l → w k l = w l k)
    (x : Fin K → E) : (∑ k, ∑ l, w k l * inner ℝ (x k) (x k - x l)) =
      (1 / 2) * ∑ k, ∑ l, w k l * ‖x k - x l‖ ^ 2 := by
  have hswap : (∑ k, ∑ l, w k l * inner ℝ (x k) (x k - x l)) =
      ∑ k, ∑ l, -(w k l * inner ℝ (x l) (x k - x l)) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      if h : k = l then by subst h; simp
      else by rw [hw l k (Ne.symm h), ← neg_sub (x k) (x l), inner_neg_right]; ring
  have h2 : 2 * (∑ k, ∑ l, w k l * inner ℝ (x k) (x k - x l)) =
      ∑ k, ∑ l, w k l * ‖x k - x l‖ ^ 2 := by
    rw [two_mul]; nth_rw 2 [hswap]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [← real_inner_self_eq_norm_sq (x k - x l), inner_sub_left]; ring
  linarith

private theorem sum_symm_eq_two_mul_triangle {K : ℕ} {f : Fin K → Fin K → ℝ}
    (hsymm : ∀ k l, f k l = f l k) (hdiag : ∀ k, f k k = 0) :
    (∑ k, ∑ l, f k l) = 2 * ∑ k, ∑ l ∈ Finset.univ.filter (· < k), f k l := by
  have hsplit : ∀ k : Fin K, (∑ l, f k l) = (∑ l ∈ Finset.univ.filter (· < k), f k l) +
      ∑ l ∈ Finset.univ.filter (k < ·), f k l := fun k ↦ by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rcases lt_trichotomy l k with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [hdiag]
    · simp [h, not_lt.2 h.le]
  have hswap : (∑ k, ∑ l ∈ Finset.univ.filter (k < ·), f k l) =
      ∑ k, ∑ l ∈ Finset.univ.filter (· < k), f k l := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hsymm l k]
  simp_rw [hsplit, Finset.sum_add_distrib]; rw [hswap, two_mul]

private theorem double_sum_nonneg_eq_zero_iff {K : ℕ} {c q : Fin K → Fin K → ℝ}
    (hc : ∀ k l, k ≠ l → 0 < c k l) (hq0 : ∀ k, q k k = 0) (hqnn : ∀ k l, 0 ≤ q k l) :
    (∑ k, ∑ l, c k l * q k l) = 0 ↔ ∀ k l, q k l = 0 := by
  have hnn : ∀ k l : Fin K, 0 ≤ c k l * q k l := fun k l ↦
    if h : k = l then by subst h; rw [hq0, mul_zero] else mul_nonneg (hc k l h).le (hqnn k l)
  refine ⟨fun h0 k l ↦ if h : k = l then by subst h; exact hq0 k else ?_,
    fun hq ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by rw [hq k l, mul_zero]⟩
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ Finset.sum_nonneg fun s _ ↦
    hnn r s)).1 h0 k (Finset.mem_univ k)
  exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hnn k s).1 hk0 l
    (Finset.mem_univ l))).resolve_left (hc k l h).ne'

/-- Summed isentropic phasic energy production for Hérard pressure relaxation. -/
theorem sum_isentropicPhasicEnergyProd_herardPressure {K d : ℕ} (θp : ℝ)
    (dCoeff eCoeff : Fin K → Fin K → ℝ) (e p ρ : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∑ k, isentropicPhasicEnergyProd e p ρ v
        (herardMechanicalRelaxSources θp 0 dCoeff eCoeff p v) k =
      isentropicHerardPressureEntropyProd θp dCoeff p := by
  rw [isentropicHerardPressureEntropyProd_def]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [isentropicPhasicEnergyProd_def, herardMechanicalRelaxSources_def]
    simp only [mul_zero, zero_smul, inner_zero_right, add_zero, zero_sub]; ring

/-- Double-sum formula $S_U^p = -\frac{1}{2} \theta_p \sum_{k,l} d_{k,l} (p_k - p_l)^2$. -/
theorem isentropicHerardPressureEntropyProd_eq {K : ℕ} (θp : ℝ)
    {dCoeff : Fin K → Fin K → ℝ} (hd : ∀ k l, k ≠ l → dCoeff k l = dCoeff l k) (p : Fin K → ℝ) :
    isentropicHerardPressureEntropyProd θp dCoeff p =
      -(1 / 2) * θp * ∑ k, ∑ l, dCoeff k l * (p k - p l) ^ 2 := by
  rw [isentropicHerardPressureEntropyProd_def,
    show (∑ k : Fin K, -θp * p k * ∑ l : Fin K, dCoeff k l * (p k - p l)) =
        -θp * ∑ k : Fin K, ∑ l : Fin K, dCoeff k l * inner ℝ (p k) (p k - p l) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
          rw [RCLike.inner_apply, conj_trivial]; ring,
    sum_symm_inner_diff hd p]; simp only [Real.norm_eq_abs, sq_abs]; ring

/-- Triangular-sum formula $S_U^p = -\theta_p \sum_k \sum_{l < k} d_{k,l} (p_k - p_l)^2$. -/
theorem isentropicHerardPressureEntropyProd_eq_triangle {K : ℕ} (θp : ℝ)
    {dCoeff : Fin K → Fin K → ℝ} (hd : ∀ k l, k ≠ l → dCoeff k l = dCoeff l k) (p : Fin K → ℝ) :
    isentropicHerardPressureEntropyProd θp dCoeff p =
      -θp * ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (· < k), dCoeff k l * (p k - p l) ^ 2 := by
  rw [isentropicHerardPressureEntropyProd_eq θp hd p,
    sum_symm_eq_two_mul_triangle (f := fun k l : Fin K ↦ dCoeff k l * (p k - p l) ^ 2)
      (fun k l ↦ if h : k = l then by subst h; rfl else by rw [hd k l h]; ring)
      (fun _ ↦ by ring)]; ring

/-- Non-positivity of Hérard pressure relaxation for $\theta_p \ge 0$, $d_{k,l} = d_{l,k} \ge 0$. -/
theorem isentropicHerardPressureEntropyProd_nonpos {K : ℕ} {θp : ℝ} (hθp : 0 ≤ θp)
    {dCoeff : Fin K → Fin K → ℝ} (hd : ∀ k l, k ≠ l → 0 ≤ dCoeff k l ∧ dCoeff k l = dCoeff l k)
    (p : Fin K → ℝ) : isentropicHerardPressureEntropyProd θp dCoeff p ≤ 0 := by
  rw [isentropicHerardPressureEntropyProd_eq θp (fun k l h ↦ (hd k l h).2) p]
  nlinarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ Finset.sum_nonneg (s := Finset.univ)
    fun l _ ↦ if h : k = l then by subst h; simp
      else mul_nonneg (hd k l h).1 (sq_nonneg (p k - p l))]

/-- Equilibrium of Hérard pressure relaxation for $\theta_p > 0$, $d_{k,l} = d_{l,k} > 0$. -/
theorem isentropicHerardPressureEntropyProd_eq_zero_iff {K : ℕ} {θp : ℝ} (hθp : 0 < θp)
    {dCoeff : Fin K → Fin K → ℝ} (hd : ∀ k l, k ≠ l → 0 < dCoeff k l ∧ dCoeff k l = dCoeff l k)
    (p : Fin K → ℝ) : isentropicHerardPressureEntropyProd θp dCoeff p = 0 ↔ ∀ k l, p k = p l := by
  rw [isentropicHerardPressureEntropyProd_eq θp (fun k l h ↦ (hd k l h).2) p, mul_eq_zero,
    or_iff_right (by linarith), double_sum_nonneg_eq_zero_iff (fun k l h ↦ (hd k l h).1)
      (fun _ ↦ by ring) (fun _ _ ↦ sq_nonneg _)]; simp only [sq_eq_zero_iff, sub_eq_zero]

/-- Specialization of isentropic pressure relaxation to `pressureRelaxSources`. -/
theorem isentropicPressureEntropyProd_eq {K d : ℕ} (θp : ℝ) {α p : Fin K → ℝ}
    (hα : ∑ k, α k = 1) (e ρ : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∑ k, isentropicPhasicEnergyProd e p ρ v (pressureRelaxSources θp α p) k =
      isentropicHerardPressureEntropyProd θp (fun k l ↦ α k * α l) p := by
  have heq := pressureRelaxSources_eq_herard (d := d) θp (p := p) hα (fun _ _ ↦ 0) v
  rw [← sum_isentropicPhasicEnergyProd_herardPressure θp (fun k l ↦ α k * α l) (fun _ _ ↦ 0) e p ρ]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [isentropicPhasicEnergyProd_def, isentropicPhasicEnergyProd_def, heq.1, heq.2.1, heq.2.2]

/-- Non-positivity of isentropic pressure relaxation for `pressureRelaxSources`. -/
theorem isentropicPressureEntropyProd_nonpos {K d : ℕ} {θp : ℝ} (hθp : 0 ≤ θp)
    {α p : Fin K → ℝ} (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∑ k, α k = 1)
    (e ρ : Fin K → ℝ) (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∑ k, isentropicPhasicEnergyProd e p ρ v (pressureRelaxSources θp α p) k ≤ 0 := by
  rw [isentropicPressureEntropyProd_eq θp hα1 e ρ v]
  exact isentropicHerardPressureEntropyProd_nonpos hθp
    (fun k l _ ↦ ⟨mul_nonneg (hα0 k) (hα0 l), mul_comm (α k) (α l)⟩) p

/-- Summed isentropic phasic energy production for Hérard velocity relaxation. -/
theorem sum_isentropicPhasicEnergyProd_herardVelocity {K d : ℕ} (θv : ℝ)
    (dCoeff eCoeff : Fin K → Fin K → ℝ) (e p ρ : Fin K → ℝ)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∑ k, isentropicPhasicEnergyProd e p ρ v
        (herardMechanicalRelaxSources 0 θv dCoeff eCoeff p v) k =
      isentropicHerardVelocityEntropyProd θv eCoeff v := by
  rw [isentropicHerardVelocityEntropyProd_def]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [isentropicPhasicEnergyProd_def, herardMechanicalRelaxSources_def]
    simp only [zero_mul, mul_zero, sub_self, zero_add, inner_smul_right, inner_sum]
    simp_rw [show ∀ l : Fin K, eCoeff k l * inner ℝ (v k) (v l - v k) =
        -(eCoeff k l * inner ℝ (v k) (v k - v l)) from fun l ↦ by
          rw [← neg_sub (v k) (v l), inner_neg_right]; ring, Finset.sum_neg_distrib]; ring

/-- Symmetric double-sum formula for `isentropicHerardVelocityEntropyProd`. -/
theorem isentropicHerardVelocityEntropyProd_eq {K d : ℕ} (θv : ℝ)
    {eCoeff : Fin K → Fin K → ℝ} (he : ∀ k l, k ≠ l → eCoeff k l = eCoeff l k)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    isentropicHerardVelocityEntropyProd θv eCoeff v =
      -(1 / 2) * θv * ∑ k, ∑ l, eCoeff k l * ‖v k - v l‖ ^ 2 := by
  rw [isentropicHerardVelocityEntropyProd_def, ← Finset.mul_sum, sum_symm_inner_diff he v]; ring

/-- Upper-triangular sum formula for `isentropicHerardVelocityEntropyProd`. -/
theorem isentropicHerardVelocityEntropyProd_eq_triangle {K d : ℕ} (θv : ℝ)
    {eCoeff : Fin K → Fin K → ℝ} (he : ∀ k l, k ≠ l → eCoeff k l = eCoeff l k)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    isentropicHerardVelocityEntropyProd θv eCoeff v =
      -θv * ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (· < k), eCoeff k l * ‖v k - v l‖ ^ 2 := by
  rw [isentropicHerardVelocityEntropyProd_eq θv he v,
    sum_symm_eq_two_mul_triangle (f := fun k l : Fin K ↦ eCoeff k l * ‖v k - v l‖ ^ 2)
      (fun k l ↦ if h : k = l then by subst h; rfl else by rw [he k l h, norm_sub_rev])
      (fun _ ↦ by simp)]; ring

/-- Non-positivity of Hérard velocity relaxation for $\theta_v \ge 0$, $e_{k,l} = e_{l,k} \ge 0$. -/
theorem isentropicHerardVelocityEntropyProd_nonpos {K d : ℕ} {θv : ℝ} (hθv : 0 ≤ θv)
    {eCoeff : Fin K → Fin K → ℝ} (he : ∀ k l, k ≠ l → 0 ≤ eCoeff k l ∧ eCoeff k l = eCoeff l k)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    isentropicHerardVelocityEntropyProd θv eCoeff v ≤ 0 := by
  rw [isentropicHerardVelocityEntropyProd_eq θv (fun k l h ↦ (he k l h).2) v]
  nlinarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ Finset.sum_nonneg (s := Finset.univ)
    fun l _ ↦ if h : k = l then by subst h; simp
      else mul_nonneg (he k l h).1 (sq_nonneg ‖v k - v l‖)]

/-- Equilibrium of Hérard velocity relaxation for $\theta_v > 0$, $e_{k,l} = e_{l,k} > 0$. -/
theorem isentropicHerardVelocityEntropyProd_eq_zero_iff {K d : ℕ} {θv : ℝ} (hθv : 0 < θv)
    {eCoeff : Fin K → Fin K → ℝ} (he : ∀ k l, k ≠ l → 0 < eCoeff k l ∧ eCoeff k l = eCoeff l k)
    (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    isentropicHerardVelocityEntropyProd θv eCoeff v = 0 ↔ ∀ k l, v k = v l := by
  rw [isentropicHerardVelocityEntropyProd_eq θv (fun k l h ↦ (he k l h).2) v, mul_eq_zero,
    or_iff_right (by linarith), double_sum_nonneg_eq_zero_iff (fun k l h ↦ (he k l h).1)
      (fun _ ↦ by simp) (fun _ _ ↦ sq_nonneg _)]
  simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Specialization of isentropic velocity relaxation to `velocityRelaxSources`. -/
theorem isentropicVelocityEntropyProd_eq {K d : ℕ} (θv : ℝ) {w : PrimitiveState K d}
    (hρ : mixtureDensity w ≠ 0) (e p : Fin K → ℝ) :
    ∑ k, isentropicPhasicEnergyProd e p w.rho w.vel (velocityRelaxSources θv w) k =
      isentropicHerardVelocityEntropyProd θv
        (fun k l ↦ (w.alpha k * w.rho k) * (w.alpha l * w.rho l) / mixtureDensity w) w.vel := by
  have heq := velocityRelaxSources_eq_herard θv hρ (fun _ _ ↦ 0) p
  rw [← sum_isentropicPhasicEnergyProd_herardVelocity θv (fun _ _ ↦ 0)
    (fun k l ↦ (w.alpha k * w.rho k) * (w.alpha l * w.rho l) / mixtureDensity w) e p w.rho w.vel]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [isentropicPhasicEnergyProd_def, isentropicPhasicEnergyProd_def, heq.1, heq.2.1, heq.2.2]

/-- Non-positivity of isentropic velocity relaxation for `velocityRelaxSources`. -/
theorem isentropicVelocityEntropyProd_nonpos {K d : ℕ} {θv : ℝ} (hθv : 0 ≤ θv)
    {w : PrimitiveState K d} (hα : ∀ k, 0 ≤ w.alpha k) (hρ : ∀ k, 0 ≤ w.rho k)
    (hρ_pos : 0 < mixtureDensity w) (e p : Fin K → ℝ) :
    ∑ k, isentropicPhasicEnergyProd e p w.rho w.vel (velocityRelaxSources θv w) k ≤ 0 := by
  rw [isentropicVelocityEntropyProd_eq θv hρ_pos.ne' e p]
  exact isentropicHerardVelocityEntropyProd_nonpos hθv
    (fun k l _ ↦ ⟨div_nonneg (mul_nonneg (mul_nonneg (hα k) (hρ k)) (mul_nonneg (hα l) (hρ l)))
      hρ_pos.le, by ring⟩) w.vel

end Papers.arxiv_2407_06919
