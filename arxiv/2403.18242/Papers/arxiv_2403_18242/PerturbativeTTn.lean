module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Cian Luke
   Martin, Gabriele Tartaglino-Mazzucchelli, "Flows in the Space of Interacting Chiral Boson
   Theories", arXiv:2403.18242 (v3), https://arxiv.org/abs/2403.18242, DOI:
   https://doi.org/10.1103/PhysRevD.110.046005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18242.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Perturbative $\TT^n$ Deformed Actions (`arXiv:2403.18242`, Appendix A)

Formalization of Appendix A of `arXiv:2403.18242v3` under standard Lean axioms: general $\TT^n$
operator and specializations, vielbein metric/mixed stress tensor, recursive ODE uniqueness,
Fréchet derivative of vielbein scalar densities, all five examples, and general $f(z, x)$ flows.
-/

public section

open Matrix
open scoped ContDiff Topology

namespace Papers.arxiv_2403_18242

/-! ### 1. General $\TT^n$ Operator, Vielbein Metric, Mixed Stress Tensor, and Flow ODE -/

/-- General 2D stress-tensor operator
$\TT^n = c_1 (c_2 (T^\alpha{}_\alpha)^2 + c_3 T^{\alpha\beta} T_{\alpha\beta})^n + c_4$. -/
noncomputable def opTTn (c1 c2 c3 c4 n : ℝ) (T gInv : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  c1 * (c2 * (gInv * T).trace ^ 2 + c3 * (gInv * T * gInv * T).trace) ^ n + c4
theorem opTTn_def : opTTn = fun c1 c2 c3 c4 n T gInv ↦ c1 * (c2 * (gInv * T).trace ^ 2 +
    c3 * (gInv * T * gInv * T).trace) ^ n + c4 := by unfold opTTn; rfl
@[simp] theorem opTTn_apply (c1 c2 c3 c4 n : ℝ) (T gInv : Matrix (Fin 2) (Fin 2) ℝ) :
    opTTn c1 c2 c3 c4 n T gInv = c1 * (c2 * (gInv * T).trace ^ 2 +
      c3 * (gInv * T * gInv * T).trace) ^ n + c4 := by rw [opTTn_def]
/-- Specialization $(1, -1/4, 1/2, 0, 1/2)$ recovers `opRootTT`. -/
theorem opTTn_rootTT_eq (T gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (hnonneg : 0 ≤ (gInv * T * gInv * T).trace - (gInv * T).trace ^ 2 / 2) :
    opTTn 1 (-1 / 4) (1 / 2) 0 (1 / 2) T gInv = opRootTT T gInv := by
  rw [opTTn_apply, opRootTT_def, one_mul, add_zero, ← Real.sqrt_eq_rpow, ← Real.sqrt_div hnonneg]
  congr 1; ring
/-- Specialization $(-1, -1/2, 1/2, 0, 1)$ gives $-2\,\mathcal{O}_{\TT}$, while
$(1/4, -1, 1, 0, 1)$ equals `opTTbar`. -/
theorem opTTn_ttbar_eq (T gInv : Matrix (Fin 2) (Fin 2) ℝ) :
    opTTn (-1) (-1 / 2) (1 / 2) 0 1 T gInv = -2 * opTTbar T gInv ∧
      opTTn (1 / 4) (-1) 1 0 1 T gInv = opTTbar T gInv := by
  simp only [opTTn_apply, opTTbar_def, Real.rpow_one, add_zero]; constructor <;> ring
/-- Specialization $(1/2, -1/2, 1/2, 0, 1/3)$ defines $\TT^{1/3}$ on the real cube-root branch
$2\,\mathcal{O}_{\TT} \ge 0$. -/
theorem opTTn_oneThird_eq (T gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (hnonneg : 0 ≤ 2 * opTTbar T gInv) :
    opTTn (1 / 2) (-1 / 2) (1 / 2) 0 (1 / 3) T gInv =
      (1 / 2 : ℝ) * (2 * opTTbar T gInv) ^ (1 / 3 : ℝ) ∧
    (opTTn (1 / 2) (-1 / 2) (1 / 2) 0 (1 / 3) T gInv) ^ 3 = (1 / 4 : ℝ) * opTTbar T gInv := by
  have h1 : opTTn (1 / 2) (-1 / 2) (1 / 2) 0 (1 / 3) T gInv =
      (1 / 2 : ℝ) * (2 * opTTbar T gInv) ^ (1 / 3 : ℝ) := by
    rw [opTTn_apply, opTTbar_def, add_zero]; congr 2; ring
  refine ⟨h1, ?_⟩
  rw [h1, mul_pow, ← Real.rpow_natCast ((2 * opTTbar T gInv) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul hnonneg, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  ring
/-- General 2D stress-tensor operator $f(T^\alpha{}_\alpha, T^{\alpha\beta} T_{\alpha\beta})$. -/
noncomputable def opTTf (f : ℝ → ℝ → ℝ) (T gInv : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  f (gInv * T).trace (gInv * T * gInv * T).trace
theorem opTTf_def : opTTf = fun f T gInv ↦ f (gInv * T).trace (gInv * T * gInv * T).trace := by
  unfold opTTf; rfl
@[simp] theorem opTTf_apply (f : ℝ → ℝ → ℝ) (T gInv : Matrix (Fin 2) (Fin 2) ℝ) :
    opTTf f T gInv = f (gInv * T).trace (gInv * T * gInv * T).trace := by rw [opTTf_def]
/-- `opTTn` is the power-law specialization $f(z, x) = c_1 (c_2 z^2 + c_3 x)^n + c_4$ of
`opTTf`. -/
theorem opTTn_eq_opTTf (c1 c2 c3 c4 n : ℝ) (T gInv : Matrix (Fin 2) (Fin 2) ℝ) :
    opTTn c1 c2 c3 c4 n T gInv =
      opTTf (fun z x ↦ c1 * (c2 * z ^ 2 + c3 * x) ^ n + c4) T gInv := by
  simp only [opTTn_apply, opTTf_apply]
/-- Spacetime metric $g_{\alpha\beta} = E^a{}_\alpha E^b{}_\beta \eta_{ab}$. -/
def metricOfVielbein (η E : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Eᵀ * η * E
theorem metricOfVielbein_def : metricOfVielbein = fun η E ↦ Eᵀ * η * E := by
  unfold metricOfVielbein; rfl
@[simp] theorem metricOfVielbein_apply (η E : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) :
    metricOfVielbein η E α β = (Eᵀ * η * E) α β := by rw [metricOfVielbein_def]
/-- Explicit component formula for the Lorentzian vielbein metric. -/
theorem metricOfVielbein_lor_eq (E : Matrix (Fin 2) (Fin 2) ℝ) :
    metricOfVielbein lightConeMetricLor E = Matrix.of
      ![![-(2 * E 0 0 * E 1 0), -(E 0 0 * E 1 1 + E 1 0 * E 0 1)],
        ![-(E 0 0 * E 1 1 + E 1 0 * E 0 1), -(2 * E 0 1 * E 1 1)]] := by
  ext α β; fin_cases α <;> fin_cases β <;>
    simp [metricOfVielbein_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
lemma metricOfVielbein_lor_flat :
    metricOfVielbein lightConeMetricLor flatVielbeinLor = minkowskiMetric2D := by
  simp only [metricOfVielbein_def, flatVielbeinLor_metric]
lemma metricOfVielbein_eucl_flat :
    metricOfVielbein lightConeMetricEucl flatVielbeinEucl = wwbarMetric := by
  simp only [metricOfVielbein_def, flatVielbeinEucl_metric]
/-- Inverse spacetime metric $g^{\alpha\beta} = (E^{-1} \eta (E^T)^{-1})^{\alpha\beta}$. -/
noncomputable def invMetricOfVielbein (η E : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := E⁻¹ * η * (Eᵀ)⁻¹
theorem invMetricOfVielbein_def : invMetricOfVielbein = fun η E ↦ E⁻¹ * η * (Eᵀ)⁻¹ := by
  unfold invMetricOfVielbein; rfl
lemma metricOfVielbein_mul_inv {η E : Matrix (Fin 2) (Fin 2) ℝ} (hη : η * η = 1)
    (hE : E.det ≠ 0) : metricOfVielbein η E * invMetricOfVielbein η E = 1 := by
  simp only [metricOfVielbein_def, invMetricOfVielbein_def, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc E, Matrix.mul_nonsing_inv E (Ne.isUnit hE), Matrix.one_mul,
    ← Matrix.mul_assoc η, hη, Matrix.one_mul, Matrix.mul_nonsing_inv _ (Ne.isUnit (by simpa))]
lemma invMetricOfVielbein_mul {η E : Matrix (Fin 2) (Fin 2) ℝ} (hη : η * η = 1)
    (hE : E.det ≠ 0) : invMetricOfVielbein η E * metricOfVielbein η E = 1 :=
  mul_eq_one_comm.mp (metricOfVielbein_mul_inv hη hE)
/-- Mixed vielbein stress tensor
$T^\alpha{}_\beta = -\frac{1}{E} \frac{\partial L}{\partial E^a{}_\alpha} E^a{}_\beta$. -/
noncomputable def vielbeinMixedT (L : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(1 / E.det) • ((Matrix.of fun a α ↦ fderiv ℝ L E (Matrix.single a α 1))ᵀ * E)
theorem vielbeinMixedT_def : vielbeinMixedT = fun L E ↦ -(1 / E.det) •
    ((Matrix.of fun a α ↦ fderiv ℝ L E (Matrix.single a α 1))ᵀ * E) := by unfold vielbeinMixedT; rfl
@[simp] theorem vielbeinMixedT_apply (L : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) : vielbeinMixedT L E α β =
      -(1 / E.det) * ∑ a : Fin 2, fderiv ℝ L E (Matrix.single a α 1) * E a β := by
  rw [vielbeinMixedT_def]; simp [Matrix.mul_apply]
/-- Explicit matrix entries of $(T^\alpha{}_\beta)^T$ matching the vielbein stress formula. -/
theorem vielbeinMixedT_transpose_entries (L : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) :
    let d := fun a α ↦ fderiv ℝ L E (Matrix.single a α 1)
    (vielbeinMixedT L E)ᵀ = -(1 / E.det) • Matrix.of
      ![![d 0 0 * E 0 0 + d 1 0 * E 1 0, d 0 1 * E 0 0 + d 1 1 * E 1 0],
        ![d 0 0 * E 0 1 + d 1 0 * E 1 1, d 0 1 * E 0 1 + d 1 1 * E 1 1]] := by
  ext α β; fin_cases α <;> fin_cases β <;> simp [vielbeinMixedT_apply, Fin.sum_univ_two]
/-- Order-$M$ perturbative series $S^{(g)} = L_0 + \sum_{m=1}^M \frac{g^m}{m} E \, c_{m-1}$. -/
noncomputable def perturbativeActionTrunc (L₀ E : ℝ) (c : ℕ → ℝ) (M : ℕ) (g : ℝ) : ℝ :=
  L₀ + ∑ m ∈ Finset.range M, (g ^ (m + 1) / (m + 1 : ℝ)) * (E * c m)
theorem perturbativeActionTrunc_def : perturbativeActionTrunc = fun L₀ E c M g ↦ L₀ +
    ∑ m ∈ Finset.range M, (g ^ (m + 1) / (m + 1 : ℝ)) * (E * c m) := by
  unfold perturbativeActionTrunc; rfl
/-- Exact flow derivative $\partial_g S^{(g)} = E \sum_{m=0}^{M-1} g^m c_m$. -/
theorem perturbativeActionTrunc_hasDerivAt (L₀ E : ℝ) (c : ℕ → ℝ) (M : ℕ) (g : ℝ) :
    HasDerivAt (perturbativeActionTrunc L₀ E c M) (E * ∑ m ∈ Finset.range M, g ^ m * c m) g := by
  simpa only [perturbativeActionTrunc_def, zero_add, Finset.mul_sum] using
    (hasDerivAt_const g L₀).fun_add (HasDerivAt.fun_sum (u := Finset.range M)
      (A' := fun m ↦ E * (g ^ m * c m)) fun m _ ↦
      (((hasDerivAt_pow (m + 1) g).div_const (m + 1 : ℝ)).mul_const (E * c m)).congr_deriv (by
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        field_simp [(by positivity : (m + 1 : ℝ) ≠ 0)]))
private lemma poly_sum_iteratedDeriv (a₀ : ℝ) (b : ℕ → ℝ) (M k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ a₀ + ∑ m ∈ Finset.range M, b m * x ^ (m + 1)) 0 /
      (k.factorial : ℝ) = if k = 0 then a₀ else if k ≤ M then b (k - 1) else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos; · simp
  rw [iteratedDeriv_const_add hkpos, iteratedDeriv_fun_sum fun m _ ↦ by fun_prop]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Nat.cast_ite,
    Nat.cast_zero, hkpos.ne', ↓reduceIte]
  split_ifs with hkM
  · rw [Finset.sum_eq_single (k - 1) (fun m _ hm ↦ by simp [show k ≠ m + 1 by omega])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), show k - 1 + 1 = k by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      simp [show k ≠ m + 1 by have := Finset.mem_range.mp hm; omega], zero_div]
/-- Taylor coefficients at $g = 0$ match $E \, c_{k-1} / k$ for $1 \le k \le M$. -/
theorem perturbativeActionTrunc_iteratedDeriv (L₀ E : ℝ) (c : ℕ → ℝ) (M k : ℕ) :
    iteratedDeriv k (perturbativeActionTrunc L₀ E c M) 0 / (k.factorial : ℝ) =
      if k = 0 then L₀ else if k ≤ M then E * c (k - 1) / (k : ℝ) else 0 := by
  rw [show perturbativeActionTrunc L₀ E c M = fun x ↦ L₀ + ∑ m ∈ Finset.range M,
      (E * c m / (m + 1 : ℝ)) * x ^ (m + 1) from funext fun x ↦ by
    simp only [perturbativeActionTrunc_def]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    poly_sum_iteratedDeriv]
  split_ifs with h0 _ <;>
    [rfl; (rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]; ring); rfl]
/-- Order-by-order uniqueness for the perturbative ODE. -/
theorem perturbativeActionTrunc_unique {S : ℝ → ℝ} {L₀ E : ℝ} {c : ℕ → ℝ} {M : ℕ}
    (hS0 : S 0 = L₀) (hS_diff : ContDiffAt ℝ M S 0)
    (hODE : ∀ k < M, iteratedDeriv k
      (fun g ↦ deriv S g - E * ∑ m ∈ Finset.range M, g ^ m * c m) 0 = 0) :
    ∀ k ≤ M, iteratedDeriv k S 0 / (k.factorial : ℝ) =
      iteratedDeriv k (perturbativeActionTrunc L₀ E c M) 0 / (k.factorial : ℝ) := by
  intro k hk; rcases Nat.eq_zero_or_pos k with rfl | _; · simp [perturbativeActionTrunc_def, hS0]
  have hz := hODE (k - 1) (by omega)
  rw [iteratedDeriv_fun_sub (hS_diff.derivWithin (by exact_mod_cast (by omega : k - 1 + 1 ≤ M)))
    (by fun_prop), sub_eq_zero] at hz
  rw [show k = k - 1 + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ', hz,
    show deriv (perturbativeActionTrunc L₀ E c M) = fun g ↦ E * ∑ m ∈ Finset.range M, g ^ m * c m
      from funext fun g ↦ (perturbativeActionTrunc_hasDerivAt L₀ E c M g).deriv]

/-! ### 2. Master Vielbein Stress-Tensor Formula on `Matrix (Fin 2) (Fin 2) ℝ` -/

private lemma eventually_det_ne_zero {E : Matrix (Fin 2) (Fin 2) ℝ} (hE : E.det ≠ 0) :
    ∀ᶠ E' in 𝓝 E, E'.det ≠ 0 :=
  (isOpen_ne.preimage Matrix.differentiable_det.continuous).mem_nhds hE
/-- Vielbein-coupled matrix $X_\eta(E, M) = g(E)^{-1} M$. -/
noncomputable def vielbeinX (η M E : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  invMetricOfVielbein η E * M
theorem vielbeinX_def : vielbeinX = fun η M E ↦ invMetricOfVielbein η E * M := by
  unfold vielbeinX; rfl
/-- Vielbein-coupled quadratic invariant $S_\eta(E, M) = \mathrm{tr}(X_\eta(E, M))$. -/
noncomputable def vielbeinInvS (η M E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (vielbeinX η M E).trace
theorem vielbeinInvS_def : vielbeinInvS = fun η M E ↦ (vielbeinX η M E).trace := by
  unfold vielbeinInvS; rfl
/-- Vielbein-coupled quartic invariant $P_\eta^2(E, M) = \mathrm{tr}(X_\eta(E, M)^2)$. -/
noncomputable def vielbeinInvP2 (η M E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (vielbeinX η M E * vielbeinX η M E).trace
theorem vielbeinInvP2_def : vielbeinInvP2 = fun η M E ↦
    (vielbeinX η M E * vielbeinX η M E).trace := by unfold vielbeinInvP2; rfl
/-- Vielbein-coupled discriminant $Q_\eta(E, M) = 2 P_\eta^2(E, M) - S_\eta(E, M)^2$. -/
noncomputable def vielbeinInvQ (η M E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  2 * vielbeinInvP2 η M E - vielbeinInvS η M E ^ 2
theorem vielbeinInvQ_def : vielbeinInvQ = fun η M E ↦
    2 * vielbeinInvP2 η M E - vielbeinInvS η M E ^ 2 := by unfold vielbeinInvQ; rfl
private lemma partialS_partialP_fderiv {F : ℝ → ℝ → ℝ} {s p : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (s, p)) (ds dp : ℝ) :
    fderiv ℝ (Function.uncurry F) (s, p) (ds, dp) = partialS F s p * ds + partialP F s p * dp := by
  have h1 : fderiv ℝ (Function.uncurry F) (s, p) (1, 0) = partialS F s p := by
    rw [partialS_def]; simpa [Function.comp_def] using (HasFDerivAt.comp s hF.hasFDerivAt
      ((hasDerivAt_id s).hasFDerivAt.prodMk
        (hasDerivAt_const s p).hasFDerivAt)).hasDerivAt.deriv.symm
  have h2 : fderiv ℝ (Function.uncurry F) (s, p) (0, 1) = partialP F s p := by
    rw [partialP_def]; simpa [Function.comp_def] using (HasFDerivAt.comp p hF.hasFDerivAt
      ((hasDerivAt_const p s).hasFDerivAt.prodMk
        (hasDerivAt_id p).hasFDerivAt)).hasDerivAt.deriv.symm
  rw [show (ds, dp) = ds • (1, 0) + dp • (0, 1) by ext <;> simp, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, h1, h2]; ring
/-- Cayley-Hamilton determinant and trace identities for $2 \times 2$ real matrices. -/
lemma mat_fin_two_sq_eq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X * X = X.trace • X - ((X.trace ^ 2 - (X * X).trace) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      X.det = (X.trace ^ 2 - (X * X).trace) / 2 := by
  refine ⟨?_, by simp [Matrix.det_fin_two, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
section
open scoped Matrix.Norms.Operator
/-- Exact mixed stress tensor of any vielbein scalar density $(\det E) F(S_\eta, P_\eta^2)$. -/
theorem vielbeinMixedT_of_invF {η M E : Matrix (Fin 2) (Fin 2) ℝ} (hη : ηᵀ = η) (hM : Mᵀ = M)
    (hE : E.det ≠ 0) (F : ℝ → ℝ → ℝ)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (vielbeinInvS η M E, vielbeinInvP2 η M E)) :
    let s := vielbeinInvS η M E; let p2 := vielbeinInvP2 η M E; let X := vielbeinX η M E
    vielbeinMixedT (fun E' ↦ E'.det * F (vielbeinInvS η M E') (vielbeinInvP2 η M E')) E =
      -(F s p2 + 2 * partialP F s p2 * (s ^ 2 - p2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * partialS F s p2 + 4 * partialP F s p2 * s) • X := by
  intro s p2 X
  let trC : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    ⟨Matrix.traceLinearMap (Fin 2) ℝ ℝ, continuous_id.matrix_trace⟩
  let tpC : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    ⟨(Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap,
      continuous_id.matrix_transpose⟩
  let mulC := ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)
  have hinv : HasFDerivAt (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A⁻¹)
      (-(ContinuousLinearMap.mulLeftRight ℝ _ E⁻¹ E⁻¹)) E :=
    (hasFDerivAt_ringInverse (E.nonsingInvUnit (Ne.isUnit hE))).congr_of_eventuallyEq <|
      (eventually_det_ne_zero hE).mono fun A hA ↦
        (Matrix.coe_units_inv (A.nonsingInvUnit (Ne.isUnit hA))).symm.trans
          (Ring.inverse_unit _).symm
  have hX := ((mulC.flip M).hasFDerivAt.comp E ((mulC.hasFDerivAt.comp E
    ((mulC.flip η).hasFDerivAt.comp E hinv)).clm_apply (tpC.hasFDerivAt.comp E hinv)))
    |>.congr_of_eventuallyEq (f₁ := vielbeinX η M) (Filter.Eventually.of_forall fun A ↦ by
      rw [vielbeinX_def, invMetricOfVielbein_def]; change A⁻¹ * η * (Aᵀ)⁻¹ * M = _
      rw [← Matrix.transpose_nonsing_inv]; rfl)
  have hs : (invMetricOfVielbein η E)ᵀ = invMetricOfVielbein η E := by
    simp [invMetricOfVielbein_def, hη, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have htr (H B : Matrix (Fin 2) (Fin 2) ℝ) (hB1 : B * X = X * B)
      (hB2 : invMetricOfVielbein η E * Bᵀ * M = B * X) :
      (fderiv ℝ (vielbeinX η M) E H * B).trace = -2 * (B * X * E⁻¹ * H).trace := by
    have hXeq : fderiv ℝ (vielbeinX η M) E H =
        -(E⁻¹ * H * X) - invMetricOfVielbein η E * Hᵀ * (Eᵀ)⁻¹ * M := by
      refine (congrArg (· H) hX.fderiv).trans ?_
      change (E⁻¹ * η * (-(E⁻¹ * H * E⁻¹))ᵀ + (-(E⁻¹ * H * E⁻¹) * η) * (E⁻¹)ᵀ) * M = _
      simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
        X, vielbeinX_def, invMetricOfVielbein_def]; noncomm_ring
    rw [hXeq, sub_mul, neg_mul, Matrix.trace_sub, Matrix.trace_neg,
      show (E⁻¹ * H * X * B).trace = (B * X * E⁻¹ * H).trace by
        rw [Matrix.mul_assoc (E⁻¹ * H), Matrix.trace_mul_comm (E⁻¹ * H), ← hB1, ← Matrix.mul_assoc],
      show (invMetricOfVielbein η E * Hᵀ * (Eᵀ)⁻¹ * M * B).trace = (B * X * E⁻¹ * H).trace by
        rw [← Matrix.trace_transpose]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
          hM, hs, ← Matrix.transpose_nonsing_inv, ← Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm _ (invMetricOfVielbein η E), ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB2]]; ring
  have hS := trC.hasFDerivAt.comp E hX.differentiableAt.hasFDerivAt
  have hP2 := trC.hasFDerivAt.comp E ((mulC.hasFDerivAt.comp E
    hX.differentiableAt.hasFDerivAt).clm_apply hX.differentiableAt.hasFDerivAt)
  have hL := ((Matrix.differentiable_det E).hasFDerivAt.mul (hF.hasFDerivAt.comp E
    (hS.differentiableAt.hasFDerivAt.prodMk hP2.differentiableAt.hasFDerivAt)))
    |>.congr_of_eventuallyEq (f₁ := fun E' ↦ E'.det * F (vielbeinInvS η M E')
      (vielbeinInvP2 η M E')) (Filter.Eventually.of_forall fun _ ↦ rfl)
  let K :=
    F s p2 • E⁻¹ - (2 * partialS F s p2) • (X * E⁻¹) - (4 * partialP F s p2) • (X * X * E⁻¹)
  have hms (A : Matrix (Fin 2) (Fin 2) ℝ) a α : (A * Matrix.single a α (1 : ℝ)).trace =
      A α a := by fin_cases a <;> fin_cases α <;> simp [Matrix.trace, Fin.sum_univ_two]
  have hfderiv (a α : Fin 2) : fderiv ℝ (fun E' ↦ E'.det * F (vielbeinInvS η M E')
      (vielbeinInvP2 η M E')) E (Matrix.single a α 1) = E.det * K α a := by
    let H := Matrix.single a α (1 : ℝ)
    refine (congrArg (· H) hL.fderiv).trans ?_
    have hS_val : fderiv ℝ (⇑trC ∘ vielbeinX η M) E H = -(2 * (X * E⁻¹ * H).trace) :=
      (congrArg (· H) hS.fderiv).trans (by
        change (fderiv ℝ (vielbeinX η M) E H).trace = -(2 * (X * E⁻¹ * H).trace)
        simpa using htr H 1 (by simp) (by simp [X, vielbeinX_def]))
    have hP2_val : fderiv ℝ (⇑trC ∘ fun y ↦ (mulC (vielbeinX η M y)) (vielbeinX η M y)) E H =
        -(4 * (X * X * E⁻¹ * H).trace) :=
      (congrArg (· H) hP2.fderiv).trans (by
        change (X * fderiv ℝ (vielbeinX η M) E H + fderiv ℝ (vielbeinX η M) E H * X).trace =
          -(4 * (X * X * E⁻¹ * H).trace)
        rw [Matrix.trace_add, Matrix.trace_mul_comm X, htr H X rfl
          (by simp [X, vielbeinX_def, hM, hs, Matrix.mul_assoc])]; ring)
    have hdet_val : fderiv ℝ Matrix.det E H = E.det * (E⁻¹ * H).trace :=
      Matrix.fderiv_det_apply (Ne.isUnit hE) H
    change E.det * (fderiv ℝ (Function.uncurry F) (s, p2) (fderiv ℝ (⇑trC ∘ vielbeinX η M) E H,
      fderiv ℝ (⇑trC ∘ fun y ↦ (mulC (vielbeinX η M y)) (vielbeinX η M y)) E H)) +
      F s p2 * fderiv ℝ Matrix.det E H = E.det * K α a
    simp only [hS_val, hP2_val, hdet_val, K, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [partialS_partialP_fderiv hF]
    dsimp only [H]
    rw [hms, hms, hms]
    ring
  rw [show vielbeinMixedT (fun E' ↦ E'.det * F (vielbeinInvS η M E') (vielbeinInvP2 η M E')) E =
      -(K * E) by ext α β; simp only [vielbeinMixedT_apply, hfderiv, Matrix.neg_apply,
        Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hE],
    show -(K * E) = -(F s p2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * partialS F s p2) • X +
        (4 * partialP F s p2) • (X * X) by
      simp only [K, sub_mul, smul_mul_assoc, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul E (Ne.isUnit hE), Matrix.mul_one]; ext i j; simp; ring,
    (mat_fin_two_sq_eq X).1]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change -F s p2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j + 2 * partialS F s p2 * X i j +
    4 * partialP F s p2 * (s * X i j - (s ^ 2 - p2) / 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) =
    _; ring
end
/-- Exact mixed stress tensor in $(S, Q)$ coordinates with $Q = 2 P^2 - S^2$. -/
theorem vielbeinMixedT_of_sq {η M E : Matrix (Fin 2) (Fin 2) ℝ} (hη : ηᵀ = η) (hM : Mᵀ = M)
    (hE : E.det ≠ 0) (G : ℝ → ℝ → ℝ)
    (hG : DifferentiableAt ℝ (Function.uncurry G) (vielbeinInvS η M E, vielbeinInvQ η M E)) :
    let s := vielbeinInvS η M E; let q := vielbeinInvQ η M E; let X := vielbeinX η M E
    vielbeinMixedT (fun E' ↦ E'.det * G (vielbeinInvS η M E') (vielbeinInvQ η M E')) E =
      -(G s q + 2 * partialP G s q * (s ^ 2 - q)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * partialS G s q + 4 * partialP G s q * s) • X := by
  intro s q X; let F : ℝ → ℝ → ℝ := fun u v ↦ G u (2 * v - u ^ 2); let p2 := vielbeinInvP2 η M E
  have hF : DifferentiableAt ℝ (Function.uncurry F) (s, p2) :=
    (hG.comp (s, p2) (by fun_prop) : DifferentiableAt ℝ
      (Function.uncurry G ∘ fun p : ℝ × ℝ ↦ (p.1, 2 * p.2 - p.1 ^ 2)) (s, p2))
  have hpS : partialS F s p2 = partialS G s q - 2 * s * partialP G s q := by
    have hd := (HasFDerivAt.comp s hG.hasFDerivAt ((hasDerivAt_id s).hasFDerivAt.prodMk
      ((hasDerivAt_const s (2 * p2)).sub (hasDerivAt_pow 2 s)).hasFDerivAt)).hasDerivAt.deriv
    rw [partialS_def]; convert hd using 1; · rfl
    simp [partialS_partialP_fderiv hG]; dsimp only [s, q]; ring
  have hpP2 : partialP F s p2 = 2 * partialP G s q := by
    have hd := (HasFDerivAt.comp p2 hG.hasFDerivAt ((hasDerivAt_const p2 s).hasFDerivAt.prodMk
      (((hasDerivAt_id p2).const_mul 2).sub_const (s ^ 2)).hasFDerivAt)).hasDerivAt.deriv
    rw [partialP_def]; convert hd using 1; · rfl
    simp [partialS_partialP_fderiv hG]; dsimp only [s, q]; ring
  rw [show (fun E' ↦ E'.det * G (vielbeinInvS η M E') (vielbeinInvQ η M E')) =
      fun E' ↦ E'.det * F (vielbeinInvS η M E') (vielbeinInvP2 η M E') from
    funext fun E' ↦ by simp [F, vielbeinInvQ_def],
    vielbeinMixedT_of_invF hη hM hE F hF, show F s p2 = G s q from rfl, hpS, hpP2]
  dsimp only [s, q, p2]; ext i j; simp [vielbeinInvQ_def]; ring
/-- Evaluating `opTTn` on $a I_2 + b X$ in terms of $s = \mathrm{tr}(X)$ and
$q = 2\,\mathrm{tr}(X^2) - s^2$. -/
theorem opTTn_of_lin_one_X (c1 c2 c3 c4 n a b : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    let s := X.trace; let q := 2 * (X * X).trace - s ^ 2
    opTTn c1 c2 c3 c4 n (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • X) 1 =
      c1 * ((4 * c2 + 2 * c3) * (a + b * s / 2) ^ 2 + (c3 / 2) * b ^ 2 * q) ^ n + c4 := by
  intro s q
  have htr2 : ((a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • X) *
      (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • X)).trace =
      2 * (a + b * s / 2) ^ 2 + b ^ 2 * q / 2 := by
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]
    dsimp only [q, s]; ring
  simp only [opTTn_apply, Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, htr2]
  exact congrArg (fun x ↦ c1 * x ^ n + c4) (by dsimp only [s]; ring)
/-- Master formula for $\TT^n$ of the vielbein mixed stress tensor of $(\det E) G(S_\eta, Q_\eta)$
at any invertible vielbein $E$. -/
theorem opTTn_vielbeinMixedT_of_sq {η M E : Matrix (Fin 2) (Fin 2) ℝ} (hη : ηᵀ = η) (hM : Mᵀ = M)
    (hE : E.det ≠ 0) (c1 c2 c3 c4 n : ℝ) (G : ℝ → ℝ → ℝ)
    (hG : DifferentiableAt ℝ (Function.uncurry G) (vielbeinInvS η M E, vielbeinInvQ η M E)) :
    let s := vielbeinInvS η M E; let q := vielbeinInvQ η M E
    opTTn c1 c2 c3 c4 n
        (vielbeinMixedT (fun E' ↦ E'.det * G (vielbeinInvS η M E') (vielbeinInvQ η M E')) E) 1 =
      c1 * ((4 * c2 + 2 * c3) * (-G s q + s * partialS G s q + 2 * q * partialP G s q) ^ 2 +
        2 * c3 * (partialS G s q + 2 * s * partialP G s q) ^ 2 * q) ^ n + c4 := by
  intro s q; rw [vielbeinMixedT_of_sq hη hM hE G hG, opTTn_of_lin_one_X]
  dsimp only [s, q, vielbeinInvS, vielbeinInvP2, vielbeinInvQ]
  exact congrArg (fun x ↦ c1 * x ^ n + c4) (by ring)
/-- Evaluating `opTTf` on $a I_2 + b X$ in terms of $s = \mathrm{tr}(X)$ and
$q = 2\,\mathrm{tr}(X^2) - s^2$. -/
theorem opTTf_of_lin_one_X (f : ℝ → ℝ → ℝ) (a b : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    let s := X.trace; let q := 2 * (X * X).trace - s ^ 2
    let z := 2 * a + b * s
    opTTf f (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • X) 1 =
      f z (z ^ 2 / 2 + b ^ 2 * q / 2) := by
  intro s q z
  have htr : (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • X).trace = z := by
    simp [Matrix.trace_add, Matrix.trace_smul, z, s]; ring
  have htr2 : ((a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • X) *
      (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • X)).trace =
      z ^ 2 / 2 + b ^ 2 * q / 2 := by
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]
    dsimp only [z, q, s]; ring
  simp only [opTTf_apply, Matrix.one_mul, Matrix.mul_one, htr, htr2]
/-- Master formula for `opTTf f` of the vielbein mixed stress tensor of
$(\det E) G(S_\eta, Q_\eta)$ at any invertible vielbein $E$. -/
theorem opTTf_vielbeinMixedT_of_sq {η M E : Matrix (Fin 2) (Fin 2) ℝ} (hη : ηᵀ = η) (hM : Mᵀ = M)
    (hE : E.det ≠ 0) (f G : ℝ → ℝ → ℝ)
    (hG : DifferentiableAt ℝ (Function.uncurry G) (vielbeinInvS η M E, vielbeinInvQ η M E)) :
    let s := vielbeinInvS η M E; let q := vielbeinInvQ η M E
    let z := 2 * (-G s q + s * partialS G s q + 2 * q * partialP G s q)
    opTTf f (vielbeinMixedT
        (fun E' ↦ E'.det * G (vielbeinInvS η M E') (vielbeinInvQ η M E')) E) 1 =
      f z (z ^ 2 / 2 + 2 * (partialS G s q + 2 * s * partialP G s q) ^ 2 * q) := by
  intro s q z; rw [vielbeinMixedT_of_sq hη hM hE G hG, opTTf_of_lin_one_X]
  dsimp only [s, q, z, vielbeinInvS, vielbeinInvP2, vielbeinInvQ]
  congr 1 <;> ring
private lemma flatVielbeinLor_det_ne_zero : flatVielbeinLor.det ≠ 0 := by
  rw [flatVielbeinLor_det]; norm_num
private lemma flatVielbeinEucl_det_ne_zero : flatVielbeinEucl.det ≠ 0 := by
  rw [flatVielbeinEucl_det]; norm_num
private lemma lightConeMetricLor_symm : lightConeMetricLorᵀ = lightConeMetricLor := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma lightConeMetricEucl_symm : lightConeMetricEuclᵀ = lightConeMetricEucl := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma invMetric_eq_of_mul {η E g gInv : Matrix (Fin 2) (Fin 2) ℝ} (hη : η * η = 1)
    (hE : E.det ≠ 0) (hm : metricOfVielbein η E = g) (hg : gInv * g = 1) :
    invMetricOfVielbein η E = gInv := by
  have h := metricOfVielbein_mul_inv hη hE; rw [hm] at h
  rw [← Matrix.one_mul (invMetricOfVielbein _ _), ← hg, Matrix.mul_assoc, h, Matrix.mul_one]
private lemma invMetricOfVielbein_lor_flat :
    invMetricOfVielbein lightConeMetricLor flatVielbeinLor = minkowskiMetric2D :=
  invMetric_eq_of_mul (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    flatVielbeinLor_det_ne_zero metricOfVielbein_lor_flat
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
private lemma invMetricOfVielbein_eucl_flat :
    invMetricOfVielbein lightConeMetricEucl flatVielbeinEucl = wwbarInvMetric :=
  invMetric_eq_of_mul (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    flatVielbeinEucl_det_ne_zero metricOfVielbein_eucl_flat (mul_eq_one_comm.mp wwbarMetric_mul_inv)
private lemma vielbeinMixedT_congr {L₁ L₂ : Matrix (Fin 2) (Fin 2) ℝ → ℝ}
    {E : Matrix (Fin 2) (Fin 2) ℝ} (h : L₁ =ᶠ[𝓝 E] L₂) :
    vielbeinMixedT L₁ E = vielbeinMixedT L₂ E := by simp only [vielbeinMixedT_def, h.fderiv_eq]
private lemma rootTT_evenOdd_coeffs {η M₀ E₀ : Matrix (Fin 2) (Fin 2) ℝ} (hη : ηᵀ = η)
    (hM : M₀ᵀ = M₀) (hE₀ : E₀.det ≠ 0) (hq : 0 < vielbeinInvQ η M₀ E₀)
    (L : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ) (cS cQ sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hpos : 0 < sgn * (cS * Real.sqrt (vielbeinInvQ η M₀ E₀))) (hL : ∀ M γ, L M γ =ᶠ[𝓝 E₀]
      fun E' ↦ E'.det * (cS * vielbeinInvS η M₀ E' + ∑ k ∈ Finset.range M,
        (γ ^ (k + 1) / (k + 1 : ℝ)) * (if k % 2 = 0 then cQ * Real.sqrt (vielbeinInvQ η M₀ E') /
          (k.factorial : ℝ) else cS * vielbeinInvS η M₀ E' / (k.factorial : ℝ)))) (m : ℕ) :
    iteratedDeriv m (fun γ ↦ opTTn 1 (-1 / 4) (1 / 2) 0 (1 / 2)
      (vielbeinMixedT (L m γ) E₀) 1) 0 / (m.factorial : ℝ) =
      if m % 2 = 0 then (sgn * cS) * Real.sqrt (vielbeinInvQ η M₀ E₀) / (m.factorial : ℝ)
      else (sgn * cQ) * vielbeinInvS η M₀ E₀ / (m.factorial : ℝ) := by
  set s := vielbeinInvS η M₀ E₀; set r := Real.sqrt (vielbeinInvQ η M₀ E₀)
  let a : ℕ → ℝ → ℝ := fun M γ ↦ cS * (1 + ∑ k ∈ Finset.range M,
    (if k % 2 = 1 then (1 : ℝ) else 0) * (γ ^ (k + 1) / ((k + 1).factorial : ℝ)))
  let b : ℕ → ℝ → ℝ := fun M γ ↦ cQ * ∑ k ∈ Finset.range M,
    (if k % 2 = 0 then (1 : ℝ) else 0) * (γ ^ (k + 1) / ((k + 1).factorial : ℝ))
  have hfac (k : ℕ) (γ x : ℝ) : (γ ^ (k + 1) / (k + 1 : ℝ)) * (x / (k.factorial : ℝ)) =
      (γ ^ (k + 1) / ((k + 1).factorial : ℝ)) * x := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), (by positivity : (k : ℝ) + 1 ≠ 0)]
  have hsplit M γ S' R' : a M γ * S' + b M γ * R' = cS * S' + ∑ k ∈ Finset.range M,
      (γ ^ (k + 1) / (k + 1 : ℝ)) * (if k % 2 = 0 then cQ * R' / (k.factorial : ℝ)
        else cS * S' / (k.factorial : ℝ)) := by
    dsimp [a, b]; simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, add_assoc,
      ← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, hfac] <;> ring)
  have hop : (fun γ ↦ opTTn 1 (-1 / 4) (1 / 2) 0 (1 / 2) (vielbeinMixedT (L m γ) E₀) 1) =ᶠ[𝓝 0]
      fun γ ↦ (sgn * cS) * r + ∑ k ∈ Finset.range m, (if k % 2 = 0 then
        (sgn * cQ) * s / ((k + 1).factorial : ℝ) else (sgn * cS) * r / ((k + 1).factorial : ℝ)) *
        γ ^ (k + 1) := by
    have hcont : Continuous fun γ ↦ sgn * (a m γ * r + b m γ * s) := by dsimp [a, b]; fun_prop
    filter_upwards [(hcont.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simpa [a, b] using hpos)]
      with γ hγpos
    let G : ℝ → ℝ → ℝ := fun u v ↦ a m γ * u + b m γ * Real.sqrt v
    have hm := opTTn_vielbeinMixedT_of_sq hη hM hE₀ 1 (-1 / 4) (1 / 2) 0 (1 / 2) G
      ((differentiableAt_fst.const_mul (a m γ)).add (((differentiableAt_snd (𝕜 := ℝ) (E := ℝ)
        (F := ℝ)).sqrt hq.ne').const_mul (b m γ)))
    have hpS : partialS G s (vielbeinInvQ η M₀ E₀) = a m γ := by rw [partialS_def]; simp [G]
    have hpP : partialP G s (vielbeinInvQ η M₀ E₀) = b m γ / (2 * r) := by
      rw [partialP_def]; simpa [G, div_eq_mul_inv, mul_comm, mul_assoc] using
        (((Real.hasDerivAt_sqrt hq.ne').const_mul (b m γ)).const_add (a m γ * s)).deriv
    have habs : |a m γ * r + b m γ * s| = sgn * (a m γ * r + b m γ * s) := by
      rcases hsgn with rfl | rfl
      · exact (abs_of_pos (by linarith [show 0 < 1 * (a m γ * r + b m γ * s) from hγpos])).trans
          (one_mul _).symm
      · rw [abs_of_neg (by linarith [show 0 < -1 * (a m γ * r + b m γ * s) from hγpos])]; ring
    have hsq2 : (4 * (-1 / 4 : ℝ) + 2 * (1 / 2 : ℝ)) * (-(G s (vielbeinInvQ η M₀ E₀)) +
        s * (a m γ) + 2 * vielbeinInvQ η M₀ E₀ * (b m γ / (2 * r))) ^ 2 + 2 * (1 / 2 : ℝ) *
        (a m γ + 2 * s * (b m γ / (2 * r))) ^ 2 * vielbeinInvQ η M₀ E₀ =
        (a m γ * r + b m γ * s) ^ 2 := by
      dsimp only [G, r]; field_simp [(Real.sqrt_pos.mpr hq).ne']; rw [Real.sq_sqrt hq.le]; ring
    rw [vielbeinMixedT_congr (show L m γ =ᶠ[𝓝 E₀] fun E' ↦ E'.det *
        G (vielbeinInvS η M₀ E') (vielbeinInvQ η M₀ E') from
        (hL m γ).mono fun E' hE' ↦ by dsimp only [G] at hE' ⊢; rw [hE', hsplit]),
      hm, hpS, hpP, one_mul, add_zero, hsq2, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, habs,
      hsplit, mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        (simp only [hk, ↓reduceIte, one_ne_zero, hfac]; ring))
  rw [hop.iteratedDeriv_eq m, poly_sum_iteratedDeriv]
  rcases m with _ | m; · simp
  simp only [Nat.succ_ne_zero, ↓reduceIte, le_rfl, Nat.add_sub_cancel]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, Nat.add_mod]
private lemma rootTT_trunc_matches_cosh_sinh {L₀ E₀ S R₀ : ℝ} {c : ℕ → ℝ} {M k : ℕ} (hk : k ≤ M)
    (hL0 : L₀ = E₀ * S) (hc : ∀ m < M,
      c m = if m % 2 = 0 then R₀ / (m.factorial : ℝ) else S / (m.factorial : ℝ)) :
    iteratedDeriv k (perturbativeActionTrunc L₀ E₀ c M) 0 / (k.factorial : ℝ) =
      iteratedDeriv k (fun γ : ℝ ↦ E₀ * (Real.cosh γ * S + Real.sinh γ * R₀)) 0 /
        (k.factorial : ℝ) := by
  rw [perturbativeActionTrunc_iteratedDeriv, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add (Real.contDiff_cosh.contDiffAt.mul contDiffAt_const)
      (Real.contDiff_sinh.contDiffAt.mul contDiffAt_const),
    iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field]
  rcases k with _ | k; · simp [hL0]
  simp only [Nat.succ_ne_zero, ↓reduceIte, hk, Nat.add_sub_cancel, hc k (by omega),
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · simp only [show (2 * j) % 2 = 0 by omega, ↓reduceIte, Real.iteratedDeriv_odd_cosh,
      Real.iteratedDeriv_odd_sinh, Real.sinh_zero, Real.cosh_zero]; field_simp [hne, hk1]; ring
  · simp only [show (2 * j + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
      show 2 * j + 1 + 1 = 2 * (j + 1) by ring, Real.iteratedDeriv_even_cosh,
      Real.iteratedDeriv_even_sinh, Real.cosh_zero, Real.sinh_zero]; field_simp [hne, hk1]; ring

/-! ### 3. Boson Seed Action and Example (a): Root-$\TT$ Flow to $\mathcal{O}(\gamma^6)$ -/

/-- Kinetic gradient matrix $M_{\alpha\beta} = \partial_\alpha \varphi^i \partial_\beta \varphi^i$
for $N$ non-chiral bosons. -/
noncomputable def bosonGradMat {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![‖φt‖ ^ 2, @inner ℝ _ _ φt φx], ![@inner ℝ _ _ φt φx, ‖φx‖ ^ 2]]
theorem bosonGradMat_def {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N)) : bosonGradMat φt φx =
    Matrix.of ![![‖φt‖ ^ 2, @inner ℝ _ _ φt φx], ![@inner ℝ _ _ φt φx, ‖φx‖ ^ 2]] := by
  unfold bosonGradMat; rfl
lemma bosonGradMat_symm {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N)) :
    (bosonGradMat φt φx)ᵀ = bosonGradMat φt φx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bosonGradMat_def]
/-- Vielbein-coupled seed Lagrangian for $N$ free massless bosons. -/
noncomputable def seedBosons {N : ℕ} (E : Matrix (Fin 2) (Fin 2) ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (E 1 1 * E 0 1 * ‖φt‖ ^ 2 + E 1 0 * E 0 0 * ‖φx‖ ^ 2 -
    (E 1 1 * E 0 0 + E 1 0 * E 0 1) * @inner ℝ _ _ φt φx) / E.det
theorem seedBosons_def {N : ℕ} (E : Matrix (Fin 2) (Fin 2) ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) : seedBosons E φt φx = (E 1 1 * E 0 1 * ‖φt‖ ^ 2 +
      E 1 0 * E 0 0 * ‖φx‖ ^ 2 - (E 1 1 * E 0 0 + E 1 0 * E 0 1) * @inner ℝ _ _ φt φx) /
        E.det := by unfold seedBosons; rfl
lemma seedBosons_eq_vielbeinInvS {N : ℕ} {E : Matrix (Fin 2) (Fin 2) ℝ} (hE : E.det ≠ 0)
    (φt φx : EuclideanSpace ℝ (Fin N)) : seedBosons E φt φx =
      (1 / 2 : ℝ) * E.det * vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E := by
  simp only [seedBosons_def, vielbeinInvS_def, vielbeinX_def, invMetricOfVielbein_def,
    Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.det_transpose,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
    lightConeMetricLor_apply, bosonGradMat_def, Fin.sum_univ_two, Fin.isValue, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one,
    one_ne_zero]; field_simp [hE]; ring
lemma vielbeinInvS_bosons_flat {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N)) :
    vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) flatVielbeinLor = nonChiralS φt φx := by
  simp [vielbeinInvS_def, vielbeinX_def, invMetricOfVielbein_lor_flat, bosonGradMat_def,
    nonChiralS_def, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
lemma vielbeinInvP2_bosons_flat {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N)) :
    vielbeinInvP2 lightConeMetricLor (bosonGradMat φt φx) flatVielbeinLor =
      nonChiralP2 φt φx := by
  simp [vielbeinInvP2_def, vielbeinX_def, invMetricOfVielbein_lor_flat, bosonGradMat_def,
    nonChiralP2_def, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
lemma vielbeinInvQ_bosons_flat {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N)) :
    vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) flatVielbeinLor =
      ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 := by
  simp [vielbeinInvQ_def, vielbeinInvP2_bosons_flat, vielbeinInvS_bosons_flat,
    two_mul_nonChiralP2_sub_sq]
lemma seedBosons_flat {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N)) :
    seedBosons flatVielbeinLor φt φx = nonChiralS φt φx / 2 := by
  rw [seedBosons_eq_vielbeinInvS flatVielbeinLor_det_ne_zero, flatVielbeinLor_det,
    vielbeinInvS_bosons_flat]; ring
private lemma opTTn_flat_bosons_of_sq {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N))
    (c1 c2 c3 c4 n : ℝ) {L : Matrix (Fin 2) (Fin 2) ℝ → ℝ} (G : ℝ → ℝ → ℝ) {dS dP : ℝ}
    (hG : DifferentiableAt ℝ (Function.uncurry G)
      (nonChiralS φt φx, ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2))
    (hS : HasDerivAt (fun u ↦ G u (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2)) dS (nonChiralS φt φx))
    (hP : HasDerivAt (G (nonChiralS φt φx)) dP (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2))
    (hL : ∀ E' : Matrix (Fin 2) (Fin 2) ℝ, E'.det ≠ 0 →
      L E' = E'.det * G (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E')
        (vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E')) :
    let s := nonChiralS φt φx; let q := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2
    opTTn c1 c2 c3 c4 n (vielbeinMixedT L flatVielbeinLor) 1 =
      c1 * ((4 * c2 + 2 * c3) * (-G s q + s * dS + 2 * q * dP) ^ 2 +
        2 * c3 * (dS + 2 * s * dP) ^ 2 * q) ^ n + c4 := by
  have hm := opTTn_vielbeinMixedT_of_sq lightConeMetricLor_symm (bosonGradMat_symm φt φx)
    flatVielbeinLor_det_ne_zero c1 c2 c3 c4 n G
    (by simpa [vielbeinInvS_bosons_flat, vielbeinInvQ_bosons_flat] using hG)
  dsimp only at hm
  rw [vielbeinMixedT_congr ((eventually_det_ne_zero flatVielbeinLor_det_ne_zero).mono hL), hm,
    vielbeinInvS_bosons_flat, vielbeinInvQ_bosons_flat, (partialS_def G _ _).trans hS.deriv,
    (partialP_def G _ _).trans hP.deriv]
private lemma opTTf_flat_bosons_of_sq {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N))
    (f : ℝ → ℝ → ℝ) {L : Matrix (Fin 2) (Fin 2) ℝ → ℝ} (G : ℝ → ℝ → ℝ) {dS dP : ℝ}
    (hG : DifferentiableAt ℝ (Function.uncurry G)
      (nonChiralS φt φx, ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2))
    (hS : HasDerivAt (fun u ↦ G u (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2)) dS (nonChiralS φt φx))
    (hP : HasDerivAt (G (nonChiralS φt φx)) dP (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2))
    (hL : ∀ E' : Matrix (Fin 2) (Fin 2) ℝ, E'.det ≠ 0 →
      L E' = E'.det * G (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E')
        (vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E')) :
    let s := nonChiralS φt φx; let q := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2
    let z := 2 * (-G s q + s * dS + 2 * q * dP)
    opTTf f (vielbeinMixedT L flatVielbeinLor) 1 =
      f z (z ^ 2 / 2 + 2 * (dS + 2 * s * dP) ^ 2 * q) := by
  have hm := opTTf_vielbeinMixedT_of_sq lightConeMetricLor_symm (bosonGradMat_symm φt φx)
    flatVielbeinLor_det_ne_zero f G
    (by simpa [vielbeinInvS_bosons_flat, vielbeinInvQ_bosons_flat] using hG)
  dsimp only at hm
  rw [vielbeinMixedT_congr ((eventually_det_ne_zero flatVielbeinLor_det_ne_zero).mono hL), hm,
    vielbeinInvS_bosons_flat, vielbeinInvQ_bosons_flat, (partialS_def G _ _).trans hS.deriv,
    (partialP_def G _ _).trans hP.deriv]
/-- Perturbative root-$\TT$ coefficients $\mathcal{R}_m(E)$ for $N$ bosons. -/
noncomputable def rootTTBosonInvR {N : ℕ} (E : Matrix (Fin 2) (Fin 2) ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (m : ℕ) : ℝ :=
  if m % 2 = 0 then
    Real.sqrt (vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E) / (2 * (m.factorial : ℝ))
  else vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E / (2 * (m.factorial : ℝ))
theorem rootTTBosonInvR_def {N : ℕ} (E : Matrix (Fin 2) (Fin 2) ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (m : ℕ) : rootTTBosonInvR E φt φx m =
      if m % 2 = 0 then Real.sqrt (vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E) /
        (2 * (m.factorial : ℝ))
      else vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E / (2 * (m.factorial : ℝ)) := by
  unfold rootTTBosonInvR; rfl
/-- Order-$M$ root-$\TT$-deformed vielbein action density for $N$ bosons. -/
noncomputable def rootTTBosonActionTrunc {N : ℕ} (M : ℕ) (γ : ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  seedBosons E φt φx + ∑ m ∈ Finset.range M,
    (γ ^ (m + 1) / (m + 1 : ℝ)) * E.det * rootTTBosonInvR E φt φx m
theorem rootTTBosonActionTrunc_def {N : ℕ} (M : ℕ) (γ : ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    rootTTBosonActionTrunc M γ φt φx E = seedBosons E φt φx + ∑ m ∈ Finset.range M,
      (γ ^ (m + 1) / (m + 1 : ℝ)) * E.det * rootTTBosonInvR E φt φx m := by
  unfold rootTTBosonActionTrunc; rfl
/-- Root-$\TT$ perturbative coefficients $\mathcal{R}_0, \dots, \mathcal{R}_5$ at flat space
obtained by differentiating the vielbein mixed stress tensor. -/
theorem rootTTBoson_coeffs_flat {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N))
    (hq : 0 < ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2) :
    let R := fun m ↦ iteratedDeriv m (fun γ ↦ opTTn 1 (-1 / 4) (1 / 2) 0 (1 / 2)
      (vielbeinMixedT (rootTTBosonActionTrunc m γ φt φx) flatVielbeinLor) 1) 0 /
      (m.factorial : ℝ)
    R 0 = Real.sqrt (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2) / 2 ∧ R 1 = nonChiralS φt φx / 2 ∧
    R 2 = R 0 / 2 ∧ R 3 = R 1 / 6 ∧ R 4 = R 0 / 24 ∧ R 5 = R 1 / 120 := by
  have hc m : iteratedDeriv m (fun γ ↦ opTTn 1 (-1 / 4) (1 / 2) 0 (1 / 2)
      (vielbeinMixedT (rootTTBosonActionTrunc m γ φt φx) flatVielbeinLor) 1) 0 / (m.factorial : ℝ) =
      if m % 2 = 0 then Real.sqrt (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2) / (2 * (m.factorial : ℝ))
      else nonChiralS φt φx / (2 * (m.factorial : ℝ)) := by
    rw [rootTT_evenOdd_coeffs lightConeMetricLor_symm (bosonGradMat_symm φt φx)
        flatVielbeinLor_det_ne_zero (by simpa [vielbeinInvQ_bosons_flat] using hq)
        (fun M γ ↦ rootTTBosonActionTrunc M γ φt φx) (1 / 2) (1 / 2) 1 (Or.inl rfl)
        (by rw [vielbeinInvQ_bosons_flat]; positivity) (fun M γ ↦ (eventually_det_ne_zero
          flatVielbeinLor_det_ne_zero).mono fun E' hE' ↦ by
          simp only [rootTTBosonActionTrunc_def, seedBosons_eq_vielbeinInvS hE',
            rootTTBosonInvR_def, mul_add, Finset.mul_sum]
          exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring))
        m, vielbeinInvS_bosons_flat, vielbeinInvQ_bosons_flat]; split_ifs <;> ring
  dsimp only; simp_rw [hc]; refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;> (norm_num; ring)
/-- Order-6 Taylor expansion of `rootTTBosonActionTrunc` at flat space matches the closed-form
`modifiedScalarLagrangian`. -/
theorem rootTTBoson_order6_matches_modifiedScalarLagrangian {N : ℕ}
    (φt φx : EuclideanSpace ℝ (Fin N)) (k : ℕ) (hk : k ≤ 6) :
    iteratedDeriv k (fun γ ↦ rootTTBosonActionTrunc 6 γ φt φx flatVielbeinLor) 0 /
        (k.factorial : ℝ) =
      iteratedDeriv k (fun γ ↦ modifiedScalarLagrangian γ φt φx) 0 / (k.factorial : ℝ) := by
  rw [show (fun γ ↦ rootTTBosonActionTrunc 6 γ φt φx flatVielbeinLor) = perturbativeActionTrunc
      (nonChiralS φt φx / 2) 1 (rootTTBosonInvR flatVielbeinLor φt φx) 6 by
      ext γ; simp [rootTTBosonActionTrunc_def, perturbativeActionTrunc_def, seedBosons_flat,
        flatVielbeinLor_det],
    show (fun γ ↦ modifiedScalarLagrangian γ φt φx) = fun γ ↦ 1 * (Real.cosh γ *
      (nonChiralS φt φx / 2) + Real.sinh γ * (Real.sqrt (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2) / 2)) by
      ext γ; rw [modifiedScalarLagrangian_def, two_mul_nonChiralP2_sub_sq]; ring]
  exact rootTT_trunc_matches_cosh_sinh hk (by ring) fun m _ ↦ by
    simp [rootTTBosonInvR_def, vielbeinInvS_bosons_flat, vielbeinInvQ_bosons_flat]
    split_ifs <;> ring

/-! ### 4. Example (b): Root-$\TT$ Flow for $U(1)$ Chern-Simons to $\mathcal{O}(\gamma^4)$ -/

/-- Boundary Chern-Simons kinetic matrix
$M_{\alpha\beta} = k^{ij} A_{i\alpha} A_{j\beta} + \overbar{k}^{\overline{i}\overline{j}}
\overbar{A}_{\overline{i}\alpha} \overbar{A}_{\overline{j}\beta}$ in $(w, \overbar{w})$. -/
def csBoundaryMat {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℝ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℝ) (A : Fin 2 → Fin N → ℝ)
    (Abar : Fin 2 → Fin NBar → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ (∑ i : Fin N, ∑ j : Fin N, k i j * A α i * A β j) +
    (∑ i : Fin NBar, ∑ j : Fin NBar, kBar i j * Abar α i * Abar β j)
theorem csBoundaryMat_def {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℝ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℝ) (A : Fin 2 → Fin N → ℝ)
    (Abar : Fin 2 → Fin NBar → ℝ) : csBoundaryMat k kBar A Abar = Matrix.of fun α β ↦
      (∑ i : Fin N, ∑ j : Fin N, k i j * A α i * A β j) +
      (∑ i : Fin NBar, ∑ j : Fin NBar, kBar i j * Abar α i * Abar β j) := by
  unfold csBoundaryMat; rfl
lemma csBoundaryMat_symm {N NBar : ℕ} {k : Matrix (Fin N) (Fin N) ℝ}
    {kBar : Matrix (Fin NBar) (Fin NBar) ℝ} (hk : kᵀ = k) (hkBar : kBarᵀ = kBar)
    (A : Fin 2 → Fin N → ℝ) (Abar : Fin 2 → Fin NBar → ℝ) :
    (csBoundaryMat k kBar A Abar)ᵀ = csBoundaryMat k kBar A Abar := by
  ext α β; simp only [Matrix.transpose_apply, csBoundaryMat_def, Matrix.of_apply]; congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h := congrFun (congrFun hk i) j; dsimp at h; rw [h]; ring
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h := congrFun (congrFun hkBar i) j; dsimp at h; rw [h]; ring
/-- Real Euclidean Chern-Simons seed boundary density
$-\frac{1}{16\pi} E S_{\mathrm{Eucl}}(E, M)$, prefactor of $i\int d^2x\,L_{\mathrm{CS}}$. -/
noncomputable def seedCSEucl (E M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -(1 / (16 * Real.pi)) * E.det * vielbeinInvS lightConeMetricEucl M E
theorem seedCSEucl_def (E M : Matrix (Fin 2) (Fin 2) ℝ) : seedCSEucl E M =
    -(1 / (16 * Real.pi)) * E.det * vielbeinInvS lightConeMetricEucl M E := by
  unfold seedCSEucl; rfl
lemma vielbeinInvS_cs_flat {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = M) :
    vielbeinInvS lightConeMetricEucl M flatVielbeinEucl = 4 * M 0 1 := by
  simp [vielbeinInvS_def, vielbeinX_def, invMetricOfVielbein_eucl_flat, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_two, congrFun (congrFun hM 0) 1 |>.symm]; ring
lemma vielbeinInvQ_cs_flat {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = M) :
    vielbeinInvQ lightConeMetricEucl M flatVielbeinEucl = 16 * M 0 0 * M 1 1 := by
  simp [vielbeinInvQ_def, vielbeinInvP2_def, vielbeinInvS_cs_flat hM, vielbeinX_def,
    invMetricOfVielbein_eucl_flat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    congrFun (congrFun hM 0) 1 |>.symm]; ring
lemma seedCSEucl_flat {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = M) :
    seedCSEucl flatVielbeinEucl M = -M 0 1 / (8 * Real.pi) := by
  rw [seedCSEucl_def, flatVielbeinEucl_det, vielbeinInvS_cs_flat hM]; ring
/-- Perturbative root-$\TT$ coefficients $\mathcal{R}_m$ for Euclidean $U(1)$ Chern-Simons. -/
noncomputable def rootTTCSInvR (M E : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) : ℝ :=
  if m % 2 = 0 then
    Real.sqrt (vielbeinInvQ lightConeMetricEucl M E) / (16 * Real.pi * m.factorial)
  else -(vielbeinInvS lightConeMetricEucl M E / (16 * Real.pi * m.factorial))
theorem rootTTCSInvR_def (M E : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) : rootTTCSInvR M E m =
    if m % 2 = 0 then
      Real.sqrt (vielbeinInvQ lightConeMetricEucl M E) / (16 * Real.pi * m.factorial)
    else -(vielbeinInvS lightConeMetricEucl M E / (16 * Real.pi * m.factorial)) := by
  unfold rootTTCSInvR; rfl
/-- Order-$N$ root-$\TT$-deformed Euclidean Chern-Simons boundary density (real factor). -/
noncomputable def rootTTCSActionTrunc (N : ℕ) (γ : ℝ) (M E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  seedCSEucl E M + ∑ m ∈ Finset.range N, (γ ^ (m + 1) / (m + 1 : ℝ)) * E.det * rootTTCSInvR M E m
theorem rootTTCSActionTrunc_def (N : ℕ) (γ : ℝ) (M E : Matrix (Fin 2) (Fin 2) ℝ) :
    rootTTCSActionTrunc N γ M E = seedCSEucl E M + ∑ m ∈ Finset.range N,
      (γ ^ (m + 1) / (m + 1 : ℝ)) * E.det * rootTTCSInvR M E m := by
  unfold rootTTCSActionTrunc; rfl
/-- Root-$\TT$ perturbative coefficients $\mathcal{R}_0, \dots, \mathcal{R}_3$ for $U(1)$
Chern-Simons at flat Euclidean space. -/
theorem rootTTCS_coeffs_flat {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = M)
    (hq : 0 < M 0 0 * M 1 1) :
    let R := fun m ↦ iteratedDeriv m (fun γ ↦ opTTn 1 (-1 / 4) (1 / 2) 0 (1 / 2)
      (vielbeinMixedT (rootTTCSActionTrunc m γ M) flatVielbeinEucl) 1) 0 / (m.factorial : ℝ)
    R 0 = Real.sqrt (M 0 0 * M 1 1) / (4 * Real.pi) ∧
    R 1 = -M 0 1 / (4 * Real.pi) ∧ R 2 = R 0 / 2 ∧ R 3 = R 1 / 6 := by
  have hsq : Real.sqrt (vielbeinInvQ lightConeMetricEucl M flatVielbeinEucl) =
      4 * Real.sqrt (M 0 0 * M 1 1) := by
    rw [vielbeinInvQ_cs_flat hM, show 16 * M 0 0 * M 1 1 = 4 ^ 2 * (M 0 0 * M 1 1) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hc : ∀ m, iteratedDeriv m (fun γ ↦ opTTn 1 (-1 / 4) (1 / 2) 0 (1 / 2)
      (vielbeinMixedT (rootTTCSActionTrunc m γ M) flatVielbeinEucl) 1) 0 / (m.factorial : ℝ) =
      if m % 2 = 0 then Real.sqrt (M 0 0 * M 1 1) / (4 * Real.pi * m.factorial)
      else -M 0 1 / (4 * Real.pi * m.factorial) := fun m ↦ by
    rw [rootTT_evenOdd_coeffs lightConeMetricEucl_symm hM flatVielbeinEucl_det_ne_zero
        (by rw [vielbeinInvQ_cs_flat hM, mul_assoc]; positivity)
        (fun N γ ↦ rootTTCSActionTrunc N γ M) (-(1 / (16 * Real.pi))) (1 / (16 * Real.pi)) (-1)
        (Or.inr rfl) (by rw [hsq]; ring_nf; positivity) (fun N γ ↦
          Filter.Eventually.of_forall fun E' ↦ by
            simp only [rootTTCSActionTrunc_def, seedCSEucl_def, rootTTCSInvR_def, mul_add,
              Finset.mul_sum]
            exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by
              split_ifs <;> ring)) m, hsq, vielbeinInvS_cs_flat hM]; split_ifs <;> ring
  dsimp only; simp_rw [hc]; refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> (norm_num; ring)
private lemma iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t ↦ (f t : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    have hd : deriv (fun u ↦ (f u : ℂ)) = fun t ↦ ((deriv f t : ℝ) : ℂ) := funext fun t ↦ by
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          ((contDiff_infty_iff_deriv.mp hf).1 t).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hd, ih (contDiff_infty_iff_deriv.mp hf).2 x, ← iteratedDeriv_succ']
/-- Order-4 Taylor expansion of the complexified $U(1)$ Chern-Simons root-$\TT$ boundary
density matches `(i / (8π)) * (-cosh γ * M 0 1 + sinh γ * √(M 0 0 * M 1 1))`. -/
theorem rootTTCS_order4_matches_closed_form {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = M)
    (hnonneg : 0 ≤ M 0 0 * M 1 1) (k : ℕ) (hk : k ≤ 4) :
    Real.sqrt (M 0 0 * M 1 1) ^ 2 = M 0 0 * M 1 1 ∧
    iteratedDeriv k (fun γ : ℝ ↦
      Complex.I * (rootTTCSActionTrunc 4 γ M flatVielbeinEucl : ℂ)) 0 / (k.factorial : ℂ) =
      iteratedDeriv k (fun γ : ℝ ↦ (Complex.I / (8 * Real.pi)) *
        (-Complex.cosh γ * M 0 1 + Complex.sinh γ * Real.sqrt (M 0 0 * M 1 1))) 0 /
        (k.factorial : ℂ) := by
  refine ⟨Real.sq_sqrt hnonneg, ?_⟩
  have hreal : iteratedDeriv k (fun γ ↦ rootTTCSActionTrunc 4 γ M flatVielbeinEucl) 0 /
      (k.factorial : ℝ) = iteratedDeriv k (fun γ ↦ (1 / 2 : ℝ) * (Real.cosh γ *
        (-M 0 1 / (4 * Real.pi)) + Real.sinh γ * (Real.sqrt (M 0 0 * M 1 1) / (4 * Real.pi))))
        0 / (k.factorial : ℝ) := by
    rw [show (fun γ ↦ rootTTCSActionTrunc 4 γ M flatVielbeinEucl) = perturbativeActionTrunc
        (-M 0 1 / (8 * Real.pi)) (1 / 2) (rootTTCSInvR M flatVielbeinEucl) 4 by
      ext γ; simp only [rootTTCSActionTrunc_def, perturbativeActionTrunc_def, seedCSEucl_flat hM,
        flatVielbeinEucl_det]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring]
    exact rootTT_trunc_matches_cosh_sinh hk (by ring) fun m _ ↦ by
      simp only [rootTTCSInvR_def, vielbeinInvS_cs_flat hM, vielbeinInvQ_cs_flat hM,
        show Real.sqrt (16 * M 0 0 * M 1 1) = 4 * Real.sqrt (M 0 0 * M 1 1) by
          rw [show 16 * M 0 0 * M 1 1 = 4 ^ 2 * (M 0 0 * M 1 1) by ring,
            Real.sqrt_mul' (4 ^ 2) hnonneg, Real.sqrt_sq (by norm_num)]]; split_ifs <;> ring
  rw [show (fun γ : ℝ ↦ (Complex.I / (8 * Real.pi)) * (-Complex.cosh γ * M 0 1 +
      Complex.sinh γ * Real.sqrt (M 0 0 * M 1 1))) = fun γ : ℝ ↦ Complex.I * (((1 / 2 : ℝ) *
        (Real.cosh γ * (-M 0 1 / (4 * Real.pi)) + Real.sinh γ * (Real.sqrt (M 0 0 * M 1 1) /
          (4 * Real.pi))) : ℝ) : ℂ) by
      ext γ; simp [Complex.ofReal_cosh, Complex.ofReal_sinh]; ring,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_ofReal (by simp only [rootTTCSActionTrunc_def]; fun_prop),
    iteratedDeriv_ofReal (by fun_prop)]
  have hre_c := congrArg (fun r : ℝ ↦ Complex.I * (r : ℂ)) hreal
  push_cast at hre_c ⊢; simpa only [mul_div_assoc] using hre_c

/-! ### 5. Example (c): $\TT$ Flow for a Single Boson to $\mathcal{O}(\lambda^3)$ -/

/-- Perturbative $\TT$ coefficients for one boson: $-S^2/4$, $S^3/2$, $-15 S^4 / 16$. -/
noncomputable def ttOneBosonCoeffs (s : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then -s ^ 2 / 4 else if m = 1 then s ^ 3 / 2
  else if m = 2 then -15 * s ^ 4 / 16 else 0
@[simp] theorem ttOneBosonCoeffs_def (s : ℝ) (m : ℕ) : ttOneBosonCoeffs s m =
    if m = 0 then -s ^ 2 / 4 else if m = 1 then s ^ 3 / 2
    else if m = 2 then -15 * s ^ 4 / 16 else 0 := by unfold ttOneBosonCoeffs; rfl
/-- Order-$M$ $\TT$-deformed vielbein action density for one boson. -/
noncomputable def ttOneBosonActionTrunc (M : ℕ) (lam : ℝ)
    (φt φx : EuclideanSpace ℝ (Fin 1)) (E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  seedBosons E φt φx + ∑ m ∈ Finset.range M, (lam ^ (m + 1) / (m + 1 : ℝ)) * E.det *
    ttOneBosonCoeffs (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E) m
theorem ttOneBosonActionTrunc_def (M : ℕ) (lam : ℝ) (φt φx : EuclideanSpace ℝ (Fin 1))
    (E : Matrix (Fin 2) (Fin 2) ℝ) : ttOneBosonActionTrunc M lam φt φx E = seedBosons E φt φx +
      ∑ m ∈ Finset.range M, (lam ^ (m + 1) / (m + 1 : ℝ)) * E.det *
        ttOneBosonCoeffs (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E) m := by
  unfold ttOneBosonActionTrunc; rfl
lemma vielbeinInvQ_one_boson_eq_sq (φt φx : EuclideanSpace ℝ (Fin 1))
    (E : Matrix (Fin 2) (Fin 2) ℝ) : vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E =
      vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E ^ 2 := by
  set X := vielbeinX lightConeMetricLor (bosonGradMat φt φx) E
  have hM : (bosonGradMat φt φx).det = 0 := by
    rw [bosonGradMat_def, Matrix.det_fin_two]
    simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]; ring
  have hsq := (mat_fin_two_sq_eq X).2
  rw [show X.det = 0 by simp [X, vielbeinX_def, Matrix.det_mul, hM]] at hsq
  rw [vielbeinInvQ_def, vielbeinInvP2_def, vielbeinInvS_def]
  change 2 * (X * X).trace - X.trace ^ 2 = X.trace ^ 2; linarith
private lemma opTT_one_boson_eq {E : Matrix (Fin 2) (Fin 2) ℝ} (hE : E.det ≠ 0)
    (φt φx : EuclideanSpace ℝ (Fin 1)) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E)) :
    let s := vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E
    opTTn (-1) (-1 / 2) (1 / 2) 0 1 (vielbeinMixedT
      (fun E' ↦ E'.det * g (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E')) E) 1 =
      g s ^ 2 - 2 * s * g s * deriv g s := by
  intro s; let G : ℝ → ℝ → ℝ := fun u _ ↦ g u
  have hm := opTTn_vielbeinMixedT_of_sq lightConeMetricLor_symm (bosonGradMat_symm φt φx) hE
    (-1) (-1 / 2) (1 / 2) 0 1 G (hg.comp (s, _) differentiableAt_fst)
  dsimp only at hm; rw [hm, show partialS G s _ = deriv g s by rw [partialS_def],
    show partialP G s _ = 0 by rw [partialP_def]; exact deriv_const _ (g s),
    vielbeinInvQ_one_boson_eq_sq]
  change (-1 : ℝ) * ((4 * (-1 / 2) + 2 * (1 / 2)) * (-g s + s * deriv g s + 2 * s ^ 2 * 0) ^ 2 +
    2 * (1 / 2) * (deriv g s + 2 * s * 0) ^ 2 * s ^ 2) ^ (1 : ℝ) + 0 = _
  rw [Real.rpow_one]; ring
/-- $\TT$ perturbative coefficients $\TT_0, \TT_1, \TT_2$ for a single boson at flat space. -/
theorem ttOneBoson_coeffs_flat (φt φx : EuclideanSpace ℝ (Fin 1)) :
    let s := nonChiralS φt φx
    let TT := fun m ↦ iteratedDeriv m (fun lam ↦ opTTn (-1) (-1 / 2) (1 / 2) 0 1
      (vielbeinMixedT (ttOneBosonActionTrunc m lam φt φx) flatVielbeinLor) 1) 0 /
      (m.factorial : ℝ)
    TT 0 = -s ^ 2 / 4 ∧ TT 1 = s ^ 3 / 2 ∧ TT 2 = -15 * s ^ 4 / 16 := by
  let s := nonChiralS φt φx; let S_ := vielbeinInvS lightConeMetricLor (bosonGradMat φt φx)
  let G : ℝ → ℝ → ℝ → ℝ := fun a1 a2 u ↦ u / 2 + a1 * (-u ^ 2 / 4) + a2 * (u ^ 3 / 2)
  have hpoly : ∀ (M N : ℕ) (a1 a2 : ℝ → ℝ) (b : ℕ → ℝ), (∀ lam E', E'.det ≠ 0 →
        ttOneBosonActionTrunc M lam φt φx E' = E'.det * G (a1 lam) (a2 lam) (S_ E')) →
      (∀ lam, (s / 2 - a1 lam * s ^ 2 / 4 + a2 lam * s ^ 3 / 2) ^ 2 - 2 * s * (s / 2 - a1 lam *
        s ^ 2 / 4 + a2 lam * s ^ 3 / 2) * (1 / 2 - a1 lam * s / 2 + 3 * a2 lam * s ^ 2 / 2) =
        -s ^ 2 / 4 + ∑ m ∈ Finset.range N, b m * lam ^ (m + 1)) →
      iteratedDeriv M (fun lam ↦ opTTn (-1) (-1 / 2) (1 / 2) 0 1 (vielbeinMixedT
        (ttOneBosonActionTrunc M lam φt φx) flatVielbeinLor) 1) 0 / (M.factorial : ℝ) =
        if M = 0 then -s ^ 2 / 4 else if M ≤ N then b (M - 1) else 0 := by
    intro M N a1 a2 b hG hb
    rw [show (fun lam ↦ opTTn (-1) (-1 / 2) (1 / 2) 0 1 (vielbeinMixedT
        (ttOneBosonActionTrunc M lam φt φx) flatVielbeinLor) 1) =
        fun lam ↦ -s ^ 2 / 4 + ∑ m ∈ Finset.range N, b m * lam ^ (m + 1) from funext fun lam ↦ by
      have hdv : HasDerivAt (G (a1 lam) (a2 lam))
          (1 / 2 - a1 lam * s / 2 + 3 * a2 lam * s ^ 2 / 2) s := ((((hasDerivAt_id s).div_const 2
        ).add (((hasDerivAt_pow 2 s).neg.div_const 4).const_mul (a1 lam))).add
        (((hasDerivAt_pow 3 s).div_const 2).const_mul (a2 lam))).congr_deriv (by simp; ring)
      rw [vielbeinMixedT_congr ((eventually_det_ne_zero flatVielbeinLor_det_ne_zero).mono
          (hG lam)), opTT_one_boson_eq flatVielbeinLor_det_ne_zero φt φx
          (by simpa [S_, vielbeinInvS_bosons_flat] using hdv.differentiableAt),
        vielbeinInvS_bosons_flat, hdv.deriv, ← hb lam]; dsimp [G]; ring, poly_sum_iteratedDeriv]
  refine ⟨?_, ?_, ?_⟩
  · simpa [Nat.factorial] using hpoly 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun lam E' hE' ↦ by
      simp [ttOneBosonActionTrunc_def, seedBosons_eq_vielbeinInvS hE', G, S_]; ring)
      fun lam ↦ by simp; ring
  · simpa [Nat.factorial] using hpoly 1 2 id (fun _ ↦ 0) (fun m ↦ if m = 0 then s ^ 3 / 2 else
      -(3 * s ^ 4 / 16)) (fun lam E' hE' ↦ by
        simp [ttOneBosonActionTrunc_def, seedBosons_eq_vielbeinInvS hE', G, S_]; ring)
      fun lam ↦ by simp [Finset.sum_range_succ]; ring
  · dsimp only; rw [hpoly 2 4 id (· ^ 2 / 2) (fun m ↦ if m = 0 then s ^ 3 / 2 else if m = 1 then
      -15 * s ^ 4 / 16 else if m = 2 then s ^ 5 / 2 else -(5 * s ^ 6 / 16)) (fun lam E' hE' ↦ by
        simp [ttOneBosonActionTrunc_def, seedBosons_eq_vielbeinInvS hE', Finset.sum_range_succ,
          G, S_]; ring) fun lam ↦ by simp [Finset.sum_range_succ]; ring]
    norm_num [Nat.factorial]; dsimp only [s]
/-- Closed-form $\TT$-deformed single-boson Lagrangian $s / (\sqrt{1 + 2\lambda s} + 1)$. -/
noncomputable def ttOneBosonClosed (lam s : ℝ) : ℝ := s / (Real.sqrt (1 + 2 * lam * s) + 1)
theorem ttOneBosonClosed_def (lam s : ℝ) :
    ttOneBosonClosed lam s = s / (Real.sqrt (1 + 2 * lam * s) + 1) := by
  unfold ttOneBosonClosed; rfl
theorem ttOneBosonClosed_eq_div {lam s : ℝ} (hlam : lam ≠ 0) (hs : 0 ≤ 1 + 2 * lam * s) :
    ttOneBosonClosed lam s = (Real.sqrt (1 + 2 * lam * s) - 1) / (2 * lam) := by
  have hpos : 0 < Real.sqrt (1 + 2 * lam * s) + 1 := by positivity
  rw [ttOneBosonClosed_def, div_eq_div_iff hpos.ne' (by positivity)]; nlinarith [Real.sq_sqrt hs]
/-- Order-3 Taylor expansion of `ttOneBosonActionTrunc` matches `ttOneBosonClosed`. -/
theorem ttOneBoson_order3_matches_closed_form (φt φx : EuclideanSpace ℝ (Fin 1)) (k : ℕ)
    (hk : k ≤ 3) :
    iteratedDeriv k (fun lam ↦ ttOneBosonActionTrunc 3 lam φt φx flatVielbeinLor) 0 /
        (k.factorial : ℝ) =
      iteratedDeriv k (fun lam ↦ ttOneBosonClosed lam (nonChiralS φt φx)) 0 /
        (k.factorial : ℝ) := by
  set s := nonChiralS φt φx
  let P : ℝ → ℝ := fun lam ↦
    s / 2 - lam * s ^ 2 / 4 + lam ^ 2 * s ^ 3 / 4 - 5 * lam ^ 3 * s ^ 4 / 16
  let Q : ℝ → ℝ := fun lam ↦ -7 * s ^ 5 / 16 + 7 * s ^ 6 / 32 * lam -
    5 * s ^ 7 / 32 * lam ^ 2 + 25 * s ^ 8 / 256 * lam ^ 3
  let H : ℝ → ℝ := fun lam ↦ -Q lam / (1 + lam * (ttOneBosonClosed lam s + P lam))
  have hf_cd : ContDiffAt ℝ (3 : ℕ) (fun lam ↦ ttOneBosonClosed lam s) 0 :=
    contDiffAt_const.div ((ContDiffAt.sqrt (by fun_prop) (by simp)).add contDiffAt_const)
      (by norm_num)
  have hH_cd : ContDiffAt ℝ (3 : ℕ) H 0 := ((by dsimp [Q]; fun_prop : ContDiffAt ℝ (3 : ℕ) Q 0
    ).neg).div (contDiffAt_const.add (contDiffAt_id.mul (hf_cd.add (by dsimp [P]; fun_prop))))
    (by norm_num)
  have hev : (fun lam ↦ ttOneBosonClosed lam s - P lam) =ᶠ[𝓝 (0 : ℝ)]
      fun lam ↦ lam ^ 4 * H lam := by
    have hca : ContinuousAt (fun lam ↦ 1 + lam * (ttOneBosonClosed lam s + P lam)) 0 :=
      continuousAt_const.add (continuousAt_id.mul
        (hf_cd.continuousAt.add (by dsimp [P]; fun_prop)))
    filter_upwards [((by fun_prop : Continuous fun x : ℝ ↦ 1 + 2 * x * s).isOpen_preimage _
      isOpen_Ioi).mem_nhds (by simp : (0 : ℝ) < _), hca.eventually_ne (by simp : (1 : ℝ) + _ ≠ 0)]
      with lam hpos hden
    have hquad : ttOneBosonClosed lam s + lam * ttOneBosonClosed lam s ^ 2 = s / 2 := by
      rw [ttOneBosonClosed_def]
      field_simp [(add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos).ne']
      linear_combination -s * (by simpa [mul_comm, mul_assoc] using Real.sq_sqrt hpos.le :
        Real.sqrt (1 + s * 2 * lam) ^ 2 = 1 + 2 * lam * s)
    have hPquad : P lam + lam * P lam ^ 2 - s / 2 = lam ^ 4 * Q lam := by dsimp [P, Q]; ring
    change _ = lam ^ 4 * (-Q lam / (1 + lam * (ttOneBosonClosed lam s + P lam)))
    field_simp [hden]; linarith
  have hzero : iteratedDeriv k (fun lam ↦ ttOneBosonClosed lam s - P lam) 0 = 0 := by
    rw [hev.iteratedDeriv_eq k, show (fun lam : ℝ ↦ lam ^ 4 * H lam) =
        (fun lam ↦ lam ^ 4) * H from rfl,
      iteratedDeriv_mul (by fun_prop) (hH_cd.of_le (by exact_mod_cast hk))]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hik : i < 4 := by have := Finset.mem_range.mp hi; omega
      simp [show iteratedDeriv i (fun x : ℝ ↦ x ^ 4) 0 = 0 by
        rw [iteratedDeriv_fun_pow_zero]; simp [hik.ne]]
  rw [show (fun lam ↦ ttOneBosonClosed lam s - P lam) =
      (fun lam ↦ ttOneBosonClosed lam s) - P from rfl,
    iteratedDeriv_sub (hf_cd.of_le (by exact_mod_cast hk)) (by dsimp [P]; fun_prop),
    sub_eq_zero] at hzero
  rw [show (fun lam ↦ ttOneBosonActionTrunc 3 lam φt φx flatVielbeinLor) = P by
    ext lam; simp [ttOneBosonActionTrunc_def, seedBosons_flat, flatVielbeinLor_det,
      Finset.sum_range_succ, vielbeinInvS_bosons_flat, P]; ring, hzero]

/-! ### 6. Example (d): $\TT^{1/3}$ Flow for $N$ Bosons to $\mathcal{O}(\lambda^3)$ -/

/-- Perturbative $\TT^{1/3}$ coefficients for $N$ bosons. -/
noncomputable def ttOneThirdCoeffs (s q : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then q ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (5 / 3 : ℝ)
  else if m = 1 then s / (9 * (2 : ℝ) ^ (1 / 3 : ℝ) * q ^ (1 / 3 : ℝ))
  else if m = 2 then (3 * q - 4 * s ^ 2) / (216 * q) else 0
@[simp] theorem ttOneThirdCoeffs_def (s q : ℝ) (m : ℕ) : ttOneThirdCoeffs s q m =
    if m = 0 then q ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (5 / 3 : ℝ)
    else if m = 1 then s / (9 * (2 : ℝ) ^ (1 / 3 : ℝ) * q ^ (1 / 3 : ℝ))
    else if m = 2 then (3 * q - 4 * s ^ 2) / (216 * q) else 0 := by unfold ttOneThirdCoeffs; rfl
/-- Order-$M$ $\TT^{1/3}$-deformed vielbein action density for $N$ bosons. -/
noncomputable def ttOneThirdActionTrunc {N : ℕ} (M : ℕ) (lam : ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  seedBosons E φt φx + ∑ m ∈ Finset.range M, (lam ^ (m + 1) / (m + 1 : ℝ)) * E.det *
    ttOneThirdCoeffs (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E)
      (vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E) m
theorem ttOneThirdActionTrunc_def {N : ℕ} (M : ℕ) (lam : ℝ) (φt φx : EuclideanSpace ℝ (Fin N))
    (E : Matrix (Fin 2) (Fin 2) ℝ) : ttOneThirdActionTrunc M lam φt φx E = seedBosons E φt φx +
      ∑ m ∈ Finset.range M, (lam ^ (m + 1) / (m + 1 : ℝ)) * E.det *
        ttOneThirdCoeffs (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E)
          (vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E) m := by
  unfold ttOneThirdActionTrunc; rfl
private lemma rpow_oneThird_poly {a₁ a₂ b₁ b₂ q : ℝ} (hq : 0 < q) :
    let U : ℝ → ℝ := fun x ↦ -(x * a₁ + x ^ 2 * a₂) ^ 2 + (1 / 2 + x * b₁ + x ^ 2 * b₂) ^ 2 * q
    deriv (fun x ↦ (1 / 2 : ℝ) * U x ^ (1 / 3 : ℝ)) 0 =
      (1 / 6 : ℝ) * (q / 4) ^ ((1 / 3 : ℝ) - 1) * (b₁ * q) ∧
    iteratedDeriv 2 (fun x ↦ (1 / 2 : ℝ) * U x ^ (1 / 3 : ℝ)) 0 / 2 =
      (1 / 12 : ℝ) * (-(2 / 3 : ℝ) * (q / 4) ^ (-(2 / 3 : ℝ) - 1) * (b₁ * q) ^ 2 +
        (q / 4) ^ ((1 / 3 : ℝ) - 1) * (-2 * a₁ ^ 2 + 2 * (b₁ ^ 2 + b₂) * q)) := by
  let U : ℝ → ℝ := fun x ↦ -(x * a₁ + x ^ 2 * a₂) ^ 2 + (1 / 2 + x * b₁ + x ^ 2 * b₂) ^ 2 * q
  let Ud : ℝ → ℝ := fun x ↦ -2 * ((x * a₁ + x ^ 2 * a₂) * (a₁ + 2 * x * a₂)) +
    2 * ((1 / 2 + x * b₁ + x ^ 2 * b₂) * (b₁ + 2 * x * b₂)) * q
  have hqp : ∀ c0 c1 c2 x : ℝ, HasDerivAt (fun t ↦ c0 + t * c1 + t ^ 2 * c2) (c1 + 2 * x * c2) x :=
    fun c0 c1 c2 x ↦ (((hasDerivAt_const x c0).add ((hasDerivAt_id x).mul_const c1)).add
      ((hasDerivAt_pow 2 x).mul_const c2)).congr_deriv (by simp)
  have hU0 : U 0 = q / 4 := by simp [U]; ring
  have hUd : ∀ x, HasDerivAt U (Ud x) x := fun x ↦ ((((hqp 0 a₁ a₂ x).fun_pow 2).neg.add
    (((hqp (1 / 2) b₁ b₂ x).fun_pow 2).mul_const q)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [U])).congr_deriv (by dsimp [Ud]; ring)
  refine ⟨(((Real.hasDerivAt_rpow_const (Or.inl (hU0 ▸ by positivity))).comp 0 (hUd 0)).const_mul
    (1 / 2 : ℝ)).congr_deriv (by rw [hU0]; dsimp [Ud]; norm_num; ring) |>.deriv, ?_⟩
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt (fun t ↦ (1 / 2 : ℝ) * U t ^ (1 / 3 : ℝ))
      ((1 / 6 : ℝ) * U x ^ (-(2 / 3 : ℝ)) * Ud x) x := by
    filter_upwards [((by dsimp [U]; fun_prop : Continuous U).isOpen_preimage _
      isOpen_Ioi).mem_nhds (show (0 : ℝ) < U 0 by rw [hU0]; positivity)] with x hx
    exact (((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).comp x (hUd x)).const_mul
      (1 / 2 : ℝ)).congr_deriv (by norm_num; ring)
  have hUd' : HasDerivAt Ud (-2 * a₁ ^ 2 + 2 * (b₁ ^ 2 + b₂) * q) 0 :=
    ((((hqp 0 a₁ a₂ 0).mul (((hasDerivAt_id 0).const_mul 2).mul_const a₂ |>.const_add a₁)
      ).const_mul (-2)).add ((((hqp (1 / 2) b₁ b₂ 0).mul
      (((hasDerivAt_id 0).const_mul 2).mul_const b₂ |>.const_add b₁)).const_mul 2).mul_const
      q)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by dsimp [Ud]; ring)
      |>.congr_deriv (by norm_num; ring)
  have hd2 := ((((Real.hasDerivAt_rpow_const (p := -(2 / 3 : ℝ)) (Or.inl (hU0 ▸ by
    positivity))).comp 0 (hUd 0)).const_mul (1 / 6 : ℝ)).mul hUd').deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq (hnear.mono fun _ h ↦
      h.deriv), show (fun x ↦ (1 / 6 : ℝ) * U x ^ (-(2 / 3 : ℝ)) * Ud x) =
      (fun x ↦ (1 / 6 : ℝ) * ((fun y ↦ y ^ (-(2 / 3 : ℝ))) ∘ U) x) * Ud from rfl, hd2]
  simp only [Function.comp_def, hU0, show Ud 0 = b₁ * q by simp [Ud],
    show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num]; ring
/-- $\TT^{1/3}$ perturbative coefficients $\TT^{1/3}_0, \TT^{1/3}_1, \TT^{1/3}_2$
at flat space. -/
theorem ttOneThird_coeffs_flat {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N))
    (hq : 0 < ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2) :
    let s := nonChiralS φt φx; let q := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2
    let T3 := fun m ↦ iteratedDeriv m (fun lam ↦ opTTn (1 / 2) (-1 / 2) (1 / 2) 0 (1 / 3)
      (vielbeinMixedT (ttOneThirdActionTrunc m lam φt φx) flatVielbeinLor) 1) 0 /
      (m.factorial : ℝ)
    T3 0 = q ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (5 / 3 : ℝ) ∧
    T3 1 = s / (9 * (2 : ℝ) ^ (1 / 3 : ℝ) * q ^ (1 / 3 : ℝ)) ∧
    T3 2 = -(‖φt‖ ^ 4 + ‖φx‖ ^ 4 + 12 * (@inner ℝ _ _ φt φx) ^ 2 -
      14 * ‖φt‖ ^ 2 * ‖φx‖ ^ 2) / (216 * q) := by
  set s := nonChiralS φt φx; set q := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2
  set r : ℝ := q ^ (1 / 3 : ℝ); set t : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have hr3 : r ^ 3 = q := by rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hq.le]; norm_num
  have ht3 : t ^ 3 = 2 := by rw [← Real.rpow_natCast t 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have ht6 : t ^ 6 = 4 := by rw [show t ^ 6 = (t ^ 3) ^ 2 by ring, ht3]; norm_num
  have h253 : (2 : ℝ) ^ (5 / 3 : ℝ) = 2 * t ^ 2 := by
    rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.rpow_natCast t 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have hq4 : (q / 4) ^ (1 / 3 : ℝ) = r / t ^ 2 := by
    rw [Real.div_rpow hq.le (by norm_num), show (4 : ℝ) ^ (1 / 3 : ℝ) = t ^ 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast t 2, ← Real.rpow_mul (by norm_num)]
      norm_num]
  have hqn : ∀ k : ℕ, (q / 4) ^ (-(k : ℝ) / 3) = (t ^ 2 / r) ^ k := fun k ↦ by
    rw [show -(k : ℝ) / 3 = -((1 / 3 : ℝ) * (k : ℝ)) by ring, Real.rpow_neg (by positivity),
      Real.rpow_mul (by positivity), hq4, Real.rpow_natCast, ← inv_pow, inv_div]
  let G : ℝ → ℝ → ℝ → ℝ → ℝ := fun a1 a2 u v ↦ u / 2 + (a1 / (2 : ℝ) ^ (5 / 3 : ℝ)) *
    v ^ (1 / 3 : ℝ) + (a2 / (9 * (2 : ℝ) ^ (1 / 3 : ℝ))) * (u * (v ^ (1 / 3 : ℝ))⁻¹)
  let cA1 := -r / (6 * t ^ 2); let cA2 := -s / (27 * t * r)
  let cB1 := s / (3 * t ^ 2 * r ^ 2); let cB2 := (3 * r ^ 3 - 2 * s ^ 2) / (54 * t * r ^ 4)
  have hM : ∀ (M : ℕ) (k1 k2 : ℝ), (∀ lam (E' : Matrix (Fin 2) (Fin 2) ℝ), E'.det ≠ 0 →
      ttOneThirdActionTrunc M lam φt φx E' = E'.det * G (k1 * lam) (k2 * lam ^ 2 / 2)
        (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E')
        (vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E')) →
      (fun lam ↦ opTTn (1 / 2) (-1 / 2) (1 / 2) 0 (1 / 3) (vielbeinMixedT
        (ttOneThirdActionTrunc M lam φt φx) flatVielbeinLor) 1) = fun lam ↦ (1 / 2 : ℝ) *
        (-(lam * (k1 * cA1) + lam ^ 2 * (k2 * cA2)) ^ 2 +
          (1 / 2 + lam * (k1 * cB1) + lam ^ 2 * (k2 * cB2)) ^ 2 * q) ^ (1 / 3 : ℝ) := by
    intro M k1 k2 h; ext lam; set a1 := k1 * lam; set a2 := k2 * lam ^ 2 / 2
    have hpow : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 ^ (1 / 3 : ℝ)) (s, q) :=
      (differentiableAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).rpow (differentiableAt_const _) hq.ne'
    have hdv := Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hq.ne')
    have hS : HasDerivAt (fun u ↦ G a1 a2 u q) (1 / 2 + a2 / (9 * t * r)) s :=
      ((((hasDerivAt_id s).div_const 2).add_const _).fun_add
        (((hasDerivAt_id s).mul_const r⁻¹).const_mul (a2 / (9 * t)))).congr_deriv (by simp; ring)
    have hP : HasDerivAt (G a1 a2 s) (a1 / (6 * t ^ 2 * r ^ 2) - a2 * s / (27 * t * r ^ 4)) q :=
      (((hasDerivAt_const q (s / 2)).fun_add (hdv.const_mul _)).fun_add
        (((hdv.fun_inv hr.ne').const_mul s).const_mul (a2 / (9 * t)))).congr_deriv (by
          rw [show q ^ ((1 / 3 : ℝ) - 1) = (r ^ 2)⁻¹ by
            rw [show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num, Real.rpow_neg hq.le,
              ← Real.rpow_natCast r 2, ← Real.rpow_mul hq.le]; norm_num, h253]
          field_simp [hr.ne', ht.ne']; ring)
    rw [opTTn_flat_bosons_of_sq φt φx (1 / 2) (-1 / 2) (1 / 2) 0 (1 / 3) (G a1 a2)
      (((by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 / 2) (s, q)).add
        (hpow.const_mul _)).add
        ((differentiableAt_fst.fun_mul (hpow.fun_inv hr.ne')).const_mul _)) hS hP (h lam),
      add_zero]
    congr 2; dsimp [G, a1, a2, cA1, cA2, cB1, cB2]
    have hs0 : nonChiralS φt φx = s := rfl; have hq0 : ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 = q := rfl
    have hq' : q ^ (1 / 3 : ℝ) = r := rfl; have ht' : (2 : ℝ) ^ (1 / 3 : ℝ) = t := rfl
    rw [hs0, hq0, hq', ht', h253, ← hr3]; field_simp [hr.ne', ht.ne']; ring
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congrFun (hM 0 0 0 fun lam E' hE' ↦ by
      simp [ttOneThirdActionTrunc_def, seedBosons_eq_vielbeinInvS hE', G]; ring) 0
    dsimp only; rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, h0,
      show -(0 * (0 * cA1) + 0 ^ 2 * (0 * cA2)) ^ 2 + (1 / 2 + 0 * (0 * cB1) + 0 ^ 2 *
        (0 * cB2)) ^ 2 * q = q / 4 by ring, hq4, h253]; change _ = r / (2 * t ^ 2); ring
  · have h1 := hM 1 1 0 fun lam E' hE' ↦ by
      simp [ttOneThirdActionTrunc_def, seedBosons_eq_vielbeinInvS hE', G, div_eq_mul_inv]; ring
    simp only [one_mul, zero_mul] at h1
    dsimp only; rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, h1,
      (rpow_oneThird_poly (a₁ := cA1) (a₂ := 0) (b₁ := cB1) (b₂ := 0) hq).1,
      show (1 / 3 : ℝ) - 1 = -(2 : ℕ) / 3 by norm_num, hqn 2]
    change _ = s / (9 * t * r); dsimp only [cB1]; rw [← hr3]
    field_simp [hr.ne', ht.ne']; ring_nf; rw [ht3]; ring
  · have h2f := hM 2 1 1 fun lam E' hE' ↦ by
      simp [ttOneThirdActionTrunc_def, seedBosons_eq_vielbeinInvS hE', G, Finset.sum_range_succ,
        div_eq_mul_inv]; ring
    simp only [one_mul] at h2f
    have h2 : iteratedDeriv 2 (fun lam ↦ opTTn (1 / 2) (-1 / 2) (1 / 2) 0 (1 / 3)
        (vielbeinMixedT (ttOneThirdActionTrunc 2 lam φt φx) flatVielbeinLor) 1) 0 / 2 =
        (3 * q - 4 * s ^ 2) / (216 * q) := by
      rw [h2f, (rpow_oneThird_poly (a₁ := cA1) (a₂ := cA2) (b₁ := cB1) (b₂ := cB2) hq).2,
        show -(2 / 3 : ℝ) - 1 = -(5 : ℕ) / 3 by norm_num, show (1 / 3 : ℝ) - 1 = -(2 : ℕ) / 3 by
          norm_num, hqn 5, hqn 2, ← hr3]
      dsimp only [cA1, cB1, cB2]; field_simp [hr.ne', ht.ne']; ring_nf; rw [ht3, ht6]; ring
    dsimp only; rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial], h2,
      show q = ‖φt‖ ^ 4 + ‖φx‖ ^ 4 - 4 * (@inner ℝ _ _ φt φx) ^ 2 + 2 * ‖φt‖ ^ 2 * ‖φx‖ ^ 2 by
        dsimp only [q]; rw [← two_mul_nonChiralP2_sub_sq, nonChiralP2_def, nonChiralS_def]; ring,
      show s = -‖φt‖ ^ 2 + ‖φx‖ ^ 2 from nonChiralS_def φt φx]; ring
/-- Order-3 $\TT^{1/3}$ expansion at flat space. -/
theorem ttOneThird_order3_expansion {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N))
    (hq : 0 < ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2) :
    let L := fun lam ↦ ttOneThirdActionTrunc 3 lam φt φx flatVielbeinLor
    let q := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2
    let T3 := fun m ↦ iteratedDeriv m (fun lam ↦ opTTn (1 / 2) (-1 / 2) (1 / 2) 0 (1 / 3)
      (vielbeinMixedT (ttOneThirdActionTrunc m lam φt φx) flatVielbeinLor) 1) 0 /
      (m.factorial : ℝ)
    L 0 = nonChiralS φt φx / 2 ∧
    deriv L 0 = T3 0 ∧ T3 0 = q ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (5 / 3 : ℝ) ∧
    iteratedDeriv 2 L 0 / 2 = T3 1 / 2 ∧
    T3 1 / 2 = nonChiralS φt φx / (9 * (2 : ℝ) ^ (4 / 3 : ℝ) * q ^ (1 / 3 : ℝ)) ∧
    iteratedDeriv 3 L 0 / 6 = T3 2 / 3 ∧
    T3 2 / 3 = -(‖φt‖ ^ 4 + ‖φx‖ ^ 4 + 12 * (@inner ℝ _ _ φt φx) ^ 2 -
      14 * ‖φt‖ ^ 2 * ‖φx‖ ^ 2) / (648 * q) := by
  have ⟨hT0, hT1, hT2⟩ := ttOneThird_coeffs_flat φt φx hq
  have h := fun k ↦ (show (fun lam ↦ ttOneThirdActionTrunc 3 lam φt φx flatVielbeinLor) =
      perturbativeActionTrunc (nonChiralS φt φx / 2) 1
        (ttOneThirdCoeffs (nonChiralS φt φx) (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2)) 3 from
    funext fun lam ↦ by simp [ttOneThirdActionTrunc_def, perturbativeActionTrunc_def,
      seedBosons_flat, flatVielbeinLor_det, vielbeinInvS_bosons_flat, vielbeinInvQ_bosons_flat]) ▸
    perturbativeActionTrunc_iteratedDeriv (nonChiralS φt φx / 2) 1
      (ttOneThirdCoeffs (nonChiralS φt φx) (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2)) 3 k
  have h243 : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hnum : -(‖φt‖ ^ 4 + ‖φx‖ ^ 4 + 12 * (@inner ℝ _ _ φt φx) ^ 2 -
      14 * ‖φt‖ ^ 2 * ‖φx‖ ^ 2) = 3 * (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2) -
      4 * nonChiralS φt φx ^ 2 := by
    rw [← two_mul_nonChiralP2_sub_sq, nonChiralP2_def, nonChiralS_def]; ring
  refine ⟨by simpa using h 0, by rw [hT0]; simpa using h 1, hT0,
    by have h2 := h 2; norm_num [Nat.factorial] at h2; rw [h2, hT1],
    by rw [hT1, h243]; ring,
    by have h3 := h 3; norm_num [Nat.factorial] at h3; rw [h3, hT2]; simp [hnum],
    by rw [hT2]; ring⟩

/-! ### 7. Example (e): General $\TT^n$ Flow for $N$ Bosons to $\mathcal{O}(g^2)$ -/

/-- Order-1 general $\TT^n$-deformed vielbein action density for $N$ bosons. -/
noncomputable def ttnBosonOrder1Trunc {N : ℕ} (c1 c3 c4 n g : ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  seedBosons E φt φx + g * E.det * (c1 / (2 : ℝ) ^ n *
    (c3 * vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E) ^ n + c4)
theorem ttnBosonOrder1Trunc_def {N : ℕ} (c1 c3 c4 n g : ℝ) (φt φx : EuclideanSpace ℝ (Fin N))
    (E : Matrix (Fin 2) (Fin 2) ℝ) : ttnBosonOrder1Trunc c1 c3 c4 n g φt φx E =
      seedBosons E φt φx + g * E.det * (c1 / (2 : ℝ) ^ n *
        (c3 * vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E) ^ n + c4) := by
  unfold ttnBosonOrder1Trunc; rfl
/-- General $\TT^n$ perturbative coefficients $\TT^n_0$ and $\TT^n_1$ at flat space for $N$
bosons and arbitrary $(c_1, c_2, c_3, c_4, n)$, verifying the $2^{2n-3}$ prefactor. -/
theorem ttnBoson_order0_order1_flat {N : ℕ} (c1 c2 c3 c4 n : ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (hc3q : 0 < c3 * (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2)) :
    let s := nonChiralS φt φx; let q := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2
    opTTn c1 c2 c3 c4 n (vielbeinMixedT (fun E' ↦ seedBosons E' φt φx) flatVielbeinLor) 1 =
      c1 / (2 : ℝ) ^ n * (c3 * q) ^ n + c4 ∧
    deriv (fun g ↦ opTTn c1 c2 c3 c4 n
      (vielbeinMixedT (ttnBosonOrder1Trunc c1 c3 c4 n g φt φx) flatVielbeinLor) 1) 0 =
      c1 ^ 2 * c3 * n ^ 2 / (2 : ℝ) ^ (2 * n - 3) * s * (c3 * q) ^ (2 * n - 1) := by
  set s := nonChiralS φt φx; set q := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2
  let G : ℝ → ℝ → ℝ → ℝ := fun g u v ↦ u / 2 + g * (c1 / (2 : ℝ) ^ n * (c3 * v) ^ n + c4)
  let dP := c1 / (2 : ℝ) ^ n * (n * (c3 * q) ^ (n - 1) * c3)
  let W : ℝ → ℝ := fun g ↦ (4 * c2 + 2 * c3) * (g * (2 * q * dP -
    (c1 / (2 : ℝ) ^ n * (c3 * q) ^ n + c4))) ^ 2 + 2 * c3 * (1 / 2 + g * (2 * s * dP)) ^ 2 * q
  have hOp : ∀ g, opTTn c1 c2 c3 c4 n (vielbeinMixedT (ttnBosonOrder1Trunc c1 c3 c4 n g φt φx)
      flatVielbeinLor) 1 = c1 * W g ^ n + c4 := fun g ↦ by
    have hP : HasDerivAt (G g s) (g * dP) q := (((((Real.hasDerivAt_rpow_const (p := n)
      (Or.inl hc3q.ne')).comp q ((hasDerivAt_id q).const_mul c3)).const_mul
      (c1 / (2 : ℝ) ^ n)).add_const c4).const_mul g).const_add (s / 2) |>.congr_deriv (by
        dsimp only [dP, Function.comp_def]; simp)
    rw [opTTn_flat_bosons_of_sq φt φx c1 c2 c3 c4 n (G g) ((by fun_prop : DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ p.1 / 2) (s, q)).add ((((((differentiableAt_snd (𝕜 := ℝ) (E := ℝ)
          (F := ℝ)).const_mul c3).rpow (differentiableAt_const _) hc3q.ne').const_mul _).add
          (differentiableAt_const _)).const_mul g))
      (((hasDerivAt_id s).div_const 2).add_const _) hP fun E' hE' ↦ by
        simp only [ttnBosonOrder1Trunc_def, seedBosons_eq_vielbeinInvS hE', G]; ring]
    dsimp only [W, G]; exact congrArg (fun x ↦ c1 * x ^ n + c4) (by ring)
  have hW0 : W 0 = c3 * q / 2 := by simp [W]; ring
  refine ⟨by rw [show (fun E' ↦ seedBosons E' φt φx) = ttnBosonOrder1Trunc c1 c3 c4 n 0 φt φx
      from funext fun E' ↦ by simp [ttnBosonOrder1Trunc_def], hOp 0, hW0,
      Real.div_rpow hc3q.le (by norm_num)]; ring, ?_⟩
  have hW_d : HasDerivAt W (2 * c3 * (2 * s * dP) * q) 0 :=
    ((((((hasDerivAt_id (0 : ℝ)).mul_const _).fun_pow 2).const_mul (4 * c2 + 2 * c3)).add
      ((((((hasDerivAt_id (0 : ℝ)).mul_const (2 * s * dP)).const_add (1 / 2 : ℝ)).fun_pow
        2).const_mul (2 * c3)).mul_const q))).congr_deriv (by simp)
  have hd : deriv (fun x ↦ c1 * W x ^ n + c4) 0 =
      c1 * (n * W 0 ^ (n - 1) * (2 * c3 * (2 * s * dP) * q)) :=
    ((((Real.hasDerivAt_rpow_const (p := n) (Or.inl (by rw [hW0]; positivity))).comp
      0 hW_d).const_mul c1).add_const c4).deriv
  rw [funext hOp, hd, hW0, Real.div_rpow hc3q.le (by norm_num),
    show (c3 * q) ^ (2 * n - 1) = (c3 * q) ^ (n - 1) * (c3 * q) ^ (n - 1) * (c3 * q) by
      rw [← Real.rpow_add hc3q, ← Real.rpow_add_one hc3q.ne']; congr 1; ring,
    show (2 : ℝ) ^ (2 * n - 3) = (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ n / 4 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, eq_div_iff (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring]
  dsimp only [dP]
  field_simp [(by positivity : (2 : ℝ) ^ (n - 1) ≠ 0), (by positivity : (2 : ℝ) ^ n ≠ 0)]; ring

/-! ### 8. General $f(\tensor{T}{^\alpha_\alpha}, T^{\alpha\beta} T_{\alpha\beta})$ Flow
to $\mathcal{O}(g^2)$ (`v3.tex:2824-2869`) -/

/-- Perturbative coefficients $f_0, f_1$ for a general stress-tensor flow driven by
$f(z, x) = f(T^\alpha{}_\alpha, T^{\alpha\beta} T_{\alpha\beta})$ on $N$ free massless bosons
with $y = S$ and $x = Q / 2$. When $\partial_z f(0, x) = 0$, $f_1 = 4 x y (\partial_x f(0, x))^2$.
-/
noncomputable def generalTTfCoeffs (f : ℝ → ℝ → ℝ) (y x : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then f 0 x
  else if m = 1 then
    deriv (fun z ↦ f z x) 0 * (4 * x * deriv (fun u ↦ f 0 u) x - 2 * f 0 x) +
      4 * x * y * deriv (fun u ↦ f 0 u) x ^ 2
  else 0
theorem generalTTfCoeffs_def (f : ℝ → ℝ → ℝ) (y x : ℝ) (m : ℕ) :
    generalTTfCoeffs f y x m =
      if m = 0 then f 0 x
      else if m = 1 then
        deriv (fun z ↦ f z x) 0 * (4 * x * deriv (fun u ↦ f 0 u) x - 2 * f 0 x) +
          4 * x * y * deriv (fun u ↦ f 0 u) x ^ 2
      else 0 := by
  unfold generalTTfCoeffs; rfl

/-- Order-$M$ perturbative action density for a general stress-tensor flow $f(z, x)$ on $N$
bosons (`v3.tex:2829-2848`). -/
noncomputable def generalTTfActionTrunc {N : ℕ} (M : ℕ) (f : ℝ → ℝ → ℝ) (g : ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  seedBosons E φt φx + ∑ m ∈ Finset.range M, (g ^ (m + 1) / (m + 1 : ℝ)) * E.det *
    generalTTfCoeffs f (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E)
      (vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E / 2) m
theorem generalTTfActionTrunc_def {N : ℕ} (M : ℕ) (f : ℝ → ℝ → ℝ) (g : ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    generalTTfActionTrunc M f g φt φx E = seedBosons E φt φx +
      ∑ m ∈ Finset.range M, (g ^ (m + 1) / (m + 1 : ℝ)) * E.det *
        generalTTfCoeffs f (vielbeinInvS lightConeMetricLor (bosonGradMat φt φx) E)
          (vielbeinInvQ lightConeMetricLor (bosonGradMat φt φx) E / 2) m := by
  unfold generalTTfActionTrunc; rfl

/-- General $f(T^\alpha{}_\alpha, T^{\alpha\beta} T_{\alpha\beta})$ perturbative coefficients
$f_0|_{\text{flat}}$ and $f_1|_{\text{flat}}$ for $N$ bosons and an arbitrary differentiable
function $f(z, x)$, including the exact $\partial_z f(0, x)$ trace contribution. -/
theorem generalTTf_order0_order1_flat {N : ℕ} (f : ℝ → ℝ → ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N))
    (hf : DifferentiableAt ℝ (Function.uncurry f)
      (0, ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 / 2)) :
    let y := nonChiralS φt φx
    let x := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 / 2
    opTTf f (vielbeinMixedT (fun E' ↦ seedBosons E' φt φx) flatVielbeinLor) 1 = f 0 x ∧
    deriv (fun g ↦ opTTf f
      (vielbeinMixedT (generalTTfActionTrunc 1 f g φt φx) flatVielbeinLor) 1) 0 =
      deriv (fun z ↦ f z x) 0 * (4 * x * deriv (fun u ↦ f 0 u) x - 2 * f 0 x) +
        4 * x * y * deriv (fun u ↦ f 0 u) x ^ 2 := by
  set y := nonChiralS φt φx
  set q := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2
  set x := q / 2
  set dz := deriv (fun z ↦ f z x) 0
  set dx := deriv (fun u ↦ f 0 u) x
  have hFx : DifferentiableAt ℝ (fun u ↦ f 0 u) x :=
    hf.comp x ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
  let G : ℝ → ℝ → ℝ → ℝ := fun g u v ↦ u / 2 + g * f 0 (v / 2)
  let Z : ℝ → ℝ := fun g ↦ g * (4 * x * dx - 2 * f 0 x)
  let W : ℝ → ℝ := fun g ↦ Z g ^ 2 / 2 + x * (1 + 2 * g * y * dx) ^ 2
  have hOp : ∀ g, opTTf f
      (vielbeinMixedT (generalTTfActionTrunc 1 f g φt φx) flatVielbeinLor) 1 =
      f (Z g) (W g) := fun g ↦ by
    have hG : DifferentiableAt ℝ (Function.uncurry (G g)) (y, q) :=
      (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 / 2) (y, q)).add
        ((hFx.comp (y, q)
          (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 / 2) (y, q))).const_mul g)
    have hS : HasDerivAt (fun u ↦ G g u q) (1 / 2) y := by
      simpa [G] using ((hasDerivAt_id y).div_const 2).add_const (g * f 0 (q / 2))
    have hP : HasDerivAt (G g y) (g * dx / 2) q := by
      simpa [G] using
        ((((hFx.hasDerivAt.comp q ((hasDerivAt_id q).div_const 2)).const_mul g).const_add
          (y / 2)).congr_deriv (by dsimp only [dx, x]; ring))
    rw [opTTf_flat_bosons_of_sq φt φx f (G g) hG hS hP fun E' hE' ↦ by
      simp only [generalTTfActionTrunc_def, seedBosons_eq_vielbeinInvS hE', Finset.range_one,
        Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one, generalTTfCoeffs_def,
        ↓reduceIte, G]
      ring]
    dsimp only [G, Z, W, x]; congr 1 <;> ring
  have h0 : opTTf f (vielbeinMixedT (fun E' ↦ seedBosons E' φt φx) flatVielbeinLor) 1 =
      f 0 x := by
    rw [show (fun E' ↦ seedBosons E' φt φx) = generalTTfActionTrunc 1 f 0 φt φx from
      funext fun E' ↦ by simp [generalTTfActionTrunc_def], hOp 0]
    simp [Z, W]
  refine ⟨h0, ?_⟩
  have hZ : HasDerivAt Z (4 * x * dx - 2 * f 0 x) 0 := by
    simpa [Z] using (hasDerivAt_id (0 : ℝ)).mul_const (4 * x * dx - 2 * f 0 x)
  have hW : HasDerivAt W (4 * x * y * dx) 0 := by
    have hZ2 : HasDerivAt (fun g ↦ Z g ^ 2 / 2) 0 0 := by
      simpa [Z] using ((hZ.fun_pow 2).div_const 2).congr_deriv (by simp [Z])
    have hlin : HasDerivAt (fun g ↦ 1 + 2 * g * y * dx) (2 * y * dx) 0 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (2 * y * dx)).const_add 1
    have hW2 : HasDerivAt (fun g ↦ x * (1 + 2 * g * y * dx) ^ 2) (4 * x * y * dx) 0 := by
      simpa using ((hlin.fun_pow 2).const_mul x).congr_deriv (by simp; ring)
    simpa [W] using hZ2.fun_add hW2
  have hZW0 : (Z 0, W 0) = (0, x) := by simp [Z, W]
  have hf0 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (0, x))
      (Z 0, W 0) := by simpa [hZW0] using hf.hasFDerivAt
  have hcomp := (HasFDerivAt.comp (0 : ℝ) hf0 (hZ.hasFDerivAt.prodMk hW.hasFDerivAt)).hasDerivAt
  rw [funext hOp, show (fun g ↦ f (Z g) (W g)) = Function.uncurry f ∘ fun g ↦ (Z g, W g) from rfl,
    hcomp.deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, partialS_partialP_fderiv hf, partialS_def,
    partialP_def]
  dsimp only [dz, dx]; ring

/-- Order-2 Taylor expansion of `generalTTfActionTrunc` at flat space matches $y/2$, $f(0, x)$,
and $f_1 / 2$. -/
theorem generalTTf_order2_expansion {N : ℕ} (f : ℝ → ℝ → ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N)) :
    let y := nonChiralS φt φx; let x := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 / 2
    let L := fun g ↦ generalTTfActionTrunc 2 f g φt φx flatVielbeinLor
    (∀ g, L g = y / 2 + g * f 0 x + (g ^ 2 / 2) *
      (deriv (fun z ↦ f z x) 0 * (4 * x * deriv (fun u ↦ f 0 u) x - 2 * f 0 x) +
        4 * x * y * deriv (fun u ↦ f 0 u) x ^ 2)) ∧
    L 0 = y / 2 ∧ deriv L 0 = f 0 x ∧
    iteratedDeriv 2 L 0 / 2 =
      deriv (fun z ↦ f z x) 0 * (2 * x * deriv (fun u ↦ f 0 u) x - f 0 x) +
        2 * x * y * deriv (fun u ↦ f 0 u) x ^ 2 := by
  intro y x L
  have hL : ∀ g, L g = y / 2 + g * f 0 x + (g ^ 2 / 2) *
      (deriv (fun z ↦ f z x) 0 * (4 * x * deriv (fun u ↦ f 0 u) x - 2 * f 0 x) +
        4 * x * y * deriv (fun u ↦ f 0 u) x ^ 2) := fun g ↦ by
    simp only [L, generalTTfActionTrunc_def, seedBosons_flat, flatVielbeinLor_det,
      vielbeinInvS_bosons_flat, vielbeinInvQ_bosons_flat, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, generalTTfCoeffs_def]
    norm_num [y, x]; ring
  have hP : L = perturbativeActionTrunc (y / 2) 1 (generalTTfCoeffs f y x) 2 := funext fun g ↦ by
    simp only [hL g, perturbativeActionTrunc_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, generalTTfCoeffs_def]; norm_num; ring
  have hd1 := perturbativeActionTrunc_iteratedDeriv (y / 2) 1 (generalTTfCoeffs f y x) 2 1
  have hd2 := perturbativeActionTrunc_iteratedDeriv (y / 2) 1 (generalTTfCoeffs f y x) 2 2
  rw [← hP, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at hd1
  rw [← hP] at hd2; norm_num [Nat.factorial] at hd2
  refine ⟨hL, by simp [hL], by simpa [generalTTfCoeffs_def] using hd1, ?_⟩
  rw [hd2]; simp only [generalTTfCoeffs_def, one_ne_zero, ↓reduceIte]; ring

/-- Specialization when $\partial_z f(0, x) = 0$, matching Eqs. `eq:coeffsttgeneral` and
`eq:generalperturbative action` (`v3.tex:2829-2848`). -/
theorem generalTTf_order0_order1_flat_of_dz_zero {N : ℕ} (f : ℝ → ℝ → ℝ)
    (φt φx : EuclideanSpace ℝ (Fin N))
    (hf : DifferentiableAt ℝ (Function.uncurry f)
      (0, ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 / 2))
    (hdz : deriv (fun z ↦ f z (‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 / 2)) 0 = 0) :
    let y := nonChiralS φt φx; let x := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 / 2
    let L := fun g ↦ generalTTfActionTrunc 2 f g φt φx flatVielbeinLor
    opTTf f (vielbeinMixedT (fun E' ↦ seedBosons E' φt φx) flatVielbeinLor) 1 = f 0 x ∧
    deriv (fun g ↦ opTTf f
      (vielbeinMixedT (generalTTfActionTrunc 1 f g φt φx) flatVielbeinLor) 1) 0 =
      4 * x * y * deriv (fun u ↦ f 0 u) x ^ 2 ∧
    (∀ g, L g = y / 2 + g * f 0 x + 2 * g ^ 2 * x * y * deriv (fun u ↦ f 0 u) x ^ 2) := by
  intro y x L
  have ⟨h0, h1⟩ := generalTTf_order0_order1_flat f φt φx hf
  have ⟨hL, _, _, _⟩ := generalTTf_order2_expansion f φt φx
  refine ⟨h0, ?_, fun g ↦ ?_⟩
  · rw [h1, hdz, zero_mul, zero_add]
  · have hg := hL g; dsimp only at hg; dsimp only [L, y, x]
    rw [hg, hdz, zero_mul, zero_add]; ring

/-- Recovery of all three table entries (`v3.tex:2858-2869`, `table.png`) from
`generalTTfActionTrunc`. -/
theorem generalTTf_table_examples {N : ℕ} (φt φx : EuclideanSpace ℝ (Fin N))
    (hx : 0 < ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 / 2) :
    let y := nonChiralS φt φx; let x := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 / 2
    let fRoot := fun z u : ℝ ↦ Real.sqrt (u - z ^ 2 / 2) / Real.sqrt 2
    let fTT := fun z u : ℝ ↦ -(u - z ^ 2) / 2
    let fCube := fun z u : ℝ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (u - z ^ 2)) ^ (1 / 3 : ℝ)
    (∀ γ, generalTTfActionTrunc 2 fRoot γ φt φx flatVielbeinLor =
      y / 2 + γ * Real.sqrt (x / 2) + γ ^ 2 / 4 * y) ∧
    (∀ lam, generalTTfActionTrunc 2 fTT lam φt φx flatVielbeinLor =
      y / 2 - lam / 2 * x + lam ^ 2 / 2 * x * y) ∧
    (∀ lam, generalTTfActionTrunc 2 fCube lam φt φx flatVielbeinLor =
      y / 2 + lam / (2 : ℝ) ^ (4 / 3 : ℝ) * x ^ (1 / 3 : ℝ) +
        lam ^ 2 / (9 * (2 : ℝ) ^ (5 / 3 : ℝ)) * (y / x ^ (1 / 3 : ℝ))) := by
  intro y x fRoot fTT fCube
  have hx' : 0 < x := hx
  have hSqrt : deriv (fun u ↦ fRoot 0 u) x = 1 / (2 * Real.sqrt 2 * Real.sqrt x) :=
    ((((((hasDerivAt_id x).sub_const ((0 : ℝ) ^ 2 / 2)).sqrt (by simpa using hx'.ne')).div_const
      (Real.sqrt 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      simp [fRoot])).congr_deriv (by simp; ring)).deriv
  have hdzRoot : deriv (fun z ↦ fRoot z x) 0 = 0 := by
    have hsub : HasDerivAt (fun z : ℝ ↦ x - z ^ 2 / 2) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) x).fun_sub ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2)).congr_deriv
        (by norm_num)
    simpa [fRoot] using ((hsub.sqrt (by simpa using hx'.ne')).div_const (Real.sqrt 2)).deriv
  have hTT_dx : deriv (fun u ↦ fTT 0 u) x = -(1 / 2) :=
    (((((hasDerivAt_id x).sub_const ((0 : ℝ) ^ 2)).neg.div_const 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [fTT])).congr_deriv (by norm_num)).deriv
  have hdzTT : deriv (fun z ↦ fTT z x) 0 = 0 := by simp [fTT]
  have hhalf : (0 : ℝ) < (1 / 2 : ℝ) * (x - 0 ^ 2) := by simpa using hx'
  have hCube_dx : deriv (fun u ↦ fCube 0 u) x =
      (1 / 3 : ℝ) * x ^ (-(2 / 3 : ℝ)) / (2 : ℝ) ^ (4 / 3 : ℝ) := by
    have hlin : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (u - (0 : ℝ) ^ 2)) (1 / 2 : ℝ) x :=
      ((((hasDerivAt_id x).sub_const _).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun u ↦ fCube 0 u) ((1 / 2 : ℝ) * ((1 / 3 : ℝ) *
        ((1 / 2 : ℝ) * (x - 0 ^ 2)) ^ ((1 / 3 : ℝ) - 1) * (1 / 2 : ℝ))) x :=
      (((Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hhalf.ne')).comp x
        hlin).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp [fCube])
    rw [h1.deriv, zero_pow two_ne_zero, sub_zero, Real.mul_rpow (by positivity) hx'.le]
    have h223 : (1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
    have h243 : (2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    rw [show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num, h223, eq_div_iff (by positivity),
      show (1 / 2 : ℝ) * (1 / 3 * ((2 : ℝ) ^ (2 / 3 : ℝ) * x ^ (-(2 / 3 : ℝ))) * (1 / 2)) *
        (2 : ℝ) ^ (4 / 3 : ℝ) = ((2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) *
        (1 / 12 * x ^ (-(2 / 3 : ℝ))) by ring, h243]; ring
  have hdzCube : deriv (fun z ↦ fCube z x) 0 = 0 := by
    have hlin0 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (x - z ^ 2)) 0 0 :=
      (((hasDerivAt_const (0 : ℝ) x).fun_sub (hasDerivAt_pow 2 (0 : ℝ))).const_mul
        (1 / 2 : ℝ)).congr_deriv (by norm_num)
    simpa [fCube] using (((Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hhalf.ne')).comp
      0 hlin0).const_mul (1 / 2 : ℝ)).deriv
  have hLR := (generalTTf_order2_expansion fRoot φt φx).1
  have hLT := (generalTTf_order2_expansion fTT φt φx).1
  have hLC := (generalTTf_order2_expansion fCube φt φx).1
  refine ⟨fun γ ↦ ?_, fun lam ↦ ?_, fun lam ↦ ?_⟩
  · have h := hLR γ; dsimp only at h; dsimp only [y, x] at h hSqrt ⊢
    rw [h, hdzRoot, zero_mul, zero_add, hSqrt]
    simp only [fRoot, zero_pow two_ne_zero, zero_div, sub_zero]
    rw [Real.sqrt_div hx.le]; field_simp [hx.ne']
    ring_nf
    set r := ‖φt - φx‖ ^ 2 * ‖φt + φx‖ ^ 2 * (1 / 2)
    rw [show Real.sqrt r ^ 3 = Real.sqrt r ^ 2 * Real.sqrt r by ring,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; ring
  · have h := hLT lam; dsimp only at h; dsimp only [y, x]
    rw [h, hdzTT, zero_mul, zero_add, hTT_dx]
    simp only [fTT, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]; ring
  · have h := hLC lam; dsimp only at h; dsimp only [y, x]
    rw [h, hdzCube, zero_mul, zero_add, hCube_dx]
    simp only [fCube, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [Real.mul_rpow (by positivity) hx'.le,
      show (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) =
        x ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (4 / 3 : ℝ) by
        rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
          one_div, Real.inv_rpow (by norm_num)]; ring]
    have h53 : (2 : ℝ) ^ (5 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) / 2 := by
      rw [eq_div_iff (by norm_num), ← Real.rpow_add_one (by norm_num),
        ← Real.rpow_add (by norm_num)]; congr 1; norm_num
    have hpow : x * (x ^ (-(2 / 3 : ℝ))) ^ 2 = (x ^ (1 / 3 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast (x ^ (-(2 / 3 : ℝ))) 2, ← Real.rpow_mul hx'.le,
        ← Real.rpow_one_add' hx'.le (by norm_num), ← Real.rpow_neg hx'.le]; congr 1; norm_num
    rw [h53]
    have h243ne : (2 : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := by positivity
    have hx13ne : x ^ (1 / 3 : ℝ) ≠ 0 := by positivity
    calc y / 2 + lam * (x ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (4 / 3 : ℝ)) + lam ^ 2 / 2 * (4 * x * y *
          ((1 / 3 : ℝ) * x ^ (-(2 / 3 : ℝ)) / (2 : ℝ) ^ (4 / 3 : ℝ)) ^ 2)
        = y / 2 + lam * (x ^ (1 / 3 : ℝ) / (2 : ℝ) ^ (4 / 3 : ℝ)) + lam ^ 2 * (2 / 9) * y *
          (x * (x ^ (-(2 / 3 : ℝ))) ^ 2) / ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 2 := by ring
      _ = y / 2 + lam / (2 : ℝ) ^ (4 / 3 : ℝ) * x ^ (1 / 3 : ℝ) +
          lam ^ 2 / (9 * ((2 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) / 2)) *
            (y / x ^ (1 / 3 : ℝ)) := by rw [hpow, div_eq_mul_inv]; ring

end Papers.arxiv_2403_18242
