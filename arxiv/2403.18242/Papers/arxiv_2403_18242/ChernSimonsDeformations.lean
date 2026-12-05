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
public import Papers.arxiv_2403_18242.ChernSimonsBoundary
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Current and Stress-Tensor Deformations of Chern-Simons Boundaries (`arXiv:2403.18242`, §3.3)

Formalizes Section 3.3 of `arXiv:2403.18242v3` under standard Lean axioms:
- $J\overbar{J}$ boundary deformations and Bogoliubov field rotations (§3.3.1);
- $2 \times 2$ Cayley-Hamilton trace reduction, invariants $(S_1, S_2)$, the Fréchet Hilbert
  stress tensor, trace identities, and non-chiral repackaging (§3.3.2);
- the Euclidean vielbein stress tensor, agreement with `chiralStressTraceSq` and $\TT$ /
  root-$\TT$ operators, and preservation of the Lorentz-invariance PDE (§3.3.3).
-/

public section

open Matrix
open scoped ContDiff Topology

namespace Papers.arxiv_2403_18242

/-! ### 3.3.1 $J\overbar{J}$ Deformations and Bogoliubov Rotation -/

/-- Same-chirality current contractions vanish in the holomorphic limit $f_S = 1, f_P = 0$. -/
lemma holo_same_chirality_contraction_zero {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (Aw Awb : Fin N → ℂ) (Abarw Abarwb : Fin NBar → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, k i j * (∑ α : Fin 2, ∑ β : Fin 2,
        (wwbarInvMetric α β : ℂ) * csCurrentVec k 1 0 Aw Awb i α *
          csCurrentVec k 1 0 Aw Awb j β) = 0) ∧
    (∑ i : Fin NBar, ∑ j : Fin NBar, kBar i j * (∑ α : Fin 2, ∑ β : Fin 2,
        (wwbarInvMetric α β : ℂ) * csCurrentBarVec kBar 1 0 Abarw Abarwb i α *
          csCurrentBarVec kBar 1 0 Abarw Abarwb j β) = 0) := by
  constructor <;> refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_ <;>
    simp [Fin.sum_univ_two]

/-- Mixed-chirality contraction $C_{i\overline{j}} J^i_\alpha \overbar{J}^{\overline{j}\alpha}$
at $f_S = 1, f_P = 0$. -/
lemma holo_mixed_chirality_contraction_eq {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℂ)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℂ) (C : Matrix (Fin N) (Fin NBar) ℂ)
    (Aw Awb : Fin N → ℂ) (Abarw Abarwb : Fin NBar → ℂ) :
    ∑ i : Fin N, ∑ j : Fin NBar, C i j * (∑ α : Fin 2, ∑ β : Fin 2,
        (wwbarInvMetric α β : ℂ) * csCurrentVec k 1 0 Aw Awb i α *
          csCurrentBarVec kBar 1 0 Abarw Abarwb j β) =
      -(1 / 2 : ℂ) * ∑ i : Fin N, ∑ j : Fin NBar,
        C i j * ((k *ᵥ Aw) i * (kBar *ᵥ Abarwb) j) := by
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.sum_univ_two, Fin.isValue, wwbarInvMetric_apply, ↓reduceIte, Complex.ofReal_zero,
    zero_mul, zero_ne_one, Complex.ofReal_ofNat, csCurrentVec_apply, csCurrentBarVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, csCurrentDownW_apply, csCurrentDownWb_apply,
    csCurrentBarDownW_apply, csCurrentBarDownWb_apply, sub_self, mul_zero, zero_add, add_zero,
    sub_zero]
  rw [show C i j * (2 * (Complex.I / 4 * (1 + 1) * (k *ᵥ Aw) i) * (Complex.I / 4 * (1 + 1) *
      (kBar *ᵥ Abarwb) j)) = (Complex.I ^ 2 / 2) * (C i j * ((k *ᵥ Aw) i *
      (kBar *ᵥ Abarwb) j)) by ring, Complex.I_sq]; ring

/-- Quadratic boundary pairing $g^{\alpha\beta} A_\alpha^i \overbar{A}_\beta^i$. -/
def csBdryCross {𝕜 : Type*} [CommRing 𝕜] {N : ℕ} (gInv : Matrix (Fin 2) (Fin 2) 𝕜)
    (A Abar : Fin 2 → Fin N → 𝕜) : 𝕜 :=
  ∑ i : Fin N, ∑ α : Fin 2, ∑ β : Fin 2, gInv α β * A α i * Abar β i
theorem csBdryCross_def {𝕜 : Type*} [CommRing 𝕜] {N : ℕ} (gInv : Matrix (Fin 2) (Fin 2) 𝕜)
    (A Abar : Fin 2 → Fin N → 𝕜) :
    csBdryCross gInv A Abar =
      ∑ i : Fin N, ∑ α : Fin 2, ∑ β : Fin 2, gInv α β * A α i * Abar β i := by rw [csBdryCross]
/-- Undeformed boundary Lagrangian $\mathcal{L}_{\mathrm{bdry}}^{(0)}$. -/
def csBdryFreeL0 {𝕜 : Type*} [Field 𝕜] {N : ℕ} (gInv : Matrix (Fin 2) (Fin 2) 𝕜)
    (A Abar : Fin 2 → Fin N → 𝕜) : 𝕜 :=
  (csBdryCross gInv A A + csBdryCross gInv Abar Abar) / 2
theorem csBdryFreeL0_def {𝕜 : Type*} [Field 𝕜] {N : ℕ} (gInv : Matrix (Fin 2) (Fin 2) 𝕜)
    (A Abar : Fin 2 → Fin N → 𝕜) :
    csBdryFreeL0 gInv A Abar = (csBdryCross gInv A A + csBdryCross gInv Abar Abar) / 2 := by
  rw [csBdryFreeL0]
/-- Leading $J\overbar{J}$-deformed boundary Lagrangian $\mathcal{L}_{\mathrm{bdry}}^{(1)}$. -/
def csBdryJJbarL1 {𝕜 : Type*} [Field 𝕜] {N : ℕ} (lam : 𝕜) (gInv : Matrix (Fin 2) (Fin 2) 𝕜)
    (B Bbar : Fin 2 → Fin N → 𝕜) : 𝕜 :=
  csBdryFreeL0 gInv B Bbar + lam * csBdryCross gInv B Bbar
theorem csBdryJJbarL1_def {𝕜 : Type*} [Field 𝕜] {N : ℕ} (lam : 𝕜)
    (gInv : Matrix (Fin 2) (Fin 2) 𝕜) (B Bbar : Fin 2 → Fin N → 𝕜) :
    csBdryJJbarL1 lam gInv B Bbar =
      csBdryFreeL0 gInv B Bbar + lam * csBdryCross gInv B Bbar := by
  rw [csBdryJJbarL1]

/-- Under the hyperbolic Bogoliubov rotation, $\mathcal{L}_{\mathrm{bdry}}^{(0)}$ transforms
into $\cosh(2\mu) \mathcal{L}_{\mathrm{bdry}}^{(1)}(\tanh(2\mu))$. -/
theorem csBdryFreeL0_bogoliubov {N : ℕ} (gInv : Matrix (Fin 2) (Fin 2) ℝ) (hg : gInvᵀ = gInv)
    (μ : ℝ) (B Bbar : Fin 2 → Fin N → ℝ) :
    let A : Fin 2 → Fin N → ℝ := fun α i ↦ Real.cosh μ * B α i + Real.sinh μ * Bbar α i;
    let Abar : Fin 2 → Fin N → ℝ := fun α i ↦ Real.cosh μ * Bbar α i + Real.sinh μ * B α i;
    csBdryFreeL0 gInv A Abar =
      Real.cosh (2 * μ) * csBdryJJbarL1 (Real.tanh (2 * μ)) gInv B Bbar := by
  intro A Abar
  have hsym : csBdryCross gInv Bbar B = csBdryCross gInv B Bbar := by
    simp only [csBdryCross_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [show gInv β α = gInv α β by simpa [Matrix.transpose_apply] using congrArg (· α β) hg]
    ring
  have hexp : csBdryCross gInv A A + csBdryCross gInv Abar Abar =
      (Real.cosh μ ^ 2 + Real.sinh μ ^ 2) * (csBdryCross gInv B B + csBdryCross gInv Bbar Bbar) +
        (4 * Real.sinh μ * Real.cosh μ) * csBdryCross gInv B Bbar := by
    simp only [A, Abar, csBdryCross_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ (i : Fin N) (α β : Fin 2),
        gInv α β * (Real.cosh μ * B α i + Real.sinh μ * Bbar α i) *
            (Real.cosh μ * B β i + Real.sinh μ * Bbar β i) +
          gInv α β * (Real.cosh μ * Bbar α i + Real.sinh μ * B α i) *
            (Real.cosh μ * Bbar β i + Real.sinh μ * B β i) =
        (Real.cosh μ ^ 2 + Real.sinh μ ^ 2) * (gInv α β * B α i * B β i + gInv α β * Bbar α i *
            Bbar β i) + (2 * Real.sinh μ * Real.cosh μ) * (gInv α β * B α i * Bbar β i +
            gInv α β * Bbar α i * B β i) := fun i α β ↦ by ring
    simp_rw [hpt]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← csBdryCross_def]
    rw [hsym]; ring
  rw [csBdryFreeL0_def, hexp, csBdryJJbarL1_def, csBdryFreeL0_def, Real.tanh_eq_sinh_div_cosh,
    show Real.cosh μ ^ 2 + Real.sinh μ ^ 2 = Real.cosh (2 * μ) by
      rw [show 2 * μ = μ + μ by ring, Real.cosh_add]; ring,
    show 4 * Real.sinh μ * Real.cosh μ = 2 * Real.sinh (2 * μ) by
      rw [show 2 * μ = μ + μ by ring, Real.sinh_add]; ring]
  field_simp [(Real.cosh_pos (2 * μ)).ne']

/-- In $(w, \overbar{w})$ coordinates, `csBdryFreeL0 (wwbarInvMetric.map Complex.ofReal)` equals
$2 \sum (A_w A_{\overbar{w}} + \overbar{A}_w \overbar{A}_{\overbar{w}})$ for complex gauge
components $A, \overbar{A}$. -/
lemma csBdryFreeL0_wwbar_eq {N : ℕ} (A Abar : Fin 2 → Fin N → ℂ) :
    csBdryFreeL0 (wwbarInvMetric.map Complex.ofReal) A Abar =
      2 * ∑ i : Fin N, (A 0 i * A 1 i + Abar 0 i * Abar 1 i) := by
  simp only [csBdryFreeL0_def, csBdryCross_def, Matrix.map_apply, Fin.sum_univ_two, Fin.isValue,
    wwbarInvMetric_apply, ↓reduceIte, Complex.ofReal_zero, zero_mul, add_zero, zero_ne_one,
    one_ne_zero, zero_add, Complex.ofReal_ofNat, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### 3.3.2 $2 \times 2$ Cayley-Hamilton Identities, $(S_1, S_2)$, and Hilbert Stress Tensor -/

/-- $2 \times 2$ Cayley-Hamilton theorem: $X^2 - \mathrm{tr}(X) X + \det(X) I_2 = 0$. -/
theorem cayley_hamilton_fin_two (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X ^ 2 - X.trace • X + X.det • 1 = 0 := by
  have h := Matrix.aeval_self_charpoly X; rw [Matrix.charpoly_fin_two] at h
  simpa [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using h

/-- Determinant of a $2 \times 2$ matrix:
$\det X = \frac{1}{2}((\mathrm{tr}\, X)^2 - \mathrm{tr}(X^2))$. -/
theorem det_fin_two_eq_trace (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X.det = (X.trace ^ 2 - (X ^ 2).trace) / 2 := by
  have h := congrArg Matrix.trace (cayley_hamilton_fin_two X)
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, Matrix.trace_zero, smul_eq_mul] at h; linarith

/-- Cubic trace reduction:
$\mathrm{tr}(X^3) = \frac{3}{2} \mathrm{tr}(X)\mathrm{tr}(X^2) - \frac{1}{2} (\mathrm{tr}\, X)^3$.
-/
theorem trace_cube_fin_two (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (X ^ 3).trace = (3 / 2 : ℝ) * X.trace * (X ^ 2).trace - (1 / 2 : ℝ) * X.trace ^ 3 := by
  have h := congrArg (fun M ↦ (M * X).trace) (cayley_hamilton_fin_two X)
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, zero_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul, ← sq, ← pow_succ,
    Nat.reduceAdd, det_fin_two_eq_trace] at h; linarith

/-- Quartic trace reduction $\mathrm{tr}(X^4) = -\frac{1}{2} (\mathrm{tr}\, X)^4 +
(\mathrm{tr}\, X)^2 \mathrm{tr}(X^2) + \frac{1}{2} (\mathrm{tr}(X^2))^2$. -/
theorem trace_pow_four_fin_two (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (X ^ 4).trace = -(1 / 2 : ℝ) * X.trace ^ 4 + X.trace ^ 2 * (X ^ 2).trace +
      (1 / 2 : ℝ) * (X ^ 2).trace ^ 2 := by
  have h := congrArg (fun M ↦ (M * X ^ 2).trace) (cayley_hamilton_fin_two X)
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, zero_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul, show X ^ 2 * X ^ 2 =
      X ^ 4 by rw [← pow_add], show X * X ^ 2 = X ^ 3 by rw [← pow_succ'],
    det_fin_two_eq_trace, trace_cube_fin_two] at h; linarith

/-- Universal two-variable polynomial expressing $\mathrm{tr}(X^n)$ in
$(\mathrm{tr}\, X, \mathrm{tr}(X^2))$. -/
noncomputable def tracePolyFinTwo : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => MvPolynomial.C 2 | 1 => MvPolynomial.X 0
  | n + 2 => MvPolynomial.X 0 * tracePolyFinTwo (n + 1) -
      MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * tracePolyFinTwo n

/-- Every matrix power trace $\mathrm{tr}(X^n)$ is a polynomial in
$\mathrm{tr}(X)$ and $\mathrm{tr}(X^2)$. -/
theorem trace_pow_eq_eval_tracePolyFinTwo (X : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ n : ℕ, (X ^ n).trace = MvPolynomial.eval ![X.trace, (X ^ 2).trace] (tracePolyFinTwo n)
  | 0 | 1 => by simp [tracePolyFinTwo]
  | n + 2 => by
      have h := congrArg (fun M ↦ (M * X ^ n).trace) (cayley_hamilton_fin_two X)
      simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, zero_mul, Matrix.trace_add,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul,
        show X ^ 2 * X ^ n = X ^ (n + 2) by rw [← pow_add, add_comm 2 n],
        show X * X ^ n = X ^ (n + 1) by rw [← pow_succ'], det_fin_two_eq_trace] at h
      simp only [tracePolyFinTwo, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← trace_pow_eq_eval_tracePolyFinTwo X (n + 1), ← trace_pow_eq_eval_tracePolyFinTwo X n]
      linarith

/-- Symmetric $2 \times 2$ boundary tensor $S_{\alpha\beta}$. -/
def csSmat {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℝ) (kBar : Matrix (Fin NBar) (Fin NBar) ℝ)
    (A : Fin 2 → Fin N → ℝ) (Abar : Fin 2 → Fin NBar → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ (∑ i : Fin N, ∑ j : Fin N, k i j * A α i * A β j) +
    (∑ i : Fin NBar, ∑ j : Fin NBar, kBar i j * Abar α i * Abar β j)

lemma csSmat_symm {N NBar : ℕ} (k : Matrix (Fin N) (Fin N) ℝ) (hk : kᵀ = k)
    (kBar : Matrix (Fin NBar) (Fin NBar) ℝ) (hkBar : kBarᵀ = kBar)
    (A : Fin 2 → Fin N → ℝ) (Abar : Fin 2 → Fin NBar → ℝ) :
    (csSmat k kBar A Abar)ᵀ = csSmat k kBar A Abar := by
  ext α β; simp only [Matrix.transpose_apply, csSmat, Matrix.of_apply]
  have hs : ∀ {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ), Kᵀ = K → ∀ (u v : Fin M → ℝ),
      ∑ i, ∑ j, K i j * u i * v j = ∑ i, ∑ j, K i j * v i * u j := fun K hK u v ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show K j i = K i j by simpa [Matrix.transpose_apply] using congrArg (· i j) hK]; ring
  rw [hs k hk (A β) (A α), hs kBar hkBar (Abar β) (Abar α)]

/-- First independent trace invariant $S_1 = \mathrm{tr}(g^{-1} S)$. -/
def csS1 (gInv S_mat : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (gInv * S_mat).trace
theorem csS1_def (gInv S_mat : Matrix (Fin 2) (Fin 2) ℝ) :
    csS1 gInv S_mat = (gInv * S_mat).trace := by rw [csS1]
/-- Second independent trace invariant $S_2 = \mathrm{tr}((g^{-1} S)^2)$. -/
def csS2 (gInv S_mat : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ((gInv * S_mat) ^ 2).trace
theorem csS2_def (gInv S_mat : Matrix (Fin 2) (Fin 2) ℝ) :
    csS2 gInv S_mat = ((gInv * S_mat) ^ 2).trace := by rw [csS2]

/-- Identity $S_1 = 2 \mathcal{L}_{\mathrm{bdry}}^{(0)}$ for unit flavor metrics. -/
theorem csS1_eq_two_mul_csBdryFreeL0 {N : ℕ} (gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (A Abar : Fin 2 → Fin N → ℝ) :
    csS1 gInv (csSmat 1 1 A Abar) = 2 * csBdryFreeL0 gInv A Abar := by
  simp only [csS1_def, csBdryFreeL0_def, csBdryCross_def, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, csSmat, Matrix.of_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_add,
    div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Metric-coupled boundary Lagrangian density
$|\det g| f(S_1, S_2) = |\det g^{-1}|^{-1/2} f(S_1, S_2)$. -/
noncomputable def hilbertBdryDensity (f : ℝ → ℝ → ℝ)
    (S_mat G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  |G.det| ^ (-(1 / 2 : ℝ)) * f (csS1 G S_mat) (csS2 G S_mat)
/-- Hilbert stress tensor $T_{\alpha\beta}$ associated with $\mathcal{L}_{\mathrm{bdry}} =
f(S_1, S_2)$. -/
def hilbertStressTensor (f_S1 f_S2 f_val : ℝ)
    (g S_mat gInv : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-2 * f_S1) • S_mat - (4 * f_S2) • (S_mat * gInv * S_mat) + f_val • g
theorem hilbertStressTensor_def (f_S1 f_S2 f_val : ℝ)
    (g S_mat gInv : Matrix (Fin 2) (Fin 2) ℝ) :
    hilbertStressTensor f_S1 f_S2 f_val g S_mat gInv =
      (-2 * f_S1) • S_mat - (4 * f_S2) • (S_mat * gInv * S_mat) + f_val • g := by
  rw [hilbertStressTensor]

private lemma inv_symm_real {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = M)
    {N : Matrix (Fin 2) (Fin 2) ℝ} (hNM : N * M = 1) : Nᵀ = N := by
  have h := congrArg Matrix.transpose hNM
  rw [Matrix.transpose_mul, hM, Matrix.transpose_one] at h
  rw [← one_mul Nᵀ, ← hNM, mul_assoc, h, mul_one]

private lemma trace_symm_mul_single (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : Mᵀ = M)
    (α β : Fin 2) : (M * Matrix.single α β (1 : ℝ)).trace = M α β := by
  have hsym : M 1 0 = M 0 1 := by simpa [Matrix.transpose_apply] using congrArg (· 0 1) hM
  fin_cases α <;> fin_cases β <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, hsym]

private lemma hasFDerivAt_comp_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → ℝ) {u v : E → ℝ} {u' v' : E →L[ℝ] ℝ} {x : E}
    (hu : HasFDerivAt u u' x) (hv : HasFDerivAt v v' x)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (u x, v x)) :
    HasFDerivAt (fun y ↦ f (u y) (v y))
      (partialS f (u x) (v x) • u' + partialP f (u x) (v x) • v') x := by
  set L := fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (u x, v x)
  have hx := hf.hasFDerivAt.comp_hasDerivAt (u x)
    ((hasDerivAt_id (u x)).prodMk (hasDerivAt_const (u x) (v x)))
  have hy := hf.hasFDerivAt.comp_hasDerivAt (v x)
    ((hasDerivAt_const (v x) (u x)).prodMk (hasDerivAt_id (v x)))
  have hpS : partialS f (u x) (v x) = L (1, 0) := by rw [partialS_def]; exact hx.deriv
  have hpP : partialP f (u x) (v x) = L (0, 1) := by rw [partialP_def]; exact hy.deriv
  refine (hf.hasFDerivAt.comp x (hu.prodMk hv)).congr_fderiv ?_
  ext h; change L (u' h, v' h) = partialS f (u x) (v x) * u' h + partialP f (u x) (v x) * v' h
  rw [hpS, hpP, mul_comm _ (u' h), mul_comm _ (v' h), ← smul_eq_mul, ← smul_eq_mul,
    ← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp

section MatrixCalculus
open scoped Matrix.Norms.Operator

private noncomputable def toOpCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) (hL : Continuous L) :
    E →L[ℝ] F := ⟨L, hL⟩
private noncomputable def traceCLM := toOpCLM (E := Matrix (Fin 2) (Fin 2) ℝ)
  (Matrix.traceLinearMap (Fin 2) ℝ ℝ) continuous_id.matrix_trace
private lemma traceCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) : traceCLM M = M.trace := rfl
private lemma hasFDerivAt_det_traceCLM {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    HasFDerivAt det (A.det • traceCLM.comp
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) A⁻¹)) A :=
  Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hA)

private lemma hasFDerivAt_abs_det_rpow {g gInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hg_inv : g * gInv = 1) (hg_det : gInv.det ≠ 0) :
    HasFDerivAt (fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ |G.det| ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ) * |gInv.det| ^ (-(1 / 2 : ℝ))) •
        (traceCLM.comp (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) g))) gInv := by
  have hdet := hasFDerivAt_det_traceCLM hg_det
  have hginv : gInv⁻¹ = g := Matrix.inv_eq_left_inv hg_inv
  have hbranch : ∀ σ : ℝ, σ ^ 2 = 1 → 0 < σ * gInv.det → HasFDerivAt
      (fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ |G.det| ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ) * |gInv.det| ^ (-(1 / 2 : ℝ))) •
        (traceCLM.comp (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) g))) gInv := by
    intro σ hσ hpos
    have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσ
    have hmul : ∀ x : ℝ, 0 < σ * x → |x| = σ * x := fun x hx ↦ by
      rcases sq_eq_one_iff.mp hσ with rfl | rfl
      · rw [one_mul, abs_of_pos (by simpa using hx)]
      · rw [neg_one_mul, abs_of_neg (by linarith)]
    have hev : (fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ |G.det| ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 gInv]
        fun G ↦ (σ * G.det) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [((continuous_const.mul Matrix.differentiable_det.continuous).isOpen_preimage
        _ isOpen_Ioi).mem_nhds hpos] with G hG; rw [hmul G.det hG]
    refine ((hdet.const_mul σ).rpow_const (Or.inl hpos.ne')).congr_of_eventuallyEq
      hev |>.congr_fderiv ?_
    ext H; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      smul_eq_mul, traceCLM_apply, hginv]
    change -(1 / 2) * (σ * gInv.det) ^ (-(1 / 2) - 1) * (σ * (gInv.det * (g * H).trace)) = _
    rw [hmul gInv.det hpos, Real.rpow_sub hpos, Real.rpow_one,
      show σ * (gInv.det * (g * H).trace) = (σ * gInv.det) * (g * H).trace by ring]
    field_simp [hpos.ne', hσ0]
  rcases lt_or_gt_of_ne hg_det with hneg | hpos
  · exact hbranch (-1) (by norm_num) (by linarith)
  · exact hbranch 1 (by norm_num) (by linarith)

/-- Variational derivation of the Hilbert stress tensor by Fréchet differentiation of
$|\det g| f(S_1, S_2)$ with respect to $g^{-1}$. -/
theorem fderiv_hilbert_bdry_density (f : ℝ → ℝ → ℝ)
    (g gInv S_mat : Matrix (Fin 2) (Fin 2) ℝ) (hg_sym : gInvᵀ = gInv) (hS_sym : S_matᵀ = S_mat)
    (hg_inv : g * gInv = 1) (hg_det : gInv.det ≠ 0)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (csS1 gInv S_mat, csS2 gInv S_mat))
    (α β : Fin 2) :
    -(2 / |gInv.det| ^ (-(1 / 2 : ℝ))) *
        fderiv ℝ (hilbertBdryDensity f S_mat) gInv (Matrix.single α β (1 : ℝ)) =
      hilbertStressTensor (partialS f (csS1 gInv S_mat) (csS2 gInv S_mat))
        (partialP f (csS1 gInv S_mat) (csS2 gInv S_mat))
        (f (csS1 gInv S_mat) (csS2 gInv S_mat)) g S_mat gInv α β := by
  let mulR := (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).flip S_mat
  have hs1 : HasFDerivAt (fun G ↦ csS1 G S_mat) (traceCLM.comp mulR) gInv :=
    (traceCLM.comp mulR).hasFDerivAt
  have hs2 : HasFDerivAt (fun G ↦ csS2 G S_mat) ((2 : ℝ) • (traceCLM.comp
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) (S_mat * gInv * S_mat)))) gInv := by
    have hm : HasFDerivAt (fun G ↦ G * S_mat) mulR gInv := mulR.hasFDerivAt
    have hsq := ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2)
      ℝ)).isBoundedBilinearMap.hasFDerivAt (gInv * S_mat, gInv * S_mat)).comp gInv (hm.prodMk hm)
    rw [show (fun G ↦ csS2 G S_mat) = fun G ↦ traceCLM ((G * S_mat) * (G * S_mat)) by
      ext G; simp [csS2_def, sq, traceCLM_apply]]
    refine (traceCLM.hasFDerivAt.comp gInv hsq).congr_fderiv ?_
    ext H; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.mul_apply', smul_apply, smul_eq_mul,
      traceCLM_apply, mulR, ContinuousLinearMap.flip_apply]
    rw [Matrix.trace_add, Matrix.trace_mul_comm (gInv * S_mat) (H * S_mat),
      Matrix.trace_mul_comm (H * S_mat) (gInv * S_mat), ← mul_assoc (gInv * S_mat),
      Matrix.trace_mul_comm (gInv * S_mat * H) S_mat, ← mul_assoc S_mat, ← mul_assoc S_mat]; ring
  have hprod := (hasFDerivAt_abs_det_rpow hg_inv hg_det).mul (hasFDerivAt_comp_two f hs1 hs2 hf)
  rw [show fderiv ℝ (hilbertBdryDensity f S_mat) gInv (Matrix.single α β (1 : ℝ)) = _ from
    congrArg (· (Matrix.single α β (1 : ℝ))) hprod.fderiv]
  have hne : |gInv.det| ^ (-(1 / 2 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr hg_det) _).ne'
  have hg_sym' : gᵀ = g := inv_symm_real hg_sym hg_inv
  have hSGS_sym : (S_mat * gInv * S_mat)ᵀ = S_mat * gInv * S_mat := by
    simp only [Matrix.transpose_mul, hS_sym, hg_sym, mul_assoc]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul, traceCLM_apply, mulR,
    ContinuousLinearMap.flip_apply]
  rw [show (Matrix.single α β (1 : ℝ) * S_mat).trace = (S_mat * Matrix.single α β 1).trace from
      Matrix.trace_mul_comm _ _, trace_symm_mul_single S_mat hS_sym α β,
    trace_symm_mul_single (S_mat * gInv * S_mat) hSGS_sym α β,
    trace_symm_mul_single g hg_sym' α β, hilbertStressTensor_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hne]; ring

end MatrixCalculus

/-- Free-theory specialization $f(S_1, S_2) = S_1 / 2$. -/
lemma hilbertStressTensor_free_limit (g S_mat gInv : Matrix (Fin 2) (Fin 2) ℝ) :
    hilbertStressTensor (1 / 2) 0 (csS1 gInv S_mat / 2) g S_mat gInv =
      -S_mat + (csS1 gInv S_mat / 2) • g := by rw [hilbertStressTensor_def]; ext α β; simp

/-- Trace $\tensor{T}{^\alpha_\alpha}$ of the Hilbert stress tensor. -/
theorem hilbertStressTensor_trace_eq (f1 f2 f0 : ℝ) (g S_mat gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (hg : g * gInv = 1) :
    (gInv * hilbertStressTensor f1 f2 f0 g S_mat gInv).trace =
      -2 * csS1 gInv S_mat * f1 - 4 * csS2 gInv S_mat * f2 + 2 * f0 := by
  have hgg : gInv * g = 1 := mul_eq_one_comm.mp hg
  rw [hilbertStressTensor_def, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_smul, hgg, show gInv * (S_mat * gInv * S_mat) = (gInv * S_mat) ^ 2 by
      rw [sq]; simp only [mul_assoc]]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, ← csS1_def, ← csS2_def]; ring

/-- Quadratic trace $T^{\alpha\beta} T_{\alpha\beta}$ of the Hilbert stress tensor. -/
theorem hilbertStressTensor_traceSq_eq (f1 f2 f0 : ℝ) (g S_mat gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (hg : g * gInv = 1) :
    let s1 := csS1 gInv S_mat; let s2 := csS2 gInv S_mat;
    (gInv * hilbertStressTensor f1 f2 f0 g S_mat gInv * gInv *
        hilbertStressTensor f1 f2 f0 g S_mat gInv).trace =
      2 * (f0 + 2 * s1 ^ 2 * f2) * (f0 - 2 * s1 * (f1 + s1 * f2)) + 8 * s2 ^ 2 * f2 ^ 2 +
        4 * s2 * (f1 ^ 2 + 6 * s1 * f1 * f2 - 2 * f2 * (f0 - 2 * s1 ^ 2 * f2)) := by
  set X := gInv * S_mat; have hgg : gInv * g = 1 := mul_eq_one_comm.mp hg
  have hT : gInv * hilbertStressTensor f1 f2 f0 g S_mat gInv =
      (-2 * f1) • X - (4 * f2) • (X ^ 2) + f0 • 1 := by
    rw [hilbertStressTensor_def, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, hgg, show gInv * (S_mat * gInv * S_mat) = X ^ 2 by
        rw [sq]; simp only [X, mul_assoc]]
  rw [mul_assoc (gInv * hilbertStressTensor f1 f2 f0 g S_mat gInv) gInv, hT]
  simp only [sub_eq_add_neg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← neg_smul,
    one_mul, mul_one, show X * X = X ^ 2 by rw [sq], show X * X ^ 2 = X ^ 3 by rw [← pow_succ'],
    show X ^ 2 * X = X ^ 3 by rw [← pow_succ], show X ^ 2 * X ^ 2 = X ^ 4 by rw [← pow_add],
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
    smul_eq_mul, trace_cube_fin_two, trace_pow_four_fin_two]
  rw [csS1_def, csS2_def]; ring

/-- Non-chiral repackaging $\varphi = \frac{1}{\sqrt{2}}(\phi + \overbar{\phi})$ connects the
$2 \times 2$ invariants $(S_1, S_2)$ with `nonChiralS`, `nonChiralP2`, and
`modifiedScalarLagrangian`. -/
theorem nonChiral_repackaging_invariants {N : ℕ} (γ : ℝ) (u v : EuclideanSpace ℝ (Fin N)) :
    let φdot : EuclideanSpace ℝ (Fin N) := (Real.sqrt 2)⁻¹ • (u - v);
    let φprime : EuclideanSpace ℝ (Fin N) := (Real.sqrt 2)⁻¹ • (u + v);
    let A : Fin 2 → Fin N → ℝ := ![fun i ↦ φdot i, fun i ↦ φprime i];
    let S_mat := csSmat (1 : Matrix (Fin N) (Fin N) ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ) A
      (fun _ _ ↦ 0);
    csS1 minkowskiMetric2D S_mat = nonChiralS φdot φprime ∧
    csS2 minkowskiMetric2D S_mat = nonChiralP2 φdot φprime ∧
    2 * csS2 minkowskiMetric2D S_mat - csS1 minkowskiMetric2D S_mat ^ 2 =
      4 * (chiralInvS u v ^ 2 - chiralInvP u v ^ 2) ∧
    modifiedScalarLagrangian γ φdot φprime =
      Real.cosh γ * (@inner ℝ _ _ u v) +
        Real.sinh γ * Real.sqrt (chiralInvS u v ^ 2 - chiralInvP u v ^ 2) := by
  intro φdot φprime A S_mat
  have hnorm : ∀ w : EuclideanSpace ℝ (Fin N), ∑ i : Fin N, w i * w i = ‖w‖ ^ 2 := fun w ↦ by
    simpa only [← sq, Real.norm_eq_abs, sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin N ↦ ℝ) w).symm
  have hinn : ∀ a b : EuclideanSpace ℝ (Fin N), ∑ i : Fin N, a i * b i = @inner ℝ _ _ a b :=
    fun a b ↦ by simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hSmat : S_mat = Matrix.of ![![‖φdot‖ ^ 2, @inner ℝ _ _ φdot φprime],
      ![@inner ℝ _ _ φdot φprime, ‖φprime‖ ^ 2]] := by
    ext α β; simp only [S_mat, csSmat, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, A]
    fin_cases α <;> fin_cases β <;> simp [hnorm, hinn, real_inner_comm]
  have hs12 : csS1 minkowskiMetric2D S_mat = nonChiralS φdot φprime ∧
      csS2 minkowskiMetric2D S_mat = nonChiralP2 φdot φprime := by
    rw [csS1_def, csS2_def, hSmat, nonChiralS_def, nonChiralP2_def]
    constructor <;> · simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, minkowskiMetric2D_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hs_val : nonChiralS φdot φprime = 2 * (@inner ℝ _ _ u v) := by
    rw [nonChiralS_def]
    simp only [φdot, φprime, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sub_sq_real, norm_add_sq_real]; ring
  have hdisc : 2 * nonChiralP2 φdot φprime - nonChiralS φdot φprime ^ 2 =
      4 * (chiralInvS u v ^ 2 - chiralInvP u v ^ 2) := by
    rw [two_mul_nonChiralP2_sub_sq, chiralInvS_sq_sub_chiralInvP_sq]
    have hs2r : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsub : φdot - φprime = (-(Real.sqrt 2)) • v := by
      ext i; simp [φdot, φprime]; field_simp [hs2r]; rw [hsq2]; ring
    have hadd : φdot + φprime = (Real.sqrt 2) • u := by
      ext i; simp [φdot, φprime]; field_simp [hs2r]; rw [hsq2]; ring
    rw [hsub, hadd, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow, mul_pow, hsq2]; ring
  refine ⟨hs12.1, hs12.2, by rw [hs12.1, hs12.2, hdisc], ?_⟩
  rw [modifiedScalarLagrangian_def, hdisc, hs_val, Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by norm_num]; ring

/-! ### 3.3.3 Euclidean Vielbein Stress Tensor and PDE Preservation -/

/-- Normalized denominator $E^+_w E^-_{\overbar{w}} + E^-_w E^+_{\overbar{w}} + E^+_w E^-_w +
E^+_{\overbar{w}} E^-_{\overbar{w}}$ for Euclidean vielbein coupling, normalized so
`flatVielbeinEucl` reproduces the flat invariant $S$ with $g^{w\overbar{w}} = 2$ and yields the
exact flat-space stress-tensor components. -/
def euclVielbeinDenom (E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  E 0 1 * E 1 0 + E 0 0 * E 1 1 + E 0 0 * E 1 0 + E 0 1 * E 1 1
lemma euclVielbeinDenom_flat : euclVielbeinDenom flatVielbeinEucl = 1 / 2 := by
  simp only [euclVielbeinDenom, flatVielbeinEucl_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
    one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
/-- Euclidean vielbein-coupled invariant $S(E)$. -/
noncomputable def csVielbeinS (aSum aBarSum : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (aSum + aBarSum) / euclVielbeinDenom E
/-- Euclidean vielbein-coupled invariant $P(E)$. -/
noncomputable def csVielbeinP (aSum aBarSum : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (aSum - aBarSum) / euclVielbeinDenom E
lemma csVielbeinS_flat (aSum aBarSum : ℝ) :
    csVielbeinS aSum aBarSum flatVielbeinEucl = 2 * (aSum + aBarSum) := by
  rw [csVielbeinS, euclVielbeinDenom_flat]; ring
lemma csVielbeinP_flat (aSum aBarSum : ℝ) :
    csVielbeinP aSum aBarSum flatVielbeinEucl = 2 * (aSum - aBarSum) := by
  rw [csVielbeinP, euclVielbeinDenom_flat]; ring
/-- Vielbein-coupled Chern-Simons boundary Lagrangian integrand (up to $-i/(16\pi)$). -/
noncomputable def csVielbeinBdryL (V : ℝ → ℝ → ℝ) (aSum aBarSum : ℝ)
    (E : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  2 * (E 0 0 * E 1 0 - E 0 1 * E 1 1) * csVielbeinP aSum aBarSum E +
    2 * E.det * V (csVielbeinS aSum aBarSum E) (csVielbeinP aSum aBarSum E)
/-- Flat Euclidean inverse vielbein $E_0^{-1} = \sqrt{2}\, I_2$. -/
noncomputable def flatVielbeinInvEucl : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
lemma flatVielbeinEucl_mul_inv : flatVielbeinEucl * flatVielbeinInvEucl = 1 := by
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext α β; fin_cases α <;> fin_cases β <;> simp [flatVielbeinInvEucl, Matrix.mul_apply, hs]
lemma flatVielbeinInvEucl_det : flatVielbeinInvEucl.det = 2 := by
  rw [flatVielbeinInvEucl, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    Real.sq_sqrt (by norm_num)]
lemma flatVielbeinInvEucl_inv : flatVielbeinInvEucl⁻¹ = flatVielbeinEucl :=
  Matrix.inv_eq_left_inv flatVielbeinEucl_mul_inv
/-- Mixed-index Euclidean vielbein stress tensor $\tensor{T}{_\beta^a}$. -/
noncomputable def csVielbeinMixed (V : ℝ → ℝ → ℝ) (aSum aBarSum : ℝ) (β a : Fin 2) : ℝ :=
  open scoped Matrix.Norms.Operator in -(1 / (2 * flatVielbeinEucl.det)) *
    fderiv ℝ (fun EInv : Matrix (Fin 2) (Fin 2) ℝ ↦ csVielbeinBdryL V aSum aBarSum EInv⁻¹)
      flatVielbeinInvEucl (Matrix.single β a (1 : ℝ))
/-- Spacetime-index Euclidean vielbein stress tensor $T_{\alpha\beta}$. -/
noncomputable def csVielbeinStress (V : ℝ → ℝ → ℝ) (aSum aBarSum : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ ∑ a : Fin 2, ∑ γ : Fin 2,
    csVielbeinMixed V aSum aBarSum α a * flatVielbeinInvEucl γ a * wwbarMetric γ β

section VielbeinCalculus
open scoped Matrix.Norms.Operator

private noncomputable def entryCLM (a α : Fin 2) := toOpCLM (E := Matrix (Fin 2) (Fin 2) ℝ)
  { toFun := fun M ↦ M a α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ((continuous_apply α).comp (continuous_apply a))
private lemma entryCLM_apply (a α : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    entryCLM a α M = M a α := rfl

private lemma hasFDerivAt_inv_flatVielbein :
    HasFDerivAt (fun EInv : Matrix (Fin 2) (Fin 2) ℝ ↦ EInv⁻¹)
      (-(1 / 2 : ℝ) • ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) 1)
      flatVielbeinInvEucl := by
  let oneCLM := ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) 1
  let adjCLM := oneCLM.comp (traceCLM.smulRight (1 : Matrix (Fin 2) (Fin 2) ℝ)) - oneCLM
  have hadj : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.adjugate = adjCLM M := fun M ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, adjCLM, oneCLM, traceCLM_apply, Matrix.trace]
  have hdet0 : flatVielbeinInvEucl.det ≠ 0 := by rw [flatVielbeinInvEucl_det]; norm_num
  have hsmul := ((hasFDerivAt_inv hdet0).comp flatVielbeinInvEucl
    (hasFDerivAt_det_traceCLM hdet0)).smul adjCLM.hasFDerivAt
  rw [show (fun EInv : Matrix (Fin 2) (Fin 2) ℝ ↦ EInv⁻¹) = fun EInv ↦ EInv.det⁻¹ • adjCLM EInv
    by ext1 EInv; rw [Matrix.inv_def, hadj, Ring.inverse_eq_inv]]
  refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  have hadj0 : adjCLM flatVielbeinInvEucl = flatVielbeinInvEucl := by
    rw [← hadj]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_two, flatVielbeinInvEucl]
  have htr0 : (flatVielbeinInvEucl⁻¹ * H).trace = (Real.sqrt 2)⁻¹ * H.trace := by
    rw [flatVielbeinInvEucl_inv]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, flatVielbeinEucl_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
      zero_mul, add_zero, zero_add]; ring
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.mul_apply', add_apply,
    sub_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, traceCLM_apply, hadj0,
    flatVielbeinInvEucl_det, htr0, adjCLM, oneCLM, one_mul]
  have hs2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [flatVielbeinInvEucl] <;>
    · ring_nf; rw [show H.trace * Real.sqrt 2 * (Real.sqrt 2)⁻¹ = H.trace by
        rw [mul_assoc, hs2, mul_one]]; ring

/-- Exact components of the Euclidean vielbein stress tensor at flat space. -/
theorem csVielbeinStress_eq (V : ℝ → ℝ → ℝ) (aSum aBarSum : ℝ)
    (hV : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ V q.1 q.2)
      (2 * (aSum + aBarSum), 2 * (aSum - aBarSum))) :
    let s := 2 * (aSum + aBarSum); let p := 2 * (aSum - aBarSum);
    csVielbeinStress V aSum aBarSum 0 0 =
      -(2 * s * partialS V s p + 2 * p * (1 + partialP V s p)) / 4 ∧
    csVielbeinStress V aSum aBarSum 0 1 = (V s p - s * partialS V s p - p * partialP V s p) / 2 ∧
    csVielbeinStress V aSum aBarSum 1 0 = (V s p - s * partialS V s p - p * partialP V s p) / 2 ∧
    csVielbeinStress V aSum aBarSum 1 1 = (p - p * partialP V s p - s * partialS V s p) / 2 := by
  set s := 2 * (aSum + aBarSum); set p := 2 * (aSum - aBarSum)
  have hinv_s2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]
  have he : ∀ a α, HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M a α) (entryCLM a α)
      flatVielbeinEucl := fun a α ↦ (entryCLM a α).hasFDerivAt
  let B := entryCLM 0 0 + entryCLM 0 1 + entryCLM 1 0 + entryCLM 1 1
  have hden : HasFDerivAt euclVielbeinDenom ((Real.sqrt 2)⁻¹ • B) flatVielbeinEucl := by
    refine (((((he 0 1).mul (he 1 0)).add ((he 0 0).mul (he 1 1))).add
      ((he 0 0).mul (he 1 0))).add ((he 0 1).mul (he 1 1))).congr_fderiv ?_
    ext H; simp only [B, add_apply, smul_apply, smul_eq_mul, entryCLM_apply,
      flatVielbeinEucl_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]; ring
  have hd0 : euclVielbeinDenom flatVielbeinEucl ≠ 0 := by rw [euclVielbeinDenom_flat]; norm_num
  have hinv_fn : ∀ c : ℝ, HasFDerivAt (fun E ↦ c / euclVielbeinDenom E)
      ((-Real.sqrt 2 * (2 * c)) • B) flatVielbeinEucl := fun c ↦ by
    refine (((hasFDerivAt_inv hd0).comp flatVielbeinEucl hden).const_mul c).congr_fderiv ?_
    ext H; simp only [B, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, add_apply, smul_eq_mul, entryCLM_apply,
      euclVielbeinDenom_flat, hinv_s2]; ring
  have hS : HasFDerivAt (csVielbeinS aSum aBarSum)
      ((-Real.sqrt 2 * (2 * (aSum + aBarSum))) • B) flatVielbeinEucl := hinv_fn (aSum + aBarSum)
  have hP : HasFDerivAt (csVielbeinP aSum aBarSum)
      ((-Real.sqrt 2 * (2 * (aSum - aBarSum))) • B) flatVielbeinEucl := hinv_fn (aSum - aBarSum)
  have hterm1 : HasFDerivAt
      (fun E ↦ 2 * (E 0 0 * E 1 0 - E 0 1 * E 1 1) * csVielbeinP aSum aBarSum E)
      ((Real.sqrt 2 * p) • (entryCLM 1 0 - entryCLM 0 1)) flatVielbeinEucl := by
    refine ((((he 0 0).mul (he 1 0)).sub ((he 0 1).mul (he 1 1))).const_mul 2 |>.mul
      hP).congr_fderiv ?_
    ext H; simp only [B, add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply,
      Pi.mul_apply, csVielbeinP_flat, entryCLM_apply, flatVielbeinEucl_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, hinv_s2, show p = 2 * (aSum - aBarSum) from rfl]; ring
  have hVcomp := hasFDerivAt_comp_two V hS hP
    (by simpa [csVielbeinS_flat, csVielbeinP_flat] using hV)
  have hdet0 : flatVielbeinEucl.det ≠ 0 := by rw [flatVielbeinEucl_det]; norm_num
  have hL := hterm1.add (((hasFDerivAt_det_traceCLM hdet0).const_mul 2).mul hVcomp)
  have hcomp := (flatVielbeinInvEucl_inv.symm ▸ hL).comp flatVielbeinInvEucl
    hasFDerivAt_inv_flatVielbein
  have hmix : ∀ β a : Fin 2, csVielbeinMixed V aSum aBarSum β a =
      (Real.sqrt 2 / 2 : ℝ) * ((V s p - s * partialS V s p - p * partialP V s p) *
          (Matrix.single β a 1 0 0 + Matrix.single β a 1 1 1) +
        (-p - s * partialS V s p - p * partialP V s p) * Matrix.single β a 1 0 1 +
        (p - s * partialS V s p - p * partialP V s p) * Matrix.single β a 1 1 0) := fun β a ↦ by
    have hEinv : flatVielbeinEucl⁻¹ = flatVielbeinInvEucl :=
      Matrix.inv_eq_left_inv (mul_eq_one_comm.mp flatVielbeinEucl_mul_inv)
    have htrH : ∀ H, (flatVielbeinEucl⁻¹ * H).trace = Real.sqrt 2 * (H 0 0 + H 1 1) := fun H ↦ by
      rw [hEinv]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, flatVielbeinInvEucl, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]; ring
    have hfd : fderiv ℝ (fun EInv ↦ csVielbeinBdryL V aSum aBarSum EInv⁻¹)
        flatVielbeinInvEucl (Matrix.single β a (1 : ℝ)) = _ :=
      congrArg (· (Matrix.single β a (1 : ℝ))) hcomp.fderiv
    rw [csVielbeinMixed, flatVielbeinEucl_det, hfd]
    simp only [B, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', Matrix.smul_apply, one_mul, smul_eq_mul, traceCLM_apply,
      flatVielbeinInvEucl_inv, htrH, flatVielbeinEucl_det, csVielbeinS_flat, csVielbeinP_flat,
      entryCLM_apply]; dsimp only [s, p]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [csVielbeinStress, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
        flatVielbeinInvEucl, Matrix.smul_apply, Matrix.one_apply, wwbarMetric_apply, ↓reduceIte,
        zero_ne_one, one_ne_zero, mul_zero, mul_one, zero_mul, add_zero, zero_add, smul_eq_mul,
        hmix, Matrix.single_apply, and_self, true_and, false_and]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

end VielbeinCalculus

/-- Trace $\tensor{T}{^\alpha_\alpha}$ of the Euclidean vielbein stress tensor. -/
theorem csVielbeinStress_trace_eq (V : ℝ → ℝ → ℝ) (aSum aBarSum : ℝ)
    (hV : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ V q.1 q.2)
      (2 * (aSum + aBarSum), 2 * (aSum - aBarSum))) :
    let s := 2 * (aSum + aBarSum); let p := 2 * (aSum - aBarSum);
    (wwbarInvMetric * csVielbeinStress V aSum aBarSum).trace =
      2 * (V s p - s * partialS V s p - p * partialP V s p) := by
  rcases csVielbeinStress_eq V aSum aBarSum hV with ⟨_, h01, h10, _⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    wwbarInvMetric_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero, zero_add,
    h01, h10]; ring
/-- Quadratic trace $T^{\alpha\beta} T_{\alpha\beta}$ of the Euclidean vielbein stress tensor
matches `chiralStressTraceSq`. -/
theorem csVielbeinStress_traceSq_eq (V : ℝ → ℝ → ℝ) (aSum aBarSum : ℝ)
    (hV : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ V q.1 q.2)
      (2 * (aSum + aBarSum), 2 * (aSum - aBarSum))) :
    let s := 2 * (aSum + aBarSum); let p := 2 * (aSum - aBarSum);
    (wwbarInvMetric * csVielbeinStress V aSum aBarSum * wwbarInvMetric *
        csVielbeinStress V aSum aBarSum).trace = chiralStressTraceSq V s p := by
  rcases csVielbeinStress_eq V aSum aBarSum hV with ⟨h00, h01, h10, h11⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    wwbarInvMetric_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, add_zero, zero_add,
    h00, h01, h10, h11, chiralStressTraceSq_def]; ring
/-- The $\TT$ operator of the Euclidean vielbein stress tensor agrees with `chiralStressTensor`.
-/
theorem csVielbeinStress_opTTbar_eq (V : ℝ → ℝ → ℝ) (aSum aBarSum : ℝ)
    (hV : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ V q.1 q.2)
      (2 * (aSum + aBarSum), 2 * (aSum - aBarSum))) :
    let s := 2 * (aSum + aBarSum); let p := 2 * (aSum - aBarSum);
    opTTbar (csVielbeinStress V aSum aBarSum) wwbarInvMetric =
        opTTbar (chiralStressTensor V s p) minkowskiMetric2D ∧
      opTTbar (csVielbeinStress V aSum aBarSum) wwbarInvMetric =
        V s p * (s * partialS V s p + p * partialP V s p) - (V s p ^ 2 + p ^ 2) / 2 := by
  simp only [opTTbar_def, csVielbeinStress_trace_eq V aSum aBarSum hV,
    csVielbeinStress_traceSq_eq V aSum aBarSum hV, chiralStressTensor_traceSq_eq,
    chiralStressTensor_trace_eq, chiralStressTraceSq_def, chiralStressTrace_def]
  exact ⟨by ring, by ring⟩
/-- The root-$\TT$ operator of the Euclidean vielbein stress tensor agrees with
`chiralStressTensor`. -/
theorem csVielbeinStress_opRootTT_eq (V : ℝ → ℝ → ℝ) (aSum aBarSum : ℝ)
    (hV : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ V q.1 q.2)
      (2 * (aSum + aBarSum), 2 * (aSum - aBarSum))) :
    let s := 2 * (aSum + aBarSum); let p := 2 * (aSum - aBarSum);
    opRootTT (csVielbeinStress V aSum aBarSum) wwbarInvMetric =
      opRootTT (chiralStressTensor V s p) minkowskiMetric2D := by
  simp only [opRootTT_def, csVielbeinStress_trace_eq V aSum aBarSum hV,
    csVielbeinStress_traceSq_eq V aSum aBarSum hV, chiralStressTensor_traceSq_eq,
    chiralStressTensor_trace_eq, chiralStressTrace_def]; ring_nf

private lemma partial_ev_fderiv (V : ℝ → ℝ → ℝ) {s p : ℝ}
    (hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ V q.1 q.2) (s, p)) :
    ((fun q : ℝ × ℝ ↦ partialS V q.1 q.2) =ᶠ[𝓝 (s, p)]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ V r.1 r.2) q (1, 0)) ∧
    ((fun q : ℝ × ℝ ↦ partialP V q.1 q.2) =ᶠ[𝓝 (s, p)]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ V r.1 r.2) q (0, 1)) := by
  refine ⟨?_, ?_⟩ <;> filter_upwards [hV.eventually (by simp)] with q hq
  · rw [partialS_def]; exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  · rw [partialP_def]; exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv

private lemma hasDerivAt_partial_slice {f : ℝ → ℝ → ℝ} {s p : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) (s, p)) :
    HasDerivAt (fun x ↦ f x p) (partialS f s p) s ∧
      HasDerivAt (fun y ↦ f s y) (partialP f s p) p := by
  have hx := hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))
  have hy := hf.hasFDerivAt.comp_hasDerivAt p ((hasDerivAt_const p s).prodMk (hasDerivAt_id p))
  exact ⟨hx.congr_deriv (by rw [partialS_def]; exact hx.deriv.symm),
    hy.congr_deriv (by rw [partialP_def]; exact hy.deriv.symm)⟩

private lemma slice_ev_of_diff {V F G : ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ V q.1 q.2) (s, p))
    (hFG : ∀ x y, DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ V r.1 r.2) (x, y) → F x y = G x y) :
    (fun x ↦ F x p) =ᶠ[𝓝 s] (fun x ↦ G x p) ∧ (fun y ↦ F s y) =ᶠ[𝓝 p] (fun y ↦ G s y) := by
  have hnhd : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, p), DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ V r.1 r.2) q :=
    hV.eventually (by simp) |>.mono fun q hq ↦ hq.differentiableAt (by simp)
  exact ⟨(continuousAt_id.prodMk continuousAt_const).eventually hnhd |>.mono fun x hx ↦
    hFG x p hx, (continuousAt_const.prodMk continuousAt_id).eventually hnhd |>.mono fun y hy ↦
    hFG s y hy⟩

private lemma sub_homog_obs_and_diff (V : ℝ → ℝ → ℝ) {s p : ℝ}
    (hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ V q.1 q.2) (s, p))
    (hPDE : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, p), IsLorentzInvariantPDE V q.1 q.2) :
    IsLorentzInvariantObsPDE V (fun x y ↦ V x y - x * partialS V x y - y * partialP V x y) s p ∧
      DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ V q.1 q.2 - q.1 * partialS V q.1 q.2 -
        q.2 * partialP V q.1 q.2) (s, p) := by
  set F : ℝ × ℝ → ℝ := fun q ↦ V q.1 q.2
  let O : ℝ → ℝ → ℝ := fun x y ↦ V x y - x * partialS V x y - y * partialP V x y
  rcases partial_ev_fderiv V hV with ⟨hS_ev, hP_ev⟩
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) (s, p) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdS := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (s, p)
    hfd.hasFDerivAt
  have hdP := (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (s, p)
    hfd.hasFDerivAt
  have hsymm := (hV.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have h1 := (differentiableAt_fst : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1) (s, p)).hasFDerivAt
  have h2 := (differentiableAt_snd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2) (s, p)).hasFDerivAt
  have hG_eq : (fun q : ℝ × ℝ ↦ q.2 * (fderiv ℝ F q (1, 0) ^ 2 + fderiv ℝ F q (0, 1) ^ 2) +
      2 * q.1 * fderiv ℝ F q (1, 0) * fderiv ℝ F q (0, 1) - q.2) =ᶠ[𝓝 (s, p)] 0 := by
    filter_upwards [hPDE, hS_ev, hP_ev] with q hq hs hp
    rw [isLorentzInvariantPDE_def] at hq; rw [← hs, ← hp]; exact sub_eq_zero.mpr hq.2.2
  have hG_fd := ((h2.mul ((HasFDerivAt.pow hdS 2).add (HasFDerivAt.pow hdP 2))).add
    (((h1.const_mul 2).mul hdS).mul hdP)).sub h2
  have hG0 : fderiv ℝ (fun q : ℝ × ℝ ↦ q.2 * (fderiv ℝ F q (1, 0) ^ 2 +
      fderiv ℝ F q (0, 1) ^ 2) + 2 * q.1 * fderiv ℝ F q (1, 0) * fderiv ℝ F q (0, 1) - q.2)
      (s, p) = 0 := by rw [hG_eq.fderiv_eq]; simp
  have hG_S := congrArg (· (1, 0)) (hG_fd.fderiv.symm.trans hG0)
  have hG_P := congrArg (· (0, 1)) (hG_fd.fderiv.symm.trans hG0)
  have hO_ev : (fun q : ℝ × ℝ ↦ O q.1 q.2) =ᶠ[𝓝 (s, p)]
      fun q ↦ F q - q.1 * fderiv ℝ F q (1, 0) - q.2 * fderiv ℝ F q (0, 1) := by
    filter_upwards [hS_ev, hP_ev] with q hs hp; simp only [O]; rw [hs, hp]
  have hO_fd := (((hV.differentiableAt (by simp)).hasFDerivAt.sub (h1.mul hdS)).sub
    (h2.mul hdP)).congr_of_eventuallyEq hO_ev
  have hOS_hd := hO_fd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))
  have hOP_hd := hO_fd.comp_hasDerivAt p ((hasDerivAt_const p s).prodMk (hasDerivAt_id p))
  have hOS_d := hOS_hd.deriv
  have hOP_d := hOP_hd.deriv
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, Function.comp_apply, Function.comp_def, id_eq, Pi.mul_apply,
    Pi.add_apply, zero_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    fderiv_fst, fderiv_snd, show (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) = 1 from rfl,
    show (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) = 0 from rfl,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) = 0 from rfl,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) = 1 from rfl] at hG_S hG_P hOS_d hOP_d
  have hS0 : fderiv ℝ F (s, p) (1, 0) = partialS V s p := hS_ev.self_of_nhds.symm
  have hP0 : fderiv ℝ F (s, p) (0, 1) = partialP V s p := hP_ev.self_of_nhds.symm
  have hpde0 := hPDE.self_of_nhds; rw [isLorentzInvariantPDE_def] at hpde0
  refine ⟨?_, hO_fd.differentiableAt⟩; change IsLorentzInvariantObsPDE V O s p
  rw [isLorentzInvariantObsPDE_def]
  refine ⟨hpde0.1, hpde0.2.1, hOS_hd.differentiableAt, hOP_hd.differentiableAt, ?_⟩
  rw [partialS_def O, partialP_def O, hOS_d, hOP_d, hS0, hP0, hsymm]
  rw [hS0, hP0] at hG_S hG_P; rw [hsymm] at hG_S
  linear_combination -(s / 2) * hG_S - (p / 2) * hG_P + (1 / 2) * hpde0.2.2

/-- Preservation of the Lorentz-invariance PDE under deformations by the trace of the Euclidean
vielbein stress tensor. -/
theorem csVielbeinStress_trace_preserves_lorentz_pde (V : ℝ → ℝ → ℝ) {s p : ℝ}
    (hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ V q.1 q.2) (s, p))
    (hPDE : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, p), IsLorentzInvariantPDE V q.1 q.2) :
    IsLorentzInvariantObsPDE V
      (fun x y ↦ (wwbarInvMetric * csVielbeinStress V ((x + y) / 4) ((x - y) / 4)).trace)
      s p := by
  let O : ℝ → ℝ → ℝ := fun x y ↦ V x y - x * partialS V x y - y * partialP V x y
  let G : ℝ → ℝ → ℝ := fun x y ↦ (wwbarInvMetric * csVielbeinStress V ((x + y) / 4)
    ((x - y) / 4)).trace
  have hO := (sub_homog_obs_and_diff V hV hPDE).1
  rcases slice_ev_of_diff hV (F := G) (G := fun x y ↦ 2 * O x y) (fun x y hxy ↦ by
    have htr := csVielbeinStress_trace_eq V ((x + y) / 4) ((x - y) / 4)
      (by convert hxy using 2 <;> ring)
    dsimp only at htr; rw [show 2 * ((x + y) / 4 + (x - y) / 4) = x by ring,
      show 2 * ((x + y) / 4 - (x - y) / 4) = y by ring] at htr; exact htr) with ⟨heqS, heqP⟩
  change IsLorentzInvariantObsPDE V G s p; rw [isLorentzInvariantObsPDE_def] at hO ⊢
  rcases hO with ⟨hVS, hVP, hOS, hOP, hOeq⟩
  refine ⟨hVS, hVP, (hOS.const_mul 2).congr_of_eventuallyEq heqS,
    (hOP.const_mul 2).congr_of_eventuallyEq heqP, ?_⟩
  rw [partialS_def G, partialP_def G, heqS.deriv_eq, heqP.deriv_eq, deriv_const_mul_field,
    deriv_const_mul_field, ← partialS_def O, ← partialP_def O]; linear_combination 2 * hOeq

/-- Preservation of the Lorentz-invariance PDE under deformations by the $\TT$ operator of the
Euclidean vielbein stress tensor. -/
theorem csVielbeinStress_opTTbar_preserves_lorentz_pde (V : ℝ → ℝ → ℝ) {s p : ℝ}
    (hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ V q.1 q.2) (s, p))
    (hPDE : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, p), IsLorentzInvariantPDE V q.1 q.2) :
    IsLorentzInvariantObsPDE V
      (fun x y ↦ opTTbar (csVielbeinStress V ((x + y) / 4) ((x - y) / 4)) wwbarInvMetric)
      s p := by
  let O : ℝ → ℝ → ℝ := fun x y ↦ V x y - x * partialS V x y - y * partialP V x y
  let OTT : ℝ → ℝ → ℝ := fun x y ↦ (V x y ^ 2 - y ^ 2) / 2 - V x y * O x y
  let G : ℝ → ℝ → ℝ := fun x y ↦ opTTbar (csVielbeinStress V ((x + y) / 4) ((x - y) / 4))
    wwbarInvMetric
  rcases sub_homog_obs_and_diff V hV hPDE with ⟨hO, hO_diff⟩
  rcases slice_ev_of_diff hV (F := G) (G := OTT) (fun x y hxy ↦ by
    have htt := (csVielbeinStress_opTTbar_eq V ((x + y) / 4) ((x - y) / 4) (by
      convert hxy using 2 <;> ring)).2
    rw [show 2 * ((x + y) / 4 + (x - y) / 4) = x by ring,
      show 2 * ((x + y) / 4 - (x - y) / 4) = y by ring] at htt
    dsimp only [G]; rw [htt]; simp only [OTT, O]; ring) with ⟨heqS, heqP⟩
  rcases hasDerivAt_partial_slice (hV.differentiableAt (by simp)) with ⟨hVS, hVP⟩
  rcases hasDerivAt_partial_slice (f := O) hO_diff with ⟨hOS, hOP⟩
  have hOTTS_hd := (((HasDerivAt.pow hVS 2).sub (hasDerivAt_const s (p ^ 2))).div_const 2).sub
    (hVS.mul hOS)
  have hOTTP_hd := (((HasDerivAt.pow hVP 2).sub (HasDerivAt.pow (hasDerivAt_id p) 2)).div_const
    2).sub (hVP.mul hOP)
  have hOTTS : deriv (fun x ↦ OTT x p) s = V s p * partialS V s p -
      (partialS V s p * O s p + V s p * partialS O s p) := by
    have h := hOTTS_hd.deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h; exact h.trans (by ring)
  have hOTTP : deriv (fun y ↦ OTT s y) p = (V s p * partialP V s p - p) -
      (partialP V s p * O s p + V s p * partialP O s p) := by
    have h := hOTTP_hd.deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq] at h; exact h.trans (by ring)
  have hpde0 := hPDE.self_of_nhds; rw [isLorentzInvariantPDE_def] at hpde0
  change IsLorentzInvariantObsPDE V G s p; rw [isLorentzInvariantObsPDE_def] at hO ⊢
  rcases hO with ⟨hVS_d, hVP_d, _, _, hOeq⟩
  refine ⟨hVS_d, hVP_d, hOTTS_hd.differentiableAt.congr_of_eventuallyEq heqS,
    hOTTP_hd.differentiableAt.congr_of_eventuallyEq heqP, ?_⟩
  rw [partialS_def G, partialP_def G, heqS.deriv_eq, heqP.deriv_eq, hOTTS, hOTTP]
  simp only [O]
  linear_combination (s * partialS V s p + p * partialP V s p) * hpde0.2.2 - V s p * hOeq

end Papers.arxiv_2403_18242
