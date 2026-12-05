module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2406_17505.HeatAndLattice
public import Papers.arxiv_2406_17505.NonBacktrackingOp
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.Graph.Serre.Tree

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2406_17505.BanachExponentialExpansion
import Papers.arxiv_2406_17505.SpecialFunctionExpansions
import TauCeti.GroupTheory.GTree.Line

/-!
# Heat and Schrödinger Semigroups on Regular Graphs, Trees, and Lattices

This module formalizes the operator semigroup theory of Sections 6.3 and 6.4 of Gong, Li, and Liu
(*Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of regular
graphs*, `arXiv:2406.17505v3`) under standard Lean axioms:

- `laplacianOp`: the combinatorial Laplacian $\Delta = (q + 1) I - A$ on $\ell^2(V, \mathbb{C})$.
- `exp_zero_smul_laplacianOp`, `hasDerivAt_exp_neg_smul_laplacianOp`,
  `hasDerivAt_exp_neg_I_smul_laplacianOp`, and `I_smul_deriv_exp_neg_I_smul_laplacianOp`:
  Cauchy-problem verification for $u(t) = e^{-t\Delta} v$ and $u(t) = e^{-it\Delta} v$.
- `hasSum_exp_neg_smul_laplacianOp`, `hasSum_exp_neg_I_smul_laplacianOp`, and
  `hasSum_exp_neg_I_smul_laplacianOp_schrodinger`: non-backtracking expansions of $e^{-t\Delta}$
  and $e^{-it\Delta}$ (`Proposition 6.2`).
- `inner_single_exp_neg_smul_laplacianOp_of_isTree` and
  `inner_single_exp_neg_I_smul_laplacianOp_of_isTree`: tree fundamental solutions
  (`Corollary 6.3`).
- `inner_single_exp_smul_adjOp_latticeGraph` and
  `inner_single_exp_neg_smul_laplacianOp_latticeGraph`: $\ell^2(L^D)$ operator-matrix bridge
  (`Propositions 6.4–6.5`).
- `schrodingerKernelCoeff_printed_false`, `schrodingerKernelCoeff_one_printed_false`, and
  `inner_single_exp_I_smul_laplacianOp_of_isTree_printed_false`: counterexamples documenting the
  printed sign and phase typos in Eq. (`\ref{wave}`), `Remark 6.2`, and `Corollary 6.3`.
-/

public section

namespace Papers.arxiv_2406_17505

open Complex Filter TauCeti TauCeti.SerreGraph Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators InnerProductSpace

/-! ### Graph Laplacian and Heat/Schrödinger Cauchy Problems (Section 6.3) -/

section LaplacianAndODEs

/-- Combinatorial graph Laplacian $\Delta = (q + 1) I - A$ on $\ell^2(V, \mathbb{C})$ for a
`(q + 1)`-regular Serre graph (`Section 6.3`). -/
noncomputable def laplacianOp (Γ : SerreGraph) {q : ℕ} (hReg : IsRegular Γ (q + 1)) :
    lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2 :=
  ((q : ℂ) + 1) • 1 - adjOp Γ hReg

/-- Definitional unfolding of `laplacianOp`. -/
theorem laplacianOp_def (Γ : SerreGraph) {q : ℕ} (hReg : IsRegular Γ (q + 1)) :
    laplacianOp Γ hReg = ((q : ℂ) + 1) • 1 - adjOp Γ hReg := by rfl

/-- Pointwise action of the combinatorial Laplacian on $\ell^2(V, \mathbb{C})$. -/
theorem laplacianOp_apply (Γ : SerreGraph) {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (f : lp (fun _ : Γ.V ↦ ℂ) 2) (u : Γ.V) :
    (laplacianOp Γ hReg f) u = ((q : ℂ) + 1) * f u - adjOp Γ hReg f u := by
  rw [laplacianOp_def]
  rfl

/-- Initial value at `t = 0`: `NormedSpace.exp ((0 : ℂ) • laplacianOp Γ hReg) v = v`. -/
theorem exp_zero_smul_laplacianOp {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (v : lp (fun _ : Γ.V ↦ ℂ) 2) :
    NormedSpace.exp ((0 : ℂ) • laplacianOp Γ hReg) v = v := by
  have : NormedAlgebra ℚ (lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) :=
    RestrictScalars.normedAlgebra ℚ ℂ _
  rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]

/-- Heat equation ODE on $\ell^2(V, \mathbb{C})$:
$\frac{d}{dt} (e^{-t \Delta} v) = -\Delta (e^{-t \Delta} v)$. -/
theorem hasDerivAt_exp_neg_smul_laplacianOp {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (v : lp (fun _ : Γ.V ↦ ℂ) 2) (t : ℂ) :
    HasDerivAt
      (fun s : ℂ ↦ NormedSpace.exp ((-s) • laplacianOp Γ hReg) v)
      (-laplacianOp Γ hReg (NormedSpace.exp ((-t) • laplacianOp Γ hReg) v))
      t := by
  have h1 : HasDerivAt (fun s : ℂ ↦ NormedSpace.exp (s • laplacianOp Γ hReg))
      (laplacianOp Γ hReg * NormedSpace.exp ((-t) • laplacianOp Γ hReg)) (-t) :=
    hasDerivAt_exp_smul_const' (laplacianOp Γ hReg) (-t)
  have hcomp : HasDerivAt (fun s : ℂ ↦ NormedSpace.exp ((-s) • laplacianOp Γ hReg))
      ((-1 : ℂ) • (laplacianOp Γ hReg * NormedSpace.exp ((-t) • laplacianOp Γ hReg))) t :=
    h1.scomp t (hasDerivAt_id' t).neg
  have hval := hcomp.clm_apply (hasDerivAt_const t v)
  refine hval.congr_deriv ?_
  simp only [neg_one_smul, neg_apply, mul_apply_eq_comp, map_zero, add_zero]

/-- Complex-time derivative of the Schrödinger propagator on $\ell^2(V, \mathbb{C})$:
$\frac{d}{dt} (e^{-it \Delta} v) = -i \Delta (e^{-it \Delta} v)$. -/
theorem hasDerivAt_exp_neg_I_smul_laplacianOp {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (v : lp (fun _ : Γ.V ↦ ℂ) 2) (t : ℂ) :
    HasDerivAt
      (fun s : ℂ ↦ NormedSpace.exp ((-Complex.I * s) • laplacianOp Γ hReg) v)
      ((-Complex.I) • laplacianOp Γ hReg
        (NormedSpace.exp ((-Complex.I * t) • laplacianOp Γ hReg) v))
      t := by
  have h1 : HasDerivAt (fun s : ℂ ↦ NormedSpace.exp (s • laplacianOp Γ hReg))
      (laplacianOp Γ hReg * NormedSpace.exp ((-Complex.I * t) • laplacianOp Γ hReg))
      (-Complex.I * t) :=
    hasDerivAt_exp_smul_const' (laplacianOp Γ hReg) (-Complex.I * t)
  have hlin : HasDerivAt (fun s : ℂ ↦ -Complex.I * s) (-Complex.I) t := by
    simpa using (hasDerivAt_id' t).const_mul (-Complex.I)
  have hcomp : HasDerivAt
      (fun s : ℂ ↦ NormedSpace.exp ((-Complex.I * s) • laplacianOp Γ hReg))
      ((-Complex.I) • (laplacianOp Γ hReg *
        NormedSpace.exp ((-Complex.I * t) • laplacianOp Γ hReg))) t :=
    h1.scomp t hlin
  have hval := hcomp.clm_apply (hasDerivAt_const t v)
  refine hval.congr_deriv ?_
  simp only [smul_apply, mul_apply_eq_comp, map_zero, add_zero]

/-- Schrödinger equation on $\ell^2(V, \mathbb{C})$:
$i \frac{d}{dt} (e^{-it \Delta} v) = \Delta (e^{-it \Delta} v)$. -/
theorem I_smul_deriv_exp_neg_I_smul_laplacianOp {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (v : lp (fun _ : Γ.V ↦ ℂ) 2) (t : ℂ) :
    Complex.I • deriv (fun s : ℂ ↦ NormedSpace.exp ((-Complex.I * s) • laplacianOp Γ hReg) v) t =
      laplacianOp Γ hReg (NormedSpace.exp ((-Complex.I * t) • laplacianOp Γ hReg) v) := by
  rw [(hasDerivAt_exp_neg_I_smul_laplacianOp hReg v t).deriv, smul_smul]
  have hI : Complex.I * (-Complex.I) = 1 := by linear_combination -Complex.I_sq
  rw [hI, one_smul]

end LaplacianAndODEs

/-! ### Non-Backtracking Semigroup Expansions and Tree Kernels (Section 6.3) -/

section SemigroupExpansions

/-- **Proposition 6.2 (`\ref{heatkernelbound}`, `\ref{eq:heat}`, heat semigroup expansion)**:
for a `(q + 1)`-regular Serre graph (`1 ≤ q`) and `t ≠ 0`,
$$e^{-t \Delta} = \sum_{r=0}^{\infty} h_{r,q}(t) A_r.$$ -/
theorem hasSum_exp_neg_smul_laplacianOp {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun r : ℕ ↦ heatKernelCoeff r (q : ℝ) t • nbwOp Γ hReg r)
      (NormedSpace.exp ((-t) • laplacianOp Γ hReg)) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_half_ne : (q : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne)
  have hq_half_mul : (q : ℂ) ^ (1 / 2 : ℂ) * (q : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hq_ne]; norm_num
  let z : ℂ := (q : ℂ) ^ (1 / 2 : ℂ) * t
  let S : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2 :=
    ((q : ℂ) ^ (-(1 / 2 : ℂ))) • adjOp Γ hReg
  have hz : z ≠ 0 := mul_ne_zero hq_half_ne ht
  have hzS : z • S = t • adjOp Γ hReg := by
    dsimp [z, S]; rw [smul_smul, mul_right_comm, hq_half_mul, one_mul]
  have hsplit : (-t) • laplacianOp Γ hReg = (-(((q : ℂ) + 1) * t)) • 1 + z • S := by
    rw [laplacianOp_def, hzS, smul_sub, sub_eq_add_neg, smul_smul, ← neg_smul, neg_neg]
    congr 2; ring
  have hcomm : Commute ((-(((q : ℂ) + 1) * t)) •
      (1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2)) (z • S) :=
    (Commute.one_left (z • S)).smul_left _
  have hexp_split : NormedSpace.exp ((-t) • laplacianOp Γ hReg) =
      Complex.exp (-(((q : ℂ) + 1) * t)) • NormedSpace.exp (z • S) := by
    have : NormedAlgebra ℚ (lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) :=
      RestrictScalars.normedAlgebra ℚ ℂ _
    rw [hsplit, NormedSpace.exp_add_of_commute hcomm]
    have h1 : NormedSpace.exp ((-(((q : ℂ) + 1) * t)) •
        (1 : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2)) =
        Complex.exp (-(((q : ℂ) + 1) * t)) • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
        Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
    rw [h1, smul_mul_assoc, one_mul]
  have hbase := (hasSum_exp_smul_serreChebyshev hq hz S).const_smul
    (Complex.exp (-(((q : ℂ) + 1) * t)))
  rw [← hexp_split] at hbase
  refine hbase.congr_fun fun r => ?_
  rw [nbwOp_eq_serreChebyshev hReg hq r, smul_smul, smul_smul]
  congr 1; rw [heatKernelCoeff_def]; simp only [Complex.ofReal_natCast]; dsimp only [z]
  have hz_inv : ((q : ℂ) ^ ((1 : ℂ) / 2) * t)⁻¹ = t⁻¹ * (q : ℂ) ^ (-(1 : ℂ) / 2) := by
    rw [mul_inv, mul_comm, neg_div, Complex.cpow_neg]
  have htsum_eq :
      (∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
        ((r + 1 + 2 * k : ℂ) *
          Complex.besselI (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t))) *
        (q : ℂ) ^ ((r : ℂ) / 2) =
      (q : ℂ) ^ (-(1 : ℂ) / 2) *
        ∑' k : ℕ, ((q : ℂ)⁻¹) ^ k * ((r : ℂ) + 2 * (k : ℂ) + 1) *
          Complex.besselI (r + 2 * k + 1) (2 * ((q : ℂ) ^ ((1 : ℂ) / 2) * t)) := by
    rw [← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hq_exp : (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) * (q : ℂ) ^ ((r : ℂ) / 2) =
        (q : ℂ) ^ (-(1 : ℂ) / 2) * ((q : ℂ)⁻¹) ^ k := by
      rw [inv_pow, ← Complex.cpow_natCast (q : ℂ) k, ← Complex.cpow_neg,
        ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne]
      congr 1; ring
    have hb_eq : Complex.besselI (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t) =
        Complex.besselI (r + 2 * k + 1) (2 * ((q : ℂ) ^ ((1 : ℂ) / 2) * t)) := by
      congr 1 <;> ring
    rw [hb_eq]
    calc (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
          ((r + 1 + 2 * k : ℂ) *
            Complex.besselI (r + 2 * k + 1) (2 * ((q : ℂ) ^ ((1 : ℂ) / 2) * t))) *
          (q : ℂ) ^ ((r : ℂ) / 2)
        = ((q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) * (q : ℂ) ^ ((r : ℂ) / 2)) *
            ((r : ℂ) + 2 * (k : ℂ) + 1) *
            Complex.besselI (r + 2 * k + 1) (2 * ((q : ℂ) ^ ((1 : ℂ) / 2) * t)) := by ring
      _ = (q : ℂ) ^ (-(1 : ℂ) / 2) *
            (((q : ℂ)⁻¹) ^ k * ((r : ℂ) + 2 * (k : ℂ) + 1) *
              Complex.besselI (r + 2 * k + 1) (2 * ((q : ℂ) ^ ((1 : ℂ) / 2) * t))) := by
          rw [hq_exp]; ring
  symm
  calc Complex.exp (-(((q : ℂ) + 1) * t)) *
        (((q : ℂ) ^ ((1 : ℂ) / 2) * t)⁻¹ *
          ∑' k : ℕ, ((q : ℂ)⁻¹) ^ k * ((r : ℂ) + 2 * (k : ℂ) + 1) *
            Complex.besselI (r + 2 * k + 1) (2 * ((q : ℂ) ^ ((1 : ℂ) / 2) * t)))
      = (Complex.exp (-((q : ℂ) + 1) * t) / t) *
          ((q : ℂ) ^ (-(1 : ℂ) / 2) *
            ∑' k : ℕ, ((q : ℂ)⁻¹) ^ k * ((r : ℂ) + 2 * (k : ℂ) + 1) *
              Complex.besselI (r + 2 * k + 1) (2 * ((q : ℂ) ^ ((1 : ℂ) / 2) * t))) := by
          rw [hz_inv, div_eq_mul_inv]; ring_nf
    _ = (Complex.exp (-((q : ℂ) + 1) * t) / t) *
          (∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
            ((r + 1 + 2 * k : ℂ) *
              Complex.besselI (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t))) *
          (q : ℂ) ^ ((r : ℂ) / 2) := by rw [← htsum_eq]; ring
    _ = (Complex.exp (-((q : ℂ) + 1) * t) / t *
          ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
            ((r + 1 + 2 * k : ℂ) *
              Complex.besselI (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t))) *
          (q : ℂ) ^ ((r : ℂ) / 2) := by rw [neg_mul]

/-- **Proposition 6.2 (`\ref{heatkernelbound}`, split `r = 0` + tail form)**:
$$e^{-t \Delta} = h_{0,q}(t) I + \sum_{r=1}^{\infty} h_{r,q}(t) A_r.$$ -/
theorem exp_neg_smul_laplacianOp_eq_add_tsum {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : t ≠ 0) :
    NormedSpace.exp ((-t) • laplacianOp Γ hReg) =
      heatKernelCoeff 0 (q : ℝ) t • 1 +
        ∑' r : ℕ, heatKernelCoeff (r + 1) (q : ℝ) t • nbwOp Γ hReg (r + 1) := by
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_exp_neg_smul_laplacianOp hReg hq ht)
  simp only [Finset.sum_range_one, nbwOp_zero] at hs
  exact sub_eq_iff_eq_add'.mp hs.tsum_eq.symm

/-- Exact identity `h_{r,q}(it) = w_{r,q}(t)` relating `heatKernelCoeff` and
`schrodingerKernelCoeff`. -/
theorem heatKernelCoeff_I_mul (r : ℕ) (q : ℝ) {t : ℂ} (ht : t ≠ 0) :
    heatKernelCoeff r q (Complex.I * t) = schrodingerKernelCoeff r q t := by
  rw [heatKernelCoeff_def, schrodingerKernelCoeff_def]
  have hI_div : Complex.exp (-((q : ℂ) + 1) * (Complex.I * t)) / (Complex.I * t) =
      (-Complex.I) * (Complex.exp (-Complex.I * ((q : ℂ) + 1) * t) / t) := by
    rw [show -((q : ℂ) + 1) * (Complex.I * t) = -Complex.I * ((q : ℂ) + 1) * t by ring]
    field_simp [ht, Complex.I_ne_zero]
    simp [Complex.I_sq]
  have htsum :
      (∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
        ((r + 1 + 2 * k : ℂ) *
          Complex.besselI (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * (Complex.I * t)))) =
      Complex.I *
        ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
          (Complex.I ^ (r + 2 * k) *
            ((r + 1 + 2 * k : ℂ) *
              Complex.besselJ (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t))) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
    rw [show 2 * (q : ℂ) ^ (1 / 2 : ℂ) * (Complex.I * t) =
        Complex.I * (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t) by ring,
      show (r : ℂ) + 1 + 2 * (k : ℂ) = ((r + 1 + 2 * k : ℕ) : ℂ) by push_cast; ring,
      besselI_I_mul_natCast, show r + 1 + 2 * k = (r + 2 * k) + 1 by omega, pow_succ]
    push_cast; ring
  rw [hI_div, htsum]
  have hnegI_I : (-Complex.I) * Complex.I = 1 := by linear_combination -Complex.I_sq
  calc ((-Complex.I) * (Complex.exp (-Complex.I * ((q : ℂ) + 1) * t) / t)) *
        (Complex.I *
          ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
            (Complex.I ^ (r + 2 * k) *
              ((r + 1 + 2 * k : ℂ) *
                Complex.besselJ (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t))))
      = ((-Complex.I) * Complex.I) *
          ((Complex.exp (-Complex.I * ((q : ℂ) + 1) * t) / t) *
            ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
              (Complex.I ^ (r + 2 * k) *
                ((r + 1 + 2 * k : ℂ) *
                  Complex.besselJ (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t)))) := by ring
    _ = (Complex.exp (-Complex.I * ((q : ℂ) + 1) * t) / t) *
          ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
            (Complex.I ^ (r + 2 * k) *
              ((r + 1 + 2 * k : ℂ) *
                Complex.besselJ (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t))) := by
          rw [hnegI_I, one_mul]

/-- **Proposition 6.2 (`\ref{wave}`, Schrödinger group expansion)**:
for a `(q + 1)`-regular Serre graph (`1 ≤ q`) and `t ≠ 0`,
$$e^{-it\Delta} = \sum_{r=0}^{\infty} h_{r,q}(it) A_r.$$ -/
theorem hasSum_exp_neg_I_smul_laplacianOp {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun r : ℕ ↦ heatKernelCoeff r (q : ℝ) (Complex.I * t) • nbwOp Γ hReg r)
      (NormedSpace.exp ((-Complex.I * t) • laplacianOp Γ hReg)) := by
  have h1 := hasSum_exp_neg_smul_laplacianOp hReg hq (mul_ne_zero Complex.I_ne_zero ht)
  rwa [show -(Complex.I * t) = -Complex.I * t by ring] at h1

/-- **Proposition 6.2 (`\ref{wave}`, Schrödinger group expansion via `schrodingerKernelCoeff`)**:
for a `(q + 1)`-regular Serre graph (`1 ≤ q`) and `t ≠ 0`,
$$e^{-it\Delta} = \sum_{r=0}^{\infty} w_{r,q}(t) A_r.$$ -/
theorem hasSum_exp_neg_I_smul_laplacianOp_schrodinger {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun r : ℕ ↦ schrodingerKernelCoeff r (q : ℝ) t • nbwOp Γ hReg r)
      (NormedSpace.exp ((-Complex.I * t) • laplacianOp Γ hReg)) :=
  (hasSum_exp_neg_I_smul_laplacianOp hReg hq ht).congr_fun fun r => by
    rw [heatKernelCoeff_I_mul r (q : ℝ) ht]

/-- **Proposition 6.2 (`\ref{wave}`, split `r = 0` + tail form)**:
$$e^{-it\Delta} = h_{0,q}(it) I + \sum_{r=1}^{\infty} h_{r,q}(it) A_r.$$ -/
theorem exp_neg_I_smul_laplacianOp_eq_add_tsum {Γ : SerreGraph} {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : t ≠ 0) :
    NormedSpace.exp ((-Complex.I * t) • laplacianOp Γ hReg) =
      heatKernelCoeff 0 (q : ℝ) (Complex.I * t) • 1 +
        ∑' r : ℕ, heatKernelCoeff (r + 1) (q : ℝ) (Complex.I * t) • nbwOp Γ hReg (r + 1) := by
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_exp_neg_I_smul_laplacianOp hReg hq ht)
  simp only [Finset.sum_range_one, nbwOp_zero] at hs
  exact sub_eq_iff_eq_add'.mp hs.tsum_eq.symm

/-- **Corollary 6.3 (`\ref{heattree}`, heat kernel on a regular tree)**: on a `(q + 1)`-regular
Serre tree (`1 ≤ q`), for any vertices `u, v` and `t ≠ 0`,
$$\langle \mathbf{1}_u, e^{-t\Delta}\mathbf{1}_v \rangle = h_{\mathrm{dist}(u,v),q}(t).$$ -/
theorem inner_single_exp_neg_smul_laplacianOp_of_isTree {Γ : SerreGraph} [DecidableEq Γ.V]
    (hTree : Γ.IsTree) {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    (u v : Γ.V) {t : ℂ} (ht : t ≠ 0) :
    ⟪lp.single 2 u 1, NormedSpace.exp ((-t) • laplacianOp Γ hReg) (lp.single 2 v 1)⟫_ℂ =
      heatKernelCoeff (Γ.dist u v) (q : ℝ) t := by
  let Φ : (lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2) →L[ℂ] ℂ :=
    (innerSL ℂ (lp.single 2 u 1)).comp
      (ContinuousLinearMap.apply ℂ (lp (fun _ : Γ.V ↦ ℂ) 2) (lp.single 2 v 1))
  have hsum := (hasSum_exp_neg_smul_laplacianOp hReg hq ht).map Φ Φ.continuous
  have hterm : (fun r : ℕ ↦ Φ (heatKernelCoeff r (q : ℝ) t • nbwOp Γ hReg r)) =
      fun r : ℕ ↦ if r = Γ.dist u v then heatKernelCoeff (Γ.dist u v) (q : ℝ) t else 0 := by
    ext r
    simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, smul_apply, inner_smul_right,
      inner_single_nbwOp_single, nbwCount_eq_ite_dist_of_isTree hTree r u v]
    split_ifs with h <;> simp [h]
  exact (hsum.congr_fun fun r => (congrFun hterm r).symm).unique (hasSum_ite_eq (Γ.dist u v) _)

/-- **Corollary 6.3 (`\ref{heattree}`, Schrödinger kernel on a regular tree)**: on a
`(q + 1)`-regular Serre tree (`1 ≤ q`), for any vertices `u, v` and `t ≠ 0`,
$$\langle \mathbf{1}_u, e^{-it\Delta}\mathbf{1}_v \rangle = h_{\mathrm{dist}(u,v),q}(it).$$ -/
theorem inner_single_exp_neg_I_smul_laplacianOp_of_isTree {Γ : SerreGraph} [DecidableEq Γ.V]
    (hTree : Γ.IsTree) {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    (u v : Γ.V) {t : ℂ} (ht : t ≠ 0) :
    ⟪lp.single 2 u 1,
      NormedSpace.exp ((-Complex.I * t) • laplacianOp Γ hReg) (lp.single 2 v 1)⟫_ℂ =
      heatKernelCoeff (Γ.dist u v) (q : ℝ) (Complex.I * t) := by
  have h := inner_single_exp_neg_smul_laplacianOp_of_isTree hTree hReg hq u v
    (mul_ne_zero Complex.I_ne_zero ht)
  rwa [show -(Complex.I * t) = -Complex.I * t by ring] at h

end SemigroupExpansions

/-! ### $\ell^2(L^D)$ Operator Bridge on Integer Grid Lattices (Section 6.4) -/

section LatticeOperators

/-- For `1 ≤ D`, the `D`-dimensional grid lattice `latticeGraph D` is `((2 * D - 1) + 1)`-regular.
-/
theorem isRegular_latticeGraph_pred {D : ℕ} (hD : 1 ≤ D) :
    IsRegular (latticeGraph D) ((2 * D - 1) + 1) := by
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * D)] using isRegular_latticeGraph D

/-- **Proposition 6.5 (operator matrix-entry form)**: on $\ell^2(L^D)$,
$$\langle \mathbf{1}_{\mathbf{m}_1}, e^{t A_{L^D}} \mathbf{1}_{\mathbf{m}_2} \rangle =
\prod_{l=1}^D I_{|m_{1,l} - m_{2,l}|}(2t).$$ -/
theorem inner_single_exp_smul_adjOp_latticeGraph {D q : ℕ}
    (hReg : IsRegular (latticeGraph D) (q + 1)) (t : ℂ) (m₁ m₂ : Fin D → ℤ) :
    ⟪(lp.single 2 m₁ (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2),
      NormedSpace.exp (t • adjOp (latticeGraph D) hReg)
        (lp.single 2 m₂ (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2)⟫_ℂ =
      ∏ l : Fin D, Complex.besselI (Int.natAbs (m₁ l - m₂ l)) (2 * t) := by
  have hq2D : q + 1 = 2 * D :=
    (hReg.ncard_outDarts (fun _ ↦ 0)).symm.trans
      ((isRegular_latticeGraph D).ncard_outDarts (fun _ ↦ 0))
  have hq : 1 ≤ q := by omega
  let x₁ : lp (fun _ : (latticeGraph D).V ↦ ℂ) 2 :=
    (lp.single 2 m₁ (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2)
  let x₂ : lp (fun _ : (latticeGraph D).V ↦ ℂ) 2 :=
    (lp.single 2 m₂ (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2)
  change ⟪x₁, NormedSpace.exp (t • adjOp (latticeGraph D) hReg) x₂⟫_ℂ = _
  let Φ : (lp (fun _ : (latticeGraph D).V ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : (latticeGraph D).V ↦ ℂ) 2) →L[ℂ] ℂ :=
    (innerSL ℂ x₁).comp
      (ContinuousLinearMap.apply ℂ (lp (fun _ : (latticeGraph D).V ↦ ℂ) 2) x₂)
  have hexp := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ)
    (t • adjOp (latticeGraph D) hReg)).map Φ Φ.continuous
  have hterm :
      (fun n : ℕ ↦
        Φ (NormedSpace.expSeries ℂ
          (lp (fun _ : (latticeGraph D).V ↦ ℂ) 2 →L[ℂ]
            lp (fun _ : (latticeGraph D).V ↦ ℂ) 2)
          n (fun _ ↦ t • adjOp (latticeGraph D) hReg))) =
      fun n : ℕ ↦ (latticeWalkCount D n m₁ m₂ : ℂ) * t ^ n / (n.factorial : ℂ) := by
    ext n
    rw [NormedSpace.expSeries_apply_eq, smul_pow, smul_smul]
    simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, smul_apply, inner_smul_right]
    have hpow : ⟪x₁, (adjOp (latticeGraph D) hReg ^ n) x₂⟫_ℂ =
        (walkCount (latticeGraph D) n m₁ m₂ : ℂ) := by
      let m₁' : (latticeGraph D).V := m₁
      let m₂' : (latticeGraph D).V := m₂
      classical
      have hx₁ : x₁ = lp.single 2 m₁' (1 : ℂ) := by
        apply lp.ext; funext (v : (latticeGraph D).V)
        let v' : Fin D → ℤ := v
        have hl : (x₁ : (latticeGraph D).V → ℂ) v = if v' = m₁ then 1 else 0 := by
          change (lp.single 2 m₁ (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2) v' = _
          rw [lp.coeFn_single, Pi.single_apply]
        have hr : (lp.single 2 m₁' (1 : ℂ) : lp (fun _ : (latticeGraph D).V ↦ ℂ) 2) v =
            if v' = m₁ then 1 else 0 := by
          rw [lp.coeFn_single, Pi.single_apply]
          exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
        exact hl.trans hr.symm
      have hx₂ : x₂ = lp.single 2 m₂' (1 : ℂ) := by
        apply lp.ext; funext (v : (latticeGraph D).V)
        let v' : Fin D → ℤ := v
        have hl : (x₂ : (latticeGraph D).V → ℂ) v = if v' = m₂ then 1 else 0 := by
          change (lp.single 2 m₂ (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2) v' = _
          rw [lp.coeFn_single, Pi.single_apply]
        have hr : (lp.single 2 m₂' (1 : ℂ) : lp (fun _ : (latticeGraph D).V ↦ ℂ) 2) v =
            if v' = m₂ then 1 else 0 := by
          rw [lp.coeFn_single, Pi.single_apply]
          exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
        exact hl.trans hr.symm
      rw [hx₁, hx₂]
      exact inner_single_adjOp_pow_single hReg hq n m₁' m₂'
    have hwalk : (walkCount (latticeGraph D) n m₁ m₂ : ℂ) =
        (latticeWalkCount D n m₁ m₂ : ℂ) := rfl
    rw [hpow, hwalk, div_eq_mul_inv]
    ring
  have hexp' : HasSum (fun n : ℕ ↦ (latticeWalkCount D n m₁ m₂ : ℂ) * t ^ n / (n.factorial : ℂ))
      (Φ (NormedSpace.exp (t • adjOp (latticeGraph D) hReg))) := by
    refine hexp.congr_fun fun n => ?_
    exact (congrFun hterm n).symm
  exact hexp'.unique (hasSum_latticeWalkCount_mul_pow_div_factorial D t m₁ m₂)

/-- **Proposition 6.4 (operator matrix-entry form)**: on $\ell^2(L^D)$,
$$\langle \mathbf{1}_{\mathbf{m}_1}, e^{-t \Delta_{L^D}} \mathbf{1}_{\mathbf{m}_2} \rangle =
\mathrm{latticeHeatKernel}(D, t, \mathbf{m}_1, \mathbf{m}_2) =
e^{-2Dt} \prod_{l=1}^D I_{|m_{1,l} - m_{2,l}|}(2t).$$ -/
theorem inner_single_exp_neg_smul_laplacianOp_latticeGraph {D q : ℕ}
    (hReg : IsRegular (latticeGraph D) (q + 1)) (t : ℂ) (m₁ m₂ : Fin D → ℤ) :
    ⟪(lp.single 2 m₁ (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2),
      NormedSpace.exp ((-t) • laplacianOp (latticeGraph D) hReg)
        (lp.single 2 m₂ (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2)⟫_ℂ =
      latticeHeatKernel D t m₁ m₂ := by
  have hq2D : q + 1 = 2 * D :=
    (hReg.ncard_outDarts (fun _ ↦ 0)).symm.trans
      ((isRegular_latticeGraph D).ncard_outDarts (fun _ ↦ 0))
  have hq_cast : ((q : ℂ) + 1) = 2 * (D : ℂ) := by
    exact_mod_cast hq2D
  have hsplit : (-t) • laplacianOp (latticeGraph D) hReg =
      (-2 * (D : ℂ) * t) • (1 : lp (fun _ : (latticeGraph D).V ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : (latticeGraph D).V ↦ ℂ) 2) + t • adjOp (latticeGraph D) hReg := by
    rw [laplacianOp_def, hq_cast, smul_sub, sub_eq_add_neg, smul_smul, ← neg_smul, neg_neg]
    congr 2; ring
  have hcomm : Commute
      ((-2 * (D : ℂ) * t) • (1 : lp (fun _ : (latticeGraph D).V ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : (latticeGraph D).V ↦ ℂ) 2))
      (t • adjOp (latticeGraph D) hReg) :=
    (Commute.one_left _).smul_left _
  have hexp_split : NormedSpace.exp ((-t) • laplacianOp (latticeGraph D) hReg) =
      Complex.exp (-2 * (D : ℂ) * t) •
        NormedSpace.exp (t • adjOp (latticeGraph D) hReg) := by
    have : NormedAlgebra ℚ (lp (fun _ : (latticeGraph D).V ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : (latticeGraph D).V ↦ ℂ) 2) :=
      RestrictScalars.normedAlgebra ℚ ℂ _
    rw [hsplit, NormedSpace.exp_add_of_commute hcomm]
    have h1 : NormedSpace.exp ((-2 * (D : ℂ) * t) •
        (1 : lp (fun _ : (latticeGraph D).V ↦ ℂ) 2 →L[ℂ]
          lp (fun _ : (latticeGraph D).V ↦ ℂ) 2)) =
        Complex.exp (-2 * (D : ℂ) * t) • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
        Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
    rw [h1, smul_mul_assoc, one_mul]
  let x₁ : lp (fun _ : (latticeGraph D).V ↦ ℂ) 2 :=
    (lp.single 2 m₁ (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2)
  let x₂ : lp (fun _ : (latticeGraph D).V ↦ ℂ) 2 :=
    (lp.single 2 m₂ (1 : ℂ) : lp (fun _ : Fin D → ℤ ↦ ℂ) 2)
  change ⟪x₁, NormedSpace.exp ((-t) • laplacianOp (latticeGraph D) hReg) x₂⟫_ℂ = _
  rw [hexp_split, smul_apply, inner_smul_right]
  have hadj : ⟪x₁, NormedSpace.exp (t • adjOp (latticeGraph D) hReg) x₂⟫_ℂ =
      ∏ l : Fin D, Complex.besselI (Int.natAbs (m₁ l - m₂ l)) (2 * t) :=
    inner_single_exp_smul_adjOp_latticeGraph hReg t m₁ m₂
  rw [hadj, latticeHeatKernel_eq_exp_mul_prod_besselI]

end LatticeOperators

/-! ### Section 6.3 Printed-Formula Discrepancies -/

section Section63Discrepancies

private lemma besselJ_zero_one_re_ge : (3 / 4 : ℝ) ≤ (Complex.besselJ 0 1).re := by
  let a : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)
  have ha_anti : ∀ m : ℕ, a (2 * m + 1) ≤ a (2 * m) := by
    intro m
    dsimp [a]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · have hf : ((2 * m).factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ (2 * m).factorial by positivity]) hf
  have hs := (Complex.hasSum_besselJ_natCast 0 1).map Complex.reCLM Complex.continuous_re
  rw [Complex.reCLM_apply, Nat.cast_zero] at hs
  have hs_real : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * a j) (Complex.besselJ 0 1).re := by
    refine hs.congr_fun fun j ↦ ?_
    have hc : ((-1 : ℂ) ^ j * ((1 : ℂ) / 2) ^ (2 * j + 0) /
        ((j.factorial : ℂ) * ((j + 0).factorial : ℂ))) =
        ((((-1 : ℝ) ^ j * a j : ℝ)) : ℂ) := by
      dsimp [a]; push_cast; ring
    rw [Function.comp_apply, Complex.reCLM_apply, hc, Complex.ofReal_re]
  have hpart_ge : ∀ M : ℕ,
      (3 / 4 : ℝ) ≤ ∑ j ∈ Finset.range (2 * (M + 1)), (-1 : ℝ) ^ j * a j := by
    intro M
    induction M with
    | zero =>
      simp only [zero_add, mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp [a]
      norm_num
    | succ M ih =>
      rw [show 2 * (M + 1 + 1) = 2 * (M + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hev : (-1 : ℝ) ^ (2 * (M + 1)) = 1 := by rw [pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * (M + 1) + 1) = -1 := by rw [pow_succ, hev]; norm_num
      have hpair : 0 ≤ (-1 : ℝ) ^ (2 * (M + 1)) * a (2 * (M + 1)) +
          (-1 : ℝ) ^ (2 * (M + 1) + 1) * a (2 * (M + 1) + 1) := by
        rw [hev, hodd, one_mul, neg_one_mul]
        linarith [ha_anti (M + 1)]
      linarith
  have htend :
      Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (2 * (M + 1)), (-1 : ℝ) ^ j * a j)
        atTop (𝓝 (Complex.besselJ 0 1).re) :=
    hs_real.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun M hM ↦ by omega⟩)
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hpart_ge)

private lemma besselJ_zero_one_ne_zero : Complex.besselJ 0 1 ≠ 0 := by
  intro h0
  have hre := besselJ_zero_one_re_ge
  rw [h0, Complex.zero_re] at hre
  linarith

private lemma exp_I_ne_exp_neg_I : Complex.exp Complex.I ≠ Complex.exp (-Complex.I) := by
  intro h
  have him := congrArg Complex.im h
  rw [Complex.exp_im, Complex.exp_im] at him
  simp only [Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, neg_zero, Real.exp_zero,
    one_mul, Real.sin_neg] at him
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  linarith

/-- Counterexample showing the printed Eq. (`\ref{wave}`) formula for `w_{r,q}(t)` in
`arXiv:2406.17505v3` (carrying an erroneous outer minus sign and `(-i)^{r+2k}`) fails at
`q = 1, r = 0, t = 1 / 2`. -/
theorem schrodingerKernelCoeff_printed_false :
    ∃ r q : ℕ, ∃ t : ℂ, 1 ≤ q ∧ t ≠ 0 ∧
      schrodingerKernelCoeff r (q : ℝ) t ≠
        -(Complex.exp (-Complex.I * ((q : ℂ) + 1) * t) / t) *
          ∑' k : ℕ, (q : ℂ) ^ (-((r + 2 * k + 1 : ℂ) / 2)) *
            ((-Complex.I) ^ (r + 2 * k) *
              ((r + 1 + 2 * k : ℂ) *
                Complex.besselJ (r + 1 + 2 * k) (2 * (q : ℂ) ^ (1 / 2 : ℂ) * t))) := by
  refine ⟨0, 1, 1 / 2, le_rfl, by norm_num, ?_⟩
  simp only [Nat.cast_zero, Nat.cast_one]
  have hphase : ∀ k : ℕ, (-Complex.I) ^ (0 + 2 * k) = Complex.I ^ (0 + 2 * k) := fun k => by
    simp only [zero_add, pow_mul]
    rw [show (-Complex.I) ^ 2 = -1 by linear_combination Complex.I_sq, Complex.I_sq]
  have hprinted :
      -(Complex.exp (-Complex.I * (1 + 1) * (1 / 2 : ℂ)) / (1 / 2 : ℂ)) *
          ∑' k : ℕ, (1 : ℂ) ^ (-((0 + 2 * k + 1 : ℂ) / 2)) *
            ((-Complex.I) ^ (0 + 2 * k) *
              ((0 + 1 + 2 * k : ℂ) *
                Complex.besselJ (0 + 1 + 2 * k)
                  (2 * (1 : ℂ) ^ (1 / 2 : ℂ) * (1 / 2 : ℂ)))) =
        -schrodingerKernelCoeff 0 1 (1 / 2) := by
    rw [schrodingerKernelCoeff_def, neg_mul]
    simp only [Complex.ofReal_one, Nat.cast_zero]
    congr 2
    refine tsum_congr fun k => ?_
    rw [hphase k]
  rw [hprinted]
  intro hbad
  have hzero : schrodingerKernelCoeff 0 1 (1 / 2) = 0 := by
    linear_combination (1 / 2 : ℂ) * hbad
  rw [schrodingerKernelCoeff_one 0 (by norm_num : (1 / 2 : ℂ) ≠ 0)] at hzero
  simp only [pow_zero, one_mul, Nat.cast_zero,
    show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num] at hzero
  exact besselJ_zero_one_ne_zero
    ((mul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _))

/-- Counterexample showing the printed Remark 6.2 formula `(-i)^n e^{2it} J_r(2t)` for `w_{r,1}(t)`
in `arXiv:2406.17505v3` fails at `r = 0, n = 0, t = 1 / 2`. -/
theorem schrodingerKernelCoeff_one_printed_false :
    ∃ r n : ℕ, ∃ t : ℂ, t ≠ 0 ∧
      schrodingerKernelCoeff r 1 t ≠
        (-Complex.I) ^ n * Complex.exp (2 * Complex.I * t) * Complex.besselJ r (2 * t) := by
  refine ⟨0, 0, 1 / 2, by norm_num, ?_⟩
  rw [schrodingerKernelCoeff_one 0 (by norm_num : (1 / 2 : ℂ) ≠ 0)]
  simp only [pow_zero, one_mul, Nat.cast_zero,
    show -2 * Complex.I * (1 / 2 : ℂ) = -Complex.I by ring,
    show 2 * Complex.I * (1 / 2 : ℂ) = Complex.I by ring,
    show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num]
  intro hbad
  have hexp : Complex.exp (-Complex.I) = Complex.exp Complex.I :=
    mul_right_cancel₀ besselJ_zero_one_ne_zero hbad
  exact exp_I_ne_exp_neg_I hexp.symm

private lemma isRegular_line : IsRegular TauCeti.GTree.line.toSerreGraph (1 + 1) := by
  intro v
  let z : ℤ := TauCeti.SerreGraph.lineVertexEquiv v
  let e₁ : TauCeti.GTree.line.toSerreGraph.E := ((z, true) : ℤ × Bool)
  let e₂ : TauCeti.GTree.line.toSerreGraph.E := ((z - 1, false) : ℤ × Bool)
  have hv : outDarts TauCeti.GTree.line.toSerreGraph v = ({e₁, e₂} :
      Set TauCeti.GTree.line.toSerreGraph.E) := by
    ext e
    rw [mem_outDarts_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    let p : ℤ × Bool := e
    have h1 : TauCeti.SerreGraph.lineVertexEquiv (TauCeti.GTree.line.toSerreGraph.src e) =
        if p.2 then p.1 else p.1 + 1 :=
      TauCeti.SerreGraph.lineVertexEquiv_src p
    have hsrc : TauCeti.GTree.line.toSerreGraph.src e = v ↔
        (if p.2 then p.1 else p.1 + 1) = z := by
      rw [← h1]
      exact TauCeti.SerreGraph.lineVertexEquiv.injective.eq_iff.symm
    have he12 : (e = e₁ ∨ e = e₂) ↔ (p = (z, true) ∨ p = (z - 1, false)) := by rfl
    rw [hsrc, he12]
    rcases p with ⟨a, b⟩
    cases b <;> simp [Prod.ext_iff]; omega
  rw [hv]
  refine ⟨(Set.finite_singleton _).insert _, ?_⟩
  exact Set.ncard_pair (by
    intro h
    have h2 : (true : Bool) = false := congrArg (fun (x : ℤ × Bool) => x.2) h
    simp at h2)

private lemma besselI_zero_neg_I : Complex.besselI 0 (-Complex.I) = Complex.besselJ 0 1 := by
  have hrel := besselI_I_mul_natCast 0 (-1)
  rw [Nat.cast_zero, pow_zero, one_mul, mul_neg_one] at hrel
  have heven : Complex.besselJ ((0 : ℕ) : ℂ) (-1) = Complex.besselJ ((0 : ℕ) : ℂ) 1 := by
    refine (Complex.hasSum_besselJ_natCast 0 (-1)).unique
      ((Complex.hasSum_besselJ_natCast 0 1).congr_fun fun j => ?_)
    have hp : ((-1 : ℂ) / 2) ^ (2 * j + 0) = ((1 : ℂ) / 2) ^ (2 * j + 0) := by
      simp only [add_zero, pow_mul]
      rw [show ((-1 : ℂ) / 2) ^ 2 = ((1 : ℂ) / 2) ^ 2 by ring]
    rw [hp]
  rw [Nat.cast_zero] at heven
  exact hrel.trans heven

/-- Counterexample showing the printed Corollary 6.3 identity
`(e^{it\Delta})_{u,v} = w_{d(u,v),q}(t)` (with `+it` instead of `-it`) in `arXiv:2406.17505v3`
fails on the `2`-regular tree `TauCeti.GTree.line` at `u = v = 0, q = 1, t = 1 / 2`. -/
theorem inner_single_exp_I_smul_laplacianOp_of_isTree_printed_false :
    ∃ (Γ : SerreGraph.{0, 0}) (_ : DecidableEq Γ.V) (_ : Γ.IsTree) (q : ℕ)
      (hReg : IsRegular Γ (q + 1)) (_ : 1 ≤ q) (u v : Γ.V) (t : ℂ), t ≠ 0 ∧
      ⟪lp.single 2 u 1,
        NormedSpace.exp ((Complex.I * t) • laplacianOp Γ hReg) (lp.single 2 v 1)⟫_ℂ ≠
        schrodingerKernelCoeff (Γ.dist u v) (q : ℝ) t := by
  let instDec : DecidableEq TauCeti.GTree.line.toSerreGraph.V := inferInstanceAs (DecidableEq ℤ)
  let u₀ : TauCeti.GTree.line.toSerreGraph.V := TauCeti.SerreGraph.lineVertexEquiv.symm 0
  refine ⟨TauCeti.GTree.line.toSerreGraph, instDec,
    TauCeti.GTree.line.isTree, 1, isRegular_line, le_rfl, u₀, u₀, 1 / 2, by norm_num, ?_⟩
  have hlhs := inner_single_exp_neg_smul_laplacianOp_of_isTree
    TauCeti.GTree.line.isTree isRegular_line le_rfl u₀ u₀
    (t := -Complex.I * (1 / 2)) (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))
  rw [show -(-Complex.I * (1 / 2 : ℂ)) = Complex.I * (1 / 2 : ℂ) by ring,
    TauCeti.GTree.line.toSerreGraph.dist_self u₀, Nat.cast_one,
    heatKernelCoeff_one 0 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))] at hlhs
  have heq : ⟪lp.single 2 u₀ (1 : ℂ),
      NormedSpace.exp ((Complex.I * (1 / 2)) •
        laplacianOp TauCeti.GTree.line.toSerreGraph isRegular_line)
        (lp.single 2 u₀ (1 : ℂ))⟫_ℂ =
      Complex.exp Complex.I * Complex.besselJ 0 1 := by
    refine hlhs.trans ?_
    simp only [Nat.cast_zero, show -2 * (-Complex.I * (1 / 2 : ℂ)) = Complex.I by ring,
      show 2 * (-Complex.I * (1 / 2 : ℂ)) = -Complex.I by ring, besselI_zero_neg_I]
  rw [heq, TauCeti.GTree.line.toSerreGraph.dist_self u₀, Nat.cast_one,
    schrodingerKernelCoeff_one 0 (by norm_num : (1 / 2 : ℂ) ≠ 0)]
  simp only [pow_zero, one_mul, Nat.cast_zero,
    show -2 * Complex.I * (1 / 2 : ℂ) = -Complex.I by ring,
    show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num]
  intro hbad
  exact exp_I_ne_exp_neg_I (mul_right_cancel₀ besselJ_zero_one_ne_zero hbad)

end Section63Discrepancies

end Papers.arxiv_2406_17505
