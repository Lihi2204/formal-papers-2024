module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Chen and Honghu Liu,
   "Minimum Reduced-Order Models via Causal Inference", arXiv:2407.00271 (v2),
   https://arxiv.org/abs/2407.00271v2.
   Original paper copyright (c) 2024 Nan Chen and Honghu Liu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2407_00271.KSETripleProducts

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier-Galerkin ODE System and Feature-Library Sparsity of the 1D KSE

This module formalizes the `2N`-dimensional Fourier-Galerkin truncation of the 1D periodic
Kuramoto--Sivashinsky equation (KSE), its Parseval kinetic energy identity and discrete nonlinear
energy conservation, its representation in the canonical linear-plus-quadratic monomial library
`QuadLibIdx (2 * N)`, and the exact combinatorial count of nonzero terms in the vector field
(`295` out of `20 × 230 = 4600` possible entries for `N = 10` in the benchmark regime).

## Main declarations

- `Dynamics.KSE.kseGalerkinField`, `Dynamics.KSE.kseGalerkinField_energy`: reconstructed spatial
  field `u_G` and Parseval identity `∫_0^L u_G(x)² dx = ∑_i a_i²`.
- `Dynamics.KSE.kseGalerkinQuad`, `Dynamics.KSE.kseGalerkinRHS`,
  `Dynamics.KSE.kseGalerkinQuad_eq_sym`, `Dynamics.KSE.kseGalerkinRHS_eq_sym`,
  `Dynamics.KSE.kseGalerkinQuad_energy_conserved`: `2N`-dimensional Fourier-Galerkin ODE system,
  invariance under replacing raw `B` with `B_sym`, and discrete kinetic energy conservation.
- `Dynamics.KSE.QuadLibIdx`, `Dynamics.KSE.card_quadLibIdx`, `Dynamics.KSE.card_quadLibIdx_20`:
  canonical linear-plus-quadratic feature library index type of cardinality `d + d(d+1)/2` (`230`
  for `d = 20`).
- `Dynamics.KSE.kseGalerkinLibMonomial`, `Dynamics.KSE.kseGalerkinLibCoeff`,
  `Dynamics.KSE.kseGalerkinRHS_eq_sum_libCoeff`: exact expansion of the Fourier-Galerkin vector
  field in the feature library.
- `Dynamics.KSE.card_support_kseGalerkinLibCoeff`,
  `Dynamics.KSE.card_support_kseGalerkinLibCoeff_paper`: closed-form nonzero support count
  `2N + 3N(N-1)/2 + 2⌊N²/4⌋ + N(N-1)` and specialization to `295` for `N = 10`.

## Source correspondence

Formalizes Sections 3.1.1 and 3.2 (`Sec_Galerkin_eigen`, `Sec_ROM_eigenbasis`) of Nan Chen and
Honghu Liu, "Minimum Reduced-Order Models via Causal Inference", `arXiv:2407.00271v2`: equations
`Eq_uG_eigen`, `KSE_Galerkin_eig`, `Fig_KSE_bif`, `Eq_library_order`, and
`Fig_Nonzero_terms_eigenbasis`.

## Formalization Notes

See `Papers.arxiv_2407_00271.KSETripleProducts` for the symmetrization note on `Sparse2` and
`Sparse3`; `kseGalerkinQuad_eq_sym` and `kseGalerkinRHS_eq_sym` prove that the resulting
Fourier-Galerkin ODE `KSE_Galerkin_eig` is identically unchanged.
-/

@[expose] public section

namespace Dynamics.KSE

open scoped BigOperators

/-- Reconstructed spatial field `u_G(x) = ∑_{ℓ,n} a_n^ℓ e_n^ℓ(x)` of the `2N`-mode
Fourier-Galerkin truncation. -/
noncomputable def kseGalerkinField (L : ℝ) (N : ℕ) (a : Fin 2 × Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 2 × Fin N, a i * kseMode L (i.2.1 + 1) i.1 x

/-- Definitional unfolding of `kseGalerkinField`. -/
theorem kseGalerkinField_def (L : ℝ) (N : ℕ) (a : Fin 2 × Fin N → ℝ) (x : ℝ) :
    kseGalerkinField L N a x = ∑ i : Fin 2 × Fin N, a i * kseMode L (i.2.1 + 1) i.1 x := rfl

/-- Parseval / kinetic energy identity: `∫_0^L u_G(x)² dx = ∑_i a_i²` for `L > 0`. -/
theorem kseGalerkinField_energy {L : ℝ} (hL : 0 < L) (N : ℕ) (a : Fin 2 × Fin N → ℝ) :
    ∫ x in (0 : ℝ)..L, (kseGalerkinField L N a x) ^ 2 = ∑ i : Fin 2 × Fin N, (a i) ^ 2 := by
  have hsq : (fun x ↦ (kseGalerkinField L N a x) ^ 2) =
      fun x ↦ ∑ i : Fin 2 × Fin N, ∑ j : Fin 2 × Fin N,
        (a i * a j) * (kseMode L (i.2.1 + 1) i.1 x * kseMode L (j.2.1 + 1) j.1 x) := by
    ext x
    rw [kseGalerkinField_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ j : Fin 2 × Fin N,
          ∫ x in (0 : ℝ)..L,
            (a i * a j) * (kseMode L (i.2.1 + 1) i.1 x * kseMode L (j.2.1 + 1) j.1 x) =
            if i = j then (a i) ^ 2 else 0 := by
        intro j
        rw [intervalIntegral.integral_const_mul,
          kseMode_orthonormal hL (Nat.succ_ne_zero _)]
        have hiff : (i.2.1 + 1 = j.2.1 + 1 ∧ i.1 = j.1) ↔ i = j := by
          constructor
          · rintro ⟨h2, h1⟩
            exact Prod.ext h1 (Fin.ext (by omega))
          · rintro rfl
            exact ⟨rfl, rfl⟩
        simp only [hiff]
        split_ifs with h
        · subst h; ring
        · ring
      simp [hterm]
    · intro j _
      have hc1 := (contDiff_kseMode L (i.2.1 + 1) i.1).continuous
      have hc2 := (contDiff_kseMode L (j.2.1 + 1) j.1).continuous
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · intro i _
    have hc : Continuous (fun x ↦ ∑ j : Fin 2 × Fin N,
        (a i * a j) * (kseMode L (i.2.1 + 1) i.1 x * kseMode L (j.2.1 + 1) j.1 x)) :=
      continuous_finsetSum _ fun j _ ↦ by
        have hc1 := (contDiff_kseMode L (i.2.1 + 1) i.1).continuous
        have hc2 := (contDiff_kseMode L (j.2.1 + 1) j.1).continuous
        fun_prop
    exact hc.intervalIntegrable _ _

/-- Quadratic nonlinear vector field component of the `2N`-dimensional Fourier-Galerkin ODE. -/
noncomputable def kseGalerkinQuad (p : KSEParams) (N : ℕ) (a : Fin 2 × Fin N → ℝ)
    (i : Fin 2 × Fin N) : ℝ :=
  ∑ j : Fin 2 × Fin N, ∑ k : Fin 2 × Fin N,
    kseTripleCoeff p j.1 k.1 i.1 (j.2.1 + 1) (k.2.1 + 1) (i.2.1 + 1) * a j * a k

/-- Definitional unfolding of `kseGalerkinQuad`. -/
theorem kseGalerkinQuad_def (p : KSEParams) (N : ℕ) (a : Fin 2 × Fin N → ℝ)
    (i : Fin 2 × Fin N) :
    kseGalerkinQuad p N a i =
      ∑ j : Fin 2 × Fin N, ∑ k : Fin 2 × Fin N,
        kseTripleCoeff p j.1 k.1 i.1 (j.2.1 + 1) (k.2.1 + 1) (i.2.1 + 1) * a j * a k := rfl

/-- Full right-hand side of the `2N`-dimensional Fourier-Galerkin ODE system for the 1D KSE. -/
noncomputable def kseGalerkinRHS (p : KSEParams) (N : ℕ) (a : Fin 2 × Fin N → ℝ)
    (i : Fin 2 × Fin N) : ℝ :=
  kseEigenvalue p (i.2.1 + 1) * a i + kseGalerkinQuad p N a i

/-- Definitional unfolding of `kseGalerkinRHS`. -/
theorem kseGalerkinRHS_def (p : KSEParams) (N : ℕ) (a : Fin 2 × Fin N → ℝ)
    (i : Fin 2 × Fin N) :
    kseGalerkinRHS p N a i = kseEigenvalue p (i.2.1 + 1) * a i + kseGalerkinQuad p N a i := rfl

/-- Replacing raw `kseTripleCoeff` by symmetrized `kseTripleCoeffSym` leaves `kseGalerkinQuad`
identically unchanged. -/
theorem kseGalerkinQuad_eq_sym (p : KSEParams) (N : ℕ) (a : Fin 2 × Fin N → ℝ)
    (i : Fin 2 × Fin N) :
    kseGalerkinQuad p N a i =
      ∑ j : Fin 2 × Fin N, ∑ k : Fin 2 × Fin N,
        kseTripleCoeffSym p j.1 k.1 i.1 (j.2.1 + 1) (k.2.1 + 1) (i.2.1 + 1) * a j * a k := by
  have hswap : (∑ j : Fin 2 × Fin N, ∑ k : Fin 2 × Fin N,
      kseTripleCoeff p k.1 j.1 i.1 (k.2.1 + 1) (j.2.1 + 1) (i.2.1 + 1) * a j * a k) =
      kseGalerkinQuad p N a i := by
    rw [Finset.sum_comm, kseGalerkinQuad_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum : (∑ j : Fin 2 × Fin N, ∑ k : Fin 2 × Fin N,
      kseTripleCoeffSym p j.1 k.1 i.1 (j.2.1 + 1) (k.2.1 + 1) (i.2.1 + 1) * a j * a k) =
      (kseGalerkinQuad p N a i +
        ∑ j : Fin 2 × Fin N, ∑ k : Fin 2 × Fin N,
          kseTripleCoeff p k.1 j.1 i.1 (k.2.1 + 1) (j.2.1 + 1) (i.2.1 + 1) * a j * a k) / 2 := by
    rw [kseGalerkinQuad_def]
    simp only [kseTripleCoeffSym_eq]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, hswap]
  ring

/-- Replacing raw `kseTripleCoeff` by symmetrized `kseTripleCoeffSym` leaves `kseGalerkinRHS`
identically unchanged. -/
theorem kseGalerkinRHS_eq_sym (p : KSEParams) (N : ℕ) (a : Fin 2 × Fin N → ℝ)
    (i : Fin 2 × Fin N) :
    kseGalerkinRHS p N a i =
      kseEigenvalue p (i.2.1 + 1) * a i +
        ∑ j : Fin 2 × Fin N, ∑ k : Fin 2 × Fin N,
          kseTripleCoeffSym p j.1 k.1 i.1 (j.2.1 + 1) (k.2.1 + 1) (i.2.1 + 1) * a j * a k := by
  rw [kseGalerkinRHS_def, kseGalerkinQuad_eq_sym]

/-- Discrete kinetic energy conservation for the Fourier-Galerkin nonlinearity:
`∑_i a_i · Q_i(a) = 0`. -/
theorem kseGalerkinQuad_energy_conserved (p : KSEParams) (N : ℕ) (a : Fin 2 × Fin N → ℝ) :
    ∑ i : Fin 2 × Fin N, a i * kseGalerkinQuad p N a i = 0 := by
  let u : ℝ → ℝ := kseGalerkinField p.L N a
  have hu_cd : ContDiff ℝ 1 u := by
    refine ContDiff.sum fun i _ ↦ ?_
    exact contDiff_const.mul ((contDiff_kseMode p.L (i.2.1 + 1) i.1).of_le le_top)
  have hu_per : Function.Periodic u p.L := by
    intro x
    simp only [u, kseGalerkinField_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [kseMode_periodic p.hL.ne' (i.2.1 + 1) i.1 x]
  have h0 : ∫ x in (0 : ℝ)..p.L, kseQuadB p.γ u u x * u x = 0 :=
    kseQuadB_energy_conserved p hu_cd hu_per
  have hdu : ∀ x, deriv u x =
      ∑ k : Fin 2 × Fin N, a k * deriv (kseMode p.L (k.2.1 + 1) k.1) x := by
    intro x
    have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin 2 × Fin N)),
        DifferentiableAt ℝ (fun y ↦ a k * kseMode p.L (k.2.1 + 1) k.1 y) x := fun k _ ↦
      ((contDiff_kseMode p.L (k.2.1 + 1) k.1).differentiable (by simp) x).const_mul (a k)
    change deriv (fun y ↦ ∑ k : Fin 2 × Fin N, a k * kseMode p.L (k.2.1 + 1) k.1 y) x = _
    rw [deriv_fun_sum hdiff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact deriv_const_mul (a k)
      ((contDiff_kseMode p.L (k.2.1 + 1) k.1).differentiable (by simp) x)
  have hexpand : (fun x ↦ kseQuadB p.γ u u x * u x) =
      fun x ↦ ∑ i : Fin 2 × Fin N, ∑ j : Fin 2 × Fin N, ∑ k : Fin 2 × Fin N,
        (a i * a j * a k) *
          (kseQuadB p.γ (kseMode p.L (j.2.1 + 1) j.1) (kseMode p.L (k.2.1 + 1) k.1) x *
            kseMode p.L (i.2.1 + 1) i.1 x) := by
    ext x
    simp only [kseQuadB_def, hdu x, u, kseGalerkinField_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have hsplit : ∀ k : Fin 2 × Fin N,
        (-p.γ * ∑ j : Fin 2 × Fin N, a j * kseMode p.L (j.2.1 + 1) j.1 x) *
            (a k * deriv (kseMode p.L (k.2.1 + 1) k.1) x) *
            (a i * kseMode p.L (i.2.1 + 1) i.1 x) =
          ∑ j : Fin 2 × Fin N,
            (a i * a j * a k) *
              (-p.γ * kseMode p.L (j.2.1 + 1) j.1 x * deriv (kseMode p.L (k.2.1 + 1) k.1) x *
                kseMode p.L (i.2.1 + 1) i.1 x) := fun k ↦ by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ ↦ hsplit k]
    exact Finset.sum_comm
  have hint_term : ∀ (i j k : Fin 2 × Fin N),
      Continuous (fun x ↦ (a i * a j * a k) *
        (kseQuadB p.γ (kseMode p.L (j.2.1 + 1) j.1) (kseMode p.L (k.2.1 + 1) k.1) x *
          kseMode p.L (i.2.1 + 1) i.1 x)) := by
    intro i j k
    have hc1 := (contDiff_kseMode p.L (j.2.1 + 1) j.1).continuous
    have hc2 : Continuous (deriv (kseMode p.L (k.2.1 + 1) k.1)) :=
      ((contDiff_kseMode p.L (k.2.1 + 1) k.1).of_le le_top |>.iterate_deriv' 1 1).continuous
    have hc3 := (contDiff_kseMode p.L (i.2.1 + 1) i.1).continuous
    simp only [kseQuadB_def]
    fun_prop
  rw [hexpand, intervalIntegral.integral_finsetSum] at h0
  · rw [← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [kseGalerkinQuad_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum
        (fun k _ ↦ (hint_term i j k).intervalIntegrable _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, kseTripleCoeff_def]
      ring
    · intro j _
      exact (continuous_finsetSum _ fun k _ ↦ hint_term i j k).intervalIntegrable _ _
  · intro i _
    exact (continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun k _ ↦ hint_term i j k).intervalIntegrable _ _

/-- Canonical index type for the library of all linear monomials `a_j` and unordered quadratic
monomials `a_j a_k` (`j ≤ k`) in `d` variables. -/
abbrev QuadLibIdx (d : ℕ) : Type :=
  Fin d ⊕ {jk : Fin d × Fin d // jk.1 ≤ jk.2}

private lemma card_upper_tri_le (d : ℕ) :
    (Finset.univ.filter fun jk : Fin d × Fin d ↦ jk.1 ≤ jk.2).card = d * (d + 1) / 2 := by
  let S := Finset.univ.filter fun jk : Fin d × Fin d ↦ jk.1 ≤ jk.2
  let T := Finset.univ.filter fun jk : Fin d × Fin d ↦ jk.2 ≤ jk.1
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun jk _ ↦ jk.swap) ?_ ?_ ?_
    · intro jk hjk
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hjk ⊢
      exact hjk
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro jk hjk
      refine ⟨jk.swap, ?_, by simp⟩
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hjk ⊢
      exact hjk
  have hunion : S ∪ T = Finset.univ := by
    ext jk
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total jk.1 jk.2
  have hinter : S ∩ T = Finset.univ.filter fun jk : Fin d × Fin d ↦ jk.1 = jk.2 := by
    ext jk
    simp only [S, T, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  have hdiag : (Finset.univ.filter fun jk : Fin d × Fin d ↦ jk.1 = jk.2).card = d := by
    conv_rhs => rw [← Fintype.card_fin d]
    refine Finset.card_bij (fun jk _ ↦ jk.1) ?_ ?_ ?_
    · intro jk _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext h (ha.symm.trans (h.trans hb))
    · intro i _
      exact ⟨(i, i), by simp, rfl⟩
  have hci := Finset.card_union_add_card_inter S T
  rw [hunion, hinter, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hci
  have h2 : 2 * S.card = d * (d + 1) := by
    calc 2 * S.card = S.card + T.card := by rw [hST]; ring
      _ = d * d + d := by linarith
      _ = d * (d + 1) := by ring
  rw [← h2, Nat.mul_div_right _ (by norm_num)]

/-- The linear-plus-quadratic feature library in `d` variables has `d + d(d+1)/2` functions. -/
theorem card_quadLibIdx (d : ℕ) :
    Fintype.card (QuadLibIdx d) = d + d * (d + 1) / 2 := by
  unfold QuadLibIdx
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype, card_upper_tri_le]

/-- For the 20-dimensional Galerkin system, the feature library has exactly 230 monomials
(20 linear and 210 quadratic), yielding `20 × 230 = 4600` equation-feature pairs. -/
theorem card_quadLibIdx_20 : Fintype.card (QuadLibIdx 20) = 230 := by
  rw [card_quadLibIdx]

/-- Evaluation of the `idx`-th monomial in the linear-plus-quadratic library under the ordering
`(a_1^0, ..., a_N^0, a_1^1, ..., a_N^1)`. -/
def kseGalerkinLibMonomial (N : ℕ) (a : Fin 2 × Fin N → ℝ)
    (idx : QuadLibIdx (2 * N)) : ℝ :=
  match idx with
  | Sum.inl j => a (finProdFinEquiv.symm j)
  | Sum.inr ⟨(j, k), _⟩ => a (finProdFinEquiv.symm j) * a (finProdFinEquiv.symm k)

/-- Definitional unfolding of `kseGalerkinLibMonomial`. -/
theorem kseGalerkinLibMonomial_def (N : ℕ) (a : Fin 2 × Fin N → ℝ)
    (idx : QuadLibIdx (2 * N)) :
    kseGalerkinLibMonomial N a idx =
      match idx with
      | Sum.inl j => a (finProdFinEquiv.symm j)
      | Sum.inr ⟨(j, k), _⟩ => a (finProdFinEquiv.symm j) * a (finProdFinEquiv.symm k) := rfl

/-- Exact coefficient of the `idx`-th library monomial in the `i`-th equation of the
`2N`-dimensional Fourier-Galerkin system. -/
noncomputable def kseGalerkinLibCoeff (p : KSEParams) (N : ℕ) (i : Fin 2 × Fin N)
    (idx : QuadLibIdx (2 * N)) : ℝ :=
  match idx with
  | Sum.inl j =>
    if finProdFinEquiv.symm j = i then kseEigenvalue p (i.2.1 + 1) else 0
  | Sum.inr ⟨(j, k), _⟩ =>
    let u := finProdFinEquiv.symm j
    let v := finProdFinEquiv.symm k
    if j = k then
      kseTripleCoeffSym p u.1 v.1 i.1 (u.2.1 + 1) (v.2.1 + 1) (i.2.1 + 1)
    else
      2 * kseTripleCoeffSym p u.1 v.1 i.1 (u.2.1 + 1) (v.2.1 + 1) (i.2.1 + 1)

/-- Definitional unfolding of `kseGalerkinLibCoeff`. -/
theorem kseGalerkinLibCoeff_def (p : KSEParams) (N : ℕ) (i : Fin 2 × Fin N)
    (idx : QuadLibIdx (2 * N)) :
    kseGalerkinLibCoeff p N i idx =
      match idx with
      | Sum.inl j =>
        if finProdFinEquiv.symm j = i then kseEigenvalue p (i.2.1 + 1) else 0
      | Sum.inr ⟨(j, k), _⟩ =>
        let u := finProdFinEquiv.symm j
        let v := finProdFinEquiv.symm k
        if j = k then
          kseTripleCoeffSym p u.1 v.1 i.1 (u.2.1 + 1) (v.2.1 + 1) (i.2.1 + 1)
        else
          2 * kseTripleCoeffSym p u.1 v.1 i.1 (u.2.1 + 1) (v.2.1 + 1) (i.2.1 + 1) := rfl

/-- The `2N`-dimensional Fourier-Galerkin ODE right-hand side equals the exact linear
combination of the `QuadLibIdx (2 * N)` monomials with coefficients `kseGalerkinLibCoeff`. -/
theorem kseGalerkinRHS_eq_sum_libCoeff (p : KSEParams) (N : ℕ) (a : Fin 2 × Fin N → ℝ)
    (i : Fin 2 × Fin N) :
    kseGalerkinRHS p N a i =
      ∑ idx : QuadLibIdx (2 * N),
        kseGalerkinLibCoeff p N i idx * kseGalerkinLibMonomial N a idx := by
  rw [kseGalerkinRHS_eq_sym, Fintype.sum_sum_type]
  congr 1
  · -- Linear part
    have hlin : (∑ j : Fin (2 * N),
        kseGalerkinLibCoeff p N i (Sum.inl j) * kseGalerkinLibMonomial N a (Sum.inl j)) =
        ∑ u : Fin 2 × Fin N,
          (if u = i then kseEigenvalue p (i.2.1 + 1) else 0) * a u := by
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun j ↦ ?_
      simp [kseGalerkinLibCoeff_def, kseGalerkinLibMonomial_def]
    rw [hlin]
    simp
  · -- Quadratic part
    let f : Fin (2 * N) × Fin (2 * N) → ℝ := fun jk ↦
      let u := finProdFinEquiv.symm jk.1
      let v := finProdFinEquiv.symm jk.2
      kseTripleCoeffSym p u.1 v.1 i.1 (u.2.1 + 1) (v.2.1 + 1) (i.2.1 + 1) * a u * a v
    have hfsym : ∀ j k, f (j, k) = f (k, j) := by
      intro j k
      simp only [f]
      rw [kseTripleCoeffSym_comm]
      ring
    have hdouble : (∑ u : Fin 2 × Fin N, ∑ v : Fin 2 × Fin N,
        kseTripleCoeffSym p u.1 v.1 i.1 (u.2.1 + 1) (v.2.1 + 1) (i.2.1 + 1) * a u * a v) =
        ∑ jk : Fin (2 * N) × Fin (2 * N), f jk := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Equiv.prodCongr finProdFinEquiv finProdFinEquiv) _ _ fun uv ↦ ?_
      dsimp only [f]
      rw [Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hdouble]
    have hsub : (∑ x : {jk : Fin (2 * N) × Fin (2 * N) // jk.1 ≤ jk.2},
        kseGalerkinLibCoeff p N i (Sum.inr x) * kseGalerkinLibMonomial N a (Sum.inr x)) =
        ∑ jk ∈ Finset.univ.filter (fun jk : Fin (2 * N) × Fin (2 * N) ↦ jk.1 ≤ jk.2),
          if jk.1 = jk.2 then f jk else 2 * f jk := by
      have h1 : (∑ x : {jk : Fin (2 * N) × Fin (2 * N) // jk.1 ≤ jk.2},
          kseGalerkinLibCoeff p N i (Sum.inr x) * kseGalerkinLibMonomial N a (Sum.inr x)) =
          ∑ x : {jk : Fin (2 * N) × Fin (2 * N) // jk.1 ≤ jk.2},
            (fun jk ↦ if jk.1 = jk.2 then f jk else 2 * f jk) x.1 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases x with ⟨⟨j, k⟩, hjk⟩
        dsimp only [kseGalerkinLibCoeff, kseGalerkinLibMonomial, f]
        split_ifs <;> ring
      exact h1.trans (Finset.sum_subtype
        (Finset.univ.filter fun jk : Fin (2 * N) × Fin (2 * N) ↦ jk.1 ≤ jk.2)
        (fun _ ↦ by simp)
        (fun jk ↦ if jk.1 = jk.2 then f jk else 2 * f jk)).symm
    rw [hsub]
    let L := Finset.univ.filter fun jk : Fin (2 * N) × Fin (2 * N) ↦ jk.1 < jk.2
    let D := Finset.univ.filter fun jk : Fin (2 * N) × Fin (2 * N) ↦ jk.1 = jk.2
    let U := Finset.univ.filter fun jk : Fin (2 * N) × Fin (2 * N) ↦ jk.2 < jk.1
    have hdisj_LD : Disjoint L D := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h1) h2
    have hdisj_LU : Disjoint L U := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hdisj_DU : Disjoint D U := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_gt h2) h1
    have hle_eq : Finset.univ.filter (fun jk : Fin (2 * N) × Fin (2 * N) ↦ jk.1 ≤ jk.2) =
        L ∪ D := by
      ext jk
      simp only [L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_iff_lt_or_eq
    have huniv_eq : (Finset.univ : Finset (Fin (2 * N) × Fin (2 * N))) = (L ∪ D) ∪ U := by
      ext jk
      simp only [L, D, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      rcases lt_trichotomy jk.1 jk.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hLU : ∑ jk ∈ U, f jk = ∑ jk ∈ L, f jk := by
      refine Finset.sum_bij (fun jk _ ↦ jk.swap) ?_ ?_ ?_ ?_
      · intro jk hjk
        simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hjk ⊢
        exact hjk
      · intro x _ y _ h; exact Prod.swap_injective h
      · intro jk hjk
        refine ⟨jk.swap, ?_, by simp⟩
        simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hjk ⊢
        exact hjk
      · intro jk _; exact hfsym jk.1 jk.2
    rw [hle_eq, Finset.sum_union hdisj_LD]
    have hLsum : ∑ jk ∈ L, (if jk.1 = jk.2 then f jk else 2 * f jk) = 2 * ∑ jk ∈ L, f jk := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jk hjk ↦ ?_
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hjk
      simp [ne_of_lt hjk]
    have hDsum : ∑ jk ∈ D, (if jk.1 = jk.2 then f jk else 2 * f jk) = ∑ jk ∈ D, f jk := by
      refine Finset.sum_congr rfl fun jk hjk ↦ ?_
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hjk
      simp [hjk]
    rw [hLsum, hDsum]
    conv_lhs => rw [huniv_eq]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_LU, hdisj_DU⟩),
      Finset.sum_union hdisj_LD, hLU]
    ring

private lemma card_sum_lt_fin (N : ℕ) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 + 1 < N).card =
      N * (N - 1) / 2 := by
  let A := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 + 1 < N
  let B := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun p hp ↦ (p.1, ⟨p.1.1 + p.2.1 + 1,
        (Finset.mem_filter.mp hp).2⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    · intro a ha b hb h
      have h1 : a.1 = b.1 := (Prod.ext_iff.mp h).1
      have h2 : a.1.1 + a.2.1 + 1 = b.1.1 + b.2.1 + 1 :=
        congr_arg Fin.val (Prod.ext_iff.mp h).2
      have ha1 : a.1.1 = b.1.1 := congr_arg Fin.val h1
      exact Prod.ext h1 (Fin.ext (by omega))
    · intro q hq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq
      refine ⟨(q.1, ⟨q.2.1 - q.1.1 - 1, by omega⟩), ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  rw [hAB]
  let C := Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1
  let D := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2
  have hBC : B.card = C.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _ b _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have hD : D.card = N := by
    conv_rhs => rw [← Fintype.card_fin N]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext h (ha.symm.trans (h.trans hb))
    · intro i _; exact ⟨(i, i), by simp [D], rfl⟩
  have hdisj1 : Disjoint B C := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj2 : Disjoint (B ∪ C) D :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h1) h2,
       Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_gt h1) h2⟩
  have huniv : (B ∪ C) ∪ D = Finset.univ := by
    ext p
    simp only [B, C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hcard : B.card + C.card + D.card = N * N := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, huniv,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have h2 : 2 * B.card = N * (N - 1) := by
    have hmul : N * N - N = N * (N - 1) := by
      cases N with
      | zero => simp
      | succ M => rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [← h2, Nat.mul_div_right _ (by norm_num)]

private lemma card_sum_lt_le_fin (N : ℕ) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≤ p.2 ∧ p.1.1 + p.2.1 + 1 < N).card =
      N * N / 4 := by
  let L := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≤ p.2 ∧ p.1.1 + p.2.1 + 1 < N
  let U := Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 ≤ p.1 ∧ p.1.1 + p.2.1 + 1 < N
  let A := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 + 1 < N
  let D := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2 ∧ p.1.1 + p.2.1 + 1 < N
  have hLU : L.card = U.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨hp.1, by omega⟩
    · intro a _ b _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨hp.1, by omega⟩
  have hunion : L ∪ U = A := by
    ext p
    simp only [L, U, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      rcases le_total p.1 p.2 with hle | hle
      · exact Or.inl ⟨hle, h⟩
      · exact Or.inr ⟨hle, h⟩
  have hinter : L ∩ U = D := by
    ext p
    simp only [L, U, D, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, hs⟩, ⟨h2, _⟩⟩ ↦ ⟨le_antisymm h1 h2, hs⟩,
      fun ⟨heq, hs⟩ ↦ ⟨⟨heq.le, hs⟩, ⟨heq.ge, hs⟩⟩⟩
  have hD : D.card = N / 2 := by
    conv_rhs => rw [← Fintype.card_fin (N / 2)]
    refine Finset.card_bij (fun p hp ↦ ⟨p.1.1, by
        have h := (Finset.mem_filter.mp hp).2
        have heq : p.1.1 = p.2.1 := congr_arg Fin.val h.1
        omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h1 : a.1 = b.1 := Fin.ext (congr_arg (Fin.val : Fin (N / 2) → ℕ) h)
      exact Prod.ext h1 (ha.1.symm.trans (h1.trans hb.1))
    · intro i _
      refine ⟨(⟨i.1, by omega⟩, ⟨i.1, by omega⟩), ?_, Fin.ext rfl⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hci := Finset.card_union_add_card_inter L U
  rw [hunion, hinter, card_sum_lt_fin, hD] at hci
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k) * (2 * k - 1) / 2 = k * (2 * k - 1) := by
      rw [Nat.mul_assoc, Nat.mul_div_right _ (by norm_num)]
    have h2 : (2 * k) / 2 = k := by omega
    have h3 : (2 * k) * (2 * k) / 4 = k * k := by
      have : (2 * k) * (2 * k) = 4 * (k * k) := by ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    have h4 : k * (2 * k - 1) + k = 2 * (k * k) := by
      cases k with
      | zero => simp
      | succ m =>
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [this]; ring
    rw [h1, h2, ← hLU, h4] at hci
    change L.card = _
    rw [h3]
    omega
  · have h1 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this, show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
        Nat.mul_div_right _ (by norm_num)]
    have h2 : (2 * k + 1) / 2 = k := by omega
    have h3 : (2 * k + 1) * (2 * k + 1) / 4 = k * k + k := by
      rw [show (2 * k + 1) * (2 * k + 1) = 1 + 4 * (k * k + k) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
      omega
    have h4 : (2 * k + 1) * k + k = 2 * (k * k + k) := by ring
    rw [h1, h2, ← hLU, h4] at hci
    change L.card = _
    rw [h3]
    omega

private lemma finProdFinEquiv_le_iff {N : ℕ} (u v : Fin 2 × Fin N) :
    finProdFinEquiv u ≤ finProdFinEquiv v ↔ u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 ≤ v.2) := by
  have hv : ∀ w : Fin 2 × Fin N, (finProdFinEquiv w : ℕ) = N * w.1 + w.2 := fun w ↦ by
    dsimp [finProdFinEquiv]; simp [Nat.add_comm]
  rw [Fin.le_def, hv u, hv v]
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  dsimp only
  have hu2 := u2.2; have hv2 := v2.2
  fin_cases u1 <;> fin_cases v1 <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] <;>
    simp <;> omega

private lemma card_support_kseGalerkinLibCoeff_lin (p : KSEParams) (N : ℕ)
    (heig : ∀ k : Fin N, kseEigenvalue p (k.1 + 1) ≠ 0) :
    (Finset.univ.filter fun x : (Fin 2 × Fin N) × Fin (2 * N) ↦
      kseGalerkinLibCoeff p N x.1 (Sum.inl x.2) ≠ 0).card = 2 * N := by
  classical
  have hcard : Fintype.card (Fin 2 × Fin N) = 2 * N := by simp
  conv_rhs => rw [← hcard]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb h
    have ha_m : kseGalerkinLibCoeff p N a.1 (Sum.inl a.2) ≠ 0 := (Finset.mem_filter.mp ha).2
    have hb_m : kseGalerkinLibCoeff p N b.1 (Sum.inl b.2) ≠ 0 := (Finset.mem_filter.mp hb).2
    dsimp only [kseGalerkinLibCoeff] at ha_m hb_m
    have ha' : finProdFinEquiv.symm a.2 = a.1 := by
      by_contra hne
      rw [ite_eq_right hne] at ha_m
      exact ha_m rfl
    have hb' : finProdFinEquiv.symm b.2 = b.1 := by
      by_contra hne
      rw [ite_eq_right hne] at hb_m
      exact hb_m rfl
    have h2 : a.2 = b.2 := finProdFinEquiv.symm.injective (ha'.trans (h.trans hb'.symm))
    exact Prod.ext h h2
  · intro i _
    refine ⟨(i, finProdFinEquiv i), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [kseGalerkinLibCoeff]
    rw [Equiv.symm_apply_apply, ite_eq_left rfl]
    exact heig i.2

/-- Shared cardinality of `{t ∈ (Fin N)³ | u t + 1 = (v t + 1) + (w t + 1)}` under any coordinate
permutation `e : Fin N × Fin N × Fin N ≃ Fin N × Fin N × Fin N` sending `t ↦ (u t, (v t, w t))`. -/
private lemma card_resonant_triple_equiv {N : ℕ}
    (e : (Fin N × Fin N × Fin N) ≃ (Fin N × Fin N × Fin N)) :
    (Finset.univ.filter fun t : Fin N × Fin N × Fin N ↦
        (e t).1.1 + 1 = (e t).2.1.1 + 1 + ((e t).2.2.1 + 1)).card =
      N * (N - 1) / 2 := by
  rw [← card_sum_lt_fin N]
  refine Finset.card_bij (fun t _ ↦ ((e t).2.1, (e t).2.2)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have hlt : (e t).1.1 < N := (e t).1.2
    omega
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have h21 : (e a).2.1 = (e b).2.1 := (Prod.ext_iff.mp h).1
    have h22 : (e a).2.2 = (e b).2.2 := (Prod.ext_iff.mp h).2
    have h1 : (e a).1 = (e b).1 := Fin.ext (by
      have ha1 := congr_arg Fin.val h21
      have ha2 := congr_arg Fin.val h22
      omega)
    exact e.injective (Prod.ext h1 (Prod.ext h21 h22))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨e.symm (⟨q.1.1 + q.2.1 + 1, hq⟩, q), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      omega
    · simp only [Equiv.apply_symm_apply]

private lemma card_kseQuad_010 (p : KSEParams) (N : ℕ) :
    (Finset.univ.filter fun t : (Fin 2 × Fin N) × (Fin 2 × Fin N) × (Fin 2 × Fin N) ↦
        (finProdFinEquiv t.2.1 ≤ finProdFinEquiv t.2.2 ∧
          kseTripleCoeffSym p t.2.1.1 t.2.2.1 t.1.1
            (t.2.1.2.1 + 1) (t.2.2.2.1 + 1) (t.1.2.1 + 1) ≠ 0) ∧
        t.2.1.1 = 0 ∧ t.2.2.1 = 1 ∧ t.1.1 = 0).card =
      3 * (N * (N - 1) / 2) := by
  classical
  have hc_ne : p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)) ≠ 0 := (kse_scale_pos p).ne'
  let T1 := Finset.univ.filter fun t : Fin N × Fin N × Fin N ↦
    t.1.1 + 1 = t.2.1.1 + 1 + (t.2.2.1 + 1)
  let T2 := Finset.univ.filter fun t : Fin N × Fin N × Fin N ↦
    t.2.1.1 + 1 = t.2.2.1 + 1 + (t.1.1 + 1)
  let T3 := Finset.univ.filter fun t : Fin N × Fin N × Fin N ↦
    t.2.2.1 + 1 = t.2.1.1 + 1 + (t.1.1 + 1)
  have hbij :
      (Finset.univ.filter fun t : (Fin 2 × Fin N) × (Fin 2 × Fin N) × (Fin 2 × Fin N) ↦
          (finProdFinEquiv t.2.1 ≤ finProdFinEquiv t.2.2 ∧
            kseTripleCoeffSym p t.2.1.1 t.2.2.1 t.1.1
              (t.2.1.2.1 + 1) (t.2.2.2.1 + 1) (t.1.2.1 + 1) ≠ 0) ∧
          t.2.1.1 = 0 ∧ t.2.2.1 = 1 ∧ t.1.1 = 0).card =
        ((T1 ∪ T2) ∪ T3).card := by
    refine Finset.card_bij (fun t _ ↦ (t.1.2, (t.2.1.2, t.2.2.2))) ?_ ?_ ?_
    · intro ⟨⟨ℓ, n⟩, ⟨⟨ℓ₁, m⟩, ⟨ℓ₂, k⟩⟩⟩ ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨⟨_, hne⟩, rfl, rfl, rfl⟩
      rw [kseTripleCoeffSym_010 p (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
        (Nat.succ_ne_zero _)] at hne
      simp only [T1, T2, T3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hno
      push Not at hno
      simp [hno.1.1, hno.1.2, hno.2] at hne
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h1 : a.1 = b.1 := Prod.ext (ha.2.2.2.trans hb.2.2.2.symm) (Prod.ext_iff.mp h).1
      have h2' := (Prod.ext_iff.mp h).2
      have h21 : a.2.1 = b.2.1 :=
        Prod.ext (ha.2.1.trans hb.2.1.symm) (Prod.ext_iff.mp h2').1
      have h22 : a.2.2 = b.2.2 :=
        Prod.ext (ha.2.2.1.trans hb.2.2.1.symm) (Prod.ext_iff.mp h2').2
      exact Prod.ext h1 (Prod.ext h21 h22)
    · intro ⟨n, m, k⟩ ht
      simp only [T1, T2, T3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨((0, n), ((0, m), (1, k))), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      refine ⟨(finProdFinEquiv_le_iff (0, m) (1, k)).mpr
        (Or.inl (by decide : (0 : Fin 2) < 1)), ?_⟩
      rw [kseTripleCoeffSym_010 p (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
        (Nat.succ_ne_zero _)]
      rcases ht with (h | h) | h
      · rw [ite_eq_left h]
        have hpos : (0 : ℝ) < ((n.1 + 1 : ℕ) : ℝ) := by positivity
        exact mul_ne_zero (neg_ne_zero.mpr hpos.ne') hc_ne
      · have hnot : ¬ (n.1 + 1 = m.1 + 1 + (k.1 + 1)) := by omega
        rw [ite_eq_right hnot, ite_eq_left (Or.inl h)]
        have hsub : (((m.1 + 1 : ℕ) : ℝ) - ((k.1 + 1 : ℕ) : ℝ)) ≠ 0 := by
          intro heq
          have : m.1 + 1 = k.1 + 1 := by exact_mod_cast sub_eq_zero.mp heq
          omega
        exact mul_ne_zero hsub hc_ne
      · have hnot : ¬ (n.1 + 1 = m.1 + 1 + (k.1 + 1)) := by omega
        rw [ite_eq_right hnot, ite_eq_left (Or.inr h)]
        have hsub : (((m.1 + 1 : ℕ) : ℝ) - ((k.1 + 1 : ℕ) : ℝ)) ≠ 0 := by
          intro heq
          have : m.1 + 1 = k.1 + 1 := by exact_mod_cast sub_eq_zero.mp heq
          omega
        exact mul_ne_zero hsub hc_ne
  have hT12 : Disjoint T1 T2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hT123 : Disjoint (T1 ∪ T2) T3 :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
       Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
  have hT1_card : T1.card = N * (N - 1) / 2 :=
    card_resonant_triple_equiv (Equiv.refl _)
  have hT2_card : T2.card = N * (N - 1) / 2 :=
    card_resonant_triple_equiv
      { toFun := fun t ↦ (t.2.1, (t.2.2, t.1))
        invFun := fun t ↦ (t.2.2, (t.1, t.2.1))
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hT3_card : T3.card = N * (N - 1) / 2 :=
    card_resonant_triple_equiv
      { toFun := fun t ↦ (t.2.2, (t.2.1, t.1))
        invFun := fun t ↦ (t.2.2, (t.2.1, t.1))
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [hbij, Finset.card_union_of_disjoint hT123, Finset.card_union_of_disjoint hT12,
    hT1_card, hT2_card, hT3_card]
  omega

private lemma card_kseQuad_diag (p : KSEParams) (N : ℕ) (ℓ : Fin 2) :
    (Finset.univ.filter fun t : (Fin 2 × Fin N) × (Fin 2 × Fin N) × (Fin 2 × Fin N) ↦
        (finProdFinEquiv t.2.1 ≤ finProdFinEquiv t.2.2 ∧
          kseTripleCoeffSym p t.2.1.1 t.2.2.1 t.1.1
            (t.2.1.2.1 + 1) (t.2.2.2.1 + 1) (t.1.2.1 + 1) ≠ 0) ∧
        t.2.1.1 = ℓ ∧ t.2.2.1 = ℓ ∧ t.1.1 = 1).card =
      N * N / 4 + N * (N - 1) / 2 := by
  classical
  have hc_ne : p.γ * Real.pi / (Real.sqrt 2 * p.L ^ ((3 : ℝ) / 2)) ≠ 0 := (kse_scale_pos p).ne'
  let S1 := Finset.univ.filter fun t : Fin N × Fin N × Fin N ↦
    t.2.1 ≤ t.2.2 ∧ t.1.1 + 1 = t.2.1.1 + 1 + (t.2.2.1 + 1)
  let S2 := Finset.univ.filter fun t : Fin N × Fin N × Fin N ↦
    t.2.2.1 + 1 = t.2.1.1 + 1 + (t.1.1 + 1)
  have hbij :
      (Finset.univ.filter fun t : (Fin 2 × Fin N) × (Fin 2 × Fin N) × (Fin 2 × Fin N) ↦
          (finProdFinEquiv t.2.1 ≤ finProdFinEquiv t.2.2 ∧
            kseTripleCoeffSym p t.2.1.1 t.2.2.1 t.1.1
              (t.2.1.2.1 + 1) (t.2.2.2.1 + 1) (t.1.2.1 + 1) ≠ 0) ∧
          t.2.1.1 = ℓ ∧ t.2.2.1 = ℓ ∧ t.1.1 = 1).card =
        (S1 ∪ S2).card := by
    refine Finset.card_bij (fun t _ ↦ (t.1.2, (t.2.1.2, t.2.2.2))) ?_ ?_ ?_
    · intro ⟨⟨ℓ', n⟩, ⟨⟨ℓ₁, m⟩, ⟨ℓ₂, k⟩⟩⟩ ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨⟨hle, hne⟩, rfl, hℓ₂, hℓ'⟩
      have hmk : m ≤ k := by
        rcases (finProdFinEquiv_le_iff (ℓ₁, m) (ℓ₂, k)).mp (by simpa [hℓ₂] using hle) with
          hlt | ⟨_, hle'⟩
        · simp [hℓ₂] at hlt
        · exact hle'
      rw [hℓ₂, hℓ', kseTripleCoeffSym_diag p ℓ₁ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
        (Nat.succ_ne_zero _)] at hne
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hno
      push Not at hno
      have hnot1 : ¬ (n.1 + 1 = m.1 + 1 + (k.1 + 1)) := fun h ↦ hno.1 hmk h
      have hnot2 : ¬ (m.1 + 1 = k.1 + 1 + (n.1 + 1)) := by
        have : m.1 ≤ k.1 := hmk
        omega
      simp [hnot1, hnot2, hno.2] at hne
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h1 : a.1 = b.1 := Prod.ext (ha.2.2.2.trans hb.2.2.2.symm) (Prod.ext_iff.mp h).1
      have h2' := (Prod.ext_iff.mp h).2
      have h21 : a.2.1 = b.2.1 :=
        Prod.ext (ha.2.1.trans hb.2.1.symm) (Prod.ext_iff.mp h2').1
      have h22 : a.2.2 = b.2.2 :=
        Prod.ext (ha.2.2.1.trans hb.2.2.1.symm) (Prod.ext_iff.mp h2').2
      exact Prod.ext h1 (Prod.ext h21 h22)
    · intro ⟨n, m, k⟩ ht
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨((1, n), ((ℓ, m), (ℓ, k))), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      have hmk : m ≤ k := by
        rcases ht with ⟨h, _⟩ | h
        · exact h
        · exact Fin.le_def.mpr (by omega)
      refine ⟨(finProdFinEquiv_le_iff (ℓ, m) (ℓ, k)).mpr (Or.inr ⟨rfl, hmk⟩), ?_⟩
      rw [kseTripleCoeffSym_diag p ℓ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
        (Nat.succ_ne_zero _)]
      have hpos : (0 : ℝ) < ((n.1 + 1 : ℕ) : ℝ) := by positivity
      rcases ht with ⟨_, h⟩ | h
      · rw [ite_eq_left h]
        have hsign : ((-1 : ℝ) ^ (ℓ : ℕ)) ≠ 0 := by fin_cases ℓ <;> norm_num
        exact mul_ne_zero (mul_ne_zero hsign hpos.ne') hc_ne
      · have hnot : ¬ (n.1 + 1 = m.1 + 1 + (k.1 + 1)) := by omega
        rw [ite_eq_right hnot, ite_eq_left (Or.inr h)]
        exact mul_ne_zero hpos.ne' hc_ne
  have hS12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hS1_card : S1.card = N * N / 4 := by
    rw [← card_sum_lt_le_fin N]
    refine Finset.card_bij (fun t _ ↦ (t.2.1, t.2.2)) ?_ ?_ ?_
    · intro t ht
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.1, by omega⟩
    · intro a ha b hb h
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h21 : a.2.1 = b.2.1 := (Prod.ext_iff.mp h).1
      have h22 : a.2.2 = b.2.2 := (Prod.ext_iff.mp h).2
      have h1 : a.1 = b.1 := Fin.ext (by
        have ha1 := congr_arg Fin.val h21
        have ha2 := congr_arg Fin.val h22
        omega)
      exact Prod.ext h1 (Prod.ext h21 h22)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(⟨q.1.1 + q.2.1 + 1, hq.2⟩, q), by simp [S1, hq.1]; omega, rfl⟩
  have hS2_card : S2.card = N * (N - 1) / 2 :=
    card_resonant_triple_equiv
      { toFun := fun t ↦ (t.2.2, (t.2.1, t.1))
        invFun := fun t ↦ (t.2.2, (t.2.1, t.1))
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [hbij, Finset.card_union_of_disjoint hS12, hS1_card, hS2_card]

/-- Exact count of nonzero entries in the `2N`-dimensional Fourier-Galerkin coefficient array
over `QuadLibIdx (2 * N)`, provided every linear eigenvalue `β_1, ..., β_N` is nonzero:
`2N` linear terms plus `3N(N-1)/2 + 2⌊N²/4⌋ + N(N-1)` quadratic terms. -/
theorem card_support_kseGalerkinLibCoeff (p : KSEParams) (N : ℕ)
    (heig : ∀ k : Fin N, kseEigenvalue p (k.1 + 1) ≠ 0) :
    Nat.card {x : (Fin 2 × Fin N) × QuadLibIdx (2 * N) //
        kseGalerkinLibCoeff p N x.1 x.2 ≠ 0} =
      2 * N + 3 * N * (N - 1) / 2 + (2 * (N * N / 4) + N * (N - 1)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let Slin := Finset.univ.filter fun x : (Fin 2 × Fin N) × Fin (2 * N) ↦
    kseGalerkinLibCoeff p N x.1 (Sum.inl x.2) ≠ 0
  let Squad := Finset.univ.filter fun x : (Fin 2 × Fin N) ×
      {jk : Fin (2 * N) × Fin (2 * N) // jk.1 ≤ jk.2} ↦
    kseGalerkinLibCoeff p N x.1 (Sum.inr x.2) ≠ 0
  have hsplit : (Finset.univ.filter fun x : (Fin 2 × Fin N) × QuadLibIdx (2 * N) ↦
      kseGalerkinLibCoeff p N x.1 x.2 ≠ 0).card = Slin.card + Squad.card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
      ← Fintype.card_sum]
    exact Fintype.card_congr
      { toFun := fun ⟨⟨i, idx⟩, h⟩ ↦
          match idx, h with
          | Sum.inl j, h => Sum.inl ⟨⟨i, j⟩, h⟩
          | Sum.inr jk, h => Sum.inr ⟨⟨i, jk⟩, h⟩
        invFun := fun x ↦
          match x with
          | Sum.inl ⟨⟨i, j⟩, h⟩ => ⟨⟨i, Sum.inl j⟩, h⟩
          | Sum.inr ⟨⟨i, jk⟩, h⟩ => ⟨⟨i, Sum.inr jk⟩, h⟩
        left_inv := fun ⟨⟨i, idx⟩, h⟩ ↦ by cases idx <;> rfl
        right_inv := fun x ↦ by rcases x with ⟨⟨i, j⟩, h⟩ | ⟨⟨i, jk⟩, h⟩ <;> rfl }
  let Q := Finset.univ.filter fun t : (Fin 2 × Fin N) × (Fin 2 × Fin N) × (Fin 2 × Fin N) ↦
    finProdFinEquiv t.2.1 ≤ finProdFinEquiv t.2.2 ∧
      kseTripleCoeffSym p t.2.1.1 t.2.2.1 t.1.1
        (t.2.1.2.1 + 1) (t.2.2.2.1 + 1) (t.1.2.1 + 1) ≠ 0
  have hQ_eq : Squad.card = Q.card := by
    refine Finset.card_bij (fun x _ ↦ (x.1, (finProdFinEquiv.symm x.2.1.1,
        finProdFinEquiv.symm x.2.1.2))) ?_ ?_ ?_
    · intro x hx
      simp only [Squad, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ⟨x.2.2, ?_⟩
      dsimp only [kseGalerkinLibCoeff] at hx
      split_ifs at hx
      · exact hx
      · intro h0; apply hx; rw [h0, mul_zero]
    · intro a _ b _ h
      have h1 : a.1 = b.1 := (Prod.ext_iff.mp h).1
      have h2 := (Prod.ext_iff.mp h).2
      have h21 : a.2.1.1 = b.2.1.1 := finProdFinEquiv.symm.injective (Prod.ext_iff.mp h2).1
      have h22 : a.2.1.2 = b.2.1.2 := finProdFinEquiv.symm.injective (Prod.ext_iff.mp h2).2
      exact Prod.ext h1 (Subtype.ext (Prod.ext h21 h22))
    · intro t ht
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨(t.1, ⟨(finProdFinEquiv t.2.1, finProdFinEquiv t.2.2), ht.1⟩), ?_, by simp⟩
      simp only [Squad, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [kseGalerkinLibCoeff]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      split_ifs
      · exact ht.2
      · exact mul_ne_zero two_ne_zero ht.2
  let Q010 := Q.filter fun t ↦ t.2.1.1 = 0 ∧ t.2.2.1 = 1 ∧ t.1.1 = 0
  let Q001 := Q.filter fun t ↦ t.2.1.1 = 0 ∧ t.2.2.1 = 0 ∧ t.1.1 = 1
  let Q111 := Q.filter fun t ↦ t.2.1.1 = 1 ∧ t.2.2.1 = 1 ∧ t.1.1 = 1
  have hQ_part : Q = (Q010 ∪ Q001) ∪ Q111 := by
    ext ⟨⟨ℓ, n⟩, ⟨⟨ℓ₁, m⟩, ⟨ℓ₂, k⟩⟩⟩
    simp only [Q010, Q001, Q111, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      have hmem := h
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> fin_cases ℓ
      · exfalso; apply hmem.2
        change kseTripleCoeffSym p 0 0 0 (m.1 + 1) (k.1 + 1) (n.1 + 1) = 0
        rw [kseTripleCoeffSym_eq, kseTripleCoeff_000, kseTripleCoeff_000]; ring
      · exact Or.inl (Or.inr ⟨h, rfl, rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨h, rfl, rfl, rfl⟩)
      · exfalso; apply hmem.2
        change kseTripleCoeffSym p 0 1 1 (m.1 + 1) (k.1 + 1) (n.1 + 1) = 0
        rw [kseTripleCoeffSym_eq, kseTripleCoeff_011, kseTripleCoeff_101]; ring
      · exfalso; have hle := (finProdFinEquiv_le_iff (1, m) (0, k)).mp hmem.1; simp at hle
      · exfalso; have hle := (finProdFinEquiv_le_iff (1, m) (0, k)).mp hmem.1; simp at hle
      · exfalso; apply hmem.2
        change kseTripleCoeffSym p 1 1 0 (m.1 + 1) (k.1 + 1) (n.1 + 1) = 0
        rw [kseTripleCoeffSym_eq, kseTripleCoeff_110, kseTripleCoeff_110]; ring
      · exact Or.inr ⟨h, rfl, rfl, rfl⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint Q010 Q001 :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1.2.1] at h2
  have hd2 : Disjoint (Q010 ∪ Q001) Q111 :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1.1] at h2,
       Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1.1] at h2⟩
  have hQ010 : Q010.card = 3 * (N * (N - 1) / 2) := by
    simpa only [Q010, Q, Finset.filter_filter] using card_kseQuad_010 p N
  have hQ001 : Q001.card = N * N / 4 + N * (N - 1) / 2 := by
    simpa only [Q001, Q, Finset.filter_filter] using card_kseQuad_diag p N 0
  have hQ111 : Q111.card = N * N / 4 + N * (N - 1) / 2 := by
    simpa only [Q111, Q, Finset.filter_filter] using card_kseQuad_diag p N 1
  rw [hsplit, card_support_kseGalerkinLibCoeff_lin p N heig, hQ_eq, hQ_part,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hQ010, hQ001, hQ111]
  have heven : 2 ∣ N * (N - 1) := by
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]; ring
  rcases heven with ⟨m, hm⟩
  have hdiv1 : N * (N - 1) / 2 = m := by rw [hm, Nat.mul_div_right _ (by norm_num)]
  have hdiv3 : 3 * N * (N - 1) / 2 = 3 * m := by
    rw [show 3 * N * (N - 1) = 2 * (3 * m) by linarith, Nat.mul_div_right _ (by norm_num)]
  rw [hdiv1, hdiv3, hm]
  omega

/-- For the 20-dimensional (`N = 10`) Fourier-Galerkin system in the benchmark regime, the
true vector field has exactly `295` nonzero terms (`20` linear and `275` quadratic) out of
the `20 × 230 = 4600` possible library entries. -/
theorem card_support_kseGalerkinLibCoeff_paper :
    Nat.card {x : (Fin 2 × Fin 10) × QuadLibIdx (2 * 10) //
        kseGalerkinLibCoeff paperKSEParams 10 x.1 x.2 ≠ 0} = 295 := by
  rw [card_support_kseGalerkinLibCoeff paperKSEParams 10
    (fun k ↦ kseEigenvalue_paperKSEParams_ne_zero (by omega))]

end Dynamics.KSE

end
