module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Klimza, Alexander Gasnikov, Fedor
   Stonyakin, Mohammad Alkousa, "Universal methods for variational inequalities: deterministic
   and stochastic cases", arXiv:2407.17519v2 (submitted 2024-07-17; updated 2024-10-03),
   https://arxiv.org/abs/2407.17519v2. Original paper copyright (c) 2024 Anton Klimza, Alexander
   Gasnikov, Fedor Stonyakin, and Mohammad Alkousa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (formalization code licensed under
   Apache-2.0; see formalization.yaml); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2407_17519.Preliminaries
public import Papers.arxiv_2407_17519.ProximalStep

import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Deterministic Universal Mirror Proximal Method

Complete formalization of the deterministic Universal Mirror Proximal (UMP) algorithm, its
telescoping Lyapunov and ergodic restricted-gap bounds, adaptive step-size upper bounds across all
Hölder exponents $\nu \in [0, 1]$, universal convergence rates and $\varepsilon$-solution iteration
complexity bounds, one-dimensional interval counterexamples for the literal source inequalities, and
a genuine two-dimensional intended-domain non-vacuity witness on $\mathbb{R}^2$. All results are
proved under standard Lean axioms.

## Main declarations

- **Deterministic UMP state, iterate sequences, and ergodic averages**:
  `umpIterGen`, `umpZGen`, `umpWGen`, `umpLGen`, `umpZ`, `umpW`, `umpL`, `umpAvgGen`, `umpAvg`,
  together with `_def`, `_zero`, `_succ`, membership invariants (`umpZGen_mem`, `umpWGen_mem`,
  `umpAvgGen_mem`, `umpZ_mem`, `umpW_mem`, `umpAvg_mem`), proximal optimality (`isMinOn_umpWGen`,
  `isMinOn_umpZGen_succ`, `isMinOn_umpW`, `isMinOn_umpZ_succ`), and step-size monotonicity
  (`umpLGen_mono`, `le_umpLGen_zero`, `umpLGen_nonneg`, `umpL_mono`, `norm_gz₀_le_umpL`,
  `umpL_nonneg`).
- **Telescoping Lyapunov inequality and ergodic restricted-gap bound**:
  `inner_umpWGen_sub_add_le`, `sum_inner_umpWGen_sub_add_le`, `sum_inner_umpWGen_sub_le`,
  `sum_inner_umpW_sub_le`, `viGap_umpAvgGen_le`, `viGap_umpAvgGen_le_of_isHolderOn`,
  `viGap_umpAvgGen_le_of_continuousOn`, `viGap_umpAvg_le`, `viGap_umpAvg_le_of_isHolderOn`,
  `viGap_umpAvg_le_of_continuousOn`.
- **Adaptive step-size upper bound across all $\nu \in [0, 1]$**:
  `umpLGen_le` and `umpL_le`, establishing
  $L_{k+1} \le 4 ((k + 1) / D^2)^{(1 - \nu) / 2} L_\nu + \|g(z_0)\|$ for every $k \in \mathbb{N}$
  and every $\nu \in [0, 1]$.
- **Universal convergence rate and $\varepsilon$-solution iteration complexity**:
  `ump_viGap_rate_gen`, `ump_viGap_rate`, `ump_isApproxVISolution_of_ge`,
  `umpHolderComplexitySet`, `ump_isApproxVISolution_of_sInf_lt`,
  `ump_isApproxVISolution_of_sInf_le`, `exists_ump_isApproxVISolution`,
  `tendsto_viGap_umpAvg_zero`.
- **Counterexamples to literal source statements and intended-domain non-vacuity**:
  `exists_counterexample_paper_lemma2`, `exists_R_neg_in_paper_lemma2_proof`,
  `exists_counterexample_paper_theorem1`, and `exists_deterministicUMP_witness_fin2`.

## Source correspondence

Anchored to `arXiv:2407.17519v2` (`cas-sc-template.tex`, Section 3.1, lines 286–547, and
Section 5, lines 824–827):
- Algorithm 1 (lines 290–302): `umpIterGen`, `umpZ`, `umpW`, `umpL`, `umpAvg`.
- Equations (21)–(22) (lines 396–407): `inner_umpWGen_sub_add_le`,
  `sum_inner_umpWGen_sub_add_le`, `sum_inner_umpWGen_sub_le`, `viGap_umpAvg_le`,
  `viGap_umpAvg_le_of_isHolderOn`.
- Lemma 2 (lines 410–532): `umpLGen_le`, `umpL_le` (amended step-size bounds),
  `exists_counterexample_paper_lemma2`, `exists_R_neg_in_paper_lemma2_proof`.
- Theorem 1 and $\varepsilon$-complexity bound (lines 536–546): `ump_viGap_rate_gen`,
  `ump_viGap_rate`, `ump_isApproxVISolution_of_ge`, `ump_isApproxVISolution_of_sInf_lt`,
  `ump_isApproxVISolution_of_sInf_le` (amended convergence and complexity bounds),
  `exists_counterexample_paper_theorem1`.

For mathematical notes on the $(k + 1)$-point ergodic normalization, the initial-scale term
$\|g(z_0)\|$, and the parallelogram estimate in Equation (33), see
`README.md` (`## Formalization Notes`, Sections 1–2).
-/

public section

open Filter Finset Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2407_17519

/-! ### Deterministic UMP State, Sequences, and Basic Invariants -/

section TrajectoryDefs

variable {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n)))
  (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (D : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (L₀ : ℝ)

/-- Trajectory `(z_k, L_k)` of the deterministic Universal Mirror Proximal method on `Q ⊆ ℝ^n`
for operator `g`, diameter bound `D`, initial anchor `z₀`, and general initial step-size scale
`L₀`. -/
@[expose] noncomputable def umpIterGen : ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (z₀, L₀)
  | k + 1 =>
    let p := umpIterGen k
    let w := proxMin Q (g p.1) p.1 p.2
    let zNext := proxMin Q (g w) p.1 p.2
    (zNext, umpNextL D p.2 (g w) w p.1 zNext)

/-- Initial state of `umpIterGen`. -/
@[simp, grind =]
theorem umpIterGen_zero : umpIterGen Q g D z₀ L₀ 0 = (z₀, L₀) := rfl

/-- One-step recurrence of `umpIterGen`. -/
theorem umpIterGen_succ (k : ℕ) :
    umpIterGen Q g D z₀ L₀ (k + 1) =
      let p := umpIterGen Q g D z₀ L₀ k
      let w := proxMin Q (g p.1) p.1 p.2
      let zNext := proxMin Q (g w) p.1 p.2
      (zNext, umpNextL D p.2 (g w) w p.1 zNext) := rfl

/-- Anchor sequence `z_k` of the deterministic Universal Mirror Proximal method with general
initial scale `L₀`. -/
@[expose] noncomputable def umpZGen (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (umpIterGen Q g D z₀ L₀ k).1

/-- Definitional unfolding of `umpZGen`. -/
theorem umpZGen_def (k : ℕ) : umpZGen Q g D z₀ L₀ k = (umpIterGen Q g D z₀ L₀ k).1 := rfl

/-- Adaptive step-size scale sequence `L_k` of the deterministic Universal Mirror Proximal method
with general initial scale `L₀`. -/
@[expose] noncomputable def umpLGen (k : ℕ) : ℝ := (umpIterGen Q g D z₀ L₀ k).2

/-- Definitional unfolding of `umpLGen`. -/
theorem umpLGen_def (k : ℕ) : umpLGen Q g D z₀ L₀ k = (umpIterGen Q g D z₀ L₀ k).2 := rfl

/-- Extragradient midpoint sequence `w_k = proxMin Q (g z_k) z_k L_k` of the deterministic
Universal Mirror Proximal method with general initial scale `L₀`. -/
@[expose] noncomputable def umpWGen (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  proxMin Q (g (umpZGen Q g D z₀ L₀ k)) (umpZGen Q g D z₀ L₀ k) (umpLGen Q g D z₀ L₀ k)

/-- Definitional unfolding of `umpWGen`. -/
theorem umpWGen_def (k : ℕ) :
    umpWGen Q g D z₀ L₀ k =
      proxMin Q (g (umpZGen Q g D z₀ L₀ k)) (umpZGen Q g D z₀ L₀ k) (umpLGen Q g D z₀ L₀ k) := rfl

/-- Initial anchor `z_0 = z₀` of `umpZGen`. -/
@[simp, grind =]
theorem umpZGen_zero : umpZGen Q g D z₀ L₀ 0 = z₀ := rfl

/-- Initial step-size scale `L_0 = L₀` of `umpLGen`. -/
@[simp, grind =]
theorem umpLGen_zero : umpLGen Q g D z₀ L₀ 0 = L₀ := rfl

/-- Initial midpoint `w_0 = proxMin Q (g z₀) z₀ L₀` of `umpWGen`. -/
@[simp, grind =]
theorem umpWGen_zero : umpWGen Q g D z₀ L₀ 0 = proxMin Q (g z₀) z₀ L₀ := rfl

/-- Successor midpoint formula for `umpWGen`. -/
theorem umpWGen_succ (k : ℕ) :
    umpWGen Q g D z₀ L₀ (k + 1) =
      proxMin Q (g (umpZGen Q g D z₀ L₀ (k + 1))) (umpZGen Q g D z₀ L₀ (k + 1))
        (umpLGen Q g D z₀ L₀ (k + 1)) := rfl

/-- Anchor update `z_{k+1} = proxMin Q (g w_k) z_k L_k` of `umpZGen`. -/
@[simp, grind =]
theorem umpZGen_succ (k : ℕ) :
    umpZGen Q g D z₀ L₀ (k + 1) =
      proxMin Q (g (umpWGen Q g D z₀ L₀ k)) (umpZGen Q g D z₀ L₀ k) (umpLGen Q g D z₀ L₀ k) := rfl

/-- Adaptive step-size update `L_{k+1} = umpNextL D L_k (g w_k) w_k z_k z_{k+1}` of `umpLGen`. -/
@[simp, grind =]
theorem umpLGen_succ (k : ℕ) :
    umpLGen Q g D z₀ L₀ (k + 1) =
      umpNextL D (umpLGen Q g D z₀ L₀ k) (g (umpWGen Q g D z₀ L₀ k)) (umpWGen Q g D z₀ L₀ k)
        (umpZGen Q g D z₀ L₀ k) (umpZGen Q g D z₀ L₀ (k + 1)) := rfl

/-- Canonical anchor sequence `z_k` of the deterministic Universal Mirror Proximal method with
initial scale `L_0 = ‖g z₀‖`. -/
@[expose] noncomputable def umpZ (k : ℕ) : EuclideanSpace ℝ (Fin n) := umpZGen Q g D z₀ ‖g z₀‖ k

/-- Definitional unfolding of `umpZ`. -/
theorem umpZ_def (k : ℕ) : umpZ Q g D z₀ k = umpZGen Q g D z₀ ‖g z₀‖ k := rfl

/-- Canonical adaptive step-size sequence `L_k` of the deterministic Universal Mirror Proximal
method with initial scale `L_0 = ‖g z₀‖`. -/
@[expose] noncomputable def umpL (k : ℕ) : ℝ := umpLGen Q g D z₀ ‖g z₀‖ k

/-- Definitional unfolding of `umpL`. -/
theorem umpL_def (k : ℕ) : umpL Q g D z₀ k = umpLGen Q g D z₀ ‖g z₀‖ k := rfl

/-- Canonical midpoint sequence `w_k` of the deterministic Universal Mirror Proximal method with
initial scale `L_0 = ‖g z₀‖`. -/
@[expose] noncomputable def umpW (k : ℕ) : EuclideanSpace ℝ (Fin n) := umpWGen Q g D z₀ ‖g z₀‖ k

/-- Definitional unfolding of `umpW`. -/
theorem umpW_def (k : ℕ) : umpW Q g D z₀ k = umpWGen Q g D z₀ ‖g z₀‖ k := rfl

/-- Initial anchor `umpZ Q g D z₀ 0 = z₀`. -/
@[simp, grind =]
theorem umpZ_zero : umpZ Q g D z₀ 0 = z₀ := rfl

/-- Initial step-size scale `umpL Q g D z₀ 0 = ‖g z₀‖`. -/
@[simp, grind =]
theorem umpL_zero : umpL Q g D z₀ 0 = ‖g z₀‖ := rfl

/-- Midpoint equation `umpW Q g D z₀ k = proxMin Q (g (umpZ ... k)) (umpZ ... k) (umpL ... k)`. -/
@[simp, grind =]
theorem umpW_eq (k : ℕ) :
    umpW Q g D z₀ k = proxMin Q (g (umpZ Q g D z₀ k)) (umpZ Q g D z₀ k) (umpL Q g D z₀ k) := rfl

/-- Initial midpoint `umpW Q g D z₀ 0 = proxMin Q (g z₀) z₀ ‖g z₀‖`. -/
@[grind =]
theorem umpW_zero : umpW Q g D z₀ 0 = proxMin Q (g z₀) z₀ ‖g z₀‖ := rfl

/-- Anchor recurrence for `umpZ`. -/
@[simp, grind =]
theorem umpZ_succ (k : ℕ) :
    umpZ Q g D z₀ (k + 1) =
      proxMin Q (g (umpW Q g D z₀ k)) (umpZ Q g D z₀ k) (umpL Q g D z₀ k) := rfl

/-- Step-size recurrence for `umpL`. -/
@[simp, grind =]
theorem umpL_succ (k : ℕ) :
    umpL Q g D z₀ (k + 1) =
      umpNextL D (umpL Q g D z₀ k) (g (umpW Q g D z₀ k)) (umpW Q g D z₀ k)
        (umpZ Q g D z₀ k) (umpZ Q g D z₀ (k + 1)) := rfl

/-- Normalized `(k + 1)`-point ergodic midpoint average `((k + 1)⁻¹) • ∑_{i = 0}^k w_i` for general
initial scale `L₀`. -/
@[expose] noncomputable def umpAvgGen (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), umpWGen Q g D z₀ L₀ i

/-- Definitional unfolding of `umpAvgGen`. -/
theorem umpAvgGen_def (k : ℕ) :
    umpAvgGen Q g D z₀ L₀ k =
      ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), umpWGen Q g D z₀ L₀ i := rfl

/-- At `k = 0`, `umpAvgGen` equals the initial midpoint `umpWGen ... 0`. -/
@[simp, grind =]
theorem umpAvgGen_zero : umpAvgGen Q g D z₀ L₀ 0 = umpWGen Q g D z₀ L₀ 0 := by
  simp [umpAvgGen_def]

/-- Canonical `(k + 1)`-point ergodic midpoint average `((k + 1)⁻¹) • ∑_{i = 0}^k w_i` with
`L_0 = ‖g z₀‖`. -/
@[expose] noncomputable def umpAvg (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  umpAvgGen Q g D z₀ ‖g z₀‖ k

/-- Definitional unfolding of `umpAvg`. -/
theorem umpAvg_def (k : ℕ) : umpAvg Q g D z₀ k = umpAvgGen Q g D z₀ ‖g z₀‖ k := rfl

/-- Explicit sum representation of `umpAvg` in terms of `umpW`. -/
theorem umpAvg_eq (k : ℕ) :
    umpAvg Q g D z₀ k = ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), umpW Q g D z₀ i := rfl

/-- At `k = 0`, `umpAvg` equals `umpW Q g D z₀ 0`. -/
@[simp, grind =]
theorem umpAvg_zero : umpAvg Q g D z₀ 0 = umpW Q g D z₀ 0 := by
  rw [umpAvg_def, umpAvgGen_zero, umpW_def, umpWGen_zero]

/-- One-step monotonicity `L_k ≤ L_{k+1}` of `umpLGen`. -/
theorem le_umpLGen_succ (k : ℕ) : umpLGen Q g D z₀ L₀ k ≤ umpLGen Q g D z₀ L₀ (k + 1) := by
  rw [umpLGen_succ]
  exact le_umpNextL D _ _ _ _ _

/-- Monotonicity of `k ↦ umpLGen Q g D z₀ L₀ k`. -/
theorem umpLGen_mono : Monotone (umpLGen Q g D z₀ L₀) :=
  monotone_nat_of_le_succ (le_umpLGen_succ Q g D z₀ L₀)

/-- Lower bound `L₀ ≤ umpLGen Q g D z₀ L₀ k` for all `k : ℕ`. -/
theorem le_umpLGen_zero (k : ℕ) : L₀ ≤ umpLGen Q g D z₀ L₀ k :=
  umpLGen_zero Q g D z₀ L₀ ▸ umpLGen_mono Q g D z₀ L₀ (Nat.zero_le k)

/-- Monotonicity of `k ↦ umpL Q g D z₀ k`. -/
theorem umpL_mono : Monotone (umpL Q g D z₀) := umpLGen_mono Q g D z₀ ‖g z₀‖

/-- Lower bound `‖g z₀‖ ≤ umpL Q g D z₀ k` for all `k : ℕ`. -/
theorem norm_gz₀_le_umpL (k : ℕ) : ‖g z₀‖ ≤ umpL Q g D z₀ k := le_umpLGen_zero Q g D z₀ ‖g z₀‖ k

end TrajectoryDefs

section TrajectoryInvariants

variable {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {D L₀ : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}

/-- Nonnegativity of `umpLGen Q g D z₀ L₀ k` whenever `0 ≤ L₀`. -/
theorem umpLGen_nonneg (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (D : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n)) {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (k : ℕ) :
    0 ≤ umpLGen Q g D z₀ L₀ k := hL₀.trans (le_umpLGen_zero Q g D z₀ L₀ k)

/-- Strict positivity of `umpLGen Q g D z₀ L₀ k` whenever `0 < L₀`. -/
theorem umpLGen_pos (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (D : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n)) {L₀ : ℝ} (hL₀ : 0 < L₀) (k : ℕ) :
    0 < umpLGen Q g D z₀ L₀ k := hL₀.trans_le (le_umpLGen_zero Q g D z₀ L₀ k)

/-- Nonnegativity `0 ≤ umpL Q g D z₀ k` for all `k : ℕ`. -/
theorem umpL_nonneg (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (D : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : 0 ≤ umpL Q g D z₀ k :=
  umpLGen_nonneg Q g D z₀ (norm_nonneg (g z₀)) k

/-- Feasibility `umpZGen Q g D z₀ L₀ k ∈ Q` for all `k : ℕ` on a compact convex set `Q` when
`z₀ ∈ Q`. -/
theorem umpZGen_mem (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hz₀ : z₀ ∈ Q) (k : ℕ) : umpZGen Q g D z₀ L₀ k ∈ Q := by
  cases k with
  | zero => exact hz₀
  | succ _ => rw [umpZGen_succ]; exact proxMin_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ _ _ _

/-- Feasibility `umpWGen Q g D z₀ L₀ k ∈ Q` for all `k : ℕ` on a nonempty compact convex set `Q`. -/
theorem umpWGen_mem (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) (k : ℕ) :
    umpWGen Q g D z₀ L₀ k ∈ Q := by
  rw [umpWGen_def]; exact proxMin_mem hQ_comp hQ_conv hQ_ne _ _ _

/-- Feasibility `umpAvgGen Q g D z₀ L₀ k ∈ Q` of the `(k + 1)`-iterate ergodic average on a
nonempty compact convex set `Q`. -/
theorem umpAvgGen_mem (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) (k : ℕ) :
    umpAvgGen Q g D z₀ L₀ k ∈ Q := by
  rw [umpAvgGen_def, Finset.smul_sum]
  refine hQ_conv.sum_mem (fun _ _ ↦ by positivity) ?_
    (fun i _ ↦ umpWGen_mem hQ_comp hQ_conv hQ_ne i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ (Nat.cast_add_one_ne_zero k)

/-- Feasibility `umpZ Q g D z₀ k ∈ Q` for all `k : ℕ` when `z₀ ∈ Q`. -/
theorem umpZ_mem (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hz₀ : z₀ ∈ Q) (k : ℕ) :
    umpZ Q g D z₀ k ∈ Q := umpZGen_mem hQ_comp hQ_conv hz₀ k

/-- Feasibility `umpW Q g D z₀ k ∈ Q` for all `k : ℕ` on a nonempty compact convex set `Q`. -/
theorem umpW_mem (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) (k : ℕ) :
    umpW Q g D z₀ k ∈ Q := umpWGen_mem hQ_comp hQ_conv hQ_ne k

/-- Feasibility `umpAvg Q g D z₀ k ∈ Q` for all `k : ℕ` on a nonempty compact convex set `Q`. -/
theorem umpAvg_mem (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) (k : ℕ) :
    umpAvg Q g D z₀ k ∈ Q := umpAvgGen_mem hQ_comp hQ_conv hQ_ne k

/-- Proximal optimality of the midpoint `umpWGen Q g D z₀ L₀ k` on `Q` when `0 ≤ L₀`. -/
theorem isMinOn_umpWGen (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hL₀ : 0 ≤ L₀) (k : ℕ) :
    IsMinOn (proxSubproblemObj (g (umpZGen Q g D z₀ L₀ k)) (umpZGen Q g D z₀ L₀ k)
      (umpZGen Q g D z₀ L₀ k) (umpLGen Q g D z₀ L₀ k)) Q (umpWGen Q g D z₀ L₀ k) := by
  rw [umpWGen_def]
  exact isMinOn_proxMin hQ_comp hQ_conv hQ_ne _ _ _ (umpLGen_nonneg Q g D z₀ hL₀ k)

/-- Proximal optimality of the next anchor `umpZGen Q g D z₀ L₀ (k + 1)` on `Q` when `0 ≤ L₀`. -/
theorem isMinOn_umpZGen_succ (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (hL₀ : 0 ≤ L₀) (k : ℕ) :
    IsMinOn (proxSubproblemObj (g (umpWGen Q g D z₀ L₀ k)) (umpWGen Q g D z₀ L₀ k)
      (umpZGen Q g D z₀ L₀ k) (umpLGen Q g D z₀ L₀ k)) Q (umpZGen Q g D z₀ L₀ (k + 1)) := by
  rw [umpZGen_succ]
  exact isMinOn_proxMin hQ_comp hQ_conv hQ_ne _ _ _ (umpLGen_nonneg Q g D z₀ hL₀ k)

/-- Proximal optimality of `umpW Q g D z₀ k` on `Q`. -/
theorem isMinOn_umpW (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty) (k : ℕ) :
    IsMinOn (proxSubproblemObj (g (umpZ Q g D z₀ k)) (umpZ Q g D z₀ k) (umpZ Q g D z₀ k)
      (umpL Q g D z₀ k)) Q (umpW Q g D z₀ k) :=
  isMinOn_umpWGen hQ_comp hQ_conv hQ_ne (norm_nonneg (g z₀)) k

/-- Proximal optimality of `umpZ Q g D z₀ (k + 1)` on `Q`. -/
theorem isMinOn_umpZ_succ (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hQ_ne : Q.Nonempty)
    (k : ℕ) :
    IsMinOn (proxSubproblemObj (g (umpW Q g D z₀ k)) (umpW Q g D z₀ k) (umpZ Q g D z₀ k)
      (umpL Q g D z₀ k)) Q (umpZ Q g D z₀ (k + 1)) :=
  isMinOn_umpZGen_succ hQ_comp hQ_conv hQ_ne (norm_nonneg (g z₀)) k

end TrajectoryInvariants

/-! ### Telescoping Lyapunov Inequality and Ergodic Gap Bound -/

section LyapunovAndGap

variable {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {D L₀ ν Lν : ℝ} {z₀ y : EuclideanSpace ℝ (Fin n)}

/-- One-step Lyapunov bound along the deterministic Universal Mirror Proximal trajectory:
`⟪g w_i, w_i - y⟫_ℝ + (L_{i+1} / 2) * ‖z_{i+1} - y‖ ^ 2 ≤
  2 * D ^ 2 * (L_{i+1} - L_i) + (L_i / 2) * ‖z_i - y‖ ^ 2`. -/
theorem inner_umpWGen_sub_add_le (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hy : y ∈ Q) (i : ℕ) :
    ⟪g (umpWGen Q g D z₀ L₀ i), umpWGen Q g D z₀ L₀ i - y⟫_ℝ +
        (umpLGen Q g D z₀ L₀ (i + 1) / 2) * ‖umpZGen Q g D z₀ L₀ (i + 1) - y‖ ^ 2 ≤
      2 * D ^ 2 * (umpLGen Q g D z₀ L₀ (i + 1) - umpLGen Q g D z₀ L₀ i) +
        (umpLGen Q g D z₀ L₀ i / 2) * ‖umpZGen Q g D z₀ L₀ i - y‖ ^ 2 := by
  have hzi : umpZGen Q g D z₀ L₀ i ∈ Q := umpZGen_mem hQ_comp hQ_conv hz₀ i
  have hzi1 : umpZGen Q g D z₀ L₀ (i + 1) ∈ Q := umpZGen_mem hQ_comp hQ_conv hz₀ (i + 1)
  rw [umpLGen_succ]
  exact ump_one_step_lyapunov_of_isMinOn hQ_conv hD (umpLGen_nonneg Q g D z₀ hL₀ i)
    hzi1 hy (isMinOn_umpZGen_succ hQ_comp hQ_conv ⟨z₀, hz₀⟩ hL₀ i)
    (hD_bdd.norm_sub_le hzi hzi1) (hD_bdd.norm_sub_le hzi1 hy)

/-- Telescoped `(k + 1)`-step Lyapunov bound retaining the terminal quadratic distance term and the
initial anchor term `(L₀ / 2) * ‖z₀ - y‖ ^ 2`. -/
theorem sum_inner_umpWGen_sub_add_le (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hy : y ∈ Q) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), ⟪g (umpWGen Q g D z₀ L₀ i), umpWGen Q g D z₀ L₀ i - y⟫_ℝ) +
        (umpLGen Q g D z₀ L₀ (k + 1) / 2) * ‖umpZGen Q g D z₀ L₀ (k + 1) - y‖ ^ 2 ≤
      2 * D ^ 2 * (umpLGen Q g D z₀ L₀ (k + 1) - L₀) + (L₀ / 2) * ‖z₀ - y‖ ^ 2 := by
  induction k with
  | zero =>
    have h0 := inner_umpWGen_sub_add_le (g := g) hQ_comp hQ_conv hD_bdd hD hz₀ hL₀ hy 0
    simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, umpZGen_zero,
      umpLGen_zero] using h0
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm := inner_umpWGen_sub_add_le (g := g) hQ_comp hQ_conv hD_bdd hD hz₀ hL₀ hy (m + 1)
    linarith

/-- Telescoped `(k + 1)`-step variational sum bound:
`∑_{i = 0}^k ⟪g w_i, w_i - y⟫_ℝ ≤ 2 * D ^ 2 * L_{k+1}`. -/
theorem sum_inner_umpWGen_sub_le (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hy : y ∈ Q) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ⟪g (umpWGen Q g D z₀ L₀ i), umpWGen Q g D z₀ L₀ i - y⟫_ℝ ≤
      2 * D ^ 2 * umpLGen Q g D z₀ L₀ (k + 1) := by
  have htel := sum_inner_umpWGen_sub_add_le (g := g) hQ_comp hQ_conv hD_bdd hD hz₀ hL₀ hy k
  have hLk : 0 ≤ umpLGen Q g D z₀ L₀ (k + 1) := umpLGen_nonneg Q g D z₀ hL₀ (k + 1)
  have hterm_nn :
      0 ≤ (umpLGen Q g D z₀ L₀ (k + 1) / 2) * ‖umpZGen Q g D z₀ L₀ (k + 1) - y‖ ^ 2 := by
    positivity
  have hinit_sq : (L₀ / 2) * ‖z₀ - y‖ ^ 2 ≤ (L₀ / 2) * D ^ 2 :=
    mul_le_mul_of_nonneg_left (hD_bdd.norm_sub_sq_le hz₀ hy) (div_nonneg hL₀ zero_le_two)
  linarith [mul_nonneg (sq_nonneg D) hL₀]

/-- Canonical `L_0 = ‖g z₀‖` specialization of `sum_inner_umpWGen_sub_le`. -/
theorem sum_inner_umpW_sub_le (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hy : y ∈ Q) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ⟪g (umpW Q g D z₀ i), umpW Q g D z₀ i - y⟫_ℝ ≤
      2 * D ^ 2 * umpL Q g D z₀ (k + 1) :=
  sum_inner_umpWGen_sub_le hQ_comp hQ_conv hD_bdd hD hz₀ (norm_nonneg (g z₀)) hy k

/-- Ergodic restricted-gap bound for `umpAvgGen`: under operator monotonicity and boundedness above
of the gap image, `viGap Q g (umpAvgGen Q g D z₀ L₀ k) ≤ 2 * D ^ 2 * L_{k+1} / (k + 1)`. -/
theorem viGap_umpAvgGen_le (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hg_mono : IsMonotoneOn Q g) (k : ℕ)
    (hbdd : BddAbove ((fun u ↦ ⟪g u, umpAvgGen Q g D z₀ L₀ k - u⟫_ℝ) '' Q)) :
    viGap Q g (umpAvgGen Q g D z₀ L₀ k) ≤
      2 * D ^ 2 * umpLGen Q g D z₀ L₀ (k + 1) / (k + 1 : ℝ) := by
  rw [viGap_le_iff ⟨z₀, hz₀⟩ hbdd]
  intro u hu
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hsub : umpAvgGen Q g D z₀ L₀ k - u =
      ((k + 1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1), (umpWGen Q g D z₀ L₀ i - u) := by
    have hcard : ∑ _i ∈ Finset.range (k + 1), u = (k + 1 : ℝ) • u := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add,
        Nat.cast_one]
    rw [umpAvgGen_def, Finset.sum_sub_distrib, hcard, smul_sub, smul_smul,
      inv_mul_cancel₀ hk1_pos.ne', one_smul]
  rw [hsub, inner_smul_right, inner_sum]
  have hmono_sum :
      ∑ i ∈ Finset.range (k + 1), ⟪g u, umpWGen Q g D z₀ L₀ i - u⟫_ℝ ≤
        ∑ i ∈ Finset.range (k + 1),
          ⟪g (umpWGen Q g D z₀ L₀ i), umpWGen Q g D z₀ L₀ i - u⟫_ℝ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hwi : umpWGen Q g D z₀ L₀ i ∈ Q := umpWGen_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ i
    have hnonpos := hg_mono.inner_sub_nonpos hwi hu
    rw [inner_sub_left] at hnonpos
    linarith
  have hsum_le := sum_inner_umpWGen_sub_le (g := g) hQ_comp hQ_conv hD_bdd hD hz₀ hL₀ hu k
  rw [div_eq_mul_inv, mul_comm _ ((k + 1 : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (hmono_sum.trans hsum_le) (inv_nonneg.mpr hk1_pos.le)

/-- Ergodic restricted-gap bound for `umpAvgGen` under `(ν, Lν)`-Hölder continuity across all
`ν ∈ [0, 1]` (discharging the `sSup` boundedness guard automatically). -/
theorem viGap_umpAvgGen_le_of_isHolderOn (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hg_mono : IsMonotoneOn Q g)
    (hg_hol : IsHolderOn Q ν Lν g) (k : ℕ) :
    viGap Q g (umpAvgGen Q g D z₀ L₀ k) ≤
      2 * D ^ 2 * umpLGen Q g D z₀ L₀ (k + 1) / (k + 1 : ℝ) :=
  viGap_umpAvgGen_le hQ_comp hQ_conv hD_bdd hD hz₀ hL₀ hg_mono k
    (bddAbove_viGap_image_of_isHolderOn hQ_comp hg_hol _)

/-- Ergodic restricted-gap bound for `umpAvgGen` under continuity of `g` on `Q` (discharging the
`sSup` boundedness guard automatically). -/
theorem viGap_umpAvgGen_le_of_continuousOn (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hg_mono : IsMonotoneOn Q g)
    (hg_cont : ContinuousOn g Q) (k : ℕ) :
    viGap Q g (umpAvgGen Q g D z₀ L₀ k) ≤
      2 * D ^ 2 * umpLGen Q g D z₀ L₀ (k + 1) / (k + 1 : ℝ) :=
  viGap_umpAvgGen_le hQ_comp hQ_conv hD_bdd hD hz₀ hL₀ hg_mono k
    (bddAbove_viGap_image_of_continuousOn hQ_comp hg_cont _)

/-- Canonical `L_0 = ‖g z₀‖` ergodic restricted-gap bound under `BddAbove`. -/
theorem viGap_umpAvg_le (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hg_mono : IsMonotoneOn Q g) (k : ℕ)
    (hbdd : BddAbove ((fun u ↦ ⟪g u, umpAvg Q g D z₀ k - u⟫_ℝ) '' Q)) :
    viGap Q g (umpAvg Q g D z₀ k) ≤ 2 * D ^ 2 * umpL Q g D z₀ (k + 1) / (k + 1 : ℝ) :=
  viGap_umpAvgGen_le hQ_comp hQ_conv hD_bdd hD hz₀ (norm_nonneg (g z₀)) hg_mono k hbdd

/-- Canonical `L_0 = ‖g z₀‖` ergodic restricted-gap bound under `IsHolderOn Q ν Lν g` across all
`ν ∈ [0, 1]`. -/
theorem viGap_umpAvg_le_of_isHolderOn (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hg_mono : IsMonotoneOn Q g)
    (hg_hol : IsHolderOn Q ν Lν g) (k : ℕ) :
    viGap Q g (umpAvg Q g D z₀ k) ≤ 2 * D ^ 2 * umpL Q g D z₀ (k + 1) / (k + 1 : ℝ) :=
  viGap_umpAvgGen_le_of_isHolderOn hQ_comp hQ_conv hD_bdd hD hz₀ (norm_nonneg (g z₀))
    hg_mono hg_hol k

/-- Canonical `L_0 = ‖g z₀‖` ergodic restricted-gap bound under `ContinuousOn g Q`. -/
theorem viGap_umpAvg_le_of_continuousOn (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hg_mono : IsMonotoneOn Q g)
    (hg_cont : ContinuousOn g Q) (k : ℕ) :
    viGap Q g (umpAvg Q g D z₀ k) ≤ 2 * D ^ 2 * umpL Q g D z₀ (k + 1) / (k + 1 : ℝ) :=
  viGap_umpAvgGen_le_of_continuousOn hQ_comp hQ_conv hD_bdd hD hz₀ (norm_nonneg (g z₀))
    hg_mono hg_cont k

end LyapunovAndGap

/-! ### Adaptive Step-Size Growth Bound Across All $\nu \in [0, 1]$ -/

section StepSizeBounds

variable {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {D L₀ ν Lν : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}

private lemma mul_umpLGen_sub_le_holder (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hg_hol : IsHolderOn Q ν Lν g) (i : ℕ) :
    D ^ 2 * (umpLGen Q g D z₀ L₀ (i + 1) - umpLGen Q g D z₀ L₀ i) ≤
      max 0 (2 * Lν * ‖umpWGen Q g D z₀ L₀ i - umpZGen Q g D z₀ L₀ i‖ ^ ν *
          ‖umpWGen Q g D z₀ L₀ i - umpZGen Q g D z₀ L₀ (i + 1)‖ -
        umpLGen Q g D z₀ L₀ i *
          (‖umpWGen Q g D z₀ L₀ i - umpZGen Q g D z₀ L₀ i‖ ^ 2 +
            ‖umpWGen Q g D z₀ L₀ i - umpZGen Q g D z₀ L₀ (i + 1)‖ ^ 2)) := by
  have hz : umpZGen Q g D z₀ L₀ i ∈ Q := umpZGen_mem hQ_comp hQ_conv hz₀ i
  have hw : umpWGen Q g D z₀ L₀ i ∈ Q := umpWGen_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ i
  have hzNext : umpZGen Q g D z₀ L₀ (i + 1) ∈ Q := umpZGen_mem hQ_comp hQ_conv hz₀ (i + 1)
  have hstep := mul_umpNextL_sub_le_of_isMinOn (gw := g (umpWGen Q g D z₀ L₀ i)) hQ_conv hD
    (umpLGen_nonneg Q g D z₀ hL₀ i) hw hzNext (isMinOn_umpWGen hQ_comp hQ_conv ⟨z₀, hz₀⟩ hL₀ i)
  have hcs := (real_inner_le_norm (g (umpWGen Q g D z₀ L₀ i) - g (umpZGen Q g D z₀ L₀ i))
    (umpWGen Q g D z₀ L₀ i - umpZGen Q g D z₀ L₀ (i + 1))).trans
      (mul_le_mul_of_nonneg_right (hg_hol.norm_sub_le hw hz) (norm_nonneg _))
  rw [umpLGen_succ]
  exact hstep.trans (max_le_max_left 0 (by linarith))

private lemma umpLGen_le_max_of_nu_eq_one (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hg_hol : IsHolderOn Q 1 Lν g) :
    ∀ i : ℕ, umpLGen Q g D z₀ L₀ i ≤ max L₀ (2 * Lν) := by
  intro i
  induction i with
  | zero => exact le_max_left L₀ (2 * Lν)
  | succ m ih =>
    have hstep := mul_umpLGen_sub_le_holder hQ_comp hQ_conv hD hz₀ hL₀ hg_hol m
    set x := ‖umpWGen Q g D z₀ L₀ m - umpZGen Q g D z₀ L₀ m‖
    set y := ‖umpWGen Q g D z₀ L₀ m - umpZGen Q g D z₀ L₀ (m + 1)‖
    set L := umpLGen Q g D z₀ L₀ m
    set L' := umpLGen Q g D z₀ L₀ (m + 1)
    have hL_nn : 0 ≤ L := umpLGen_nonneg Q g D z₀ hL₀ m
    have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
    have hx_le : x ≤ D := hD_bdd.norm_sub_le (umpWGen_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ m)
      (umpZGen_mem hQ_comp hQ_conv hz₀ m)
    have hy_le : y ≤ D := hD_bdd.norm_sub_le (umpWGen_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ m)
      (umpZGen_mem hQ_comp hQ_conv hz₀ (m + 1))
    rw [Real.rpow_one] at hstep
    have hquad : 2 * Lν * x * y - L * (x ^ 2 + y ^ 2) ≤ (Lν - L) * (x ^ 2 + y ^ 2) := by
      linarith [mul_nonneg hg_hol.const_nonneg (sq_nonneg (x - y))]
    rcases le_or_gt Lν L with hle | hlt
    · have hnonpos : (Lν - L) * (x ^ 2 + y ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by positivity)
      have hdiff : L' - L ≤ 0 :=
        nonpos_of_mul_nonpos_right (hstep.trans (max_le le_rfl (hquad.trans hnonpos))) hD2
      linarith
    · have hsum_sq : x ^ 2 + y ^ 2 ≤ 2 * D ^ 2 := by
        nlinarith [norm_nonneg (umpWGen Q g D z₀ L₀ m - umpZGen Q g D z₀ L₀ m),
          norm_nonneg (umpWGen Q g D z₀ L₀ m - umpZGen Q g D z₀ L₀ (m + 1))]
      have hprod_le : (Lν - L) * (x ^ 2 + y ^ 2) ≤ (Lν - L) * (2 * D ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_sq (sub_nonneg.mpr hlt.le)
      have hmax_le : max 0 (2 * Lν * x * y - L * (x ^ 2 + y ^ 2)) ≤ D ^ 2 * (2 * (Lν - L)) :=
        max_le (by positivity) (hquad.trans (by linarith))
      have hdiff_le : L' - L ≤ 2 * (Lν - L) := le_of_mul_le_mul_left (hstep.trans hmax_le) hD2
      exact (by linarith : L' ≤ 2 * Lν).trans (le_max_right L₀ (2 * Lν))

private lemma umpLGen_rpow_step_of_nu_lt_one (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hg_hol : IsHolderOn Q ν Lν g) (hν₁ : ν < 1) (i : ℕ) :
    umpLGen Q g D z₀ L₀ (i + 1) ^ (2 / (1 - ν)) ≤
      (4 * Lν) ^ (2 / (1 - ν)) / D ^ 2 + umpLGen Q g D z₀ L₀ i ^ (2 / (1 - ν)) := by
  have hν₀ : 0 ≤ ν := hg_hol.nu_nonneg
  have hLν : 0 ≤ Lν := hg_hol.const_nonneg
  have h1m : 0 < 1 - ν := sub_pos.mpr hν₁
  set p : ℝ := (1 + ν) / (1 - ν)
  set r : ℝ := 2 / (1 - ν)
  have hp_ge : 1 ≤ p := (one_le_div h1m).mpr (by linarith)
  have hr_ge : 1 ≤ r := (one_le_div h1m).mpr (by linarith)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have hr_sub : r - 1 = p := by dsimp only [r, p]; field_simp [h1m.ne']; ring
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
  set L := umpLGen Q g D z₀ L₀ i
  set L' := umpLGen Q g D z₀ L₀ (i + 1)
  set x := ‖umpWGen Q g D z₀ L₀ i - umpZGen Q g D z₀ L₀ i‖
  set y := ‖umpWGen Q g D z₀ L₀ i - umpZGen Q g D z₀ L₀ (i + 1)‖
  have hL_nn : 0 ≤ L := umpLGen_nonneg Q g D z₀ hL₀ i
  have hL_le : L ≤ L' := le_umpLGen_succ Q g D z₀ L₀ i
  have hL'_nn : 0 ≤ L' := hL_nn.trans hL_le
  have hx_nn : 0 ≤ x := norm_nonneg _
  have hy_nn : 0 ≤ y := norm_nonneg _
  have hx_le : x ≤ D := hD_bdd.norm_sub_le (umpWGen_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ i)
    (umpZGen_mem hQ_comp hQ_conv hz₀ i)
  have hy_le : y ≤ D := hD_bdd.norm_sub_le (umpWGen_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ i)
    (umpZGen_mem hQ_comp hQ_conv hz₀ (i + 1))
  have hstep := mul_umpLGen_sub_le_holder hQ_comp hQ_conv hD hz₀ hL₀ hg_hol i
  have hα_nn : 0 ≤ (4 * Lν) ^ r / D ^ 2 :=
    div_nonneg (Real.rpow_nonneg (by positivity) r) hD2.le
  rcases hL_le.eq_or_lt with hEq | hLt
  · rw [← hEq]; linarith
  · rcases le_or_gt L' (2 * L) with hDouble | hJump
    · have hL_pos : 0 < L := by linarith
      have hLP_pos : 0 < L ^ p := Real.rpow_pos_of_pos hL_pos p
      have hmax_le :
          max 0 (2 * Lν * x ^ ν * y - L * (x ^ 2 + y ^ 2)) ≤ (1 - ν) * Lν ^ r / L ^ p :=
        max_le (div_nonneg (mul_nonneg h1m.le (Real.rpow_nonneg hLν r)) hLP_pos.le)
          (two_mul_holder_sub_quad_le hν₀ hν₁ hLν hL_pos hx_nn hy_nn)
      have hdiff_le : L' - L ≤ (1 - ν) * Lν ^ r / (D ^ 2 * L ^ p) := by
        rw [le_div_iff₀ (mul_pos hD2 hLP_pos)]
        have h1 := (le_div_iff₀ hLP_pos).mp (hstep.trans hmax_le)
        linarith [show (L' - L) * (D ^ 2 * L ^ p) = (D ^ 2 * (L' - L)) * L ^ p by ring]
      have hpow_diff := hr_sub ▸ rpow_succ_sub_rpow_le hr_ge hL_nn hL_le
      have hL'p_le : L' ^ p ≤ (2 : ℝ) ^ p * L ^ p := by
        rw [← Real.mul_rpow zero_le_two hL_nn]
        exact Real.rpow_le_rpow hL'_nn hDouble (zero_le_one.trans hp_ge)
      have hprod_le := mul_le_mul (mul_le_mul_of_nonneg_left hL'p_le hr_pos.le) hdiff_le
        (sub_nonneg.mpr hL_le) (by positivity)
      have hr_mul : r * (1 - ν) = 2 := div_mul_cancel₀ 2 h1m.ne'
      have h2_pow : (2 : ℝ) * (2 : ℝ) ^ p = (2 : ℝ) ^ r := by
        rw [show r = 1 + p by linarith, Real.rpow_add two_pos, Real.rpow_one]
      have hsimp :
          r * ((2 : ℝ) ^ p * L ^ p) * ((1 - ν) * Lν ^ r / (D ^ 2 * L ^ p)) =
            (2 * Lν) ^ r / D ^ 2 := by
        rw [Real.mul_rpow zero_le_two hLν, ← h2_pow]
        calc
          r * ((2 : ℝ) ^ p * L ^ p) * ((1 - ν) * Lν ^ r / (D ^ 2 * L ^ p)) =
              ((r * (1 - ν)) * (2 : ℝ) ^ p * Lν ^ r * L ^ p) / (D ^ 2 * L ^ p) := by ring
          _ = (2 * (2 : ℝ) ^ p * Lν ^ r * L ^ p) / (D ^ 2 * L ^ p) := by rw [hr_mul]
          _ = 2 * (2 : ℝ) ^ p * Lν ^ r / D ^ 2 := by field_simp [hD2.ne', hLP_pos.ne']
      have h2_le_4 : (2 * Lν) ^ r / D ^ 2 ≤ (4 * Lν) ^ r / D ^ 2 :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by linarith) hr_pos.le) hD2.le
      linarith
    · have hxν : x ^ ν ≤ D ^ ν := Real.rpow_le_rpow hx_nn hx_le hν₀
      have h1 : 2 * Lν * x ^ ν * y ≤ 2 * Lν * D ^ ν * D :=
        mul_le_mul (mul_le_mul_of_nonneg_left hxν (by positivity)) hy_le hy_nn (by positivity)
      have hmax_le : max 0 (2 * Lν * x ^ ν * y - L * (x ^ 2 + y ^ 2)) ≤ 2 * Lν * D ^ ν * D :=
        max_le (by positivity) (by linarith [ (by positivity : 0 ≤ L * (x ^ 2 + y ^ 2)) ])
      have hmul_le : D ^ 2 * (L' / 2) ≤ 2 * Lν * D ^ ν * D :=
        (mul_le_mul_of_nonneg_left (by linarith) hD2.le).trans (hstep.trans hmax_le)
      have hL'_bound : L' ≤ 4 * Lν * D ^ ν / D := (le_div_iff₀ hD).mpr (by nlinarith)
      have hpow_le : L' ^ r ≤ (4 * Lν * D ^ ν / D) ^ r :=
        Real.rpow_le_rpow hL'_nn hL'_bound hr_pos.le
      have hDr_eq : D ^ r = (D ^ ν) ^ r * D ^ 2 := by
        have hexp : r = ν * r + 2 := by dsimp only [r]; field_simp [h1m.ne']; ring
        rw [← Real.rpow_mul hD.le, ← Real.rpow_two, ← Real.rpow_add hD, ← hexp]
      have hDr_pos : 0 < (D ^ ν) ^ r := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hD ν) r
      have hrhs_eq : (4 * Lν * D ^ ν / D) ^ r = (4 * Lν) ^ r / D ^ 2 := by
        rw [Real.div_rpow (by positivity) hD.le,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hD.le ν), hDr_eq]
        field_simp [hDr_pos.ne', hD2.ne']
      linarith [Real.rpow_nonneg hL_nn r]

/-- Universal step-size upper bound for general initial scale `0 ≤ L₀` across all Hölder exponents
`ν ∈ [0, 1]` and all `k : ℕ`:
`umpLGen Q g D z₀ L₀ (k + 1) ≤ 4 * ((k + 1) / D ^ 2) ^ ((1 - ν) / 2) * Lν + L₀`. -/
theorem umpLGen_le (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hg_hol : IsHolderOn Q ν Lν g) (k : ℕ) :
    umpLGen Q g D z₀ L₀ (k + 1) ≤
      4 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν + L₀ := by
  have hν₀ : 0 ≤ ν := hg_hol.nu_nonneg
  have hLν : 0 ≤ Lν := hg_hol.const_nonneg
  rcases hg_hol.nu_le_one.eq_or_lt with rfl | hν₁
  · have hmax := umpLGen_le_max_of_nu_eq_one hQ_comp hQ_conv hD_bdd hD hz₀ hL₀ hg_hol (k + 1)
    rw [sub_self, zero_div, Real.rpow_zero, mul_one]
    exact hmax.trans (max_le (by linarith) (by linarith))
  · have h1m : 0 < 1 - ν := sub_pos.mpr hν₁
    set r : ℝ := 2 / (1 - ν)
    have hr_ge : 1 ≤ r := (one_le_div h1m).mpr (by linarith)
    have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
    set αc : ℝ := (4 * Lν) ^ r / D ^ 2
    have hαc_nn : 0 ≤ αc := div_nonneg (Real.rpow_nonneg (by positivity) r) (sq_nonneg D)
    have hseq := seq_le_rpow_sum_add_rpow_sum_add
      (x := umpLGen Q g D z₀ L₀) (α := fun _ ↦ αc) (β := fun _ ↦ 0) (p := r) (q := 1)
      (umpLGen_nonneg Q g D z₀ hL₀) (fun _ ↦ hαc_nn) (fun _ ↦ le_rfl) hr_ge le_rfl
      (fun i ↦ Or.inl (umpLGen_rpow_step_of_nu_lt_one hQ_comp hQ_conv hD_bdd hD hz₀ hL₀ hg_hol
        hν₁ i)) k
    have hsum_α : ∑ _i ∈ Finset.range (k + 1), αc = ((k + 1 : ℝ) / D ^ 2) * (4 * Lν) ^ r := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      dsimp only [αc]; ring
    have hsum_β : (∑ _i ∈ Finset.range (k + 1), (0 : ℝ)) ^ (1 / (1 : ℝ)) = 0 := by
      rw [Finset.sum_const_zero, div_one, Real.rpow_one]
    have hmain_term :
        (((k + 1 : ℝ) / D ^ 2) * (4 * Lν) ^ r) ^ (1 / r) =
          4 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) r),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one,
        show 1 / r = (1 - ν) / 2 by dsimp only [r]; rw [one_div_div]]
      ring
    rw [hsum_α, hsum_β, add_zero, hmain_term, umpLGen_zero] at hseq
    exact hseq

/-- Canonical `L_0 = ‖g z₀‖` step-size upper bound across all Hölder exponents `ν ∈ [0, 1]` and all
`k : ℕ`:
`umpL Q g D z₀ (k + 1) ≤ 4 * ((k + 1) / D ^ 2) ^ ((1 - ν) / 2) * Lν + ‖g z₀‖`. -/
theorem umpL_le (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hg_hol : IsHolderOn Q ν Lν g) (k : ℕ) :
    umpL Q g D z₀ (k + 1) ≤
      4 * ((k + 1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν + ‖g z₀‖ :=
  umpLGen_le hQ_comp hQ_conv hD_bdd hD hz₀ (norm_nonneg (g z₀)) hg_hol k

end StepSizeBounds

/-! ### Universal Convergence Rate and $\varepsilon$-Solution Iteration Complexity -/

section ConvergenceAndComplexity

variable {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
  {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {D L₀ ν Lν ε : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}

/-- Universal ergodic restricted-gap convergence rate for general initial scale `0 ≤ L₀` across all
Hölder exponents `ν ∈ [0, 1]` and all `k : ℕ`:
`viGap Q g (umpAvgGen Q g D z₀ L₀ k) ≤
  8 * Lν * D ^ (1 + ν) / (k + 1) ^ ((1 + ν) / 2) + 2 * D ^ 2 * L₀ / (k + 1)`. -/
theorem ump_viGap_rate_gen (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hL₀ : 0 ≤ L₀) (hg_mono : IsMonotoneOn Q g)
    (hg_hol : IsHolderOn Q ν Lν g) (k : ℕ) :
    viGap Q g (umpAvgGen Q g D z₀ L₀ k) ≤
      8 * Lν * D ^ (1 + ν) / (k + 1 : ℝ) ^ ((1 + ν) / 2) +
        2 * D ^ 2 * L₀ / (k + 1 : ℝ) := by
  have hgap := viGap_umpAvgGen_le_of_isHolderOn hQ_comp hQ_conv hD_bdd hD hz₀ hL₀ hg_mono hg_hol k
  have hL := umpLGen_le hQ_comp hQ_conv hD_bdd hD hz₀ hL₀ hg_hol k
  set K : ℝ := (k + 1 : ℝ)
  have hK_pos : 0 < K := by positivity
  have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD
  have hcomb : 2 * D ^ 2 * umpLGen Q g D z₀ L₀ (k + 1) / K ≤
      2 * D ^ 2 * (4 * (K / D ^ 2) ^ ((1 - ν) / 2) * Lν + L₀) / K :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) hK_pos.le
  have hD_split : D ^ 2 = D ^ (1 + ν) * (D ^ 2) ^ ((1 - ν) / 2) := by
    have hpow : (D ^ 2) ^ ((1 - ν) / 2) = D ^ (1 - ν) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hD.le, show (2 : ℝ) * ((1 - ν) / 2) = 1 - ν by ring]
    rw [hpow, ← Real.rpow_add hD, show (1 + ν) + (1 - ν) = (2 : ℝ) by ring, Real.rpow_two]
  have hK_split : K = K ^ ((1 + ν) / 2) * K ^ ((1 - ν) / 2) := by
    rw [← Real.rpow_add hK_pos, show (1 + ν) / 2 + (1 - ν) / 2 = (1 : ℝ) by ring, Real.rpow_one]
  have hD_rpow_ne : (D ^ 2) ^ ((1 - ν) / 2) ≠ 0 := (Real.rpow_pos_of_pos hD2_pos _).ne'
  have hK_rpow1_ne : K ^ ((1 + ν) / 2) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
  have hK_rpow2_ne : K ^ ((1 - ν) / 2) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
  have halg : 2 * D ^ 2 * (4 * (K / D ^ 2) ^ ((1 - ν) / 2) * Lν + L₀) / K =
      8 * Lν * D ^ (1 + ν) / K ^ ((1 + ν) / 2) + 2 * D ^ 2 * L₀ / K := by
    rw [mul_add, add_div, Real.div_rpow hK_pos.le hD2_pos.le]
    congr 1
    calc
      2 * D ^ 2 * (4 * (K ^ ((1 - ν) / 2) / (D ^ 2) ^ ((1 - ν) / 2)) * Lν) / K =
          8 * Lν * (D ^ (1 + ν) * (D ^ 2) ^ ((1 - ν) / 2)) *
            (K ^ ((1 - ν) / 2) / (D ^ 2) ^ ((1 - ν) / 2)) /
            (K ^ ((1 + ν) / 2) * K ^ ((1 - ν) / 2)) := by
        nth_rw 1 [hD_split]; nth_rw 2 [hK_split]; ring
      _ = 8 * Lν * D ^ (1 + ν) / K ^ ((1 + ν) / 2) := by
        field_simp [hD_rpow_ne, hK_rpow1_ne, hK_rpow2_ne]
  exact hgap.trans (halg ▸ hcomb)

/-- Canonical `L_0 = ‖g z₀‖` universal convergence rate for the deterministic Universal Mirror
Proximal method across all Hölder exponents `ν ∈ [0, 1]` and all `k : ℕ`:
`viGap Q g (umpAvg Q g D z₀ k) ≤
  8 * Lν * D ^ (1 + ν) / (k + 1) ^ ((1 + ν) / 2) + 2 * D ^ 2 * ‖g z₀‖ / (k + 1)`. -/
theorem ump_viGap_rate (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hg_mono : IsMonotoneOn Q g)
    (hg_hol : IsHolderOn Q ν Lν g) (k : ℕ) :
    viGap Q g (umpAvg Q g D z₀ k) ≤
      8 * Lν * D ^ (1 + ν) / (k + 1 : ℝ) ^ ((1 + ν) / 2) +
        2 * D ^ 2 * ‖g z₀‖ / (k + 1 : ℝ) :=
  ump_viGap_rate_gen hQ_comp hQ_conv hD_bdd hD hz₀ (norm_nonneg (g z₀)) hg_mono hg_hol k

/-- Universal `ε`-approximate solution guarantee: if `0 < ε` and there exist `ν, Lν` with
`IsHolderOn Q ν Lν g` such that `(16 * Lν / ε) ^ (2 / (1 + ν)) * D ^ 2 ≤ k + 1` and
`4 * D ^ 2 * ‖g z₀‖ / ε ≤ k + 1`, then `umpAvg Q g D z₀ k` is an `ε`-approximate solution of the
Minty variational inequality on `Q`. -/
theorem ump_isApproxVISolution_of_ge {k : ℕ}
    (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D)
    (hz₀ : z₀ ∈ Q) (hg_mono : IsMonotoneOn Q g) (hε : 0 < ε)
    (hhol : ∃ ν Lν, IsHolderOn Q ν Lν g ∧
      (16 * Lν / ε) ^ (2 / (1 + ν)) * D ^ 2 ≤ (k + 1 : ℝ))
    (hinit : 4 * D ^ 2 * ‖g z₀‖ / ε ≤ (k + 1 : ℝ)) :
    IsApproxVISolution Q g ε (umpAvg Q g D z₀ k) := by
  rcases hhol with ⟨ν, Lν, hg_hol, hk_hol⟩
  rw [isApproxVISolution_iff]
  refine ⟨umpAvg_mem hQ_comp hQ_conv ⟨z₀, hz₀⟩ k, ?_⟩
  have hrate := ump_viGap_rate hQ_comp hQ_conv hD_bdd hD hz₀ hg_mono hg_hol k
  set K : ℝ := (k + 1 : ℝ)
  have hK_pos : 0 < K := by positivity
  have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD
  have h1p : 0 < 1 + ν := by linarith [hg_hol.nu_nonneg]
  have hLν_nn : 0 ≤ Lν := hg_hol.const_nonneg
  have hbase_nn : 0 ≤ 16 * Lν / ε := div_nonneg (by positivity) hε.le
  have hrpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _)
    ((le_div_iff₀ hD2_pos).mpr hk_hol) (div_nonneg h1p.le zero_le_two)
  rw [← Real.rpow_mul hbase_nn,
    show (2 / (1 + ν)) * ((1 + ν) / 2) = (1 : ℝ) by field_simp [h1p.ne'], Real.rpow_one,
    Real.div_rpow hK_pos.le hD2_pos.le, ← Real.rpow_two, ← Real.rpow_mul hD.le,
    show (2 : ℝ) * ((1 + ν) / 2) = 1 + ν by ring] at hrpow_le
  have hK_rpow_pos : 0 < K ^ ((1 + ν) / 2) := Real.rpow_pos_of_pos hK_pos _
  have hD_rpow_pos : 0 < D ^ (1 + ν) := Real.rpow_pos_of_pos hD _
  have hterm1 : 8 * Lν * D ^ (1 + ν) / K ^ ((1 + ν) / 2) ≤ ε / 2 := by
    rw [div_le_iff₀ hK_rpow_pos]
    have hmul2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hD_rpow_pos).mp hrpow_le)
      (div_nonneg hε.le zero_le_two)
    have hsimp : (ε / 2) * ((16 * Lν / ε) * D ^ (1 + ν)) = 8 * Lν * D ^ (1 + ν) := by
      field_simp [hε.ne']; ring
    linarith
  have hterm2 : 2 * D ^ 2 * ‖g z₀‖ / K ≤ ε / 2 := by
    rw [div_le_iff₀ hK_pos]
    linarith [(div_le_iff₀ hε).mp hinit]
  linarith

/-- Set of Hölder iteration-complexity values `(16 * Lν / ε) ^ (2 / (1 + ν)) * D ^ 2` ranged over
all valid Hölder parameter pairs `(ν, Lν)` for `g` on `Q`. -/
@[expose]
noncomputable def umpHolderComplexitySet (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (D ε : ℝ) : Set ℝ :=
  (fun p : ℝ × ℝ ↦ (16 * p.2 / ε) ^ (2 / (1 + p.1)) * D ^ 2) ''
    {p : ℝ × ℝ | IsHolderOn Q p.1 p.2 g}

/-- Definitional unfolding of `umpHolderComplexitySet`. -/
theorem umpHolderComplexitySet_def (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (D ε : ℝ) :
    umpHolderComplexitySet Q g D ε =
      (fun p : ℝ × ℝ ↦ (16 * p.2 / ε) ^ (2 / (1 + p.1)) * D ^ 2) ''
        {p : ℝ × ℝ | IsHolderOn Q p.1 p.2 g} := rfl

/-- For `0 < ε`, `umpHolderComplexitySet Q g D ε` is bounded below by `0`. -/
theorem bddBelow_umpHolderComplexitySet (Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (D : ℝ) (hε : 0 < ε) :
    BddBelow (umpHolderComplexitySet Q g D ε) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨ν', Lν'⟩, hg_hol, rfl⟩
  have hLν : 0 ≤ Lν' := hg_hol.const_nonneg
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) hε.le) _) (sq_nonneg D)

/-- Whenever `g` admits at least one Hölder pair `(ν, Lν)` on `Q`, `umpHolderComplexitySet Q g D ε`
is nonempty. -/
theorem nonempty_umpHolderComplexitySet (D ε : ℝ) (hhol : ∃ ν Lν, IsHolderOn Q ν Lν g) :
    (umpHolderComplexitySet Q g D ε).Nonempty := by
  rcases hhol with ⟨ν', Lν', hg⟩
  exact ⟨_, ⟨(ν', Lν'), hg, rfl⟩⟩

/-- Infimum-form universal complexity bound: if `g` is Hölder continuous for some `(ν, Lν)` on
`Q`, `sInf (umpHolderComplexitySet Q g D ε) < k + 1`, and `4 * D ^ 2 * ‖g z₀‖ / ε ≤ k + 1`, then
`umpAvg Q g D z₀ k` is an `ε`-approximate Minty variational inequality solution on `Q`. -/
theorem ump_isApproxVISolution_of_sInf_lt {k : ℕ} (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D) (hz₀ : z₀ ∈ Q) (hg_mono : IsMonotoneOn Q g)
    (hε : 0 < ε) (hhol_ne : ∃ ν Lν, IsHolderOn Q ν Lν g)
    (hinf : sInf (umpHolderComplexitySet Q g D ε) < (k + 1 : ℝ))
    (hinit : 4 * D ^ 2 * ‖g z₀‖ / ε ≤ (k + 1 : ℝ)) :
    IsApproxVISolution Q g ε (umpAvg Q g D z₀ k) := by
  obtain ⟨_, ⟨⟨ν', Lν'⟩, hg_hol, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (nonempty_umpHolderComplexitySet D ε hhol_ne) hinf
  exact ump_isApproxVISolution_of_ge hQ_comp hQ_conv hD_bdd hD hz₀ hg_mono hε
    ⟨ν', Lν', hg_hol, hlt.le⟩ hinit

/-- Non-strict `≤ k` infimum-form universal complexity bound: if
`sInf (umpHolderComplexitySet Q g D ε) ≤ k` and `4 * D ^ 2 * ‖g z₀‖ / ε ≤ k + 1`, then
`umpAvg Q g D z₀ k` is an `ε`-approximate Minty variational inequality solution on `Q`. -/
theorem ump_isApproxVISolution_of_sInf_le {k : ℕ} (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D) (hz₀ : z₀ ∈ Q) (hg_mono : IsMonotoneOn Q g)
    (hε : 0 < ε) (hhol_ne : ∃ ν Lν, IsHolderOn Q ν Lν g)
    (hinf : sInf (umpHolderComplexitySet Q g D ε) ≤ (k : ℝ))
    (hinit : 4 * D ^ 2 * ‖g z₀‖ / ε ≤ (k + 1 : ℝ)) :
    IsApproxVISolution Q g ε (umpAvg Q g D z₀ k) :=
  ump_isApproxVISolution_of_sInf_lt hQ_comp hQ_conv hD_bdd hD hz₀ hg_mono hε hhol_ne
    (by linarith) hinit

/-- Eventual `ε`-approximate solution threshold: for every `0 < ε` and every `(ν, Lν)`-Hölder
monotone operator `g` on `Q` (`ν ∈ [0, 1]`), there exists `K : ℕ` such that `umpAvg Q g D z₀ k` is
an `ε`-approximate solution for all `k ≥ K`. -/
theorem exists_ump_isApproxVISolution (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D) (hz₀ : z₀ ∈ Q) (hg_mono : IsMonotoneOn Q g)
    (hg_hol : IsHolderOn Q ν Lν g) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, IsApproxVISolution Q g ε (umpAvg Q g D z₀ k) := by
  let B : ℝ := max ((16 * Lν / ε) ^ (2 / (1 + ν)) * D ^ 2) (4 * D ^ 2 * ‖g z₀‖ / ε)
  refine ⟨⌈B⌉₊, fun k hk ↦ ?_⟩
  have hB_le : B ≤ (k + 1 : ℝ) := by
    linarith [Nat.le_ceil B, (Nat.cast_le.mpr hk : (⌈B⌉₊ : ℝ) ≤ (k : ℝ))]
  exact ump_isApproxVISolution_of_ge hQ_comp hQ_conv hD_bdd hD hz₀ hg_mono hε
    ⟨ν, Lν, hg_hol, (le_max_left _ _).trans hB_le⟩ ((le_max_right _ _).trans hB_le)

/-- Convergence of the restricted gap `viGap Q g (umpAvg Q g D z₀ k)` to `0` as `k → ∞` for any
`(ν, Lν)`-Hölder monotone operator `g` across all `ν ∈ [0, 1]`. -/
theorem tendsto_viGap_umpAvg_zero (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hD_bdd : IsDiameterBounded Q D) (hD : 0 < D) (hz₀ : z₀ ∈ Q) (hg_mono : IsMonotoneOn Q g)
    (hg_hol : IsHolderOn Q ν Lν g) :
    Tendsto (fun k ↦ viGap Q g (umpAvg Q g D z₀ k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨K, hK⟩ := exists_ump_isApproxVISolution hQ_comp hQ_conv hD_bdd hD hz₀ hg_mono hg_hol
    (half_pos hδ)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsol := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (viGap_nonneg hsol.mem (bddAbove_viGap_image_of_isHolderOn hQ_comp hg_hol _))]
  exact hsol.viGap_le.trans_lt (half_lt_self hδ)

end ConvergenceAndComplexity

/-! ### Counterexamples to Literal Source Bounds on `EuclideanSpace ℝ (Fin 1)` -/

private lemma isMinOn_half_norm_sq_zero {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q 0 := fun u _ ↦ by
  change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  positivity

private lemma abs_sqrt_sub_sqrt_le_1d {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [show |a - b| = b - a by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)],
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))]
  refine Real.le_sqrt_of_sq_le ?_
  have hprod : 0 ≤ Real.sqrt a * (Real.sqrt b - Real.sqrt a) :=
    mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
  nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]

section Counterexamples1D

private noncomputable def e1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t

private lemma single_zero_apply (t : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) t : EuclideanSpace ℝ (Fin 1)) 0 = t := by simp

private lemma e1_apply (t : ℝ) : e1 t 0 = t := single_zero_apply t

private lemma eq_e1_apply (x : EuclideanSpace ℝ (Fin 1)) : x = e1 (x 0) := by
  ext i; fin_cases i; simp [e1]

private lemma inner_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_fin1, Real.sqrt_sq_eq_abs]

private lemma isCompact_interval1 {a b : ℝ} :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
  have heq : {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} = e1 '' Set.Icc a b := by
    ext x
    refine ⟨fun hx ↦ ⟨x 0, hx, (eq_e1_apply x).symm⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    rw [Set.mem_ofPred_eq, e1_apply]
    exact Set.mem_Icc.mp ht
  rw [heq]
  refine isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ) |>.comp ?_)
  exact continuous_pi fun i ↦ by fin_cases i; exact continuous_id'

private lemma convex_interval1 {a b : ℝ} :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
  rintro x ⟨hxa, hxb⟩ y ⟨hya, hyb⟩ u v hu hv huv
  change a ≤ (u • x + v • y) 0 ∧ (u • x + v • y) 0 ≤ b
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hxa hu, mul_le_mul_of_nonneg_left hya hv,
      show u * a + v * a = a by rw [← add_mul, huv, one_mul]]
  · linarith [mul_le_mul_of_nonneg_left hxb hu, mul_le_mul_of_nonneg_left hyb hv,
      show u * b + v * b = b by rw [← add_mul, huv, one_mul]]

private lemma isDiameterBounded_interval1 {a b : ℝ} :
    IsDiameterBounded {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} (b - a) := by
  rw [isDiameterBounded_iff]
  rintro x ⟨hxa, hxb⟩ y ⟨hya, hyb⟩
  rw [norm_fin1, PiLp.sub_apply]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma isMonotoneOn_single1 {a b : ℝ} (f : ℝ → ℝ) (hf : MonotoneOn f (Set.Icc a b)) :
    IsMonotoneOn {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b}
      (fun x ↦ EuclideanSpace.single 0 (f (x 0))) := by
  rw [isMonotoneOn_iff]
  intro x hx y hy
  rw [inner_fin1, PiLp.sub_apply, PiLp.sub_apply, single_zero_apply, single_zero_apply]
  rcases le_total (y 0) (x 0) with hle | hle
  · exact mul_nonneg (sub_nonneg.mpr (hf hy hx hle)) (sub_nonneg.mpr hle)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hx hy hle)) (sub_nonpos.mpr hle)

private lemma isHolderOn_single1 {a b ν Lν : ℝ} (f : ℝ → ℝ)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hLν : 0 ≤ Lν)
    (hf : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |f s - f t| ≤ Lν * |s - t| ^ ν) :
    IsHolderOn {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} ν Lν
      (fun x ↦ EuclideanSpace.single 0 (f (x 0))) := by
  rw [isHolderOn_iff]
  refine ⟨hν₀, hν₁, hLν, fun x hx y hy ↦ ?_⟩
  rw [norm_fin1, norm_fin1, PiLp.sub_apply, PiLp.sub_apply, single_zero_apply, single_zero_apply]
  exact hf (x 0) hx (y 0) hy

private lemma proxMin_interval1 {a b v z L : ℝ} (hab : a ≤ b) (hL : 0 < L) :
    proxMin {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} (e1 v) (e1 z) L =
      e1 (max a (min b (z - v / L))) := by
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | a ≤ x 0 ∧ x 0 ≤ b}
  let tStar : ℝ := max a (min b (z - v / L))
  have ht_mem : e1 tStar ∈ Q := by
    change a ≤ (e1 tStar) 0 ∧ (e1 tStar) 0 ≤ b
    rw [e1_apply]
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  refine proxMin_eq_of_isMinOn (w := e1 z) convex_interval1 hL ht_mem fun x ⟨hxa, hxb⟩ ↦ ?_
  change proxSubproblemObj (e1 v) (e1 z) (e1 z) L (e1 tStar) ≤
    proxSubproblemObj (e1 v) (e1 z) (e1 z) L x
  rw [proxSubproblemObj_apply, proxSubproblemObj_apply, inner_fin1, inner_fin1, norm_sq_fin1,
    norm_sq_fin1]
  simp only [PiLp.sub_apply, e1_apply]
  set t : ℝ := x 0
  have hid : (v * (t - z) + L / 2 * (z - t) ^ 2) -
      (v * (tStar - z) + L / 2 * (z - tStar) ^ 2) =
      (L / 2) * (t - tStar) ^ 2 + (v + L * (tStar - z)) * (t - tStar) := by ring
  have hcross : 0 ≤ (v + L * (tStar - z)) * (t - tStar) := by
    rcases le_or_gt (z - v / L) a with hleft | hmid
    · rw [show tStar = a from max_eq_left ((min_le_right b _).trans hleft)]
      have hm := mul_le_mul_of_nonneg_left hleft hL.le
      have hsimpl : L * (z - v / L) = L * z - v := by field_simp [hL.ne']
      exact mul_nonneg (by linarith) (sub_nonneg.mpr hxa)
    · rcases le_or_gt b (z - v / L) with hright | hinside
      · rw [show tStar = b by dsimp only [tStar]; rw [min_eq_left hright, max_eq_right hab]]
        have hm := mul_le_mul_of_nonneg_left hright hL.le
        have hsimpl : L * (z - v / L) = L * z - v := by field_simp [hL.ne']
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hxb)
      · rw [show tStar = z - v / L by
          dsimp only [tStar]; rw [min_eq_right hinside.le, max_eq_right hmid.le],
          show v + L * (z - v / L - z) = 0 by field_simp [hL.ne']; ring, zero_mul]
  linarith [ (by positivity : 0 ≤ (L / 2) * (t - tStar) ^ 2) ]

private lemma abs_rpow_sub_rpow_le_of_le_one {a b ν : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) :
    |a ^ ν - b ^ ν| ≤ |a - b| ^ ν := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have hab_diff : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab hν₀.le)),
    abs_sub_comm a b, abs_of_nonneg hab_diff]
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha0 : a = 0 := le_antisymm hab ha; subst ha0; simp [Real.zero_rpow hν₀.ne']
  · have hunit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ t ^ ν := fun t ht0 ht1 ↦ by
      rcases ht0.eq_or_lt with rfl | ht_pos
      · simp [Real.zero_rpow hν₀.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hν₁
    have hu := hunit (a / b) (div_nonneg ha hb_pos.le) ((div_le_one hb_pos).mpr hab)
    have hv := hunit ((b - a) / b) (div_nonneg hab_diff hb_pos.le)
      ((div_le_one hb_pos).mpr (by linarith))
    rw [Real.div_rpow ha hb_pos.le] at hu
    rw [Real.div_rpow hab_diff hb_pos.le] at hv
    have hbν_pos : 0 < b ^ ν := Real.rpow_pos_of_pos hb_pos ν
    have hsum : 1 ≤ (a ^ ν + (b - a) ^ ν) / b ^ ν := by
      rw [add_div]; linarith [show a / b + (b - a) / b = 1 by field_simp [hb_pos.ne']; ring]
    linarith [(le_div_iff₀ hbν_pos).mp hsum]

/-- One-dimensional counterexample to the unshifted step-size bound
`L_{k+1} ≤ (8 k / D^2)^{(1 - ν) / 2} Lν`: on `Q = [0, 1] ⊆ ℝ^1` with `D = 1`, `z₀ = 0`
minimizing `(1 / 2) ‖u‖^2` on `Q`, `ν = 1 / 2 ∈ (0, 1)`, `Lν = 1`, and the strictly monotone
`(1/2, 1)`-Hölder operator `g(x) = 10 + √(max 0 x_0)`, every standing and local hypothesis holds
while the bound without `+ ‖g(z₀)‖` fails at both `k = 0` and `k = 1`. -/
theorem exists_counterexample_paper_lemma2 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 1))) (D ν Lν : ℝ)
      (z₀ : EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsCompact Q ∧ Convex ℝ Q ∧ Q.Nonempty ∧
      0 < D ∧ IsDiameterBounded Q D ∧
      z₀ ∈ Q ∧ IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q z₀ ∧
      0 < ν ∧ ν < 1 ∧ IsMonotoneOn Q g ∧ IsHolderOn Q ν Lν g ∧ ContinuousOn g Q ∧
      ¬ (umpL Q g D z₀ (0 + 1) ≤ (8 * (0 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν) ∧
      ¬ (umpL Q g D z₀ (1 + 1) ≤ (8 * (1 : ℝ) / D ^ 2) ^ ((1 - ν) / 2) * Lν) := by
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let f : ℝ → ℝ := fun s ↦ 10 + Real.sqrt (max 0 s)
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ EuclideanSpace.single 0 (f (x 0))
  have hz₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Q := by simp [Q]
  have hD_bdd : IsDiameterBounded Q 1 := by
    simpa only [sub_zero] using isDiameterBounded_interval1 (a := 0) (b := 1)
  have hg_mono : IsMonotoneOn Q g :=
    isMonotoneOn_single1 f fun _ _ _ _ hle ↦
      add_le_add_right (Real.sqrt_le_sqrt (max_le_max_left 0 hle)) 10
  have hg_hol : IsHolderOn Q (1 / 2) 1 g := by
    refine isHolderOn_single1 f (by norm_num) (by norm_num) (by norm_num) fun s hs t ht ↦ ?_
    dsimp only [f]
    rw [max_eq_right hs.1, max_eq_right ht.1, ← Real.sqrt_eq_rpow, one_mul,
      show |10 + Real.sqrt s - (10 + Real.sqrt t)| = |Real.sqrt s - Real.sqrt t| by ring_nf]
    exact abs_sqrt_sub_sqrt_le_1d hs.1 ht.1
  have hgz₀ : ‖g 0‖ = 10 := by
    rw [norm_fin1]
    simp only [g, f, PiLp.zero_apply, max_self, Real.sqrt_zero, add_zero, single_zero_apply]
    norm_num
  have hL1_ge : (10 : ℝ) ≤ umpL Q g 1 0 (0 + 1) :=
    hgz₀.symm.le.trans (norm_gz₀_le_umpL Q g 1 0 (0 + 1))
  have hL2_ge : (10 : ℝ) ≤ umpL Q g 1 0 (1 + 1) :=
    hgz₀.symm.le.trans (norm_gz₀_le_umpL Q g 1 0 (1 + 1))
  have hnot0 : ¬ (umpL Q g 1 0 (0 + 1) ≤
      (8 * (0 : ℝ) / (1 : ℝ) ^ 2) ^ ((1 - (1 / 2 : ℝ)) / 2) * 1) := by
    intro hle
    rw [mul_zero, zero_div, Real.zero_rpow (by norm_num), zero_mul] at hle
    linarith
  have hnot1 : ¬ (umpL Q g 1 0 (1 + 1) ≤
      (8 * (1 : ℝ) / (1 : ℝ) ^ 2) ^ ((1 - (1 / 2 : ℝ)) / 2) * 1) := by
    intro hle
    rw [show (8 * (1 : ℝ) / (1 : ℝ) ^ 2) ^ ((1 - (1 / 2 : ℝ)) / 2) * 1 =
      (8 : ℝ) ^ (1 / 4 : ℝ) by norm_num] at hle
    have h10_le := Real.rpow_le_rpow (by norm_num) (hL2_ge.trans hle) (by norm_num : (0 : ℝ) ≤ 4)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)] at h10_le
    norm_num at h10_le
  exact ⟨Q, 1, 1 / 2, 1, 0, g, isCompact_interval1, convex_interval1, ⟨0, hz₀⟩, zero_lt_one,
    hD_bdd, hz₀, isMinOn_half_norm_sq_zero Q, by norm_num, by norm_num, hg_mono, hg_hol,
    hg_hol.continuousOn_of_pos (by norm_num), hnot0, hnot1⟩

/-- One-dimensional counterexample to the intermediate inequality `R ≥ D^2 / 2` in the step-size
derivation and to a unit-prefactor `(8 (k + 1) / D^2)^{(1 - ν) / 2} Lν + ‖g(z₀)‖` bound: on
`Q = [0, 1] ⊆ ℝ^1` with `D = 1`, `z₀ = 0`, `ν = 9 / 10 ∈ (0, 1)`, `Lν = 100`, and
`g(x) = -1 / 10 + 100 * max 0 x_0 ^ (9 / 10)`, the first step enters the active branch
`umpL ... 0 < umpL ... 1`, achieves
`D^2 + ‖z₀ - z_1‖^2 - ‖z₀ - w_0‖^2 - ‖z_1 - w_0‖^2 = -1 < 0`, and satisfies
`umpL ... 2 > (8 * 2 / D^2)^{(1 - ν) / 2} * Lν + ‖g(z₀)‖`. -/
theorem exists_R_neg_in_paper_lemma2_proof :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 1))) (D ν Lν : ℝ)
      (z₀ : EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsCompact Q ∧ Convex ℝ Q ∧ Q.Nonempty ∧
      0 < D ∧ IsDiameterBounded Q D ∧
      z₀ ∈ Q ∧ IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q z₀ ∧
      0 < ν ∧ ν < 1 ∧ IsMonotoneOn Q g ∧ IsHolderOn Q ν Lν g ∧ ContinuousOn g Q ∧
      umpL Q g D z₀ 0 < umpL Q g D z₀ 1 ∧
      D ^ 2 + ‖z₀ - umpZ Q g D z₀ 1‖ ^ 2 - ‖z₀ - umpW Q g D z₀ 0‖ ^ 2 -
        ‖umpZ Q g D z₀ 1 - umpW Q g D z₀ 0‖ ^ 2 < 0 ∧
      ¬ (umpL Q g D z₀ 2 ≤ (8 * 2 / D ^ 2) ^ ((1 - ν) / 2) * Lν + ‖g z₀‖) := by
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let f : ℝ → ℝ := fun s ↦ -1 / 10 + 100 * max 0 s ^ (9 / 10 : ℝ)
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ EuclideanSpace.single 0 (f (x 0))
  have hz₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Q := by simp [Q]
  have hD_bdd : IsDiameterBounded Q 1 := by
    simpa only [sub_zero] using isDiameterBounded_interval1 (a := 0) (b := 1)
  have hg_mono : IsMonotoneOn Q g := by
    refine isMonotoneOn_single1 f fun s hs t ht hle ↦ ?_
    dsimp only [f]
    rw [max_eq_right hs.1, max_eq_right ht.1]
    linarith [Real.rpow_le_rpow hs.1 hle (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  have hg_hol : IsHolderOn Q (9 / 10) 100 g := by
    refine isHolderOn_single1 f (by norm_num) (by norm_num) (by norm_num) fun s hs t ht ↦ ?_
    dsimp only [f]
    rw [max_eq_right hs.1, max_eq_right ht.1,
      show -1 / 10 + 100 * s ^ (9 / 10 : ℝ) - (-1 / 10 + 100 * t ^ (9 / 10 : ℝ)) =
        (100 : ℝ) * (s ^ (9 / 10 : ℝ) - t ^ (9 / 10 : ℝ)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
    exact mul_le_mul_of_nonneg_left
      (abs_rpow_sub_rpow_le_of_le_one hs.1 ht.1 (by norm_num) (by norm_num)) (by norm_num)
  have hgz₀_eq : g 0 = e1 (-1 / 10) := by
    ext i; fin_cases i; simp [g, f, e1, Real.zero_rpow (by norm_num : (9 / 10 : ℝ) ≠ 0)]
  have hL₀ : ‖g 0‖ = 1 / 10 := by rw [hgz₀_eq, norm_fin1, e1_apply]; norm_num
  have hz₀_e1 : (0 : EuclideanSpace ℝ (Fin 1)) = e1 0 := eq_e1_apply 0
  have hw₀ : umpW Q g 1 0 0 = e1 1 := by
    rw [umpW_zero, hL₀, hgz₀_eq, hz₀_e1,
      proxMin_interval1 (a := 0) (b := 1) zero_le_one (by norm_num)]
    congr 1; norm_num
  have hgw₀ : g (e1 1) = e1 (999 / 10) := by
    ext i; fin_cases i
    change (EuclideanSpace.single 0 (f ((e1 1) 0)) : EuclideanSpace ℝ (Fin 1)) 0 =
      (e1 (999 / 10)) 0
    rw [single_zero_apply, e1_apply, e1_apply]
    dsimp only [f]
    rw [max_eq_right zero_le_one, Real.one_rpow]; norm_num
  have hz₁ : umpZ Q g 1 0 1 = 0 := by
    change umpZ Q g 1 0 (0 + 1) = 0
    rw [umpZ_succ, umpZ_zero, umpL_zero, hw₀, hgw₀, hL₀]
    nth_rw 1 [hz₀_e1]
    rw [proxMin_interval1 (a := 0) (b := 1) zero_le_one (by norm_num), hz₀_e1]
    congr 1; norm_num
  have hL₁ : umpL Q g 1 0 1 = 1999 / 10 := by
    change umpL Q g 1 0 (0 + 1) = 1999 / 10
    rw [umpL_succ, umpL_zero, umpZ_zero, hw₀, hgw₀, hz₁, hL₀, umpNextL_def, inner_fin1, sub_zero,
      sub_self, norm_zero, e1_apply, e1_apply]
    norm_num
  have hL_lt : umpL Q g 1 0 0 < umpL Q g 1 0 1 := by rw [umpL_zero, hL₀, hL₁]; norm_num
  have hR_neg : (1 : ℝ) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 1)) - umpZ Q g 1 0 1‖ ^ 2 -
      ‖(0 : EuclideanSpace ℝ (Fin 1)) - umpW Q g 1 0 0‖ ^ 2 -
      ‖umpZ Q g 1 0 1 - umpW Q g 1 0 0‖ ^ 2 < 0 := by
    rw [hz₁, hw₀, sub_self, norm_zero, zero_sub, norm_neg, norm_sq_fin1, e1_apply]; norm_num
  have hnot_L₂ : ¬ (umpL Q g 1 0 2 ≤
      (8 * 2 / (1 : ℝ) ^ 2) ^ ((1 - (9 / 10 : ℝ)) / 2) * 100 + ‖g 0‖) := by
    intro hle
    have hL₂_ge : (1999 / 10 : ℝ) ≤ umpL Q g 1 0 2 :=
      hL₁.symm.le.trans (umpL_mono Q g 1 0 (by decide : 1 ≤ 2))
    have h16_lt : (16 : ℝ) ^ (1 / 20 : ℝ) < 3 / 2 := by
      by_contra hge; push Not at hge
      have hp := Real.rpow_le_rpow (by norm_num) hge (by norm_num : (0 : ℝ) ≤ 20)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)] at hp; norm_num at hp
    rw [hL₀, show (8 * 2 / (1 : ℝ) ^ 2) ^ ((1 - (9 / 10 : ℝ)) / 2) * 100 + 1 / 10 =
      (16 : ℝ) ^ (1 / 20 : ℝ) * 100 + 1 / 10 by norm_num] at hle
    linarith
  exact ⟨Q, 1, 9 / 10, 100, 0, g, isCompact_interval1, convex_interval1, ⟨0, hz₀⟩, zero_lt_one,
    hD_bdd, hz₀, isMinOn_half_norm_sq_zero Q, by norm_num, by norm_num, hg_mono, hg_hol,
    hg_hol.continuousOn_of_pos (by norm_num), hL_lt, hR_neg, hnot_L₂⟩

/-- One-dimensional counterexample to the unshifted ergodic gap bound
`Gap(wHat) ≤ 16 Lν D^{1 + ν} / (8 k)^{(1 + ν) / 2}`: on `Q = [-10, 0] ⊆ ℝ^1` with `D = 10`,
`z₀ = 0` minimizing `(1 / 2) ‖u‖^2` on `Q`, `ν = 1 / 2 ∈ (0, 1)`, `Lν = 1 / 100`, and
`g(x) = 1 + (1 / 100) √(max 0 (x_0 + 10))`, at `k = 1` every standing and local hypothesis holds
while the bound without the initial-scale term `+ 2 D^2 ‖g(z₀)‖ / (k + 1)` fails both for the
unnormalized sum `((1 : ℝ)⁻¹) • ∑_{i = 0}^1 w_i` and for the normalized ergodic average
`umpAvg Q g D z₀ 1 ∈ Q`. -/
theorem exists_counterexample_paper_theorem1 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 1))) (D ν Lν : ℝ)
      (z₀ : EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsCompact Q ∧ Convex ℝ Q ∧ Q.Nonempty ∧
      0 < D ∧ IsDiameterBounded Q D ∧
      z₀ ∈ Q ∧ IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q z₀ ∧
      0 < ν ∧ ν < 1 ∧ IsMonotoneOn Q g ∧ IsHolderOn Q ν Lν g ∧ ContinuousOn g Q ∧
      ¬ (viGap Q g (((1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (1 + 1), umpW Q g D z₀ i) ≤
        16 * Lν * D ^ (1 + ν) / (8 * (1 : ℝ)) ^ ((1 + ν) / 2)) ∧
      ¬ (viGap Q g (umpAvg Q g D z₀ 1) ≤
        16 * Lν * D ^ (1 + ν) / (8 * (1 : ℝ)) ^ ((1 + ν) / 2)) := by
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {x | -10 ≤ x 0 ∧ x 0 ≤ 0}
  let f : ℝ → ℝ := fun s ↦ 1 + (1 / 100) * Real.sqrt (max 0 (s + 10))
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ EuclideanSpace.single 0 (f (x 0))
  have hQ_comp : IsCompact Q := isCompact_interval1
  have hQ_conv : Convex ℝ Q := convex_interval1
  have hz₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Q := by simp [Q]
  have hD_bdd : IsDiameterBounded Q 10 := by
    simpa only [show (0 : ℝ) - -10 = 10 by norm_num] using
      isDiameterBounded_interval1 (a := -10) (b := 0)
  have hg_mono : IsMonotoneOn Q g := by
    refine isMonotoneOn_single1 f fun s _ t _ hle ↦ ?_
    dsimp only [f]
    linarith [Real.sqrt_le_sqrt (max_le_max_left 0 (by linarith : s + 10 ≤ t + 10))]
  have hg_hol : IsHolderOn Q (1 / 2) (1 / 100) g := by
    refine isHolderOn_single1 f (by norm_num) (by norm_num) (by norm_num) fun s hs t ht ↦ ?_
    dsimp only [f]
    rw [max_eq_right (by linarith [hs.1]), max_eq_right (by linarith [ht.1]), ← Real.sqrt_eq_rpow,
      show 1 + 1 / 100 * Real.sqrt (s + 10) - (1 + 1 / 100 * Real.sqrt (t + 10)) =
        (1 / 100 : ℝ) * (Real.sqrt (s + 10) - Real.sqrt (t + 10)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    have hdiff : |(s + 10) - (t + 10)| = |s - t| := by ring_nf
    exact mul_le_mul_of_nonneg_left
      (hdiff ▸ abs_sqrt_sub_sqrt_le_1d (by linarith [hs.1]) (by linarith [ht.1])) (by norm_num)
  set γ₀ : ℝ := 1 + (1 / 100) * Real.sqrt 10
  have hγ₀_pos : 0 < γ₀ := by positivity
  have hL₀_eq : ‖g 0‖ = γ₀ := by
    rw [norm_fin1]
    change |(EuclideanSpace.single 0 (f ((0 : EuclideanSpace ℝ (Fin 1)) 0)) :
      EuclideanSpace ℝ (Fin 1)) 0| = γ₀
    rw [single_zero_apply, PiLp.zero_apply]
    dsimp only [f]
    rw [zero_add, max_eq_right (by norm_num : (0 : ℝ) ≤ 10)]
    exact abs_of_pos hγ₀_pos
  have hg_bounds : ∀ x ∈ Q, 0 < (g x) 0 ∧ (g x) 0 ≤ γ₀ := fun x ⟨hx0, hx1⟩ ↦ by
    change 0 < (EuclideanSpace.single 0 (f (x 0)) : EuclideanSpace ℝ (Fin 1)) 0 ∧
      (EuclideanSpace.single 0 (f (x 0)) : EuclideanSpace ℝ (Fin 1)) 0 ≤ γ₀
    rw [single_zero_apply]
    dsimp only [f]
    rw [max_eq_right (by linarith)]
    exact ⟨by positivity, by dsimp only [γ₀]; linarith [Real.sqrt_le_sqrt (by linarith :
      x 0 + 10 ≤ 10)]⟩
  have hstep_lb : ∀ (y z : EuclideanSpace ℝ (Fin 1)) (L : ℝ),
      y ∈ Q → z ∈ Q → γ₀ ≤ L → -1 ≤ z 0 → z 0 - 1 ≤ (proxMin Q (g y) z L) 0 := by
    intro y z L hy ⟨_, hz_hi⟩ hL hz_lo
    have hL_pos : 0 < L := hγ₀_pos.trans_le hL
    obtain ⟨hgy_pos, hgy_le⟩ := hg_bounds y hy
    have hdiv_pos : 0 ≤ (g y) 0 / L := div_nonneg hgy_pos.le hL_pos.le
    have hdiv_le : (g y) 0 / L ≤ 1 := (div_le_one hL_pos).mpr (hgy_le.trans hL)
    rw [eq_e1_apply (g y), eq_e1_apply z,
      proxMin_interval1 (a := -10) (b := 0) (by norm_num) hL_pos, e1_apply,
      min_eq_right (by linarith)]
    exact (by linarith : z 0 - 1 ≤ z 0 - (g y) 0 / L).trans (le_max_right _ _)
  have hw₀_lb : -1 ≤ (umpW Q g 10 0 0) 0 := by
    simpa using hstep_lb 0 0 (umpL Q g 10 0 0) hz₀ hz₀
      (hL₀_eq.symm.le.trans (norm_gz₀_le_umpL Q g 10 0 0)) (by simp)
  have hz₁_lb : -1 ≤ (umpZ Q g 10 0 1) 0 := by
    change -1 ≤ (umpZ Q g 10 0 (0 + 1)) 0
    rw [umpZ_succ, umpZ_zero]
    simpa using hstep_lb (umpW Q g 10 0 0) 0 (umpL Q g 10 0 0)
      (umpW_mem hQ_comp hQ_conv ⟨0, hz₀⟩ 0) hz₀
      (hL₀_eq.symm.le.trans (norm_gz₀_le_umpL Q g 10 0 0)) (by simp)
  have hw₁_lb : -2 ≤ (umpW Q g 10 0 1) 0 := by
    rw [umpW_eq]
    linarith [hstep_lb (umpZ Q g 10 0 1) (umpZ Q g 10 0 1) (umpL Q g 10 0 1)
      (umpZ_mem hQ_comp hQ_conv hz₀ 1) (umpZ_mem hQ_comp hQ_conv hz₀ 1)
      (hL₀_eq.symm.le.trans (norm_gz₀_le_umpL Q g 10 0 1)) hz₁_lb]
  let u₀ : EuclideanSpace ℝ (Fin 1) := e1 (-10)
  have hu₀_mem : u₀ ∈ Q := by change -10 ≤ u₀ 0 ∧ u₀ 0 ≤ 0; simp [u₀, e1]
  have hgu₀ : (g u₀) 0 = 1 := by
    change (EuclideanSpace.single 0 (f (u₀ 0)) : EuclideanSpace ℝ (Fin 1)) 0 = 1
    rw [single_zero_apply]; simp [f, u₀, e1]
  have hrhs_lt : 16 * (1 / 100 : ℝ) * (10 : ℝ) ^ (1 + (1 / 2 : ℝ)) /
      (8 * (1 : ℝ)) ^ ((1 + (1 / 2 : ℝ)) / 2) < 2 := by
    have h10_lt : (10 : ℝ) ^ (3 / 2 : ℝ) < 32 := by
      by_contra hge; push Not at hge
      have hp := Real.rpow_le_rpow (by norm_num) hge (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)] at hp; norm_num at hp
    have h8_gt : (4 : ℝ) < (8 : ℝ) ^ (3 / 4 : ℝ) := by
      by_contra hle; push Not at hle
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hle
        (by norm_num : (0 : ℝ) ≤ 4)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)] at hp; norm_num at hp
    rw [show 16 * (1 / 100 : ℝ) * (10 : ℝ) ^ (1 + (1 / 2 : ℝ)) /
        (8 * (1 : ℝ)) ^ ((1 + (1 / 2 : ℝ)) / 2) =
        (4 / 25 : ℝ) * (10 : ℝ) ^ (3 / 2 : ℝ) / (8 : ℝ) ^ (3 / 4 : ℝ) by norm_num,
      div_lt_iff₀ (by linarith)]
    nlinarith
  set wHatLit : EuclideanSpace ℝ (Fin 1) :=
    ((1 : ℝ)⁻¹) • ∑ i ∈ Finset.range (1 + 1), umpW Q g 10 0 i
  have hgap_lit : (7 : ℝ) ≤ viGap Q g wHatLit := by
    have hle := inner_le_viGap hu₀_mem (bddAbove_viGap_image_of_isHolderOn hQ_comp hg_hol wHatLit)
    rw [inner_fin1, hgu₀, one_mul, PiLp.sub_apply] at hle
    have hwHat_coord : wHatLit 0 = (umpW Q g 10 0 0) 0 + (umpW Q g 10 0 1) 0 := by
      simp [wHatLit, Finset.sum_range_succ]
    linarith [show u₀ 0 = -10 by simp [u₀, e1]]
  have hgap_avg : (17 / 2 : ℝ) ≤ viGap Q g (umpAvg Q g 10 0 1) := by
    have hle := inner_le_viGap hu₀_mem
      (bddAbove_viGap_image_of_isHolderOn hQ_comp hg_hol (umpAvg Q g 10 0 1))
    rw [inner_fin1, hgu₀, one_mul, PiLp.sub_apply] at hle
    have havg_coord : (umpAvg Q g 10 0 1) 0 =
        (1 / 2 : ℝ) * ((umpW Q g 10 0 0) 0 + (umpW Q g 10 0 1) 0) := by
      simp only [umpAvg_eq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; norm_num
    linarith [show u₀ 0 = -10 by simp [u₀, e1]]
  exact ⟨Q, 10, 1 / 2, 1 / 100, 0, g, hQ_comp, hQ_conv, ⟨0, hz₀⟩, by norm_num, hD_bdd, hz₀,
    isMinOn_half_norm_sq_zero Q, by norm_num, by norm_num, hg_mono, hg_hol,
    hg_hol.continuousOn_of_pos (by norm_num),
    fun h ↦ by dsimp only [wHatLit] at hgap_lit; linarith, by linarith⟩

end Counterexamples1D

/-! ### Two-Dimensional Intended-Domain Joint Non-Vacuity Witness -/

section WitnessFin2

private noncomputable def detWitnessOpFin2 (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt (x 0 + 1) - x 1, x 0]

/-- Joint intended-domain non-vacuity witness on the closed unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` (`D = 2 > 0`) with the genuinely
two-dimensional non-Lipschitz `(1/2, 3)`-Hölder plus skew-symmetric monotone operator
`g(x_0, x_1) = (√(x_0 + 1) - x_1, x_0)` and initial anchor `z₀ = 0`, verifying simultaneously:
all domain and operator hypotheses of `ump_viGap_rate`, `g z₀ ≠ 0`, `z₀ ≠ xStar` for a variational
inequality solution `xStar`, the explicit `(k + 1)`-iterate convergence rate, and achievement of
`IsApproxVISolution` for every accuracy `ε > 0`. -/
theorem exists_deterministicUMP_witness_fin2 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (D ν Lν : ℝ)
      (z₀ : EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      Q = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsCompact Q ∧ Convex ℝ Q ∧ Q.Nonempty ∧
      0 < D ∧ IsDiameterBounded Q D ∧
      z₀ ∈ Q ∧ IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) Q z₀ ∧ g z₀ ≠ 0 ∧
      0 < ν ∧ ν < 1 ∧ IsMonotoneOn Q g ∧ IsHolderOn Q ν Lν g ∧
      (∀ L : ℝ, ¬ IsHolderOn Q 1 L g) ∧
      (∃ xStar, IsMintyVISolution Q g xStar ∧ IsStampacchiaVISolution Q g xStar ∧ z₀ ≠ xStar) ∧
      (∀ k : ℕ, viGap Q g (umpAvg Q g D z₀ k) ≤
        8 * Lν * D ^ (1 + ν) / (k + 1 : ℝ) ^ ((1 + ν) / 2) +
          2 * D ^ 2 * ‖g z₀‖ / (k + 1 : ℝ)) ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, IsApproxVISolution Q g ε (umpAvg Q g D z₀ k)) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 1
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 1
  have hz₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q := Metric.mem_closedBall_self zero_le_one
  have hD_bdd : IsDiameterBounded Q 2 := by
    rw [isDiameterBounded_iff]
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    linarith [norm_sub_le x y]
  have hgz₀_ne : detWitnessOpFin2 0 ≠ 0 := fun h0 ↦ by
    have hc : (detWitnessOpFin2 0) 0 = 0 := by rw [h0]; simp
    simp [detWitnessOpFin2] at hc
  let yNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hyNeg_Q : yNeg ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, yNeg]
  have hg_mono : IsMonotoneOn Q detWitnessOpFin2 := by
    rw [isMonotoneOn_iff]
    intro x _ y _
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, PiLp.sub_apply, detWitnessOpFin2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (x 0 - y 0) * ((Real.sqrt (x 0 + 1) - x 1) - (Real.sqrt (y 0 + 1) - y 1)) +
        (x 1 - y 1) * (x 0 - y 0) =
        (x 0 - y 0) * (Real.sqrt (x 0 + 1) - Real.sqrt (y 0 + 1)) by ring]
    rcases le_total (y 0) (x 0) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.sqrt_le_sqrt (by linarith)))
  have hg_hol : IsHolderOn Q (1 / 2) 3 detWitnessOpFin2 := by
    rw [isHolderOn_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun x hx y hy ↦ ?_⟩
    let r : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.sqrt (x 0 + 1) - Real.sqrt (y 0 + 1), 0]
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(x 1 - y 1), x 0 - y 0]
    have hsplit : detWitnessOpFin2 x - detWitnessOpFin2 y = r + s := by
      ext i; fin_cases i <;> simp [detWitnessOpFin2, r, s]; ring
    have hr_norm : ‖r‖ ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := by
      have hr_sq : ‖r‖ ^ 2 = (Real.sqrt (x 0 + 1) - Real.sqrt (y 0 + 1)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, r]
      rw [← Real.sqrt_sq (norm_nonneg r), hr_sq, Real.sqrt_sq_eq_abs, ← Real.sqrt_eq_rpow]
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      have hx0 : 0 ≤ x 0 + 1 := by
        have h1 : |x 0| ≤ 1 := le_trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0)
          (by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hx)
        linarith [(abs_le.mp h1).1]
      have hy0 : 0 ≤ y 0 + 1 := by
        have h1 : |y 0| ≤ 1 := le_trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0)
          (by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hy)
        linarith [(abs_le.mp h1).1]
      exact (abs_sqrt_sub_sqrt_le_1d hx0 hy0).trans
        ((show |(x 0 + 1) - (y 0 + 1)| = |x 0 - y 0| by ring_nf) ▸ Real.sqrt_le_sqrt hcoord)
    have hs_norm : ‖s‖ ≤ 2 * ‖x - y‖ ^ (1 / 2 : ℝ) := by
      have hs_eq : ‖s‖ = ‖x - y‖ := (sq_eq_sq₀ (norm_nonneg s) (norm_nonneg (x - y))).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, s, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
      rw [hs_eq, ← Real.sqrt_eq_rpow]
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      nlinarith [norm_nonneg (x - y), hD_bdd.norm_sub_le hx hy]
    linarith [hsplit ▸ norm_add_le r s]
  have hg_not_lip : ∀ L : ℝ, ¬ IsHolderOn Q 1 L detWitnessOpFin2 := fun L hL ↦ by
    have hL0 : 0 ≤ L := hL.const_nonneg
    let t : ℝ := 1 / (L + 1) ^ 2
    have ht_pos : 0 < t := by positivity
    have ht_le_one : t ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 + t, 0]
    have hxQ : x ∈ Q := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]; nlinarith
    have hxy_norm : ‖x - yNeg‖ = t := (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp <| by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, x, yNeg]
    have hg_lb : Real.sqrt t ≤ ‖detWitnessOpFin2 x - detWitnessOpFin2 yNeg‖ := by
      simpa [detWitnessOpFin2, x, yNeg, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)] using
        PiLp.norm_apply_le (detWitnessOpFin2 x - detWitnessOpFin2 yNeg) 0
    have hbound := hL.norm_sub_le hxQ hyNeg_Q
    rw [hxy_norm, Real.rpow_one] at hbound
    have hsqrt_t : Real.sqrt t = 1 / (L + 1) := by
      simp only [t, one_div, Real.sqrt_inv]; rw [Real.sqrt_sq (by linarith : 0 ≤ L + 1)]
    have hmul := mul_le_mul_of_nonneg_left (hsqrt_t ▸ hg_lb.trans hbound) (sq_nonneg (L + 1))
    have hpos : (L + 1) ≠ 0 := by linarith
    linarith [show (L + 1) ^ 2 * (1 / (L + 1)) = L + 1 by field_simp [hpos],
      show (L + 1) ^ 2 * (L * (1 / (L + 1) ^ 2)) = L by field_simp [hpos]]
  obtain ⟨xStar, hxStar_st⟩ := exists_isStampacchiaVISolution ⟨0, hz₀⟩ hQ_comp hQ_conv
    (hg_hol.continuousOn_of_pos (by norm_num))
  have hxStar_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ xStar := by
    rintro rfl; have hvi := hxStar_st.inner_le_zero hyNeg_Q
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      PiLp.sub_apply, PiLp.zero_apply, detWitnessOpFin2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, yNeg] at hvi; norm_num at hvi
  refine ⟨Q, 2, 1 / 2, 3, 0, detWitnessOpFin2, rfl, hQ_comp, hQ_conv, ⟨0, hz₀⟩, by norm_num,
    hD_bdd, hz₀, isMinOn_half_norm_sq_zero Q, hgz₀_ne, by norm_num, by norm_num, hg_mono, hg_hol,
    hg_not_lip, ⟨xStar, hxStar_st.isMintyVISolution hg_mono, hxStar_st, hxStar_ne⟩,
    fun k ↦ ump_viGap_rate hQ_comp hQ_conv hD_bdd (by norm_num) hz₀ hg_mono hg_hol k,
    fun ε hε ↦ exists_ump_isApproxVISolution hQ_comp hQ_conv hD_bdd (by norm_num) hz₀ hg_mono
      hg_hol hε⟩

end WitnessFin2

end Papers.arxiv_2407_17519
