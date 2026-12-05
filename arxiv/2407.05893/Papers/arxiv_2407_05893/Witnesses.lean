module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Dirk A. Lorenz, Emanuele
   Naldi, "A general framework for inexact splitting algorithms with relative errors and
   applications to Chambolle-Pock and Davis-Yin methods", arXiv:2407.05893,
   https://arxiv.org/abs/2407.05893. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2407_05893.ChambollePock
public import Papers.arxiv_2407_05893.DavisYin

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Witnesses and Source Discrepancy Counterexamples for `arXiv:2407.05893`

Concrete infinite-dimensional Hilbert-space witnesses and source-errata counterexamples for
Alves–Lorenz–Naldi (`arXiv:2407.05893`, under standard Lean axioms):

1. **Erratum 1 counterexample (`thm_reduced_HPE_without_surjective_adjoint_counterexample`)**:
   On $D = H = \ell^2(\mathbb{N}, \mathbb{R})$ with $C(z)_n = 2^{-(n+1)} z_n$ (`erratumC`) and
   $A = N_K$ (`erratumA`) for the closed unit cube
   $K = \{u \in \ell^2 \mid \forall n,\ |u_n| \le 1\}$, $C$ is injective, $C^* = C$ fails to be
   surjective, $C C^*$ is an admissible preconditioner of $A$, and the reduced HPE iteration with
   $\lambda_k \equiv 1$, $\sigma = 3/4$ converges strongly (and weakly) to
   $w^* = (2^{-(n+1)})_n$. Yet $w^* \notin \mathrm{zer}(C^* \triangleright A)$ and $C w^*$ has no
   preimage under $C C^* + A$, showing that Theorem 2.7
   requires `Function.Surjective C.adjoint`.
2. **Infinite-dimensional critical-boundary Chambolle–Pock witness
   (`thm_chambolle_pock_critical_boundary_witness`)**:
   On $H_1 = H_2 = \ell^2(\mathbb{N}, \mathbb{R})$ with $(K x)_n = (1 - \frac{1}{n+2}) x_n$
   (`cpBoundaryK`), we have $\|K\| = 1$ without norm attainment (`norm_cpBoundaryK_eq_one`,
   `norm_cpBoundaryK_apply_lt`), and `ChambollePockIter` with $\tau = \theta = 1$,
   $\tau \theta \|K\|^2 = 1$, $\sigma = 1/2$, and strictly positive relative error at step $k = 0$
   satisfies `thm_chambolle_pock_weak_conv`.
3. **Erratum 2 summary (`erratum_chambolle_pock_eckstein_yao_sign`)**:
   On any nontrivial real Hilbert space, Remark 3.3's substitution $w^k = x^k + y^k$ fails while
   the repaired substitution $w^k = x^k - y^k$ yields an exact `EcksteinYaoIter` reduction.
4. **Infinite-dimensional Davis–Yin witness (`thm_davis_yin_l2_witness`)**:
   Instantiation of `exists_nontrivial_inexactDavisYinIter_witness` on
   $\ell^2(\mathbb{N}, \mathbb{R})$.

## Source correspondence

- Section 2: `erratumC`, `erratumA`, `erratumW`, `erratumZ`,
  `erratumUTilde`, `erratumWStar`, `thm_reduced_HPE_without_surjective_adjoint_counterexample`.
- Section 3.2 (Algorithm 3 `\label{alg:HPE_CP}`, weak convergence at $\tau\theta\|K\|^2 = 1$):
  `cpBoundaryK`, `norm_cpBoundaryK_eq_one`, `norm_cpBoundaryK_apply_lt`,
  `chambollePockIter_cpBoundaryK`, `thm_chambolle_pock_critical_boundary_witness`.
- Section 3.2, Remark 3.3 (line 927 of `main.tex`): `erratum_chambolle_pock_eckstein_yao_sign`.
- Section 3.3: `thm_davis_yin_l2_witness`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal ENNReal lp

namespace Papers.arxiv_2407_05893

/-- The real sequence Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-! ### Sequence Hilbert Space Helpers -/

section L2Helpers

private lemma l2_mem_of_summable_sq {f : ℕ → ℝ} (hf : Summable (fun n : ℕ ↦ f n ^ 2)) :
    Memℓp f 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simpa [h2, Real.norm_eq_abs, sq_abs] using hf

private lemma l2_summable_sq (x : L2) : Summable (fun n : ℕ ↦ x n ^ 2) := by
  have h := (lp.memℓp x).summable (p := 2) (by norm_num)
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simpa [h2, Real.norm_eq_abs, sq_abs] using h

private lemma l2_norm_sq (x : L2) : ‖x‖ ^ 2 = ∑' n : ℕ, x n ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simpa [h2, Real.norm_eq_abs, sq_abs] using h

private lemma l2_inner_eq_tsum (x y : L2) : ⟪x, y⟫_ℝ = ∑' n : ℕ, x n * y n := by
  rw [lp.inner_eq_tsum]
  congr 1
  ext n
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_comm (y n) (x n)

private lemma l2_not_all_one (u : L2) : ¬ (∀ n : ℕ, u n = 1) := by
  intro hall
  have hs : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa [hall] using l2_summable_sq u
  have h0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hs.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- Construct a bounded diagonal linear operator $x \mapsto (d_n x_n)_n$ on `L2` from a
uniformly bounded multiplier sequence $|d_n| \le B$. -/
noncomputable def l2DiagCLM (d : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hd : ∀ n : ℕ, |d n| ≤ B) : L2 →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ d n * x n, by
        refine Memℓp.mono ((lp.memℓp x).norm.const_mul B) fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hd n) (abs_nonneg _)⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ mul_add (d n) (x n) (y n))
      map_smul' := fun c x ↦ lp.ext (funext fun n ↦ by
        change d n * (c * x n) = c * (d n * x n)
        ring) }
    B
    fun x ↦ by
      have hmem : Memℓp (fun n ↦ d n * x n) 2 := by
        refine Memℓp.mono ((lp.memℓp x).norm.const_mul B) fun n ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hd n) (abs_nonneg _)
      have hmono : ‖(⟨fun n ↦ d n * x n, hmem⟩ : L2)‖ ≤ ‖B • x‖ := by
        refine lp.norm_mono (by norm_num) fun n ↦ ?_
        change |d n * x n| ≤ |B * x n|
        rw [abs_mul, abs_mul, abs_of_nonneg hB]
        exact mul_le_mul_of_nonneg_right (hd n) (abs_nonneg _)
      calc ‖(⟨fun n ↦ d n * x n, hmem⟩ : L2)‖ ≤ ‖B • x‖ := hmono
        _ = |B| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = B * ‖x‖ := by rw [abs_of_nonneg hB]

/-- Coordinate evaluation formula for `l2DiagCLM`. -/
@[simp, grind =]
theorem l2DiagCLM_apply (d : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hd : ∀ n : ℕ, |d n| ≤ B) (x : L2) (n : ℕ) :
    (l2DiagCLM d B hB hd x) n = d n * x n := rfl

/-- Any real diagonal operator `l2DiagCLM` on `L2` is self-adjoint. -/
theorem l2DiagCLM_adjoint (d : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hd : ∀ n : ℕ, |d n| ≤ B) :
    (l2DiagCLM d B hB hd).adjoint = l2DiagCLM d B hB hd := by
  ext1 x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, l2_inner_eq_tsum, l2_inner_eq_tsum]
  congr 1
  ext n
  simp only [l2DiagCLM_apply]
  ring

private lemma summable_quarter_pow : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma tsum_quarter_pow : (∑' n : ℕ, (1 / 4 : ℝ) ^ n) = 4 / 3 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma tsum_tail_quarter (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then (1 / 4 : ℝ) ^ (n + 1) else 0) = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ N := by
  have hbase : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) := by
    simpa [pow_succ'] using summable_quarter_pow.mul_left (1 / 4 : ℝ)
  have hs : Summable (fun n : ℕ ↦ if N ≤ n then (1 / 4 : ℝ) ^ (n + 1) else 0) :=
    hbase.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hsplit := hs.sum_add_tsum_nat_add N
  have hzero : (∑ i ∈ Finset.range N, if N ≤ i then (1 / 4 : ℝ) ^ (i + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi))
  rw [hzero, zero_add] at hsplit
  rw [← hsplit]
  have hshift : (fun i : ℕ ↦ if N ≤ i + N then (1 / 4 : ℝ) ^ (i + N + 1) else 0) =
      fun i : ℕ ↦ (1 / 4 : ℝ) ^ (N + 1) * (1 / 4 : ℝ) ^ i := by
    ext i
    rw [ite_eq_left (Nat.le_add_left N i)]
    ring
  rw [hshift, tsum_mul_left, tsum_quarter_pow, pow_succ]
  ring

end L2Helpers

/-! ### Witness 1: Erratum 1 Counterexample (Omitted Surjectivity of `C.adjoint`) -/

section ErratumOne

/-- Coordinate weights $2^{-(n+1)}$ for the non-surjective-adjoint counterexample operator
`erratumC`. -/
noncomputable def erratumWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

/-- Definitional unfolding of `erratumWeight`. -/
theorem erratumWeight_def (n : ℕ) : erratumWeight n = (1 / 2 : ℝ) ^ (n + 1) := rfl

private lemma erratumWeight_pos (n : ℕ) : 0 < erratumWeight n := by
  rw [erratumWeight_def]; positivity

/-- Bound `|erratumWeight n| ≤ 1` for all `n : ℕ`. -/
theorem abs_erratumWeight_le_one (n : ℕ) : |erratumWeight n| ≤ 1 := by
  rw [erratumWeight_def, abs_of_pos (by positivity)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma erratumWeight_sq (n : ℕ) : erratumWeight n ^ 2 = (1 / 4 : ℝ) ^ (n + 1) := by
  rw [erratumWeight_def, ← pow_mul, mul_comm (n + 1) 2, pow_mul]
  norm_num

/-- Square-summability of `erratumWeight` in `L2`. -/
theorem memLp_erratumWeight : Memℓp erratumWeight 2 := by
  refine l2_mem_of_summable_sq ?_
  have hs : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) := by
    simpa [pow_succ'] using summable_quarter_pow.mul_left (1 / 4 : ℝ)
  simpa [erratumWeight_sq] using hs

/-- Bounded self-adjoint injective diagonal operator $C : \ell^2 \to_L \ell^2$,
$(C z)_n = 2^{-(n+1)} z_n$, whose adjoint $C^* = C$ fails to be surjective. -/
noncomputable def erratumC : L2 →L[ℝ] L2 :=
  l2DiagCLM erratumWeight 1 zero_le_one abs_erratumWeight_le_one

/-- Coordinate evaluation formula for `erratumC`. -/
@[simp, grind =]
theorem erratumC_apply (z : L2) (n : ℕ) : (erratumC z) n = erratumWeight n * z n := rfl

/-- `erratumC` is injective. -/
theorem injective_erratumC : Function.Injective erratumC := by
  intro x y hxy
  ext n
  have hn : erratumWeight n * x n = erratumWeight n * y n := by
    simpa [erratumC_apply] using congrArg (fun f : L2 ↦ f n) hxy
  exact mul_left_cancel₀ (erratumWeight_pos n).ne' hn

/-- `erratumC` is self-adjoint: `erratumC.adjoint = erratumC`. -/
theorem erratumC_adjoint : erratumC.adjoint = erratumC :=
  l2DiagCLM_adjoint erratumWeight 1 zero_le_one abs_erratumWeight_le_one

/-- Target point $w^* = (2^{-(n+1)})_n \in \ell^2(\mathbb{N}, \mathbb{R})$ outside the range of
`erratumC.adjoint`. -/
noncomputable def erratumWStar : L2 := ⟨erratumWeight, memLp_erratumWeight⟩

/-- Coordinate evaluation formula for `erratumWStar`. -/
@[simp, grind =]
theorem erratumWStar_apply (n : ℕ) : erratumWStar n = erratumWeight n := rfl

/-- `erratumC.adjoint` is not surjective (`erratumWStar` has no preimage in $\ell^2$). -/
theorem not_surjective_erratumC_adjoint : ¬ Function.Surjective erratumC.adjoint := by
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj erratumWStar
  rw [erratumC_adjoint] at hz
  refine l2_not_all_one z fun n ↦ ?_
  have hn : erratumWeight n * z n = erratumWeight n := by
    simpa [erratumC_apply, erratumWStar_apply] using congrArg (fun f : L2 ↦ f n) hz
  have hmul : erratumWeight n * z n = erratumWeight n * 1 := by simpa using hn
  exact mul_left_cancel₀ (erratumWeight_pos n).ne' hmul

/-- The closed unit cube $K = \{u \in \ell^2 \mid \forall n,\ |u_n| \le 1\}$. -/
def erratumK : Set L2 := {u : L2 | ∀ n : ℕ, |u n| ≤ 1}

/-- Definitional unfolding of `erratumK`. -/
theorem erratumK_def : erratumK = {u : L2 | ∀ n : ℕ, |u n| ≤ 1} := rfl

/-- Membership characterization for `erratumK`. -/
@[simp, grind =]
theorem mem_erratumK_iff {u : L2} : u ∈ erratumK ↔ ∀ n : ℕ, |u n| ≤ 1 := Iff.rfl

/-- `0 ∈ erratumK`. -/
theorem zero_mem_erratumK : (0 : L2) ∈ erratumK := fun _ ↦ by simp

/-- `erratumK` is closed in $\ell^2$. -/
theorem isClosed_erratumK : IsClosed erratumK := by
  have heq : erratumK = ⋂ n : ℕ, {u : L2 | |u n| ≤ 1} := by
    ext u; simp [mem_erratumK_iff]
  rw [heq]
  refine isClosed_iInter fun n ↦ ?_
  have hcont : Continuous (fun u : L2 ↦ |u n|) :=
    (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ ℝ) 2 n).continuous.abs
  exact isClosed_le hcont continuous_const

/-- `erratumK` is convex. -/
theorem convex_erratumK : Convex ℝ erratumK := by
  intro u hu v hv a b ha hb hab n
  have hu' := hu n
  have hv' := hv n
  have hcoord : (a • u + b • v) n = a * u n + b * v n := rfl
  calc |(a • u + b • v) n| = |a * u n + b * v n| := by rw [hcoord]
    _ ≤ |a * u n| + |b * v n| := abs_add_le _ _
    _ = a * |u n| + b * |v n| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu' ha)
        (mul_le_mul_of_nonneg_left hv' hb)
    _ = 1 := by linarith

/-- The convex normal cone operator $A = N_K$ on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def erratumA : L2 → Set L2 := VariationalAnalysis.convexNormalCone erratumK

/-- Definitional unfolding of `erratumA`. -/
theorem erratumA_def : erratumA = VariationalAnalysis.convexNormalCone erratumK := rfl

/-- `erratumA` is maximally monotone. -/
theorem isMaximalMonotone_erratumA : MonotoneOperator.IsMaximalMonotone erratumA :=
  MonotoneOperator.isMaximalMonotone_convexNormalCone ⟨0, zero_mem_erratumK⟩
    isClosed_erratumK convex_erratumK

/-- `0` is a zero of `erratumA`. -/
theorem zero_mem_zeroSet_erratumA : (0 : L2) ∈ MonotoneOperator.zeroSet erratumA :=
  MonotoneOperator.mem_zeroSet_iff.mpr
    (VariationalAnalysis.zero_mem_convexNormalCone zero_mem_erratumK)

/-- $C C^*$ is an admissible preconditioner for $A = N_K$: the preconditioned resolvent equation
$(C C^* + A)(u) \ni C C^* x$ has the unique solution $u_n = \min(1, \max(-1, x_n)) \in \ell^2$. -/
theorem isAdmissiblePreconditioner_erratumC :
    IsAdmissiblePreconditioner (erratumC.comp erratumC.adjoint) erratumA := by
  refine ⟨isPositive_comp_adjoint erratumC, fun x ↦ ?_⟩
  let uFun : ℕ → ℝ := fun n ↦ min 1 (max (-1) (x n))
  have hu_bound : ∀ n : ℕ, |uFun n| ≤ |x n| := fun n ↦ by
    dsimp only [uFun]
    rcases le_total (x n) (-1) with hx1 | hx1
    · rw [max_eq_left hx1, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      rw [abs_of_neg (by norm_num : (-1 : ℝ) < 0), abs_of_neg (by linarith)]
      linarith
    · rw [max_eq_right hx1]
      rcases le_total (x n) 1 with hx2 | hx2
      · rw [min_eq_right hx2]
      · rw [min_eq_left hx2, abs_one, abs_of_pos (by linarith)]
        exact hx2
  have hu_memLp : Memℓp uFun 2 := Memℓp.mono (lp.memℓp x).norm hu_bound
  let u : L2 := ⟨uFun, hu_memLp⟩
  have hu_K : u ∈ erratumK := fun n ↦ by
    change |min 1 (max (-1) (x n))| ≤ 1
    exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hu_normal : (erratumC.comp erratumC.adjoint) (x - u) ∈ erratumA u := by
    refine ⟨hu_K, fun y hy ↦ ?_⟩
    rw [l2_inner_eq_tsum]
    refine tsum_nonpos fun n ↦ ?_
    have hcoord : ((erratumC.comp erratumC.adjoint) (x - u)) n =
        erratumWeight n ^ 2 * (x n - u n) := by
      change erratumWeight n * (erratumC.adjoint (x - u) n) = _
      rw [erratumC_adjoint, erratumC_apply]
      change erratumWeight n * (erratumWeight n * (x n - u n)) = _
      ring
    change ((erratumC.comp erratumC.adjoint) (x - u)) n * (y n - u n) ≤ 0
    rw [hcoord, mul_assoc]
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
    have hy_bd := abs_le.mp (hy n)
    change (x n - min 1 (max (-1) (x n))) * (y n - min 1 (max (-1) (x n))) ≤ 0
    rcases le_total (x n) (-1) with hx1 | hx1
    · rw [max_eq_left hx1, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hy_bd.1])
    · rw [max_eq_right hx1]
      rcases le_total (x n) 1 with hx2 | hx2
      · rw [min_eq_right hx2, sub_self, zero_mul]
      · rw [min_eq_left hx2]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hy_bd.2])
  have hu_precond : (erratumC.comp erratumC.adjoint) x ∈
      precondMap (erratumC.comp erratumC.adjoint) erratumA u := by
    rw [mem_precondMap_iff, ← map_sub]
    exact hu_normal
  refine ⟨u, hu_precond, fun u' hu' ↦ ?_⟩
  dsimp only at hu'
  rw [mem_precondMap_iff, ← map_sub] at hu'
  have hmono := isMaximalMonotone_erratumA.isSetMonotone hu' hu_normal
  have hdiff : (erratumC.comp erratumC.adjoint) (x - u') -
      (erratumC.comp erratumC.adjoint) (x - u) =
      -(erratumC.comp erratumC.adjoint) (u' - u) := by
    rw [← map_sub, show (x - u') - (x - u) = -(u' - u) by abel, map_neg]
  rw [hdiff, inner_neg_right, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, neg_nonneg] at hmono
  have hnorm0 : ‖erratumC.adjoint (u' - u)‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hmono (sq_nonneg _))
  rw [erratumC_adjoint, norm_eq_zero] at hnorm0
  exact sub_eq_zero.mp (injective_erratumC (hnorm0.trans (map_zero erratumC).symm))

/-- Square-summability of the `k`-th iterate sequence `erratumW k`. -/
theorem memLp_erratumW (k : ℕ) :
    Memℓp (fun n : ℕ ↦ if n < 2 * k then erratumWeight n else 2 * erratumWeight n) 2 := by
  refine Memℓp.mono (memLp_erratumWeight.const_mul 2) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_of_pos (erratumWeight_pos n)]
    linarith [erratumWeight_pos n]
  · rw [abs_of_pos (mul_pos zero_lt_two (erratumWeight_pos n))]

/-- The reduced HPE primal sequence $w^k$ for the counterexample:
$w^k_n = 2^{-(n+1)}$ for $n < 2k$ and $2 \cdot 2^{-(n+1)}$ for $n \ge 2k$. -/
noncomputable def erratumW (k : ℕ) : L2 :=
  ⟨fun n : ℕ ↦ if n < 2 * k then erratumWeight n else 2 * erratumWeight n, memLp_erratumW k⟩

/-- Coordinate evaluation formula for `erratumW`. -/
@[simp, grind =]
theorem erratumW_apply (k n : ℕ) :
    erratumW k n = if n < 2 * k then erratumWeight n else 2 * erratumWeight n := rfl

/-- Square-summability of `erratumUTilde k`. -/
theorem memLp_erratumUTilde (k : ℕ) :
    Memℓp (fun n : ℕ ↦ if n < 2 * k then (1 : ℝ) else 0) 2 := by
  refine l2_mem_of_summable_sq ?_
  refine summable_of_ne_finset_zero (s := Finset.range (2 * k)) fun n hn ↦ ?_
  have hge : ¬ n < 2 * k := Finset.mem_range.not.mp hn
  simp [hge]

/-- The auxiliary sequence $\tilde{u}^k$ for the counterexample:
$\tilde{u}^0 = 0$ and $\tilde{u}^{k+1}_n = 1$ for $n < 2(k+1)$, $0$ otherwise. -/
noncomputable def erratumUTilde (k : ℕ) : L2 :=
  ⟨fun n : ℕ ↦ if n < 2 * k then (1 : ℝ) else 0, memLp_erratumUTilde k⟩

/-- Coordinate evaluation formula for `erratumUTilde`. -/
@[simp, grind =]
theorem erratumUTilde_apply (k n : ℕ) :
    erratumUTilde k n = if n < 2 * k then (1 : ℝ) else 0 := rfl

/-- Square-summability of the dual step `erratumZ (k + 1)`. -/
theorem memLp_erratumZ_succ (k : ℕ) :
    Memℓp (fun n : ℕ ↦ if 2 * k ≤ n ∧ n < 2 * (k + 1) then erratumWeight n else 0) 2 := by
  refine Memℓp.mono memLp_erratumWeight.norm fun n ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  split_ifs
  · exact le_rfl
  · simp [abs_nonneg]

/-- The reduced dual step sequence $z^k$ for the counterexample:
$z^0 = 0$ and $z^{k+1}_n = 2^{-(n+1)}$ for $2k \le n < 2(k+1)$, $0$ otherwise. -/
noncomputable def erratumZ : ℕ → L2
  | 0 => 0
  | k + 1 => ⟨fun n : ℕ ↦ if 2 * k ≤ n ∧ n < 2 * (k + 1) then erratumWeight n else 0,
      memLp_erratumZ_succ k⟩

/-- Coordinate evaluation formula for `erratumZ (k + 1)`. -/
@[simp, grind =]
theorem erratumZ_succ_apply (k n : ℕ) :
    erratumZ (k + 1) n = if 2 * k ≤ n ∧ n < 2 * (k + 1) then erratumWeight n else 0 := rfl

/-- The triple `(erratumW, erratumZ, erratumUTilde)` satisfies `ReducedHPEIter` for
`erratumC`, `erratumA`, constant stepsizes $\lambda_k \equiv 1$, and relative tolerance
$\sigma = 3/4$. -/
theorem reducedHPEIter_erratum :
    ReducedHPEIter erratumC erratumA erratumW erratumZ erratumUTilde (fun _ ↦ 1) (3 / 4) := by
  refine ⟨fun _ ↦ zero_lt_one, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro k
    have hu_K : erratumUTilde (k + 1) ∈ erratumK := fun n ↦ by
      rw [erratumUTilde_apply]
      split_ifs <;> norm_num
    refine ⟨hu_K, fun y hy ↦ ?_⟩
    rw [l2_inner_eq_tsum]
    refine tsum_nonpos fun n ↦ ?_
    change erratumC (erratumZ (k + 1)) n * (y n - erratumUTilde (k + 1) n) ≤ 0
    rw [erratumC_apply, erratumZ_succ_apply, erratumUTilde_apply]
    split_ifs with h1 h2 h2
    · have hy_le : y n ≤ 1 := (abs_le.mp (hy n)).2
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (erratumWeight_pos n).le
        (erratumWeight_pos n).le) (by linarith)
    · exact absurd h1.2 h2
    · simp
    · simp
  · intro k
    have hLHS_mem :
        Memℓp (fun n : ℕ ↦ if 2 * (k + 1) ≤ n then -2 * erratumWeight n else 0) 2 := by
      refine Memℓp.mono (memLp_erratumWeight.const_mul 2) fun n ↦ ?_
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos (erratumWeight_pos n)]
      · rw [abs_zero]
        exact mul_nonneg (by norm_num) (erratumWeight_pos n).le
    have hLHS_vec : (1 : ℝ) • erratumZ (k + 1) + erratumC.adjoint (erratumUTilde (k + 1)) -
        erratumW k =
        ⟨fun n : ℕ ↦ if 2 * (k + 1) ≤ n then -2 * erratumWeight n else 0, hLHS_mem⟩ := by
      ext n
      change 1 * erratumZ (k + 1) n + erratumC.adjoint (erratumUTilde (k + 1)) n -
          erratumW k n = if 2 * (k + 1) ≤ n then -2 * erratumWeight n else 0
      rw [one_mul, erratumC_adjoint, erratumC_apply, erratumZ_succ_apply,
        erratumUTilde_apply, erratumW_apply]
      by_cases hn1 : n < 2 * k
      · have hn2 : n < 2 * (k + 1) := by omega
        have hn3 : ¬ 2 * (k + 1) ≤ n := by omega
        have hn4 : ¬ (2 * k ≤ n ∧ n < 2 * (k + 1)) := by omega
        rw [ite_eq_right hn4, ite_eq_left hn2, ite_eq_left hn1, ite_eq_right hn3]
        ring
      · by_cases hn2 : n < 2 * (k + 1)
        · have hn3 : ¬ 2 * (k + 1) ≤ n := by omega
          have hn4 : 2 * k ≤ n ∧ n < 2 * (k + 1) := ⟨by omega, hn2⟩
          rw [ite_eq_left hn4, ite_eq_left hn2, ite_eq_right hn1, ite_eq_right hn3]
          ring
        · have hn3 : 2 * (k + 1) ≤ n := by omega
          have hn4 : ¬ (2 * k ≤ n ∧ n < 2 * (k + 1)) := by omega
          rw [ite_eq_right hn4, ite_eq_right hn2, ite_eq_right hn1, ite_eq_left hn3]
          ring
    have hLHS_sq : ‖(1 : ℝ) • erratumZ (k + 1) + erratumC.adjoint (erratumUTilde (k + 1)) -
        erratumW k‖ ^ 2 = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (2 * k + 1) := by
      rw [hLHS_vec, l2_norm_sq]
      have hterm : (fun n : ℕ ↦ (if 2 * (k + 1) ≤ n then -2 * erratumWeight n else 0) ^ 2) =
          fun n : ℕ ↦ 4 * (if 2 * (k + 1) ≤ n then (1 / 4 : ℝ) ^ (n + 1) else 0) := by
        ext n
        split_ifs
        · rw [mul_pow, ← erratumWeight_sq n]; ring
        · ring
      change ∑' n : ℕ, (if 2 * (k + 1) ≤ n then -2 * erratumWeight n else 0) ^ 2 = _
      rw [hterm, tsum_mul_left, tsum_tail_quarter (2 * (k + 1))]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      ring
    have hRHS_sq : (1 / 4 : ℝ) ^ (2 * k + 1) ≤
        ‖erratumC.adjoint (erratumUTilde (k + 1)) - erratumW k‖ ^ 2 := by
      rw [l2_norm_sq]
      have hterm_ge := (l2_summable_sq (erratumC.adjoint (erratumUTilde (k + 1)) -
        erratumW k)).le_tsum (2 * k) (fun _ _ ↦ sq_nonneg _)
      have hcoord : (erratumC.adjoint (erratumUTilde (k + 1)) - erratumW k) (2 * k) =
          -erratumWeight (2 * k) := by
        change erratumC.adjoint (erratumUTilde (k + 1)) (2 * k) - erratumW k (2 * k) = _
        rw [erratumC_adjoint, erratumC_apply, erratumUTilde_apply, erratumW_apply,
          ite_eq_left (by omega : 2 * k < 2 * (k + 1)), ite_eq_right (lt_irrefl _)]
        ring
      rw [hcoord, neg_sq, erratumWeight_sq] at hterm_ge
      exact hterm_ge
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg _))
    rw [mul_pow, hLHS_sq]
    have h916 : (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (2 * k + 1) ≤
        (3 / 4 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ (2 * k + 1) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h916.trans (mul_le_mul_of_nonneg_left hRHS_sq (by norm_num))
  · intro k
    ext n
    change erratumW (k + 1) n = erratumW k n - 1 * erratumZ (k + 1) n
    rw [one_mul, erratumW_apply, erratumW_apply, erratumZ_succ_apply]
    by_cases hn1 : n < 2 * k
    · have hn2 : n < 2 * (k + 1) := by omega
      have hn3 : ¬ (2 * k ≤ n ∧ n < 2 * (k + 1)) := by omega
      rw [ite_eq_left hn2, ite_eq_left hn1, ite_eq_right hn3, sub_zero]
    · by_cases hn2 : n < 2 * (k + 1)
      · have hn3 : 2 * k ≤ n ∧ n < 2 * (k + 1) := ⟨by omega, hn2⟩
        rw [ite_eq_left hn2, ite_eq_right hn1, ite_eq_left hn3]
        ring
      · have hn3 : ¬ (2 * k ≤ n ∧ n < 2 * (k + 1)) := by omega
        rw [ite_eq_right hn2, ite_eq_right hn1, ite_eq_right hn3, sub_zero]

/-- Strong convergence `erratumW k → erratumWStar` in $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem tendsto_erratumW_strong : Tendsto erratumW atTop (𝓝 erratumWStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : (fun k : ℕ ↦ ‖erratumW k - erratumWStar‖ ^ 2) =
      fun k : ℕ ↦ (1 / 3 : ℝ) * ((1 / 16 : ℝ) ^ k) := by
    ext k
    rw [l2_norm_sq]
    have hterm : (fun n : ℕ ↦ (erratumW k n - erratumWStar n) ^ 2) =
        fun n : ℕ ↦ if 2 * k ≤ n then (1 / 4 : ℝ) ^ (n + 1) else 0 := by
      ext n
      rw [erratumW_apply, erratumWStar_apply]
      by_cases hn : n < 2 * k
      · rw [ite_eq_left hn, ite_eq_right (not_le_of_gt hn), sub_self, zero_pow two_ne_zero]
      · rw [ite_eq_right hn, ite_eq_left (not_lt.mp hn),
          show 2 * erratumWeight n - erratumWeight n = erratumWeight n by ring, erratumWeight_sq]
    change ∑' n : ℕ, (erratumW k n - erratumWStar n) ^ 2 = _
    rw [hterm, tsum_tail_quarter (2 * k), pow_mul]
    norm_num
  have hsq_lim : Tendsto (fun k : ℕ ↦ ‖erratumW k - erratumWStar‖ ^ 2) atTop (𝓝 0) := by
    rw [hsq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) < 1)).const_mul (1 / 3 : ℝ)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Weak convergence `erratumW k ⇀ erratumWStar` in $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem tendsto_erratumW_weak :
    Tendsto (fun k ↦ toWeakSpace ℝ L2 (erratumW k)) atTop (𝓝 (toWeakSpace ℝ L2 erratumWStar)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  exact f.continuous.continuousAt.tendsto.comp tendsto_erratumW_strong

/-- `erratumWStar` is NOT a zero of `parallelComp erratumC.adjoint erratumA`. -/
theorem erratumWStar_notMem_zeroSet :
    erratumWStar ∉ MonotoneOperator.zeroSet (parallelComp erratumC.adjoint erratumA) := by
  intro hmem
  rw [MonotoneOperator.mem_zeroSet_iff, mem_parallelComp_adjoint_iff] at hmem
  obtain ⟨u, -, hu⟩ := hmem
  rw [erratumC_adjoint] at hu
  refine l2_not_all_one u fun n ↦ ?_
  have hn : erratumWeight n * u n = erratumWeight n := by
    simpa [erratumC_apply, erratumWStar_apply] using congrArg (fun f : L2 ↦ f n) hu
  have hmul : erratumWeight n * u n = erratumWeight n * 1 := by simpa using hn
  exact mul_left_cancel₀ (erratumWeight_pos n).ne' hmul

/-- `erratumC erratumWStar` has NO preimage under `(erratumC.comp erratumC.adjoint) + erratumA`.
-/
theorem erratumC_wStar_notMem_precondMap :
    ∀ u : L2, erratumC erratumWStar ∉ precondMap (erratumC.comp erratumC.adjoint) erratumA u := by
  intro u hu
  rw [mem_precondMap_iff] at hu
  have hall : ∀ n : ℕ, u n = 1 := fun n ↦ by
    have hnorm : erratumC erratumWStar - (erratumC.comp erratumC.adjoint) u ∈ erratumA u := hu
    let y : L2 := u + (1 - u n) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)
    have hy : y ∈ erratumK := fun m ↦ by
      change |u m + (1 - u n) * lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) m| ≤ 1
      by_cases hm : m = n
      · subst hm; simp
      · have hzero : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) m = 0 := by
          rw [lp.single_apply, Pi.single_eq_of_ne hm]
        rw [hzero, mul_zero, add_zero]
        exact hnorm.1 m
    have hip := hnorm.2 y hy
    have hyu : y - u = lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 - u n) := by
      dsimp only [y]
      rw [add_sub_cancel_left]
      ext m
      change (1 - u n) * lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) m =
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 - u n) m
      rw [lp.single_apply, lp.single_apply]
      by_cases hm : m = n
      · subst hm; simp
      · simp [Pi.single_eq_of_ne hm]
    rw [hyu, lp.inner_single_right] at hip
    have hcoord : (erratumC erratumWStar - (erratumC.comp erratumC.adjoint) u) n =
        erratumWeight n ^ 2 * (1 - u n) := by
      change erratumC erratumWStar n - (erratumC (erratumC.adjoint u)) n = _
      rw [erratumC_adjoint, erratumC_apply, erratumC_apply, erratumC_apply, erratumWStar_apply]
      ring
    rw [RCLike.inner_apply, conj_trivial, mul_comm] at hip
    change (erratumC erratumWStar - (erratumC.comp erratumC.adjoint) u) n * (1 - u n) ≤ 0 at hip
    rw [hcoord, mul_assoc, ← sq] at hip
    have hsq0 : (1 - u n) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hip (sq_pos_of_pos (erratumWeight_pos n))
    have h1u : 1 - u n = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    linarith
  exact l2_not_all_one u hall

/-- Counterexample showing that without `Function.Surjective C.adjoint`, all remaining hypotheses
(maximal monotonicity, nonempty zero set, injectivity of `C`, admissible preconditioner, and
`ReducedHPEIter`) hold, `w` converges strongly (and weakly) to `wStar`, yet `wStar` is not a zero
of `C^* ▷ A` and `C wStar` has no preimage under `C C^* + A`. -/
theorem thm_reduced_HPE_without_surjective_adjoint_counterexample :
    ∃ (C : L2 →L[ℝ] L2) (A : L2 → Set L2) (w z : ℕ → L2) (uTilde : ℕ → L2) (wStar : L2),
      MonotoneOperator.IsMaximalMonotone A ∧
      (MonotoneOperator.zeroSet A).Nonempty ∧
      Function.Injective C ∧
      ¬ Function.Surjective C.adjoint ∧
      IsAdmissiblePreconditioner (C.comp C.adjoint) A ∧
      ReducedHPEIter C A w z uTilde (fun _ ↦ 1) (3 / 4) ∧
      Tendsto w atTop (𝓝 wStar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ L2 (w k)) atTop (𝓝 (toWeakSpace ℝ L2 wStar)) ∧
      wStar ∉ MonotoneOperator.zeroSet (parallelComp C.adjoint A) ∧
      (∀ u : L2, C wStar ∉ precondMap (C.comp C.adjoint) A u) :=
  ⟨erratumC, erratumA, erratumW, erratumZ, erratumUTilde, erratumWStar,
    isMaximalMonotone_erratumA, ⟨0, zero_mem_zeroSet_erratumA⟩, injective_erratumC,
    not_surjective_erratumC_adjoint, isAdmissiblePreconditioner_erratumC, reducedHPEIter_erratum,
    tendsto_erratumW_strong, tendsto_erratumW_weak, erratumWStar_notMem_zeroSet,
    erratumC_wStar_notMem_precondMap⟩

end ErratumOne

/-! ### Witness 2: Infinite-Dimensional Chambolle–Pock Critical Boundary -/

section ChambollePockBoundary

/-- Coordinate multipliers $1 - \frac{1}{n + 2}$ for the infinite-dimensional critical-boundary
Chambolle–Pock operator `cpBoundaryK`. -/
noncomputable def cpBoundaryWeight (n : ℕ) : ℝ := 1 - 1 / (n + 2 : ℝ)

/-- Definitional unfolding of `cpBoundaryWeight`. -/
theorem cpBoundaryWeight_def (n : ℕ) : cpBoundaryWeight n = 1 - 1 / (n + 2 : ℝ) := rfl

private lemma cpBoundaryWeight_pos (n : ℕ) : 0 < cpBoundaryWeight n := by
  rw [cpBoundaryWeight_def]
  have h1 : 1 / (n + 2 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  linarith

private lemma cpBoundaryWeight_lt_one (n : ℕ) : cpBoundaryWeight n < 1 := by
  rw [cpBoundaryWeight_def]
  have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
  linarith

/-- Uniform bound `|cpBoundaryWeight n| ≤ 1` for all `n : ℕ`. -/
theorem abs_cpBoundaryWeight_le_one (n : ℕ) : |cpBoundaryWeight n| ≤ 1 := by
  rw [abs_of_pos (cpBoundaryWeight_pos n)]
  exact (cpBoundaryWeight_lt_one n).le

/-- Self-adjoint bounded linear operator $K : \ell^2 \to_L \ell^2$,
$(K x)_n = (1 - \frac{1}{n + 2}) x_n$, with $\|K\| = 1$ not attained at any nonzero vector. -/
noncomputable def cpBoundaryK : L2 →L[ℝ] L2 :=
  l2DiagCLM cpBoundaryWeight 1 zero_le_one abs_cpBoundaryWeight_le_one

/-- Coordinate evaluation formula for `cpBoundaryK`. -/
@[simp, grind =]
theorem cpBoundaryK_apply (x : L2) (n : ℕ) : (cpBoundaryK x) n = cpBoundaryWeight n * x n := rfl

/-- `cpBoundaryK` is self-adjoint: `cpBoundaryK.adjoint = cpBoundaryK`. -/
theorem cpBoundaryK_adjoint : cpBoundaryK.adjoint = cpBoundaryK :=
  l2DiagCLM_adjoint cpBoundaryWeight 1 zero_le_one abs_cpBoundaryWeight_le_one

/-- `‖cpBoundaryK‖ = 1` on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem norm_cpBoundaryK_eq_one : ‖cpBoundaryK‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine lp.norm_mono (by norm_num) fun n ↦ ?_
    rw [cpBoundaryK_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cpBoundaryWeight_le_one n)
  · have hbound : ∀ n : ℕ, cpBoundaryWeight n ≤ ‖cpBoundaryK‖ := fun n ↦ by
      have h1 := cpBoundaryK.le_opNorm (lp.single 2 n (1 : ℝ))
      have hnorm_single : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1 := by
        rw [lp.norm_single (by norm_num)]; simp
      have hnorm_apply : ‖cpBoundaryK (lp.single 2 n (1 : ℝ))‖ = cpBoundaryWeight n := by
        have heq : cpBoundaryK (lp.single 2 n (1 : ℝ)) =
            lp.single 2 n (cpBoundaryWeight n) := by
          ext m
          rw [cpBoundaryK_apply, lp.single_apply, lp.single_apply]
          by_cases hm : m = n
          · subst hm; simp
          · simp [hm]
        rw [heq, lp.norm_single (by norm_num), Real.norm_eq_abs,
          abs_of_pos (cpBoundaryWeight_pos n)]
      rw [hnorm_single, mul_one, hnorm_apply] at h1
      exact h1
    have htend : Tendsto cpBoundaryWeight atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have hsub : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hdiv
      rw [sub_zero] at hsub
      exact hsub
    exact le_of_tendsto htend (Eventually.of_forall hbound)

/-- `cpBoundaryK` never attains its operator norm `1`: `‖cpBoundaryK x‖ < ‖x‖` for every
`x ≠ 0`. -/
theorem norm_cpBoundaryK_apply_lt (x : L2) (hx : x ≠ 0) : ‖cpBoundaryK x‖ < ‖x‖ := by
  have hne : ∃ n₀ : ℕ, x n₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (lp.ext (funext hall))
  obtain ⟨n₀, hn₀⟩ := hne
  have hsq_lt : ‖cpBoundaryK x‖ ^ 2 < ‖x‖ ^ 2 := by
    rw [l2_norm_sq, l2_norm_sq]
    have hs1 := l2_summable_sq x
    have hs2 := l2_summable_sq (cpBoundaryK x)
    have hsub : (∑' n : ℕ, x n ^ 2) - ∑' n : ℕ, (cpBoundaryK x n) ^ 2 =
        ∑' n : ℕ, (1 - cpBoundaryWeight n ^ 2) * x n ^ 2 := by
      rw [← hs1.tsum_sub hs2]
      congr 1
      ext n
      rw [cpBoundaryK_apply]
      ring
    have hterm_nn : ∀ n : ℕ, 0 ≤ (1 - cpBoundaryWeight n ^ 2) * x n ^ 2 := fun n ↦ by
      have hw : cpBoundaryWeight n ^ 2 ≤ 1 := by
        nlinarith [cpBoundaryWeight_pos n, cpBoundaryWeight_lt_one n]
      exact mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg _)
    have hterm_pos : 0 < (1 - cpBoundaryWeight n₀ ^ 2) * x n₀ ^ 2 := by
      have hw : cpBoundaryWeight n₀ ^ 2 < 1 := by
        nlinarith [cpBoundaryWeight_pos n₀, cpBoundaryWeight_lt_one n₀]
      exact mul_pos (sub_pos.mpr hw) (sq_pos_of_ne_zero hn₀)
    have hle := (hs1.sub hs2).congr (fun n ↦ by
      rw [cpBoundaryK_apply]; ring) |>.le_tsum n₀ (fun n _ ↦ hterm_nn n)
    linarith [hsub]
  have hle : ‖cpBoundaryK x‖ ≤ ‖x‖ := by
    simpa [norm_cpBoundaryK_eq_one] using cpBoundaryK.le_opNorm x
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso; rw [heq] at hsq_lt; exact lt_irrefl _ hsq_lt

/-- Primal iterate sequence `cpBoundaryX` for the critical-boundary Chambolle–Pock witness. -/
noncomputable def cpBoundaryX : ℕ → L2
  | 0 => 0
  | 1 => lp.single 2 0 (-3 / 8 : ℝ)
  | k + 2 => (1 / 2 : ℝ) •
      (cpBoundaryX (k + 1) - cpBoundaryK (lp.single 2 0 ((3 / 8 : ℝ) ^ (k + 1))))

/-- Extragradient primal sequence `cpBoundaryXTilde` for the critical-boundary Chambolle–Pock
witness. -/
noncomputable def cpBoundaryXTilde : ℕ → L2
  | 0 => 0
  | 1 => lp.single 2 0 (-1 / 8 : ℝ)
  | k + 2 => (1 / 2 : ℝ) •
      (cpBoundaryX (k + 1) - cpBoundaryK (lp.single 2 0 ((3 / 8 : ℝ) ^ (k + 1))))

/-- Dual iterate sequence `cpBoundaryY` for the critical-boundary Chambolle–Pock witness. -/
noncomputable def cpBoundaryY (k : ℕ) : L2 := lp.single 2 0 ((3 / 8 : ℝ) ^ k)

/-- Definitional unfolding of `cpBoundaryY`. -/
theorem cpBoundaryY_def (k : ℕ) : cpBoundaryY k = lp.single 2 0 ((3 / 8 : ℝ) ^ k) := rfl

private lemma cpBoundaryK_single_zero (c : ℝ) :
    cpBoundaryK (lp.single 2 0 c) = lp.single 2 0 ((1 / 2 : ℝ) * c) := by
  ext m
  rw [cpBoundaryK_apply, lp.single_apply, lp.single_apply]
  by_cases hm : m = 0
  · subst hm
    simp [cpBoundaryWeight_def]
    norm_num
  · simp [hm]

/-- Explicit infinite-dimensional critical-boundary `ChambollePockIter` witness on
$\ell^2(\mathbb{N}, \mathbb{R})$ with $K = \mathrm{cpBoundaryK}$, $A_1 = A_2 = \mathrm{id}$,
$\tau = \theta = 1$ ($\tau \theta \|K\|^2 = 1$), and $\sigma = 1/2$. -/
theorem chambollePockIter_cpBoundaryK :
    ChambollePockIter cpBoundaryK (MonotoneOperator.ofFun id) (MonotoneOperator.ofFun id)
      cpBoundaryX cpBoundaryXTilde cpBoundaryXTilde cpBoundaryY cpBoundaryY 1 1 (1 / 2) := by
  have hstep : (1 : ℝ) * 1 * ‖cpBoundaryK‖ ^ 2 ≤ 1 := by
    rw [norm_cpBoundaryK_eq_one]; norm_num
  refine ⟨zero_lt_one, zero_lt_one, hstep, by norm_num, by norm_num,
    fun _ ↦ rfl, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ rfl⟩
  · have harg : cpBoundaryY k + (1 : ℝ) • cpBoundaryK (cpBoundaryXTilde (k + 1) -
        (1 : ℝ) • (cpBoundaryXTilde (k + 1) + cpBoundaryK.adjoint (cpBoundaryY k))) =
        lp.single 2 0 ((3 / 4 : ℝ) * (3 / 8 : ℝ) ^ k) := by
      rw [one_smul, one_smul, sub_add_cancel_left, map_neg, cpBoundaryK_adjoint, cpBoundaryY_def,
        cpBoundaryK_single_zero, cpBoundaryK_single_zero, ← sub_eq_add_neg, ← lp.single_sub]
      congr 1
      ring
    rw [harg]
    refine (MonotoneOperator.isMaximalMonotone_ofFun_id.opInv.eq_resolvent_iff
      zero_lt_one).mpr ⟨cpBoundaryY (k + 1), rfl, ?_⟩
    rw [cpBoundaryY_def, one_smul, ← lp.single_add]
    congr 1
    rw [pow_succ']
    ring
  · cases k with
    | zero =>
      have hLHS_vec : (1 : ℝ) • cpBoundaryXTilde 1 + cpBoundaryXTilde 1 -
          (cpBoundaryX 0 - (1 : ℝ) • cpBoundaryK.adjoint (cpBoundaryY 0)) =
          lp.single 2 0 (1 / 4 : ℝ) := by
        rw [one_smul, one_smul, cpBoundaryK_adjoint, cpBoundaryY_def, pow_zero,
          cpBoundaryK_single_zero, mul_one]
        simp only [cpBoundaryXTilde, cpBoundaryX, zero_sub]
        ext m
        by_cases hm : m = 0
        · subst hm; simp; norm_num
        · simp [lp.single_apply, hm]
      have hLHS : (1 : ℝ)⁻¹ * ‖(1 : ℝ) • cpBoundaryXTilde 1 + cpBoundaryXTilde 1 -
          (cpBoundaryX 0 - (1 : ℝ) • cpBoundaryK.adjoint (cpBoundaryY 0))‖ ^ 2 =
          (1 / 16 : ℝ) := by
        rw [hLHS_vec, inv_one, one_mul, lp.norm_single (by norm_num), Real.norm_eq_abs,
          abs_of_nonneg (by norm_num)]
        norm_num
      have hdx : cpBoundaryXTilde 1 - cpBoundaryX 0 = lp.single 2 0 (-1 / 8 : ℝ) := by
        simp [cpBoundaryXTilde, cpBoundaryX]
      have hdy : cpBoundaryY 1 - cpBoundaryY 0 = lp.single 2 0 (-5 / 8 : ℝ) := by
        rw [cpBoundaryY_def, cpBoundaryY_def, pow_one, pow_zero, ← lp.single_sub]
        congr 1
        norm_num
      have hM : MonotoneOperator.metricNorm (cpPrecond cpBoundaryK 1 1)
          (WithLp.toLp 2 (cpBoundaryXTilde 1 - cpBoundaryX 0, cpBoundaryY 1 - cpBoundaryY 0)) ^ 2 =
          (21 / 64 : ℝ) := by
        rw [MonotoneOperator.metricNorm_sq_of_isPositive
            (isPositive_cpPrecond cpBoundaryK zero_lt_one zero_lt_one hstep),
          inner_cpPrecond_self]
        simp only [inv_one, one_mul, hdx, hdy, cpBoundaryK_single_zero]
        rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num), lp.inner_single_left]
        simp only [lp.single_apply_self, Real.norm_eq_abs]
        rw [RCLike.inner_apply, conj_trivial]
        norm_num
      rw [hLHS, hM]
      norm_num
    | succ m =>
      have h0 : (1 : ℝ) • cpBoundaryXTilde (m + 2) + cpBoundaryXTilde (m + 2) -
          (cpBoundaryX (m + 1) - (1 : ℝ) • cpBoundaryK.adjoint (cpBoundaryY (m + 1))) = 0 := by
        rw [one_smul, one_smul, cpBoundaryK_adjoint, cpBoundaryY_def]
        dsimp only [cpBoundaryXTilde]
        module
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · cases k with
    | zero =>
      rw [one_smul, one_smul, cpBoundaryK_adjoint, cpBoundaryY_def, pow_zero,
        cpBoundaryK_single_zero, mul_one]
      simp only [cpBoundaryX, cpBoundaryXTilde, zero_sub]
      ext m
      by_cases hm : m = 0
      · subst hm; simp; norm_num
      · simp [lp.single_apply, hm]
    | succ m =>
      rw [one_smul, one_smul, cpBoundaryK_adjoint, cpBoundaryY_def]
      change cpBoundaryX (m + 2) =
        (cpBoundaryX (m + 1) - cpBoundaryK (lp.single 2 0 ((3 / 8 : ℝ) ^ (m + 1)))) -
          cpBoundaryXTilde (m + 2)
      dsimp only [cpBoundaryX, cpBoundaryXTilde]
      module

/-- Critical-boundary witness for `thm_chambolle_pock_weak_conv` in infinite dimensions:
$\tau \theta \|K\|^2 = 1$ with non-norm-attaining $K = \mathrm{cpBoundaryK}$, strictly positive
relative error at $k = 0$, and weak convergence of $(\tilde{x}^k, \tilde{y}^k)$ to a KKT zero. -/
theorem thm_chambolle_pock_critical_boundary_witness :
    (1 : ℝ) * 1 * ‖cpBoundaryK‖ ^ 2 = 1 ∧
    (∀ x : L2, x ≠ 0 → ‖cpBoundaryK x‖ < ‖x‖) ∧
    ∃ (x xTilde a y yTilde : ℕ → L2),
      ChambollePockIter cpBoundaryK (MonotoneOperator.ofFun id) (MonotoneOperator.ofFun id)
        x xTilde a y yTilde 1 1 (1 / 2) ∧
      0 < ‖(1 : ℝ) • a 1 + xTilde 1 - (x 0 - (1 : ℝ) • cpBoundaryK.adjoint (y 0))‖ ∧
      ∃ (xStar yStar : L2),
        WithLp.toLp 2 (xStar, yStar) ∈ MonotoneOperator.zeroSet
          (cpKKTOp cpBoundaryK (MonotoneOperator.ofFun id) (MonotoneOperator.ofFun id)) ∧
        xStar ∈ MonotoneOperator.zeroSet
          (cpPrimalOp cpBoundaryK (MonotoneOperator.ofFun id) (MonotoneOperator.ofFun id)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (L2 × L2)) (WithLp.toLp 2 (xTilde k, yTilde k)))
          atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (L2 × L2)) (WithLp.toLp 2 (xStar, yStar)))) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ L2 (xTilde k)) atTop (𝓝 (toWeakSpace ℝ L2 xStar)) := by
  have hstep1 : (1 : ℝ) * 1 * ‖cpBoundaryK‖ ^ 2 = 1 := by
    rw [norm_cpBoundaryK_eq_one]; norm_num
  have hne : (MonotoneOperator.zeroSet
      (cpPrimalOp cpBoundaryK (MonotoneOperator.ofFun id) (MonotoneOperator.ofFun id))).Nonempty :=
    ⟨0, mem_zeroSet_cpPrimalOp_iff.mpr ⟨0, rfl, 0, by simp, by simp⟩⟩
  have hCP := chambollePockIter_cpBoundaryK
  have hstrict : 0 < ‖(1 : ℝ) • cpBoundaryXTilde 1 + cpBoundaryXTilde 1 -
      (cpBoundaryX 0 - (1 : ℝ) • cpBoundaryK.adjoint (cpBoundaryY 0))‖ := by
    have hvec : (1 : ℝ) • cpBoundaryXTilde 1 + cpBoundaryXTilde 1 -
        (cpBoundaryX 0 - (1 : ℝ) • cpBoundaryK.adjoint (cpBoundaryY 0)) =
        lp.single 2 0 (1 / 4 : ℝ) := by
      rw [one_smul, one_smul, cpBoundaryK_adjoint, cpBoundaryY_def, pow_zero,
        cpBoundaryK_single_zero, mul_one]
      simp only [cpBoundaryXTilde, cpBoundaryX, zero_sub]
      ext m
      by_cases hm : m = 0
      · subst hm; simp; norm_num
      · simp [lp.single_apply, hm]
    rw [hvec, lp.norm_single (by norm_num), Real.norm_eq_abs]
    norm_num
  exact ⟨hstep1, norm_cpBoundaryK_apply_lt,
    cpBoundaryX, cpBoundaryXTilde, cpBoundaryXTilde, cpBoundaryY, cpBoundaryY,
    hCP, hstrict,
    thm_chambolle_pock_weak_conv MonotoneOperator.isMaximalMonotone_ofFun_id
      MonotoneOperator.isMaximalMonotone_ofFun_id hne hCP⟩

end ChambollePockBoundary

/-! ### Witness 3: Summary Theorem for Erratum 2 (Eckstein–Yao Sign) -/

section ErratumTwo

/-- Summary theorem for the $w^k = x^k + y^k$ sign discrepancy on any nontrivial real Hilbert
space $H$: at $K = \mathrm{Id}$ and $\tau = \theta = 1$, there exist valid `ChambollePockIter`
sequences whose `x + y` combination cannot satisfy `EcksteinYaoIter` for any auxiliary sequences,
while the repaired substitution $w^k = x^k - y^k$ always reduces to `EcksteinYaoIter`. -/
theorem erratum_chambolle_pock_eckstein_yao_sign (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A₁ A₂ : H → Set H) (x xTilde a y yTilde : ℕ → H),
      MonotoneOperator.IsMaximalMonotone A₁ ∧
      MonotoneOperator.IsMaximalMonotone A₂ ∧
      ChambollePockIter (ContinuousLinearMap.id ℝ H) A₁ A₂ x xTilde a y yTilde 1 1 0 ∧
      (∀ (x₂Tilde a₁ a₂ : ℕ → H),
        ¬ EcksteinYaoIter A₁ A₂ (fun k ↦ x k + y k) xTilde x₂Tilde a₁ a₂ 1 0) ∧
      (let w : ℕ → H := fun k ↦ x k - y k
       let x₂Tilde : ℕ → H := fun k ↦ xTilde k - a k - yTilde k
       EcksteinYaoIter A₁ A₂ w xTilde x₂Tilde a yTilde 1 0) := by
  obtain ⟨A₁, A₂, x, xTilde, a, y, yTilde, hA₁, hA₂, hCP, hplus⟩ :=
    eckstein_yao_plus_substitution_counterexample (H := H)
  exact ⟨A₁, A₂, x, xTilde, a, y, yTilde, hA₁, hA₂, hCP, hplus,
    (hCP.toEcksteinYaoIter hA₂).1⟩

end ErratumTwo

/-! ### Infinite-Dimensional Davis–Yin Witness on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section DavisYinL2Witness

/-- Infinite-dimensional instantiation of `exists_nontrivial_inexactDavisYinIter_witness` on
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem thm_davis_yin_l2_witness :
    ∃ (A₁ A₂ : L2 → Set L2) (B : L2 → L2) (wTilde x1Tilde x2Tilde a1 : ℕ → L2) (v : L2),
      v ≠ 0 ∧
      MonotoneOperator.IsMaximalMonotone A₁ ∧
      MonotoneOperator.IsMaximalMonotone A₂ ∧
      IsCocoercive (1 / 1) B ∧
      InexactDavisYinIter A₁ A₂ B wTilde x1Tilde x2Tilde a1 1 1 (1 / 2) ∧
      0 < ‖x1Tilde 1 + (1 : ℝ) • a1 1 - wTilde 0‖ ∧
      v ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A₁
        (MonotoneOperator.opAdd A₂ (MonotoneOperator.ofFun B))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ L2 (x1Tilde k)) atTop (𝓝 (toWeakSpace ℝ L2 v)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ L2 (x2Tilde k)) atTop (𝓝 (toWeakSpace ℝ L2 v)) := by
  have hnt : Nontrivial L2 :=
    ⟨⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ by
      simpa using congrArg (fun f : L2 ↦ f 0) h⟩⟩
  exact exists_nontrivial_inexactDavisYinIter_witness L2

end DavisYinL2Witness

end Papers.arxiv_2407_05893

end
