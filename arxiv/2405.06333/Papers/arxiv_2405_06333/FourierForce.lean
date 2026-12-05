module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.DielectricIntegral
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Section 2.3: Random Batch Ewald2D Force Estimator and Variance Analysis

This module formalizes Section 2.3 of `arXiv:2405.06333v1` (`new.tex:371--438`):
1. Normalizing constant $S = \sum_{\bm{k} \neq \bm{0}} e^{-k^2/(4\alpha^2)}$
   (`\label{eq:normalizingS}`, `new.tex:387`), counterexample `rbeNormConst_gt_literal_eq_Sa` to
   the unshifted radial-integral bound $S \le \alpha^3 V / \pi^{3/2}$ in Eq. (2.23)
   (`\label{eq::Sa}`, `new.tex:420`), and the sharp 3D product bound `rbeNormConst_le_prod`
   ($S \le (1 + \frac{\alpha L_x}{\sqrt{\pi}})(1 + \frac{\alpha L_y}{\sqrt{\pi}})
   (1 + \frac{\alpha L_z}{\sqrt{\pi}}) - 1$, yielding $S \le \frac{8\alpha^3 V}{\pi^{3/2}}$ in the
   macroscopic regime $\alpha L_x, \alpha L_y, \alpha L_z \ge \sqrt{\pi}$).
2. Discrete Gaussian importance-sampling distribution $\mathscr{P}(\bm{k}) =
   e^{-k^2/(4\alpha^2)} / S$ (`new.tex:391`) as a canonical `PMF`.
3. Exact 3D Fourier electrostatic force $\bm{F}_i^{\mathrm{Fourier}} =
   -\nabla_{\bm{r}_i} U_{\mathrm{Fourier}}(\Omega_{\mathrm{3D}})$ (`new.tex:378`), proved via
   `HasGradientAt` and `hasFDerivAt_tsum`.
4. Counterexample `rbeForceEstimatorLiteral_biased` showing that the literal Eq. (2.20)
   (`\label{eq:forceRBE}`, `new.tex:381`) retaining an extra $e^{-k_\ell^2/(4\alpha^2)}$ factor is
   biased under $\mathscr{P}(\bm{k})$, together with **Theorem 2.3** (`\label{Thm::1}`,
   Eq. `\eqref{eq::30}`, `new.tex:396--402`) for the importance-weighted estimator (matching
   Eq. `\eqref{eq::important}` at $M = 0$):
   - Unbiasedness $\mathbb{E}[\bm{\Xi}_{\bm{F}, i}] = 0$;
   - Exact variance formula Eq. (2.21);
   - Divergence counterexample `unscreened_eq32_sum_tendsto_atTop` for the unscreened sum in
     Eq. (2.22) (`\label{eq::32}`, `new.tex:414`) as $L_z \to \infty$;
   - Deterministic closed-slab $L_z$-uniform $\mathcal{O}(1/P)$ bound
     `thm_rbe_variance_le_slab_uniform`;
   - Debye--Hückel screened $(N, L_z)$-uniform $\mathcal{O}(1/P)$ bound
     `thm_rbe_variance_le_debye_huckel`;
   - Joint product-measure non-vacuity witness `rbe_iid_batch_nonvacuous`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory ProbabilityTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

/-! ### 1. Normalizing constant $S$ and Eq. (2.23) -/

/-- Normalizing constant $S = \sum_{\bm{k} \neq \bm{0}} e^{-k^2 / (4\alpha^2)}$
(`\label{eq:normalizingS}`, `new.tex:387`). -/
def rbeNormConst (Lx Ly Lz α : ℝ) : ℝ :=
  ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
    Real.exp (-‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2))

theorem rbeNormConst_def (Lx Ly Lz α : ℝ) :
    rbeNormConst Lx Ly Lz α =
      ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
        Real.exp (-‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2)) := (rfl)

/-- Summability of the normalizing series $S$ for $L_x, L_y, L_z, \alpha > 0$. -/
theorem summable_rbeNormConst {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) :
    Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      Real.exp (-‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2))) := by
  have hs := (summable_exp_neg_sq_recipVec3D hLx hLy hLz
    (show 0 < 1 / (4 * α ^ 2) by positivity)).comp_injective
    (Subtype.val_injective (p := fun n : ℤ × ℤ × ℤ ↦ n ≠ 0))
  refine hs.congr fun n ↦ ?_
  dsimp
  congr 1
  ring

/-- Lower bound on the norm of any nonzero 3D reciprocal lattice vector:
$\|\bm{k}\| \ge 2\pi / \max(L_x, \max(L_y, L_z))$ for $\bm{n} \neq \bm{0}$. -/
theorem two_pi_div_max_le_recipVec3D_norm {Lx Ly Lz : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz : 0 < Lz) {n : ℤ × ℤ × ℤ} (hn : n ≠ 0) :
    2 * π / max Lx (max Ly Lz) ≤ ‖recipVec3D Lx Ly Lz n‖ := by
  rcases n with ⟨nx, ny, nz⟩
  let Lmax := max Lx (max Ly Lz)
  have h1 : 1 ≤ (nx : ℝ) ^ 2 + (ny : ℝ) ^ 2 + (nz : ℝ) ^ 2 := by
    have hint : (1 : ℤ) ≤ nx ^ 2 + ny ^ 2 + nz ^ 2 := by
      by_contra hlt; push Not at hlt
      have hz1 : nx = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg nx, sq_nonneg ny, sq_nonneg nz])
      have hz2 : ny = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg nx, sq_nonneg ny, sq_nonneg nz])
      have hz3 : nz = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg nx, sq_nonneg ny, sq_nonneg nz])
      exact hn (Prod.ext hz1 (Prod.ext hz2 hz3))
    exact_mod_cast hint
  have hsq : (2 * π / Lmax) ^ 2 ≤ ‖recipVec3D Lx Ly Lz (nx, ny, nz)‖ ^ 2 := by
    rw [recipVec3D_def, norm_sq_vec3]
    have hx : (2 * π * (nx : ℝ) / Lmax) ^ 2 ≤ (2 * π * (nx : ℝ) / Lx) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLx 2)
        (pow_le_pow_left₀ hLx.le (le_max_left Lx _) 2)
    have hy : (2 * π * (ny : ℝ) / Lmax) ^ 2 ≤ (2 * π * (ny : ℝ) / Ly) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLy 2)
        (pow_le_pow_left₀ hLy.le ((le_max_left Ly Lz).trans (le_max_right Lx _)) 2)
    have hz : (2 * π * (nz : ℝ) / Lmax) ^ 2 ≤ (2 * π * (nz : ℝ) / Lz) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLz 2)
        (pow_le_pow_left₀ hLz.le ((le_max_right Ly Lz).trans (le_max_right Lx _)) 2)
    calc
      (2 * π / Lmax) ^ 2
          ≤ (2 * π / Lmax) ^ 2 * ((nx : ℝ) ^ 2 + (ny : ℝ) ^ 2 + (nz : ℝ) ^ 2) :=
            le_mul_of_one_le_right (sq_nonneg _) h1
      _ = (2 * π * (nx : ℝ) / Lmax) ^ 2 + (2 * π * (ny : ℝ) / Lmax) ^ 2 +
            (2 * π * (nz : ℝ) / Lmax) ^ 2 := by ring
      _ ≤ _ := add_le_add (add_le_add hx hy) hz
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Strict positivity $S > 0$ of the normalizing constant. -/
theorem rbeNormConst_pos {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) :
    0 < rbeNormConst Lx Ly Lz α := by
  rw [rbeNormConst_def]
  let n₀ : {n : ℤ × ℤ × ℤ // n ≠ 0} := ⟨(1, 0, 0), fun h ↦ by
    have : (1 : ℤ) = 0 := congrArg Prod.fst h
    omega⟩
  exact (Real.exp_pos _).trans_le
    ((summable_rbeNormConst hLx hLy hLz hα).le_tsum n₀ fun _ _ ↦ (Real.exp_pos _).le)

/-- Sharp 1D Gaussian lattice sum bound $\sum_{m \in \mathbb{Z}} e^{-a m^2} \le 1 + \sqrt{\pi / a}$
for all $a > 0$. -/
theorem tsum_int_exp_neg_sq_le {a : ℝ} (ha : 0 < a) :
    (∑' m : ℤ, Real.exp (-a * (m : ℝ) ^ 2)) ≤ 1 + √(π / a) := by
  refine Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) fun s ↦ ?_
  let M : ℕ := s.sup Int.natAbs
  have hs_sub : s ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := fun m hm ↦ by
    rw [Finset.mem_Icc]
    have hle : m.natAbs ≤ M := Finset.le_sup hm
    have habs : |m| ≤ (M : ℤ) := Int.abs_eq_natAbs m ▸ Nat.cast_le.mpr hle
    exact abs_le.mp habs
  have hle_Icc : (∑ m ∈ s, Real.exp (-a * (m : ℝ) ^ 2)) ≤
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-a * (m : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ (Real.exp_pos _).le
  have hsym : ∀ n : ℕ,
      (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), Real.exp (-a * (m : ℝ) ^ 2)) =
        1 + 2 * ∑ k ∈ Finset.range n, Real.exp (-a * ((k : ℝ) + 1) ^ 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hdisj1 : (-(n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) ((n + 1 : ℕ) : ℤ) := by simp
        have hins1 : Finset.Icc (-(n + 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ) =
            insert (-(n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) ((n + 1 : ℕ) : ℤ)) := by
          ext x; simp; omega
        have hdisj2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by simp
        have hins2 : Finset.Icc (-(n : ℤ)) ((n + 1 : ℕ) : ℤ) =
            insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
          ext x; simp; omega
        rw [hins1, Finset.sum_insert hdisj1, hins2, Finset.sum_insert hdisj2, ih,
          Finset.sum_range_succ]
        push_cast
        simp only [even_two.neg_pow]
        ring
  have hpos_sum : (∑ k ∈ Finset.range M, Real.exp (-a * ((k : ℝ) + 1) ^ 2)) ≤ √(π / a) / 2 := by
    have hstep : ∀ k : ℕ, Real.exp (-a * ((k : ℝ) + 1) ^ 2) ≤
        ∫ x in Ioc (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * x ^ 2) := fun k ↦ by
      have hcont : Continuous (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) := by fun_prop
      have hconst : ∫ _x in Ioc (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * ((k : ℝ) + 1) ^ 2) =
          Real.exp (-a * ((k : ℝ) + 1) ^ 2) := by
        rw [MeasureTheory.setIntegral_const,
          Real.volume_real_Ioc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
        simp
      rw [← hconst]
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_const (hs := by simp [Real.volume_Ioc]))
        hcont.integrableOn_Ioc measurableSet_Ioc fun x hx ↦ ?_
      apply Real.exp_le_exp.mpr
      have hx0 : 0 ≤ x := (Nat.cast_nonneg k).trans hx.1.le
      have hx2 : x ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := sq_le_sq' (by linarith) hx.2
      nlinarith
    have hsum_int : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, ∫ x in Ioc (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * x ^ 2)) =
          ∫ x in Ioc (0 : ℝ) (n : ℝ), Real.exp (-a * x ^ 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have hcont : Continuous (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) := by fun_prop
          have hunion : Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ) =
              Ioc (0 : ℝ) (n : ℝ) ∪ Ioc (n : ℝ) ((n : ℝ) + 1) := by
            push_cast
            exact (Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg n) (by linarith)).symm
          have hdisj : Disjoint (Ioc (0 : ℝ) (n : ℝ)) (Ioc (n : ℝ) ((n : ℝ) + 1)) :=
            Set.Ioc_disjoint_Ioc_of_le le_rfl
          rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
            hcont.integrableOn_Ioc hcont.integrableOn_Ioc]
    calc
      (∑ k ∈ Finset.range M, Real.exp (-a * ((k : ℝ) + 1) ^ 2))
          ≤ ∑ k ∈ Finset.range M, ∫ x in Ioc (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * x ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ∫ x in Ioc (0 : ℝ) (M : ℝ), Real.exp (-a * x ^ 2) := hsum_int M
      _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) := by
            have hg_int : Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) :=
              integrable_exp_neg_mul_sq ha
            exact MeasureTheory.setIntegral_mono_set hg_int.integrableOn
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
              (Eventually.of_forall fun x hx ↦ hx.1)
      _ = √(π / a) / 2 := integral_gaussian_Ioi a
  calc
    (∑ m ∈ s, Real.exp (-a * (m : ℝ) ^ 2))
        ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-a * (m : ℝ) ^ 2) := hle_Icc
    _ = 1 + 2 * ∑ k ∈ Finset.range M, Real.exp (-a * ((k : ℝ) + 1) ^ 2) := hsym M
    _ ≤ 1 + 2 * (√(π / a) / 2) := by linarith
    _ = 1 + √(π / a) := by ring

private lemma tsum_split_zero_3D {f : ℤ × ℤ × ℤ → ℝ} (hf : Summable f) :
    (∑' n : ℤ × ℤ × ℤ, f n) = f 0 + ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0}, f n.1 := by
  classical
  have hsub := tsum_subtype ({n : ℤ × ℤ × ℤ | n ≠ 0} : Set (ℤ × ℤ × ℤ)) f
  change (∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0}, f n.1) = _ at hsub
  rw [hf.tsum_eq_add_tsum_ite 0, hsub]
  congr 1
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0 <;> simp [hn, Set.indicator]

/-- Exact factorization of $1 + S$ into three 1D Gaussian reciprocal sums. -/
theorem one_add_rbeNormConst_eq_prod {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) :
    1 + rbeNormConst Lx Ly Lz α =
      (∑' nx : ℤ, Real.exp (-(π ^ 2 / (α ^ 2 * Lx ^ 2)) * (nx : ℝ) ^ 2)) *
        (∑' ny : ℤ, Real.exp (-(π ^ 2 / (α ^ 2 * Ly ^ 2)) * (ny : ℝ) ^ 2)) *
        (∑' nz : ℤ, Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2)) := by
  let gx : ℤ → ℝ := fun nx ↦ Real.exp (-(π ^ 2 / (α ^ 2 * Lx ^ 2)) * (nx : ℝ) ^ 2)
  let gy : ℤ → ℝ := fun ny ↦ Real.exp (-(π ^ 2 / (α ^ 2 * Ly ^ 2)) * (ny : ℝ) ^ 2)
  let gz : ℤ → ℝ := fun nz ↦ Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2)
  have hsx : Summable gx := summable_int_exp_neg_sq (by positivity)
  have hsy : Summable gy := summable_int_exp_neg_sq (by positivity)
  have hsz : Summable gz := summable_int_exp_neg_sq (by positivity)
  have hsyz : Summable (fun p : ℤ × ℤ ↦ gy p.1 * gz p.2) :=
    hsy.mul_of_nonneg hsz (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hsxyz : Summable (fun n : ℤ × ℤ × ℤ ↦ gx n.1 * (gy n.2.1 * gz n.2.2)) :=
    hsx.mul_of_nonneg hsyz (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  let f3 : ℤ × ℤ × ℤ → ℝ := fun n ↦ Real.exp (-‖recipVec3D Lx Ly Lz n‖ ^ 2 / (4 * α ^ 2))
  have hf3_eq : f3 = fun n : ℤ × ℤ × ℤ ↦ gx n.1 * (gy n.2.1 * gz n.2.2) := by
    ext n
    dsimp [f3, gx, gy, gz]
    rw [← Real.exp_add, ← Real.exp_add, recipVec3D_def, norm_sq_vec3]
    congr 1
    field_simp [hLx.ne', hLy.ne', hLz.ne', hα.ne']
    ring
  have hsplit := tsum_split_zero_3D (hf3_eq ▸ hsxyz)
  have hf0 : f3 0 = 1 := by simp [f3]
  rw [hf0, ← rbeNormConst_def, hf3_eq] at hsplit
  rw [← hsplit, ← hsx.tsum_mul_tsum hsyz hsxyz, ← hsy.tsum_mul_tsum hsz hsyz, mul_assoc]

/-- Sharp product upper bound on $S$, repairing Eq. (2.23)
(`\label{eq::Sa}`, `new.tex:420`) across all positive box dimensions $L_x, L_y, L_z, \alpha > 0$. -/
theorem rbeNormConst_le_prod {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) :
    rbeNormConst Lx Ly Lz α ≤
      (1 + α * Lx / √π) * (1 + α * Ly / √π) * (1 + α * Lz / √π) - 1 := by
  have h1S := one_add_rbeNormConst_eq_prod hLx hLy hLz hα
  have hsqrt_id : ∀ {L : ℝ}, 0 < L → √(π / (π ^ 2 / (α ^ 2 * L ^ 2))) = α * L / √π :=
    fun {L} hL ↦ by
      have harg : π / (π ^ 2 / (α ^ 2 * L ^ 2)) = (α * L / √π) ^ 2 := by
        have hsq : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
        have hpi : π ≠ 0 := pi_pos.ne'
        have hspi : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
        field_simp [hpi, hspi, hα.ne', hL.ne']
        rw [hsq]
      rw [harg, Real.sqrt_sq (by positivity)]
  have bx : (∑' nx : ℤ, Real.exp (-(π ^ 2 / (α ^ 2 * Lx ^ 2)) * (nx : ℝ) ^ 2)) ≤
      1 + α * Lx / √π := by
    rw [← hsqrt_id hLx]
    exact tsum_int_exp_neg_sq_le (a := π ^ 2 / (α ^ 2 * Lx ^ 2)) (by positivity)
  have by_le : (∑' ny : ℤ, Real.exp (-(π ^ 2 / (α ^ 2 * Ly ^ 2)) * (ny : ℝ) ^ 2)) ≤
      1 + α * Ly / √π := by
    rw [← hsqrt_id hLy]
    exact tsum_int_exp_neg_sq_le (a := π ^ 2 / (α ^ 2 * Ly ^ 2)) (by positivity)
  have bz : (∑' nz : ℤ, Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2)) ≤
      1 + α * Lz / √π := by
    rw [← hsqrt_id hLz]
    exact tsum_int_exp_neg_sq_le (a := π ^ 2 / (α ^ 2 * Lz ^ 2)) (by positivity)
  have hgy_nn : 0 ≤ ∑' ny : ℤ, Real.exp (-(π ^ 2 / (α ^ 2 * Ly ^ 2)) * (ny : ℝ) ^ 2) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hgz_nn : 0 ≤ ∑' nz : ℤ, Real.exp (-(π ^ 2 / (α ^ 2 * Lz ^ 2)) * (nz : ℝ) ^ 2) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hbxy := mul_le_mul bx by_le hgy_nn (by positivity)
  have hbxyz := mul_le_mul hbxy bz hgz_nn (by positivity)
  linarith

/-- In the macroscopic box regime $\alpha L_x, \alpha L_y, \alpha L_z \ge \sqrt{\pi}$, the
normalizing constant satisfies $S \le \frac{8 \alpha^3 L_x L_y L_z}{\pi^{3/2}}$. -/
theorem rbeNormConst_le_eight_mul_vol {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) (hαx : √π ≤ α * Lx) (hαy : √π ≤ α * Ly) (hαz : √π ≤ α * Lz) :
    rbeNormConst Lx Ly Lz α ≤ 8 * α ^ 3 * (Lx * Ly * Lz) / (π * √π) := by
  have hspi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have hx1 : 1 + α * Lx / √π ≤ 2 * (α * Lx / √π) := by
    have : 1 ≤ α * Lx / √π := (one_le_div hspi).mpr hαx
    linarith
  have hy1 : 1 + α * Ly / √π ≤ 2 * (α * Ly / √π) := by
    have : 1 ≤ α * Ly / √π := (one_le_div hspi).mpr hαy
    linarith
  have hz1 : 1 + α * Lz / √π ≤ 2 * (α * Lz / √π) := by
    have : 1 ≤ α * Lz / √π := (one_le_div hspi).mpr hαz
    linarith
  have hprod : (1 + α * Lx / √π) * (1 + α * Ly / √π) * (1 + α * Lz / √π) ≤
      8 * α ^ 3 * (Lx * Ly * Lz) / (π * √π) := by
    calc
      (1 + α * Lx / √π) * (1 + α * Ly / √π) * (1 + α * Lz / √π)
          ≤ (2 * (α * Lx / √π)) * (2 * (α * Ly / √π)) * (2 * (α * Lz / √π)) := by
            gcongr
      _ = 8 * α ^ 3 * (Lx * Ly * Lz) / (√π ^ 2 * √π) := by ring
      _ = 8 * α ^ 3 * (Lx * Ly * Lz) / (π * √π) := by rw [Real.sq_sqrt pi_pos.le]
  linarith [rbeNormConst_le_prod hLx hLy hLz hα]

/-- **Counterexample to literal Eq. (2.23)** (`\label{eq::Sa}`, `new.tex:420`): at $L_x = 1/2$,
$L_y = 1/2$, $L_z = 2\pi$, and $\alpha = 1$, $S > \alpha^3 (L_x L_y L_z) / \pi^{3/2}$. -/
theorem rbeNormConst_gt_literal_eq_Sa :
    (1 : ℝ) ^ 3 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) * (2 * π)) / π ^ (3 / 2 : ℝ) <
      rbeNormConst (1 / 2) (1 / 2) (2 * π) 1 := by
  let n₁ : {n : ℤ × ℤ × ℤ // n ≠ 0} := ⟨(0, 0, 1), fun h ↦ by
    have : (1 : ℤ) = 0 := congrArg (fun p ↦ p.2.2) h; omega⟩
  let n₂ : {n : ℤ × ℤ × ℤ // n ≠ 0} := ⟨(0, 0, -1), fun h ↦ by
    have : (-1 : ℤ) = 0 := congrArg (fun p ↦ p.2.2) h; omega⟩
  have hne : n₁ ≠ n₂ := fun h ↦ by
    have : (1 : ℤ) = -1 := congrArg (fun p ↦ p.1.2.2) h; omega
  have hpair_le : Real.exp (-‖recipVec3D (1 / 2) (1 / 2) (2 * π) n₁.1‖ ^ 2 / (4 * 1 ^ 2)) +
      Real.exp (-‖recipVec3D (1 / 2) (1 / 2) (2 * π) n₂.1‖ ^ 2 / (4 * 1 ^ 2)) ≤
      rbeNormConst (1 / 2) (1 / 2) (2 * π) 1 := by
    have hp := (summable_rbeNormConst (Lx := 1 / 2) (Ly := 1 / 2) (Lz := 2 * π) (α := 1)
      (by norm_num) (by norm_num) (by positivity) (by norm_num)).sum_le_tsum {n₁, n₂}
      fun _ _ ↦ (Real.exp_pos _).le
    rwa [Finset.sum_pair hne, ← rbeNormConst_def] at hp
  have hk1 : ‖recipVec3D (1 / 2) (1 / 2) (2 * π) n₁.1‖ ^ 2 = 1 := by
    rw [recipVec3D_def, norm_sq_vec3]; dsimp [n₁]; field_simp [pi_pos.ne']; norm_num
  have hk2 : ‖recipVec3D (1 / 2) (1 / 2) (2 * π) n₂.1‖ ^ 2 = 1 := by
    rw [recipVec3D_def, norm_sq_vec3]; dsimp [n₂]; field_simp [pi_pos.ne']; norm_num
  rw [hk1, hk2] at hpair_le
  have hexp_gt : 1 < 2 * Real.exp (-1 / (4 * 1 ^ 2)) := by
    have he4 : Real.exp (1 / 4) ^ 4 < (2 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      have h1 : (4 : ℕ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    have he_lt : Real.exp (1 / 4) < 2 := by
      by_contra hge; push Not at hge
      have hp : (2 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      linarith
    have hrew : Real.exp (-1 / (4 * 1 ^ 2)) = (Real.exp (1 / 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; norm_num
    rw [hrew, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)]
    exact he_lt
  have hrhs_lt : (1 : ℝ) ^ 3 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) * (2 * π)) / π ^ (3 / 2 : ℝ) < 1 := by
    have hrpow : π ^ (3 / 2 : ℝ) = π * √π := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add pi_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hrpow]
    have hsimp : (1 : ℝ) ^ 3 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) * (2 * π)) / (π * √π) =
        1 / (2 * √π) := by
      field_simp [pi_pos.ne', (Real.sqrt_pos.mpr pi_pos).ne']
    rw [hsimp, div_lt_one (by positivity)]
    have hspi_gt : 1 < √π := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_d2])
    linarith
  linarith

/-! ### 2. Wavevector importance-sampling distribution $\mathscr{P}(\bm{k})$ (`new.tex:391`) -/

/-- Discrete Gaussian wavevector sampling probability
$\mathscr{P}(\bm{k}) = e^{-k^2/(4\alpha^2)} / S$ (`new.tex:391`). -/
def rbeWavevectorProb (Lx Ly Lz α : ℝ) (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) : ℝ :=
  Real.exp (-‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2)) / rbeNormConst Lx Ly Lz α

theorem rbeWavevectorProb_def (Lx Ly Lz α : ℝ) (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) :
    rbeWavevectorProb Lx Ly Lz α n =
      Real.exp (-‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2)) / rbeNormConst Lx Ly Lz α := (rfl)

theorem rbeWavevectorProb_pos {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) :
    0 < rbeWavevectorProb Lx Ly Lz α n :=
  div_pos (Real.exp_pos _) (rbeNormConst_pos hLx hLy hLz hα)

theorem hasSum_rbeWavevectorProb {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) :
    HasSum (rbeWavevectorProb Lx Ly Lz α) 1 := by
  have hS : 0 < rbeNormConst Lx Ly Lz α := rbeNormConst_pos hLx hLy hLz hα
  have hs := ((summable_rbeNormConst hLx hLy hLz hα).hasSum).div_const (rbeNormConst Lx Ly Lz α)
  rw [← rbeNormConst_def, div_self hS.ne'] at hs
  exact hs

/-- Canonical `PMF` carrier for the importance-sampling distribution $\mathscr{P}(\bm{k}) =
e^{-k^2/(4\alpha^2)} / S$ on nonzero reciprocal wavevectors (`new.tex:391`). -/
def rbeWavevectorPMF {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hα : 0 < α) :
    PMF {n : ℤ × ℤ × ℤ // n ≠ 0} :=
  ⟨fun n ↦ ENNReal.ofReal (rbeWavevectorProb Lx Ly Lz α n), by
    let fNN : {n : ℤ × ℤ × ℤ // n ≠ 0} → ℝ≥0 :=
      fun n ↦ Real.toNNReal (rbeWavevectorProb Lx Ly Lz α n)
    have hf_coe : (fun n ↦ (fNN n : ℝ)) = rbeWavevectorProb Lx Ly Lz α := by
      ext n
      exact Real.coe_toNNReal _ (rbeWavevectorProb_pos hLx hLy hLz hα n).le
    have hnn : HasSum fNN 1 := by
      rw [← NNReal.hasSum_coe, NNReal.coe_one, hf_coe]
      exact hasSum_rbeWavevectorProb hLx hLy hLz hα
    exact ENNReal.hasSum_coe.mpr hnn⟩

@[simp]
theorem rbeWavevectorPMF_apply {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) :
    rbeWavevectorPMF hLx hLy hLz hα n = ENNReal.ofReal (rbeWavevectorProb Lx Ly Lz α n) := (rfl)

/-- Bochner expectation formula under `(rbeWavevectorPMF hLx hLy hLz hα).toMeasure`. -/
theorem integral_rbeWavevectorPMF {E_ty : Type*} [NormedAddCommGroup E_ty] [NormedSpace ℝ E_ty]
    [CompleteSpace E_ty] {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz)
    (hα : 0 < α) (g : {n : ℤ × ℤ × ℤ // n ≠ 0} → E_ty)
    (hg : Summable (fun n ↦ rbeWavevectorProb Lx Ly Lz α n * ‖g n‖)) :
    Integrable g (rbeWavevectorPMF hLx hLy hLz hα).toMeasure ∧
      (∫ n, g n ∂(rbeWavevectorPMF hLx hLy hLz hα).toMeasure) =
        ∑' n, rbeWavevectorProb Lx Ly Lz α n • g n := by
  let p := rbeWavevectorPMF hLx hLy hLz hα
  have hmeas_eq : p.toMeasure = Measure.sum (fun n ↦ p n • Measure.dirac n) := by
    ext s hs
    rw [p.toMeasure_apply hs, Measure.sum_apply _ hs]
    refine tsum_congr fun n ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    by_cases hn : n ∈ s <;> simp [hn]
  have hc : ∀ n, p n ≠ ∞ := PMF.apply_ne_top p
  have htoReal : ∀ n, (p n).toReal = rbeWavevectorProb Lx Ly Lz α n := fun n ↦
    ENNReal.toReal_ofReal (rbeWavevectorProb_pos hLx hLy hLz hα n).le
  have hg' : Summable (fun n ↦ (p n).toReal * ‖g n‖) := by simpa only [htoReal] using hg
  rw [hmeas_eq]
  refine ⟨MeasureTheory.integrable_sum_dirac hc hg', ?_⟩
  rw [MeasureTheory.integral_sum_dirac_eq_tsum hc hg']
  exact tsum_congr fun n ↦ by rw [htoReal]

/-! ### 3. Exact 3D Fourier force (`new.tex:378`) via `HasGradientAt` -/

/-- Reusable gradient lemma for planar Fourier phases: for $\bm{w} \in \mathbb{R}^3$, $c \in
\mathbb{R}$, and $z \in \mathbb{C}$, the function $\bm{x} \mapsto
\mathrm{Re}(e^{\mathsf{i}(\langle \bm{w}, \bm{x} \rangle + c)} \bar{z})$ has gradient
$\mathrm{Im}(e^{-\mathsf{i}(\langle \bm{w}, \bm{x} \rangle + c)} z) \bm{w}$ at $\bm{x}$. -/
theorem hasGradientAt_re_cexp_mul_conj (w x : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (z : ℂ) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (Complex.exp (Complex.I * ((⟪w, y⟫ + c : ℝ) : ℂ)) * starRingEnd ℂ z).re)
      (((Complex.exp (-Complex.I * ((⟪w, x⟫ + c : ℝ) : ℂ)) * z).im) • w) x := by
  let dw := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) w
  have hf_lin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, y⟫ + c) dw x := by
    have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, y⟫) dw x := by
      change HasFDerivAt dw dw x
      exact ContinuousLinearMap.hasFDerivAt _
    exact hf1.add_const c
  have hcos : HasFDerivAt (fun y ↦ Real.cos (⟪w, y⟫ + c)) ((-Real.sin (⟪w, x⟫ + c)) • dw) x :=
    HasDerivAt.comp_hasFDerivAt_of_eq x (Real.hasDerivAt_cos (⟪w, x⟫ + c)) hf_lin rfl
  have hsin : HasFDerivAt (fun y ↦ Real.sin (⟪w, y⟫ + c)) (Real.cos (⟪w, x⟫ + c) • dw) x :=
    HasDerivAt.comp_hasFDerivAt_of_eq x (Real.hasDerivAt_sin (⟪w, x⟫ + c)) hf_lin rfl
  have hcomb : HasGradientAt
      (fun y ↦ z.re * Real.cos (⟪w, y⟫ + c) + z.im * Real.sin (⟪w, y⟫ + c))
      ((z.re * (-Real.sin (⟪w, x⟫ + c)) + z.im * Real.cos (⟪w, x⟫ + c)) • w) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf := (hcos.const_mul z.re).add (hsin.const_mul z.im)
    refine hf.congr_fderiv ?_
    dsimp only [dw]
    simp only [← map_smul, ← map_add, smul_smul, add_smul]
  have hfn_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (Complex.exp (Complex.I * ((⟪w, y⟫ + c : ℝ) : ℂ)) * starRingEnd ℂ z).re) =
      fun y ↦ z.re * Real.cos (⟪w, y⟫ + c) + z.im * Real.sin (⟪w, y⟫ + c) := by
    ext y
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hgrad_eq : (z.re * (-Real.sin (⟪w, x⟫ + c)) + z.im * Real.cos (⟪w, x⟫ + c)) =
      (Complex.exp (-Complex.I * ((⟪w, x⟫ + c : ℝ) : ℂ)) * z).im := by
    have harg : -Complex.I * ((⟪w, x⟫ + c : ℝ) : ℂ) =
        ((-(⟪w, x⟫ + c) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [hfn_eq, ← hgrad_eq]
  exact hcomb

/-- Gradient of $|\rho(\bm{k})|^2$ with respect to $\bm{r}_i$:
$\nabla_{\bm{r}_i} |\rho(\bm{k})|^2 = 2 q_i \mathrm{Im}(e^{-\mathsf{i}\bm{k}\cdot\bm{r}_i}
\rho(\bm{k})) \bm{k}$. -/
theorem hasGradientAt_norm_sq_structureFactor (k : EuclideanSpace ℝ (Fin 3)) {N : ℕ}
    (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    HasGradientAt (fun y ↦ ‖structureFactor k q (Function.update r i y)‖ ^ 2)
      ((2 * q i * (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) • k)
      (r i) := by
  classical
  let Z : ℂ := ∑ j ∈ Finset.univ.erase i, (q j : ℂ) * Complex.exp (Complex.I * (⟪k, r j⟫ : ℂ))
  have hsf_split : ∀ y, structureFactor k q (Function.update r i y) =
      (q i : ℂ) * Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) + Z := fun y ↦ by
    rw [structureFactor_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hnorm_eq : ∀ y, ‖structureFactor k q (Function.update r i y)‖ ^ 2 =
      (q i ^ 2 + ‖Z‖ ^ 2) +
        (2 * q i) * (Complex.exp (Complex.I * ((⟪k, y⟫ + 0 : ℝ) : ℂ)) * starRingEnd ℂ Z).re :=
    fun y ↦ by
      rw [hsf_split y]
      have hce : ‖Complex.exp (Complex.I * (⟪k, y⟫ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have h1 : ‖(q i : ℂ) * Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) + Z‖ ^ 2 =
          ‖(q i : ℂ) * Complex.exp (Complex.I * (⟪k, y⟫ : ℂ))‖ ^ 2 + ‖Z‖ ^ 2 +
            2 * ((q i : ℂ) * Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * starRingEnd ℂ Z).re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [h1, norm_mul, hce, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, add_zero,
        mul_assoc, Complex.re_ofReal_mul]
      ring
  have hg0 := hasGradientAt_re_cexp_mul_conj k (r i) 0 Z
  simp only [add_zero] at hg0
  have hg1 : HasGradientAt
      (fun y ↦ (q i ^ 2 + ‖Z‖ ^ 2) +
        (2 * q i) * (Complex.exp (Complex.I * ((⟪k, y⟫ + 0 : ℝ) : ℂ)) * starRingEnd ℂ Z).re)
      ((2 * q i * (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * Z).im) • k) (r i) := by
    simp only [add_zero]
    rw [hasGradientAt_iff_hasFDerivAt] at hg0 ⊢
    have hf := (hasFDerivAt_const (q i ^ 2 + ‖Z‖ ^ 2) (r i)).add (hg0.const_mul (2 * q i))
    refine hf.congr_fderiv ?_
    rw [zero_add, ← (InnerProductSpace.toDual ℝ _).map_smul]
    congr 1
    rw [smul_smul]
  have him_eq : (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * Z).im =
      (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im := by
    have hsf_ri : structureFactor k q r =
        (q i : ℂ) * Complex.exp (Complex.I * (⟪k, r i⟫ : ℂ)) + Z := by
      simpa [Function.update_self] using hsf_split (r i)
    rw [hsf_ri, mul_add, Complex.add_im]
    have hself : Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
        ((q i : ℂ) * Complex.exp (Complex.I * (⟪k, r i⟫ : ℂ))) = (q i : ℂ) := by
      calc
        Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
            ((q i : ℂ) * Complex.exp (Complex.I * (⟪k, r i⟫ : ℂ)))
            = (q i : ℂ) * (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) *
                Complex.exp (Complex.I * (⟪k, r i⟫ : ℂ))) := by ring
        _ = (q i : ℂ) * Complex.exp 0 := by rw [← Complex.exp_add]; congr 2; ring
        _ = (q i : ℂ) := by simp
    rw [hself, Complex.ofReal_im, zero_add]
  rw [← him_eq]
  exact hg1.congr_of_eventuallyEq (Eventually.of_forall hnorm_eq)

/-- Exact 3D Fourier electrostatic force $\bm{F}_i^{\mathrm{Fourier}}$ on the $i$-th particle
(`new.tex:378`). -/
def ewald3DFourierForce (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  -∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
    let k := recipVec3D Lx Ly Lz n.1
    (4 * π * q i / (Lx * Ly * Lz * ‖k‖ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) *
      (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) • k

theorem ewald3DFourierForce_def (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    ewald3DFourierForce Lx Ly Lz α q r i =
      -∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
        let k := recipVec3D Lx Ly Lz n.1
        (4 * π * q i / (Lx * Ly * Lz * ‖k‖ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) *
          (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im) • k := (rfl)

/-- Termwise Fréchet differentiability proving $\bm{F}_i^{\mathrm{Fourier}} =
-\nabla_{\bm{r}_i} U_{\mathrm{Fourier}}(\Omega_{\mathrm{3D}})$ (`new.tex:378`). -/
theorem hasGradientAt_ewald3DFourier {Lx Ly Lz α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz : 0 < Lz) (hα : 0 < α) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    HasGradientAt (fun y ↦ ewald3DFourier Lx Ly Lz α q (Function.update r i y))
      (-ewald3DFourierForce Lx Ly Lz α q r i) (r i) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let fn : {n : ℤ × ℤ × ℤ // n ≠ 0} → E3 → ℝ := fun n y ↦
    let k := recipVec3D Lx Ly Lz n.1
    Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
      ‖structureFactor k q (Function.update r i y)‖ ^ 2
  let gn : {n : ℤ × ℤ × ℤ // n ≠ 0} → E3 → E3 := fun n y ↦
    let k := recipVec3D Lx Ly Lz n.1
    (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
      (2 * q i * (Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) *
        structureFactor k q (Function.update r i y)).im)) • k
  let un : {n : ℤ × ℤ × ℤ // n ≠ 0} → ℝ := fun n ↦
    let k := recipVec3D Lx Ly Lz n.1
    2 * |q i| * (∑ j, |q j|) * (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖)
  have hun : Summable un := by
    let Lmax := max Lx (max Ly Lz)
    have hLmax : 0 < Lmax := lt_max_of_lt_left hLx
    have hs_dom := (summable_rbeNormConst hLx hLy hLz hα).mul_left
      (2 * |q i| * (∑ j, |q j|) * (Lmax / (2 * π)))
    refine hs_dom.of_nonneg_of_le (fun _ ↦ by dsimp [un]; positivity) fun n ↦ ?_
    dsimp [un]
    let k := recipVec3D Lx Ly Lz n.1
    have hk_ge : 2 * π / Lmax ≤ ‖k‖ := two_pi_div_max_le_recipVec3D_norm hLx hLy hLz n.2
    have hinv_le : Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ≤
        (Lmax / (2 * π)) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) := by
      calc
        Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖
            ≤ Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / (2 * π / Lmax) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hk_ge
        _ = (Lmax / (2 * π)) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) := by field_simp
    calc
      2 * |q i| * (∑ j, |q j|) * (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖)
          ≤ 2 * |q i| * (∑ j, |q j|) *
              ((Lmax / (2 * π)) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2))) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = _ := by ring
  have hfn_fderiv : ∀ n y, HasFDerivAt (fn n) (InnerProductSpace.toDual ℝ E3 (gn n y)) y :=
    fun n y ↦ by
      let r' := Function.update r i y
      have hupd : ∀ z, Function.update r' i z = Function.update r i z := fun z ↦ by simp [r']
      have hy_eq : r' i = y := Function.update_self i y r
      have hg := hasGradientAt_norm_sq_structureFactor (recipVec3D Lx Ly Lz n.1) q r' i
      simp only [hupd, hy_eq] at hg
      rw [hasGradientAt_iff_hasFDerivAt] at hg
      have hm := hg.const_mul (Real.exp (-‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2)) /
        ‖recipVec3D Lx Ly Lz n.1‖ ^ 2)
      refine hm.congr_fderiv ?_
      rw [← (InnerProductSpace.toDual ℝ E3).map_smul]
      congr 1
      dsimp [gn, r']
      rw [smul_smul]
  have hgn_norm : ∀ n y, ‖InnerProductSpace.toDual ℝ E3 (gn n y)‖ ≤ un n := fun n y ↦ by
    rw [LinearIsometryEquiv.norm_map]
    dsimp [gn, un]
    let k := recipVec3D Lx Ly Lz n.1
    have hk_ne : ‖k‖ ≠ 0 := (recipVec3D_norm_pos hLx hLy hLz n.2).ne'
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_mul,
      abs_of_pos two_pos]
    have him_le : |(Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) *
        structureFactor k q (Function.update r i y)).im| ≤ ∑ j, |q j| := by
      have hce : ‖Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ))‖ = 1 := by
        have : -Complex.I * (⟪k, y⟫ : ℂ) = ((-⟪k, y⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have h1 := Complex.abs_im_le_norm
        (Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) * structureFactor k q (Function.update r i y))
      rw [norm_mul, hce, one_mul] at h1
      exact h1.trans (norm_structureFactor_le k q (Function.update r i y))
    calc
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
          (2 * |q i| * |(Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) *
            structureFactor k q (Function.update r i y)).im|) * ‖k‖
          ≤ Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖ ^ 2 *
              (2 * |q i| * (∑ j, |q j|)) * ‖k‖ := by gcongr
      _ = 2 * |q i| * (∑ j, |q j|) * (Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / ‖k‖) := by
            field_simp [hk_ne]
  have hfn0 : Summable (fun n ↦ fn n (r i)) := by
    have hs_dom := (summable_exp_neg_sq_recipVec3D_div_sq hLx hLy hLz
      (show 0 < 1 / (4 * α ^ 2) by positivity)).mul_left ((∑ j, |q j|) ^ 2)
    refine hs_dom.of_nonneg_of_le (fun _ ↦ by dsimp [fn]; positivity) fun n ↦ ?_
    dsimp [fn]
    rw [Function.update_eq_self]
    have hsf := norm_sq_structureFactor_le (recipVec3D Lx Ly Lz n.1) q r
    have he : -‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2) =
        -(1 / (4 * α ^ 2)) * ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 := by ring
    rw [he, mul_comm ((∑ j, |q j|) ^ 2)]
    exact mul_le_mul_of_nonneg_left hsf (by positivity)
  have htsum_fd := hasFDerivAt_tsum hun hfn_fderiv hgn_norm hfn0 (r i)
  have hgn_sum : Summable (fun n ↦ gn n (r i)) := by
    refine Summable.of_norm (hun.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have h := hgn_norm n (r i)
    rwa [LinearIsometryEquiv.norm_map] at h
  have hdual_tsum : (∑' n, InnerProductSpace.toDual ℝ E3 (gn n (r i))) =
      InnerProductSpace.toDual ℝ E3 (∑' n, gn n (r i)) :=
    ((InnerProductSpace.toDual ℝ E3).toContinuousLinearEquiv.toContinuousLinearMap.map_tsum
      hgn_sum).symm
  rw [hdual_tsum] at htsum_fd
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfull : HasFDerivAt
      (fun y ↦ ewald3DFourier Lx Ly Lz α q (Function.update r i y))
      ((2 * π / (Lx * Ly * Lz)) • InnerProductSpace.toDual ℝ E3 (∑' n, gn n (r i)) - 0) (r i) :=
    ((htsum_fd.const_mul (2 * π / (Lx * Ly * Lz))).sub
      (hasFDerivAt_const ((α / √π) * ∑ j, q j ^ 2) (r i))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; rw [ewald3DFourier_def])
  have hforce_eq : (2 * π / (Lx * Ly * Lz)) • (∑' n, gn n (r i)) =
      -ewald3DFourierForce Lx Ly Lz α q r i := by
    rw [ewald3DFourierForce_def, neg_neg, ← hgn_sum.tsum_const_smul]
    refine tsum_congr fun n ↦ ?_
    dsimp [gn]
    rw [Function.update_eq_self, smul_smul]
    congr 1
    field_simp [hLx.ne', hLy.ne', hLz.ne']
    ring
  refine hfull.congr_fderiv ?_
  rw [sub_zero, ← (InnerProductSpace.toDual ℝ E3).map_smul, hforce_eq]

/-! ### 4. RBE force estimator, bias errata, and Theorem 2.3 -/

/-- Single-wavevector importance-weighted force summand for particle `i` (matching Eq. (3.23)
`\label{eq::important}` at $M = 0$ and repairing the extra $e^{-k_\ell^2/(4\alpha^2)}$ factor in
literal Eq. (2.20) `\label{eq:forceRBE}`). -/
def rbeSingleSampleForce (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) :
    EuclideanSpace ℝ (Fin 3) :=
  let k := recipVec3D Lx Ly Lz n.1;
  (-(rbeNormConst Lx Ly Lz α * (4 * π * q i / (Lx * Ly * Lz * ‖k‖ ^ 2)) *
      (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im)) • k

theorem rbeSingleSampleForce_def (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) :
    rbeSingleSampleForce Lx Ly Lz α q r i n =
      (let k := recipVec3D Lx Ly Lz n.1;
      (-(rbeNormConst Lx Ly Lz α * (4 * π * q i / (Lx * Ly * Lz * ‖k‖ ^ 2)) *
          (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im)) • k) := (rfl)

/-- Random batch Fourier force estimator $\widetilde{\bm{F}}_i^{\mathrm{Fourier}}$ of batch size
`P` (`\label{eq:forceRBE}`, repaired). -/
def rbeForceEstimator (Lx Ly Lz α : ℝ) {P : ℕ} (batch : Fin P → {n : ℤ × ℤ × ℤ // n ≠ 0})
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / (P : ℝ)) • ∑ l : Fin P, rbeSingleSampleForce Lx Ly Lz α q r i (batch l)

theorem rbeForceEstimator_def (Lx Ly Lz α : ℝ) {P : ℕ} (batch : Fin P → {n : ℤ × ℤ × ℤ // n ≠ 0})
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    rbeForceEstimator Lx Ly Lz α batch q r i =
      (1 / (P : ℝ)) • ∑ l : Fin P, rbeSingleSampleForce Lx Ly Lz α q r i (batch l) := (rfl)

/-- Random batch force fluctuation $\bm{\Xi}_{\bm{F}, i} = \widetilde{\bm{F}}_i^{\mathrm{Fourier}}
- \bm{F}_i^{\mathrm{Fourier}}$ (`new.tex:397`). -/
def rbeForceFluctuation (Lx Ly Lz α : ℝ) {P : ℕ} (batch : Fin P → {n : ℤ × ℤ × ℤ // n ≠ 0})
    {N : ℕ} (q : Fin N → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 3) :=
  rbeForceEstimator Lx Ly Lz α batch q r i - ewald3DFourierForce Lx Ly Lz α q r i

theorem rbeForceFluctuation_def (Lx Ly Lz α : ℝ) {P : ℕ}
    (batch : Fin P → {n : ℤ × ℤ × ℤ // n ≠ 0}) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    rbeForceFluctuation Lx Ly Lz α batch q r i =
      rbeForceEstimator Lx Ly Lz α batch q r i - ewald3DFourierForce Lx Ly Lz α q r i := (rfl)

/-- Literal single-sample summand printed in Eq. (2.20) (`\label{eq:forceRBE}`, `new.tex:381`),
retaining an extra $e^{-k_\ell^2/(4\alpha^2)}$ factor alongside $S$. -/
def rbeSingleSampleForceLiteral (Lx Ly Lz α : ℝ) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) :
    EuclideanSpace ℝ (Fin 3) :=
  let k := recipVec3D Lx Ly Lz n.1;
  (-(rbeNormConst Lx Ly Lz α * (4 * π * q i / (Lx * Ly * Lz * ‖k‖ ^ 2)) *
      Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) *
      (Complex.exp (-Complex.I * (⟪k, r i⟫ : ℂ)) * structureFactor k q r).im)) • k

private def biasDiffTerm (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) : ℝ :=
  let k2 := ((n.1).1 : ℝ) ^ 2 + ((n.1).2.1 : ℝ) ^ 2 + ((n.1).2.2 : ℝ) ^ 2
  (Real.exp (-4 * k2) - Real.exp (-8 * k2)) / k2 *
    (((n.1).2.2 : ℝ) * Real.sin (((n.1).2.2 : ℝ) * (π / 2)))

private def biasDiffPos (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) : ℝ :=
  if |(n.1).2.2| ≤ 1 then biasDiffTerm n else 0

private def biasDiffTail (n : {n : ℤ × ℤ × ℤ // n ≠ 0}) : ℝ :=
  if |(n.1).2.2| ≤ 1 then 0 else biasDiffTerm n

private def biasTailDom (n : ℤ × ℤ × ℤ) : ℝ :=
  Real.exp (-4 * (n.1 : ℝ) ^ 2) *
    (Real.exp (-4 * (n.2.1 : ℝ) ^ 2) *
      (if |n.2.2| ≤ 1 then 0 else Real.exp (-4 * (n.2.2 : ℝ) ^ 2)))

private lemma biasDiffTerm_tsum_pos (hd_sum : Summable biasDiffTerm) :
    0 < ∑' n, biasDiffTerm n := by
  have hd_pos_nn : ∀ n, 0 ≤ biasDiffPos n := fun n ↦ by
    rcases n with ⟨⟨nx, ny, nz⟩, hn0⟩
    rw [biasDiffPos]
    dsimp only
    split_ifs with hz
    · rw [biasDiffTerm]
      dsimp only
      have hk2_nn : 0 ≤ (nx : ℝ) ^ 2 + (ny : ℝ) ^ 2 + (nz : ℝ) ^ 2 := by positivity
      have hexp_ge : Real.exp (-8 * ((nx : ℝ) ^ 2 + (ny : ℝ) ^ 2 + (nz : ℝ) ^ 2)) ≤
          Real.exp (-4 * ((nx : ℝ) ^ 2 + (ny : ℝ) ^ 2 + (nz : ℝ) ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hnsin : 0 ≤ (nz : ℝ) * Real.sin ((nz : ℝ) * (π / 2)) := by
        have hnz_le := abs_le.mp hz
        have hcases : nz = -1 ∨ nz = 0 ∨ nz = 1 := by omega
        rcases hcases with h1 | h0 | h1
        · rw [h1]; simp [Real.sin_pi_div_two]
        · rw [h0]; simp
        · rw [h1]; simp [Real.sin_pi_div_two]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hexp_ge) hk2_nn) hnsin
    · exact le_rfl
  have hd_pos_sum : Summable biasDiffPos :=
    hd_sum.abs.of_nonneg_of_le hd_pos_nn fun n ↦ by
      rw [biasDiffPos]; split_ifs <;> [exact le_abs_self _; exact abs_nonneg _]
  have hd_tail_sum : Summable biasDiffTail := by
    refine Summable.of_abs (hd_sum.abs.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
    rw [biasDiffTail]
    split_ifs <;> simp
  have hd_split : (∑' n, biasDiffTerm n) = (∑' n, biasDiffPos n) + ∑' n, biasDiffTail n := by
    rw [← hd_pos_sum.tsum_add hd_tail_sum]
    refine tsum_congr fun n ↦ ?_
    rw [biasDiffPos, biasDiffTail]; split_ifs <;> ring
  let m1 : {n : ℤ × ℤ × ℤ // n ≠ 0} := ⟨(0, 0, 1), fun h ↦ by
    have : (1 : ℤ) = 0 := congrArg (fun p ↦ p.2.2) h; omega⟩
  let m2 : {n : ℤ × ℤ × ℤ // n ≠ 0} := ⟨(0, 0, -1), fun h ↦ by
    have : (-1 : ℤ) = 0 := congrArg (fun p ↦ p.2.2) h; omega⟩
  have hm_ne : m1 ≠ m2 := fun h ↦ by
    have : (1 : ℤ) = -1 := congrArg (fun p ↦ p.1.2.2) h; omega
  have hpos_lb : Real.exp (-4) ≤ ∑' n, biasDiffPos n := by
    have hp := hd_pos_sum.sum_le_tsum {m1, m2} fun n _ ↦ hd_pos_nn n
    rw [Finset.sum_pair hm_ne] at hp
    have v1 : biasDiffPos m1 = Real.exp (-4) - Real.exp (-8) := by
      simp [biasDiffPos, biasDiffTerm, m1, Real.sin_pi_div_two]
    have v2 : biasDiffPos m2 = Real.exp (-4) - Real.exp (-8) := by
      simp [biasDiffPos, biasDiffTerm, m2, Real.sin_pi_div_two]
    rw [v1, v2] at hp
    have he8 : 2 * Real.exp (-8) ≤ Real.exp (-4) := by
      have he4_gt : (2 : ℝ) ≤ Real.exp 4 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
        linarith
      have hmul := mul_le_mul_of_nonneg_right he4_gt (Real.exp_pos (-8)).le
      rwa [← Real.exp_add, show (4 : ℝ) + -8 = -4 by norm_num] at hmul
    linarith
  have hneg_gt : -(Real.exp (-4)) < ∑' n, biasDiffTail n := by
    have hg1 : Summable (fun m : ℤ ↦ Real.exp (-4 * (m : ℝ) ^ 2)) :=
      summable_int_exp_neg_sq (by norm_num)
    have hgz_tail : Summable (fun m : ℤ ↦
        if |m| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (m : ℝ) ^ 2)) :=
      hg1.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity) fun m ↦ by
        split_ifs <;> [positivity; exact le_rfl]
    have hgyz : Summable (fun p : ℤ × ℤ ↦
        Real.exp (-4 * (p.1 : ℝ) ^ 2) *
          (if |p.2| ≤ 1 then 0 else Real.exp (-4 * (p.2 : ℝ) ^ 2))) :=
      hg1.mul_of_nonneg hgz_tail (fun _ ↦ (Real.exp_pos _).le)
        (fun m ↦ by dsimp only; split_ifs <;> positivity)
    have hg_tail_sum : Summable biasTailDom :=
      hg1.mul_of_nonneg hgyz (fun _ ↦ (Real.exp_pos _).le)
        (fun p ↦ by dsimp only; exact mul_nonneg (Real.exp_pos _).le (by split_ifs <;> positivity))
    have hd_tail_abs : Summable (fun n ↦ |biasDiffTail n|) := hd_tail_sum.abs
    have hle_gtail : (∑' n, |biasDiffTail n|) ≤ ∑' n : ℤ × ℤ × ℤ, biasTailDom n := by
      have h1 : ∀ n : {n : ℤ × ℤ × ℤ // n ≠ 0}, |biasDiffTail n| ≤ biasTailDom n.1 := fun n ↦ by
        rcases n with ⟨⟨nx, ny, nz⟩, hn0⟩
        rw [biasDiffTail, biasTailDom]
        dsimp only
        split_ifs with hz
        · simp
        · push Not at hz
          have hz_int : 2 ≤ |nz| := by
            rcases lt_abs.mp hz with h | h
            · rw [abs_of_pos (by omega)]; omega
            · rw [abs_of_neg (by omega)]; omega
          have hz2 : (2 : ℝ) ≤ |(nz : ℝ)| := by exact_mod_cast hz_int
          rw [biasDiffTerm]
          dsimp only
          let k2 := (nx : ℝ) ^ 2 + (ny : ℝ) ^ 2 + (nz : ℝ) ^ 2
          have hk2_ge : |(nz : ℝ)| ^ 2 ≤ k2 := by
            rw [sq_abs]; dsimp [k2]; nlinarith [sq_nonneg (nx : ℝ), sq_nonneg (ny : ℝ)]
          have hk2_pos : 0 < k2 := by nlinarith
          have hexp_ge : Real.exp (-8 * k2) ≤ Real.exp (-4 * k2) :=
            Real.exp_le_exp.mpr (by dsimp [k2]; linarith)
          rw [abs_mul, abs_div, abs_of_nonneg (sub_nonneg.mpr hexp_ge), abs_of_pos hk2_pos,
            abs_mul]
          have hfrac_le : |(nz : ℝ)| * |Real.sin ((nz : ℝ) * (π / 2))| / k2 ≤ 1 := by
            have hs1 : |Real.sin ((nz : ℝ) * (π / 2))| ≤ 1 := Real.abs_sin_le_one _
            rw [div_le_one hk2_pos]
            nlinarith [abs_nonneg (nz : ℝ)]
          have hexp_prod : Real.exp (-4 * k2) =
              Real.exp (-4 * (nx : ℝ) ^ 2) *
                (Real.exp (-4 * (ny : ℝ) ^ 2) * Real.exp (-4 * (nz : ℝ) ^ 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; dsimp [k2]; congr 1; ring
          calc
            (Real.exp (-4 * k2) - Real.exp (-8 * k2)) / k2 *
                (|(nz : ℝ)| * |Real.sin ((nz : ℝ) * (π / 2))|)
                ≤ Real.exp (-4 * k2) *
                    (|(nz : ℝ)| * |Real.sin ((nz : ℝ) * (π / 2))| / k2) := by
                  have : (Real.exp (-4 * k2) - Real.exp (-8 * k2)) ≤ Real.exp (-4 * k2) := by
                    linarith [Real.exp_pos (-8 * k2)]
                  calc
                    _ = (Real.exp (-4 * k2) - Real.exp (-8 * k2)) *
                          (|(nz : ℝ)| * |Real.sin ((nz : ℝ) * (π / 2))| / k2) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
            _ ≤ Real.exp (-4 * k2) * 1 :=
                  mul_le_mul_of_nonneg_left hfrac_le (Real.exp_pos _).le
            _ = _ := by rw [mul_one, hexp_prod]
      have hcomp := hg_tail_sum.comp_injective
        (Subtype.val_injective (p := fun n : ℤ × ℤ × ℤ ↦ n ≠ 0))
      have hle1 : (∑' n, |biasDiffTail n|) ≤ ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0}, biasTailDom n.1 :=
        hd_tail_abs.tsum_le_tsum h1 hcomp
      have hsplit0 := tsum_split_zero_3D hg_tail_sum
      have hg0 : biasTailDom 0 = 0 := by
        rw [biasTailDom]; simp
      linarith
    have hgtail_prod : (∑' n : ℤ × ℤ × ℤ, biasTailDom n) =
        (∑' m : ℤ, Real.exp (-4 * (m : ℝ) ^ 2)) *
          ((∑' m : ℤ, Real.exp (-4 * (m : ℝ) ^ 2)) *
            ∑' m : ℤ, if |m| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (m : ℝ) ^ 2)) := by
      have hdom_eq : biasTailDom = fun n : ℤ × ℤ × ℤ ↦
          Real.exp (-4 * (n.1 : ℝ) ^ 2) *
            (Real.exp (-4 * (n.2.1 : ℝ) ^ 2) *
              if |n.2.2| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (n.2.2 : ℝ) ^ 2)) := rfl
      rw [hdom_eq]
      have hp1 := hg1.tsum_mul_tsum hgyz (hdom_eq ▸ hg_tail_sum)
      have hp2 := hg1.tsum_mul_tsum hgz_tail hgyz
      rw [← hp1, ← hp2]
    have h1d_le : (∑' m : ℤ, Real.exp (-4 * (m : ℝ) ^ 2)) ≤ 2 := by
      have hb := tsum_int_exp_neg_sq_le (a := 4) (by norm_num)
      have hs_lt : √(π / 4) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])
      linarith
    have hztail_le : (∑' m : ℤ, if |m| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (m : ℝ) ^ 2)) ≤
        4 * Real.exp (-12) := by
      refine Real.tsum_le_of_sum_le (fun m ↦ by split_ifs <;> positivity) fun s ↦ ?_
      let K : ℕ := s.sup Int.natAbs
      have hsub_s : s ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := fun m hm ↦ by
        rw [Finset.mem_Icc]
        have hle : m.natAbs ≤ K := Finset.le_sup hm
        exact abs_le.mp (Int.abs_eq_natAbs m ▸ Nat.cast_le.mpr hle)
      have hle_Icc :
          (∑ m ∈ s, if |m| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (m : ℝ) ^ 2)) ≤
            ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              if |m| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (m : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun m _ _ ↦ by split_ifs <;> positivity
      have hIcc_bound : ∀ k : ℕ,
          (∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            if |m| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (m : ℝ) ^ 2)) ≤
          2 * Real.exp (-12) * ∑ j ∈ Finset.range k, (Real.exp (-4)) ^ j := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            have hdisj1 : (-(k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) ((k + 1 : ℕ) : ℤ) := by simp
            have hins1 : Finset.Icc (-(k + 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ) =
                insert (-(k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) ((k + 1 : ℕ) : ℤ)) := by
              ext x; simp; omega
            have hdisj2 : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by simp
            have hins2 : Finset.Icc (-(k : ℤ)) ((k + 1 : ℕ) : ℤ) =
                insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
              ext x; simp; omega
            rw [hins1, Finset.sum_insert hdisj1, hins2, Finset.sum_insert hdisj2,
              Finset.sum_range_succ]
            by_cases hk0 : k = 0
            · subst hk0
              have habs1 : |(-(0 + 1 : ℕ) : ℤ)| ≤ 1 := by decide
              have habs2 : |((0 + 1 : ℕ) : ℤ)| ≤ 1 := by decide
              simp only [habs1, habs2, ↓reduceIte, Nat.cast_zero, neg_zero, Finset.Icc_self,
                Finset.sum_singleton, abs_zero, zero_le_one, add_zero, Finset.range_zero,
                Finset.sum_empty, pow_zero]
              positivity
            · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
              have habs2 : ¬ |((k + 1 : ℕ) : ℤ)| ≤ 1 := by
                rw [abs_of_nonneg (Nat.cast_nonneg (k + 1))]
                omega
              have habs1 : ¬ |(-(k + 1 : ℕ) : ℤ)| ≤ 1 := by
                rw [abs_neg]
                exact habs2
              simp only [habs1, habs2, ↓reduceIte]
              have hexp_k : Real.exp (-4 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
                  Real.exp (-12) * (Real.exp (-4)) ^ k := by
                rw [← Real.exp_nat_mul, ← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                push_cast
                nlinarith
              have hexp_neg_k :
                  Real.exp (-4 * (((-(k + 1 : ℕ) : ℤ) : ℝ)) ^ 2) =
                    Real.exp (-4 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
                push_cast; ring_nf
              have hexp_pos_k :
                  Real.exp (-4 * ((((k + 1 : ℕ) : ℤ) : ℝ)) ^ 2) =
                    Real.exp (-4 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
                push_cast; rfl
              rw [hexp_neg_k, hexp_pos_k]
              linarith
      have hgeom : (∑ j ∈ Finset.range K, (Real.exp (-4)) ^ j) ≤ 2 := by
        have he4_le : Real.exp (-4) ≤ 1 / 2 := by
          rw [Real.exp_neg]
          have h2 : (2 : ℝ) ≤ Real.exp 4 := by
            linarith [Real.add_one_le_exp (3 : ℝ),
              Real.exp_le_exp.mpr (show (3 : ℝ) ≤ 4 by norm_num)]
          exact (inv_anti₀ two_pos h2).trans (by norm_num)
        calc
          (∑ j ∈ Finset.range K, (Real.exp (-4)) ^ j)
              ≤ ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j :=
                Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (Real.exp_pos _).le he4_le j
          _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
                (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
                  fun _ _ ↦ by positivity
          _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      calc
        (∑ m ∈ s, if |m| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (m : ℝ) ^ 2))
            ≤ _ := hle_Icc
        _ ≤ 2 * Real.exp (-12) * ∑ j ∈ Finset.range K, (Real.exp (-4)) ^ j := hIcc_bound K
        _ ≤ 2 * Real.exp (-12) * 2 :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 4 * Real.exp (-12) := by ring
    have hprod_ub : (∑' n : ℤ × ℤ × ℤ, biasTailDom n) ≤ 16 * Real.exp (-12) := by
      rw [hgtail_prod]
      have hnn1 : 0 ≤ ∑' m : ℤ, Real.exp (-4 * (m : ℝ) ^ 2) :=
        tsum_nonneg fun _ ↦ (Real.exp_pos _).le
      have hnn2 : 0 ≤ ∑' m : ℤ, if |m| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (m : ℝ) ^ 2) :=
        tsum_nonneg fun m ↦ by split_ifs <;> positivity
      have hyz_le :
          (∑' m : ℤ, Real.exp (-4 * (m : ℝ) ^ 2)) *
              (∑' m : ℤ, if |m| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (m : ℝ) ^ 2)) ≤
            2 * (4 * Real.exp (-12)) :=
        mul_le_mul h1d_le hztail_le hnn2 zero_le_two
      calc
        (∑' m : ℤ, Real.exp (-4 * (m : ℝ) ^ 2)) *
            ((∑' m : ℤ, Real.exp (-4 * (m : ℝ) ^ 2)) *
              ∑' m : ℤ, if |m| ≤ 1 then (0 : ℝ) else Real.exp (-4 * (m : ℝ) ^ 2))
            ≤ 2 * (2 * (4 * Real.exp (-12))) :=
              mul_le_mul h1d_le hyz_le (mul_nonneg hnn1 hnn2) zero_le_two
        _ = 16 * Real.exp (-12) := by ring
    have h16_lt : 16 * Real.exp (-12) < Real.exp (-4) := by
      have he8 : (16 : ℝ) < Real.exp 8 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hp : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ zero_le_two h2 8
        rw [← Real.exp_nat_mul] at hp
        norm_num at hp
        linarith
      have hmul := mul_lt_mul_of_pos_right he8 (Real.exp_pos (-12))
      rwa [← Real.exp_add, show (8 : ℝ) + -12 = -4 by norm_num] at hmul
    have hneg_le : -(∑' n, biasDiffTail n) ≤ ∑' n, |biasDiffTail n| := by
      rw [← tsum_neg]
      exact hd_tail_sum.neg.tsum_le_tsum (fun n ↦ neg_le_abs (biasDiffTail n)) hd_tail_abs
    have hneg_lt : -(∑' n, biasDiffTail n) < Real.exp (-4) :=
      hneg_le.trans_lt (hle_gtail.trans_lt (hprod_ub.trans_lt h16_lt))
    linarith
  linarith [hd_split, hpos_lb, hneg_gt]

/-- **Counterexample to literal Eq. (2.20)** (`\label{eq:forceRBE}`, `new.tex:381`): under the
importance-sampling distribution $\mathscr{P}(\bm{k}) = e^{-k^2/(4\alpha^2)} / S$, the literal
formula retaining $e^{-k_\ell^2/(4\alpha^2)}$ is strictly biased ($\mathbb{E}[\widetilde{\bm{F}}]
\neq \bm{F}^{\mathrm{Fourier}}$) on a charge-neutral open-slab configuration with $L_z > H$. -/
theorem rbeForceEstimatorLiteral_biased :
    let Lx : ℝ := 2 * π
    let Ly : ℝ := 2 * π
    let H : ℝ := 3
    let Lz : ℝ := 2 * π
    let α : ℝ := 1 / 4
    let q : Fin 2 → ℝ := ![1, -1]
    let r : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![vec3 0 0 (1 / 4), vec3 0 0 (1 / 4 + π / 2)]
    0 < Lx ∧ 0 < Ly ∧ 0 < H ∧ H < Lz ∧ 0 < α ∧ IsChargeNeutral q ∧ InOpenSlab H r ∧
    PairwiseDistinctMod2D Lx Ly r ∧
    (∫ n, rbeSingleSampleForceLiteral Lx Ly Lz α q r 0 n
      ∂(rbeWavevectorPMF (by positivity : 0 < Lx) (by positivity : 0 < Ly)
        (by positivity : 0 < Lz) (by norm_num : 0 < α)).toMeasure) ≠
      ewald3DFourierForce Lx Ly Lz α q r 0 := by
  intro Lx Ly H Lz α q r
  have hLx : 0 < Lx := by dsimp [Lx]; positivity
  have hLy : 0 < Ly := by dsimp [Ly]; positivity
  have hH : 0 < H := by dsimp [H]; norm_num
  have hHLz : H < Lz := by dsimp [H, Lz]; linarith [Real.pi_gt_d2]
  have hLz : 0 < Lz := hH.trans hHLz
  have hα : 0 < α := by dsimp [α]; norm_num
  have hq : IsChargeNeutral q := by rw [isChargeNeutral_iff, Fin.sum_univ_two]; simp [q]
  have hr_open : InOpenSlab H r := by
    rw [inOpenSlab_iff]
    intro i
    fin_cases i <;> constructor <;> simp [r, H] <;> linarith [Real.pi_gt_d2, Real.pi_lt_four]
  have hr_dist : PairwiseDistinctMod2D Lx Ly r := by
    rw [pairwiseDistinctMod2D_iff]
    intro i j n hne h0
    rcases eq_or_ne i j with rfl | hij
    · have hn0 : n ≠ 0 := fun hn ↦ hne ⟨rfl, hn⟩
      have hsh : latticeShift2D Lx Ly n = 0 := by simpa using h0
      have hx : (n.1 : ℝ) * Lx = 0 := by simpa using congrArg coordX hsh
      have hy : (n.2 : ℝ) * Ly = 0 := by simpa using congrArg coordY hsh
      exact hn0 (Prod.ext
        (Int.cast_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hLx.ne'))
        (Int.cast_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hLy.ne')))
    · have hz : coordZ (r i - r j + latticeShift2D Lx Ly n) = 0 := by
        simpa using congrArg coordZ h0
      fin_cases i <;> fin_cases j <;> simp [r] at hij hz
  refine ⟨hLx, hLy, hH, hHLz, hα, hq, hr_open, hr_dist, ?_⟩
  intro heq
  -- Compare `coordZ` of both sides:
  have hk_vec : ∀ n : ℤ × ℤ × ℤ, recipVec3D Lx Ly Lz n = vec3 (n.1 : ℝ) (n.2.1 : ℝ) (n.2.2 : ℝ) :=
    fun n ↦ by
      rw [recipVec3D_def]
      dsimp [Lx, Ly, Lz]
      congr 1 <;> field_simp [pi_pos.ne']
  have him_val : ∀ n : {n : ℤ × ℤ × ℤ // n ≠ 0},
      (Complex.exp (-Complex.I * (⟪recipVec3D Lx Ly Lz n.1, r 0⟫ : ℂ)) *
        structureFactor (recipVec3D Lx Ly Lz n.1) q r).im =
        -Real.sin (((n.1).2.2 : ℝ) * (π / 2)) :=
    fun n ↦ by
      rcases n with ⟨⟨nx, ny, nz⟩, hn0⟩
      rw [structureFactor_def, Fin.sum_univ_two, hk_vec (nx, ny, nz)]
      have hin0 : ⟪vec3 (nx : ℝ) (ny : ℝ) (nz : ℝ), r 0⟫ = (nz : ℝ) / 4 := by
        have hr0 : r 0 = vec3 0 0 (1 / 4) := rfl
        rw [hr0, inner_eq_coord]; simp only [coordX_vec3, coordY_vec3, coordZ_vec3]; ring
      have hin1 : ⟪vec3 (nx : ℝ) (ny : ℝ) (nz : ℝ), r 1⟫ =
          (nz : ℝ) / 4 + (nz : ℝ) * (π / 2) := by
        have hr1 : r 1 = vec3 0 0 (1 / 4 + π / 2) := rfl
        rw [hr1, inner_eq_coord]; simp only [coordX_vec3, coordY_vec3, coordZ_vec3]; ring
      rw [hin0, hin1]
      have hq0 : q 0 = 1 := rfl
      have hq1 : q 1 = -1 := rfl
      rw [hq0, hq1, mul_add]
      have hc0 : Complex.exp (-Complex.I * (((nz : ℝ) / 4 : ℝ) : ℂ)) *
          ((1 : ℝ) * Complex.exp (Complex.I * (((nz : ℝ) / 4 : ℝ) : ℂ))) = 1 := by
        simp only [Complex.ofReal_one, one_mul, ← Complex.exp_add]
        have : -Complex.I * (((nz : ℝ) / 4 : ℝ) : ℂ) +
            Complex.I * (((nz : ℝ) / 4 : ℝ) : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      have hc1 : Complex.exp (-Complex.I * (((nz : ℝ) / 4 : ℝ) : ℂ)) *
          ((-1 : ℝ) * Complex.exp (Complex.I *
            (((nz : ℝ) / 4 + (nz : ℝ) * (π / 2) : ℝ) : ℂ))) =
          -Complex.exp ((((nz : ℝ) * (π / 2) : ℝ) : ℂ) * Complex.I) := by
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, mul_neg, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hc0, hc1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.one_im, zero_add, Complex.neg_im,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im]
      dsimp only
      ring
  have hS : 0 < rbeNormConst Lx Ly Lz α := rbeNormConst_pos hLx hLy hLz hα
  have hk_one_le : ∀ n : {n : ℤ × ℤ × ℤ // n ≠ 0}, 1 ≤ ‖recipVec3D Lx Ly Lz n.1‖ := fun n ↦ by
    have hge := two_pi_div_max_le_recipVec3D_norm hLx hLy hLz n.2
    have hmax_eq : 2 * π / max Lx (max Ly Lz) = 1 := by
      dsimp [Lx, Ly, Lz]
      rw [max_self, max_self, div_self (by positivity)]
    rwa [hmax_eq] at hge
  have hlit_sum : Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      rbeWavevectorProb Lx Ly Lz α n * ‖rbeSingleSampleForceLiteral Lx Ly Lz α q r 0 n‖) := by
    have hs_dom := (summable_rbeNormConst hLx hLy hLz hα).mul_left (4 * π / (Lx * Ly * Lz))
    refine hs_dom.of_nonneg_of_le (fun n ↦ mul_nonneg (rbeWavevectorProb_pos hLx hLy hLz hα n).le
      (norm_nonneg _)) fun n ↦ ?_
    dsimp [rbeWavevectorProb, rbeSingleSampleForceLiteral]
    let k := recipVec3D Lx Ly Lz n.1
    have hk1 : 1 ≤ ‖k‖ := hk_one_le n
    rw [him_val n, norm_smul, Real.norm_eq_abs, abs_neg]
    have hq0 : q 0 = 1 := rfl
    rw [hq0, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _), abs_neg]
    have hexp_le1 : Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have hsin_le1 : |Real.sin (((n.1).2.2 : ℝ) * (π / 2))| ≤ 1 := Real.abs_sin_le_one _
    have hprod_le : Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / rbeNormConst Lx Ly Lz α *
        (rbeNormConst Lx Ly Lz α * (4 * π * 1 / (Lx * Ly * Lz * ‖k‖ ^ 2)) *
          Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) * |Real.sin (((n.1).2.2 : ℝ) * (π / 2))| * ‖k‖) ≤
        Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / rbeNormConst Lx Ly Lz α *
          (rbeNormConst Lx Ly Lz α * (4 * π * 1 / (Lx * Ly * Lz * ‖k‖ ^ 2)) * 1 * 1 * ‖k‖) := by
      gcongr
    refine hprod_le.trans ?_
    have heq_s : Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) / rbeNormConst Lx Ly Lz α *
        (rbeNormConst Lx Ly Lz α * (4 * π * 1 / (Lx * Ly * Lz * ‖k‖ ^ 2)) * 1 * 1 * ‖k‖) =
        (4 * π / (Lx * Ly * Lz) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2))) / ‖k‖ := by
      field_simp [hS.ne', hLx.ne', hLy.ne', hLz.ne', (zero_lt_one.trans_le hk1).ne']
    rw [heq_s]
    exact div_le_self (by positivity) hk1
  have hint_eq := (integral_rbeWavevectorPMF hLx hLy hLz hα _ hlit_sum).2
  rw [hint_eq] at heq
  -- Apply continuous linear map `projZ := InnerProductSpace.toDual ℝ _ (vec3 0 0 1)`:
  let ez : EuclideanSpace ℝ (Fin 3) := vec3 0 0 1
  let projZ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) ez
  have hproj_apply : ∀ v, projZ v = coordZ v := fun v ↦ by
    simp [projZ, InnerProductSpace.toDual_apply_apply, inner_eq_coord, ez]
  have hsum1 : Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      rbeWavevectorProb Lx Ly Lz α n • rbeSingleSampleForceLiteral Lx Ly Lz α q r 0 n) :=
    Summable.of_norm (hlit_sum.congr fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (rbeWavevectorProb_pos hLx hLy hLz hα n).le])
  have hsum2 : Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      let k := recipVec3D Lx Ly Lz n.1
      (4 * π * q 0 / (Lx * Ly * Lz * ‖k‖ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) *
        (Complex.exp (-Complex.I * (⟪k, r 0⟫ : ℂ)) * structureFactor k q r).im) • k) := by
    have hs_dom := (summable_rbeNormConst hLx hLy hLz hα).mul_left (4 * π / (Lx * Ly * Lz))
    refine Summable.of_norm (hs_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    dsimp only
    let k := recipVec3D Lx Ly Lz n.1
    have hk1 : 1 ≤ ‖k‖ := hk_one_le n
    have hq0 : q 0 = 1 := rfl
    rw [him_val n, hq0, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _), abs_neg]
    calc
      4 * π * 1 / (Lx * Ly * Lz * ‖k‖ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) *
          |Real.sin (((n.1).2.2 : ℝ) * (π / 2))| * ‖k‖
          ≤ 4 * π * 1 / (Lx * Ly * Lz * ‖k‖ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) * 1 * ‖k‖ := by
            gcongr; exact Real.abs_sin_le_one _
      _ = (4 * π / (Lx * Ly * Lz) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2))) / ‖k‖ := by
            field_simp [hLx.ne', hLy.ne', hLz.ne', (zero_lt_one.trans_le hk1).ne']
      _ ≤ 4 * π / (Lx * Ly * Lz) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) :=
            div_le_self (by positivity) hk1
  have hproj_eq := congrArg projZ heq
  rw [ewald3DFourierForce_def, map_neg, projZ.map_tsum hsum1, projZ.map_tsum hsum2] at hproj_eq
  -- Simplify scalar series difference via `biasDiffTerm`:
  have ht1_eq : (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      projZ (rbeWavevectorProb Lx Ly Lz α n • rbeSingleSampleForceLiteral Lx Ly Lz α q r 0 n)) =
      fun n ↦ (4 * π / (Lx * Ly * Lz)) *
        (let k2 := ((n.1).1 : ℝ) ^ 2 + ((n.1).2.1 : ℝ) ^ 2 + ((n.1).2.2 : ℝ) ^ 2
        Real.exp (-8 * k2) / k2 * (((n.1).2.2 : ℝ) * Real.sin (((n.1).2.2 : ℝ) * (π / 2)))) := by
    ext n
    rw [hproj_apply]
    dsimp [rbeWavevectorProb, rbeSingleSampleForceLiteral]
    have hq0 : q 0 = 1 := rfl
    let k2 := ((n.1).1 : ℝ) ^ 2 + ((n.1).2.1 : ℝ) ^ 2 + ((n.1).2.2 : ℝ) ^ 2
    have hk2_eq : ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 = k2 := by
      rw [hk_vec n.1, norm_sq_vec3]
    have hk2_pos : 0 < k2 := by
      rw [← hk2_eq]
      exact sq_pos_of_pos (zero_lt_one.trans_le (hk_one_le n))
    have h4a : 4 * α ^ 2 = 1 / 4 := by dsimp [α]; norm_num
    rw [him_val n, hq0, hk2_eq, hk_vec n.1, coordZ_smul, coordZ_smul, coordZ_vec3, h4a]
    have hexp4 : Real.exp (-k2 / (1 / 4)) = Real.exp (-4 * k2) := by congr 1; ring
    rw [hexp4]
    set e4 := Real.exp (-4 * k2)
    set e8 := Real.exp (-8 * k2)
    have hexp8 : e4 * e4 = e8 := by
      dsimp [e4, e8]; rw [← Real.exp_add]; congr 1; ring
    let sn := Real.sin (((n.1).2.2 : ℝ) * (π / 2))
    change e4 / rbeNormConst Lx Ly Lz α *
        (-(rbeNormConst Lx Ly Lz α * (4 * π * 1 / (Lx * Ly * Lz * k2)) *
          e4 * -sn) * ((n.1).2.2 : ℝ)) =
      (4 * π / (Lx * Ly * Lz)) * (e8 / k2 * (((n.1).2.2 : ℝ) * sn))
    rw [← hexp8]
    field_simp [hS.ne', hLx.ne', hLy.ne', hLz.ne', hk2_pos.ne']
  have ht2_eq : (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      projZ (let k := recipVec3D Lx Ly Lz n.1
        (4 * π * q 0 / (Lx * Ly * Lz * ‖k‖ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) *
          (Complex.exp (-Complex.I * (⟪k, r 0⟫ : ℂ)) * structureFactor k q r).im) • k)) =
      fun n ↦ -(4 * π / (Lx * Ly * Lz)) *
        (let k2 := ((n.1).1 : ℝ) ^ 2 + ((n.1).2.1 : ℝ) ^ 2 + ((n.1).2.2 : ℝ) ^ 2
        Real.exp (-4 * k2) / k2 * (((n.1).2.2 : ℝ) * Real.sin (((n.1).2.2 : ℝ) * (π / 2)))) := by
    ext n
    rw [hproj_apply]
    dsimp only
    have hq0 : q 0 = 1 := rfl
    let k2 := ((n.1).1 : ℝ) ^ 2 + ((n.1).2.1 : ℝ) ^ 2 + ((n.1).2.2 : ℝ) ^ 2
    have hk2_eq : ‖recipVec3D Lx Ly Lz n.1‖ ^ 2 = k2 := by
      rw [hk_vec n.1, norm_sq_vec3]
    have hk2_pos : 0 < k2 := by
      rw [← hk2_eq]
      exact sq_pos_of_pos (zero_lt_one.trans_le (hk_one_le n))
    have h4a : 4 * α ^ 2 = 1 / 4 := by dsimp [α]; norm_num
    rw [him_val n, hq0, hk2_eq, hk_vec n.1, coordZ_smul, coordZ_vec3, h4a]
    have hexp4 : Real.exp (-k2 / (1 / 4)) = Real.exp (-4 * k2) := by congr 1; ring
    rw [hexp4]
    let sn := Real.sin (((n.1).2.2 : ℝ) * (π / 2))
    change 4 * π * 1 / (Lx * Ly * Lz * k2) * Real.exp (-4 * k2) * -sn * ((n.1).2.2 : ℝ) =
      -(4 * π / (Lx * Ly * Lz)) * (Real.exp (-4 * k2) / k2 * (((n.1).2.2 : ℝ) * sn))
    field_simp [hLx.ne', hLy.ne', hLz.ne', hk2_pos.ne']
  let p1 : {n : ℤ × ℤ × ℤ // n ≠ 0} → ℝ := fun n ↦
    projZ (rbeWavevectorProb Lx Ly Lz α n • rbeSingleSampleForceLiteral Lx Ly Lz α q r 0 n)
  let p2 : {n : ℤ × ℤ × ℤ // n ≠ 0} → ℝ := fun n ↦
    projZ (let k := recipVec3D Lx Ly Lz n.1
      (4 * π * q 0 / (Lx * Ly * Lz * ‖k‖ ^ 2) * Real.exp (-‖k‖ ^ 2 / (4 * α ^ 2)) *
        (Complex.exp (-Complex.I * (⟪k, r 0⟫ : ℂ)) * structureFactor k q r).im) • k)
  have hs_p1 : Summable p1 := projZ.summable hsum1
  have hs_p2 : Summable p2 := projZ.summable hsum2
  have hd_zero : ∑' n, biasDiffTerm n = 0 := by
    have hsub := hs_p2.neg.tsum_sub hs_p1
    have hp_eq : (∑' n, -p2 n) - (∑' n, p1 n) = 0 := by
      rw [tsum_neg]
      dsimp [p1, p2]
      rw [hproj_eq, sub_self]
    rw [hp_eq] at hsub
    have hcomb : (fun n ↦ -p2 n - p1 n) = fun n ↦ (4 * π / (Lx * Ly * Lz)) * biasDiffTerm n := by
      ext n
      dsimp [p1, p2]
      rw [congrFun ht2_eq n, congrFun ht1_eq n, biasDiffTerm]
      ring
    rw [hcomb, tsum_mul_left] at hsub
    have hc_pos : 0 < 4 * π / (Lx * Ly * Lz) := by positivity
    exact (mul_eq_zero.mp hsub).resolve_left hc_pos.ne'
  have hd_sum : Summable biasDiffTerm := by
    refine ((hs_p2.neg.sub hs_p1).mul_left ((Lx * Ly * Lz) / (4 * π))).congr fun n ↦ ?_
    dsimp only [Pi.sub_apply, Pi.neg_apply, p1, p2]
    rw [congrFun ht2_eq n, congrFun ht1_eq n, biasDiffTerm]
    field_simp [hLx.ne', hLy.ne', hLz.ne', pi_pos.ne']
  exact (biasDiffTerm_tsum_pos hd_sum).ne' hd_zero

/-- **Counterexample to unscreened Eq. (2.22)** (`\label{eq::32}`, `new.tex:414`): for fixed
$L_x, L_y, \alpha > 0$, the unscreened sum
$\frac{1}{L_x L_y L_z} \sum_{\bm{k} \neq \bm{0}} \frac{e^{-k^2/(4\alpha^2)}}{k^2}$ diverges to
$+\infty$ linearly as $L_z \to \infty$ due to the $(0, 0, \pm 1)$ modes. -/
theorem unscreened_eq32_sum_tendsto_atTop {Lx Ly α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hα : 0 < α) :
    Tendsto (fun Lz : ℝ ↦
      (1 / (Lx * Ly * Lz)) *
        ∑' n : {n : ℤ × ℤ × ℤ // n ≠ 0},
          Real.exp (-‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2)) /
            ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) atTop atTop := by
  let c : ℝ := Real.exp (-1) / (4 * π ^ 2 * Lx * Ly)
  have hc : 0 < c := by dsimp [c]; positivity
  refine tendsto_atTop_mono' atTop (f₁ := fun Lz : ℝ ↦ c * Lz) ?_
    (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop (max 1 (π / α))] with Lz hLz
  have hLz_pos : 0 < Lz := zero_lt_one.trans_le ((le_max_left _ _).trans hLz)
  have hLz_pa : π / α ≤ Lz := (le_max_right _ _).trans hLz
  let n₁ : {n : ℤ × ℤ × ℤ // n ≠ 0} := ⟨(0, 0, 1), fun h ↦ by
    have : (1 : ℤ) = 0 := congrArg (fun p ↦ p.2.2) h; omega⟩
  have hs : Summable (fun n : {n : ℤ × ℤ × ℤ // n ≠ 0} ↦
      Real.exp (-‖recipVec3D Lx Ly Lz n.1‖ ^ 2 / (4 * α ^ 2)) /
        ‖recipVec3D Lx Ly Lz n.1‖ ^ 2) := by
    refine (summable_exp_neg_sq_recipVec3D_div_sq hLx hLy hLz_pos
      (show 0 < 1 / (4 * α ^ 2) by positivity)).congr fun n ↦ ?_
    congr 2; ring
  have hterm_le := hs.le_tsum n₁ fun _ _ ↦ by positivity
  have hk_sq : ‖recipVec3D Lx Ly Lz n₁.1‖ ^ 2 = (2 * π / Lz) ^ 2 := by
    rw [recipVec3D_def, norm_sq_vec3]; dsimp [n₁]; ring
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-(2 * π / Lz) ^ 2 / (4 * α ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hdiv_le : π / (α * Lz) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hLz_pa hα.le
      rwa [mul_div_cancel₀ _ hα.ne'] at hm
    have hsq_le : (π / (α * Lz)) ^ 2 ≤ 1 := by
      nlinarith [ (by positivity : 0 ≤ π / (α * Lz))]
    have hrew : -(2 * π / Lz) ^ 2 / (4 * α ^ 2) = -((π / (α * Lz)) ^ 2) := by
      field_simp [hLz_pos.ne', hα.ne']; ring
    linarith
  rw [hk_sq] at hterm_le
  calc
    c * Lz = (1 / (Lx * Ly * Lz)) * (Real.exp (-1) / (2 * π / Lz) ^ 2) := by
      dsimp [c]; field_simp [hLx.ne', hLy.ne', hLz_pos.ne', pi_pos.ne']; ring
    _ ≤ (1 / (Lx * Ly * Lz)) * (Real.exp (-(2 * π / Lz) ^ 2 / (4 * α ^ 2)) / (2 * π / Lz) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_ge (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hterm_le (by positivity)

end Papers.arxiv_2405_06333

end

end
