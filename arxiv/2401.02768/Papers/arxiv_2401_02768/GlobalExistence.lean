module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02768.GeometryDerivation
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2401_02768.ArzelaAscoliExhaustion
import Papers.arxiv_2401_02768.AsymptoticDecay
import Papers.arxiv_2401_02768.HolderFramework
import Papers.arxiv_2401_02768.InitialRegularization
import Papers.arxiv_2401_02768.LocalizedSchauder
import Papers.arxiv_2401_02768.MaximumPrinciples
import Papers.arxiv_2401_02768.ParabolicHolderAssembly
import Papers.arxiv_2401_02768.SecondOrderBounds
import Papers.arxiv_2401_02768.SmoothExistence
import Papers.arxiv_2401_02768.TheoremOneExistence
import Papers.arxiv_2401_02768.TimeUniformSchauder
import Papers.arxiv_2401_02768.UniformSchauder

/-!
# Global Existence and Decay for Problem Two (Repaired Theorem Two)

Formalizes the repaired global existence, asymptotic decay, and gradient maximum principle for
Problem Two in Jeffres & Solanilla (`arXiv:2401.02768`, `main.tex` L68–74, L338–474) on
`ℝ × [0, ∞)`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `theoremTwo_globalExistence`: for `f : TauCeti.CkHolderSpace 2 α ℝ ℝ` (`0 < α < 1`) with
  `f ≥ m > 0` and `f ≡ c` outside a compact set, there exists a global solution
  `U : ℝ → ℝ → ℝ` belonging to `TauCeti.ParabolicC2HolderSpace α ℝ ℝ hT` for every `T > 0`
  with a `T`-independent global `C^{2+α}` norm bound `B_unif`, solving Gauss curvature flow for
  all `t > 0`, satisfying `U(·, 0) = f`, `m ≤ U ≤ ‖f‖`, `min f' ≤ U_x ≤ max f'`,
  `U(x, t) → c` uniformly on `(0, T)` and `U_x(x, t) → 0` as `|x| → ∞`.
- `theoremTwo_globalExistence_of_pos`: equivalent formulation assuming pointwise positivity
  `0 < f x` and `0 < c` (automatically inferring a uniform positive lower bound `m > 0`).

## Source correspondence

* Section 2, Theorem Two (`main.tex` L68–74) and Section 6 (`main.tex` L338–474):
  compact-perturbation mollification (`InitialRegularization`), finite-interval smooth IBVP
  (`SmoothExistence`), boundary and global gradient maximum principles (`AsymptoticDecay`),
  `[0, 2]` and `T`-independent `[1, T]` Schauder patching (`LocalizedSchauder`,
  `TimeUniformSchauder`), Arzelà–Ascoli exhaustion (`ArzelaAscoliExhaustion`), and uniform
  Gaussian barrier decay (`AsymptoticDecay`).
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (CkHolderSpace ParabolicC2HolderSpace ParabolicSpaceTime)
open scoped ContDiff NNReal BoundedContinuousFunction

/-! ### 1. Global Minimum and Maximum of `f'` for Compactly Constant Data -/

private lemma exists_global_min_max_deriv {f : ℝ → ℝ} {c : ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hf_compact : ∃ R₀ > 0, ∀ x, R₀ < |x| → f x = c) :
    ∃ x_min x_max : ℝ,
      deriv f x_min ≤ 0 ∧ 0 ≤ deriv f x_max ∧
      ∀ y : ℝ, deriv f x_min ≤ deriv f y ∧ deriv f y ≤ deriv f x_max := by
  obtain ⟨R₀, hR₀_pos, hf_const⟩ := hf_compact
  let R' : ℝ := R₀ + 1
  have hR'_nn : 0 ≤ R' := by dsimp only [R']; linarith
  have hderiv_zero : ∀ y : ℝ, R' ≤ |y| → deriv f y = 0 := by
    intro y hy
    have hev : f =ᶠ[𝓝 y] fun _ ↦ c := by
      have ho : IsOpen {z : ℝ | R₀ < |z|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [ho.mem_nhds (by dsimp only [R'] at hy; linarith : R₀ < |y|)] with z hz
      exact hf_const z hz
    exact hev.deriv_eq.trans (deriv_const y c)
  have hcomp : IsCompact (Set.Icc (-R') R') := isCompact_Icc
  have hne : (Set.Icc (-R') R').Nonempty := ⟨0, ⟨by linarith, by linarith⟩⟩
  have hcont : ContinuousOn (deriv f) (Set.Icc (-R') R') :=
    (hf_cd.continuous_deriv le_rfl).continuousOn
  obtain ⟨x_min, _, hmin⟩ := hcomp.exists_isMinOn hne hcont
  obtain ⟨x_max, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  have hR'_mem : R' ∈ Set.Icc (-R') R' := ⟨by linarith, le_rfl⟩
  have hR'_zero : deriv f R' = 0 := hderiv_zero R' (by rw [abs_of_nonneg hR'_nn])
  have hmin_le0 : deriv f x_min ≤ 0 := by rw [← hR'_zero]; exact hmin hR'_mem
  have hmax_ge0 : 0 ≤ deriv f x_max := by rw [← hR'_zero]; exact hmax hR'_mem
  refine ⟨x_min, x_max, hmin_le0, hmax_ge0, fun y ↦ ?_⟩
  by_cases hy : |y| ≤ R'
  · have hy_mem : y ∈ Set.Icc (-R') R' := abs_le.mp hy
    exact ⟨hmin hy_mem, hmax hy_mem⟩
  · push Not at hy
    rw [hderiv_zero y hy.le]
    exact ⟨hmin_le0, hmax_ge0⟩

private lemma exists_positive_lower_bound_of_compact_pos {f : ℝ → ℝ} {c : ℝ}
    (hf_cont : Continuous f) (hc_pos : 0 < c) (hf_pos : ∀ x : ℝ, 0 < f x)
    (hf_compact : ∃ R₀ > 0, ∀ x, R₀ < |x| → f x = c) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, m ≤ f x := by
  obtain ⟨R₀, hR₀_pos, hf_const⟩ := hf_compact
  have hne : (Set.Icc (-R₀) R₀).Nonempty := ⟨0, ⟨by linarith, by linarith⟩⟩
  obtain ⟨x₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf_cont.continuousOn
  refine ⟨min c (f x₀), lt_min hc_pos (hf_pos x₀), fun x ↦ ?_⟩
  by_cases hx : |x| ≤ R₀
  · exact (min_le_right _ _).trans (hmin (abs_le.mp hx))
  · push Not at hx
    rw [hf_const x hx]
    exact min_le_left _ _

/-! ### 2. Repaired Theorem Two: Global Existence, Decay, and Gradient Bound -/

private lemma theoremTwo_approx_sequence {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {m c : ℝ} (hm : 0 < m) (f : CkHolderSpace 2 α ℝ ℝ)
    (hf_lo : ∀ x : ℝ, m ≤ f x) (hf_compact : ∃ R₀ > 0, ∀ x : ℝ, R₀ < |x| → f x = c) :
    ∃ (u : ℕ → ℝ → ℝ → ℝ) (x_min x_max R₀ M_t_unif M₂_unif C_hol2 C_all : ℝ),
      0 < R₀ ∧ (∀ x : ℝ, R₀ < |x| → f x = c) ∧
      0 ≤ M_t_unif ∧ 0 ≤ M₂_unif ∧ 0 < C_hol2 ∧ C_hol2 ≤ C_all ∧
      (∀ y : ℝ, deriv (f : ℝ → ℝ) x_min ≤ deriv (f : ℝ → ℝ) y ∧
        deriv (f : ℝ → ℝ) y ≤ deriv (f : ℝ → ℝ) x_max) ∧
      (∀ (k : ℕ) (x : ℝ), x ∈ Set.Icc (-((k : ℝ) + R₀ + 4)) ((k : ℝ) + R₀ + 4) → ∀ t ≥ 0,
        m ≤ u k x t ∧ u k x t ≤ ‖f‖) ∧
      (∀ (k : ℕ) (x : ℝ), |x| ≤ (k : ℝ) + R₀ + 4 →
        |u k x 0 - f x| ≤ ‖f‖ * (1 / ((k : ℝ) + 1))) ∧
      (∀ (k : ℕ) (x : ℝ), x ∈ Set.Ioo (-((k : ℝ) + R₀ + 4)) ((k : ℝ) + R₀ + 4) → ∀ t > 0,
        IsGaussCurvatureFlowPDE (u k) x t) ∧
      (∀ (k : ℕ) {T : ℝ}, 0 < T →
        ∀ x ∈ Set.Icc (-((k : ℝ) + R₀ + 4)) ((k : ℝ) + R₀ + 4), ∀ t ∈ Set.Icc 0 T,
          deriv (f : ℝ → ℝ) x_min ≤ deriv (fun y ↦ u k y t) x ∧
          deriv (fun y ↦ u k y t) x ≤ deriv (f : ℝ → ℝ) x_max) ∧
      (∀ N k : ℕ, N ≤ k →
        (∀ z ∈ exhaustionBox (fun j ↦ (j : ℝ) + 2) N, ContDiffAt ℝ 3 (uncurry (u k)) z) ∧
        (∀ p ∈ exhaustionBox (fun j ↦ (j : ℝ) + 2) N,
          |u k p.1 p.2| ≤ ‖f‖ ∧ |deriv (fun y ↦ u k y p.2) p.1| ≤ ‖f‖ ∧
          |deriv (deriv (fun y ↦ u k y p.2)) p.1| ≤ M₂_unif ∧
          |deriv (u k p.1) p.2| ≤ M_t_unif) ∧
        (∀ p₁ ∈ exhaustionBox (fun j ↦ (j : ℝ) + 2) N,
          ∀ p₂ ∈ exhaustionBox (fun j ↦ (j : ℝ) + 2) N,
            let d := dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
              (ParabolicSpaceTime.ofCoords p₂.1 p₂.2)
            |u k p₁.1 p₁.2 - u k p₂.1 p₂.2| ≤ C_all * d ^ (α : ℝ) ∧
            |deriv (fun y ↦ u k y p₁.2) p₁.1 - deriv (fun y ↦ u k y p₂.2) p₂.1| ≤
              C_all * d ^ (α : ℝ) ∧
            |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 -
              deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤ C_hol2 * d ^ (α : ℝ) ∧
            |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤ C_hol2 * d ^ (α : ℝ))) := by
  obtain ⟨R₀, hR₀_pos, hf_const⟩ := hf_compact
  let M : ℝ := ‖f‖
  have hf_abs : ∀ x : ℝ, |f x| ≤ M := fun x ↦ (ckHolder_c2_bounds f x).1
  have hf_hi : ∀ x : ℝ, f x ≤ M := fun x ↦ (abs_le.mp (hf_abs x)).2
  have hf_grad : ∀ x : ℝ, |deriv (f : ℝ → ℝ) x| ≤ M := fun x ↦ (ckHolder_c2_bounds f x).2.1
  have hf_grad_Icc : ∀ x : ℝ, -M ≤ deriv (f : ℝ → ℝ) x ∧ deriv (f : ℝ → ℝ) x ≤ M :=
    fun x ↦ abs_le.mp (hf_grad x)
  have hc_eq : f (R₀ + 1) = c := hf_const (R₀ + 1) (by rw [abs_of_pos (by linarith)]; linarith)
  have hcm : m ≤ c := hc_eq ▸ hf_lo (R₀ + 1)
  have hcM : c ≤ M := hc_eq ▸ hf_hi (R₀ + 1)
  have hM_nn : 0 ≤ M := norm_nonneg f
  have hf_cd2 : ContDiff ℝ 2 (f : ℝ → ℝ) := f.contDiff
  have hf_cont : Continuous (f : ℝ → ℝ) := hf_cd2.continuous
  obtain ⟨x_min, x_max, hmgrad_le0, hMgrad_ge0, hf_minmax⟩ :=
    exists_global_min_max_deriv (hf_cd2.of_le one_le_two) ⟨R₀, hR₀_pos, hf_const⟩
  let m_grad : ℝ := deriv (f : ℝ → ℝ) x_min
  let M_grad : ℝ := deriv (f : ℝ → ℝ) x_max
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_le1 : ∀ k, δ k ≤ 1 := fun k ↦ by
    dsimp only [δ]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let f_k : ℕ → ℝ → ℝ := fun k ↦ mollifiedInit (f : ℝ → ℝ) (δ k)
  let R_k : ℕ → ℝ := fun k ↦ (k : ℝ) + R₀ + 4
  have hRk_ge2 : ∀ k, 2 ≤ R_k k := fun k ↦ by
    dsimp only [R_k]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hRk_pos : ∀ k, 0 < R_k k := fun k ↦ by linarith [hRk_ge2 k]
  have hfk_cd_inf : ∀ k, ContDiff ℝ ∞ (f_k k) := fun k ↦ contDiff_mollifiedInit (hδ_pos k) hf_cont
  have hfk_bd : ∀ k x, m ≤ f_k k x ∧ f_k k x ≤ M := fun k x ↦
    mollifiedInit_mem_Icc (hδ_pos k) hf_cont (fun y ↦ ⟨hf_lo y, hf_hi y⟩) x
  have hfk_grad : ∀ k x, |deriv (f_k k) x| ≤ M := fun k x ↦
    abs_le.mpr (deriv_mollifiedInit_mem_Icc (hδ_pos k) (hf_cd2.of_le one_le_two) hf_grad_Icc x)
  have hfk_minmax : ∀ k x, m_grad ≤ deriv (f_k k) x ∧ deriv (f_k k) x ≤ M_grad := fun k x ↦
    deriv_mollifiedInit_mem_Icc (hδ_pos k) (hf_cd2.of_le one_le_two) hf_minmax x
  have hfk_hess : ∀ k x, |deriv (deriv (f_k k)) x| ≤ M := fun k x ↦
    (abs_deriv_deriv_mollifiedInit_le f (hδ_pos k) x).trans (f.norm_iteratedFDeriv_le 2)
  have hfk_hold : ∀ k, HolderWith (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ))) α
      (deriv (deriv (f_k k))) := fun k ↦ holderWith_deriv_deriv_mollifiedInit f (hδ_pos k)
  have hfk_collar : ∀ k x, R_k k - 1 / 4 ≤ |x| → f_k k x = c := fun k x hx ↦
    mollifiedInit_eq_const_of_outside (hδ_pos k) (hδ_le1 k) hf_const (by
      dsimp only [R_k] at hx; linarith [Nat.cast_nonneg (α := ℝ) k])
  let H_f := nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 (f : ℝ → ℝ))
  let B₀_unif : ℝ := M + M + M + (H_f : ℝ)
  have hB₀_nn : 0 ≤ B₀_unif := by dsimp only [B₀_unif]; positivity
  have hfk_ck : ∀ k, ∃ G : CkHolderSpace 2 α ℝ ℝ,
      (∀ x, G x = f_k k x) ∧ ‖G‖ ≤ B₀_unif := fun k ↦
    ckHolderSpace_of_c2_holder hM_nn hM_nn hM_nn ((hfk_cd_inf k).of_le (by simp))
      (fun x ↦ abs_le.mpr ⟨by linarith [(hfk_bd k x).1], (hfk_bd k x).2⟩)
      (hfk_grad k) (hfk_hess k) (hfk_hold k)
  let u₀_hol : ℕ → CkHolderSpace 2 α ℝ ℝ := fun k ↦ (hfk_ck k).choose
  have hu0_hol_eq : ∀ k x, u₀_hol k x = f_k k x := fun k ↦ (hfk_ck k).choose_spec.1
  have hu0_hol_bd : ∀ k, ‖u₀_hol k‖ ≤ B₀_unif := fun k ↦ (hfk_ck k).choose_spec.2
  have hsol_ex : ∀ k : ℕ, ∃ u : ℝ → ℝ → ℝ,
      (∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ≥ 0, ContDiffAt ℝ ∞ (uncurry u) (x, t)) ∧
      (∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ≥ 0, m ≤ u x t ∧ u x t ≤ M) ∧
      (∀ x ∈ Set.Icc (-R_k k) (R_k k), u x 0 = f_k k x) ∧
      (∀ t ≥ 0, u (-R_k k) t = c ∧ u (R_k k) t = c) ∧
      (∀ x ∈ Set.Ioo (-R_k k) (R_k k), ∀ t > 0,
        IsGaussCurvatureFlowPDE u x t ∧ modifiedParabolicOp m u x t = 0) := fun k ↦
    exists_smooth_finiteInterval_gcf_solution hm hcm hcM (hRk_ge2 k) (hfk_cd_inf k)
      (fun x _ ↦ hfk_bd k x) (fun x _ ↦ hfk_grad k x) (fun x _ ↦ hfk_hess k x) (hfk_collar k)
  let u : ℕ → ℝ → ℝ → ℝ := fun k ↦ (hsol_ex k).choose
  have hu_cd : ∀ k x, x ∈ Set.Icc (-R_k k) (R_k k) → ∀ t ≥ 0,
      ContDiffAt ℝ ∞ (uncurry (u k)) (x, t) := fun k ↦ (hsol_ex k).choose_spec.1
  have hu_bd : ∀ k x, x ∈ Set.Icc (-R_k k) (R_k k) → ∀ t ≥ 0,
      m ≤ u k x t ∧ u k x t ≤ M := fun k ↦ (hsol_ex k).choose_spec.2.1
  have hu_init : ∀ k x, x ∈ Set.Icc (-R_k k) (R_k k) → u k x 0 = f_k k x :=
    fun k ↦ (hsol_ex k).choose_spec.2.2.1
  have hu_bdry : ∀ k t, t ≥ 0 → u k (-R_k k) t = c ∧ u k (R_k k) t = c :=
    fun k ↦ (hsol_ex k).choose_spec.2.2.2.1
  have hu_pde : ∀ k x, x ∈ Set.Ioo (-R_k k) (R_k k) → ∀ t > 0,
      IsGaussCurvatureFlowPDE (u k) x t ∧ modifiedParabolicOp m (u k) x t = 0 :=
    fun k ↦ (hsol_ex k).choose_spec.2.2.2.2
  have hu_cd3_all : ∀ k (T : ℝ), ∀ z ∈ Set.Icc (-R_k k) (R_k k) ×ˢ Set.Icc 0 T,
      ContDiffAt ℝ 3 (uncurry (u k)) z := fun k T z hz ↦
    (hu_cd k z.1 hz.1 z.2 hz.2.1).of_le (by norm_num)
  have hu_grad_minmax : ∀ k {T : ℝ}, 0 < T →
      ∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ∈ Set.Icc 0 T,
        m_grad ≤ deriv (fun y ↦ u k y t) x ∧ deriv (fun y ↦ u k y t) x ≤ M_grad := by
    intro k T hT_pos
    have hcd3 := hu_cd3_all k T
    have hc21 := c21_hyps_of_contDiff3 hcd3
    have hinit_grad : ∀ x ∈ Set.Icc (-R_k k) (R_k k),
        deriv (fun y ↦ u k y 0) x = deriv (f_k k) x :=
      smooth_spatialDeriv_at_zero_eq (hRk_pos k) hT_pos (hfk_cd_inf k) hcd3 (hu_init k)
    have hbdry := finiteInterval_bdry_grad_bounds_of_compactData (hRk_pos k) hT_pos hm
      hmgrad_le0 hMgrad_ge0 (fun p hp ↦ (hcd3 p hp).continuousAt.continuousWithinAt)
      (fun x hx ↦ hc21.2.1 x hx 0 (left_mem_Icc.mpr hT_pos.le))
      (fun x hx ↦ by rw [hinit_grad x (Set.Ioo_subset_Icc_self hx)]; exact hfk_minmax k x)
      (fun t ht ↦ hu_bdry k t ht.1)
      (fun x hx t ht ↦ hc21.2.1 x hx t (Set.Ioo_subset_Icc_self ht))
      (fun x hx t ht ↦ hc21.2.2.2.1 x hx t (Set.Ioo_subset_Icc_self ht))
      (fun x hx t ht ↦ hc21.2.2.2.2.2 x (Set.Ioo_subset_Icc_self hx) t ht)
      (fun x hx t ht ↦ (hu_pde k x hx t ht.1).2)
      (fun t ht ↦ by
        have hR' : ContDiffAt ℝ 3 (fun y ↦ u k y t) (R_k k) :=
          (hcd3 (R_k k, t) ⟨⟨by linarith [hRk_pos k], le_rfl⟩, ht⟩).comp (R_k k)
            (contDiffAt_id.prodMk contDiffAt_const)
        have hL' : ContDiffAt ℝ 3 (fun y ↦ u k y t) (-R_k k) :=
          (hcd3 (-R_k k, t) ⟨⟨le_rfl, by linarith [hRk_pos k]⟩, ht⟩).comp (-R_k k)
            (contDiffAt_id.prodMk contDiffAt_const)
        exact ⟨hR'.differentiableAt (by norm_num), hL'.differentiableAt (by norm_num)⟩)
    exact finiteInterval_grad_bounds_of_smooth_sol (hRk_pos k) hT_pos hcd3
      (fun x hx t ht ↦ hm.trans_le (hu_bd k x hx t ht.1).1)
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        linarith)
      (fun x hx ↦ by rw [hinit_grad x hx]; exact hfk_minmax k x)
      (fun t ht ↦ (hbdry t ht).2) (fun t ht ↦ (hbdry t ht).1)
  have hu_grad_abs : ∀ k {T : ℝ}, 0 < T →
      ∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ∈ Set.Icc 0 T,
        |deriv (fun y ↦ u k y t) x| ≤ M := by
    intro k T hT_pos
    have hcd3 := hu_cd3_all k T
    have hc21 := c21_hyps_of_contDiff3 hcd3
    have hinit_grad : ∀ x ∈ Set.Icc (-R_k k) (R_k k),
        deriv (fun y ↦ u k y 0) x = deriv (f_k k) x :=
      smooth_spatialDeriv_at_zero_eq (hRk_pos k) hT_pos (hfk_cd_inf k) hcd3 (hu_init k)
    have hbdry := finiteInterval_bdry_grad_le_of_compactData (hRk_pos k) hT_pos hm
      (fun p hp ↦ (hcd3 p hp).continuousAt.continuousWithinAt)
      (fun x hx ↦ hc21.2.1 x hx 0 (left_mem_Icc.mpr hT_pos.le))
      (fun x hx ↦ by rw [hinit_grad x (Set.Ioo_subset_Icc_self hx)]; exact hfk_grad k x)
      (fun t ht ↦ hu_bdry k t ht.1)
      (fun x hx t ht ↦ hc21.2.1 x hx t (Set.Ioo_subset_Icc_self ht))
      (fun x hx t ht ↦ hc21.2.2.2.1 x hx t (Set.Ioo_subset_Icc_self ht))
      (fun x hx t ht ↦ hc21.2.2.2.2.2 x (Set.Ioo_subset_Icc_self hx) t ht)
      (fun x hx t ht ↦ (hu_pde k x hx t ht.1).2)
      (fun t ht ↦ by
        have hR' : ContDiffAt ℝ 3 (fun y ↦ u k y t) (R_k k) :=
          (hcd3 (R_k k, t) ⟨⟨by linarith [hRk_pos k], le_rfl⟩, ht⟩).comp (R_k k)
            (contDiffAt_id.prodMk contDiffAt_const)
        have hL' : ContDiffAt ℝ 3 (fun y ↦ u k y t) (-R_k k) :=
          (hcd3 (-R_k k, t) ⟨⟨le_rfl, by linarith [hRk_pos k]⟩, ht⟩).comp (-R_k k)
            (contDiffAt_id.prodMk contDiffAt_const)
        exact ⟨hR'.differentiableAt (by norm_num), hL'.differentiableAt (by norm_num)⟩)
    have hbd := finiteInterval_grad_bounds_of_smooth_sol (hRk_pos k) hT_pos hcd3
      (fun x hx t ht ↦ hm.trans_le (hu_bd k x hx t ht.1).1)
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        linarith)
      (fun x hx ↦ by rw [hinit_grad x hx]; exact abs_le.mp (hfk_grad k x))
      (fun t ht ↦ abs_le.mp (hbdry t ht).2) (fun t ht ↦ abs_le.mp (hbdry t ht).1)
    exact fun x hx t ht ↦ abs_le.mpr (hbd x hx t ht)
  let M_t0 : ℝ := M / m
  let M_t_init : ℝ := M_t0 + (1 / m ^ 2) * M ^ 2 + ((1 / m ^ 2) * M ^ 4 / m ^ 3 + 1) * 2
  let M₂_init : ℝ := M * (1 + M ^ 2) ^ (3 / 2 : ℝ) * M_t_init
  have hMt_init_nn : 0 ≤ M_t_init := by dsimp only [M_t_init, M_t0]; positivity
  have hM₂_init_nn : 0 ≤ M₂_init := by dsimp only [M₂_init]; positivity
  have hut0_bd : ∀ k, ∀ x ∈ Set.Icc (-R_k k) (R_k k), |deriv (u k x) 0| ≤ M_t0 := fun k ↦
    smooth_timeDeriv_at_zero_bound (hRk_pos k) (by norm_num : (0 : ℝ) < 2) hm (hfk_cd_inf k)
      (hu_cd3_all k 2) (fun x hx t ht ↦ (hu_bd k x hx t ht.1).1) (hu_init k)
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        linarith)
      (fun x _ ↦ hfk_hess k x)
  have hu_t_init_bd : ∀ k, ∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ∈ Set.Icc (0 : ℝ) 2,
      |deriv (u k x) t| ≤ M_t_init := fun k ↦
    finiteInterval_timeDeriv_abs_le (hRk_pos k) (by norm_num : (0 : ℝ) < 2) hm (hu_cd3_all k 2)
      (fun x hx t ht ↦ (hu_bd k x hx t ht.1).1) (hu_grad_abs k (by norm_num : (0 : ℝ) < 2))
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        linarith)
      (fun t ht ↦ (hu_bdry k t ht.1).1) (fun t ht ↦ (hu_bdry k t ht.1).2) (hut0_bd k)
  have hu_xx_init_bd : ∀ k, ∀ x ∈ Set.Icc (-R_k k) (R_k k), ∀ t ∈ Set.Icc (0 : ℝ) 2,
      |deriv (deriv (fun y ↦ u k y t)) x| ≤ M₂_init := fun k ↦
    finiteInterval_secondSpatialDeriv_abs_le (hRk_pos k) (by norm_num : (0 : ℝ) < 2) hm
      (hu_cd3_all k 2) (fun x hx t ht ↦ (hu_bd k x hx t ht.1).1)
      (fun x hx t ht ↦ (hu_bd k x hx t ht.1).2) (hu_grad_abs k (by norm_num : (0 : ℝ) < 2))
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        linarith)
      (fun t ht ↦ (hu_bdry k t ht.1).1) (fun t ht ↦ (hu_bdry k t ht.1).2) (hut0_bd k)
  obtain ⟨C_loc0, hCloc0_pos, hloc0_sch⟩ :=
    finiteInterval_uniform_c2alpha_on_interval hα₀ hα₁ hm (hcm.trans hcM)
      hM_nn hMt_init_nn hM₂_init_nn hB₀_nn
  obtain ⟨C_patch, hCpatch_pos, hpatch⟩ :=
    timeIndependent_global_c2alpha_patch hα₀ hα₁ hm (hcm.trans hcM) hM_nn
  let M_t_unif : ℝ := max M_t_init C_patch
  let M₂_unif : ℝ := max M₂_init C_patch
  have hMt_unif_nn : 0 ≤ M_t_unif := le_trans hMt_init_nn (le_max_left _ _)
  have hM₂_unif_nn : 0 ≤ M₂_unif := le_trans hM₂_init_nn (le_max_left _ _)
  let C_hol2 : ℝ := max (max C_loc0 C_patch) (2 * max M_t_unif M₂_unif)
  have hChol2_pos : 0 < C_hol2 :=
    lt_of_lt_of_le (lt_of_lt_of_le hCloc0_pos (le_max_left _ _)) (le_max_left _ _)
  let C_all : ℝ := max C_hol2 (max (3 * M + M_t_unif) (2 * M + 2 * M_t_unif + 3 * M₂_unif))
  let T_box : ℕ → ℝ := fun j ↦ (j : ℝ) + 2
  have hu_box_bound : ∀ N k : ℕ, N ≤ k →
      (∀ z ∈ exhaustionBox T_box N, ContDiffAt ℝ 3 (uncurry (u k)) z) ∧
      (∀ p ∈ exhaustionBox T_box N,
        |u k p.1 p.2| ≤ M ∧ |deriv (fun y ↦ u k y p.2) p.1| ≤ M ∧
        |deriv (deriv (fun y ↦ u k y p.2)) p.1| ≤ M₂_unif ∧ |deriv (u k p.1) p.2| ≤ M_t_unif) ∧
      (∀ p₁ ∈ exhaustionBox T_box N, ∀ p₂ ∈ exhaustionBox T_box N,
        let d := dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
          (ParabolicSpaceTime.ofCoords p₂.1 p₂.2)
        |u k p₁.1 p₁.2 - u k p₂.1 p₂.2| ≤ C_all * d ^ (α : ℝ) ∧
        |deriv (fun y ↦ u k y p₁.2) p₁.1 - deriv (fun y ↦ u k y p₂.2) p₂.1| ≤
          C_all * d ^ (α : ℝ) ∧
        |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 -
          deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤ C_hol2 * d ^ (α : ℝ) ∧
        |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤ C_hol2 * d ^ (α : ℝ)) := by
    intro N k hk
    let R₀' : ℝ := (N : ℝ) + 1
    have hR₀'_nn : 0 ≤ R₀' := by dsimp only [R₀']; positivity
    have hR₀'_ge1 : 1 ≤ R₀' := by dsimp only [R₀']; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hR₀'_le2 : R₀' + 2 ≤ R_k k := by
      have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
      dsimp only [R₀', R_k]; linarith
    have hR₀'_le1 : R₀' + 1 ≤ R_k k := by linarith
    have hsub_Icc : Set.Icc (-R₀') R₀' ⊆ Set.Icc (-R_k k) (R_k k) := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hTN_ge1 : (1 : ℝ) ≤ T_box N := by
      dsimp only [T_box]; linarith [Nat.cast_nonneg (α := ℝ) N]
    have hTN_pos : 0 < T_box N := by linarith
    have hcd3_TN := hu_cd3_all k (T_box N)
    have hcd3_2 := hu_cd3_all k 2
    have hgrad_TN := hu_grad_abs k hTN_pos
    obtain ⟨hpatch_bd, hpatch_hol⟩ := hpatch hR₀'_le2 hTN_ge1 hcd3_TN
      (fun x hx t ht ↦ hu_bd k x hx t ht.1) hgrad_TN
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        rw [gcfDiffusivity_apply, one_div_mul_eq_div]; linarith)
    have hsch0 := hloc0_sch hR₀'_nn hR₀'_le1 (by norm_num : (0 : ℝ) < 2) (u₀_hol k) (hu0_hol_bd k)
      hcd3_2 (fun x hx t ht ↦ (hu_bd k x hx t ht.1).1) (fun x hx t ht ↦ (hu_bd k x hx t ht.1).2)
      (hu_grad_abs k (by norm_num : (0 : ℝ) < 2)) (hu_t_init_bd k) (hu_xx_init_bd k)
      (fun x hx ↦ by rw [hu0_hol_eq, hu_init k x hx])
      (fun x hx t ht ↦ by
        have hp := (isGaussCurvatureFlowPDE_iff (u k) x t).mp (hu_pde k x hx t ht.1).1
        rw [gcfDiffusivity_apply, one_div_mul_eq_div]; linarith)
    have hpt_bd : ∀ p ∈ exhaustionBox T_box N,
        |u k p.1 p.2| ≤ M ∧ |deriv (fun y ↦ u k y p.2) p.1| ≤ M ∧
        |deriv (deriv (fun y ↦ u k y p.2)) p.1| ≤ M₂_unif ∧ |deriv (u k p.1) p.2| ≤ M_t_unif := by
      intro p hp
      have hp' := mem_exhaustionBox.mp hp
      have hb := hu_bd k p.1 (hsub_Icc hp'.1) p.2 hp'.2.1
      refine ⟨abs_le.mpr ⟨by linarith, hb.2⟩, hgrad_TN p.1 (hsub_Icc hp'.1) p.2 hp'.2, ?_, ?_⟩
      · rcases le_total p.2 2 with hle2 | hge2
        · exact (hu_xx_init_bd k p.1 (hsub_Icc hp'.1) p.2 ⟨hp'.2.1, hle2⟩).trans
            (le_max_left _ _)
        · exact (hpatch_bd p.1 hp'.1 p.2 ⟨by linarith, hp'.2.2⟩).2.trans (le_max_right _ _)
      · rcases le_total p.2 2 with hle2 | hge2
        · exact (hu_t_init_bd k p.1 (hsub_Icc hp'.1) p.2 ⟨hp'.2.1, hle2⟩).trans
            (le_max_left _ _)
        · exact (hpatch_bd p.1 hp'.1 p.2 ⟨by linarith, hp'.2.2⟩).1.trans (le_max_right _ _)
    have hc21 := c21_hyps_of_contDiff3 hcd3_TN
    have hval_grad := holderBound_val_grad_of_c21 hR₀'_ge1 hTN_pos (by exact_mod_cast hα₀.le)
      (by exact_mod_cast hα₁.le)
      (fun t ht ↦ (hc21.1 t ht).mono hsub_Icc)
      (fun y hy t ht ↦ hc21.2.1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩ t ht)
      (fun t ht ↦ (hc21.2.2.1 t ht).mono hsub_Icc)
      (fun y hy t ht ↦ hc21.2.2.2.1 y ⟨by linarith [hy.1], by linarith [hy.2]⟩ t ht)
      (fun y hy ↦ hc21.2.2.2.2.1 y (hsub_Icc hy))
      (fun y hy s hs ↦ hc21.2.2.2.2.2 y (hsub_Icc hy) s hs)
      (fun y hy t ht ↦ (hpt_bd (y, t) (mem_exhaustionBox.mpr ⟨hy, ht⟩)).1)
      (fun y hy t ht ↦ (hpt_bd (y, t) (mem_exhaustionBox.mpr ⟨hy, ht⟩)).2.1)
      (fun y hy t ht ↦ (hpt_bd (y, t) (mem_exhaustionBox.mpr ⟨hy, ht⟩)).2.2.2)
      (fun y hy t ht ↦ (hpt_bd (y, t) (mem_exhaustionBox.mpr ⟨hy, ht⟩)).2.2.1)
    refine ⟨fun z hz ↦ hcd3_TN z ⟨hsub_Icc (mem_exhaustionBox.mp hz).1,
        (mem_exhaustionBox.mp hz).2⟩, hpt_bd, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    have hp₁' := mem_exhaustionBox.mp hp₁
    have hp₂' := mem_exhaustionBox.mp hp₂
    set d := dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
      (ParabolicSpaceTime.ofCoords p₂.1 p₂.2)
    have hd_pow_nn : 0 ≤ d ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    obtain ⟨h0, h1⟩ := hval_grad p₁.1 hp₁'.1 p₁.2 hp₁'.2 p₂.1 hp₂'.1 p₂.2 hp₂'.2
    have h0_le : 2 * M + M + M_t_unif ≤ C_all := by
      have : 3 * M + M_t_unif ≤ C_all := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have h1_le : 2 * M + 2 * M_t_unif + 3 * M₂_unif ≤ C_all :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2_hol :
        |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 - deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤
          C_hol2 * d ^ (α : ℝ) ∧
        |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤ C_hol2 * d ^ (α : ℝ) := by
      by_cases h02 : p₁.2 ≤ 2 ∧ p₂.2 ≤ 2
      · obtain ⟨ht, hxx⟩ := hsch0 p₁.1 hp₁'.1 p₁.2 ⟨hp₁'.2.1, h02.1⟩
          p₂.1 hp₂'.1 p₂.2 ⟨hp₂'.2.1, h02.2⟩
        have hc : C_loc0 ≤ C_hol2 := (le_max_left _ _).trans (le_max_left _ _)
        exact ⟨hxx.trans (mul_le_mul_of_nonneg_right hc hd_pow_nn),
          ht.trans (mul_le_mul_of_nonneg_right hc hd_pow_nn)⟩
      · by_cases h1T : 1 ≤ p₁.2 ∧ 1 ≤ p₂.2
        · obtain ⟨ht, hxx⟩ := hpatch_hol p₁.1 hp₁'.1 p₁.2 ⟨h1T.1, hp₁'.2.2⟩
            p₂.1 hp₂'.1 p₂.2 ⟨h1T.2, hp₂'.2.2⟩
          have hc : C_patch ≤ C_hol2 := (le_max_right _ _).trans (le_max_left _ _)
          exact ⟨hxx.trans (mul_le_mul_of_nonneg_right hc hd_pow_nn),
            ht.trans (mul_le_mul_of_nonneg_right hc hd_pow_nn)⟩
        · have hdt : 1 < |p₁.2 - p₂.2| := by
            rcases lt_or_ge p₁.2 1 with h1 | h1
            · have h2 : 2 < p₂.2 := by by_contra! hle; exact h02 ⟨by linarith, hle⟩
              rw [abs_of_neg (by linarith)]; linarith
            · have h2 : p₂.2 < 1 := by by_contra! hle; exact h1T ⟨h1, hle⟩
              have h1' : 2 < p₁.2 := by by_contra! hle; exact h02 ⟨hle, by linarith⟩
              rw [abs_of_pos (by linarith)]; linarith
          have hd_ge1 : 1 ≤ d := by
            dsimp only [d]
            rw [ParabolicSpaceTime.dist_ofCoords, Real.dist_eq]
            have hrt : 1 ≤ Real.sqrt |p₁.2 - p₂.2| := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdt.le
            linarith [abs_nonneg (p₁.1 - p₂.1)]
          have h1_pow : 1 ≤ d ^ (α : ℝ) := Real.one_le_rpow hd_ge1 α.coe_nonneg
          have bxx1 := (hpt_bd p₁ hp₁).2.2.1
          have bxx2 := (hpt_bd p₂ hp₂).2.2.1
          have bt1 := (hpt_bd p₁ hp₁).2.2.2
          have bt2 := (hpt_bd p₂ hp₂).2.2.2
          have hxx_abs :
              |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 -
                deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤ 2 * max M_t_unif M₂_unif :=
            (abs_sub _ _).trans (by linarith [le_max_right M_t_unif M₂_unif])
          have ht_abs : |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤
              2 * max M_t_unif M₂_unif :=
            (abs_sub _ _).trans (by linarith [le_max_left M_t_unif M₂_unif])
          have hcm : 2 * max M_t_unif M₂_unif ≤ C_hol2 := le_max_right _ _
          exact ⟨hxx_abs.trans (by nlinarith), ht_abs.trans (by nlinarith)⟩
    exact ⟨h0.trans (mul_le_mul_of_nonneg_right h0_le hd_pow_nn),
      h1.trans (mul_le_mul_of_nonneg_right h1_le hd_pow_nn), h2_hol.1, h2_hol.2⟩
  refine ⟨u, x_min, x_max, R₀, M_t_unif, M₂_unif, C_hol2, C_all, hR₀_pos, hf_const,
    hMt_unif_nn, hM₂_unif_nn, hChol2_pos, le_max_left _ _, hf_minmax, hu_bd, ?_,
    fun k x hx t ht ↦ (hu_pde k x hx t ht).1, hu_grad_minmax, hu_box_bound⟩
  intro k x hx
  rw [hu_init k x (abs_le.mp hx)]
  exact abs_mollifiedInit_sub_le f (hδ_pos k) x

private lemma theoremTwo_exhaustion_limit {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {m c : ℝ} (hm : 0 < m) (f : CkHolderSpace 2 α ℝ ℝ)
    (hf_lo : ∀ x : ℝ, m ≤ f x) (hf_compact : ∃ R₀ > 0, ∀ x : ℝ, R₀ < |x| → f x = c) :
    ∃ (U Ut : ℝ → ℝ → ℝ) (x_min x_max R₀ M_t_unif M₂_unif C_hol2 : ℝ),
      0 < R₀ ∧ (∀ x : ℝ, R₀ < |x| → f x = c) ∧
      0 ≤ M_t_unif ∧ 0 ≤ M₂_unif ∧ 0 < C_hol2 ∧
      (∀ y : ℝ, deriv (f : ℝ → ℝ) x_min ≤ deriv (f : ℝ → ℝ) y ∧
        deriv (f : ℝ → ℝ) y ≤ deriv (f : ℝ → ℝ) x_max) ∧
      (∀ (T : ℝ), 0 < T →
        ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ U y p.2) p.1)
          (Set.univ ×ˢ Set.Icc 0 T)) ∧
      (∀ x : ℝ, ∀ t ≥ 0,
        HasDerivAt (fun y ↦ U y t) (deriv (fun y ↦ U y t) x) x ∧
        HasDerivAt (fun y ↦ deriv (fun z ↦ U z t) y) (deriv (deriv (fun z ↦ U z t)) x) x) ∧
      (∀ (T : ℝ) (hT : 0 < T) (x : ℝ) (t : Set.Icc (0 : ℝ) T),
        HasDerivWithinAt (fun s ↦ U x (Set.projIcc 0 T hT.le s)) (Ut x t) (Set.Icc 0 T) t) ∧
      (∀ x t : ℝ, 0 < t → deriv (U x) t = Ut x t) ∧
      (∀ x : ℝ, ∀ t ≥ 0, m ≤ U x t ∧ U x t ≤ ‖f‖) ∧
      (∀ x : ℝ, ∀ t ≥ 0,
        |U x t| ≤ ‖f‖ ∧ |deriv (fun y ↦ U y t) x| ≤ ‖f‖ ∧
        |deriv (deriv (fun y ↦ U y t)) x| ≤ M₂_unif ∧ |Ut x t| ≤ M_t_unif) ∧
      (∀ x : ℝ, ∀ t ≥ 0,
        deriv (f : ℝ → ℝ) x_min ≤ deriv (fun y ↦ U y t) x ∧
        deriv (fun y ↦ U y t) x ≤ deriv (f : ℝ → ℝ) x_max) ∧
      (∀ x₁ : ℝ, ∀ t₁ ≥ 0, ∀ x₂ : ℝ, ∀ t₂ ≥ 0,
        let d := dist (ParabolicSpaceTime.ofCoords x₁ t₁)
          (ParabolicSpaceTime.ofCoords x₂ t₂)
        |deriv (deriv (fun y ↦ U y t₁)) x₁ - deriv (deriv (fun y ↦ U y t₂)) x₂| ≤
          C_hol2 * d ^ (α : ℝ) ∧
        |Ut x₁ t₁ - Ut x₂ t₂| ≤ C_hol2 * d ^ (α : ℝ)) ∧
      (∀ x : ℝ, U x 0 = f x) ∧
      (∀ x t : ℝ, 0 < t →
        Ut x t = deriv (deriv (fun y ↦ U y t)) x /
          (U x t * (1 + deriv (fun y ↦ U y t) x ^ 2) ^ (3 / 2 : ℝ))) ∧
      (∀ x t : ℝ, 0 < t → IsGaussCurvatureFlowPDE U x t) := by
  let M : ℝ := ‖f‖
  obtain ⟨u, x_min, x_max, R₀, M_t_unif, M₂_unif, C_hol2, C_all, hR₀_pos, hf_const,
      hMt_unif_nn, hM₂_unif_nn, hChol2_pos, hcg, hf_minmax, hu_bd, hu_init_err, hu_pde,
      hu_grad_minmax, hu_box_bound⟩ :=
    theoremTwo_approx_sequence hα₀ hα₁ hm f hf_lo hf_compact
  let T_box : ℕ → ℝ := fun N ↦ (N : ℝ) + 2
  have hT_pos : ∀ N, 0 < T_box N := fun N ↦ by dsimp only [T_box]; positivity
  have hT_mono : Monotone T_box := fun a b hab ↦ by
    dsimp only [T_box]; gcongr
  have hboxes : ∀ N : ℕ, ∃ M₀ M₁' M₂' M_t' C_h : ℝ, ∀ k ≥ N,
      (∀ z ∈ exhaustionBox T_box N, ContDiffAt ℝ 3 (uncurry (u k)) z) ∧
      (∀ p ∈ exhaustionBox T_box N,
        |u k p.1 p.2| ≤ M₀ ∧ |deriv (fun y ↦ u k y p.2) p.1| ≤ M₁' ∧
        |deriv (deriv (fun y ↦ u k y p.2)) p.1| ≤ M₂' ∧ |deriv (u k p.1) p.2| ≤ M_t') ∧
      (∀ p₁ ∈ exhaustionBox T_box N, ∀ p₂ ∈ exhaustionBox T_box N,
        let d := dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
          (ParabolicSpaceTime.ofCoords p₂.1 p₂.2)
        |u k p₁.1 p₁.2 - u k p₂.1 p₂.2| ≤ C_h * d ^ (α : ℝ) ∧
        |deriv (fun y ↦ u k y p₁.2) p₁.1 - deriv (fun y ↦ u k y p₂.2) p₂.1| ≤
          C_h * d ^ (α : ℝ) ∧
        |deriv (deriv (fun y ↦ u k y p₁.2)) p₁.1 -
          deriv (deriv (fun y ↦ u k y p₂.2)) p₂.1| ≤ C_h * d ^ (α : ℝ) ∧
        |deriv (u k p₁.1) p₁.2 - deriv (u k p₂.1) p₂.2| ≤ C_h * d ^ (α : ℝ)) := by
    intro N
    refine ⟨M, M, M₂_unif, M_t_unif, C_all, fun k hk ↦ ?_⟩
    obtain ⟨hcd, hbd, hhol⟩ := hu_box_bound N k hk
    refine ⟨hcd, hbd, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    obtain ⟨h0, h1, hxx, ht⟩ := hhol p₁ hp₁ p₂ hp₂
    have hpow_nn : 0 ≤ dist (ParabolicSpaceTime.ofCoords p₁.1 p₁.2)
        (ParabolicSpaceTime.ofCoords p₂.1 p₂.2) ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    exact ⟨h0, h1, hxx.trans (mul_le_mul_of_nonneg_right hcg hpow_nn),
      ht.trans (mul_le_mul_of_nonneg_right hcg hpow_nn)⟩
  obtain ⟨φ, U, Ut, hφ_mono, hpt_tend, hbox_cont, hx_deriv, ht_deriv, htime_open⟩ :=
    parabolic_diagonal_exhaustion hT_pos hT_mono hα₀ hboxes
  have hx_mem_box : ∀ x t : ℝ, 0 ≤ t →
      (x, t) ∈ exhaustionBox T_box (max (Nat.ceil |x|) (Nat.ceil t)) := by
    intro x t ht_nn
    refine mem_exhaustionBox.mpr ⟨abs_le.mp (le_trans (Nat.le_ceil |x|) ?_), ht_nn,
      le_trans (Nat.le_ceil t) ?_⟩
    · have h1 : (Nat.ceil |x| : ℝ) ≤ max (Nat.ceil |x|) (Nat.ceil t) := by
        exact_mod_cast le_max_left (Nat.ceil |x|) (Nat.ceil t)
      linarith
    · have h2 : (Nat.ceil t : ℝ) ≤ max (Nat.ceil |x|) (Nat.ceil t) := by
        exact_mod_cast le_max_right (Nat.ceil |x|) (Nat.ceil t)
      dsimp only [T_box]; linarith
  have hU_range : ∀ x t : ℝ, 0 ≤ t → m ≤ U x t ∧ U x t ≤ M := by
    intro x t ht_nn
    let N := max (Nat.ceil |x|) (Nat.ceil t)
    have hmem := hx_mem_box x t ht_nn
    have htend := (hpt_tend N x t hmem).1
    have hev : ∀ᶠ k in atTop, m ≤ u (φ k) x t ∧ u (φ k) x t ≤ M := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hx_le : |x| ≤ (φ k : ℝ) + R₀ + 4 := by
        have h1 : (Nat.ceil |x| : ℝ) ≤ φ k := by
          exact_mod_cast (le_max_left _ _).trans (hk.trans (hφ_mono.id_le k))
        linarith [Nat.le_ceil |x|]
      exact hu_bd (φ k) x (abs_le.mp hx_le) t ht_nn
    exact ⟨ge_of_tendsto htend (hev.mono fun _ h ↦ h.1),
      le_of_tendsto htend (hev.mono fun _ h ↦ h.2)⟩
  have hU_bd_all : ∀ x t : ℝ, 0 ≤ t →
      |U x t| ≤ M ∧ |deriv (fun y ↦ U y t) x| ≤ M ∧
      |deriv (deriv (fun y ↦ U y t)) x| ≤ M₂_unif ∧ |Ut x t| ≤ M_t_unif := by
    intro x t ht_nn
    let N := max (Nat.ceil |x|) (Nat.ceil t)
    have hmem := hx_mem_box x t ht_nn
    have hlim := hpt_tend N x t hmem
    have hev : ∀ᶠ k in atTop, |u (φ k) x t| ≤ M ∧
        |deriv (fun y ↦ u (φ k) y t) x| ≤ M ∧
        |deriv (deriv (fun y ↦ u (φ k) y t)) x| ≤ M₂_unif ∧
        |deriv (u (φ k) x) t| ≤ M_t_unif := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦
        (hu_box_bound N (φ k) (hk.trans (hφ_mono.id_le k))).2.1 (x, t) hmem⟩
    exact ⟨le_of_tendsto hlim.1.abs (hev.mono fun _ h ↦ h.1),
      le_of_tendsto hlim.2.1.abs (hev.mono fun _ h ↦ h.2.1),
      le_of_tendsto hlim.2.2.1.abs (hev.mono fun _ h ↦ h.2.2.1),
      le_of_tendsto hlim.2.2.2.abs (hev.mono fun _ h ↦ h.2.2.2)⟩
  have hU_grad_minmax : ∀ x t : ℝ, 0 ≤ t →
      deriv (f : ℝ → ℝ) x_min ≤ deriv (fun y ↦ U y t) x ∧
      deriv (fun y ↦ U y t) x ≤ deriv (f : ℝ → ℝ) x_max := by
    intro x t ht_nn
    let N := max (Nat.ceil |x|) (Nat.ceil t)
    have hmem := hx_mem_box x t ht_nn
    have htend := (hpt_tend N x t hmem).2.1
    have hev : ∀ᶠ k in atTop,
        deriv (f : ℝ → ℝ) x_min ≤ deriv (fun y ↦ u (φ k) y t) x ∧
        deriv (fun y ↦ u (φ k) y t) x ≤ deriv (f : ℝ → ℝ) x_max := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hkn : (N : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      have hx_le : |x| ≤ (φ k : ℝ) + R₀ + 4 := by
        have h1 : (Nat.ceil |x| : ℝ) ≤ N := by exact_mod_cast le_max_left _ _
        linarith [Nat.le_ceil |x|]
      have ht_le : t ≤ T_box N := by
        have h2 : (Nat.ceil t : ℝ) ≤ N := by exact_mod_cast le_max_right _ _
        dsimp only [T_box]; linarith [Nat.le_ceil t]
      exact hu_grad_minmax (φ k) (hT_pos N) x (abs_le.mp hx_le) t ⟨ht_nn, ht_le⟩
    exact ⟨ge_of_tendsto htend (hev.mono fun _ h ↦ h.1),
      le_of_tendsto htend (hev.mono fun _ h ↦ h.2)⟩
  have hU_hold_all : ∀ x₁ : ℝ, ∀ t₁ ≥ 0, ∀ x₂ : ℝ, ∀ t₂ ≥ 0,
      let d := dist (ParabolicSpaceTime.ofCoords x₁ t₁)
        (ParabolicSpaceTime.ofCoords x₂ t₂)
      |deriv (deriv (fun y ↦ U y t₁)) x₁ - deriv (deriv (fun y ↦ U y t₂)) x₂| ≤
        C_hol2 * d ^ (α : ℝ) ∧
      |Ut x₁ t₁ - Ut x₂ t₂| ≤ C_hol2 * d ^ (α : ℝ) := by
    intro x₁ t₁ ht₁ x₂ t₂ ht₂
    let N := max (Nat.ceil (max |x₁| |x₂|)) (Nat.ceil (max t₁ t₂))
    have hx_le : max |x₁| |x₂| ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
    have ht_le : max t₁ t₂ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hx₁_box : (x₁, t₁) ∈ exhaustionBox T_box N :=
      mem_exhaustionBox.mpr ⟨abs_le.mp ((le_max_left _ _).trans (hx_le.trans (by linarith))),
        ht₁, (le_max_left _ _).trans (ht_le.trans (by dsimp only [T_box]; linarith))⟩
    have hx₂_box : (x₂, t₂) ∈ exhaustionBox T_box N :=
      mem_exhaustionBox.mpr ⟨abs_le.mp ((le_max_right _ _).trans (hx_le.trans (by linarith))),
        ht₂, (le_max_right _ _).trans (ht_le.trans (by dsimp only [T_box]; linarith))⟩
    have L₁ := hpt_tend N x₁ t₁ hx₁_box
    have L₂ := hpt_tend N x₂ t₂ hx₂_box
    have hev_hol : ∀ᶠ k in atTop,
        |deriv (deriv (fun y ↦ u (φ k) y t₁)) x₁ -
          deriv (deriv (fun y ↦ u (φ k) y t₂)) x₂| ≤
          C_hol2 * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
            (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) ∧
        |deriv (u (φ k) x₁) t₁ - deriv (u (φ k) x₂) t₂| ≤
          C_hol2 * dist (ParabolicSpaceTime.ofCoords x₁ t₁)
            (ParabolicSpaceTime.ofCoords x₂ t₂) ^ (α : ℝ) := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hhol := (hu_box_bound N (φ k) (hk.trans (hφ_mono.id_le k))).2.2
        (x₁, t₁) hx₁_box (x₂, t₂) hx₂_box
      exact ⟨hhol.2.2.1, hhol.2.2.2⟩
    exact ⟨le_of_tendsto (L₁.2.2.1.sub L₂.2.2.1).abs (hev_hol.mono fun _ h ↦ h.1),
      le_of_tendsto (L₁.2.2.2.sub L₂.2.2.2).abs (hev_hol.mono fun _ h ↦ h.2)⟩
  have hU_init : ∀ x : ℝ, U x 0 = f x := by
    intro x
    let N := max (Nat.ceil |x|) (Nat.ceil (0 : ℝ))
    have hmem := hx_mem_box x 0 le_rfl
    have htend := (hpt_tend N x 0 hmem).1
    have htend_abs : Tendsto (fun k ↦ |u (φ k) x 0 - f x|) atTop (𝓝 |U x 0 - f x|) :=
      (htend.sub tendsto_const_nhds).abs
    have hdelta_tend : Tendsto (fun k : ℕ ↦ M * (1 / ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
      have hnat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.mul (hnat.comp hφ_mono.tendsto_atTop)
    have hev_le : ∀ᶠ k in atTop, |u (φ k) x 0 - f x| ≤ M * (1 / ((φ k : ℝ) + 1)) := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hkn : (N : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      have hx_le : |x| ≤ (φ k : ℝ) + R₀ + 4 := by
        have h1 : (Nat.ceil |x| : ℝ) ≤ N := by exact_mod_cast le_max_left _ _
        linarith [Nat.le_ceil |x|]
      exact hu_init_err (φ k) x hx_le
    have hzero : |U x 0 - f x| ≤ 0 := le_of_tendsto_of_tendsto htend_abs hdelta_tend hev_le
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  have hU_pde_eq : ∀ x t : ℝ, 0 < t →
      Ut x t = deriv (deriv (fun y ↦ U y t)) x /
        (U x t * (1 + deriv (fun y ↦ U y t) x ^ 2) ^ (3 / 2 : ℝ)) := by
    intro x t ht
    let N := max (Nat.ceil |x|) (Nat.ceil t)
    have hmem := hx_mem_box x t ht.le
    have hlim := hpt_tend N x t hmem
    have hu_pos : 0 < U x t := hm.trans_le (hU_range x t ht.le).1
    have hden_pos : 0 < U x t * (1 + deriv (fun y ↦ U y t) x ^ 2) ^ (3 / 2 : ℝ) :=
      mul_pos hu_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hrhs_tend : Tendsto (fun k ↦ deriv (deriv (fun y ↦ u (φ k) y t)) x /
          (u (φ k) x t * (1 + deriv (fun y ↦ u (φ k) y t) x ^ 2) ^ (3 / 2 : ℝ)))
        atTop (𝓝 (deriv (deriv (fun y ↦ U y t)) x /
          (U x t * (1 + deriv (fun y ↦ U y t) x ^ 2) ^ (3 / 2 : ℝ)))) := by
      have hpow : Tendsto (fun k ↦ (1 + deriv (fun y ↦ u (φ k) y t) x ^ 2) ^ (3 / 2 : ℝ))
          atTop (𝓝 ((1 + deriv (fun y ↦ U y t) x ^ 2) ^ (3 / 2 : ℝ))) :=
        (tendsto_const_nhds.add (hlim.2.1.pow 2)).rpow tendsto_const_nhds (Or.inr (by norm_num))
      exact hlim.2.2.1.div (hlim.1.mul hpow) hden_pos.ne'
    have hev_eq : ∀ᶠ k in atTop,
        deriv (u (φ k) x) t = deriv (deriv (fun y ↦ u (φ k) y t)) x /
          (u (φ k) x t * (1 + deriv (fun y ↦ u (φ k) y t) x ^ 2) ^ (3 / 2 : ℝ)) := by
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hkn : (N : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      have hx_lt : |x| < (φ k : ℝ) + R₀ + 4 := by
        have h1 : (Nat.ceil |x| : ℝ) ≤ N := by exact_mod_cast le_max_left _ _
        linarith [Nat.le_ceil |x|]
      exact (isGaussCurvatureFlowPDE_iff (u (φ k)) x t).mp (hu_pde (φ k) x (abs_lt.mp hx_lt) t ht)
    exact tendsto_nhds_unique (hlim.2.2.2.congr' hev_eq) hrhs_tend
  have hU_pde_all : ∀ x t : ℝ, 0 < t → IsGaussCurvatureFlowPDE U x t := by
    intro x t ht
    rw [isGaussCurvatureFlowPDE_iff]
    let N_t := Nat.ceil t
    have htN : t < T_box N_t := by dsimp only [T_box]; linarith [Nat.le_ceil t]
    rw [(htime_open x t ht ⟨N_t, htN⟩).2]
    exact hU_pde_eq x t ht
  refine ⟨U, Ut, x_min, x_max, R₀, M_t_unif, M₂_unif, C_hol2, hR₀_pos, hf_const,
    hMt_unif_nn, hM₂_unif_nn, hChol2_pos, hf_minmax, ?_, ?_, ?_, ?_, hU_range, hU_bd_all,
    hU_grad_minmax, hU_hold_all, hU_init, hU_pde_eq, hU_pde_all⟩
  · intro T _
    let N_T := Nat.ceil T
    have hTN : T ≤ T_box N_T := by dsimp only [T_box]; linarith [Nat.le_ceil T]
    exact ⟨continuousOn_univ_Icc_of_exhaustionBox hT_mono ⟨N_T, hTN⟩ fun N ↦ (hbox_cont N).1,
      continuousOn_univ_Icc_of_exhaustionBox hT_mono ⟨N_T, hTN⟩ fun N ↦ (hbox_cont N).2.1⟩
  · intro x t ht
    let N := max (Nat.ceil |x|) (Nat.ceil t)
    exact hx_deriv x t ⟨N, ht, by
      have h2 : (Nat.ceil t : ℝ) ≤ N := by exact_mod_cast le_max_right (Nat.ceil |x|) (Nat.ceil t)
      dsimp only [T_box]; linarith [Nat.le_ceil t]⟩
  · intro T hT x t
    let N_T := Nat.ceil T
    have hTN : T ≤ T_box N_T := by dsimp only [T_box]; linarith [Nat.le_ceil T]
    exact ht_deriv T hT ⟨N_T, hTN⟩ x t
  · intro x t ht
    let N_t := Nat.ceil t
    have htN : t < T_box N_t := by dsimp only [T_box]; linarith [Nat.le_ceil t]
    exact (htime_open x t ht ⟨N_t, htN⟩).2

/-- **Repaired Theorem Two (`main.tex` L68–74, L338–474)**: for `f ∈ C^{2+α}(ℝ)` (`0 < α < 1`)
satisfying `f ≥ m > 0` and `f(x) = c` outside a compact set, there exists a global solution
`U : ℝ → ℝ → ℝ` on `ℝ × [0, ∞)` with a `T`-independent `ParabolicC2HolderSpace` norm bound
`B_unif`, solving Gauss curvature flow for all `t > 0`, preserving `m ≤ U ≤ ‖f‖` and
`min f' ≤ U_x ≤ max f'`, and decaying uniformly on `(0, T)` to `c` (and `U_x → 0`) as
`|x| → ∞`. -/
theorem theoremTwo_globalExistence {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {m c : ℝ} (hm : 0 < m) (f : CkHolderSpace 2 α ℝ ℝ)
    (hf_lo : ∀ x : ℝ, m ≤ f x) (hf_compact : ∃ R₀ > 0, ∀ x : ℝ, R₀ < |x| → f x = c) :
    ∃ U : ℝ → ℝ → ℝ, ∃ B_unif : ℝ,
      (∀ x : ℝ, U x 0 = f x) ∧
      (∀ x : ℝ, ∀ t ≥ 0, m ≤ U x t ∧ U x t ≤ ‖f‖) ∧
      (∀ x : ℝ, ∀ t > 0, IsGaussCurvatureFlowPDE U x t) ∧
      (∀ (T : ℝ) (hT : 0 < T), ∃ u : ParabolicC2HolderSpace α ℝ ℝ hT,
        ‖u‖ ≤ B_unif ∧
        (∀ x : ℝ, ∀ t : Set.Icc (0 : ℝ) T, u (ParabolicSpaceTime.slabMk x t) = U x t) ∧
        (∀ x : ℝ, ∀ t : Set.Icc (0 : ℝ) T,
          ParabolicC2HolderSpace.timeDerivL u (ParabolicSpaceTime.slabMk x t) =
            ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1 /
              (u (ParabolicSpaceTime.slabMk x t) *
                (1 + (ParabolicC2HolderSpace.spatialFDerivL u
                  (ParabolicSpaceTime.slabMk x t) 1) ^ 2) ^ (3 / 2 : ℝ)))) ∧
      (∃ x_min x_max : ℝ,
        (∀ y : ℝ, deriv (f : ℝ → ℝ) x_min ≤ deriv (f : ℝ → ℝ) y ∧
          deriv (f : ℝ → ℝ) y ≤ deriv (f : ℝ → ℝ) x_max) ∧
        (∀ x : ℝ, ∀ t ≥ 0,
          deriv (f : ℝ → ℝ) x_min ≤ deriv (fun y ↦ U y t) x ∧
          deriv (fun y ↦ U y t) x ≤ deriv (f : ℝ → ℝ) x_max)) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun x : ℝ ↦ U x t) (cocompact ℝ) (𝓝 c)) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun x : ℝ ↦ deriv (fun y ↦ U y t) x) (cocompact ℝ) (𝓝 0)) ∧
      (∀ (T : ℝ), 0 < T → ∀ ε > 0, ∃ R > 0, ∀ x t : ℝ,
        R < |x| → t ∈ Set.Ioo (0 : ℝ) T → |U x t - c| < ε) := by
  let M : ℝ := ‖f‖
  have hM_nn : 0 ≤ M := norm_nonneg f
  have hf_hi : ∀ x : ℝ, f x ≤ M := fun x ↦ (abs_le.mp (ckHolder_c2_bounds f x).1).2
  obtain ⟨U, Ut, x_min, x_max, R₀, M_t_unif, M₂_unif, C_hol2, hR₀_pos, hf_const,
      hMt_unif_nn, hM₂_unif_nn, hChol2_pos, hf_minmax, hU_cont_pair, hx_deriv, ht_deriv,
      htime_deriv, hU_range, hU_bd_all, hU_grad_minmax, hU_hold_all, hU_init, hU_pde_eq,
      hU_pde_all⟩ := theoremTwo_exhaustion_limit hα₀ hα₁ hm f hf_lo hf_compact
  have hT_holder : ∀ (T : ℝ) (hT : 0 < T),
      ∃ u : ParabolicC2HolderSpace α ℝ ℝ hT,
        ‖u‖ ≤ M + M + (M₂_unif + C_hol2) + (M_t_unif + C_hol2) ∧
        (∀ x : ℝ, ∀ t : Set.Icc (0 : ℝ) T, u (ParabolicSpaceTime.slabMk x t) = U x t) ∧
        (∀ x : ℝ, ∀ t : Set.Icc (0 : ℝ) T,
          ParabolicC2HolderSpace.timeDerivL u (ParabolicSpaceTime.slabMk x t) =
            ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1 /
              (u (ParabolicSpaceTime.slabMk x t) *
                (1 + (ParabolicC2HolderSpace.spatialFDerivL u
                  (ParabolicSpaceTime.slabMk x t) 1) ^ 2) ^ (3 / 2 : ℝ))) := by
    intro T hT
    obtain ⟨w, hw_val, hw_x, hw_xx, hw_t, hw_norm⟩ :=
      parabolicC2HolderSpace_of_global_bounds hα₀ hT hM_nn hM_nn hM₂_unif_nn hMt_unif_nn
        hChol2_pos.le hChol2_pos.le (hU_cont_pair T hT).1 (hU_cont_pair T hT).2
        (fun x t ht ↦ hx_deriv x t ht.1) (ht_deriv T hT) (fun x t ht ↦ hU_bd_all x t ht.1)
        (fun x₁ t₁ ht₁ x₂ t₂ ht₂ ↦ hU_hold_all x₁ t₁ ht₁.1 x₂ t₂ ht₂.1)
    have hsig := parabolicC2_sigma_one_bounds hm hT (f := (f : ℝ → ℝ)) (M_up := M)
      hf_lo hf_hi (u := w)
      (fun x t ht_oo ↦ by
        rw [hw_t x t, hw_val x t, hw_x x t, hw_xx x t, modifiedDiffusivity_def,
          smoothTruncG_eq_id hm (by linarith [(hU_range x t.1 t.2.1).1]), one_div_mul_eq_div]
        exact hU_pde_eq x t.1 ht_oo.1)
      (fun x ↦ (hw_val x ⟨0, left_mem_Icc.mpr hT.le⟩).trans (hU_init x))
    exact ⟨w, hw_norm, hw_val, fun x t ↦ (hsig x t).2.2⟩
  have hdecay_unif : ∀ (T : ℝ), 0 < T → ∀ ε > 0, ∃ R > 0, ∀ x t : ℝ,
      R < |x| → t ∈ Set.Icc (0 : ℝ) T → |U x t - c| < ε := by
    intro T hT ε hε
    have hdec := wholeSpace_asymptotic_decay_of_compact_perturbation hT hm
      (f := (f : ℝ → ℝ)) (M := M) hf_lo hf_hi ⟨R₀, hR₀_pos, hf_const⟩
      (hU_cont_pair T hT).1 (fun x t ht ↦ (hU_bd_all x t ht.1).1)
      (fun x t ht ↦ (hx_deriv x t ht.1.le).1.differentiableAt)
      (fun x t ht ↦ (hx_deriv x t ht.1.le).2.differentiableAt)
      (fun x t ht ↦ by
        have hd_proj : HasDerivAt (fun s ↦ U x (Set.projIcc 0 T hT.le s)) (Ut x t) t :=
          (ht_deriv T hT x ⟨t, Set.Ioo_subset_Icc_self ht⟩).hasDerivAt
            (Icc_mem_nhds ht.1 ht.2)
        have hev : (U x) =ᶠ[𝓝 t] fun s ↦ U x (Set.projIcc 0 T hT.le s) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          have hs' : (Set.projIcc 0 T hT.le s : ℝ) = s :=
            congrArg Subtype.val (Set.projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hs))
          rw [hs']
        exact (hd_proj.congr_of_eventuallyEq hev).differentiableAt)
      (fun x t ht ↦ by
        rw [modifiedParabolicOp_def, modifiedDiffusivity_def,
          smoothTruncG_eq_id hm (by linarith [(hU_range x t ht.1.le).1]), one_div_mul_eq_div,
          htime_deriv x t ht.1]
        linarith [hU_pde_eq x t ht.1])
      hU_init (ε / 3) (by positivity)
    obtain ⟨K, hK_pos, hK⟩ := hdec
    exact ⟨K, hK_pos, fun x t hx ht ↦ by linarith [hK x t hx ht]⟩
  have htend_u : ∀ t : ℝ, 0 < t → Tendsto (fun x : ℝ ↦ U x t) (cocompact ℝ) (𝓝 c) := by
    intro t ht
    rw [_root_.tendsto_nhds]
    intro s hs_open hs_mem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_open c hs_mem
    obtain ⟨R, _, hR⟩ := hdecay_unif t ht ε hε
    refine Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun x hx ↦ ?_⟩
    have hRx : R < |x| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
    exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using hR x t hRx ⟨ht.le, le_rfl⟩)
  have htend_ux : ∀ t : ℝ, 0 < t →
      Tendsto (fun x : ℝ ↦ deriv (fun y ↦ U y t) x) (cocompact ℝ) (𝓝 0) := by
    intro t ht
    exact tendsto_deriv_x_zero_of_tendsto_const
      (fun y ↦ (hx_deriv y t ht.le).1.differentiableAt)
      (fun y ↦ (hx_deriv y t ht.le).2.differentiableAt)
      (fun y ↦ (hU_bd_all y t ht.le).2.2.1)
      (htend_u t ht)
  refine ⟨U, M + M + (M₂_unif + C_hol2) + (M_t_unif + C_hol2), hU_init, hU_range, hU_pde_all,
    hT_holder, ⟨x_min, x_max, hf_minmax, hU_grad_minmax⟩, htend_u, htend_ux, ?_⟩
  intro T hT ε hε
  obtain ⟨R, hR_pos, hR⟩ := hdecay_unif T hT ε hε
  exact ⟨R, hR_pos, fun x t hx ht ↦ hR x t hx (Set.Ioo_subset_Icc_self ht)⟩


/-- **Repaired Theorem Two (positivity phrasing, `main.tex` L70–74)**:
for `f : TauCeti.CkHolderSpace 2 α ℝ ℝ` (`0 < α < 1`) with `f > 0` everywhere and `f ≡ c > 0`
outside a compact set, there exists a global solution `U : ℝ → ℝ → ℝ` on `ℝ × [0, ∞)` with all
the conclusions of `theoremTwo_globalExistence`. -/
theorem theoremTwo_globalExistence_of_pos {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {c : ℝ} (hc_pos : 0 < c) (f : CkHolderSpace 2 α ℝ ℝ)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hf_compact : ∃ R₀ > 0, ∀ x : ℝ, R₀ < |x| → f x = c) :
    ∃ U : ℝ → ℝ → ℝ, ∃ m B_unif : ℝ, 0 < m ∧
      (∀ x : ℝ, U x 0 = f x) ∧
      (∀ x : ℝ, ∀ t ≥ 0, m ≤ U x t ∧ U x t ≤ ‖f‖) ∧
      (∀ x : ℝ, ∀ t > 0, IsGaussCurvatureFlowPDE U x t) ∧
      (∀ (T : ℝ) (hT : 0 < T), ∃ u : ParabolicC2HolderSpace α ℝ ℝ hT,
        ‖u‖ ≤ B_unif ∧
        (∀ x : ℝ, ∀ t : Set.Icc (0 : ℝ) T, u (ParabolicSpaceTime.slabMk x t) = U x t) ∧
        (∀ x : ℝ, ∀ t : Set.Icc (0 : ℝ) T,
          ParabolicC2HolderSpace.timeDerivL u (ParabolicSpaceTime.slabMk x t) =
            ParabolicC2HolderSpace.spatialSecondFDerivL u (ParabolicSpaceTime.slabMk x t) 1 1 /
              (u (ParabolicSpaceTime.slabMk x t) *
                (1 + (ParabolicC2HolderSpace.spatialFDerivL u
                  (ParabolicSpaceTime.slabMk x t) 1) ^ 2) ^ (3 / 2 : ℝ)))) ∧
      (∃ x_min x_max : ℝ,
        (∀ y : ℝ, deriv (f : ℝ → ℝ) x_min ≤ deriv (f : ℝ → ℝ) y ∧
          deriv (f : ℝ → ℝ) y ≤ deriv (f : ℝ → ℝ) x_max) ∧
        (∀ x : ℝ, ∀ t ≥ 0,
          deriv (f : ℝ → ℝ) x_min ≤ deriv (fun y ↦ U y t) x ∧
          deriv (fun y ↦ U y t) x ≤ deriv (f : ℝ → ℝ) x_max)) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun x : ℝ ↦ U x t) (cocompact ℝ) (𝓝 c)) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun x : ℝ ↦ deriv (fun y ↦ U y t) x) (cocompact ℝ) (𝓝 0)) ∧
      (∀ (T : ℝ), 0 < T → ∀ ε > 0, ∃ R > 0, ∀ x t : ℝ,
        R < |x| → t ∈ Set.Ioo (0 : ℝ) T → |U x t - c| < ε) := by
  obtain ⟨m, hm, hf_lo⟩ := exists_positive_lower_bound_of_compact_pos f.contDiff.continuous
    hc_pos hf_pos hf_compact
  obtain ⟨U, B_unif, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    theoremTwo_globalExistence hα₀ hα₁ hm f hf_lo hf_compact
  exact ⟨U, m, B_unif, hm, h1, h2, h3, h4, h5, h6, h7, h8⟩

end

end Papers.arxiv_2401_02768
