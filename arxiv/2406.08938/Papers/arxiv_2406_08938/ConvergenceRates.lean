module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08938.BregmanL2
public import Papers.arxiv_2406_08938.BregmanTransport
public import Papers.arxiv_2406_08938.VariationalDuality
public import Papers.arxiv_2406_08938.WassersteinCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Convergence Guarantees for Mirror and Preconditioned Gradient Descent in Wasserstein Space

Formalization of Sections 3 and 4 (`main.tex:227–360`) and their proofs
(`appendix/proofs.tex:30–221`, `appendix/add_results.tex:67–89`):

* `Papers.«arxiv-2406.08938».ineq_lu_nonneg`, `Papers.«arxiv-2406.08938».ineq_lu_pos`: telescoping
  rate lemma (`lemma:ineq_lu`, `appendix/add_results.tex:67–89`), treating `α = 0` via the clean
  $O(1/k)$ bound and `0 < α < β` via both the geometric-denominator bound and the $O(1/k)$ bound.
* `Papers.«arxiv-2406.08938».md_first_order_iff`, `Papers.«arxiv-2406.08938».md_mirror_inv_iff`,
  `Papers.«arxiv-2406.08938».md_potential_step_iff`: first-order optimality for Wasserstein mirror
  descent (`eq:md_pushforward_compatible`) and strongly-convex potential scheme (`eq:scheme_V`).
* `Papers.«arxiv-2406.08938».isRelSmoothAlongCurve_apply_one_zero`,
  `Papers.«arxiv-2406.08938».isRelConvexAlongCurve_apply_one_zero`,
  `Papers.«arxiv-2406.08938».md_three_point_step`,
  `Papers.«arxiv-2406.08938».prop_descent_mirror`,
  `Papers.«arxiv-2406.08938».prop_descent_mirror_of_isRelSmoothAlongCurve`:
  descent lemma for mirror descent (`prop:descent_mirror`, `main.tex:266–271`).
* `Papers.«arxiv-2406.08938».md_one_step_progress`, `Papers.«arxiv-2406.08938».prop_bound_md`:
  sublinear $O(1/k)$ and linear $(1 - \tau\alpha)^k$ convergence rates for mirror descent
  (`prop:bound_md`, `main.tex:276–283`).
* `Papers.«arxiv-2406.08938».pgd_first_order_iff`,
  `Papers.«arxiv-2406.08938».tangentWassersteinGrad_eq_zero_of_isMinOn`,
  `Papers.«arxiv-2406.08938».gateauxBregmanDiv_nonneg_of_isConvexAlongCurve`,
  `Papers.«arxiv-2406.08938».pgd_three_point_step`,
  `Papers.«arxiv-2406.08938».prop_descent_pgd`, `Papers.«arxiv-2406.08938».prop_bound_pgd`,
  `Papers.«arxiv-2406.08938».prop_sufficient_conditions_pgd`: first-order update (`eq:pgd`),
  gradient-norm descent (`prop:descent_pgd`), global sublinear/linear convergence
  (`prop:bound_pgd`), and dual Fenchel sufficient conditions (`prop:sufficient_conditions_pgd`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section TelescopingLemma

/-- **Telescoping convergence rate lemma (`O(1/k)` form, `0 ≤ α < β`)** (`lemma:ineq_lu`,
`appendix/add_results.tex:67–89`): if `f` is non-increasing, `g ≥ 0`, and
`f(k + 1) - c ≤ (β - α) * g k - β * g (k + 1)` with `0 ≤ α < β`, then for all `k ≥ 1`,
`f k - c ≤ ((β - α) / k) * g 0`. -/
theorem ineq_lu_nonneg {f g : ℕ → ℝ} {α β c : ℝ} (hα : 0 ≤ α) (hαβ : α < β)
    (hf_dec : ∀ k : ℕ, 1 ≤ k → f k ≤ f (k - 1))
    (hg_nonneg : ∀ k : ℕ, 0 ≤ g k)
    (hstep : ∀ k : ℕ, f (k + 1) - c ≤ (β - α) * g k - β * g (k + 1))
    {k : ℕ} (hk : 1 ≤ k) :
    f k - c ≤ ((β - α) / (k : ℝ)) * g 0 := by
  have hba_pos : 0 < β - α := sub_pos.2 hαβ
  have hβ_pos : 0 < β := lt_of_le_of_lt hα hαβ
  set r : ℝ := β / (β - α)
  have hr_ge_one : 1 ≤ r := (one_le_div hba_pos).2 (by linarith)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge_one
  have hf_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → f j ≤ f i := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step m hm ih =>
      have h1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      exact (hf_dec (m + 1) h1).trans ih
  have htel : ∀ n : ℕ,
      ∑ l ∈ Finset.range n, r ^ (l + 1) * (f (l + 1) - c) ≤
        β * g 0 - β * r ^ n * g n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hterm : r ^ (n + 1) * (f (n + 1) - c) ≤
          β * r ^ n * g n - β * r ^ (n + 1) * g (n + 1) := by
        have hs := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hr_pos.le (n + 1))
        have hw1 : r ^ (n + 1) * (β - α) = β * r ^ n := by
          rw [pow_succ, mul_assoc, div_mul_cancel₀ _ hba_pos.ne', mul_comm]
        have hw2 : r ^ (n + 1) * β = β * r ^ (n + 1) := mul_comm _ _
        calc r ^ (n + 1) * (f (n + 1) - c)
            ≤ r ^ (n + 1) * ((β - α) * g n - β * g (n + 1)) := hs
          _ = r ^ (n + 1) * (β - α) * g n - r ^ (n + 1) * β * g (n + 1) := by ring
          _ = β * r ^ n * g n - β * r ^ (n + 1) * g (n + 1) := by rw [hw1, hw2]
      linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  by_cases hfk_nonneg : 0 ≤ f k - c
  · have hsum_ge : (k : ℝ) * r * (f k - c) ≤
        ∑ l ∈ Finset.range k, r ^ (l + 1) * (f (l + 1) - c) := by
      have hterm_ge : ∀ l ∈ Finset.range k, r * (f k - c) ≤ r ^ (l + 1) * (f (l + 1) - c) := by
        intro l hl
        have hlk : l + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.1 hl)
        have hfk : f k - c ≤ f (l + 1) - c := sub_le_sub_right (hf_mono hlk) c
        have hpow : r ≤ r ^ (l + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_left hr_pos.le (one_le_pow₀ hr_ge_one)
        exact mul_le_mul hpow hfk hfk_nonneg (pow_nonneg hr_pos.le (l + 1))
      calc (k : ℝ) * r * (f k - c)
          = ∑ _ ∈ Finset.range k, r * (f k - c) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
        _ ≤ ∑ l ∈ Finset.range k, r ^ (l + 1) * (f (l + 1) - c) := Finset.sum_le_sum hterm_ge
    have hrem_nonneg : 0 ≤ β * r ^ k * g k :=
      mul_nonneg (mul_nonneg hβ_pos.le (pow_nonneg hr_pos.le k)) (hg_nonneg k)
    have hbound : (k : ℝ) * r * (f k - c) ≤ β * g 0 := by
      linarith [htel k]
    have hr_mul : (k : ℝ) * r * (f k - c) = (f k - c) * ((k : ℝ) * β / (β - α)) := by
      dsimp only [r]; ring
    rw [hr_mul] at hbound
    have hdiv := (le_div_iff₀ (div_pos (mul_pos hk_pos hβ_pos) hba_pos)).2 hbound
    have hsimp : β * g 0 / ((k : ℝ) * β / (β - α)) = ((β - α) / (k : ℝ)) * g 0 := by
      field_simp [hk_pos.ne', hβ_pos.ne', hba_pos.ne']
    rwa [hsimp] at hdiv
  · exact (le_of_not_ge hfk_nonneg).trans
      (mul_nonneg (div_nonneg hba_pos.le hk_pos.le) (hg_nonneg 0))

/-- **Telescoping convergence rate lemma (`0 < α < β`, geometric-denominator + `O(1/k)` bounds)**
(`lemma:ineq_lu`, `appendix/add_results.tex:67–89`). -/
theorem ineq_lu_pos {f g : ℕ → ℝ} {α β c : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hf_dec : ∀ k : ℕ, 1 ≤ k → f k ≤ f (k - 1))
    (hg_nonneg : ∀ k : ℕ, 0 ≤ g k)
    (hstep : ∀ k : ℕ, f (k + 1) - c ≤ (β - α) * g k - β * g (k + 1))
    {k : ℕ} (hk : 1 ≤ k) :
    f k - c ≤ (α / ((β / (β - α)) ^ k - 1)) * g 0 ∧
      (α / ((β / (β - α)) ^ k - 1)) * g 0 ≤ ((β - α) / (k : ℝ)) * g 0 := by
  have hba_pos : 0 < β - α := sub_pos.2 hαβ
  have hβ_pos : 0 < β := lt_trans hα hαβ
  set r : ℝ := β / (β - α)
  have hr_gt_one : 1 < r := (one_lt_div hba_pos).2 (by linarith)
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
  have hrk_gt_one : 1 < r ^ k :=
    one_lt_pow₀ hr_gt_one (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk))
  have hrk_sub_pos : 0 < r ^ k - 1 := sub_pos.2 hrk_gt_one
  have hf_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → f j ≤ f i := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step m hm ih =>
      exact (hf_dec (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).trans ih
  have htel_aux : ∀ n : ℕ,
      ∑ l ∈ Finset.range n, r ^ (l + 1) * (f (l + 1) - c) ≤
        β * g 0 - β * r ^ n * g n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hterm : r ^ (n + 1) * (f (n + 1) - c) ≤
          β * r ^ n * g n - β * r ^ (n + 1) * g (n + 1) := by
        have hs := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hr_pos.le (n + 1))
        have hw1 : r ^ (n + 1) * (β - α) = β * r ^ n := by
          rw [pow_succ, mul_assoc, div_mul_cancel₀ _ hba_pos.ne', mul_comm]
        have hw2 : r ^ (n + 1) * β = β * r ^ (n + 1) := mul_comm _ _
        calc r ^ (n + 1) * (f (n + 1) - c)
            ≤ r ^ (n + 1) * ((β - α) * g n - β * g (n + 1)) := hs
          _ = r ^ (n + 1) * (β - α) * g n - r ^ (n + 1) * β * g (n + 1) := by ring
          _ = β * r ^ n * g n - β * r ^ (n + 1) * g (n + 1) := by rw [hw1, hw2]
      linarith
  have htel : ∑ l ∈ Finset.range k, r ^ (l + 1) * (f (l + 1) - c) ≤ β * g 0 := by
    have hrem : 0 ≤ β * r ^ k * g k :=
      mul_nonneg (mul_nonneg hβ_pos.le (pow_nonneg hr_pos.le k)) (hg_nonneg k)
    linarith [htel_aux k]
  have hgeom : ∑ l ∈ Finset.range k, r ^ (l + 1) = β * (r ^ k - 1) / α := by
    have hshift : ∑ l ∈ Finset.range k, r ^ (l + 1) = r * ∑ l ∈ Finset.range k, r ^ l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ']
    rw [hshift, geom_sum_eq hr_gt_one.ne']
    have hr1 : r - 1 = α / (β - α) := by dsimp only [r]; field_simp [hba_pos.ne']; ring
    dsimp only [r] at *
    rw [hr1]
    field_simp [hba_pos.ne', hα.ne']
  have hsum_ge : (∑ l ∈ Finset.range k, r ^ (l + 1)) * (f k - c) ≤
      ∑ l ∈ Finset.range k, r ^ (l + 1) * (f (l + 1) - c) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hf_mono (Nat.succ_le_of_lt (Finset.mem_range.1 hl))) c)
      (pow_nonneg hr_pos.le (l + 1))
  have h1 : f k - c ≤ (α / (r ^ k - 1)) * g 0 := by
    rw [hgeom] at hsum_ge
    have hden_pos : 0 < β * (r ^ k - 1) / α := div_pos (mul_pos hβ_pos hrk_sub_pos) hα
    have hbound : (f k - c) * (β * (r ^ k - 1) / α) ≤ β * g 0 := by
      rw [mul_comm]; exact hsum_ge.trans htel
    have hdiv := (le_div_iff₀ hden_pos).2 hbound
    have hsimp : β * g 0 / (β * (r ^ k - 1) / α) = (α / (r ^ k - 1)) * g 0 := by
      field_simp [hβ_pos.ne', hrk_sub_pos.ne', hα.ne']
    rwa [hsimp] at hdiv
  have hbern : 1 + (k : ℝ) * (α / (β - α)) ≤ r ^ k := by
    have hrew : r = 1 + α / (β - α) := by dsimp only [r]; field_simp [hba_pos.ne']; ring
    rw [hrew]
    exact one_add_mul_le_pow (by linarith [div_pos hα hba_pos]) k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hcoeff : α / (r ^ k - 1) ≤ (β - α) / (k : ℝ) := by
    rw [div_le_div_iff₀ hrk_sub_pos hk_pos]
    have hsub : (k : ℝ) * (α / (β - α)) ≤ r ^ k - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hba_pos.le
    have hcancel : (β - α) * ((k : ℝ) * (α / (β - α))) = α * (k : ℝ) := by
      field_simp [hba_pos.ne']
    linarith
  exact ⟨h1, mul_le_mul_of_nonneg_right hcoeff (hg_nonneg 0)⟩

end TelescopingLemma

section MirrorDescentConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma hasGateauxDerivAt_gateauxBregmanDiv_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {T : H}
    (hφ : GateauxDifferentiableAt ℝ φ T) (T₀ : H) :
    HasGateauxDerivAt (fun R ↦ gateauxBregmanDiv φ R T₀)
      (innerSL ℝ (gateauxGrad φ T - gateauxGrad φ T₀)) T := by
  intro v
  have h1 := hasGateauxDerivAt_innerSL_gateauxGrad hφ v
  have hexp : (fun t : ℝ ↦ gateauxBregmanDiv φ (T + t • v) T₀) =
      fun t : ℝ ↦ φ (T + t • v) - φ T₀ - ⟪gateauxGrad φ T₀, T - T₀⟫_ℝ -
        t * ⟪gateauxGrad φ T₀, v⟫_ℝ := funext fun t ↦ by
    rw [gateauxBregmanDiv_def, add_sub_right_comm, inner_add_right, real_inner_smul_right]
    ring
  change HasDerivAt (fun t : ℝ ↦ gateauxBregmanDiv φ (T + t • v) T₀)
    ((innerSL ℝ (gateauxGrad φ T - gateauxGrad φ T₀)) v) 0
  rw [hexp, innerSL_apply_apply, inner_sub_left]
  have h2 := ((h1.sub_const (φ T₀)).sub_const ⟪gateauxGrad φ T₀, T - T₀⟫_ℝ).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const ⟪gateauxGrad φ T₀, v⟫_ℝ)
  exact h2.congr_deriv (by simp [innerSL_apply_apply])

private lemma isMinOn_univ_iff_gateauxGrad_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {J : H → ℝ} {g : H → H}
    (hJ_conv : ConvexOn ℝ Set.univ J)
    (hJ_diff : ∀ T : H, HasGateauxDerivAt J (innerSL ℝ (g T)) T) (TStar : H) :
    IsMinOn J Set.univ TStar ↔ g TStar = 0 := by
  have hd : ∀ T : H, GateauxDifferentiableAt ℝ J T :=
    fun T ↦ (hJ_diff T).gateauxDifferentiableAt
  constructor
  · intro hmin
    have h0 : gateauxGrad J TStar = 0 :=
      gateauxGrad_eq_zero_of_isLocalExtr (Or.inl (hmin.isLocalMin Filter.univ_mem))
    rw [← gateauxGrad_eq_of_hasGateauxDerivAt (hJ_diff TStar), h0]
  · intro hg0 T _
    have hnn := (convexOn_iff_gateauxBregmanDiv_nonneg hd).1 hJ_conv T TStar
    rw [gateauxBregmanDiv_eq_of_hasGateauxDerivAt (hJ_diff TStar) T, hg0, inner_zero_left,
      sub_zero, sub_nonneg] at hnn
    exact hnn

private lemma gateauxGrad_pullbackReal_id {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {g : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hg : HasTangentWassersteinGradAt (fun ν ↦ (F ν : EReal)) μ g) :
    gateauxGrad (pullbackReal F μ) (idLp μ) = g := by
  have hfderiv : HasFDerivAt (pullbackReal F μ) (innerSL ℝ g) (idLp μ) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hasWassersteinGradAt_strong_coupling hg ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) hδ]
      with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hm_pair : AEMeasurable (fun x ↦ (idLp μ x, (idLp μ + h) x))
        ((μ : ProbabilityMeasure E) : Measure E) :=
      (Lp.aestronglyMeasurable (idLp μ)).aemeasurable.prodMk
        (Lp.aestronglyMeasurable (idLp μ + h)).aemeasurable
    have hR : Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂(((μ : ProbabilityMeasure E) : Measure E).map
        fun x ↦ (idLp μ x, (idLp μ + h) x))) = ‖h‖ := by
      rw [integral_map hm_pair (by fun_prop)]
      have hsq : ∫ x, ‖(idLp μ + h) x - idLp μ x‖ ^ 2
          ∂((μ : ProbabilityMeasure E) : Measure E) = ‖h‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae ((Lp.coeFn_add (idLp μ) h).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.add_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq])
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    have hcpl : IsCoupling (((μ : ProbabilityMeasure E) : Measure E).map
        fun x ↦ (idLp μ x, (idLp μ + h) x))
        ((μ : ProbabilityMeasure E) : Measure E)
        ((pushforwardMeasure μ (idLp μ + h) : ProbabilityMeasure E) : Measure E) := by
      simpa only [pushforwardMeasure_idLp] using isCoupling_graphPair μ (idLp μ) (idLp μ + h)
    have hb := (H (pushforwardMeasure μ (idLp μ + h)) _ hcpl (hR.symm ▸ hh)).2.2
    rw [hR] at hb
    have hinner : ∫ z, ⟪g z.1, z.2 - z.1⟫_ℝ ∂(((μ : ProbabilityMeasure E) : Measure E).map
        fun x ↦ (idLp μ x, (idLp μ + h) x)) = innerSL ℝ g h := by
      have hm_int : AEStronglyMeasurable (fun z : E × E ↦ ⟪g z.1, z.2 - z.1⟫_ℝ)
          (((μ : ProbabilityMeasure E) : Measure E).map fun x ↦ (idLp μ x, (idLp μ + h) x)) :=
        ((Lp.aestronglyMeasurable g).comp_measurePreserving hcpl.measurePreserving_fst).inner
          (continuous_snd.sub continuous_fst).aestronglyMeasurable
      rw [integral_map hm_pair hm_int, innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [idLp_ae_eq μ, Lp.coeFn_add (idLp μ) h] with x hx1 hx2
      rw [hx1, id_eq, hx2, Pi.add_apply, hx1, id_eq, add_sub_cancel_left]
    simpa only [pullbackReal_apply, pushforwardMeasure_idLp, EReal.toReal_coe, Real.norm_eq_abs,
      hinner] using hb
  exact gateauxGrad_eq_of_hasGateauxDerivAt hfderiv.hasGateauxDerivAt

/-- **First-order optimality for Wasserstein mirror descent** (`eq:md_pushforward_compatible`,
`main.tex:241–244`): `T_{k+1}` minimizes `T ↦ D_{φ_μ}(T, id) + τ ⟪gF, T - id⟫` iff
`∇ φ_μ(T_{k+1}) = ∇ φ_μ(id) - τ • gF`. -/
theorem md_first_order_iff {μ : WassersteinSpace 2 E}
    {φ_μ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ_μ)
    (hφ_diff : ∀ T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ φ_μ T)
    (gF : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (τ : ℝ)
    (T_next : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsMinOn (fun T ↦ gateauxBregmanDiv φ_μ T (idLp μ) + τ * ⟪gF, T - idLp μ⟫_ℝ) Set.univ T_next ↔
      gateauxGrad φ_μ T_next = gateauxGrad φ_μ (idLp μ) - τ • gF := by
  set ψ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ :=
    fun T ↦ τ * ⟪gF, T - idLp μ⟫_ℝ
  have hψ_diff : ∀ T, HasGateauxDerivAt ψ (innerSL ℝ (τ • gF)) T := fun T v ↦ by
    have hexp : (fun t : ℝ ↦ ψ (T + t • v)) = fun t : ℝ ↦ ψ T + t * ⟪τ • gF, v⟫_ℝ :=
      funext fun t ↦ by
        dsimp only [ψ]
        rw [add_sub_right_comm, inner_add_right, real_inner_smul_right, real_inner_smul_left]
        ring
    change HasDerivAt (fun t : ℝ ↦ ψ (T + t • v)) ((innerSL ℝ (τ • gF)) v) 0
    rw [hexp, innerSL_apply_apply]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const ⟪τ • gF, v⟫_ℝ).const_add (ψ T)).congr_deriv (by simp)
  have hdiv_conv : ConvexOn ℝ Set.univ (fun T ↦ gateauxBregmanDiv φ_μ T (idLp μ)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hc := hφ_conv.2 (mem_univ x) (mem_univ y) ha hb hab
    have hlin : (a • x + b • y) - idLp μ = a • (x - idLp μ) + b • (y - idLp μ) := by
      calc (a • x + b • y) - idLp μ = (a • x + b • y) - (a + b) • idLp μ := by rw [hab, one_smul]
        _ = a • (x - idLp μ) + b • (y - idLp μ) := by module
    have hab_φ : a * φ_μ (idLp μ) + b * φ_μ (idLp μ) = φ_μ (idLp μ) := by
      rw [← add_mul, hab, one_mul]
    simp only [gateauxBregmanDiv_def, hlin, inner_add_right, real_inner_smul_right,
      smul_eq_mul] at hc ⊢
    linarith
  have hJ_conv : ConvexOn ℝ Set.univ (fun T ↦ gateauxBregmanDiv φ_μ T (idLp μ) + ψ T) := by
    refine hdiv_conv.add ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    dsimp only [ψ]
    have hlin : (a • x + b • y) - idLp μ = a • (x - idLp μ) + b • (y - idLp μ) := by
      calc (a • x + b • y) - idLp μ = (a • x + b • y) - (a + b) • idLp μ := by rw [hab, one_smul]
        _ = a • (x - idLp μ) + b • (y - idLp μ) := by module
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul]; ring_nf; exact le_rfl
  have hJ_diff : ∀ T, HasGateauxDerivAt (fun R ↦ gateauxBregmanDiv φ_μ R (idLp μ) + ψ R)
      (innerSL ℝ (gateauxGrad φ_μ T - gateauxGrad φ_μ (idLp μ) + τ • gF)) T := fun T v ↦ by
    change HasDerivAt (fun t : ℝ ↦ gateauxBregmanDiv φ_μ (T + t • v) (idLp μ) + ψ (T + t • v))
      ((innerSL ℝ (gateauxGrad φ_μ T - gateauxGrad φ_μ (idLp μ) + τ • gF)) v) 0
    rw [map_add, add_apply]
    exact (hasGateauxDerivAt_gateauxBregmanDiv_left (hφ_diff T) (idLp μ) v).add (hψ_diff T v)
  rw [isMinOn_univ_iff_gateauxGrad_eq_zero hJ_conv hJ_diff]
  constructor
  · intro h
    calc gateauxGrad φ_μ T_next
        = (gateauxGrad φ_μ T_next - gateauxGrad φ_μ (idLp μ) + τ • gF) +
            (gateauxGrad φ_μ (idLp μ) - τ • gF) := by abel
      _ = gateauxGrad φ_μ (idLp μ) - τ • gF := by rw [h, zero_add]
  · intro h
    rw [h]; abel

/-- **Mirror map inversion form** (`eq:md_pushforward_compatible`, `main.tex:243`):
when `grad_inv` is the two-sided inverse of `gateauxGrad φ_μ`,
`gateauxGrad φ_μ T_next = gateauxGrad φ_μ (idLp μ) - τ • gF ↔
T_next = grad_inv (gateauxGrad φ_μ (idLp μ) - τ • gF)`. -/
theorem md_mirror_inv_iff {μ : WassersteinSpace 2 E}
    (φ_μ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ)
    (grad_inv : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hinv : ∀ g T, grad_inv g = T ↔ gateauxGrad φ_μ T = g)
    (gF : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (τ : ℝ)
    (T_next : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    gateauxGrad φ_μ T_next = gateauxGrad φ_μ (idLp μ) - τ • gF ↔
      T_next = grad_inv (gateauxGrad φ_μ (idLp μ) - τ • gF) :=
  (hinv _ _).symm.trans eq_comm

/-- Endpoint extraction from `IsRelSmoothAlongCurve` (`def:rel_convexity_smoothness`,
`main.tex:214–216`): instantiating `s = 1, t = 0` yields `D_{F̃_μ}(T, S) ≤ L D_{G̃_μ}(T, S)`. -/
theorem isRelSmoothAlongCurve_apply_one_zero {L : ℝ} {F G : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (h : IsRelSmoothAlongCurve L F G μ S T) :
    gateauxBregmanDiv (pullbackReal F μ) T S ≤ L * gateauxBregmanDiv (pullbackReal G μ) T S := by
  simpa using h 1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)

/-- Endpoint extraction from `IsRelConvexAlongCurve` (`def:rel_convexity_smoothness`,
`main.tex:214–216`): instantiating `s = 1, t = 0` yields `α D_{G̃_μ}(T, S) ≤ D_{F̃_μ}(T, S)`. -/
theorem isRelConvexAlongCurve_apply_one_zero {α : ℝ} {F G : WassersteinSpace 2 E → ℝ}
    {μ : WassersteinSpace 2 E} {S T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (h : IsRelConvexAlongCurve α F G μ S T) :
    α * gateauxBregmanDiv (pullbackReal G μ) T S ≤ gateauxBregmanDiv (pullbackReal F μ) T S := by
  simpa using h 1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)

/-- **Three-point descent step for mirror descent** (`eq:descent_md`, `appendix/proofs.tex:62–66`):
for any comparison map `T ∈ L²(μ_k)`,
`F(μ_{k+1}) ≤ F(μ_k) + ⟪gF, T - id⟫ + (1 / τ) D_{φ_{μ_k}}(T, id)`
`- (1 / τ) D_{φ_{μ_k}}(T, T_{k+1})`. -/
theorem md_three_point_step (F : WassersteinSpace 2 E → ℝ) {μ_k : WassersteinSpace 2 E}
    {φ_k : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ_k)
    (hφ_diff : ∀ T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ φ_k T)
    (gF : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (hgF : HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) μ_k gF)
    {L τ : ℝ} (_hL : 0 < L) (hτ : 0 < τ) (hτL : L ≤ 1 / τ)
    {T_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    (hmin : IsMinOn (fun T ↦ gateauxBregmanDiv φ_k T (idLp μ_k) + τ * ⟪gF, T - idLp μ_k⟫_ℝ)
      Set.univ T_next)
    (hsmooth : gateauxBregmanDiv (pullbackReal F μ_k) T_next (idLp μ_k) ≤
      L * gateauxBregmanDiv φ_k T_next (idLp μ_k))
    (T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)) :
    F (pushforwardMeasure μ_k T_next) ≤
      F μ_k + ⟪gF, T - idLp μ_k⟫_ℝ +
        (1 / τ) * gateauxBregmanDiv φ_k T (idLp μ_k) -
        (1 / τ) * gateauxBregmanDiv φ_k T T_next := by
  set ψ : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → ℝ :=
    fun R ↦ τ * ⟪gF, R - idLp μ_k⟫_ℝ
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    dsimp only [ψ]
    have hlin : (a • x + b • y) - idLp μ_k = a • (x - idLp μ_k) + b • (y - idLp μ_k) := by
      calc (a • x + b • y) - idLp μ_k
          = (a • x + b • y) - (a + b) • idLp μ_k := by rw [hab, one_smul]
        _ = a • (x - idLp μ_k) + b • (y - idLp μ_k) := by module
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul]; ring_nf; exact le_rfl
  have h3pt := gateauxBregmanDiv_three_point_ineq (hφ_diff T_next) hψ_conv hmin T
  have hdiv_nonneg : 0 ≤ gateauxBregmanDiv φ_k T_next (idLp μ_k) :=
    (convexOn_iff_gateauxBregmanDiv_nonneg hφ_diff).1 hφ_conv T_next (idLp μ_k)
  have hF_step : F (pushforwardMeasure μ_k T_next) ≤
      F μ_k + ⟪gF, T_next - idLp μ_k⟫_ℝ + (1 / τ) * gateauxBregmanDiv φ_k T_next (idLp μ_k) := by
    have hg_id : gateauxGrad (pullbackReal F μ_k) (idLp μ_k) = gF :=
      gateauxGrad_pullbackReal_id hgF
    rw [gateauxBregmanDiv_def, pullbackReal_apply, pullbackReal_apply, pushforwardMeasure_idLp,
      hg_id] at hsmooth
    have hL_le : L * gateauxBregmanDiv φ_k T_next (idLp μ_k) ≤
        (1 / τ) * gateauxBregmanDiv φ_k T_next (idLp μ_k) :=
      mul_le_mul_of_nonneg_right hτL hdiv_nonneg
    linarith
  have h3pt_div : ⟪gF, T_next - idLp μ_k⟫_ℝ + (1 / τ) * gateauxBregmanDiv φ_k T_next (idLp μ_k) ≤
      ⟪gF, T - idLp μ_k⟫_ℝ + (1 / τ) * gateauxBregmanDiv φ_k T (idLp μ_k) -
        (1 / τ) * gateauxBregmanDiv φ_k T T_next := by
    have hm := mul_le_mul_of_nonneg_left h3pt (inv_nonneg.2 hτ.le)
    dsimp only [ψ] at hm
    rw [one_div]
    have h1 : τ⁻¹ * (τ * ⟪gF, T - idLp μ_k⟫_ℝ + gateauxBregmanDiv φ_k T (idLp μ_k)) =
        ⟪gF, T - idLp μ_k⟫_ℝ + τ⁻¹ * gateauxBregmanDiv φ_k T (idLp μ_k) := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
    have h2 : τ⁻¹ * (τ * ⟪gF, T_next - idLp μ_k⟫_ℝ + gateauxBregmanDiv φ_k T_next (idLp μ_k) +
        gateauxBregmanDiv φ_k T T_next) =
        ⟪gF, T_next - idLp μ_k⟫_ℝ + τ⁻¹ * gateauxBregmanDiv φ_k T_next (idLp μ_k) +
          τ⁻¹ * gateauxBregmanDiv φ_k T T_next := by
      rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul]
    linarith
  linarith

/-- **Descent lemma for Wasserstein mirror descent** (`prop:descent_mirror`, `main.tex:266–271`,
`appendix/proofs.tex:30–71`):
`F(μ_{k+1}) ≤ F(μ_k) - (1 / τ) D_{φ_{μ_k}}(id, T_{k+1}) ≤ F(μ_k)`. -/
theorem prop_descent_mirror (F : WassersteinSpace 2 E → ℝ) {μ_k : WassersteinSpace 2 E}
    {φ_k : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ_k)
    (hφ_diff : ∀ T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ φ_k T)
    (gF : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (hgF : HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) μ_k gF)
    {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    {T_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    (hmin : IsMinOn (fun T ↦ gateauxBregmanDiv φ_k T (idLp μ_k) + τ * ⟪gF, T - idLp μ_k⟫_ℝ)
      Set.univ T_next)
    (hsmooth : gateauxBregmanDiv (pullbackReal F μ_k) T_next (idLp μ_k) ≤
      L * gateauxBregmanDiv φ_k T_next (idLp μ_k)) :
    F (pushforwardMeasure μ_k T_next) ≤
      F μ_k - (1 / τ) * gateauxBregmanDiv φ_k (idLp μ_k) T_next ∧
    F (pushforwardMeasure μ_k T_next) ≤ F μ_k := by
  have hL_le : L ≤ 1 / τ := (le_div_iff₀ hτ).2 (by linarith [(le_div_iff₀ hL).1 hτL])
  have hstep := md_three_point_step F hφ_conv hφ_diff gF hgF hL hτ hL_le hmin hsmooth (idLp μ_k)
  rw [sub_self, inner_zero_right, gateauxBregmanDiv_self, mul_zero, add_zero, add_zero] at hstep
  have hnonneg : 0 ≤ (1 / τ) * gateauxBregmanDiv φ_k (idLp μ_k) T_next :=
    mul_nonneg (one_div_nonneg.2 hτ.le)
      ((convexOn_iff_gateauxBregmanDiv_nonneg hφ_diff).1 hφ_conv (idLp μ_k) T_next)
  exact ⟨hstep, by linarith⟩

/-- **Curvewise mirror descent lemma** (`prop:descent_mirror`, `main.tex:266–271`):
corollary of `prop_descent_mirror` for pushforward-compatible Bregman potential `φ_raw`
under `IsRelSmoothAlongCurve L F φ_raw μ_k (idLp μ_k) T_next`. -/
theorem prop_descent_mirror_of_isRelSmoothAlongCurve
    (F φ_raw : WassersteinSpace 2 E → ℝ) {μ_k : WassersteinSpace 2 E}
    (hφ_conv : ConvexOn ℝ Set.univ (pullbackReal φ_raw μ_k))
    (hφ_diff : ∀ T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ (pullbackReal φ_raw μ_k) T)
    (gF : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (hgF : HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) μ_k gF)
    {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    {T_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    (hmin : IsMinOn (fun T ↦ gateauxBregmanDiv (pullbackReal φ_raw μ_k) T (idLp μ_k) +
        τ * ⟪gF, T - idLp μ_k⟫_ℝ) Set.univ T_next)
    (hsmooth : IsRelSmoothAlongCurve L F φ_raw μ_k (idLp μ_k) T_next) :
    F (pushforwardMeasure μ_k T_next) ≤
      F μ_k - (1 / τ) * gateauxBregmanDiv (pullbackReal φ_raw μ_k) (idLp μ_k) T_next ∧
    F (pushforwardMeasure μ_k T_next) ≤ F μ_k :=
  prop_descent_mirror F hφ_conv hφ_diff gF hgF hL hτ hτL hmin
    (isRelSmoothAlongCurve_apply_one_zero hsmooth)

/-- **One-step Lyapunov progress for mirror descent** (`eq:bound_F`, `appendix/proofs.tex:91–93`):
`F(μ_{k+1}) - F(ν) ≤ (1 / τ - α) D_{φ_{μ_k}}(T_{opt}, id)`
`- (1 / τ) D_{φ_{μ_{k+1}}}(U_{opt}, id)`. -/
theorem md_one_step_progress (F : WassersteinSpace 2 E → ℝ)
    (φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ)
    {μ_k ν : WassersteinSpace 2 E}
    (hμk_ac : ((μ_k : ProbabilityMeasure E) : Measure E) ≪ volume)
    (htri : SatisfiesBregmanTriangle φ)
    (hφ_conv : ConvexOn ℝ Set.univ (φ μ_k))
    (hφ_diff : ∀ T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ (φ μ_k) T)
    (gF : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (hgF : HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) μ_k gF)
    {L τ α : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    {T_next T_opt : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    {U_opt : Lp E 2 ((pushforwardMeasure μ_k T_next : ProbabilityMeasure E) : Measure E)}
    (hμk1_ac : ((pushforwardMeasure μ_k T_next : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hmin : IsMinOn (fun T ↦ gateauxBregmanDiv (φ μ_k) T (idLp μ_k) + τ * ⟪gF, T - idLp μ_k⟫_ℝ)
      Set.univ T_next)
    (hsmooth : gateauxBregmanDiv (pullbackReal F μ_k) T_next (idLp μ_k) ≤
      L * gateauxBregmanDiv (φ μ_k) T_next (idLp μ_k))
    (hT_opt : IsBregmanTransportMin φ μ_k ν T_opt)
    (hU_opt : IsBregmanTransportMin φ (pushforwardMeasure μ_k T_next) ν U_opt)
    (hrel_conv : α * gateauxBregmanDiv (φ μ_k) T_opt (idLp μ_k) ≤
      gateauxBregmanDiv (pullbackReal F μ_k) T_opt (idLp μ_k)) :
    F (pushforwardMeasure μ_k T_next) - F ν ≤
      (1 / τ - α) * gateauxBregmanDiv (φ μ_k) T_opt (idLp μ_k) -
        (1 / τ) * gateauxBregmanDiv (φ (pushforwardMeasure μ_k T_next)) U_opt
          (idLp (pushforwardMeasure μ_k T_next)) := by
  have hL_le : L ≤ 1 / τ := (le_div_iff₀ hτ).2 (by linarith [(le_div_iff₀ hL).1 hτL])
  have hstep := md_three_point_step F hφ_conv hφ_diff gF hgF hL hτ hL_le hmin hsmooth T_opt
  have hg_id : gateauxGrad (pullbackReal F μ_k) (idLp μ_k) = gF := gateauxGrad_pullbackReal_id hgF
  rw [gateauxBregmanDiv_def (pullbackReal F μ_k), pullbackReal_apply, pullbackReal_apply,
    hT_opt.1, pushforwardMeasure_idLp, hg_id] at hrel_conv
  have htri_step := htri μ_k (pushforwardMeasure μ_k T_next) ν T_opt U_opt T_next
    hμk_ac hμk1_ac hT_opt hU_opt rfl
  have htri_mul := mul_le_mul_of_nonneg_left htri_step (one_div_nonneg.2 hτ.le)
  linarith

private lemma md_one_step_progress_seq (F φ_raw : WassersteinSpace 2 E → ℝ)
    (G : WassersteinSpace 2 E → E → E) {μ_k μ_k1 ν : WassersteinSpace 2 E}
    {T_step T_opt gF gφ : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    {U_opt gφ1 : Lp E 2 ((μ_k1 : ProbabilityMeasure E) : Measure E)}
    {L τ α : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    (heq : pushforwardMeasure μ_k T_step = μ_k1)
    (hμk_ac : ((μ_k : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hμk1_ac : ((μ_k1 : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hgφ : HasTangentWassersteinGradAt (fun η ↦ (φ_raw η : EReal)) μ_k gφ)
    (hG_ae : (G μ_k : E → E) =ᵐ[((μ_k : ProbabilityMeasure E) : Measure E)] (gφ : E → E))
    (hG_meas : Measurable (G μ_k)) (hG_bij : Function.Bijective (G μ_k))
    (hG_ac : (((μ_k : ProbabilityMeasure E) : Measure E).map (G μ_k)) ≪ volume)
    (hgφ1 : HasTangentWassersteinGradAt (fun η ↦ (φ_raw η : EReal)) μ_k1 gφ1)
    (hG1_ae : (G μ_k1 : E → E) =ᵐ[((μ_k1 : ProbabilityMeasure E) : Measure E)] (gφ1 : E → E))
    (hG1_meas : Measurable (G μ_k1)) (hG1_bij : Function.Bijective (G μ_k1))
    (hG1_ac : (((μ_k1 : ProbabilityMeasure E) : Measure E).map (G μ_k1)) ≪ volume)
    (htri : SatisfiesBregmanTriangle (fun η ↦ pullbackReal φ_raw η))
    (hφ_conv : ConvexOn ℝ Set.univ (pullbackReal φ_raw μ_k))
    (hφ_diff : ∀ T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ (pullbackReal φ_raw μ_k) T)
    (hgF : HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) μ_k gF)
    (hmin : IsMinOn (fun T ↦ gateauxBregmanDiv (pullbackReal φ_raw μ_k) T (idLp μ_k) +
        τ * ⟪gF, T - idLp μ_k⟫_ℝ) Set.univ T_step)
    (hsmooth : IsRelSmoothAlongCurve L F φ_raw μ_k (idLp μ_k) T_step)
    (hT_opt : IsBregmanTransportMin (fun η ↦ pullbackReal φ_raw η) μ_k ν T_opt)
    (hU_opt : IsBregmanTransportMin (fun η ↦ pullbackReal φ_raw η) μ_k1 ν U_opt)
    (hrel_conv : IsRelConvexAlongCurve α F φ_raw μ_k (idLp μ_k) T_opt) :
    F μ_k1 - F ν ≤
      (1 / τ - α) * bregmanOptimalCost φ_raw G ν μ_k -
        (1 / τ) * bregmanOptimalCost φ_raw G ν μ_k1 := by
  subst heq
  have hprog := md_one_step_progress F (fun η ↦ pullbackReal φ_raw η) hμk_ac htri hφ_conv
    hφ_diff gF hgF hL hτ hτL hμk1_ac hmin (isRelSmoothAlongCurve_apply_one_zero hsmooth)
    hT_opt hU_opt (isRelConvexAlongCurve_apply_one_zero hrel_conv)
  have hcost0 : bregmanOptimalCost φ_raw G ν μ_k =
      gateauxBregmanDiv (pullbackReal φ_raw μ_k) T_opt (idLp μ_k) :=
    bregmanOptimalCost_eq_of_isBregmanTransportMin φ_raw G hμk_ac hgφ hG_ae hG_meas hG_bij hG_ac
      hT_opt
  have hcost1 : bregmanOptimalCost φ_raw G ν (pushforwardMeasure μ_k T_step) =
      gateauxBregmanDiv (pullbackReal φ_raw (pushforwardMeasure μ_k T_step)) U_opt
        (idLp (pushforwardMeasure μ_k T_step)) :=
    bregmanOptimalCost_eq_of_isBregmanTransportMin φ_raw G hμk1_ac hgφ1 hG1_ae hG1_meas
      hG1_bij hG1_ac hU_opt
  rw [hcost0, hcost1]
  exact hprog

/-- **Global convergence of Wasserstein mirror descent** (`prop:bound_md`, `main.tex:276–283`,
`appendix/proofs.tex:74–104`):
1. For all `0 ≤ α` with `τ * α < 1` and all `k ≥ 1`,
   `F(μ_k) - F(ν) ≤ ((1 - α * τ) / (k * τ)) * W_φ(ν, μ_0)`.
2. When `0 < α`, `F(μ_k) - F(ν) ≤ (α / ((1 - τ * α)⁻¹ ^ k - 1)) * W_φ(ν, μ_0)
   ≤ ((1 - α * τ) / (k * τ)) * W_φ(ν, μ_0)`.
3. When `0 < α` and `ν = μ*` minimizes `F` (`F(μ*) ≤ F(μ_k)`),
   `W_φ(μ*, μ_k) ≤ (1 - τ * α) ^ k * W_φ(μ*, μ_0)`. -/
theorem prop_bound_md (F φ_raw : WassersteinSpace 2 E → ℝ) (G : WassersteinSpace 2 E → E → E)
    {μ : ℕ → WassersteinSpace 2 E} {ν : WassersteinSpace 2 E}
    {T_step T_opt gF gφ : ∀ k : ℕ, Lp E 2 ((μ k : ProbabilityMeasure E) : Measure E)}
    {L τ α : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    (hα : 0 ≤ α) (hτα : τ * α < 1)
    (hμ_succ : ∀ k : ℕ, μ (k + 1) = pushforwardMeasure (μ k) (T_step k))
    (hμ_ac : ∀ k : ℕ, ((μ k : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hgφ : ∀ k : ℕ, HasTangentWassersteinGradAt (fun η ↦ (φ_raw η : EReal)) (μ k) (gφ k))
    (hG_ae : ∀ k : ℕ,
      (G (μ k) : E → E) =ᵐ[((μ k : ProbabilityMeasure E) : Measure E)] (gφ k : E → E))
    (hG_meas : ∀ k : ℕ, Measurable (G (μ k)))
    (hG_bij : ∀ k : ℕ, Function.Bijective (G (μ k)))
    (hG_ac : ∀ k : ℕ, (((μ k : ProbabilityMeasure E) : Measure E).map (G (μ k))) ≪ volume)
    (htri : SatisfiesBregmanTriangle (fun η ↦ pullbackReal φ_raw η))
    (hφ_conv : ∀ k : ℕ, ConvexOn ℝ Set.univ (pullbackReal φ_raw (μ k)))
    (hφ_diff : ∀ k : ℕ, ∀ T : Lp E 2 ((μ k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ (pullbackReal φ_raw (μ k)) T)
    (hgF : ∀ k : ℕ, HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) (μ k) (gF k))
    (hmin : ∀ k : ℕ, IsMinOn (fun T ↦ gateauxBregmanDiv (pullbackReal φ_raw (μ k)) T
        (idLp (μ k)) + τ * ⟪gF k, T - idLp (μ k)⟫_ℝ) Set.univ (T_step k))
    (hsmooth : ∀ k : ℕ, IsRelSmoothAlongCurve L F φ_raw (μ k) (idLp (μ k)) (T_step k))
    (hT_opt : ∀ k : ℕ, IsBregmanTransportMin (fun η ↦ pullbackReal φ_raw η) (μ k) ν (T_opt k))
    (hrel_conv : ∀ k : ℕ, IsRelConvexAlongCurve α F φ_raw (μ k) (idLp (μ k)) (T_opt k)) :
    (∀ k : ℕ, 1 ≤ k → F (μ k) - F ν ≤
      ((1 - α * τ) / ((k : ℝ) * τ)) * bregmanOptimalCost φ_raw G ν (μ 0)) ∧
    (0 < α → ∀ k : ℕ, 1 ≤ k →
      F (μ k) - F ν ≤ (α / ((1 - τ * α)⁻¹ ^ k - 1)) * bregmanOptimalCost φ_raw G ν (μ 0) ∧
      (α / ((1 - τ * α)⁻¹ ^ k - 1)) * bregmanOptimalCost φ_raw G ν (μ 0) ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * bregmanOptimalCost φ_raw G ν (μ 0)) ∧
    (0 < α → (∀ k : ℕ, F ν ≤ F (μ k)) → ∀ k : ℕ,
      bregmanOptimalCost φ_raw G ν (μ k) ≤
        (1 - τ * α) ^ k * bregmanOptimalCost φ_raw G ν (μ 0)) := by
  have hαβ : α < 1 / τ := by rw [lt_div_iff₀ hτ]; linarith
  have hratio : (1 / τ) / (1 / τ - α) = (1 - τ * α)⁻¹ := by
    have h1 : 1 - τ * α ≠ 0 := by linarith
    field_simp [hτ.ne', h1]
  have hcoeff (k : ℕ) : (1 / τ - α) / (k : ℝ) = (1 - α * τ) / ((k : ℝ) * τ) := by
    field_simp [hτ.ne']
  have hW_nonneg (k : ℕ) : 0 ≤ bregmanOptimalCost φ_raw G ν (μ k) := by
    rw [bregmanOptimalCost_eq_of_isBregmanTransportMin φ_raw G (hμ_ac k) (hgφ k) (hG_ae k)
      (hG_meas k) (hG_bij k) (hG_ac k) (hT_opt k)]
    exact (convexOn_iff_gateauxBregmanDiv_nonneg (hφ_diff k)).1 (hφ_conv k) (T_opt k)
      (idLp (μ k))
  have hF_dec (k : ℕ) (hk : 1 ≤ k) : F (μ k) ≤ F (μ (k - 1)) := by
    cases k with
    | zero => omega
    | succ m =>
      rw [Nat.succ_sub_one, hμ_succ m]
      exact (prop_descent_mirror_of_isRelSmoothAlongCurve F φ_raw (hφ_conv m) (hφ_diff m)
        (gF m) (hgF m) hL hτ hτL (hmin m) (hsmooth m)).2
  have hlyap (k : ℕ) : F (μ (k + 1)) - F ν ≤
      (1 / τ - α) * bregmanOptimalCost φ_raw G ν (μ k) -
        (1 / τ) * bregmanOptimalCost φ_raw G ν (μ (k + 1)) :=
    md_one_step_progress_seq F φ_raw G hL hτ hτL (hμ_succ k).symm (hμ_ac k) (hμ_ac (k + 1))
      (hgφ k) (hG_ae k) (hG_meas k) (hG_bij k) (hG_ac k) (hgφ (k + 1)) (hG_ae (k + 1))
      (hG_meas (k + 1)) (hG_bij (k + 1)) (hG_ac (k + 1)) htri (hφ_conv k) (hφ_diff k)
      (hgF k) (hmin k) (hsmooth k) (hT_opt k) (hT_opt (k + 1)) (hrel_conv k)
  refine ⟨fun k hk ↦ ?_, fun hα_pos k hk ↦ ?_, fun _ hmin_ν k ↦ ?_⟩
  · have h := ineq_lu_nonneg hα hαβ hF_dec hW_nonneg hlyap hk
    rwa [hcoeff k] at h
  · have h := ineq_lu_pos hα_pos hαβ hF_dec hW_nonneg hlyap hk
    rwa [hratio, hcoeff k] at h
  · induction k with
    | zero => simp
    | succ k ih =>
      have hk_step := hlyap k
      have hFk1 : 0 ≤ F (μ (k + 1)) - F ν := sub_nonneg.2 (hmin_ν (k + 1))
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : (1 / τ) * bregmanOptimalCost φ_raw G ν (μ (k + 1)) ≤
          (1 / τ - α) * bregmanOptimalCost φ_raw G ν (μ k)) hτ.le
      have hlhs : τ * ((1 / τ) * bregmanOptimalCost φ_raw G ν (μ (k + 1))) =
          bregmanOptimalCost φ_raw G ν (μ (k + 1)) := by field_simp [hτ.ne']
      have hrhs : τ * ((1 / τ - α) * bregmanOptimalCost φ_raw G ν (μ k)) =
          (1 - τ * α) * bregmanOptimalCost φ_raw G ν (μ k) := by field_simp [hτ.ne']
      rw [hlhs, hrhs] at hmul
      calc bregmanOptimalCost φ_raw G ν (μ (k + 1))
          ≤ (1 - τ * α) * bregmanOptimalCost φ_raw G ν (μ k) := hmul
        _ ≤ (1 - τ * α) * ((1 - τ * α) ^ k * bregmanOptimalCost φ_raw G ν (μ 0)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - τ * α) ^ (k + 1) * bregmanOptimalCost φ_raw G ν (μ 0) := by ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma potential_bregman_bounds [CompleteSpace E] {V : E → ℝ} {η L_V : ℝ}
    (hη : 0 < η) (hV_sc : StrongConvexOn Set.univ η V) (hV_diff : Differentiable ℝ V)
    (hV_lip : ∀ x y : E, ‖gradient V x - gradient V y‖ ≤ L_V * ‖x - y‖) (x h : E) :
    0 ≤ V (x + h) - V x - ⟪gradient V x, h⟫_ℝ ∧
      V (x + h) - V x - ⟪gradient V x, h⟫_ℝ ≤ (max L_V 0 / 2) * ‖h‖ ^ 2 := by
  have hlo : V x + ⟪gradient V x, h⟫_ℝ + η / 2 * ‖h‖ ^ 2 ≤ V (x + h) := by
    have hsec := hV_sc.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ (x + h))
      (hV_diff x).hasFDerivAt.hasFDerivWithinAt
    rwa [add_sub_cancel_left, ← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hsec
  have hlow : 0 ≤ V (x + h) - V x - ⟪gradient V x, h⟫_ℝ := by nlinarith [sq_nonneg ‖h‖]
  let M : ℝ := max L_V 0
  have hM_lip : ∀ a b : E, ‖gradient V a - gradient V b‖ ≤ M * ‖a - b‖ := fun a b ↦
    (hV_lip a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let ψ : ℝ → ℝ := fun t ↦
    (M / 2) * t ^ 2 * ‖h‖ ^ 2 - (V (x + t • h) - V x - t * ⟪gradient V x, h⟫_ℝ)
  have hψ_deriv : ∀ t : ℝ,
      HasDerivAt ψ (M * t * ‖h‖ ^ 2 - ⟪gradient V (x + t • h) - gradient V x, h⟫_ℝ) t :=
    fun t ↦ by
      have hγ : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const h).const_add x
      have hVγ : HasDerivAt (fun s : ℝ ↦ V (x + s • h)) ⟪gradient V (x + t • h), h⟫_ℝ t := by
        have hd := (hV_diff (x + t • h)).hasFDerivAt.comp_hasDerivAt t hγ
        rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hd
      have hlin : HasDerivAt (fun s : ℝ ↦ V (x + s • h) - V x - s * ⟪gradient V x, h⟫_ℝ)
          (⟪gradient V (x + t • h), h⟫_ℝ - ⟪gradient V x, h⟫_ℝ) t :=
        ((hVγ.sub_const (V x)).sub ((hasDerivAt_id t).mul_const ⟪gradient V x, h⟫_ℝ)).congr_deriv
          (by simp)
      have hq : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2 * ‖h‖ ^ 2) (M * t * ‖h‖ ^ 2) t :=
        (((hasDerivAt_pow 2 t).const_mul (M / 2)).mul_const (‖h‖ ^ 2)).congr_deriv (by ring)
      exact (hq.sub hlin).congr_deriv (by rw [inner_sub_left])
  have hψ_mono : MonotoneOn ψ (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_deriv t).hasDerivWithinAt) (fun t ht ↦ ?_)
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have hcs : ⟪gradient V (x + t • h) - gradient V x, h⟫_ℝ ≤ M * t * ‖h‖ ^ 2 := by
      calc ⟪gradient V (x + t • h) - gradient V x, h⟫_ℝ
          ≤ ‖gradient V (x + t • h) - gradient V x‖ * ‖h‖ := real_inner_le_norm _ _
        _ ≤ (M * ‖(x + t • h) - x‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (hM_lip (x + t • h) x) (norm_nonneg h)
        _ = M * t * ‖h‖ ^ 2 := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]; ring
    linarith
  have h01 := hψ_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [ψ] at h01
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    zero_smul, add_zero, sub_self, one_pow, mul_one, one_smul] at h01
  exact ⟨hlow, by linarith⟩

/-- **Mirror descent with strongly convex potential Bregman function** (`eq:scheme_V`,
`main.tex:296–299`): for differentiable `η`-strongly convex (`0 < η`) and `L_V`-smooth
`V : E → ℝ`, the mirror descent step with `φ_μ^V(R) = ∫ V (R x) dμ(x)` satisfies
`T_{k+1} = ∇ V^* ∘ (∇ V - τ g_F)` `μ`-a.e. -/
theorem md_potential_step_iff {μ : WassersteinSpace 2 E} {V : E → ℝ} {η L_V : ℝ}
    (hη : 0 < η) (hV_sc : StrongConvexOn Set.univ η V) (hV_diff : Differentiable ℝ V)
    (hV_lip : ∀ x y : E, ‖gradient V x - gradient V y‖ ≤ L_V * ‖x - y‖)
    (gF : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (τ : ℝ)
    (T_next : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsMinOn (fun T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
        gateauxBregmanDiv
          (fun R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
            ∫ x, V (R x) ∂((μ : ProbabilityMeasure E) : Measure E))
          T (idLp μ) + τ * ⟪gF, T - idLp μ⟫_ℝ) Set.univ T_next ↔
      (T_next : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)]
        fun x ↦ gradient (fenchelConjReal V) (gradient V x - τ • gF x) := by
  let μm := ((μ : ProbabilityMeasure E) : Measure E)
  let φ : Lp E 2 μm → ℝ := fun R ↦ ∫ x, V (R x) ∂μm
  let M : ℝ := max L_V 0
  have hM0 : 0 ≤ M := le_max_right L_V 0
  have hM_lip : ∀ a b : E, ‖gradient V a - gradient V b‖ ≤ M * ‖a - b‖ := fun a b ↦
    (hV_lip a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hgrad_cont : Continuous (gradient V) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (M + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc ‖gradient V y - gradient V x‖ ≤ M * ‖y - x‖ := hM_lip y x
      _ ≤ (M + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hV_growth : ∀ x : E, ‖gradient V x‖ ≤ max ‖gradient V 0‖ M * (1 + ‖x‖) := fun x ↦ by
    have htri : ‖gradient V x‖ ≤ ‖gradient V 0‖ + ‖gradient V x - gradient V 0‖ := by
      simpa only [add_sub_cancel] using norm_add_le (gradient V 0) (gradient V x - gradient V 0)
    have h0 := hM_lip x 0
    rw [sub_zero] at h0
    have hm : ‖gradient V 0‖ + M * ‖x‖ ≤ max ‖gradient V 0‖ M * (1 + ‖x‖) := by
      have h1 : ‖gradient V 0‖ ≤ max ‖gradient V 0‖ M := le_max_left _ _
      have h2 : M * ‖x‖ ≤ max ‖gradient V 0‖ M * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      linarith [show max ‖gradient V 0‖ M * (1 + ‖x‖) =
        max ‖gradient V 0‖ M + max ‖gradient V 0‖ M * ‖x‖ by ring]
    linarith
  have hR_int : ∀ R : Lp E 2 μm, Integrable (fun x ↦ V (R x)) μm := fun R ↦
    TauCeti.integrable_comp_of_norm_gradient_le hV_diff hV_growth (Lp.memLp R)
  have hgrad_mem : ∀ R : Lp E 2 μm, MemLp (fun x ↦ gradient V (R x)) 2 μm := fun R ↦ by
    refine ((memLp_const (p := 2) (μ := μm) ‖gradient V 0‖).add
      ((Lp.memLp R).norm.const_mul M)).mono'
      (hgrad_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable R)) (.of_forall fun x ↦ ?_)
    have htri : ‖gradient V (R x)‖ ≤ ‖gradient V 0‖ + ‖gradient V (R x) - gradient V 0‖ := by
      simpa only [add_sub_cancel] using
        norm_add_le (gradient V 0) (gradient V (R x) - gradient V 0)
    have h0 := hM_lip (R x) 0
    rw [sub_zero] at h0
    dsimp only [Pi.add_apply]
    linarith
  have hfderiv : ∀ S : Lp E 2 μm,
      HasFDerivAt φ (innerSL ℝ ((hgrad_mem S).toLp (fun x ↦ gradient V (S x)))) S := fun S ↦ by
    let gS := (hgrad_mem S).toLp (fun x ↦ gradient V (S x))
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : Lp E 2 μm) (div_pos hε (by positivity :
      (0 : ℝ) < M / 2 + 1))] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hinner : (innerSL ℝ gS) h = ∫ x, ⟪gradient V (S x), h x⟫_ℝ ∂μm := by
      rw [innerSL_apply_apply, L2.inner_def]
      exact integral_congr_ae ((hgrad_mem S).coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx])
    have hint_in : Integrable (fun x ↦ ⟪gradient V (S x), h x⟫_ℝ) μm := by
      have h1 := (memLp_two_iff_integrable_sq_norm (hgrad_mem S).aestronglyMeasurable).1
        (hgrad_mem S)
      have h2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).1 (Lp.memLp h)
      refine (h1.add h2).mono' ((hgrad_mem S).aestronglyMeasurable.inner
        (Lp.aestronglyMeasurable h)) (.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [abs_real_inner_le_norm (gradient V (S x)) (h x),
        sq_nonneg (‖gradient V (S x)‖ - ‖h x‖)]
    have hdiff_eq : φ (S + h) - φ S - (innerSL ℝ gS) h =
        ∫ x, (V (S x + h x) - V (S x) - ⟪gradient V (S x), h x⟫_ℝ) ∂μm := by
      dsimp only [φ]
      have hs1 := (integral_sub (hR_int (S + h)) (hR_int S)).symm
      have hs2 := (integral_sub ((hR_int (S + h)).sub (hR_int S)) hint_in).symm
      dsimp only [Pi.sub_apply] at hs1 hs2
      rw [hinner, hs1, hs2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add S h] with x hx
      rw [hx, Pi.add_apply]
    have hnn : 0 ≤ φ (S + h) - φ S - (innerSL ℝ gS) h := by
      rw [hdiff_eq]
      exact integral_nonneg fun x ↦ (potential_bregman_bounds hη hV_sc hV_diff hV_lip (S x) (h x)).1
    have hsq_int : Integrable (fun x ↦ ‖h x‖ ^ 2) μm :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).1 (Lp.memLp h)
    have hsq_eq : ∫ x, ‖h x‖ ^ 2 ∂μm = ‖h‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact (integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (h x))).symm
    have hle_quad : φ (S + h) - φ S - (innerSL ℝ gS) h ≤ (M / 2) * ‖h‖ ^ 2 := by
      rw [hdiff_eq, ← hsq_eq, ← integral_const_mul]
      have hint_lhs : Integrable (fun x ↦ V (S x + h x) - V (S x) - ⟪gradient V (S x), h x⟫_ℝ)
          μm := by
        have h' := ((hR_int (S + h)).sub (hR_int S)).sub hint_in
        refine h'.congr ?_
        filter_upwards [Lp.coeFn_add S h] with x hx
        dsimp only [Pi.sub_apply]
        rw [hx, Pi.add_apply]
      exact integral_mono hint_lhs (hsq_int.const_mul (M / 2)) fun x ↦
        (potential_bregman_bounds hη hV_sc hV_diff hV_lip (S x) (h x)).2
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc φ (S + h) - φ S - (innerSL ℝ gS) h ≤ (M / 2) * ‖h‖ ^ 2 := hle_quad
      _ ≤ (M / 2 + 1) * ‖h‖ * ‖h‖ := by
          nlinarith [sq_nonneg ‖h‖, norm_nonneg h]
      _ ≤ (M / 2 + 1) * (ε / (M / 2 + 1)) * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
          exact mul_le_mul_of_nonneg_left hh.le (by positivity)
      _ = ε * ‖h‖ := by
          rw [mul_div_cancel₀ ε (by positivity)]
  have hgrad_eq : ∀ S : Lp E 2 μm,
      gateauxGrad φ S = (hgrad_mem S).toLp (fun x ↦ gradient V (S x)) := fun S ↦
    gateauxGrad_eq_of_hasGateauxDerivAt (hfderiv S).hasGateauxDerivAt
  have hφ_diff : ∀ S : Lp E 2 μm, GateauxDifferentiableAt ℝ φ S := fun S ↦
    (hfderiv S).hasGateauxDerivAt.gateauxDifferentiableAt
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine (convexOn_iff_gateauxBregmanDiv_nonneg hφ_diff).2 fun T S ↦ ?_
    rw [gateauxBregmanDiv_integral_potential hV_diff T S (hR_int T) (hR_int S)
      (hgrad_mem S) (hgrad_eq S)]
    refine integral_nonneg fun x ↦ ?_
    rw [gateauxBregmanDiv_def, gateauxGrad_eq_gradient (hV_diff (S x))]
    have hpt := (potential_bregman_bounds hη hV_sc hV_diff hV_lip (S x) (T x - S x)).1
    rwa [add_sub_cancel] at hpt
  rw [md_first_order_iff hφ_conv hφ_diff gF τ T_next]
  obtain ⟨-, -, hleft, hright, -, -⟩ :=
    hasGradientAt_fenchelConjReal_of_strongConvexOn hη hV_sc hV_diff
  have hT_ae : ((gateauxGrad φ T_next : Lp E 2 μm) : E → E) =ᵐ[μm]
      fun x ↦ gradient V (T_next x) := by
    rw [hgrad_eq T_next]; exact (hgrad_mem T_next).coeFn_toLp
  have hid_ae : ((gateauxGrad φ (idLp μ) - τ • gF : Lp E 2 μm) : E → E) =ᵐ[μm]
      fun x ↦ gradient V x - τ • gF x := by
    filter_upwards [Lp.coeFn_sub (gateauxGrad φ (idLp μ)) (τ • gF),
      Lp.coeFn_smul τ gF, (hgrad_mem (idLp μ)).coeFn_toLp, idLp_ae_eq μ] with
      x hx1 hx2 hx3 hx4
    rw [hx1, Pi.sub_apply, hgrad_eq (idLp μ), hx3, hx4, id_eq, hx2, Pi.smul_apply]
  constructor
  · intro h
    filter_upwards [hT_ae, hid_ae] with x hx1 hx2
    have h' : ((gateauxGrad φ T_next : Lp E 2 μm) : E → E) x =
        ((gateauxGrad φ (idLp μ) - τ • gF : Lp E 2 μm) : E → E) x := by rw [h]
    rw [hx1, hx2] at h'
    calc T_next x = gradient (fenchelConjReal V) (gradient V (T_next x)) := (hleft _).symm
      _ = gradient (fenchelConjReal V) (gradient V x - τ • gF x) := by rw [h']
  · intro h
    apply Lp.ext_iff.2
    filter_upwards [hT_ae, hid_ae, h] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, hright]

end MirrorDescentConvergence

section PreconditionedGradientConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **First-order optimality for Wasserstein preconditioned gradient descent** (`eq:pgd`,
`main.tex:312–314`): `T_{k+1}` minimizes `T ↦ τ * φ_h((id - T) / τ) + ⟪gF, T - id⟫` iff
`∇ φ_h((id - T_{k+1}) / τ) = gF`, equivalently `T_{k+1} = id - τ • grad_inv gF`. -/
theorem pgd_first_order_iff {μ : WassersteinSpace 2 E}
    {φ_h : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ_h)
    (hφ_diff : ∀ T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ φ_h T)
    (gF : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) {τ : ℝ} (hτ : 0 < τ)
    (T_next : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsMinOn (fun T ↦ τ * φ_h (τ⁻¹ • (idLp μ - T)) + ⟪gF, T - idLp μ⟫_ℝ) Set.univ T_next ↔
      gateauxGrad φ_h (τ⁻¹ • (idLp μ - T_next)) = gF := by
  set J : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ :=
    fun T ↦ τ * φ_h (τ⁻¹ • (idLp μ - T)) + ⟪gF, T - idLp μ⟫_ℝ
  have hJ_conv : ConvexOn ℝ Set.univ J := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [J]
    have haff : τ⁻¹ • (idLp μ - (a • x + b • y)) =
        a • (τ⁻¹ • (idLp μ - x)) + b • (τ⁻¹ • (idLp μ - y)) := by
      calc τ⁻¹ • (idLp μ - (a • x + b • y))
          = τ⁻¹ • ((a + b) • idLp μ - (a • x + b • y)) := by rw [hab, one_smul]
        _ = a • (τ⁻¹ • (idLp μ - x)) + b • (τ⁻¹ • (idLp μ - y)) := by module
    have hlin : (a • x + b • y) - idLp μ = a • (x - idLp μ) + b • (y - idLp μ) := by
      calc (a • x + b • y) - idLp μ = (a • x + b • y) - (a + b) • idLp μ := by rw [hab, one_smul]
        _ = a • (x - idLp μ) + b • (y - idLp μ) := by module
    rw [haff, hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hc := mul_le_mul_of_nonneg_left
      (hφ_conv.2 (mem_univ (τ⁻¹ • (idLp μ - x))) (mem_univ (τ⁻¹ • (idLp μ - y))) ha hb hab)
      hτ.le
    simp only [smul_eq_mul] at hc ⊢
    linarith
  have hJ_diff : ∀ T, HasGateauxDerivAt J
      (innerSL ℝ (-gateauxGrad φ_h (τ⁻¹ • (idLp μ - T)) + gF)) T :=
    fun T v ↦ by
      have harg : ∀ t : ℝ, τ⁻¹ • (idLp μ - (T + t • v)) =
          τ⁻¹ • (idLp μ - T) + t • ((-τ⁻¹) • v) := fun t ↦ by module
      have hd1 : HasDerivAt (fun t : ℝ ↦ τ * φ_h (τ⁻¹ • (idLp μ - (T + t • v))))
          ⟪-gateauxGrad φ_h (τ⁻¹ • (idLp μ - T)), v⟫_ℝ 0 := by
        simp_rw [harg]
        have hcomp : HasDerivAt
            (fun t : ℝ ↦ τ * φ_h (τ⁻¹ • (idLp μ - T) + t • ((-τ⁻¹) • v)))
            (τ * (innerSL ℝ (gateauxGrad φ_h (τ⁻¹ • (idLp μ - T))) ((-τ⁻¹) • v))) 0 :=
          (hasGateauxDerivAt_innerSL_gateauxGrad (hφ_diff (τ⁻¹ • (idLp μ - T)))
            ((-τ⁻¹) • v)).const_mul τ
        refine hcomp.congr_deriv ?_
        rw [innerSL_apply_apply, real_inner_smul_right, inner_neg_left]
        field_simp [hτ.ne']
      have hd2 : HasDerivAt (fun t : ℝ ↦ ⟪gF, (T + t • v) - idLp μ⟫_ℝ) ⟪gF, v⟫_ℝ 0 := by
        have hexp : (fun t : ℝ ↦ ⟪gF, (T + t • v) - idLp μ⟫_ℝ) =
            fun t : ℝ ↦ ⟪gF, T - idLp μ⟫_ℝ + t * ⟪gF, v⟫_ℝ := funext fun t ↦ by
          rw [add_sub_right_comm, inner_add_right, real_inner_smul_right]
        rw [hexp]
        exact (((hasDerivAt_id (0 : ℝ)).mul_const ⟪gF, v⟫_ℝ).const_add _).congr_deriv (by simp)
      change HasDerivAt (fun t : ℝ ↦ J (T + t • v))
        ((innerSL ℝ (-gateauxGrad φ_h (τ⁻¹ • (idLp μ - T)) + gF)) v) 0
      dsimp only [J]
      rw [innerSL_apply_apply, inner_add_left]
      exact hd1.add hd2
  rw [isMinOn_univ_iff_gateauxGrad_eq_zero hJ_conv hJ_diff, neg_add_eq_zero]

/-- **First-order optimality at a Wasserstein minimizer** (`appendix/proofs.tex:166`):
if `μ_star` minimizes `F` on `WassersteinSpace 2 E`, then its tangent Wasserstein gradient
vanishes (`g_star = 0`). -/
theorem tangentWassersteinGrad_eq_zero_of_isMinOn {F : WassersteinSpace 2 E → ℝ}
    {μ_star : WassersteinSpace 2 E}
    {g_star : Lp E 2 ((μ_star : ProbabilityMeasure E) : Measure E)}
    (hmin : IsMinOn F Set.univ μ_star)
    (hg : HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) μ_star g_star) :
    g_star = 0 := by
  have hmin_pb : IsMinOn (pullbackReal F μ_star) Set.univ (idLp μ_star) := fun T _ ↦ by
    change pullbackReal F μ_star (idLp μ_star) ≤ pullbackReal F μ_star T
    rw [pullbackReal_apply, pullbackReal_apply, pushforwardMeasure_idLp]
    exact hmin (mem_univ _)
  rw [← gateauxGrad_pullbackReal_id hg]
  exact gateauxGrad_eq_zero_of_isLocalExtr (Or.inl (hmin_pb.isLocalMin Filter.univ_mem))

/-- Nonnegativity of endpoint Bregman divergences from `IsConvexAlongCurve` via
`tfae_convexAlongCurve_firstOrder`. -/
theorem gateauxBregmanDiv_nonneg_of_isConvexAlongCurve {F : WassersteinSpace 2 E → ℝ}
    {μ_k : WassersteinSpace 2 E} {S T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    {gF : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hgF : ∀ μ : WassersteinSpace 2 E,
      HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) μ (gF μ))
    (hconv : IsConvexAlongCurve F μ_k S T) :
    0 ≤ gateauxBregmanDiv (pullbackReal F μ_k) T S ∧
      0 ≤ gateauxBregmanDiv (pullbackReal F μ_k) S T := by
  have h12 := ((tfae_convexAlongCurve_firstOrder (F := F) (μ := μ_k) (S := S) (T := T)
    (g := fun t ↦ gF (pushforwardMeasure μ_k ((1 - t) • S + t • T)))
    (fun t _ ↦ hgF _)).out 1 2).1 hconv
  refine ⟨?_, ?_⟩
  · simpa using h12 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
  · simpa using h12 1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)

/-- **Three-point step for Wasserstein preconditioned gradient descent** (`eq:descent_pgd_v0`,
`appendix/proofs.tex:152–154`). -/
theorem pgd_three_point_step (F : WassersteinSpace 2 E → ℝ) {μ_k : WassersteinSpace 2 E}
    (φ_hstar : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → ℝ)
    (gF : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hgF : ∀ μ : WassersteinSpace 2 E,
      HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) μ (gF μ))
    {L τ : ℝ} (hτ : 0 < τ) (hτL : L ≤ 1 / τ)
    {T_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    (hstep_eq : T_next = idLp μ_k - τ • gateauxGrad φ_hstar (gF μ_k))
    (hconv_seg : 0 ≤ gateauxBregmanDiv (pullbackReal F μ_k) (idLp μ_k) T_next)
    (hsmooth : gateauxBregmanDiv φ_hstar
        (compLp μ_k T_next (gF (pushforwardMeasure μ_k T_next))) (gF μ_k) ≤
      L * gateauxBregmanDiv (pullbackReal F μ_k) (idLp μ_k) T_next)
    (T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)) :
    φ_hstar (compLp μ_k T_next (gF (pushforwardMeasure μ_k T_next))) ≤
      φ_hstar (compLp μ_k T (gF (pushforwardMeasure μ_k T))) +
        (1 / τ) * gateauxBregmanDiv (pullbackReal F μ_k) (idLp μ_k) T -
        (1 / τ) * gateauxBregmanDiv (pullbackReal F μ_k) T_next T -
        gateauxBregmanDiv φ_hstar (compLp μ_k T (gF (pushforwardMeasure μ_k T))) (gF μ_k) := by
  set Fk := pullbackReal F μ_k
  set gk := gF μ_k
  set gk1 := compLp μ_k T_next (gF (pushforwardMeasure μ_k T_next))
  set gT := compLp μ_k T (gF (pushforwardMeasure μ_k T))
  have hFk_grad : ∀ R : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      gateauxGrad Fk R = compLp μ_k R (gF (pushforwardMeasure μ_k R)) := fun R ↦
    gateauxGrad_pullbackReal (hgF (pushforwardMeasure μ_k R))
  have h3pt := gateauxBregmanDiv_three_point Fk (idLp μ_k) T_next T
  rw [hFk_grad T_next, hFk_grad T] at h3pt
  have hdiff_id : idLp μ_k - T_next = τ • gateauxGrad φ_hstar gk := by
    rw [hstep_eq]; abel
  rw [hdiff_id, inner_sub_left, real_inner_smul_right, real_inner_smul_right] at h3pt
  have hb1 : φ_hstar gk1 =
      φ_hstar gk + ⟪gateauxGrad φ_hstar gk, gk1 - gk⟫_ℝ + gateauxBregmanDiv φ_hstar gk1 gk := by
    rw [gateauxBregmanDiv_def]; ring
  have hb2 : gateauxBregmanDiv φ_hstar gT gk =
      φ_hstar gT - φ_hstar gk - ⟪gateauxGrad φ_hstar gk, gT - gk⟫_ℝ :=
    gateauxBregmanDiv_def φ_hstar gT gk
  have hL_le : L * gateauxBregmanDiv Fk (idLp μ_k) T_next ≤
      (1 / τ) * gateauxBregmanDiv Fk (idLp μ_k) T_next :=
    mul_le_mul_of_nonneg_right hτL hconv_seg
  have hdiv_tau : (1 / τ) * gateauxBregmanDiv Fk (idLp μ_k) T_next =
      (1 / τ) * gateauxBregmanDiv Fk (idLp μ_k) T -
        (1 / τ) * gateauxBregmanDiv Fk T_next T +
        ⟪gateauxGrad φ_hstar gk, gT - gk1⟫_ℝ := by
    have hmul := congrArg ((1 / τ) * ·) h3pt
    have hcancel : (1 / τ) * (τ * ⟪gk1, gateauxGrad φ_hstar gk⟫_ℝ) =
        ⟪gateauxGrad φ_hstar gk, gk1⟫_ℝ := by
      rw [← mul_assoc, one_div_mul_cancel hτ.ne', one_mul, real_inner_comm]
    have hcancel2 : (1 / τ) * (τ * ⟪gT, gateauxGrad φ_hstar gk⟫_ℝ) =
        ⟪gateauxGrad φ_hstar gk, gT⟫_ℝ := by
      rw [← mul_assoc, one_div_mul_cancel hτ.ne', one_mul, real_inner_comm]
    have hneg_inner : ⟪gateauxGrad φ_hstar gk, gk1 - gT⟫_ℝ =
        -⟪gateauxGrad φ_hstar gk, gT - gk1⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [mul_add, mul_add, mul_sub, hcancel, hcancel2, ← inner_sub_right, hneg_inner] at hmul
    linarith
  have hinner_comb : ⟪gateauxGrad φ_hstar gk, gk1 - gk⟫_ℝ +
      ⟪gateauxGrad φ_hstar gk, gT - gk1⟫_ℝ =
      ⟪gateauxGrad φ_hstar gk, gT - gk⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel']
  linarith [hb1, hb2, hsmooth, hL_le, hdiv_tau, hinner_comb]

/-- **Descent lemma for Wasserstein preconditioned gradient descent** (`prop:descent_pgd`,
`main.tex:322–328`, `appendix/proofs.tex:111–160`). -/
theorem prop_descent_pgd (F : WassersteinSpace 2 E → ℝ) {μ_k : WassersteinSpace 2 E}
    (φ_hstar : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → ℝ)
    (gF : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hgF : ∀ μ : WassersteinSpace 2 E,
      HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) μ (gF μ))
    {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    {T_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    (hstep_eq : T_next = idLp μ_k - τ • gateauxGrad φ_hstar (gF μ_k))
    (hconv : IsConvexAlongCurve F μ_k T_next (idLp μ_k))
    (hsmooth : gateauxBregmanDiv φ_hstar
        (compLp μ_k T_next (gF (pushforwardMeasure μ_k T_next))) (gF μ_k) ≤
      L * gateauxBregmanDiv (pullbackReal F μ_k) (idLp μ_k) T_next) :
    φ_hstar (compLp μ_k T_next (gF (pushforwardMeasure μ_k T_next))) ≤
      φ_hstar (gF μ_k) - (1 / τ) * gateauxBregmanDiv (pullbackReal F μ_k) T_next (idLp μ_k) ∧
    φ_hstar (compLp μ_k T_next (gF (pushforwardMeasure μ_k T_next))) ≤ φ_hstar (gF μ_k) := by
  have hL_le : L ≤ 1 / τ := (le_div_iff₀ hτ).2 (by linarith [(le_div_iff₀ hL).1 hτL])
  obtain ⟨hid_T, hT_id⟩ := gateauxBregmanDiv_nonneg_of_isConvexAlongCurve hgF hconv
  have hstep := pgd_three_point_step F φ_hstar gF hgF hτ hL_le hstep_eq
    hid_T hsmooth (idLp μ_k)
  have hid : compLp μ_k (idLp μ_k) (gF (pushforwardMeasure μ_k (idLp μ_k))) = gF μ_k := by
    rw [← gateauxGrad_pullbackReal (hgF (pushforwardMeasure μ_k (idLp μ_k))),
      gateauxGrad_pullbackReal_id (hgF μ_k)]
  rw [hid, gateauxBregmanDiv_self, gateauxBregmanDiv_self, mul_zero, add_zero, sub_zero] at hstep
  have hnonneg : 0 ≤ (1 / τ) * gateauxBregmanDiv (pullbackReal F μ_k) T_next (idLp μ_k) :=
    mul_nonneg (one_div_nonneg.2 hτ.le) hT_id
  exact ⟨hstep, by linarith⟩

/-- **Global convergence of Wasserstein preconditioned gradient descent** (`prop:bound_pgd`,
`main.tex:331–338`, `appendix/proofs.tex:163–199`). -/
theorem prop_bound_pgd (F : WassersteinSpace 2 E → ℝ) {μ : ℕ → WassersteinSpace 2 E}
    {μ_star : WassersteinSpace 2 E} (hmin_star : IsMinOn F Set.univ μ_star)
    (φ_hstar : ∀ η : WassersteinSpace 2 E, Lp E 2 ((η : ProbabilityMeasure E) : Measure E) → ℝ)
    (gF : ∀ η : WassersteinSpace 2 E, Lp E 2 ((η : ProbabilityMeasure E) : Measure E))
    (hgF : ∀ η : WassersteinSpace 2 E,
      HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) η (gF η))
    {T_step T_bar : ∀ k : ℕ, Lp E 2 ((μ k : ProbabilityMeasure E) : Measure E)}
    {L τ α hstar0 : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    (hα : 0 ≤ α) (hτα : τ * α < 1)
    (hcompat : ∀ k : ℕ, φ_hstar (μ (k + 1)) (gF (μ (k + 1))) =
      φ_hstar (μ k) (compLp (μ k) (T_step k) (gF (pushforwardMeasure (μ k) (T_step k)))))
    (hzero : ∀ k : ℕ, φ_hstar (μ k) 0 = hstar0)
    (hstep_eq : ∀ k : ℕ,
      T_step k = idLp (μ k) - τ • gateauxGrad (φ_hstar (μ k)) (gF (μ k)))
    (hμ_succ : ∀ k : ℕ, μ (k + 1) = pushforwardMeasure (μ k) (T_step k))
    (hconv_seg : ∀ k : ℕ, IsConvexAlongCurve F (μ k) (T_step k) (idLp (μ k)))
    (hsmooth : ∀ k : ℕ, gateauxBregmanDiv (φ_hstar (μ k))
        (compLp (μ k) (T_step k) (gF (pushforwardMeasure (μ k) (T_step k)))) (gF (μ k)) ≤
      L * gateauxBregmanDiv (pullbackReal F (μ k)) (idLp (μ k)) (T_step k))
    (hTbar_push : ∀ k : ℕ, pushforwardMeasure (μ k) (T_bar k) = μ_star)
    (hα_cond : ∀ k : ℕ, α * gateauxBregmanDiv (pullbackReal F (μ k)) (idLp (μ k)) (T_bar k) ≤
      gateauxBregmanDiv (φ_hstar (μ k))
        (compLp (μ k) (T_bar k) (gF (pushforwardMeasure (μ k) (T_bar k)))) (gF (μ k))) :
    (∀ k : ℕ, 1 ≤ k →
      φ_hstar (μ k) (gF (μ k)) - hstar0 ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * (F (μ 0) - F μ_star)) ∧
    (0 < α → ∀ k : ℕ, 1 ≤ k →
      φ_hstar (μ k) (gF (μ k)) - hstar0 ≤
        (α / ((1 - τ * α)⁻¹ ^ k - 1)) * (F (μ 0) - F μ_star) ∧
      (α / ((1 - τ * α)⁻¹ ^ k - 1)) * (F (μ 0) - F μ_star) ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * (F (μ 0) - F μ_star)) ∧
    (0 < α → (∀ (k : ℕ) (g : Lp E 2 ((μ k : ProbabilityMeasure E) : Measure E)),
        hstar0 ≤ φ_hstar (μ k) g) →
      ∀ k : ℕ, F (μ k) - F μ_star ≤ (1 - τ * α) ^ k * (F (μ 0) - F μ_star)) := by
  have hαβ : α < 1 / τ := by rw [lt_div_iff₀ hτ]; linarith
  have hL_le : L ≤ 1 / τ := (le_div_iff₀ hτ).2 (by linarith [(le_div_iff₀ hL).1 hτL])
  have hratio : (1 / τ) / (1 / τ - α) = (1 - τ * α)⁻¹ := by
    have h1 : 1 - τ * α ≠ 0 := by linarith
    field_simp [hτ.ne', h1]
  have hcoeff (k : ℕ) : (1 / τ - α) / (k : ℝ) = (1 - α * τ) / ((k : ℝ) * τ) := by
    field_simp [hτ.ne']
  have hg_star : gF μ_star = 0 :=
    tangentWassersteinGrad_eq_zero_of_isMinOn hmin_star (hgF μ_star)
  have hcomp_bar (k : ℕ) :
      compLp (μ k) (T_bar k) (gF (pushforwardMeasure (μ k) (T_bar k))) = 0 := by
    have h : ∀ (ρ : WassersteinSpace 2 E) (heq : ρ = pushforwardMeasure (μ k) (T_bar k)),
        gF ρ = 0 →
        compLp (μ k) (T_bar k) (gF (pushforwardMeasure (μ k) (T_bar k))) = 0 := by
      rintro _ rfl hg0
      rw [hg0]
      exact norm_eq_zero.1 ((norm_compLp (μ k) (T_bar k) 0).trans norm_zero)
    exact h μ_star (hTbar_push k).symm hg_star
  have hgrad_bar (k : ℕ) : gateauxGrad (pullbackReal F (μ k)) (T_bar k) = 0 := by
    rw [gateauxGrad_pullbackReal (hgF (pushforwardMeasure (μ k) (T_bar k))), hcomp_bar k]
  have hdiv_id_bar (k : ℕ) :
      gateauxBregmanDiv (pullbackReal F (μ k)) (idLp (μ k)) (T_bar k) = F (μ k) - F μ_star := by
    rw [gateauxBregmanDiv_def, pullbackReal_apply, pullbackReal_apply, pushforwardMeasure_idLp,
      hTbar_push k, hgrad_bar k, inner_zero_left, sub_zero]
  have hdiv_step_bar (k : ℕ) :
      gateauxBregmanDiv (pullbackReal F (μ k)) (T_step k) (T_bar k) =
        F (μ (k + 1)) - F μ_star := by
    rw [gateauxBregmanDiv_def, pullbackReal_apply, pullbackReal_apply, ← hμ_succ k,
      hTbar_push k, hgrad_bar k, inner_zero_left, sub_zero]
  have hW_nonneg (k : ℕ) : 0 ≤ F (μ k) - F μ_star := sub_nonneg.2 (hmin_star (mem_univ (μ k)))
  have hgrad_dec (k : ℕ) (hk : 1 ≤ k) :
      φ_hstar (μ k) (gF (μ k)) ≤ φ_hstar (μ (k - 1)) (gF (μ (k - 1))) := by
    cases k with
    | zero => omega
    | succ m =>
      have hd := (prop_descent_pgd F (φ_hstar (μ m)) gF hgF hL hτ hτL (hstep_eq m)
        (hconv_seg m) (hsmooth m)).2
      rw [Nat.succ_sub_one, hcompat m]
      exact hd
  have hlyap (k : ℕ) :
      φ_hstar (μ (k + 1)) (gF (μ (k + 1))) - hstar0 ≤
        (1 / τ - α) * (F (μ k) - F μ_star) - (1 / τ) * (F (μ (k + 1)) - F μ_star) := by
    have hid_step : 0 ≤ gateauxBregmanDiv (pullbackReal F (μ k)) (idLp (μ k)) (T_step k) :=
      (gateauxBregmanDiv_nonneg_of_isConvexAlongCurve hgF (hconv_seg k)).1
    have h3pt := pgd_three_point_step F (φ_hstar (μ k)) gF hgF hτ hL_le (hstep_eq k)
      hid_step (hsmooth k) (T_bar k)
    rw [← hcompat k, hcomp_bar k, hzero k, hdiv_id_bar k, hdiv_step_bar k] at h3pt
    have hα_k := hα_cond k
    rw [hcomp_bar k, hdiv_id_bar k] at hα_k
    linarith
  refine ⟨fun k hk ↦ ?_, fun hα_pos k hk ↦ ?_, fun _ hmin_g k ↦ ?_⟩
  · have h := ineq_lu_nonneg hα hαβ hgrad_dec hW_nonneg hlyap hk
    rwa [hcoeff k] at h
  · have h := ineq_lu_pos hα_pos hαβ hgrad_dec hW_nonneg hlyap hk
    rwa [hratio, hcoeff k] at h
  · induction k with
    | zero => simp
    | succ k ih =>
      have hk_step := hlyap k
      have hgk1 : 0 ≤ φ_hstar (μ (k + 1)) (gF (μ (k + 1))) - hstar0 :=
        sub_nonneg.2 (hmin_g (k + 1) (gF (μ (k + 1))))
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : (1 / τ) * (F (μ (k + 1)) - F μ_star) ≤
          (1 / τ - α) * (F (μ k) - F μ_star)) hτ.le
      have hlhs : τ * ((1 / τ) * (F (μ (k + 1)) - F μ_star)) = F (μ (k + 1)) - F μ_star := by
        field_simp [hτ.ne']
      have hrhs : τ * ((1 / τ - α) * (F (μ k) - F μ_star)) =
          (1 - τ * α) * (F (μ k) - F μ_star) := by field_simp [hτ.ne']
      rw [hlhs, hrhs] at hmul
      calc F (μ (k + 1)) - F μ_star
          ≤ (1 - τ * α) * (F (μ k) - F μ_star) := hmul
        _ ≤ (1 - τ * α) * ((1 - τ * α) ^ k * (F (μ 0) - F μ_star)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - τ * α) ^ (k + 1) * (F (μ 0) - F μ_star) := by ring

/-- **Sufficient Fenchel conditions for PGD convergence** (`prop:sufficient_conditions_pgd`,
`main.tex:348–359`, `appendix/proofs.tex:202–221`):
if `F̃_μ` is proper, supercoercive, strictly convex, and Gâteaux differentiable, then relative
`L`-smoothness (resp. `α`-convexity) of `φ_hstar` w.r.t. `fenchelConjReal F̃_μ` along
`segment ℝ (gF μ) (gF(T_# μ) ∘ T)` implies
`D_{φ_hstar}(gF(T_# μ) ∘ T, gF(μ)) ≤ L D_{F̃_μ}(id, T)` (resp. `≥ α D_{F̃_μ}(id, T)`). -/
theorem prop_sufficient_conditions_pgd (F : WassersteinSpace 2 E → ℝ) {μ : WassersteinSpace 2 E}
    (φ_hstar : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ)
    (hF_diff : ∀ R : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ (pullbackReal F μ) R)
    (hF_sc : StrictConvexOn ℝ Set.univ (pullbackReal F μ))
    (hF_coer : VariationalAnalysis.IsSupercoercive (fun R ↦ (pullbackReal F μ R : EReal)))
    (gF : ∀ ρ : WassersteinSpace 2 E, Lp E 2 ((ρ : ProbabilityMeasure E) : Measure E))
    (hgF : ∀ ρ : WassersteinSpace 2 E,
      HasTangentWassersteinGradAt (fun η ↦ (F η : EReal)) ρ (gF ρ))
    (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) {L α : ℝ} :
    (IsRelSmoothOn (segment ℝ (gF μ) (compLp μ T (gF (pushforwardMeasure μ T))))
        L (fenchelConjReal (pullbackReal F μ)) φ_hstar →
      gateauxBregmanDiv φ_hstar (compLp μ T (gF (pushforwardMeasure μ T))) (gF μ) ≤
        L * gateauxBregmanDiv (pullbackReal F μ) (idLp μ) T) ∧
    (IsRelConvexOn (segment ℝ (gF μ) (compLp μ T (gF (pushforwardMeasure μ T))))
        α (fenchelConjReal (pullbackReal F μ)) φ_hstar →
      α * gateauxBregmanDiv (pullbackReal F μ) (idLp μ) T ≤
        gateauxBregmanDiv φ_hstar (compLp μ T (gF (pushforwardMeasure μ T))) (gF μ)) := by
  have hlink : gateauxBregmanDiv (fenchelConjReal (pullbackReal F μ))
      (compLp μ T (gF (pushforwardMeasure μ T))) (gF μ) =
      gateauxBregmanDiv (pullbackReal F μ) (idLp μ) T := by
    have h1 : gateauxGrad (pullbackReal F μ) T = compLp μ T (gF (pushforwardMeasure μ T)) :=
      gateauxGrad_pullbackReal (hgF (pushforwardMeasure μ T))
    have h2 : gateauxGrad (pullbackReal F μ) (idLp μ) = gF μ :=
      gateauxGrad_pullbackReal_id (hgF μ)
    rw [← h1, ← h2]
    exact gateauxBregmanDiv_fenchelConjReal_gateauxGrad hF_sc hF_coer hF_diff T (idLp μ)
  refine ⟨fun hs ↦ ?_, fun hc ↦ ?_⟩
  · have h := hs _ (right_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _)
    rwa [hlink] at h
  · have h := hc _ (right_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _)
    rwa [hlink] at h

end PreconditionedGradientConvergence

end Papers.arxiv_2406_08938
