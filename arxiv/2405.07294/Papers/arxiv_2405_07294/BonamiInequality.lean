module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07294.LinearProcess
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration

/-!
# Bonami's $L^4$--$L^2$ Inequality, Paley--Zygmund Bound, and $L^4$ Fatou Convergence

This module proves finite-degree Rademacher polynomial $L^4$--$L^2$ hypercontractivity
(`bonami_rademacherPoly_L4_le`, `bonami_linear_sum_L4_le`), the Paley--Zygmund lower tail
inequality (`paley_zygmund_sq`), and $L^2$-to-$L^4$ Fatou and difference-of-squares bounds
(`fatou_pow_four_le`, `l2_integral_sq_tendsto`, `integral_sq_sub_sq_sq_le`) supporting the
long-memory counterexamples in Weilin Chen and Clifford Lam, *Factor Strength Estimation in Vector
and Matrix Time Series Factor Models* (`arXiv:2405.07294v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».sq_integral_mul_le_integral_sq_mul_integral_sq`: $L^2(\mu)$
  Cauchy--Schwarz inequality.
* `Papers.«arxiv-2405.07294».rademacherPoly`, `Papers.«arxiv-2405.07294».rademacherPoly_memLp`,
  `Papers.«arxiv-2405.07294».bonami_rademacherPoly_L4_le`,
  `Papers.«arxiv-2405.07294».bonami_linear_sum_L4_le`: Bonami's $L^4$--$L^2$ hypercontractivity
  for Rademacher chaos polynomials and linear sums.
* `Papers.«arxiv-2405.07294».paley_zygmund_sq`: Paley--Zygmund lower tail bound under a fourth
  moment bound $\mathbb{E}[X^4] \le K (\mathbb{E}[X^2])^2$.
* `Papers.«arxiv-2405.07294».fatou_pow_four_le`,
  `Papers.«arxiv-2405.07294».l2_integral_sq_tendsto`,
  `Papers.«arxiv-2405.07294».integral_sq_sub_sq_sq_le`: Fatou $L^4$ limit bound, $L^2$ norm
  convergence, and difference-of-squares $L^2$ bound.

## Source correspondence

* Background hypercontractivity and lower-tail tools supporting the Erratum 2 counterexamples
  against `main.tex` lines 1138--1166.
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2405_07294

/-! ### Section 1: $L^2$ Cauchy--Schwarz and Bonami Hypercontractivity -/

/-- $L^2(\mu)$ Cauchy--Schwarz inequality $(\int f g)^2 \le (\int f^2)(\int g^2)$. -/
theorem sq_integral_mul_le_integral_sq_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, (f ω) ^ 2 ∂μ) * (∫ ω, (g ω) ^ 2 ∂μ) := by
  have h_in (u v : Ω → ℝ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      ⟪hu.toLp u, hv.toLp v⟫_ℝ = ∫ ω, u ω * v ω ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ω h1 h2; simp [h1, h2, mul_comm]
  have hcs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)) 2
  rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    h_in f g hf hg, h_in f f hf hf, h_in g g hg hg] at hcs
  simpa only [sq] using hcs

/-- Finite-degree Rademacher polynomial $\sum_{A \subseteq s, |A| \le d} c_A \prod_{u \in A} z_u$.
-/
def rademacherPoly {Ω : Type*} (s : Finset ℤ) (d : ℕ) (c : Finset ℤ → ℝ)
    (z : ℤ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ A ∈ s.powerset.filter (·.card ≤ d), c A * ∏ u ∈ A, z u ω

/-- Definitional unfolding of `rademacherPoly`. -/
theorem rademacherPoly_def {Ω : Type*} (s : Finset ℤ) (d : ℕ) (c : Finset ℤ → ℝ)
    (z : ℤ → Ω → ℝ) (ω : Ω) :
    rademacherPoly s d c z ω =
      ∑ A ∈ s.powerset.filter (·.card ≤ d), c A * ∏ u ∈ A, z u ω := by rfl

private theorem rademacherPoly_zero {Ω : Type*} (s : Finset ℤ) (c : Finset ℤ → ℝ)
    (z : ℤ → Ω → ℝ) (ω : Ω) : rademacherPoly s 0 c z ω = c ∅ := by
  rw [rademacherPoly_def, Finset.sum_eq_single ∅]
  · simp
  · intro A hA hAne
    simp only [Finset.mem_filter, Finset.mem_powerset, Nat.le_zero, Finset.card_eq_zero] at hA
    exact absurd hA.2 hAne
  · simp

private theorem rademacherPoly_insert_succ {Ω : Type*} {a : ℤ} {s : Finset ℤ} (ha : a ∉ s)
    (d : ℕ) (c : Finset ℤ → ℝ) (z : ℤ → Ω → ℝ) (ω : Ω) :
    rademacherPoly (insert a s) (d + 1) c z ω =
      rademacherPoly s (d + 1) c z ω +
        z a ω * rademacherPoly s d (fun B ↦ c (insert a B)) z ω := by
  let P := (insert a s).powerset.filter (·.card ≤ d + 1)
  rw [rademacherPoly_def, ← Finset.sum_filter_add_sum_filter_not P (fun A ↦ a ∉ A)]
  have h0 : P.filter (fun A ↦ a ∉ A) = s.powerset.filter (·.card ≤ d + 1) := by
    ext A; simp only [P, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨⟨hsub, hc⟩, hna⟩ ↦ ⟨fun x hx ↦
        (Finset.mem_insert.mp (hsub hx)).resolve_left (fun hxa ↦ hna (hxa ▸ hx)), hc⟩,
      fun ⟨hsub, hc⟩ ↦ ⟨⟨hsub.trans (Finset.subset_insert a s), hc⟩, fun haA ↦ ha (hsub haA)⟩⟩
  have h1 : P.filter (fun A ↦ ¬ a ∉ A) = (s.powerset.filter (·.card ≤ d)).image (insert a) := by
    ext A; simp only [P, Finset.mem_filter, Finset.mem_powerset, not_not, Finset.mem_image]
    refine ⟨fun ⟨⟨hsub, hc⟩, haA⟩ ↦ ⟨A.erase a, ⟨fun x hx ↦
        (Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hx))).resolve_left
          (Finset.ne_of_mem_erase hx), by have := Finset.card_erase_add_one haA; omega⟩,
        Finset.insert_erase haA⟩, fun ⟨B, ⟨hsub, hc⟩, hBA⟩ ↦ ?_⟩
    subst hBA; have haB : a ∉ B := fun h ↦ ha (hsub h)
    exact ⟨⟨Finset.insert_subset_insert a hsub,
        by rw [Finset.card_insert_of_notMem haB]; omega⟩, Finset.mem_insert_self a B⟩
  have hsum :
      ∑ x ∈ s.powerset.filter (·.card ≤ d), c (insert a x) * ∏ u ∈ insert a x, z u ω =
      z a ω * rademacherPoly s d (fun B ↦ c (insert a B)) z ω := by
    rw [rademacherPoly_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.prod_insert (fun h ↦ ha ((Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1) h))]
    ring
  rw [h0, h1, Finset.sum_image, ← rademacherPoly_def, hsum]
  intro B₁ hB₁ B₂ hB₂ heq
  have ha1 : a ∉ B₁ := fun h ↦ ha ((Finset.mem_powerset.mp (Finset.mem_filter.mp hB₁).1) h)
  have ha2 : a ∉ B₂ := fun h ↦ ha ((Finset.mem_powerset.mp (Finset.mem_filter.mp hB₂).1) h)
  rw [← Finset.erase_insert ha1, heq, Finset.erase_insert ha2]

/-- Measurability of a Rademacher polynomial from measurability of its coordinates. -/
theorem rademacherPoly_measurable {Ω : Type*} [MeasurableSpace Ω]
    {z : ℤ → Ω → ℝ} (hz : ∀ u, Measurable (z u)) (s : Finset ℤ) (d : ℕ) (c : Finset ℤ → ℝ) :
    Measurable (rademacherPoly s d c z) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (Finset.measurable_prod _ fun u _ ↦ hz u)

/-- Uniform pointwise bound on `|rademacherPoly s d c z ω|` when $z_u^2 = 1$. -/
theorem rademacherPoly_abs_le {Ω : Type*} {z : ℤ → Ω → ℝ}
    (hz_sq : ∀ u ω, (z u ω) ^ 2 = 1) (s : Finset ℤ) (d : ℕ) (c : Finset ℤ → ℝ) (ω : Ω) :
    |rademacherPoly s d c z ω| ≤ ∑ A ∈ s.powerset.filter (·.card ≤ d), |c A| := by
  rw [rademacherPoly_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
  rw [abs_mul, Finset.abs_prod,
    Finset.prod_eq_one fun u _ ↦ by nlinarith [hz_sq u ω, abs_nonneg (z u ω), sq_abs (z u ω)],
    mul_one]

/-- Every finite Rademacher polynomial lies in $L^p(\mu)$ for all $p \in [1, \infty]$. -/
theorem rademacherPoly_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {z : ℤ → Ω → ℝ} (hz_meas : ∀ u, Measurable (z u))
    (hz_sq : ∀ u ω, (z u ω) ^ 2 = 1) (s : Finset ℤ) (d : ℕ) (c : Finset ℤ → ℝ) (p : ℝ≥0∞) :
    MemLp (rademacherPoly s d c z) p μ :=
  MemLp.of_bound (rademacherPoly_measurable hz_meas s d c).aestronglyMeasurable
    (∑ A ∈ s.powerset.filter (·.card ≤ d), |c A|)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact rademacherPoly_abs_le hz_sq s d c ω)

private theorem indepFun_rademacherPoly_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : ℤ → Ω → ℝ} (hz_ind : ProbabilityTheory.iIndepFun z μ) (hz_meas : ∀ u, Measurable (z u))
    {a : ℤ} {s : Finset ℤ} (ha : a ∉ s) (d₁ d₂ : ℕ) (c₁ c₂ : Finset ℤ → ℝ) :
    ProbabilityTheory.IndepFun (z a)
      (fun ω ↦ (rademacherPoly s d₁ c₁ z ω, rademacherPoly s d₂ c₂ z ω)) μ := by
  have hfin := hz_ind.indepFun_finset {a} s (Finset.disjoint_singleton_left.mpr ha) hz_meas
  let evalP (d : ℕ) (c : Finset ℤ → ℝ) (g : ↥s → ℝ) : ℝ :=
    ∑ A ∈ s.powerset.filter (·.card ≤ d), c A * ∏ u ∈ A, if hu : u ∈ s then g ⟨u, hu⟩ else 0
  have hm (d : ℕ) (c : Finset ℤ → ℝ) : Measurable (evalP d c) :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (Finset.measurable_prod _ fun u _ ↦ by
      by_cases hu : u ∈ s <;> simp [hu, measurable_pi_apply, measurable_const])
  have heq (d : ℕ) (c : Finset ℤ → ℝ) (ω : Ω) :
      evalP d c (fun i : ↥s ↦ z i.1 ω) = rademacherPoly s d c z ω := by
    rw [rademacherPoly_def]
    refine Finset.sum_congr rfl fun A hA ↦ congrArg (c A * ·) (Finset.prod_congr rfl fun u hu ↦ ?_)
    exact dite_eq_left (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hu)
  have hL : z a = (fun g : ↥({a} : Finset ℤ) → ℝ ↦ g ⟨a, Finset.mem_singleton_self a⟩) ∘
      fun ω i ↦ z i.1 ω := rfl
  have hR : (fun ω ↦ (rademacherPoly s d₁ c₁ z ω, rademacherPoly s d₂ c₂ z ω)) =
      (fun g ↦ (evalP d₁ c₁ g, evalP d₂ c₂ g)) ∘ fun ω (i : ↥s) ↦ z i.1 ω := by
    ext ω <;> simp only [Function.comp_apply, heq]
  rw [hL, hR]; exact hfin.comp (measurable_pi_apply _) ((hm d₁ c₁).prodMk (hm d₂ c₂))

/-- **Bonami's $L^4$--$L^2$ hypercontractive inequality** for finite-degree Rademacher
polynomials: $\|P\|_{L^4}^4 \le 9^d \|P\|_{L^2}^4$. -/
theorem bonami_rademacherPoly_L4_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {z : ℤ → Ω → ℝ} (hz_ind : ProbabilityTheory.iIndepFun z μ)
    (hz_meas : ∀ u, Measurable (z u)) (hz_sq : ∀ u ω, (z u ω) ^ 2 = 1)
    (hz_mean : ∀ u, ∫ ω, z u ω ∂μ = 0) (s : Finset ℤ) :
    ∀ (d : ℕ) (c : Finset ℤ → ℝ),
      ∫ ω, (rademacherPoly s d c z ω) ^ 4 ∂μ ≤
        (9 : ℝ) ^ d * (∫ ω, (rademacherPoly s d c z ω) ^ 2 ∂μ) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d c
    have heq (ω : Ω) : rademacherPoly ∅ d c z ω = c ∅ := by
      rw [rademacherPoly_def, Finset.powerset_empty, Finset.filter_singleton]; simp
    simp_rw [heq, integral_const, smul_eq_mul, probReal_univ, one_mul,
      show (c ∅) ^ 4 = ((c ∅) ^ 2) ^ 2 by ring]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
  | @insert a s ha ih =>
    intro d c; cases d with
    | zero =>
      simp_rw [rademacherPoly_zero, integral_const, smul_eq_mul, probReal_univ, one_mul]
      norm_num; ring_nf; exact le_rfl
    | succ d =>
      let f₀ : Ω → ℝ := rademacherPoly s (d + 1) c z
      let f₁ : Ω → ℝ := rademacherPoly s d (fun B ↦ c (insert a B)) z
      let B₀ : ℝ := ∑ A ∈ s.powerset.filter (·.card ≤ d + 1), |c A|
      let B₁ : ℝ := ∑ A ∈ s.powerset.filter (·.card ≤ d), |c (insert a A)|
      have hf₀b (ω : Ω) : |f₀ ω| ≤ B₀ := rademacherPoly_abs_le hz_sq s (d + 1) c ω
      have hf₁b (ω : Ω) : |f₁ ω| ≤ B₁ := rademacherPoly_abs_le hz_sq s d _ ω
      have hf₀_L2 : MemLp f₀ 2 μ := rademacherPoly_memLp hz_meas hz_sq s (d + 1) c 2
      have hf₁_L2 : MemLp f₁ 2 μ := rademacherPoly_memLp hz_meas hz_sq s d _ 2
      have hf₀2_L2 : MemLp (fun ω ↦ (f₀ ω) ^ 2) 2 μ :=
        memLp_sq_two_of_memLp_four (rademacherPoly_memLp hz_meas hz_sq s (d + 1) c 4)
      have hf₁2_L2 : MemLp (fun ω ↦ (f₁ ω) ^ 2) 2 μ :=
        memLp_sq_two_of_memLp_four (rademacherPoly_memLp hz_meas hz_sq s d _ 4)
      have hz_int : Integrable (z a) μ := (MemLp.of_bound (hz_meas a).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; nlinarith [hz_sq a ω, sq_abs (z a ω), abs_nonneg (z a ω)]) :
          MemLp (z a) 2 μ).integrable one_le_two
      have h_ind := indepFun_rademacherPoly_pair hz_ind hz_meas ha (d + 1) d c
        (fun B ↦ c (insert a B))
      have hzero (g : ℝ × ℝ → ℝ) (hg_meas : Measurable g) (C : ℝ)
          (hC : ∀ ω, |g (f₀ ω, f₁ ω)| ≤ C) :
          Integrable (fun ω ↦ z a ω * g (f₀ ω, f₁ ω)) μ ∧
            ∫ ω, z a ω * g (f₀ ω, f₁ ω) ∂μ = 0 := by
        have hg_int : Integrable (fun ω ↦ g (f₀ ω, f₁ ω)) μ := (MemLp.of_bound
          (hg_meas.comp ((rademacherPoly_measurable hz_meas s (d + 1) c).prodMk
            (rademacherPoly_measurable hz_meas s d _))).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω) :
            MemLp _ 2 μ).integrable one_le_two
        have hind_g := h_ind.comp measurable_id hg_meas
        refine ⟨hind_g.integrable_mul hz_int hg_int, ?_⟩
        have hm := hind_g.integral_fun_mul_eq_mul_integral hz_int.1 hg_int.1
        change ∫ ω, z a ω * g (f₀ ω, f₁ ω) ∂μ = (∫ ω, z a ω ∂μ) * ∫ ω, g (f₀ ω, f₁ ω) ∂μ at hm
        rw [hm, hz_mean a, zero_mul]
      have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hB₁ : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h2 := hzero (fun p ↦ 2 * p.1 * p.2)
        ((measurable_const.mul measurable_fst).mul measurable_snd) (2 * B₀ * B₁) fun ω ↦ by
          dsimp; rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hf₀b ω) zero_le_two) (hf₁b ω)
            (abs_nonneg _) (by positivity)
      have h4 := hzero (fun p ↦ 4 * p.1 ^ 3 * p.2 + 4 * p.1 * p.2 ^ 3)
        (((measurable_const.mul (measurable_fst.pow_const 3)).mul measurable_snd).add
          ((measurable_const.mul measurable_fst).mul (measurable_snd.pow_const 3)))
        (4 * B₀ ^ 3 * B₁ + 4 * B₀ * B₁ ^ 3) fun ω ↦ by
          dsimp; refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
            · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow]
              gcongr; exact hf₀b ω; exact hf₁b ω
      have hexp2 (ω : Ω) : (rademacherPoly (insert a s) (d + 1) c z ω) ^ 2 =
          ((f₀ ω) ^ 2 + (f₁ ω) ^ 2) + z a ω * (2 * f₀ ω * f₁ ω) := by
        rw [rademacherPoly_insert_succ ha d c z ω]
        have := hz_sq a ω; linear_combination (f₁ ω) ^ 2 * this
      have hexp4 (ω : Ω) : (rademacherPoly (insert a s) (d + 1) c z ω) ^ 4 =
          (((f₀ ω) ^ 4 + 6 * ((f₀ ω) ^ 2 * (f₁ ω) ^ 2)) + (f₁ ω) ^ 4) +
            z a ω * (4 * (f₀ ω) ^ 3 * f₁ ω + 4 * f₀ ω * (f₁ ω) ^ 3) := by
        rw [rademacherPoly_insert_succ ha d c z ω]
        have hz2 := hz_sq a ω
        have hz4 : (z a ω) ^ 4 = 1 := by
          rw [show (z a ω) ^ 4 = ((z a ω) ^ 2) ^ 2 by ring, hz2]; norm_num
        have hz3 : (z a ω) ^ 3 = z a ω := by
          rw [show (z a ω) ^ 3 = (z a ω) ^ 2 * z a ω by ring, hz2]; ring
        linear_combination (6 * (f₀ ω) ^ 2 * (f₁ ω) ^ 2) * hz2 + (f₁ ω) ^ 4 * hz4 +
          (4 * f₀ ω * (f₁ ω) ^ 3) * hz3
      have hL2_eq : ∫ ω, (rademacherPoly (insert a s) (d + 1) c z ω) ^ 2 ∂μ =
          (∫ ω, (f₀ ω) ^ 2 ∂μ) + ∫ ω, (f₁ ω) ^ 2 ∂μ := by
        simp_rw [hexp2]
        rw [integral_add (hf₀_L2.integrable_sq.fun_add hf₁_L2.integrable_sq) h2.1,
          integral_add hf₀_L2.integrable_sq hf₁_L2.integrable_sq, h2.2, add_zero]
      have hf₀4_int : Integrable (fun ω ↦ (f₀ ω) ^ 4) μ :=
        hf₀2_L2.integrable_sq.congr (Filter.Eventually.of_forall fun ω ↦ by ring)
      have hf₁4_int : Integrable (fun ω ↦ (f₁ ω) ^ 4) μ :=
        hf₁2_L2.integrable_sq.congr (Filter.Eventually.of_forall fun ω ↦ by ring)
      have hf01_int := integrable_mul_of_memLp_two hf₀2_L2 hf₁2_L2
      have hL4_eq : ∫ ω, (rademacherPoly (insert a s) (d + 1) c z ω) ^ 4 ∂μ =
          (∫ ω, (f₀ ω) ^ 4 ∂μ) + 6 * (∫ ω, (f₀ ω) ^ 2 * (f₁ ω) ^ 2 ∂μ) +
            ∫ ω, (f₁ ω) ^ 4 ∂μ := by
        simp_rw [hexp4]
        rw [integral_add ((hf₀4_int.fun_add (hf01_int.const_mul 6)).fun_add hf₁4_int) h4.1,
          integral_add (hf₀4_int.fun_add (hf01_int.const_mul 6)) hf₁4_int,
          integral_add hf₀4_int (hf01_int.const_mul 6), integral_const_mul, h4.2, add_zero]
      have hCS : ∫ ω, (f₀ ω) ^ 2 * (f₁ ω) ^ 2 ∂μ ≤
          Real.sqrt (∫ ω, (f₀ ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (f₁ ω) ^ 4 ∂μ) := by
        rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ by positivity)]
        exact Real.le_sqrt_of_sq_le <| by
          simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using
            sq_integral_mul_le_integral_sq_mul_integral_sq hf₀2_L2 hf₁2_L2
      have hsqrt (k : ℕ) (g : Finset ℤ → ℝ)
          (hih : ∫ ω, (rademacherPoly s k g z ω) ^ 4 ∂μ ≤
            (9 : ℝ) ^ k * (∫ ω, (rademacherPoly s k g z ω) ^ 2 ∂μ) ^ 2) :
          Real.sqrt (∫ ω, (rademacherPoly s k g z ω) ^ 4 ∂μ) ≤
            (3 : ℝ) ^ k * ∫ ω, (rademacherPoly s k g z ω) ^ 2 ∂μ := by
        refine Real.sqrt_le_iff.mpr
          ⟨mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _), ?_⟩
        rwa [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, show ((3 : ℝ) ^ 2) = 9 by norm_num]
      have hsqrt₀ := hsqrt (d + 1) c (ih (d + 1) c)
      have hsqrt₁ := hsqrt d (fun B ↦ c (insert a B)) (ih d _)
      have hf₁4_nn : 0 ≤ ∫ ω, (f₁ ω) ^ 4 ∂μ := integral_nonneg fun _ ↦ by positivity
      have h_lin : Real.sqrt (∫ ω, (f₀ ω) ^ 4 ∂μ) + 3 * Real.sqrt (∫ ω, (f₁ ω) ^ 4 ∂μ) ≤
          (3 : ℝ) ^ (d + 1) * ((∫ ω, (f₀ ω) ^ 2 ∂μ) + ∫ ω, (f₁ ω) ^ 2 ∂μ) := by
        rw [pow_succ'] at hsqrt₀ ⊢; linarith
      calc ∫ ω, (rademacherPoly (insert a s) (d + 1) c z ω) ^ 4 ∂μ
          ≤ (Real.sqrt (∫ ω, (f₀ ω) ^ 4 ∂μ) + 3 * Real.sqrt (∫ ω, (f₁ ω) ^ 4 ∂μ)) ^ 2 := by
            rw [hL4_eq, add_sq, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity), mul_pow,
              Real.sq_sqrt hf₁4_nn]; linarith
        _ ≤ ((3 : ℝ) ^ (d + 1) * ((∫ ω, (f₀ ω) ^ 2 ∂μ) + ∫ ω, (f₁ ω) ^ 2 ∂μ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h_lin 2
        _ = (9 : ℝ) ^ (d + 1) *
              (∫ ω, (rademacherPoly (insert a s) (d + 1) c z ω) ^ 2 ∂μ) ^ 2 := by
            rw [hL2_eq, mul_pow, ← pow_mul, mul_comm (d + 1) 2, pow_mul,
              show ((3 : ℝ) ^ 2) = 9 by norm_num]

/-- Degree-$1$ Bonami $L^4$--$L^2$ hypercontractive inequality for linear Rademacher sums. -/
theorem bonami_linear_sum_L4_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {z : ℤ → Ω → ℝ} (hz_ind : ProbabilityTheory.iIndepFun z μ)
    (hz_meas : ∀ u, Measurable (z u)) (hz_sq : ∀ u ω, (z u ω) ^ 2 = 1)
    (hz_mean : ∀ u, ∫ ω, z u ω ∂μ = 0) (s : Finset ℤ) (c : ℤ → ℝ) :
    ∫ ω, (∑ u ∈ s, c u * z u ω) ^ 4 ∂μ ≤ 9 * (∑ u ∈ s, (c u) ^ 2) ^ 2 := by
  let c₁ : Finset ℤ → ℝ := fun A ↦ if A.card = 1 then ∑ u ∈ A, c u else 0
  have hsub : s.powerset.filter (·.card ≤ 1) = insert ∅ (s.image fun u ↦ ({u} : Finset ℤ)) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image]
    refine ⟨fun ⟨hAs, hcard⟩ ↦ ?_, ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
      · exact Or.inl (Finset.card_eq_zero.mp hc0)
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
        exact Or.inr ⟨u, hAs (hu ▸ Finset.mem_singleton_self u), hu.symm⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨Finset.empty_subset _, by simp⟩
      · exact ⟨Finset.singleton_subset_iff.mpr hu, by simp⟩
  have hpoly (ω : Ω) : rademacherPoly s 1 c₁ z ω = ∑ u ∈ s, c u * z u ω := by
    rw [rademacherPoly_def, hsub, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ heq ↦ Finset.singleton_injective heq),
      show c₁ ∅ = 0 by simp [c₁], zero_mul, zero_add]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [c₁]
  have hbon := bonami_rademacherPoly_L4_le hz_ind hz_meas hz_sq hz_mean s 1 c₁
  simp_rw [hpoly, pow_one] at hbon
  have hL2 : ∫ ω, (∑ u ∈ s, c u * z u ω) ^ 2 ∂μ = ∑ u ∈ s, (c u) ^ 2 := by
    simp_rw [sq]
    exact integral_sum_mul_sum_eq s c c hz_ind (fun u _ ↦ MemLp.of_bound
      (hz_meas u).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; nlinarith [hz_sq u ω, abs_nonneg (z u ω), sq_abs (z u ω)]))
      (fun u _ ↦ hz_mean u) (fun u _ ↦ by simp_rw [hz_sq u]; simp)
  rwa [hL2] at hbon

/-! ### Section 2: Paley--Zygmund Lower Tail and $L^4$ Fatou Bounds -/

/-- **Paley--Zygmund lower tail bound** for random variables satisfying a fourth-moment bound
$\mathbb{E}[X^4] \le K (\mathbb{E}[X^2])^2$. -/
theorem paley_zygmund_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) {K : ℝ} (hK : 0 < K)
    (hv : 0 < ∫ ω, X ω ^ 2 ∂μ)
    (hbon : ∫ ω, X ω ^ 4 ∂μ ≤ K * (∫ ω, X ω ^ 2 ∂μ) ^ 2) :
    (9 / 16 : ℝ) / K ≤
      μ.real {ω | (1 / 2 : ℝ) * Real.sqrt (∫ ω', X ω' ^ 2 ∂μ) < |X ω|} := by
  let v : ℝ := ∫ ω, X ω ^ 2 ∂μ
  let X' : Ω → ℝ := hX.aestronglyMeasurable.mk X
  have hXX' : X =ᵐ[μ] X' := hX.aestronglyMeasurable.ae_eq_mk
  have hX'_meas : Measurable X' := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX'_L4 : MemLp X' 4 μ := hX.ae_eq hXX'
  have hv_eq : ∫ ω, (X' ω) ^ 2 ∂μ = v :=
    (integral_congr_ae (hXX'.mono fun ω hω ↦ by simp [hω])).symm
  have h4_eq : ∫ ω, ((X' ω) ^ 2) ^ 2 ∂μ = ∫ ω, X ω ^ 4 ∂μ :=
    (integral_congr_ae (hXX'.mono fun ω hω ↦ by rw [hω]; ring)).symm
  let E : Set Ω := {ω | (1 / 2 : ℝ) * Real.sqrt v < |X' ω|}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hX'_meas)
  have hE_eq : μ.real {ω | (1 / 2 : ℝ) * Real.sqrt v < |X ω|} = μ.real E := by
    rw [measureReal_def, measureReal_def, measure_congr]
    filter_upwards [hXX'] with ω hω; simp [E, hω]
  have h_pt (ω : Ω) : (X' ω) ^ 2 ≤ (1 / 4 : ℝ) * v + E.indicator (fun ω ↦ (X' ω) ^ 2) ω := by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]; linarith [hv]
    · rw [Set.indicator_of_notMem hω, add_zero]
      simp only [E, Set.mem_ofPred_eq, not_lt] at hω
      have hsq := pow_le_pow_left₀ (abs_nonneg (X' ω)) hω 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hv.le] at hsq; linarith
  have h_ind_int : Integrable (E.indicator (fun ω ↦ (X' ω) ^ 2)) μ :=
    (hX'_L4.mono_exponent (by norm_num)).integrable_sq.indicator hE_meas
  have h_int_le : v ≤ (1 / 4 : ℝ) * v + ∫ ω, E.indicator (fun ω ↦ (X' ω) ^ 2) ω ∂μ := by
    calc v = ∫ ω, (X' ω) ^ 2 ∂μ := hv_eq.symm
      _ ≤ ∫ ω, ((1 / 4 : ℝ) * v + E.indicator (fun ω ↦ (X' ω) ^ 2) ω) ∂μ :=
          integral_mono (hX'_L4.mono_exponent (by norm_num)).integrable_sq
            ((integrable_const _).add h_ind_int) h_pt
      _ = (1 / 4 : ℝ) * v + ∫ ω, E.indicator (fun ω ↦ (X' ω) ^ 2) ω ∂μ := by
          rw [integral_add (integrable_const _) h_ind_int, integral_const, smul_eq_mul,
            probReal_univ, one_mul]
  have h_cs := sq_integral_mul_le_integral_sq_mul_integral_sq
    (MemLp.of_bound ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator hE_meas) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; by_cases hω : ω ∈ E <;> simp [hω]) :
      MemLp (E.indicator fun _ ↦ (1 : ℝ)) 2 μ)
    (memLp_sq_two_of_memLp_four hX'_L4)
  simp_rw [show ∀ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * (X' ω) ^ 2 =
      E.indicator (fun ω ↦ (X' ω) ^ 2) ω by intro ω; by_cases hω : ω ∈ E <;> simp [hω],
    show (fun ω ↦ (E.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
      E.indicator (fun _ ↦ (1 : ℝ)) by ext ω; by_cases hω : ω ∈ E <;> simp [hω],
    integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one, h4_eq] at h_cs
  rw [← integral_indicator hE_meas] at h_cs
  have h_chain : ((3 / 4 : ℝ) * v) ^ 2 ≤ μ.real E * (K * v ^ 2) :=
    (pow_le_pow_left₀ (by linarith) (by linarith : (3 / 4 : ℝ) * v ≤ _) 2).trans
      (h_cs.trans (mul_le_mul_of_nonneg_left hbon measureReal_nonneg))
  rw [hE_eq, div_le_iff₀ hK]
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv
  nlinarith

/-- Fatou $L^4$ regularity and fourth-moment limit bound from $L^2(\mu)$ convergence and
fourth-moment upper bounds on approximating sequences. -/
theorem fatou_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {X_seq : ℕ → Ω → ℝ} {B_seq : ℕ → ℝ} {B : ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hXs_meas : ∀ N, AEStronglyMeasurable (X_seq N) μ)
    (hXs_int4 : ∀ N, Integrable (fun ω ↦ (X_seq N ω) ^ 4) μ)
    (h_diff_int : ∀ N, Integrable (fun ω ↦ (X ω - X_seq N ω) ^ 2) μ)
    (hL2 : Filter.Tendsto (fun N ↦ ∫ ω, (X ω - X_seq N ω) ^ 2 ∂μ) Filter.atTop (nhds 0))
    (hB_le : ∀ N, ∫ ω, (X_seq N ω) ^ 4 ∂μ ≤ B_seq N)
    (hB_lim : Filter.Tendsto B_seq Filter.atTop (nhds B)) (hB_nn : 0 ≤ B) :
    MemLp X 4 μ ∧ ∫ ω, (X ω) ^ 4 ∂μ ≤ B := by
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_zero_of_nonneg_integral_tendsto_zero
    (fun _ _ ↦ sq_nonneg _) h_diff_int hL2).exists_seq_tendsto_ae
  have hae_lim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun k ↦ (X_seq (φ k) ω) ^ 4)
      Filter.atTop (nhds ((X ω) ^ 4)) := by
    filter_upwards [hφ_ae] with ω hω
    have hsub0 : Filter.Tendsto (fun k ↦ X ω - X_seq (φ k) ω) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hω ⊢
      intro ε hε; obtain ⟨K, hK⟩ := hω (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨K, fun k hk ↦ ?_⟩
      have h1 : (X ω - X_seq (φ k) ω) ^ 2 < ε ^ 2 := by
        simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg (X ω - X_seq (φ k) ω))] using hK k hk
      rw [Real.dist_eq, sub_zero]
      nlinarith [sq_abs (X ω - X_seq (φ k) ω), abs_nonneg (X ω - X_seq (φ k) ω)]
    exact (by simpa using (tendsto_const_nhds (x := X ω)).sub hsub0 :
      Filter.Tendsto (fun k ↦ X_seq (φ k) ω) Filter.atTop (nhds (X ω))).pow 4
  have h_fatou : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ 4) ∂μ ≤ ENNReal.ofReal B := by
    rw [lintegral_congr_ae (hae_lim.mono fun ω hω ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm)]
    refine (lintegral_liminf_le' fun k ↦
      ((hXs_meas (φ k)).pow 4).aemeasurable.ennreal_ofReal).trans ?_
    have h_step (k : ℕ) :
        ∫⁻ ω, ENNReal.ofReal ((X_seq (φ k) ω) ^ 4) ∂μ ≤ ENNReal.ofReal (B_seq (φ k)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hXs_int4 (φ k))
        (Filter.Eventually.of_forall fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal (hB_le (φ k))
    exact (Filter.liminf_le_liminf (Filter.Eventually.of_forall h_step)).trans_eq
      ((ENNReal.continuous_ofReal.tendsto B).comp (hB_lim.comp hφ_mono.tendsto_atTop)).liminf_eq
  have h_mem4 : MemLp X 4 μ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hX_meas).mpr <| by
      simp only [Real.eNorm_eq_ofReal_abs, show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), (by decide : Even 4).pow_abs]
      exact lt_of_le_of_lt h_fatou ENNReal.ofReal_lt_top
  have h4_int : Integrable (fun ω ↦ (X ω) ^ 4) μ :=
    ⟨hX_meas.pow 4, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
      by positivity)).mpr (lt_of_le_of_lt h_fatou ENNReal.ofReal_lt_top)⟩
  refine ⟨h_mem4, ?_⟩
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_fatou
  rwa [← ofReal_integral_eq_lintegral_ofReal h4_int (Filter.Eventually.of_forall fun _ ↦
      by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity),
    ENNReal.toReal_ofReal hB_nn] at htr

/-- $L^2(\mu)$ convergence implies convergence of second moments. -/
theorem l2_integral_sq_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {X_seq : ℕ → Ω → ℝ}
    (hX : MemLp X 2 μ) (hXs : ∀ N, MemLp (X_seq N) 2 μ)
    (h_conv : Filter.Tendsto (fun N ↦ ∫ ω, (X ω - X_seq N ω) ^ 2 ∂μ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N ↦ ∫ ω, (X_seq N ω) ^ 2 ∂μ) Filter.atTop (nhds (∫ ω, (X ω) ^ 2 ∂μ)) := by
  let g : Lp ℝ 2 μ := hX.toLp X
  let g_seq (N : ℕ) : Lp ℝ 2 μ := (hXs N).toLp (X_seq N)
  have h_norm_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with ω hω
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hω]
  have h_diff_norm_sq (N : ℕ) : ‖g_seq N - g‖ ^ 2 = ∫ ω, (X ω - X_seq N ω) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g_seq N) g, (hXs N).coeFn_toLp, hX.coeFn_toLp] with ω hs h1 h2
    simp only [Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at hs ⊢
    rw [hs, h1, h2]; ring
  have h_norm_diff : Filter.Tendsto (fun N ↦ ‖g_seq N - g‖) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at h_conv ⊢
    intro ε hε; obtain ⟨K, hK⟩ := h_conv (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨K, fun N hN ↦ ?_⟩
    have h1 := hK N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      ← h_diff_norm_sq N] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (g_seq N - g)]
  have h_norm : Filter.Tendsto (fun N ↦ ‖g_seq N‖) Filter.atTop (nhds ‖g‖) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le (g_seq N) g) h_norm_diff
  rw [← h_norm_sq hX]; exact (h_norm.pow 2).congr fun N ↦ h_norm_sq (hXs N)

/-- $L^2(\mu)$ bound on $(f^2 - g^2)^2$ in terms of $\mathbb{E}[(f - g)^4]$ and fourth moments.
-/
theorem integral_sq_sub_sq_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf2 : MemLp (fun ω ↦ (f ω) ^ 2) 2 μ) (hg2 : MemLp (fun ω ↦ (g ω) ^ 2) 2 μ)
    (hd4 : Integrable (fun ω ↦ (f ω - g ω) ^ 4) μ) :
    ∫ ω, ((f ω) ^ 2 - (g ω) ^ 2) ^ 2 ∂μ ≤
      Real.sqrt
        ((∫ ω, (f ω - g ω) ^ 4 ∂μ) * (8 * (∫ ω, (f ω) ^ 4 ∂μ + ∫ ω, (g ω) ^ 4 ∂μ))) := by
  have hf4 : Integrable (fun ω ↦ (f ω) ^ 4) μ :=
    hf2.integrable_sq.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
  have hg4 : Integrable (fun ω ↦ (g ω) ^ 4) μ :=
    hg2.integrable_sq.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
  have hdiff_L2 : MemLp (fun ω ↦ (f ω - g ω) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq ((hfm.sub hgm).pow 2)).mpr
      (hd4.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring))
  have hsum_L2 : MemLp (fun ω ↦ (f ω + g ω) ^ 2) 2 μ :=
    ((hf2.add hg2).const_mul 2).mono' ((hfm.add hgm).pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp; nlinarith [sq_nonneg (f ω - g ω)])
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hdiff_L2 hsum_L2
  simp_rw [show ∀ ω, (f ω - g ω) ^ 2 * (f ω + g ω) ^ 2 = ((f ω) ^ 2 - (g ω) ^ 2) ^ 2 by
      intro ω; ring,
    show ∀ ω, ((f ω - g ω) ^ 2) ^ 2 = (f ω - g ω) ^ 4 by intro ω; ring] at hcs
  have hsum4_le : ∫ ω, ((f ω + g ω) ^ 2) ^ 2 ∂μ ≤
      8 * (∫ ω, (f ω) ^ 4 ∂μ + ∫ ω, (g ω) ^ 4 ∂μ) := by
    calc ∫ ω, ((f ω + g ω) ^ 2) ^ 2 ∂μ
        ≤ ∫ ω, 8 * ((f ω) ^ 4 + (g ω) ^ 4) ∂μ :=
          integral_mono hsum_L2.integrable_sq ((hf4.add hg4).const_mul 8) fun ω ↦ by
            nlinarith [sq_nonneg (f ω - g ω), sq_nonneg ((f ω) ^ 2 - (g ω) ^ 2)]
      _ = 8 * (∫ ω, (f ω) ^ 4 ∂μ + ∫ ω, (g ω) ^ 4 ∂μ) := by
          rw [integral_const_mul, integral_add hf4 hg4]
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left hsum4_le
    (integral_nonneg fun _ ↦ by positivity)))

end Papers.arxiv_2405_07294

end
