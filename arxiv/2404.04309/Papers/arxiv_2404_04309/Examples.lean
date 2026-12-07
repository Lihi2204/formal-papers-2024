module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "An inertial self-adaptive
   algorithm for solving split feasibility problems and fixed point problems in the class of
   demicontractive mappings", arXiv:2404.04309v1, https://arxiv.org/abs/2404.04309. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_04309.Convergence

/-!
# Examples and Discrepancy Counterexamples (`arXiv:2404.04309v1`)

This module formalizes the mathematical examples from Sections 2–4 of `arXiv:2404.04309v1`,
together with verified counterexamples for the formalization notes documented in
`README.md#formalization-notes`:

- **Example 1 (Section 2)**: the piecewise mapping $T : \mathbb{R} \to \mathbb{R}$
  with $T(x) = 7/8$ for $x < 1$ and $T(1) = 1/4$ on $C = [0, 1]$, proving that $T$ has fixed point
  $7/8$, is $(2/3)$-demicontractive (with $I - T$ demiclosed at $0$), is not nonexpansive, is not
  quasi-nonexpansive, and is not $k$-strictly pseudocontractive for any $k < 1$.
- **Example 2 (Section 3)**: both the general consistent-SFP theorem
  (`example2_tendsto_seven_eighths_of_sfp`) and a concrete non-vacuity instantiation
  (`example2_tendsto_seven_eighths`) applying Theorem 1 to `example1Map` on $C = [0, 1]$, proving
  strong convergence $x_n \to 7/8$.
- **Example 3 (Section 4)**: the $5 \times 5$ matrix system $S, A, b$ on
  $\mathbb{R}^5$, verifying $S x^* = x^*$ and computing $A x^*$ at
  $x^* = (1/16, 1/8, 1/4, 1/2, 1)^T$.
- **Formalization-note counterexamples**:
  1. `lemma2_iii_literal_counterexample`: failure of the typographical chain inequality
     $\langle x - y, P_C x - P_C y \rangle \le \|x - P_C x\|^2$ in Lemma 2(iii).
  2. `algorithm1_3_1_literal_counterexample`: failure of $y_n \in C$ under the misplaced
     parentheses $P_C((1 - \delta_n)u_n - \tau_n \nabla f(u_n)) + \delta_n S_\lambda u_n$ in
     Eq. (18).
  3. `algorithm1_stepsize_literal_counterexample`: denominator degeneracy when $\tau_n$ is written
     $\rho_n f(x_n) / \|f(u_n)\|^2$ instead of $\rho_n f(u_n) / \|\nabla f(u_n)\|^2$.
  4. `algorithm1_rho_liminf_zero_counterexample`: non-convergence when
     $\liminf_{n\to\infty} \rho_n = 0$ despite $\rho_n \in (0, 4)$.
  5. `lemma7_without_vi_counterexample`: failure of Lemma 7 when $x^*$ does not satisfy the
     variational inequality Eq. (12).
  6. `example3_opA_apply`: verification that $(A x^*)_2 = 51/16 \ne 19/16 = b_2$ (third entry in
     1-based indexing) in Example 3.
  7. `algorithm1_step3_stop_counterexample`: premature termination at $\nabla f(u_1) = 0$ under
     literal Step 3 (`main.tex:326`) despite $u_1 \notin \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q)$.

## Main declarations

- `example1Map`, `example1Map_of_lt`, `example1Map_of_le`, `fixedPointsOn_example1Map_Icc`,
  `fixedPointsOn_example1Map_univ`, `isDemicontractiveMap_example1Map_univ`,
  `isDemicontractiveMap_example1Map_Icc`, `not_isNonexpansiveMap_example1Map`,
  `not_isQuasiNonexpansiveMap_example1Map`, `not_isStrictlyPseudocontractiveMap_example1Map`,
  `isDemiclosedAtZero_sub_example1Map`
- `example2_tendsto_seven_eighths_of_sfp`, `example2_tendsto_seven_eighths`
- `matrixToEuclideanCLM`, `example3MatS`, `example3MatA`, `example3VecB`, `example3VecXStar`,
  `example3_opS_fixed`, `example3_opA_apply`
- `lemma2_iii_literal_counterexample`, `algorithm1_3_1_literal_counterexample`,
  `algorithm1_stepsize_literal_counterexample`, `algorithm1_rho_liminf_zero_counterexample`,
  `lemma7_without_vi_counterexample`, `algorithm1_step3_stop_counterexample`

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04309v1`):
- Example 1: `example1Map`, `fixedPointsOn_example1Map_Icc`,
  `isDemicontractiveMap_example1Map_Icc`, `not_isNonexpansiveMap_example1Map`,
  `not_isQuasiNonexpansiveMap_example1Map`, `not_isStrictlyPseudocontractiveMap_example1Map`,
  `isDemiclosedAtZero_sub_example1Map`
- Example 2: `example2_tendsto_seven_eighths_of_sfp`, `example2_tendsto_seven_eighths`
- Example 3: `example3MatS`, `example3MatA`, `example3VecB`, `example3VecXStar`,
  `example3_opS_fixed`, `example3_opA_apply`
-/

public section

namespace Papers.arxiv_2404_04309

open Filter Set
open scoped Topology

section Example1

/-- The mapping $T : \mathbb{R} \to \mathbb{R}$ of Example 1, defined by
$T(x) = 7/8$ for $x < 1$ and $T(x) = 1/4$ for $x \ge 1$ (so $T(1) = 1/4$ on $C = [0, 1]$). -/
noncomputable def example1Map (x : ℝ) : ℝ :=
  @ite ℝ (x < 1) (Classical.propDecidable _) (7 / 8) (1 / 4)

/-- Evaluation of `example1Map` for `x < 1`. -/
theorem example1Map_of_lt {x : ℝ} (hx : x < 1) : example1Map x = 7 / 8 := by
  dsimp only [example1Map]
  split_ifs
  rfl

/-- Evaluation of `example1Map` for `1 ≤ x`. -/
theorem example1Map_of_le {x : ℝ} (hx : 1 ≤ x) : example1Map x = 1 / 4 := by
  dsimp only [example1Map]
  split_ifs
  · linarith
  · rfl

/-- **Example 1 (1)**: The fixed-point set of `example1Map` on $C = [0, 1]$ (and on all of
$\mathbb{R}$) is $\{7/8\}$, hence nonempty. -/
theorem fixedPointsOn_example1Map_Icc :
    fixedPointsOn (Set.Icc (0 : ℝ) 1) example1Map = {7 / 8} := by
  ext x
  simp only [mem_fixedPointsOn_iff, Function.IsFixedPt, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hx1⟩, hfix⟩
    rcases lt_or_eq_of_le hx1 with hlt | rfl
    · rw [example1Map_of_lt hlt] at hfix
      exact hfix.symm
    · rw [example1Map_of_le le_rfl] at hfix
      norm_num at hfix
  · rintro rfl
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    exact example1Map_of_lt (by norm_num)

/-- The fixed-point set of `example1Map` on `Set.univ` is $\{7/8\}$. -/
theorem fixedPointsOn_example1Map_univ :
    fixedPointsOn Set.univ example1Map = {7 / 8} := by
  ext x
  simp only [mem_fixedPointsOn_iff, Function.IsFixedPt, mem_univ, true_and, mem_singleton_iff]
  constructor
  · intro hfix
    by_cases hlt : x < 1
    · rw [example1Map_of_lt hlt] at hfix
      exact hfix.symm
    · push Not at hlt
      rw [example1Map_of_le hlt] at hfix
      linarith
  · rintro rfl
    exact example1Map_of_lt (by norm_num)

/-- **Example 1 (2)**: `example1Map` is $(2/3)$-demicontractive on $C = [0, 1]$ and on all of
$\mathbb{R}$. -/
theorem isDemicontractiveMap_example1Map_univ :
    IsDemicontractiveMap Set.univ (2 / 3) example1Map := by
  refine ⟨⟨7 / 8, by rw [fixedPointsOn_example1Map_univ]; exact mem_singleton _⟩, by norm_num, ?_⟩
  intro x _ y hy
  rw [fixedPointsOn_example1Map_univ, mem_singleton_iff] at hy
  subst hy
  simp only [Real.norm_eq_abs, sq_abs]
  by_cases hlt : x < 1
  · rw [example1Map_of_lt hlt]
    norm_num
    positivity
  · push Not at hlt
    rw [example1Map_of_le hlt]
    nlinarith

/-- **Example 1 (2)** restricted to $C = [0, 1]$. -/
theorem isDemicontractiveMap_example1Map_Icc :
    IsDemicontractiveMap (Set.Icc (0 : ℝ) 1) (2 / 3) example1Map := by
  refine ⟨⟨7 / 8, by rw [fixedPointsOn_example1Map_Icc]; exact mem_singleton _⟩, by norm_num, ?_⟩
  intro x _ y hy
  rw [fixedPointsOn_example1Map_Icc, mem_singleton_iff] at hy
  subst hy
  exact isDemicontractiveMap_example1Map_univ.2.2 (mem_univ x)
    (by rw [fixedPointsOn_example1Map_univ]; exact mem_singleton _)

/-- **Example 1 (3)**: `example1Map` is not nonexpansive on $C = [0, 1]$. -/
theorem not_isNonexpansiveMap_example1Map :
    ¬ IsNonexpansiveMap (Set.Icc (0 : ℝ) 1) example1Map := by
  intro hne
  have h1 := hne (show (7 / 8 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  rw [example1Map_of_lt (by norm_num), example1Map_of_le le_rfl] at h1
  simp only [Real.norm_eq_abs] at h1
  norm_num at h1

/-- **Example 1 (4)**: `example1Map` is not quasi-nonexpansive on $C = [0, 1]$. -/
theorem not_isQuasiNonexpansiveMap_example1Map :
    ¬ IsQuasiNonexpansiveMap (Set.Icc (0 : ℝ) 1) example1Map := by
  intro hqne
  have hy : (7 / 8 : ℝ) ∈ fixedPointsOn (Set.Icc (0 : ℝ) 1) example1Map := by
    rw [fixedPointsOn_example1Map_Icc]
    exact mem_singleton _
  have h1 := hqne.2 (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) hy
  rw [example1Map_of_le le_rfl] at h1
  simp only [Real.norm_eq_abs] at h1
  norm_num at h1

/-- **Example 1 (5)**: `example1Map` is not $k$-strictly pseudocontractive on $C = [0, 1]$ for
any $k < 1$. -/
theorem not_isStrictlyPseudocontractiveMap_example1Map (k : ℝ) (hk : k < 1) :
    ¬ IsStrictlyPseudocontractiveMap (Set.Icc (0 : ℝ) 1) k example1Map := by
  intro hsp
  set d : ℝ := min (1 / 8) ((1 - k) / 4)
  have hd_pos : 0 < d := lt_min (by norm_num) (by linarith)
  have hd_le1 : d ≤ 1 / 8 := min_le_left _ _
  have hd_le2 : d ≤ (1 - k) / 4 := min_le_right _ _
  have hx0 : 0 ≤ 1 - d := by linarith
  have hx1 : 1 - d < 1 := by linarith
  have h1 := hsp.2 (show 1 - d ∈ Set.Icc 0 1 from ⟨hx0, hx1.le⟩)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  rw [example1Map_of_lt hx1, example1Map_of_le le_rfl] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have hdiff1 : (7 / 8 : ℝ) - 1 / 4 = 5 / 8 := by norm_num
  have hdiff2 : 1 - d - 1 = -d := by ring
  have hdiff3 : -d - 5 / 8 = -(5 / 8 + d) := by ring
  rw [hdiff1, hdiff2, hdiff3] at h1
  have hsq1 : (-d) ^ 2 = d ^ 2 := neg_sq d
  have hsq2 : (-(5 / 8 + d)) ^ 2 = (5 / 8 + d) ^ 2 := neg_sq (5 / 8 + d)
  rw [hsq1, hsq2] at h1
  have hd2 : d ^ 2 ≤ (1 - k) / 32 := by nlinarith
  have hk_term : k * (5 / 8 + d) ^ 2 ≤ k * (25 / 64) + 2 * d := by
    by_cases hk0 : 0 ≤ k
    · have h1k : k ≤ 1 := hk.le
      have hexp : (5 / 8 + d) ^ 2 = 25 / 64 + (5 / 4) * d + d ^ 2 := by ring
      rw [hexp]
      nlinarith
    · push Not at hk0
      have hpos1 : 0 < (5 / 8 + d) ^ 2 := by positivity
      have hpos2 : (25 / 64 : ℝ) ≤ (5 / 8 + d) ^ 2 := by nlinarith
      nlinarith
  nlinarith

/-- Demiclosedness at $0$ of $I - T$ on `Set.univ` for `example1Map`. -/
theorem isDemiclosedAtZero_sub_example1Map :
    IsDemiclosedAtZero Set.univ (fun x ↦ x - example1Map x) := by
  intro u x _ hu_weak hu_sub
  refine ⟨mem_univ x, ?_⟩
  have hu_tendsto : Tendsto u atTop (𝓝 x) := by
    let f : StrongDual ℝ ℝ := InnerProductSpace.toDual ℝ ℝ 1
    have hev : Continuous (WeakBilin.eval (topDualPairing ℝ ℝ).flip f) :=
      WeakBilin.eval_continuous _ f
    have hlim : Tendsto (fun n ↦ inner ℝ (1 : ℝ) (u n)) atTop (𝓝 (inner ℝ (1 : ℝ) x)) :=
      (hev.tendsto (toWeakSpace ℝ ℝ x)).comp hu_weak
    simp only [RCLike.inner_apply, map_one, mul_one] at hlim
    exact hlim
  have hev_lt : ∀ᶠ n in atTop, u n < 1 := by
    have hnorm : Tendsto (fun n ↦ ‖u n - example1Map (u n)‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hu_sub
    filter_upwards [hnorm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    by_contra hge
    push Not at hge
    rw [example1Map_of_le hge, Real.norm_eq_abs] at hn
    rw [abs_of_nonneg (by linarith)] at hn
    linarith
  have hu_se : Tendsto u atTop (𝓝 (7 / 8)) := by
    have h78 : Tendsto (fun n ↦ example1Map (u n)) atTop (𝓝 (7 / 8)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_lt] with n hn
      exact (example1Map_of_lt hn).symm
    have hsum := hu_sub.add h78
    simp only [sub_add_cancel, zero_add] at hsum
    exact hsum
  have hx_eq : x = 7 / 8 := tendsto_nhds_unique hu_tendsto hu_se
  rw [hx_eq]
  dsimp only
  rw [example1Map_of_lt (by norm_num), sub_self]

end Example1

section Example2

/-- **Example 2 (general consistent SFP)**: Theorem 1 applies to the
$(2/3)$-demicontractive mapping `example1Map` on $H_1 = \mathbb{R}$, $C = [0, 1]$ for **any**
real Hilbert space $H_2$, nonempty closed convex subset $Q \subseteq H_2$, bounded linear map
$A : \mathbb{R} \to_L H_2$ with $\mathrm{Fix}(T) \cap \mathrm{SFP}(C, Q) \ne \emptyset$
(equivalently, $A(7/8) \in Q$), and admissible algorithm parameters, converging strongly to
$7/8$. -/
theorem example2_tendsto_seven_eighths_of_sfp {H₂ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {Q : Set H₂} (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : ℝ →L[ℝ] H₂) {c : ℝ} {g : ℝ → ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hg : ∀ x y, ‖g x - g y‖ ≤ c * ‖x - y‖) (x₀ x₁ : ℝ)
    {θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : lam ∈ Set.Ioo 0 (1 - (2 / 3 : ℝ)))
    {ε ρ α β γ δ : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hc1 : Filter.limsup β atTop < 1)
    (hc2 : Tendsto (fun n ↦ ε n / α n) atTop (𝓝 0)) (hc3 : Tendsto α atTop (𝓝 0))
    (hc3_sum : ¬ Summable α) (hc4_inf : 0 < Filter.liminf δ atTop)
    (hc4_sup : Filter.limsup δ atTop < 1) (hsum : ∀ n, α n + β n + γ n = 1)
    (hρ₀ : ∀ n, 0 < ρ n) (hρ₄ : ∀ n, ρ n < 4) (hρ_inf : 0 < Filter.liminf ρ atTop)
    (hρ_sup : Filter.limsup ρ atTop < 4) (hα₀ : ∀ n, 0 < α n) (hα₁ : ∀ n, α n < 1)
    (hβ₀ : ∀ n, 0 < β n) (hβ₁ : ∀ n, β n < 1) (hγ₀ : ∀ n, 0 < γ n) (hδ₀ : ∀ n, 0 < δ n)
    (hδ₁ : ∀ n, δ n < 1)
    (hneK : (fixedPointsOn Set.univ example1Map ∩ sfpSet (Set.Icc 0 1) Q A).Nonempty) :
    let C : Set ℝ := Set.Icc 0 1
    let hneC : C.Nonempty := ⟨7 / 8, by norm_num, by norm_num⟩
    let hclC : IsClosed C := isClosed_Icc
    let hconvC : Convex ℝ C := convex_Icc 0 1
    Tendsto
      (hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A example1Map g x₀ x₁
        θ lam ε ρ α β γ δ)
      atTop (𝓝 (7 / 8)) := by
  dsimp only
  set C : Set ℝ := Set.Icc 0 1
  have hneC : C.Nonempty := ⟨7 / 8, by norm_num, by norm_num⟩
  have hclC : IsClosed C := isClosed_Icc
  have hconvC : Convex ℝ C := convex_Icc 0 1
  obtain ⟨xStar, ⟨hxStar_mem, _⟩, hxStar_lim⟩ :=
    tendsto_hybridInertialSeq_of_isDemicontractiveMap hneC hclC hconvC hneQ hclQ hconvQ A
      isDemicontractiveMap_example1Map_univ isDemiclosedAtZero_sub_example1Map
      hc₀ hc₁ hg x₀ x₁ hθ hlam hε hc1 hc2 hc3 hc3_sum hc4_inf hc4_sup hsum hρ₀ hρ₄
      hρ_inf hρ_sup hα₀ hα₁ hβ₀ hβ₁ hγ₀ hδ₀ hδ₁ hneK
  have hxStar_eq : xStar = 7 / 8 := by
    have hfix : xStar ∈ fixedPointsOn Set.univ example1Map := hxStar_mem.1
    rwa [fixedPointsOn_example1Map_univ, mem_singleton_iff] at hfix
  rwa [hxStar_eq] at hxStar_lim

/-- **Example 2 (concrete non-vacuity instance)**: Applying Theorem 1 to the
$(2/3)$-demicontractive mapping `example1Map` on $H_1 = H_2 = \mathbb{R}$, $C = Q = [0, 1]$,
$A = \mathrm{id}$, $g(x) = \frac{1}{2}x$, $\lambda = 1/6 \in (0, 1 - 2/3)$,
$\alpha_n = \frac{1}{n + 3}$, $\beta_n = \frac{1}{2}$,
$\gamma_n = \frac{1}{2} - \frac{1}{n + 3}$, $\delta_n = \frac{1}{2}$, $\rho_n = 2$,
$\varepsilon_n = \frac{1}{(n + 3)^2}$ (the $n \ge 2$ indexing of Example 2 so that $\gamma_n > 0$
for all $n \ge 0$), the generated sequence $\{x_n\}$ converges strongly to $x^* = 7/8$. -/
theorem example2_tendsto_seven_eighths :
    let C : Set ℝ := Set.Icc 0 1
    let hneC : C.Nonempty := ⟨7 / 8, by norm_num, by norm_num⟩
    let hclC : IsClosed C := isClosed_Icc
    let hconvC : Convex ℝ C := convex_Icc 0 1
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3) ^ 2
    let ρ : ℕ → ℝ := fun _ ↦ 2
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let γ : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / ((n : ℝ) + 3)
    let δ : ℕ → ℝ := fun _ ↦ 1 / 2
    Tendsto
      (hybridInertialSeq C hneC hclC hconvC C hneC hclC hconvC A example1Map g 0 1
        0 (1 / 6) ε ρ α β γ δ)
      atTop (𝓝 (7 / 8)) := by
  dsimp only
  set C : Set ℝ := Set.Icc 0 1
  have hneC : C.Nonempty := ⟨7 / 8, by norm_num, by norm_num⟩
  have hclC : IsClosed C := isClosed_Icc
  have hconvC : Convex ℝ C := convex_Icc 0 1
  set A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  set g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3) ^ 2
  set ρ : ℕ → ℝ := fun _ ↦ 2
  set α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  set β : ℕ → ℝ := fun _ ↦ 1 / 2
  set γ : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / ((n : ℝ) + 3)
  set δ : ℕ → ℝ := fun _ ↦ 1 / 2
  have hK : fixedPointsOn Set.univ example1Map ∩ sfpSet C C A = {7 / 8} := by
    ext x
    rw [fixedPointsOn_example1Map_univ, mem_inter_iff, mem_singleton_iff, mem_sfpSet_iff]
    constructor
    · rintro ⟨rfl, _⟩
      rfl
    · rintro rfl
      refine ⟨rfl, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [A, ContinuousLinearMap.id_apply, mem_Icc, C]
      norm_num
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_def, α]
    push_cast
    ring_nf
  have hα_not_sum : ¬ Summable α := by
    intro hsum
    have hblock : ∀ m : ℕ,
        (1 / 5 : ℝ) ≤ ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), α k := by
      intro m
      have hterm : ∀ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
          (1 : ℝ) / (5 * (2 : ℝ) ^ m) ≤ α k := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        dsimp only [α]
        have hk_le : (k : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
          have h1 : (k : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hk.2.le
          simpa [pow_succ'] using h1
        have h1_le : (3 : ℝ) ≤ 3 * (2 : ℝ) ^ m := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc (1 / 5 : ℝ)
          = (2 : ℝ) ^ m * (1 / (5 * (2 : ℝ) ^ m)) := by field_simp
        _ = ∑ _ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ((1 : ℝ) / (5 * (2 : ℝ) ^ m)) := by
            rw [Finset.sum_const, Nat.card_Ico, pow_succ', two_mul, Nat.add_sub_cancel,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), α k := Finset.sum_le_sum hterm
    have hpartial : ∀ M : ℕ, (M : ℝ) * (1 / 5) ≤ ∑ k ∈ Finset.range (2 ^ M), α k := by
      intro M
      induction M with
      | zero => simp [α]
      | succ M ih =>
        have hsplit : Finset.range (2 ^ (M + 1)) =
            Finset.range (2 ^ M) ∪ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          have hpow : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
          omega
        have hdisj : Disjoint (Finset.range (2 ^ M)) (Finset.Ico (2 ^ M) (2 ^ (M + 1))) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          rw [Finset.mem_range] at hk1
          rw [Finset.mem_Ico] at hk2
          omega
        rw [hsplit, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_one]
        linarith [hblock M]
    have hpow_mono : StrictMono (fun m : ℕ ↦ 2 ^ m) :=
      strictMono_nat_of_lt_succ fun m ↦ Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)
    have hlim_tsum :
        Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 ^ M), α k) atTop (𝓝 (∑' k, α k)) :=
      hsum.hasSum.tendsto_sum_nat.comp hpow_mono.tendsto_atTop
    have hlim_top : Tendsto (fun M : ℕ ↦ (M : ℝ) * (1 / 5)) atTop atTop :=
      Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 5) tendsto_natCast_atTop_atTop
    have hbot : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 ^ M), α k) atTop atTop :=
      tendsto_atTop_mono hpartial hlim_top
    exact not_tendsto_nhds_of_tendsto_atTop hbot _ hlim_tsum
  have hratio_lim : Tendsto (fun n ↦ ε n / α n) atTop (𝓝 0) := by
    refine hα_lim.congr fun n ↦ ?_
    dsimp only [ε, α]
    have hpos : (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp
  obtain ⟨xStar, ⟨hxStar_mem, _⟩, hxStar_lim⟩ :=
    tendsto_hybridInertialSeq_of_isDemicontractiveMap hneC hclC hconvC hneC hclC hconvC A
      isDemicontractiveMap_example1Map_univ isDemiclosedAtZero_sub_example1Map
      (c := 1 / 2) (g := g) (by norm_num) (by norm_num)
      (fun x y ↦ by
        change ‖(1 / 2 : ℝ) * x - (1 / 2 : ℝ) * y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖
        rw [← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
      0 1 (θ := 0) (lam := 1 / 6) (ε := ε) (ρ := ρ) (α := α) (β := β) (γ := γ) (δ := δ)
      le_rfl ⟨by norm_num, by norm_num⟩
      (fun n ↦ by dsimp only [ε]; positivity)
      (by
        have hconst : β = fun _ ↦ (1 / 2 : ℝ) := rfl
        rw [hconst, limsup_const]
        norm_num)
      hratio_lim hα_lim hα_not_sum
      (by
        have hconst : δ = fun _ ↦ (1 / 2 : ℝ) := rfl
        rw [hconst, liminf_const]
        norm_num)
      (by
        have hconst : δ = fun _ ↦ (1 / 2 : ℝ) := rfl
        rw [hconst, limsup_const]
        norm_num)
      (fun n ↦ by dsimp only [α, β, γ]; ring)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (by
        have hconst : ρ = fun _ ↦ (2 : ℝ) := rfl
        rw [hconst, liminf_const]
        norm_num)
      (by
        have hconst : ρ = fun _ ↦ (2 : ℝ) := rfl
        rw [hconst, limsup_const]
        norm_num)
      (fun n ↦ by dsimp only [α]; positivity)
      (fun n ↦ by
        dsimp only [α]
        rw [div_lt_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun n ↦ by
        dsimp only [γ]
        have h1 : 1 / ((n : ℝ) + 3) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      ⟨7 / 8, by rw [hK]; exact mem_singleton _⟩
  rw [hK, mem_singleton_iff] at hxStar_mem
  rwa [hxStar_mem] at hxStar_lim

end Example2

section Example3AndErrata

/-- Continuous linear map on $\mathbb{R}^5$ (`EuclideanSpace ℝ (Fin 5)`) induced by a
$5 \times 5$ real matrix. -/
noncomputable def matrixToEuclideanCLM (M : Matrix (Fin 5) (Fin 5) ℝ) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin 5, M i j * x.ofLp j)
      map_add' := fun x y ↦ by
        ext i
        simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun r x ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

/-- The $5 \times 5$ matrix $S$ in Example 3. -/
noncomputable def example3MatS : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1 / 3, 1 / 3, 0, 0, 0;
     0, 1 / 3, 1 / 3, 0, 0;
     0, 0, 1 / 3, 1 / 3, 0;
     0, 0, 0, 1 / 3, 1 / 3;
     0, 0, 0, 0, 1]

/-- The $5 \times 5$ matrix $A$ in Example 3. -/
def example3MatA : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 1, 2, 2, 1;
     0, 2, 1, 5, -1;
     1, 1, 0, 4, 1;
     2, 0, 3, 1, 5;
     2, 2, 3, 6, 1]

/-- The right-hand side vector $b = (43/16, 2, 19/16, 51/8, 41/8)^T$ stated in Example 3. -/
noncomputable def example3VecB : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![43 / 16, 2, 19 / 16, 51 / 8, 41 / 8]

/-- The vector $x^* = (1/16, 1/8, 1/4, 1/2, 1)^T$ stated in Example 3. -/
noncomputable def example3VecXStar : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![1 / 16, 1 / 8, 1 / 4, 1 / 2, 1]

/-- **Example 3**: $x^* = (1/16, 1/8, 1/4, 1/2, 1)^T$ is a fixed point of the
operator $S$ in Example 3. -/
theorem example3_opS_fixed :
    matrixToEuclideanCLM example3MatS example3VecXStar = example3VecXStar := by
  ext i
  fin_cases i <;>
    simp [matrixToEuclideanCLM, example3MatS, example3VecXStar, Fin.sum_univ_five] <;>
    norm_num

/-- **Example 3 & Formalization Note 6**: Exact evaluation of $A x^*$ at
$x^* = (1/16, 1/8, 1/4, 1/2, 1)^T$, showing $(A x^*)_i = b_i$ for $i \in \{0, 1, 3, 4\}$ while
$(A x^*)_2 = 51/16 \ne 19/16 = b_2$. -/
theorem example3_opA_apply :
    (matrixToEuclideanCLM example3MatA example3VecXStar).ofLp 0 = example3VecB.ofLp 0 ∧
    (matrixToEuclideanCLM example3MatA example3VecXStar).ofLp 1 = example3VecB.ofLp 1 ∧
    (matrixToEuclideanCLM example3MatA example3VecXStar).ofLp 2 = 51 / 16 ∧
    (matrixToEuclideanCLM example3MatA example3VecXStar).ofLp 2 ≠ example3VecB.ofLp 2 ∧
    (matrixToEuclideanCLM example3MatA example3VecXStar).ofLp 3 = example3VecB.ofLp 3 ∧
    (matrixToEuclideanCLM example3MatA example3VecXStar).ofLp 4 = example3VecB.ofLp 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [matrixToEuclideanCLM, example3MatA, example3VecXStar, example3VecB,
      Fin.sum_univ_five] <;>
    norm_num

/-- **Formalization Note 1 counterexample (Lemma 2(iii), `main.tex:240`)**:
For $C = [0, 1] \subseteq \mathbb{R}$, $x = 1 \in C$, and $y = 0 \in C$, we have $P_C x = 1$ and
$P_C y = 0$, so the literal chain inequality
$\langle x - y, P_C x - P_C y \rangle \le \|x - P_C x\|^2$ gives $1 \le 0$. -/
theorem lemma2_iii_literal_counterexample :
    let C : Set ℝ := Set.Icc 0 1
    let hneC : C.Nonempty := ⟨0, by norm_num, by norm_num⟩
    let hclC : IsClosed C := isClosed_Icc
    let hconvC : Convex ℝ C := convex_Icc 0 1
    let P := GameTheory.hilbertProjection C hneC hclC.isComplete hconvC
    ¬ (inner ℝ ((1 : ℝ) - 0) (P 1 - P 0) ≤ ‖(1 : ℝ) - P 1‖ ^ 2) := by
  dsimp only
  set C : Set ℝ := Set.Icc 0 1
  have hneC : C.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hclC : IsClosed C := isClosed_Icc
  have hconvC : Convex ℝ C := convex_Icc 0 1
  have hP1 : GameTheory.hilbertProjection C hneC hclC.isComplete hconvC 1 = 1 :=
    GameTheory.hilbertProjection_eq_self hneC hclC.isComplete hconvC ⟨by norm_num, by norm_num⟩
  have hP0 : GameTheory.hilbertProjection C hneC hclC.isComplete hconvC 0 = 0 :=
    GameTheory.hilbertProjection_eq_self hneC hclC.isComplete hconvC ⟨by norm_num, by norm_num⟩
  rw [hP1, hP0]
  norm_num

/-- **Formalization Note 2 counterexample (Algorithm 1 Eq. (18), `main.tex:301`)**: With
$H_1 = H_2 = \mathbb{R}$, $C = [0, 1]$, $Q = \{0\}$, $A = \mathrm{id}$, $S(x) = -3x$
($(1/2)$-demicontractive with fixed point $0$), $\lambda = 1/2$, $\delta = 1/2$, $\tau = 1/2$, and
$u = 1$, the literal formula
$y_{\mathrm{lit}} = P_C((1 - \delta) u - \tau \nabla f(u)) + \delta S_\lambda(u)$ evaluates to
$-1/2 \notin C$. -/
theorem algorithm1_3_1_literal_counterexample :
    let C : Set ℝ := Set.Icc 0 1
    let hneC : C.Nonempty := ⟨0, by norm_num, by norm_num⟩
    let hclC : IsClosed C := isClosed_Icc
    let hconvC : Convex ℝ C := convex_Icc 0 1
    let Q : Set ℝ := {0}
    let hneQ : Q.Nonempty := ⟨0, mem_singleton 0⟩
    let hclQ : IsClosed Q := isClosed_singleton
    let hconvQ : Convex ℝ Q := convex_singleton 0
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let S : ℝ → ℝ := fun x ↦ -3 * x
    let yLit :=
      GameTheory.hilbertProjection C hneC hclC.isComplete hconvC
        ((1 - (1 / 2 : ℝ)) • (1 : ℝ) -
          (1 / 2 : ℝ) • sfpGrad Q hneQ hclQ hconvQ A 1) +
      (1 / 2 : ℝ) • krasnoselskiiAvg (1 / 2) S 1
    IsDemicontractiveMap Set.univ (1 / 2) S ∧ yLit ∉ C := by
  dsimp only
  set C : Set ℝ := Set.Icc 0 1
  have hneC : C.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hclC : IsClosed C := isClosed_Icc
  have hconvC : Convex ℝ C := convex_Icc 0 1
  set Q : Set ℝ := {0}
  have hneQ : Q.Nonempty := ⟨0, mem_singleton 0⟩
  have hclQ : IsClosed Q := isClosed_singleton
  have hconvQ : Convex ℝ Q := convex_singleton 0
  set A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  set S : ℝ → ℝ := fun x ↦ -3 * x
  refine ⟨?_, ?_⟩
  · refine ⟨⟨0, mem_univ _, by simp [Function.IsFixedPt, S]⟩, by norm_num, ?_⟩
    intro x _ y hy
    have hy0 : y = 0 := by
      have hfix : S y = y := hy.2
      dsimp only [S] at hfix
      linarith
    subst hy0
    dsimp only [S]
    simp only [sub_zero, Real.norm_eq_abs, sq_abs]
    nlinarith
  · have hPQ : GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A 1) = 0 :=
      GameTheory.hilbertProjection_mem Q hneQ hclQ.isComplete hconvQ (A 1)
    have hgrad : sfpGrad Q hneQ hclQ hconvQ A 1 = 1 := by
      rw [sfpGrad_def, hPQ]
      apply ext_inner_right ℝ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [A]
    have hPC0 : GameTheory.hilbertProjection C hneC hclC.isComplete hconvC 0 = 0 :=
      GameTheory.hilbertProjection_eq_self hneC hclC.isComplete hconvC ⟨by norm_num, by norm_num⟩
    have harg : (1 - (1 / 2 : ℝ)) • (1 : ℝ) -
        (1 / 2 : ℝ) • sfpGrad Q hneQ hclQ hconvQ A 1 = 0 := by
      rw [hgrad]
      norm_num
    rw [harg, hPC0, krasnoselskiiAvg_apply]
    dsimp only [S, C]
    rw [mem_Icc]
    norm_num

/-- **Formalization Note 3 counterexample (Algorithm 1 stepsize `\tau_n`, `main.tex:314`)**: With
$H_1 = H_2 = \mathbb{R}$, $Q = \{0\}$, $A = \mathrm{id}$, $x_n = 1$, $u_n = 0$, and $\rho_n = 1$,
we have $f(x_n) = 1/2 > 0$ while $f(u_n) = 0$, so the denominator $\|f(u_n)\|^2 = 0$ vanishes in
the literal formula $\rho_n f(x_n) / \|f(u_n)\|^2$. -/
theorem algorithm1_stepsize_literal_counterexample :
    let Q : Set ℝ := {0}
    let hneQ : Q.Nonempty := ⟨0, mem_singleton 0⟩
    let hclQ : IsClosed Q := isClosed_singleton
    let hconvQ : Convex ℝ Q := convex_singleton 0
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let f := sfpObjective Q hneQ hclQ hconvQ A
    f 1 = 1 / 2 ∧ f 0 = 0 ∧ ‖f 0‖ ^ 2 = 0 := by
  intro Q hneQ hclQ hconvQ A f
  dsimp only [f]
  rw [sfpObjective_def, sfpObjective_def]
  have hPQ1 : GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A 1) = 0 :=
    GameTheory.hilbertProjection_mem Q hneQ hclQ.isComplete hconvQ (A 1)
  have hPQ0 : GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A 0) = 0 :=
    GameTheory.hilbertProjection_mem Q hneQ hclQ.isComplete hconvQ (A 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [hPQ1]
    simp [A]
  · rw [hPQ0]
    simp [A]
  · rw [hPQ0]
    simp [A]

/-- **Formalization Note 4 counterexample (missing
$0 < \liminf_{n\to\infty} \rho_n \le \limsup_{n\to\infty} \rho_n < 4$, `main.tex:314,511,641`)**:
With $H_1 = H_2 = \mathbb{R}$, $C = \mathbb{R}$, $Q = \{1\}$, $A = \mathrm{id}$, $S = \mathrm{id}$,
$g(x) = \frac{1}{2}x$, $x_0 = x_1 = 0$, $\theta = 0$, $\lambda = \frac{1}{2}$, $\varepsilon_n = 0$,
$\alpha_n = \frac{1}{n+2}$, $\beta_n = \frac{1}{2}$, $\gamma_n = \frac{1}{2} - \frac{1}{n+2}$,
$\delta_n = \frac{1}{2}$, and $\rho_n = \frac{1}{(n+2)^2} \in (0, 4)$, the solution set is
$\mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q) = \{1\}$ yet $0 \le x_n \le 1/8$ for all $n$, so
$x_n \not\to 1$. -/
theorem algorithm1_rho_liminf_zero_counterexample :
    let C : Set ℝ := Set.univ
    let hneC : C.Nonempty := ⟨0, mem_univ 0⟩
    let hclC : IsClosed C := isClosed_univ
    let hconvC : Convex ℝ C := convex_univ
    let Q : Set ℝ := {1}
    let hneQ : Q.Nonempty := ⟨1, mem_singleton 1⟩
    let hclQ : IsClosed Q := isClosed_singleton
    let hconvQ : Convex ℝ Q := convex_singleton 1
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let S : ℝ → ℝ := id
    let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let ε : ℕ → ℝ := fun _ ↦ 0
    let ρ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2) ^ 2
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let γ : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / ((n : ℝ) + 2)
    let δ : ℕ → ℝ := fun _ ↦ 1 / 2
    let x := hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g 0 0 0 (1 / 2) ε ρ α β γ δ
    fixedPointsOn Set.univ S ∩ sfpSet C Q A = {1} ∧
    (∀ n, 0 < ρ n ∧ ρ n < 4) ∧
    (∀ n, 0 ≤ x n ∧ x n ≤ 1 / 8) ∧
    ¬ Tendsto x atTop (𝓝 1) := by
  intro C hneC hclC hconvC Q hneQ hclQ hconvQ A S g ε ρ α β γ δ x
  have hsol : fixedPointsOn Set.univ S ∩ sfpSet C Q A = {1} := by
    ext z
    simp [C, Q, A, S]
  have hρ_mem : ∀ n, 0 < ρ n ∧ ρ n < 4 := by
    intro n
    dsimp only [ρ]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hge : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    refine ⟨div_pos zero_lt_one (sq_pos_of_pos hpos), ?_⟩
    rw [div_lt_iff₀ (sq_pos_of_pos hpos)]
    linarith
  have hbound : ∀ n, 0 ≤ x n ∧ (1 ≤ n → x n ≤ 1 / 8 - 1 / (4 * ((n : ℝ) + 1))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        simp [x]
      | succ m =>
        cases m with
        | zero =>
          simp only [x]
          norm_num
        | succ k =>
          have ihk_all := ih (k + 1) (by omega)
          have ihk2 := ihk_all.2 (by omega)
          push_cast at ihk2
          have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hk3_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
          have hx_nonneg : 0 ≤ x (k + 1) := ihk_all.1
          have hx_lt_eighth : x (k + 1) < 1 / 8 := by
            have hsub : 0 < 1 / (4 * ((k : ℝ) + 1 + 1)) := by positivity
            linarith
          have hu_eq : inertialExtrapolate 0 ε x (k + 1) = x (k + 1) := by
            rw [inertialExtrapolate_apply]
            have hth0 : inertialTheta 0 ε x (k + 1) = 0 :=
              le_antisymm (inertialTheta_le x (k + 1))
                (inertialTheta_nonneg le_rfl (fun _ ↦ le_rfl) x (k + 1))
            rw [hth0, zero_smul, add_zero]
          have hPQ : GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ
              (A (inertialExtrapolate 0 ε x (k + 1))) = 1 :=
            GameTheory.hilbertProjection_mem Q hneQ hclQ.isComplete hconvQ _
          have hf_val : sfpObjective Q hneQ hclQ hconvQ A
              (inertialExtrapolate 0 ε x (k + 1)) = (1 / 2 : ℝ) * (1 - x (k + 1)) ^ 2 := by
            rw [sfpObjective_def, hPQ, hu_eq]
            simp only [A, ContinuousLinearMap.id_apply, Real.norm_eq_abs, sq_abs]
            ring
          have hgrad_val : sfpGrad Q hneQ hclQ hconvQ A
              (inertialExtrapolate 0 ε x (k + 1)) = x (k + 1) - 1 := by
            rw [sfpGrad_def, hPQ, hu_eq]
            apply ext_inner_right ℝ
            intro z
            rw [ContinuousLinearMap.adjoint_inner_left]
            simp [A]
          have hτ_val : adaptiveStepsize Q hneQ hclQ hconvQ A ρ
              (inertialExtrapolate 0 ε x) (k + 1) = ρ (k + 1) / 2 := by
            rw [adaptiveStepsize_eq_div, hf_val, hgrad_val]
            simp only [Real.norm_eq_abs, sq_abs]
            have hne1 : x (k + 1) - 1 ≠ 0 := by linarith
            have hsq : (1 - x (k + 1)) ^ 2 = (x (k + 1) - 1) ^ 2 := by ring
            rw [hsq]
            field_simp [hne1]
          have hy_val : hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S
              (1 / 2) ρ δ (inertialExtrapolate 0 ε x) (k + 1) =
              x (k + 1) + (ρ (k + 1) / 4) * (1 - x (k + 1)) := by
            rw [hybridInertialStepY_apply, hτ_val, hgrad_val, hu_eq, krasnoselskiiAvg_apply]
            have hPC : GameTheory.hilbertProjection C hneC hclC.isComplete hconvC
                ((1 - δ (k + 1)) • (x (k + 1) - (ρ (k + 1) / 2) • (x (k + 1) - 1)) +
                  δ (k + 1) • ((1 - (1 / 2 : ℝ)) • x (k + 1) + (1 / 2 : ℝ) • S (x (k + 1)))) =
                (1 - δ (k + 1)) • (x (k + 1) - (ρ (k + 1) / 2) • (x (k + 1) - 1)) +
                  δ (k + 1) • ((1 - (1 / 2 : ℝ)) • x (k + 1) + (1 / 2 : ℝ) • S (x (k + 1))) :=
              GameTheory.hilbertProjection_eq_self hneC hclC.isComplete hconvC (mem_univ _)
            rw [hPC]
            dsimp only [δ, S, id_eq]
            simp only [smul_eq_mul]
            ring
          have hstep : x (k + 1 + 1) =
              α (k + 1) • g (x (k + 1)) +
                β (k + 1) • inertialExtrapolate 0 ε x (k + 1) +
                γ (k + 1) • hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S
                  (1 / 2) ρ δ (inertialExtrapolate 0 ε x) (k + 1) :=
            hybridInertialSeq_add_two C hneC hclC hconvC Q hneQ hclQ hconvQ A S g
              0 0 0 (1 / 2) ε ρ α β γ δ k
          rw [hy_val, hu_eq] at hstep
          dsimp only [g, α, β, γ, ρ] at hstep
          simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one] at hstep
          have hα_nn : 0 ≤ 1 / ((k : ℝ) + 1 + 2) := by positivity
          have hγ_nn : 0 ≤ 1 / 2 - 1 / ((k : ℝ) + 1 + 2) := by
            have : (3 : ℝ) ≤ (k : ℝ) + 1 + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have : 1 / ((k : ℝ) + 1 + 2) ≤ 1 / 3 :=
              one_div_le_one_div_of_le (by norm_num) this
            linarith
          have hγ_le : 1 / 2 - 1 / ((k : ℝ) + 1 + 2) ≤ 1 / 2 := by linarith
          have hρ_nn : 0 ≤ 1 / ((k : ℝ) + 1 + 2) ^ 2 := by positivity
          have h1x_nn : 0 ≤ 1 - x (k + 1) := by linarith
          have h1x_le : 1 - x (k + 1) ≤ 1 := by linarith
          refine ⟨?_, fun _ ↦ ?_⟩
          · rw [hstep]
            positivity
          · push_cast
            have hincr :
                (1 / 2 - 1 / ((k : ℝ) + 1 + 2)) *
                  (1 / ((k : ℝ) + 1 + 2) ^ 2 / 4 * (1 - x (k + 1))) ≤
                1 / (4 * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
              have h1 : 1 / ((k : ℝ) + 1 + 2) ^ 2 / 4 * (1 - x (k + 1)) ≤
                  1 / (4 * ((k : ℝ) + 3) ^ 2) := by
                have hrew : 1 / ((k : ℝ) + 1 + 2) ^ 2 / 4 = 1 / (4 * ((k : ℝ) + 3) ^ 2) := by
                  rw [div_div]
                  ring_nf
                rw [hrew]
                nlinarith [show (0 : ℝ) ≤ 1 / (4 * ((k : ℝ) + 3) ^ 2) by positivity]
              have h2 : (1 / 2 - 1 / ((k : ℝ) + 1 + 2)) * (1 / (4 * ((k : ℝ) + 3) ^ 2)) ≤
                  (1 / 2) * (1 / (4 * ((k : ℝ) + 3) ^ 2)) :=
                mul_le_mul_of_nonneg_right hγ_le (by positivity)
              have h3 : (1 / 2) * (1 / (4 * ((k : ℝ) + 3) ^ 2)) ≤
                  1 / (4 * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
                rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              nlinarith
            have hcoeff :
                1 / ((k : ℝ) + 1 + 2) * (1 / 2 * x (k + 1)) +
                  1 / 2 * x (k + 1) +
                  (1 / 2 - 1 / ((k : ℝ) + 1 + 2)) * x (k + 1) ≤ x (k + 1) := by
              nlinarith
            have htel :
                (1 / 8 - 1 / (4 * ((k : ℝ) + 1 + 1))) +
                  1 / (4 * ((k : ℝ) + 2) * ((k : ℝ) + 3)) =
                1 / 8 - 1 / (4 * ((k : ℝ) + 1 + 1 + 1)) := by
              have hk2 : (k : ℝ) + 2 ≠ 0 := hk_pos.ne'
              have hk3 : (k : ℝ) + 3 ≠ 0 := hk3_pos.ne'
              have h1 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
              have h2 : (k : ℝ) + 2 + 1 = (k : ℝ) + 3 := by ring
              rw [h1, h2]
              field_simp [hk2, hk3]
              ring
            linarith
  have hx_le_eighth : ∀ n, x n ≤ 1 / 8 := by
    intro n
    cases n with
    | zero =>
      simp only [x, hybridInertialSeq_zero]
      norm_num
    | succ m =>
      have hsub : 0 ≤ 1 / (4 * (((m + 1 : ℕ) : ℝ) + 1)) := by positivity
      linarith [(hbound (m + 1)).2 (by omega)]
  refine ⟨hsol, hρ_mem, fun n ↦ ⟨(hbound n).1, hx_le_eighth n⟩, fun hlim ↦ ?_⟩
  have hlim_le : (1 : ℝ) ≤ 1 / 8 :=
    le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hx_le_eighth
  norm_num at hlim_le

/-- **Formalization Note 5 counterexample (missing variational inequality (Eq. (12)) on $x^*$
in Lemma 7, `main.tex:511,632`)**:
With $H_1 = H_2 = \mathbb{R}$, $C = Q = [0, 1]$, $A = \mathrm{id}$, $S = \mathrm{id}$, $g(x) = 0$,
$x_0 = x_1 = 0$, $\theta = 0$, $\lambda = \frac{1}{2}$, $\varepsilon_n = 0$, $\rho_n = 2$,
$\alpha_n = \frac{1}{n+2}$, $\beta_n = \frac{1}{2}$, $\gamma_n = \frac{1}{2} - \frac{1}{n+2}$,
$\delta_n = \frac{1}{2}$, and $x^* = 1 \in \mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q) = [0, 1]$, every
iterate satisfies $x_n = u_n = y_n = v_n = 0$, so $\Psi_n = 0 \to 0$ while
$\Lambda_n = 2\alpha_n + 1 \ge 1 > 0$. -/
theorem lemma7_without_vi_counterexample :
    let C : Set ℝ := Set.Icc 0 1
    let hneC : C.Nonempty := ⟨0, by norm_num, by norm_num⟩
    let hclC : IsClosed C := isClosed_Icc
    let hconvC : Convex ℝ C := convex_Icc 0 1
    let Q : Set ℝ := Set.Icc 0 1
    let hneQ : Q.Nonempty := ⟨0, by norm_num, by norm_num⟩
    let hclQ : IsClosed Q := isClosed_Icc
    let hconvQ : Convex ℝ Q := convex_Icc 0 1
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let S : ℝ → ℝ := id
    let g : ℝ → ℝ := fun _ ↦ 0
    let ε : ℕ → ℝ := fun _ ↦ 0
    let ρ : ℕ → ℝ := fun _ ↦ 2
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let γ : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / ((n : ℝ) + 2)
    let δ : ℕ → ℝ := fun _ ↦ 1 / 2
    let x := hybridInertialSeq C hneC hclC hconvC Q hneQ hclQ hconvQ A S g 0 0 0 (1 / 2) ε ρ α β γ δ
    let u := inertialExtrapolate 0 ε x
    let y := hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S (1 / 2) ρ δ u
    let v := hybridInertialAuxV α β γ u y
    (1 : ℝ) ∈ fixedPointsOn Set.univ S ∩ sfpSet C Q A ∧
    (∀ n, hybridInertialPsi hneC hclC hconvC hneQ hclQ hconvQ A S (1 / 2) ρ α γ δ u n = 0) ∧
    (∀ n, 1 ≤ hybridInertialLambda 0 g x u v ε α 1 n) := by
  intro C hneC hclC hconvC Q hneQ hclQ hconvQ A S g ε ρ α β γ δ x u y v
  have hPC0 : GameTheory.hilbertProjection C hneC hclC.isComplete hconvC 0 = 0 :=
    GameTheory.hilbertProjection_eq_self hneC hclC.isComplete hconvC ⟨by norm_num, by norm_num⟩
  have hPQ0 : GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ 0 = 0 :=
    GameTheory.hilbertProjection_eq_self hneQ hclQ.isComplete hconvQ ⟨by norm_num, by norm_num⟩
  have hf0 : sfpObjective Q hneQ hclQ hconvQ A 0 = 0 := by
    rw [sfpObjective_def]
    simp [A, hPQ0]
  have hgrad0 : sfpGrad Q hneQ hclQ hconvQ A 0 = 0 := by
    rw [sfpGrad_def]
    simp [A, hPQ0]
  have hτ0 : ∀ n, adaptiveStepsize Q hneQ hclQ hconvQ A ρ (fun _ ↦ 0) n = 0 := fun n ↦ by
    simp [adaptiveStepsize_apply, hgrad0]
  have hy0 : ∀ n, hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S
      (1 / 2) ρ δ (fun _ ↦ 0) n = 0 := by
    intro n
    rw [hybridInertialStepY_apply, hτ0 n, hgrad0, krasnoselskiiAvg_apply]
    simp [S, hPC0]
  have hx0 : ∀ n, x n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [x]
      | succ m =>
        cases m with
        | zero => simp [x]
        | succ k =>
          have ihk := ih (k + 1) (by omega)
          have hstep : x (k + 1 + 1) =
              α (k + 1) • g (x (k + 1)) +
                β (k + 1) • inertialExtrapolate 0 ε x (k + 1) +
                γ (k + 1) • hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S
                  (1 / 2) ρ δ (inertialExtrapolate 0 ε x) (k + 1) :=
            hybridInertialSeq_add_two C hneC hclC hconvC Q hneQ hclQ hconvQ A S g
              0 0 0 (1 / 2) ε ρ α β γ δ k
          have hu_k : inertialExtrapolate 0 ε x (k + 1) = 0 := by
            rw [inertialExtrapolate_apply, ihk]
            have hth0 : inertialTheta 0 ε x (k + 1) = 0 :=
              le_antisymm (inertialTheta_le x (k + 1))
                (inertialTheta_nonneg le_rfl (fun _ ↦ le_rfl) x (k + 1))
            rw [hth0, zero_smul, add_zero]
          have hy_k : hybridInertialStepY C hneC hclC hconvC Q hneQ hclQ hconvQ A S
              (1 / 2) ρ δ (inertialExtrapolate 0 ε x) (k + 1) = 0 := by
            rw [hybridInertialStepY_apply, hu_k, krasnoselskiiAvg_apply]
            simp [adaptiveStepsize_apply, hgrad0, S, hPC0]
          rw [hstep, ihk, hu_k, hy_k]
          simp [g]
  have hu0 : ∀ n, u n = 0 := by
    intro n
    dsimp only [u]
    rw [inertialExtrapolate_apply, hx0 n, hx0 (n - 1), sub_self, smul_zero, add_zero]
  have hy_seq0 : ∀ n, y n = 0 := by
    intro n
    dsimp only [y, u]
    have hfun : inertialExtrapolate 0 ε x = fun _ ↦ 0 := funext hu0
    rw [hfun]
    exact hy0 n
  have hv0 : ∀ n, v n = 0 := by
    intro n
    dsimp only [v]
    rw [hybridInertialAuxV_apply, hu0 n, hy_seq0 n]
    simp
  refine ⟨⟨⟨mem_univ _, by simp [S]⟩,
      mem_sfpSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by simp [A, Q]⟩⟩, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [hybridInertialPsi_def]
    simp [hu0 n, hf0, hgrad0, krasnoselskiiAvg_apply, adaptiveStepsize_apply,
      hybridInertialStepY_apply, hPC0, S]
  · rw [hybridInertialLambda_def, hx0 n, hu0 n, hv0 n]
    dsimp only [g, ε, α]
    simp only [sub_zero, zero_sub, norm_neg, Real.norm_eq_abs, abs_one, one_pow,
      real_inner_self_eq_norm_sq, mul_zero]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hnn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
    linarith

/-- **Formalization Note 10 counterexample (Algorithm 1 Step 3 stopping criterion,
`main.tex:326`)**:
In the setting of `example2_tendsto_seven_eighths` ($C = Q = [0, 1]$, $A = \mathrm{id}$,
$S = \text{example1Map}$, $x_0 = 0$, $x_1 = 1$, $\theta = 0$), we have $u_1 = x_1 = 1 \in Q$ and
therefore $\nabla f(u_1) = 0$. Halting at Step 3 would terminate at $u_1 = x_1 = 1 \notin
\mathrm{Fix}(S) \cap \mathrm{SFP}(C, Q) = \{7/8\}$, whereas `adaptiveStepsize` sets $\tau_1 = 0$
and `hybridInertialSeq` continues to converge strongly to $7/8$. -/
theorem algorithm1_step3_stop_counterexample :
    let C : Set ℝ := Set.Icc 0 1
    let hneC : C.Nonempty := ⟨7 / 8, by norm_num, by norm_num⟩
    let hclC : IsClosed C := isClosed_Icc
    let hconvC : Convex ℝ C := convex_Icc 0 1
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3) ^ 2
    let ρ : ℕ → ℝ := fun _ ↦ 2
    let α : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let γ : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / ((n : ℝ) + 3)
    let δ : ℕ → ℝ := fun _ ↦ 1 / 2
    let x := hybridInertialSeq C hneC hclC hconvC C hneC hclC hconvC A example1Map g 0 1
      0 (1 / 6) ε ρ α β γ δ
    let u := inertialExtrapolate 0 ε x
    u 1 = 1 ∧
    sfpGrad C hneC hclC hconvC A (u 1) = 0 ∧
    adaptiveStepsize C hneC hclC hconvC A ρ u 1 = 0 ∧
    u 1 ∉ fixedPointsOn Set.univ example1Map ∩ sfpSet C C A ∧
    Tendsto x atTop (𝓝 (7 / 8)) := by
  intro C hneC hclC hconvC A g ε ρ α β γ δ x u
  have hu1 : u 1 = 1 := by
    dsimp only [u, x]
    rw [inertialExtrapolate_apply, hybridInertialSeq_one]
    have hth0 : inertialTheta 0 ε x 1 = 0 :=
      le_antisymm (inertialTheta_le x 1)
        (inertialTheta_nonneg le_rfl (fun n ↦ by dsimp only [ε]; positivity) x 1)
    rw [hth0, zero_smul, add_zero]
  have hPC1 : GameTheory.hilbertProjection C hneC hclC.isComplete hconvC 1 = 1 :=
    GameTheory.hilbertProjection_eq_self hneC hclC.isComplete hconvC ⟨by norm_num, by norm_num⟩
  have hgrad1 : sfpGrad C hneC hclC hconvC A (u 1) = 0 := by
    rw [hu1, sfpGrad_def]
    simp [A, hPC1]
  have hτ1 : adaptiveStepsize C hneC hclC hconvC A ρ u 1 = 0 :=
    adaptiveStepsize_of_sfpGrad_eq_zero C hneC hclC hconvC A ρ u 1 hgrad1
  have hnot_mem : u 1 ∉ fixedPointsOn Set.univ example1Map ∩ sfpSet C C A := by
    intro hmem
    have hfix : u 1 ∈ fixedPointsOn Set.univ example1Map := hmem.1
    rw [fixedPointsOn_example1Map_univ, mem_singleton_iff, hu1] at hfix
    norm_num at hfix
  exact ⟨hu1, hgrad1, hτ1, hnot_mem, example2_tendsto_seven_eighths⟩

end Example3AndErrata

end Papers.arxiv_2404_04309
