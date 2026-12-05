module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Mohamed Maghenem, Emmanuel Witrant, "Inverse Optimal Cardano-Lyapunov Feedback for
   PDEs with Convection", arXiv:2404.00370 (v1), https://arxiv.org/abs/2404.00370. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InverseOptimality.Basic
public import PaperLib.Optimization.Control.InverseOptimality.Quadratic

/-!
# Inverse Optimal Control for Depressed-Cubic and Quadratic CLFs (Main Results)

This module formalizes the main theorems and remarks of Section 1 and Section 2 of
Belhadjoudja, Krstić, Maghenem, and Witrant, *"Inverse Optimal Cardano-Lyapunov Feedback for
PDEs with Convection"* (`arXiv:2404.00370v1`):

- **Unscaled Cardano and quadratic CLF stabilization** (`section_one_unscaled_stabilization`):
  closed-loop identities $\dot{V} = \phi - |\phi| - \frac{2\sqrt{3}}{9}|\beta|^{3/2} - \alpha(V)
  \le -\alpha(V)$ under $v = \kappa_c(\phi, \beta, V)$ and $\dot{V} = \phi - |\phi| - \alpha(V)
  \le -\alpha(V)$ under $v = \kappa_q(\phi, \beta, V)$.
- **Theorem 1** (`Papers.«arxiv-2404.00370».theorem_one_cardano_inverse_optimal`,
  `Papers.«arxiv-2404.00370».theorem_one_of_hasFDerivAt`,
  `Papers.«arxiv-2404.00370».theorem_one_pointwise_cubic_uniqueness`):
  For control systems admitting a CLF $V$ with depressed-cubic derivative
  $\dot{V}(u) = \phi(u) + \beta(u) v + v^3$, the scaled Cardano--Lyapunov feedback
  $\kappa_c^*(u) = m \kappa_c(\phi(u), \beta(u)/m^2, V(u))$ ($m \ge 2$) is continuous,
  vanishes at the origin, enforces $\dot{V} \le -\alpha(V)$ with $V(u(t)) \to 0$, and is the
  unique asymptotically stabilizing minimizer of $\mathcal{J}_c$ with minimum value $2m V(u(0))$.
- **Theorem 2** (`Papers.«arxiv-2404.00370».theorem_two_quadratic_inverse_optimal`,
  `Papers.«arxiv-2404.00370».theorem_two_of_hasFDerivAt`):
  For control systems admitting a CLF $V$ with quadratic derivative
  $\dot{V}(u) = \phi(u) + \beta(u) v - v^2$, both $\kappa_q^*(u) = m \kappa_q(\phi(u), \beta(u)/m,
  V(u))$ and $\beta(u) - \kappa_q^*(u)$ ($m \ge 2$) are continuous, vanish at the origin,
  enforce $\dot{V} \le -\alpha(V)$ with $V(u(t)) \to 0$, and minimize $\mathcal{J}_q$ with
  minimum value $2m V(u(0))$, with almost-everywhere characterization of all minimizers.
- **Remark 1 & Remark 2** (`Papers.«arxiv-2404.00370».remark_one_weights_and_state_costs`,
  `Papers.«arxiv-2404.00370».remark_two_meaningful_costs`):
  Origin degeneracy ($L_c(0) = L_q(0) = 0$, $R_c(0) = R_q(0) = +\infty$) and off-origin
  positivity/finiteness ($L_c(u), L_q(u) > 0$, $0 < R_c(u), R_q(u) < +\infty$ for $u \neq 0$),
  joint positive definiteness of the stage Lagrangians $\mathscr{L}_c, \mathscr{L}_q$ on
  $E \times \mathbb{R}$, infinite control penalty at zero state, and asymptotic vanishing
  $R_c(u), R_q(u) \to 0$ as $V(u) \to +\infty$.

## Main declarations

- `Papers.«arxiv-2404.00370».section_one_unscaled_stabilization`
- `Papers.«arxiv-2404.00370».theorem_one_cardano_inverse_optimal`
- `Papers.«arxiv-2404.00370».theorem_one_of_hasFDerivAt`
- `Papers.«arxiv-2404.00370».theorem_one_pointwise_cubic_uniqueness`
- `Papers.«arxiv-2404.00370».theorem_two_quadratic_inverse_optimal`
- `Papers.«arxiv-2404.00370».theorem_two_of_hasFDerivAt`
- `Papers.«arxiv-2404.00370».remark_one_weights_and_state_costs`
- `Papers.«arxiv-2404.00370».remark_two_meaningful_costs`

## Source correspondence

- `inverse_opt_V2.tex` (`arXiv:2404.00370v1`):
  - Section 1.1 (`\label{depressed_cubic}`, `\label{feedback}`--`\label{diff_eq_V}`)
  - `\label{thm1}`, `\label{kcstar}`--`\label{rc}`, Section 2.1
  - `\label{thm2}`, `\label{quadratic_vdot}`, `\label{kq}`--`\label{rq}`, Section 2.2
  - Remark 1 (lines 290--301) and Remark 2 items 1--3 (lines 303--329)
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2404_00370

private lemma clf_nonneg_of_pos {E : Type*} [Zero E] {V : E → ℝ}
    (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x) (x : E) : 0 ≤ V x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact le_of_eq hV0.symm
  · exact (hV_pos x hx).le

/-- **Section 1.1 unscaled Cardano--Lyapunov and quadratic CLF stabilization
(`\label{feedback}`--`\label{diff_eq_V}`)**: for any CLF `V ≥ 0` and `α ∈ ODE.IsClassKInf`, the
unscaled feedback laws `κ_c(φ, β, V)` and `κ_q(φ, β, V)` satisfy the exact closed-loop identities
`φ + β κ_c + κ_c ^ 3 = φ - |φ| - (2 * √3 / 9) * |β| ^ (3 / 2) - α(V) ≤ -α(V)` and
`φ + β κ_q - κ_q ^ 2 = φ - |φ| - α(V) ≤ -α(V)`. -/
theorem section_one_unscaled_stabilization {E : Type*} (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hV_nn : ∀ x, 0 ≤ V x) (hα : ODE.IsClassKInf α) (x : E) :
    (φ x + β x * Dynamics.cardanoLyapunovKappa (φ x) (β x) (V x) α +
        Dynamics.cardanoLyapunovKappa (φ x) (β x) (V x) α ^ 3 =
      φ x - |φ x| - (2 * √3 / 9) * |β x| ^ ((3 : ℝ) / 2) - α (V x) ∧
      φ x + β x * Dynamics.cardanoLyapunovKappa (φ x) (β x) (V x) α +
        Dynamics.cardanoLyapunovKappa (φ x) (β x) (V x) α ^ 3 ≤ -α (V x)) ∧
    (φ x + β x * Dynamics.quadLyapunovKappa (φ x) (β x) (V x) α -
        Dynamics.quadLyapunovKappa (φ x) (β x) (V x) α ^ 2 =
      φ x - |φ x| - α (V x) ∧
      φ x + β x * Dynamics.quadLyapunovKappa (φ x) (β x) (V x) α -
        Dynamics.quadLyapunovKappa (φ x) (β x) (V x) α ^ 2 ≤ -α (V x)) := by
  have hαx : 0 ≤ α (V x) := hα.isClassK.nonneg (hV_nn x)
  have hcub := Dynamics.cardanoLyapunovKappa_cubic_eq (φ := φ x) (β := β x) hαx
  rw [Dynamics.cardanoLyapunovQ_def] at hcub
  have hquad := Dynamics.quadLyapunovOptKappa_quad_eq
    (m := 1) (φ := φ x) (β := β x) zero_le_one hαx
  rw [Dynamics.quadLyapunovOptKappa_def, one_mul, div_one, Dynamics.quadLyapunovTheta_def] at hquad
  have h1 : φ x + β x * Dynamics.cardanoLyapunovKappa (φ x) (β x) (V x) α +
      Dynamics.cardanoLyapunovKappa (φ x) (β x) (V x) α ^ 3 =
      φ x - |φ x| - (2 * √3 / 9) * |β x| ^ ((3 : ℝ) / 2) - α (V x) := by linarith
  have h2 : φ x + β x * Dynamics.quadLyapunovKappa (φ x) (β x) (V x) α -
      Dynamics.quadLyapunovKappa (φ x) (β x) (V x) α ^ 2 =
      φ x - |φ x| - α (V x) := by linarith
  have hb : 0 ≤ (2 * √3 / 9) * |β x| ^ ((3 : ℝ) / 2) := by positivity
  exact ⟨⟨h1, by linarith [le_abs_self (φ x)]⟩, ⟨h2, by linarith [le_abs_self (φ x)]⟩⟩

/-- **Theorem 1 (`\label{thm1}`)**: For any control system admitting a CLF `V` whose time
derivative has the depressed cubic structure `V̇(u) = φ(u) + β(u) v + v ^ 3` with continuous `φ, β`
vanishing at `0`, `α ∈ ODE.IsClassKInf`, and `m ≥ 2`, the Cardano--Lyapunov controller
`κ_c*(u) = m * κ_c(φ(u), β(u) / m ^ 2, V(u))`:
1. achieves closed-loop dissipation `φ(x) + β(x) κ_c*(x) + κ_c*(x) ^ 3 ≤ -α(V(x))`;
2. is continuous on `E` and vanishes at `0`;
3. drives `V(u(t)) → 0` as `t → ∞` along every closed-loop CLF trajectory;
4. yields nonnegative state cost `L_c ≥ 0` and inverse control weight `R_c⁻¹ ≥ 0`; and
5. is the unique almost-everywhere asymptotically stabilizing minimizer of `cardanoCost` with
   minimum value `ENNReal.ofReal (2 * m * V (u 0))`. -/
theorem theorem_one_cardano_inverse_optimal
    {E : Type*} [TopologicalSpace E] [Zero E]
    (m : ℝ) (hm : 2 ≤ m) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hφ_cont : Continuous φ) (hβ_cont : Continuous β) (hφ0 : φ 0 = 0) (hβ0 : β 0 = 0)
    (hα : ODE.IsClassKInf α) (hV_cont : Continuous V) :
    (∀ x : E,
      φ x + β x * Dynamics.cardanoLyapunovOptKappa m (φ x) (β x) (V x) α +
        Dynamics.cardanoLyapunovOptKappa m (φ x) (β x) (V x) α ^ 3 ≤ -α (V x)) ∧
    Continuous (fun x ↦ Dynamics.cardanoLyapunovOptKappa m (φ x) (β x) (V x) α) ∧
    Dynamics.cardanoLyapunovOptKappa m (φ 0) (β 0) (V 0) α = 0 ∧
    (∀ {u : ℝ → E},
      Dynamics.IsCLFTrajectory V φ (fun x w ↦ β x * w + w ^ 3) u
        (fun t ↦ Dynamics.cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) →
      Tendsto (fun t ↦ V (u t)) atTop (𝓝 0)) ∧
    (∀ x : E,
      0 ≤ Dynamics.cardanoStateCost m (φ x) (β x) (V x) α ∧
        0 ≤ Dynamics.cardanoInvWeight m (φ x) (β x) (V x) α) ∧
    (∀ {u : ℝ → E} {v : ℝ → ℝ},
      Dynamics.IsCLFTrajectory V φ (fun x w ↦ β x * w + w ^ 3) u v →
      Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) →
      Measurable (fun t ↦ φ (u t)) →
      Measurable (fun t ↦ β (u t)) →
      Measurable v →
      Measurable (fun t ↦ α (V (u t))) →
      ENNReal.ofReal (2 * m * V (u 0)) ≤ Dynamics.cardanoCost m V φ β α u v ∧
        (Dynamics.cardanoCost m V φ β α u v = ENNReal.ofReal (2 * m * V (u 0)) ↔
          ∀ᵐ t ∂(volume.restrict (Ioi 0)),
            v t = Dynamics.cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α)) := by
  have hV_nn : ∀ x, 0 ≤ V x := clf_nonneg_of_pos hV0 hV_pos
  have hα_nn : ∀ r ≥ 0, 0 ≤ α r := fun _ hr ↦ hα.isClassK.nonneg hr
  have hα_cont : Continuous (α ∘ V) := by
    rw [continuous_iff_continuousAt]
    intro x
    have h1 : ContinuousWithinAt α (Ici 0) (V x) := hα.isClassK.continuousOn (V x) (hV_nn x)
    have h2 : Tendsto V (𝓝 x) (𝓝[Ici 0] (V x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hV_cont.continuousAt.tendsto) (Eventually.of_forall hV_nn)
    exact h1.tendsto.comp h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Dynamics.cardanoLyapunovOptKappa_dissipation_le hm (hα_nn (V x) (hV_nn x))
  · exact Dynamics.continuous_cardanoLyapunovOptKappa m hφ_cont hβ_cont hα_cont
  · rw [hφ0, hβ0, hV0, Dynamics.cardanoLyapunovOptKappa_zero m hα.isClassK.map_zero]
  · intro u htraj
    refine Dynamics.tendsto_zero_of_hasDerivAt_le_neg_classKInf
      (y' := fun t ↦ φ (u t) +
        (β (u t) * Dynamics.cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α +
          Dynamics.cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α ^ 3))
      hα htraj.1 (fun t _ ↦ hV_nn (u t)) htraj.2.1 fun t _ ↦ ?_
    simpa only [add_assoc] using
      Dynamics.cardanoLyapunovOptKappa_dissipation_le
        (φ := φ (u t)) (β := β (u t)) (vVal := V (u t)) hm (hα_nn _ (hV_nn (u t)))
  · intro x
    exact ⟨Dynamics.cardanoStateCost_nonneg hm (hα_nn (V x) (hV_nn x)),
      Dynamics.cardanoInvWeight_nonneg m (hα_nn (V x) (hV_nn x))⟩
  · intro u v htraj hlim hmφ hmβ hmv hmαV
    exact ⟨(Dynamics.cardanoCost_minimal m V φ β α hm hV_nn hα_nn htraj hlim
        hmφ hmβ hmv hmαV).1,
      Dynamics.cardanoCost_eq_iff_ae_eq m V φ β α hm hV_pos hV_nn hβ0 hα htraj hlim
        hmφ hmβ hmv hmαV⟩

/-- **Theorem 1 for Fréchet-differentiable control systems `u'(t) = f (u t) (v t)`**:
any continuous closed-loop state curve solving `u'(t) = f (u t) (κ_c*(u t))` with
`DV x (f x w) = φ x + β x * w + w ^ 3` converges in Lyapunov value `V (u t) → 0` and attains the
exact minimum cost `ENNReal.ofReal (2 * m * V (u 0))`. -/
theorem theorem_one_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) (hm : 2 ≤ m) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (f : E → ℝ → E) (DV : E → E →L[ℝ] ℝ)
    (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hV_deriv : ∀ x, HasFDerivAt V (DV x) x)
    (hlie : ∀ x w, DV x (f x w) = φ x + β x * w + w ^ 3)
    (hφ_cont : Continuous φ) (hβ_cont : Continuous β) (hφ0 : φ 0 = 0) (hβ0 : β 0 = 0)
    (hα : ODE.IsClassKInf α)
    {u : ℝ → E} (hu_cont : Continuous u)
    (hu_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt u
        (f (u t) (Dynamics.cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α)) t) :
    Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) ∧
      Dynamics.cardanoCost m V φ β α u
        (fun t ↦ Dynamics.cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) =
        ENNReal.ofReal (2 * m * V (u 0)) := by
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV_deriv x).continuousAt
  have hthm := theorem_one_cardano_inverse_optimal m hm V φ β α hV0 hV_pos
    hφ_cont hβ_cont hφ0 hβ0 hα hV_cont
  set fb : E → ℝ := fun x ↦ Dynamics.cardanoLyapunovOptKappa m (φ x) (β x) (V x) α
  have hfb_cont : Continuous fb := hthm.2.1
  have hp_cont : Continuous (fun p : E × ℝ ↦ β p.1 * p.2 + p.2 ^ 3) :=
    ((hβ_cont.comp continuous_fst).mul continuous_snd).add (continuous_snd.pow 3)
  have htraj : Dynamics.IsCLFTrajectory V φ (fun x w ↦ β x * w + w ^ 3) u (fb ∘ u) :=
    Dynamics.IsCLFTrajectory.of_hasFDerivAt hV_deriv
      (fun x w ↦ (hlie x w).trans (add_assoc _ _ _)) hφ_cont hp_cont
      hu_cont.continuousOn (hfb_cont.comp hu_cont).continuousOn hu_deriv
  have hlim : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) := hthm.2.2.2.1 htraj
  have hmφ : Measurable (fun t ↦ φ (u t)) := (hφ_cont.comp hu_cont).measurable
  have hmβ : Measurable (fun t ↦ β (u t)) := (hβ_cont.comp hu_cont).measurable
  have hmv : Measurable (fb ∘ u) := (hfb_cont.comp hu_cont).measurable
  have hmαV : Measurable (fun t ↦ α (V (u t))) := by
    have hV_nn : ∀ x, 0 ≤ V x := clf_nonneg_of_pos hV0 hV_pos
    have hα_cont : Continuous (fun t ↦ α (V (u t))) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (hα.isClassK.continuousOn (V (u t)) (hV_nn (u t))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hV_cont.comp hu_cont).continuousAt.tendsto (Eventually.of_forall fun s ↦ hV_nn (u s)))
    exact hα_cont.measurable
  have hopt := (hthm.2.2.2.2.2 htraj hlim hmφ hmβ hmv hmαV).2.mpr
    (Eventually.of_forall fun _ ↦ rfl)
  exact ⟨hlim, hopt⟩

/-- **Pointwise depressed-cubic uniqueness (Section 2.1.2)**: at every state `x : E`, the
depressed cubic equation `v ^ 3 + β(x) v - β(x) κ_c*(x) - κ_c*(x) ^ 3 = 0` admits
`v = κ_c*(x)` as its unique real solution. -/
theorem theorem_one_pointwise_cubic_uniqueness
    {E : Type*} [Zero E] (m : ℝ) (hm : 2 ≤ m) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x) (hβ0 : β 0 = 0) (hα : ODE.IsClassKInf α)
    (x : E) (v : ℝ) :
    v ^ 3 + β x * v -
        β x * Dynamics.cardanoLyapunovOptKappa m (φ x) (β x) (V x) α -
        Dynamics.cardanoLyapunovOptKappa m (φ x) (β x) (V x) α ^ 3 = 0 ↔
      v = Dynamics.cardanoLyapunovOptKappa m (φ x) (β x) (V x) α := by
  have hV_nn : ∀ y, 0 ≤ V y := clf_nonneg_of_pos hV0 hV_pos
  have hpos : 0 < α (V x) ∨ β x = 0 := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact Or.inr hβ0
    · exact Or.inl (hα.isClassK.pos (hV_pos x hx))
  exact Dynamics.depressedCubic_cardano_eq_zero_iff hm
    (hα.isClassK.nonneg (hV_nn x)) hpos v

/-- **Theorem 2 (`\label{thm2}`)**: For any control system admitting a CLF `V` whose time
derivative has the quadratic structure `V̇(u) = φ(u) + β(u) v - v ^ 2` with continuous `φ, β`
vanishing at `0`, `α ∈ ODE.IsClassKInf`, and `m ≥ 2`, both feedback laws
`κ_q*(u) = m * κ_q(φ(u), β(u) / m, V(u))` and `β(u) - κ_q*(u)`:
1. achieve closed-loop dissipation `φ(x) + β(x) v - v ^ 2 ≤ -α(V(x))`;
2. are continuous on `E` and vanish at `0`;
3. drive `V(u(t)) → 0` as `t → ∞` along every closed-loop CLF trajectory; and
4. minimize `quadCost` with common minimum value `ENNReal.ofReal (2 * m * V (u 0))`, and an
   asymptotically stabilizing CLF trajectory `(u, v)` attains this minimum if and only if
   `v(t) ∈ {κ_q*(u(t)), β(u(t)) - κ_q*(u(t))}` almost everywhere on `(0, ∞)`. -/
theorem theorem_two_quadratic_inverse_optimal
    {E : Type*} [TopologicalSpace E] [Zero E]
    (m : ℝ) (hm : 2 ≤ m) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hφ_cont : Continuous φ) (hβ_cont : Continuous β) (hφ0 : φ 0 = 0) (hβ0 : β 0 = 0)
    (hα : ODE.IsClassKInf α) (hV_cont : Continuous V) :
    (∀ x : E,
      φ x + β x * Dynamics.quadLyapunovOptKappa m (φ x) (β x) (V x) α -
        Dynamics.quadLyapunovOptKappa m (φ x) (β x) (V x) α ^ 2 ≤ -α (V x)) ∧
    (∀ x : E,
      φ x + β x * Dynamics.quadLyapunovDualKappa m (φ x) (β x) (V x) α -
        Dynamics.quadLyapunovDualKappa m (φ x) (β x) (V x) α ^ 2 ≤ -α (V x)) ∧
    Continuous (fun x ↦ Dynamics.quadLyapunovOptKappa m (φ x) (β x) (V x) α) ∧
    Continuous (fun x ↦ Dynamics.quadLyapunovDualKappa m (φ x) (β x) (V x) α) ∧
    Dynamics.quadLyapunovOptKappa m (φ 0) (β 0) (V 0) α = 0 ∧
    Dynamics.quadLyapunovDualKappa m (φ 0) (β 0) (V 0) α = 0 ∧
    (∀ {u : ℝ → E},
      Dynamics.IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u
        (fun t ↦ Dynamics.quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) →
      Tendsto (fun t ↦ V (u t)) atTop (𝓝 0)) ∧
    (∀ {u : ℝ → E},
      Dynamics.IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u
        (fun t ↦ Dynamics.quadLyapunovDualKappa m (φ (u t)) (β (u t)) (V (u t)) α) →
      Tendsto (fun t ↦ V (u t)) atTop (𝓝 0)) ∧
    (∀ {u : ℝ → E} {v : ℝ → ℝ},
      Dynamics.IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u v →
      Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) →
      Measurable (fun t ↦ φ (u t)) →
      Measurable (fun t ↦ β (u t)) →
      Measurable v →
      Measurable (fun t ↦ α (V (u t))) →
      ENNReal.ofReal (2 * m * V (u 0)) ≤ Dynamics.quadCost m V φ β α u v ∧
        (Dynamics.quadCost m V φ β α u v = ENNReal.ofReal (2 * m * V (u 0)) ↔
          ∀ᵐ t ∂(volume.restrict (Ioi 0)),
            v t = Dynamics.quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α ∨
              v t = Dynamics.quadLyapunovDualKappa m (φ (u t)) (β (u t)) (V (u t)) α)) := by
  have hm_pos : 0 < m := by linarith
  have hV_nn : ∀ x, 0 ≤ V x := clf_nonneg_of_pos hV0 hV_pos
  have hα_nn : ∀ r ≥ 0, 0 ≤ α r := fun _ hr ↦ hα.isClassK.nonneg hr
  have hα_cont : Continuous (α ∘ V) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hα.isClassK.continuousOn (V x) (hV_nn x)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hV_cont.continuousAt.tendsto (Eventually.of_forall hV_nn))
  have hopt_cont : Continuous (fun x ↦ Dynamics.quadLyapunovOptKappa m (φ x) (β x) (V x) α) := by
    have heq : (fun x ↦ Dynamics.quadLyapunovOptKappa m (φ x) (β x) (V x) α) =
        fun x ↦ (β x + √(β x ^ 2 + 4 * m ^ 2 * (|φ x| + α (V x)))) / 2 :=
      funext fun x ↦ Dynamics.quadLyapunovOptKappa_eq hm_pos
    rw [heq]
    exact (hβ_cont.add (((hβ_cont.pow 2).add
      (continuous_const.mul (hφ_cont.abs.add hα_cont))).sqrt)).div_const 2
  have hdual_cont :
      Continuous (fun x ↦ Dynamics.quadLyapunovDualKappa m (φ x) (β x) (V x) α) := by
    simp only [Dynamics.quadLyapunovDualKappa_def]
    exact hβ_cont.sub hopt_cont
  have hopt0 : Dynamics.quadLyapunovOptKappa m (φ 0) (β 0) (V 0) α = 0 := by
    rw [hφ0, hβ0, hV0, Dynamics.quadLyapunovOptKappa_eq hm_pos, Dynamics.quadLyapunovTheta_def,
      hα.isClassK.map_zero]
    simp
  have hdual0 : Dynamics.quadLyapunovDualKappa m (φ 0) (β 0) (V 0) α = 0 := by
    rw [Dynamics.quadLyapunovDualKappa_def, hopt0, hβ0, sub_zero]
  refine ⟨?_, ?_, hopt_cont, hdual_cont, hopt0, hdual0, ?_, ?_, ?_⟩
  · intro x
    exact Dynamics.quad_dissipation_le_of_quad_eq hm (hα_nn _ (hV_nn x))
      (Dynamics.quadLyapunovOptKappa_quad_eq hm_pos.le (hα_nn _ (hV_nn x)))
  · intro x
    exact Dynamics.quad_dissipation_le_of_quad_eq hm (hα_nn _ (hV_nn x))
      (Dynamics.quadLyapunovDualKappa_quad_eq hm_pos.le (hα_nn _ (hV_nn x)))
  · intro u htraj
    exact Dynamics.tendsto_zero_of_hasDerivAt_le_neg_classKInf
      (y' := fun t ↦ φ (u t) +
        (β (u t) * Dynamics.quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α -
          Dynamics.quadLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α ^ 2))
      hα htraj.1 (fun t _ ↦ hV_nn (u t)) htraj.2.1 fun t _ ↦
        (add_sub_assoc _ _ _).symm.trans_le
          (Dynamics.quad_dissipation_le_of_quad_eq hm (hα_nn _ (hV_nn (u t)))
            (Dynamics.quadLyapunovOptKappa_quad_eq (φ := φ (u t)) (β := β (u t))
              hm_pos.le (hα_nn _ (hV_nn (u t)))))
  · intro u htraj
    exact Dynamics.tendsto_zero_of_hasDerivAt_le_neg_classKInf
      (y' := fun t ↦ φ (u t) +
        (β (u t) * Dynamics.quadLyapunovDualKappa m (φ (u t)) (β (u t)) (V (u t)) α -
          Dynamics.quadLyapunovDualKappa m (φ (u t)) (β (u t)) (V (u t)) α ^ 2))
      hα htraj.1 (fun t _ ↦ hV_nn (u t)) htraj.2.1 fun t _ ↦
        (add_sub_assoc _ _ _).symm.trans_le
          (Dynamics.quad_dissipation_le_of_quad_eq hm (hα_nn _ (hV_nn (u t)))
            (Dynamics.quadLyapunovDualKappa_quad_eq (φ := φ (u t)) (β := β (u t))
              hm_pos.le (hα_nn _ (hV_nn (u t)))))
  · intro u v htraj hlim hmφ hmβ hmv hmαV
    exact ⟨(Dynamics.quadCost_minimal m V φ β α hm hV_nn hα_nn htraj hlim
        hmφ hmβ hmv hmαV).1,
      Dynamics.quadCost_eq_iff_ae_mem m V φ β α hm hV_nn hα_nn htraj hlim
        hmφ hmβ hmv hmαV⟩

/-- **Theorem 2 for Fréchet-differentiable control systems `u'(t) = f (u t) (v t)`**:
any continuous closed-loop state curve driven by either `κ_q*` or `β - κ_q*` with
`DV x (f x w) = φ x + β x * w - w ^ 2` converges in Lyapunov value `V (u t) → 0` and attains the
minimum cost `ENNReal.ofReal (2 * m * V (u 0))`. -/
theorem theorem_two_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) (hm : 2 ≤ m) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (f : E → ℝ → E) (DV : E → E →L[ℝ] ℝ)
    (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hV_deriv : ∀ x, HasFDerivAt V (DV x) x)
    (hlie : ∀ x w, DV x (f x w) = φ x + β x * w - w ^ 2)
    (hφ_cont : Continuous φ) (hβ_cont : Continuous β) (hφ0 : φ 0 = 0) (hβ0 : β 0 = 0)
    (hα : ODE.IsClassKInf α) (sel : E → ℝ)
    (hsel : ∀ x,
      sel x = Dynamics.quadLyapunovOptKappa m (φ x) (β x) (V x) α ∨
        sel x = Dynamics.quadLyapunovDualKappa m (φ x) (β x) (V x) α)
    {u : ℝ → E} (hu_cont : Continuous u) (hsel_cont : Continuous (sel ∘ u))
    (hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (f (u t) (sel (u t))) t) :
    sel 0 = 0 ∧
      Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) ∧
      Dynamics.quadCost m V φ β α u (sel ∘ u) = ENNReal.ofReal (2 * m * V (u 0)) := by
  have hm_pos : 0 < m := by linarith
  have hV_nn : ∀ x, 0 ≤ V x := clf_nonneg_of_pos hV0 hV_pos
  have hα_nn : ∀ r ≥ 0, 0 ≤ α r := fun _ hr ↦ hα.isClassK.nonneg hr
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV_deriv x).continuousAt
  have hopt0 : Dynamics.quadLyapunovOptKappa m (φ 0) (β 0) (V 0) α = 0 := by
    rw [hφ0, hβ0, hV0, Dynamics.quadLyapunovOptKappa_eq hm_pos, Dynamics.quadLyapunovTheta_def,
      hα.isClassK.map_zero]
    simp
  have hsel0 : sel 0 = 0 := by
    rcases hsel 0 with h | h
    · exact h.trans hopt0
    · rw [h, Dynamics.quadLyapunovDualKappa_def, hopt0, hβ0, sub_zero]
  have hp_cont : Continuous (fun p : E × ℝ ↦ β p.1 * p.2 - p.2 ^ 2) :=
    ((hβ_cont.comp continuous_fst).mul continuous_snd).sub (continuous_snd.pow 2)
  have htraj : Dynamics.IsCLFTrajectory V φ (fun x w ↦ β x * w - w ^ 2) u (sel ∘ u) :=
    Dynamics.IsCLFTrajectory.of_hasFDerivAt hV_deriv
      (fun x w ↦ (hlie x w).trans (add_sub_assoc _ _ _)) hφ_cont hp_cont
      hu_cont.continuousOn hsel_cont.continuousOn hu_deriv
  have hlim : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0) := by
    refine Dynamics.tendsto_zero_of_hasDerivAt_le_neg_classKInf
      (y' := fun t ↦ φ (u t) + (β (u t) * (sel ∘ u) t - (sel ∘ u) t ^ 2))
      hα htraj.1 (fun t _ ↦ hV_nn (u t)) htraj.2.1 fun t _ ↦ ?_
    rcases hsel (u t) with h1 | h2
    · rw [Function.comp_apply, h1]
      exact (add_sub_assoc _ _ _).symm.trans_le
        (Dynamics.quad_dissipation_le_of_quad_eq hm (hα_nn _ (hV_nn (u t)))
          (Dynamics.quadLyapunovOptKappa_quad_eq (φ := φ (u t)) (β := β (u t))
            hm_pos.le (hα_nn _ (hV_nn (u t)))))
    · rw [Function.comp_apply, h2]
      exact (add_sub_assoc _ _ _).symm.trans_le
        (Dynamics.quad_dissipation_le_of_quad_eq hm (hα_nn _ (hV_nn (u t)))
          (Dynamics.quadLyapunovDualKappa_quad_eq (φ := φ (u t)) (β := β (u t))
            hm_pos.le (hα_nn _ (hV_nn (u t)))))
  have hmφ : Measurable (fun t ↦ φ (u t)) := (hφ_cont.comp hu_cont).measurable
  have hmβ : Measurable (fun t ↦ β (u t)) := (hβ_cont.comp hu_cont).measurable
  have hmαV : Measurable (fun t ↦ α (V (u t))) := by
    have hα_cont : Continuous (fun t ↦ α (V (u t))) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (hα.isClassK.continuousOn (V (u t)) (hV_nn (u t))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hV_cont.comp hu_cont).continuousAt.tendsto (Eventually.of_forall fun s ↦ hV_nn (u s)))
    exact hα_cont.measurable
  have hopt := (Dynamics.quadCost_minimal m V φ β α hm hV_nn hα_nn htraj hlim
    hmφ hmβ hsel_cont.measurable hmαV).2 fun t _ ↦ hsel (u t)
  exact ⟨hsel0, hlim, hopt⟩

/-- **Remark 1**: Along any CLF `(V, φ, β)` with `V 0 = 0`, `∀ x ≠ 0, 0 < V x`, `φ 0 = 0`,
`β 0 = 0`, `α ∈ ODE.IsClassKInf`, and `m ≥ 2`:
- at the origin `x = 0`, `L_c(0) = L_q(0) = 0` and `R_c(0) = R_q(0) = ⊤`;
- away from the origin (`x ≠ 0`), `L_c(x) > 0`, `L_q(x) > 0`, `0 < R_c(x) < ⊤`, and
  `0 < R_q(x) < ⊤`. -/
theorem remark_one_weights_and_state_costs
    {E : Type*} [Zero E] (m : ℝ) (hm : 2 ≤ m) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x) (hφ0 : φ 0 = 0) (hβ0 : β 0 = 0)
    (hα : ODE.IsClassKInf α) :
    Dynamics.cardanoStateCost m (φ 0) (β 0) (V 0) α = 0 ∧
      Dynamics.invNonneg (Dynamics.cardanoInvWeight m (φ 0) (β 0) (V 0) α) = ⊤ ∧
      Dynamics.quadStateCost m (φ 0) (V 0) α = 0 ∧
      Dynamics.invNonneg (Dynamics.quadInvWeight m (φ 0) (V 0) α) = ⊤ ∧
      ∀ x ≠ 0,
        0 < Dynamics.cardanoStateCost m (φ x) (β x) (V x) α ∧
        0 < Dynamics.invNonneg (Dynamics.cardanoInvWeight m (φ x) (β x) (V x) α) ∧
        Dynamics.invNonneg (Dynamics.cardanoInvWeight m (φ x) (β x) (V x) α) < ⊤ ∧
        0 < Dynamics.quadStateCost m (φ x) (V x) α ∧
        0 < Dynamics.invNonneg (Dynamics.quadInvWeight m (φ x) (V x) α) ∧
        Dynamics.invNonneg (Dynamics.quadInvWeight m (φ x) (V x) α) < ⊤ := by
  have hα0 : α 0 = 0 := hα.isClassK.map_zero
  have hLc0 : Dynamics.cardanoStateCost m (φ 0) (β 0) (V 0) α = 0 := by
    simp [Dynamics.cardanoStateCost_def, Dynamics.cardanoInvWeight_def,
      Dynamics.cardanoLyapunovQ_def, hφ0, hβ0, hV0, hα0]
  have hRc0 : Dynamics.invNonneg (Dynamics.cardanoInvWeight m (φ 0) (β 0) (V 0) α) = ⊤ := by
    simp [Dynamics.cardanoInvWeight_def, Dynamics.cardanoLyapunovQ_def, hφ0, hβ0, hV0, hα0]
  have hLq0 : Dynamics.quadStateCost m (φ 0) (V 0) α = 0 := by
    simp [Dynamics.quadStateCost_def, Dynamics.quadInvWeight_def,
      Dynamics.quadLyapunovTheta_def, hφ0, hV0, hα0]
  have hRq0 : Dynamics.invNonneg (Dynamics.quadInvWeight m (φ 0) (V 0) α) = ⊤ := by
    simp [Dynamics.quadInvWeight_def, Dynamics.quadLyapunovTheta_def, hφ0, hV0, hα0]
  refine ⟨hLc0, hRc0, hLq0, hRq0, fun x hx ↦ ?_⟩
  have hαx : 0 < α (V x) := hα.isClassK.pos (hV_pos x hx)
  obtain ⟨hLc_pos, hRcinv_pos⟩ := Dynamics.cardanoStateCost_pos_of_pos hm hαx
  obtain ⟨hLq_pos, hRqinv_pos⟩ := Dynamics.quadStateCost_pos_of_pos hm hαx
  exact ⟨hLc_pos, Dynamics.invNonneg_pos _, Dynamics.invNonneg_lt_top_iff.mpr hRcinv_pos,
    hLq_pos, Dynamics.invNonneg_pos _, Dynamics.invNonneg_lt_top_iff.mpr hRqinv_pos⟩

/-- **Remark 2 (all 3 items)**:
1. The stage Lagrangians `cardanoStageCost` (`L_c`) and `quadStageCost` (`L_q`) are positive
   definite on `E × ℝ`: both vanish at `(0, 0)` and are strictly positive for all `(x, v) ≠ (0, 0)`.
2. At zero state `x = 0` and nonzero control `v ≠ 0`, both Lagrangians incur infinite penalty
   `⊤`, while at nonzero state `x ≠ 0` and zero control `v = 0`, both remain strictly positive.
3. As `V(u) → +∞` (in particular as `‖u‖ → +∞` when `V` is radially unbounded), the control
   weights `R_c(u)` and `R_q(u)` converge to `0` in `ℝ≥0∞`. -/
theorem remark_two_meaningful_costs
    {E : Type*} [Zero E]
    (m : ℝ) (hm : 2 ≤ m) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x) (hφ0 : φ 0 = 0) (hβ0 : β 0 = 0)
    (hα : ODE.IsClassKInf α) :
    Dynamics.cardanoStageCost m (φ 0) (β 0) (V 0) α 0 = 0 ∧
      Dynamics.quadStageCost m (φ 0) (β 0) (V 0) α 0 = 0 ∧
      (∀ (x : E) (v : ℝ), (x, v) ≠ (0, 0) →
        0 < Dynamics.cardanoStageCost m (φ x) (β x) (V x) α v ∧
        0 < Dynamics.quadStageCost m (φ x) (β x) (V x) α v) ∧
      (∀ v : ℝ, v ≠ 0 →
        Dynamics.cardanoStageCost m (φ 0) (β 0) (V 0) α v = ⊤ ∧
        Dynamics.quadStageCost m (φ 0) (β 0) (V 0) α v = ⊤) ∧
      (∀ x : E, x ≠ 0 →
        0 < Dynamics.cardanoStageCost m (φ x) (β x) (V x) α 0 ∧
        0 < Dynamics.quadStageCost m (φ x) (β x) (V x) α 0) ∧
      (∀ {ι : Type*} {l : Filter ι} (u : ι → E),
        Tendsto (fun i ↦ V (u i)) l atTop →
        Tendsto (fun i ↦
          Dynamics.invNonneg (Dynamics.cardanoInvWeight m (φ (u i)) (β (u i)) (V (u i)) α)) l
          (𝓝 0) ∧
        Tendsto (fun i ↦
          Dynamics.invNonneg (Dynamics.quadInvWeight m (φ (u i)) (V (u i)) α)) l (𝓝 0)) := by
  have hm_pos : 0 < m := by linarith
  have hα0 : α 0 = 0 := hα.isClassK.map_zero
  have hV_nn : ∀ x, 0 ≤ V x := clf_nonneg_of_pos hV0 hV_pos
  have hzero_c : Dynamics.cardanoStageCost m (φ 0) (β 0) (V 0) α 0 = 0 := by
    rw [hφ0, hβ0, hV0]
    exact Dynamics.cardanoStageCost_zero m hα0
  have hzero_q : Dynamics.quadStageCost m (φ 0) (β 0) (V 0) α 0 = 0 := by
    rw [hφ0, hβ0, hV0]
    exact Dynamics.quadStageCost_zero m hα0
  have hpos_ne : ∀ (x : E) (v : ℝ), (x, v) ≠ (0, 0) →
      0 < Dynamics.cardanoStageCost m (φ x) (β x) (V x) α v ∧
      0 < Dynamics.quadStageCost m (φ x) (β x) (V x) α v := by
    intro x v hne
    rcases eq_or_ne x 0 with rfl | hx
    · have hv : v ≠ 0 := fun hv0 ↦ hne (Prod.ext rfl hv0)
      rw [hφ0, hβ0, hV0]
      exact ⟨Dynamics.cardanoStageCost_pos_of_ne hm (le_of_eq hα0.symm)
          (Or.inr (Or.inr (Or.inr hv))),
        Dynamics.quadStageCost_pos_of_ne hm (le_of_eq hα0.symm) (Or.inr (Or.inr ⟨rfl, hv⟩))⟩
    · have hαx : 0 < α (V x) := hα.isClassK.pos (hV_pos x hx)
      exact ⟨Dynamics.cardanoStageCost_pos_of_ne hm hαx.le (Or.inl hαx),
        Dynamics.quadStageCost_pos_of_ne hm hαx.le (Or.inl hαx)⟩
  have hinf_v : ∀ v : ℝ, v ≠ 0 →
      Dynamics.cardanoStageCost m (φ 0) (β 0) (V 0) α v = ⊤ ∧
      Dynamics.quadStageCost m (φ 0) (β 0) (V 0) α v = ⊤ := by
    intro v hv
    rw [hφ0, hβ0, hV0]
    exact ⟨Dynamics.cardanoStageCost_zero_state m hα0 hv,
      Dynamics.quadStageCost_zero_state m hα0 hv⟩
  have hpos_x : ∀ x : E, x ≠ 0 →
      0 < Dynamics.cardanoStageCost m (φ x) (β x) (V x) α 0 ∧
      0 < Dynamics.quadStageCost m (φ x) (β x) (V x) α 0 := by
    intro x hx
    exact hpos_ne x 0 fun h ↦ hx (Prod.ext_iff.mp h).1
  refine ⟨hzero_c, hzero_q, hpos_ne, hinf_v, hpos_x, fun u hV ↦ ?_⟩
  exact ⟨Dynamics.tendsto_invNonneg_cardanoInvWeight_atTop m hm_pos.ne'
      (fun i ↦ φ (u i)) (fun i ↦ β (u i)) (fun i ↦ V (u i)) hα hV,
    Dynamics.tendsto_invNonneg_quadInvWeight_atTop m hm_pos
      (fun i ↦ φ (u i)) (fun i ↦ V (u i)) hα hV⟩

end Papers.arxiv_2404_00370
