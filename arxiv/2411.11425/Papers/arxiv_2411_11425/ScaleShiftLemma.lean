module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scale-Shift Functional Equations and Separable Homogeneous Kernels

Functional-equation machinery for characterizing ordered Dirichlet densities via joint scale and
shift invariance (`arXiv:2411.11425v1`, Section 5) under standard Lean axioms:

1. **Positive-half-line Cauchy functional equations**: continuous strictly positive solutions on
   $(0, \infty)$ to $\widehat{\lambda}(\alpha + \beta) = \widehat{\lambda}(\alpha)
   \widehat{\lambda}(\beta)$ have the exponential form $\widehat{\lambda}(\gamma) = e^{u\gamma}$,
   and continuous strictly positive solutions on $(0, \infty)$ to
   $\widetilde{\lambda}(\alpha \beta) = \widetilde{\lambda}(\alpha)\widetilde{\lambda}(\beta)$ have
   the power form $\widetilde{\lambda}(\gamma) = \gamma^\sigma$.
2. **Symmetric scale- and shift-covariant kernels**: every continuous symmetric function
   $\phi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ scaling by $\widetilde{\lambda}(\gamma)$ and
   shifting by $\widehat{\lambda}(\gamma)$ for $\gamma > 0$ has the form
   $\phi(x, y) = t |x - y|^\sigma$, and when $\phi$ is not identically zero one necessarily has
   $t \neq 0$, $\sigma \ge 0$, $\widetilde{\lambda}(\gamma) = \gamma^\sigma$, and
   $\widehat{\lambda}(\gamma) = 1$ (whereas for $\phi = 0$ the multipliers $\widetilde{\lambda}$ and
   $\widehat{\lambda}$ are unconstrained positive continuous functions).
3. **Homogeneous separable kernels on $(0, \infty)^2$**: every function
   $D : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfying additive separability
   $D(u_1, v_1) - D(u_1, v_2) = D(u_2, v_1) - D(u_2, v_2)$ and degree-$(-1)$ homogeneity
   $D(u, v) = \gamma D(\gamma u, \gamma v)$ on $(0, \infty)$ has the reciprocal-difference form
   $D(u, v) = \sigma_1 / u - \sigma_2 / v$.

## Main declarations

* `Papers.arxiv_2411_11425.continuousOn_add_pos_eq_exp`: exponential classification of positive
  continuous additive-to-multiplicative maps on $(0, \infty)$.
* `Papers.arxiv_2411_11425.continuousOn_mul_pos_eq_rpow`: power classification of positive
  continuous multiplicative maps on $(0, \infty)$.
* `Papers.arxiv_2411_11425.eq_mul_abs_sub_rpow_and_multipliers_of_scale_shift`: sharp
  classification of non-identically-zero continuous symmetric scale- and shift-covariant kernels
  together with their multiplier functions $\widetilde{\lambda}(\gamma) = \gamma^\sigma$
  ($\sigma \ge 0$) and $\widehat{\lambda}(\gamma) = 1$.
* `Papers.arxiv_2411_11425.eq_mul_abs_sub_rpow_of_scale_shift`: unconditional representation
  $\phi(x, y) = t |x - y|^\sigma$ for continuous symmetric scale- and shift-covariant kernels.
* `Papers.arxiv_2411_11425.exists_zero_scale_shift_nontrivial_multipliers`: concrete witness
  showing that when $\phi = 0$, the multiplier conclusions
  $\widetilde{\lambda}(\gamma) = \gamma^\sigma$ and $\widehat{\lambda} = 1$ need not hold.
* `Papers.arxiv_2411_11425.separable_homogeneous_eq_inv_sub_inv`: algebraic classification
  $D(u, v) = \sigma_1 / u - \sigma_2 / v$ of additively separable degree-$(-1)$ homogeneous kernels
  on $(0, \infty)^2$.

## Source correspondence

* Section 5, Equation `\label{eq:tilde_hat_restrictions}` (`main.tex`, lines 1207–1213):
  `Papers.arxiv_2411_11425.continuousOn_add_pos_eq_exp`,
  `Papers.arxiv_2411_11425.continuousOn_mul_pos_eq_rpow`.
* Section 5, Lemma 5.2 (`\label{lemma:invariance_restriction}`, `main.tex`, lines 1168–1236):
  `Papers.arxiv_2411_11425.eq_mul_abs_sub_rpow_of_scale_shift`,
  `Papers.arxiv_2411_11425.eq_mul_abs_sub_rpow_and_multipliers_of_scale_shift`,
  `Papers.arxiv_2411_11425.exists_zero_scale_shift_nontrivial_multipliers`.
* Section 5, Theorem 5.3 (`\label{thm:only_dirichlet}`, `main.tex`, lines 1238–1384, algebraic
  kernel step): `Papers.arxiv_2411_11425.separable_homogeneous_eq_inv_sub_inv`.

## Source notes

* In Lemma 5.2 (`\label{lemma:invariance_restriction}`, `arXiv:2411.11425v1`, lines 1170 and 1186),
  the domain of $\phi$ is written $\mathbb{R}^2 \times \mathbb{R}^2 \to \mathbb{R}$ for a function
  of two real arguments $(x, y) \in \mathbb{R} \times \mathbb{R}$, and the secondary conclusion
  $\widetilde{\lambda}(\gamma) = \gamma^\sigma$ and $\widehat{\lambda} = 1$ requires $\phi$ not to
  be identically zero (`Papers.arxiv_2411_11425.exists_zero_scale_shift_nontrivial_multipliers`
  and `Papers.arxiv_2411_11425.eq_mul_abs_sub_rpow_and_multipliers_of_scale_shift`). See
  `Papers/arxiv_2411_11425/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2411_11425

/-- Every continuous strictly positive function on $(0, \infty)$ converting addition into
multiplication has the exponential form $\gamma \mapsto \exp(u \gamma)$ on $(0, \infty)$ for some
$u \in \mathbb{R}$. -/
theorem continuousOn_add_pos_eq_exp {lamHat : ℝ → ℝ}
    (hcont : ContinuousOn lamHat (Set.Ioi 0))
    (hpos : ∀ γ > 0, 0 < lamHat γ)
    (hadd : ∀ α > 0, ∀ β > 0, lamHat (α + β) = lamHat α * lamHat β) :
    ∃ u : ℝ, ∀ γ > 0, lamHat γ = Real.exp (u * γ) := by
  let f : ℝ → ℝ := fun γ ↦ Real.log (lamHat γ)
  have hf_cont : ContinuousOn f (Set.Ioi 0) :=
    hcont.log fun γ hγ ↦ (hpos γ hγ).ne'
  have hf_add : ∀ α > 0, ∀ β > 0, f (α + β) = f α + f β := by
    intro α hα β hβ
    dsimp [f]
    rw [hadd α hα β hβ, Real.log_mul (hpos α hα).ne' (hpos β hβ).ne']
  let a : ℝ → ℝ := fun x ↦ max x 0 + 1
  let b : ℝ → ℝ := fun x ↦ max (-x) 0 + 1
  have ha_pos : ∀ x : ℝ, 0 < a x := fun x ↦ by
    have h0 : 0 ≤ max x 0 := le_max_right x 0
    linarith
  have hb_pos : ∀ x : ℝ, 0 < b x := fun x ↦ by
    have h0 : 0 ≤ max (-x) 0 := le_max_right (-x) 0
    linarith
  have hab_sub : ∀ x : ℝ, a x - b x = x := fun x ↦ by
    dsimp [a, b]
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      ring
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
      ring
  let L : ℝ → ℝ := fun x ↦ f (a x) - f (b x)
  have ha_cont : Continuous a := (continuous_id.max continuous_const).add continuous_const
  have hb_cont : Continuous b := (continuous_neg.max continuous_const).add continuous_const
  have hL_cont : Continuous L :=
    (hf_cont.comp_continuous ha_cont ha_pos).sub (hf_cont.comp_continuous hb_cont hb_pos)
  have hL_zero : L 0 = 0 := by
    dsimp [L, a, b]
    simp
  have hL_add : ∀ x y : ℝ, L (x + y) = L x + L y := by
    intro x y
    have hsum : a (x + y) + b x + b y = b (x + y) + a x + a y := by
      linarith [hab_sub (x + y), hab_sub x, hab_sub y]
    have h1 : f (a (x + y) + b x + b y) = f (a (x + y)) + f (b x) + f (b y) := by
      rw [hf_add (a (x + y) + b x) (add_pos (ha_pos _) (hb_pos _)) (b y) (hb_pos _),
        hf_add (a (x + y)) (ha_pos _) (b x) (hb_pos _)]
    have h2 : f (b (x + y) + a x + a y) = f (b (x + y)) + f (a x) + f (a y) := by
      rw [hf_add (b (x + y) + a x) (add_pos (hb_pos _) (ha_pos _)) (a y) (ha_pos _),
        hf_add (b (x + y)) (hb_pos _) (a x) (ha_pos _)]
    have heq : f (a (x + y)) + f (b x) + f (b y) = f (b (x + y)) + f (a x) + f (a y) := by
      rw [← h1, hsum, h2]
    dsimp [L]
    linarith
  let LHom : ℝ →+ ℝ :=
    { toFun := L
      map_zero' := hL_zero
      map_add' := hL_add }
  refine ⟨L 1, fun γ hγ ↦ ?_⟩
  have hL_eq : L γ = L 1 * γ := by
    have hsmul := map_real_smul LHom hL_cont γ 1
    simpa [LHom, smul_eq_mul, mul_comm] using hsmul
  have hLf : L γ = f γ := by
    dsimp [L, a, b]
    rw [max_eq_left hγ.le, max_eq_right (neg_nonpos.mpr hγ.le), zero_add,
      hf_add γ hγ 1 zero_lt_one]
    ring
  have hlog : Real.log (lamHat γ) = L 1 * γ := by
    dsimp [f] at hLf
    linarith
  rw [← Real.exp_log (hpos γ hγ), hlog]

/-- Every continuous strictly positive multiplicative function on $(0, \infty)$ has the real power
form $\gamma \mapsto \gamma^\sigma$ on $(0, \infty)$ for some $\sigma \in \mathbb{R}$. -/
theorem continuousOn_mul_pos_eq_rpow {lamTilde : ℝ → ℝ}
    (hcont : ContinuousOn lamTilde (Set.Ioi 0))
    (hpos : ∀ γ > 0, 0 < lamTilde γ)
    (hmul : ∀ α > 0, ∀ β > 0, lamTilde (α * β) = lamTilde α * lamTilde β) :
    ∃ σ : ℝ, ∀ γ > 0, lamTilde γ = γ ^ σ := by
  let g : ℝ → ℝ := fun x ↦ Real.log (lamTilde (Real.exp x))
  have hg_cont : Continuous g := by
    have hexp : Continuous fun x : ℝ ↦ lamTilde (Real.exp x) :=
      hcont.comp_continuous Real.continuous_exp Real.exp_pos
    exact hexp.log fun x ↦ (hpos (Real.exp x) (Real.exp_pos x)).ne'
  have hg_add : ∀ x y : ℝ, g (x + y) = g x + g y := by
    intro x y
    dsimp [g]
    rw [Real.exp_add, hmul (Real.exp x) (Real.exp_pos x) (Real.exp y) (Real.exp_pos y),
      Real.log_mul (hpos _ (Real.exp_pos x)).ne' (hpos _ (Real.exp_pos y)).ne']
  have hg_zero : g 0 = 0 := by
    have h0 := hg_add 0 0
    rw [zero_add] at h0
    linarith
  let gHom : ℝ →+ ℝ :=
    { toFun := g
      map_zero' := hg_zero
      map_add' := hg_add }
  refine ⟨g 1, fun γ hγ ↦ ?_⟩
  have hsmul := map_real_smul gHom hg_cont (Real.log γ) 1
  have hg_log : g (Real.log γ) = Real.log γ * g 1 := by
    simpa [gHom, smul_eq_mul] using hsmul
  have hlog : Real.log (lamTilde γ) = Real.log γ * g 1 := by
    simpa [g, Real.exp_log hγ] using hg_log
  rw [Real.rpow_def_of_pos hγ, ← Real.exp_log (hpos γ hγ), hlog]

/-- A continuous symmetric function $\phi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ that is not
identically zero and scales and shifts via continuous strictly positive multipliers
$\widetilde{\lambda}, \widehat{\lambda}$ on $(0, \infty)$ necessarily satisfies
$\phi(x, y) = t |x - y|^\sigma$ with $t \neq 0$ and $\sigma \ge 0$, together with
$\widetilde{\lambda}(\gamma) = \gamma^\sigma$ and $\widehat{\lambda}(\gamma) = 1$ for all
$\gamma > 0$. -/
theorem eq_mul_abs_sub_rpow_and_multipliers_of_scale_shift
    {φ : ℝ → ℝ → ℝ} {lamTilde lamHat : ℝ → ℝ}
    (hcont : Continuous (Function.uncurry φ))
    (hsymm : ∀ x y : ℝ, φ x y = φ y x)
    (htilde_cont : ContinuousOn lamTilde (Set.Ioi 0))
    (hhat_cont : ContinuousOn lamHat (Set.Ioi 0))
    (htilde_pos : ∀ γ > 0, 0 < lamTilde γ)
    (hhat_pos : ∀ γ > 0, 0 < lamHat γ)
    (hscale : ∀ γ > 0, ∀ x y : ℝ, φ (γ * x) (γ * y) = lamTilde γ * φ x y)
    (hshift : ∀ γ > 0, ∀ x y : ℝ, φ (x + γ) (y + γ) = lamHat γ * φ x y)
    (hne : ∃ x₀ y₀ : ℝ, φ x₀ y₀ ≠ 0) :
    ∃ t σ : ℝ, t ≠ 0 ∧ 0 ≤ σ ∧
      (∀ x y : ℝ, φ x y = t * |x - y| ^ σ) ∧
      (∀ γ > 0, lamTilde γ = γ ^ σ) ∧
      (∀ γ > 0, lamHat γ = 1) := by
  rcases hne with ⟨x₀, y₀, hφ₀⟩
  have htilde_mul : ∀ α > 0, ∀ β > 0, lamTilde (α * β) = lamTilde α * lamTilde β := by
    intro α hα β hβ
    have h1 : φ (α * β * x₀) (α * β * y₀) = lamTilde (α * β) * φ x₀ y₀ :=
      hscale (α * β) (mul_pos hα hβ) x₀ y₀
    have h2 : φ (α * β * x₀) (α * β * y₀) = lamTilde α * (lamTilde β * φ x₀ y₀) := by
      rw [mul_assoc α β x₀, mul_assoc α β y₀, hscale α hα (β * x₀) (β * y₀), hscale β hβ x₀ y₀]
    apply mul_right_cancel₀ hφ₀
    linarith
  have hhat_add : ∀ α > 0, ∀ β > 0, lamHat (α + β) = lamHat α * lamHat β := by
    intro α hα β hβ
    have h1 : φ (x₀ + (α + β)) (y₀ + (α + β)) = lamHat (α + β) * φ x₀ y₀ :=
      hshift (α + β) (add_pos hα hβ) x₀ y₀
    have h2 : φ (x₀ + (α + β)) (y₀ + (α + β)) = lamHat β * (lamHat α * φ x₀ y₀) := by
      rw [← add_assoc x₀ α β, ← add_assoc y₀ α β, hshift β hβ (x₀ + α) (y₀ + α),
        hshift α hα x₀ y₀]
    apply mul_right_cancel₀ hφ₀
    linarith
  obtain ⟨σ, hσ⟩ := continuousOn_mul_pos_eq_rpow htilde_cont htilde_pos htilde_mul
  obtain ⟨u, hu⟩ := continuousOn_add_pos_eq_exp hhat_cont hhat_pos hhat_add
  have hshift_zero : ∀ x y : ℝ, φ x y = Real.exp (u * x) * φ 0 (y - x) := by
    intro x y
    rcases lt_trichotomy 0 x with hx | rfl | hx
    · have hs := hshift x hx 0 (y - x)
      rw [zero_add, sub_add_cancel, hu x hx] at hs
      exact hs
    · simp
    · have hnx : 0 < -x := neg_pos.mpr hx
      have hs := hshift (-x) hnx x y
      rw [add_neg_cancel, ← sub_eq_add_neg, hu (-x) hnx] at hs
      calc
        φ x y = Real.exp (u * x) * (Real.exp (u * -x) * φ x y) := by
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
          simp
        _ = Real.exp (u * x) * φ 0 (y - x) := by rw [← hs]
  let t : ℝ := φ 0 1
  have hlt_form : ∀ {x y : ℝ}, x < y → φ x y = t * Real.exp (u * x) * (y - x) ^ σ := by
    intro x y hxy
    have hyx : 0 < y - x := sub_pos.mpr hxy
    have hsc := hscale (y - x) hyx 0 1
    rw [mul_zero, mul_one, hσ (y - x) hyx] at hsc
    rw [hshift_zero x y, hsc]
    dsimp [t]
    ring
  have hcont_slice : ∀ x : ℝ, Continuous (φ x) := fun x ↦
    hcont.comp (continuous_const.prodMk continuous_id)
  have ht_ne : t ≠ 0 := by
    intro ht0
    have hne_zero : ∀ {x y : ℝ}, x ≠ y → φ x y = 0 := by
      intro x y hxy
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · rw [hlt_form hlt, ht0, zero_mul, zero_mul]
      · rw [hsymm x y, hlt_form hgt, ht0, zero_mul, zero_mul]
    have hall_zero : ∀ x y : ℝ, φ x y = 0 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        by_contra hxx
        have hpos_err : 0 < |φ x x| := abs_pos.mpr hxx
        have hca : ContinuousAt (φ x) x := (hcont_slice x).continuousAt
        rw [Metric.continuousAt_iff] at hca
        obtain ⟨δ, hδ, hball⟩ := hca |φ x x| hpos_err
        have hdist : dist (x + δ / 2) x < δ := by
          rw [Real.dist_eq]
          have : |(x + δ / 2) - x| = δ / 2 := by
            rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
          linarith
        have hlt_err := hball hdist
        have hval : φ x (x + δ / 2) = 0 := hne_zero (by linarith)
        rw [hval, Real.dist_eq, zero_sub, abs_neg] at hlt_err
        exact lt_irrefl _ hlt_err
      · exact hne_zero hxy
    exact hφ₀ (hall_zero x₀ y₀)
  have hu_zero : u = 0 := by
    have h12 : φ 1 2 = t * Real.exp (u * 1) := by
      rw [hlt_form (by norm_num), show (2 - 1 : ℝ) = 1 by norm_num, Real.one_rpow, mul_one]
    have h24_a : φ 2 4 = (2 : ℝ) ^ σ * (t * Real.exp (u * 1)) := by
      have hsc := hscale 2 (by norm_num) 1 2
      rw [show (2 : ℝ) * 1 = 2 by norm_num, show (2 : ℝ) * 2 = 4 by norm_num,
        hσ 2 (by norm_num), h12] at hsc
      exact hsc
    have h24_b : φ 2 4 = t * Real.exp (u * 2) * (2 : ℝ) ^ σ := by
      rw [hlt_form (by norm_num), show (4 - 2 : ℝ) = 2 by norm_num]
    have h24_eq : (2 : ℝ) ^ σ * (t * Real.exp (u * 1)) = t * Real.exp (u * 2) * (2 : ℝ) ^ σ :=
      h24_a.symm.trans h24_b
    have hpow_ne : (2 : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) σ).ne'
    have hexp_eq : Real.exp (u * 1) = Real.exp (u * 2) := by
      apply mul_left_cancel₀ (mul_ne_zero ht_ne hpow_ne)
      linarith
    have hu_eq := Real.exp_injective hexp_eq
    linarith
  have hhat_one : ∀ γ > 0, lamHat γ = 1 := by
    intro γ hγ
    rw [hu γ hγ, hu_zero, zero_mul, Real.exp_zero]
  have hoff_diag : ∀ {x y : ℝ}, x ≠ y → φ x y = t * |x - y| ^ σ := by
    intro x y hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [hlt_form hlt, hu_zero, zero_mul, Real.exp_zero, mul_one,
        abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    · rw [hsymm x y, hlt_form hgt, hu_zero, zero_mul, Real.exp_zero, mul_one,
        abs_of_pos (sub_pos.mpr hgt)]
  have hφ00_of_ne : σ ≠ 0 → φ 0 0 = 0 := by
    intro hσ_ne
    have hsc0 := hscale 2 (by norm_num) 0 0
    rw [mul_zero, hσ 2 (by norm_num)] at hsc0
    have h2_ne : (2 : ℝ) ^ σ ≠ 1 := by
      intro h21
      have hlog2 : Real.log ((2 : ℝ) ^ σ) = Real.log 1 := congrArg Real.log h21
      rw [Real.log_rpow (by norm_num), Real.log_one] at hlog2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact hσ_ne (mul_eq_zero.mp hlog2 |>.resolve_right hlog2_pos.ne')
    have hsub : ((2 : ℝ) ^ σ - 1) * φ 0 0 = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h2_ne)
  have hσ_nonneg : 0 ≤ σ := by
    by_contra hσ_lt
    push Not at hσ_lt
    have hφ00 : φ 0 0 = 0 := hφ00_of_ne hσ_lt.ne
    have hca : ContinuousAt (φ 0) 0 := (hcont_slice 0).continuousAt
    rw [Metric.continuousAt_iff] at hca
    obtain ⟨δ, hδ, hball⟩ := hca |t| (abs_pos.mpr ht_ne)
    let y : ℝ := min (δ / 2) (1 / 2)
    have hy_pos : 0 < y := lt_min (half_pos hδ) (by norm_num)
    have hy_lt_δ : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      have : y ≤ δ / 2 := min_le_left _ _
      linarith
    have hy_le_one : y ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hlt_t := hball hy_lt_δ
    have hφ0y : φ 0 y = t * y ^ σ := by
      rw [hoff_diag hy_pos.ne, zero_sub, abs_neg, abs_of_pos hy_pos]
    rw [hφ0y, hφ00, Real.dist_eq, sub_zero, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hy_pos σ)] at hlt_t
    have hrpow_le : y ^ (-σ) ≤ 1 := by
      calc
        y ^ (-σ) ≤ (1 : ℝ) ^ (-σ) := Real.rpow_le_rpow hy_pos.le hy_le_one (by linarith)
        _ = 1 := Real.one_rpow (-σ)
    have hmul_lt := mul_lt_mul_of_pos_right hlt_t (Real.rpow_pos_of_pos hy_pos (-σ))
    rw [mul_assoc, ← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul_lt
    have hmul_le : |t| * y ^ (-σ) ≤ |t| * 1 :=
      mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg t)
    linarith
  have hall : ∀ x y : ℝ, φ x y = t * |x - y| ^ σ := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, abs_zero]
      by_cases hσ0 : σ = 0
      · subst hσ0
        rw [Real.rpow_zero, mul_one]
        by_contra hne_t
        have hpos_err : 0 < |φ x x - t| := abs_pos.mpr (sub_ne_zero.mpr hne_t)
        have hca : ContinuousAt (φ x) x := (hcont_slice x).continuousAt
        rw [Metric.continuousAt_iff] at hca
        obtain ⟨δ, hδ, hball⟩ := hca |φ x x - t| hpos_err
        have hdist : dist (x + δ / 2) x < δ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
          linarith
        have hlt_err := hball hdist
        have hval : φ x (x + δ / 2) = t := by
          rw [hoff_diag (by linarith), Real.rpow_zero, mul_one]
        rw [hval, Real.dist_eq, abs_sub_comm] at hlt_err
        exact lt_irrefl _ hlt_err
      · rw [Real.zero_rpow hσ0, mul_zero, hshift_zero x x, sub_self, hφ00_of_ne hσ0, mul_zero]
    · exact hoff_diag hxy
  exact ⟨t, σ, ht_ne, hσ_nonneg, hall, hσ, hhat_one⟩

/-- Every continuous symmetric function $\phi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ scaling
and shifting via continuous strictly positive multipliers on $(0, \infty)$ has the form
$\phi(x, y) = t |x - y|^\sigma$ for some $t, \sigma \in \mathbb{R}$. -/
theorem eq_mul_abs_sub_rpow_of_scale_shift
    {φ : ℝ → ℝ → ℝ} {lamTilde lamHat : ℝ → ℝ}
    (hcont : Continuous (Function.uncurry φ))
    (hsymm : ∀ x y : ℝ, φ x y = φ y x)
    (htilde_cont : ContinuousOn lamTilde (Set.Ioi 0))
    (hhat_cont : ContinuousOn lamHat (Set.Ioi 0))
    (htilde_pos : ∀ γ > 0, 0 < lamTilde γ)
    (hhat_pos : ∀ γ > 0, 0 < lamHat γ)
    (hscale : ∀ γ > 0, ∀ x y : ℝ, φ (γ * x) (γ * y) = lamTilde γ * φ x y)
    (hshift : ∀ γ > 0, ∀ x y : ℝ, φ (x + γ) (y + γ) = lamHat γ * φ x y) :
    ∃ t σ : ℝ, ∀ x y : ℝ, φ x y = t * |x - y| ^ σ := by
  by_cases hne : ∃ x₀ y₀ : ℝ, φ x₀ y₀ ≠ 0
  · obtain ⟨t, σ, -, -, hφ, -, -⟩ :=
      eq_mul_abs_sub_rpow_and_multipliers_of_scale_shift hcont hsymm htilde_cont hhat_cont
        htilde_pos hhat_pos hscale hshift hne
    exact ⟨t, σ, hφ⟩
  · push Not at hne
    exact ⟨0, 0, fun x y ↦ by simp [hne x y]⟩

/-- The identically zero function $\phi = 0$ together with
$\widetilde{\lambda}(\gamma) = \gamma + 1$ and $\widehat{\lambda}(\gamma) = \exp(\gamma)$ satisfies
continuity, symmetry, and both scale and shift covariance with strictly positive continuous
multipliers on $(0, \infty)$, yet neither $\widetilde{\lambda}(\gamma) = \gamma^\sigma$ (for any
$\sigma \in \mathbb{R}$) nor $\widehat{\lambda}(\gamma) = 1$ holds on $(0, \infty)$. -/
theorem exists_zero_scale_shift_nontrivial_multipliers :
    ∃ (φ : ℝ → ℝ → ℝ) (lamTilde lamHat : ℝ → ℝ),
      φ = (fun _ _ ↦ 0) ∧
      lamTilde = (fun γ ↦ γ + 1) ∧
      lamHat = Real.exp ∧
      Continuous (Function.uncurry φ) ∧
      (∀ x y : ℝ, φ x y = φ y x) ∧
      ContinuousOn lamTilde (Set.Ioi 0) ∧
      ContinuousOn lamHat (Set.Ioi 0) ∧
      (∀ γ > 0, 0 < lamTilde γ) ∧
      (∀ γ > 0, 0 < lamHat γ) ∧
      (∀ γ > 0, ∀ x y : ℝ, φ (γ * x) (γ * y) = lamTilde γ * φ x y) ∧
      (∀ γ > 0, ∀ x y : ℝ, φ (x + γ) (y + γ) = lamHat γ * φ x y) ∧
      ¬ (∃ σ : ℝ, ∀ γ > 0, lamTilde γ = γ ^ σ) ∧
      ¬ (∀ γ > 0, lamHat γ = 1) := by
  refine ⟨fun _ _ ↦ 0, fun γ ↦ γ + 1, Real.exp, rfl, rfl, rfl, continuous_const,
    fun _ _ ↦ rfl, (continuous_id.add continuous_const).continuousOn,
    Real.continuous_exp.continuousOn, fun γ hγ ↦ by linarith, fun γ _ ↦ Real.exp_pos γ,
    fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, ?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    have h1 := hσ 1 zero_lt_one
    rw [Real.one_rpow] at h1
    norm_num at h1
  · intro h1
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith [h1 1 zero_lt_one]

/-- Every function $D : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfying additive separability
$D(u_1, v_1) - D(u_1, v_2) = D(u_2, v_1) - D(u_2, v_2)$ and degree-$(-1)$ homogeneity
$D(u, v) = \gamma D(\gamma u, \gamma v)$ for positive arguments has the form
$D(u, v) = \sigma_1 / u - \sigma_2 / v$ on $(0, \infty)^2$ for some
$\sigma_1, \sigma_2 \in \mathbb{R}$. -/
theorem separable_homogeneous_eq_inv_sub_inv {D : ℝ → ℝ → ℝ}
    (hsep : ∀ u₁ > 0, ∀ u₂ > 0, ∀ v₁ > 0, ∀ v₂ > 0, D u₁ v₁ - D u₁ v₂ = D u₂ v₁ - D u₂ v₂)
    (hscale : ∀ γ > 0, ∀ u > 0, ∀ v > 0, D u v = γ * D (γ * u) (γ * v)) :
    ∃ σ₁ σ₂ : ℝ, ∀ u > 0, ∀ v > 0, D u v = σ₁ / u - σ₂ / v := by
  let A : ℝ → ℝ := fun u ↦ D u 1
  let B : ℝ → ℝ := fun v ↦ D 1 1 - D 1 v
  have hAB : ∀ {u v : ℝ}, 0 < u → 0 < v → D u v = A u - B v := by
    intro u v hu hv
    have hs := hsep u hu 1 zero_lt_one v hv 1 zero_lt_one
    dsimp [A, B]
    linarith
  have hrel : ∀ {γ u v : ℝ}, 0 < γ → 0 < u → 0 < v →
      A u - γ * A (γ * u) = B v - γ * B (γ * v) := by
    intro γ u v hγ hu hv
    have hsc := hscale γ hγ u hu v hv
    rw [hAB hu hv, hAB (mul_pos hγ hu) (mul_pos hγ hv)] at hsc
    linarith
  let σ₁ : ℝ := 2 * A 1 - 2 * A 2
  let σ₂ : ℝ := 2 * B 1 - 2 * B 2
  refine ⟨σ₁, σ₂, fun u hu v hv ↦ ?_⟩
  have htwo : (0 : ℝ) < 2 := by norm_num
  have ha1 : A u - 2 * A (2 * u) = A 1 - 2 * A 2 := by
    have r1 := hrel htwo hu zero_lt_one
    have r2 := hrel htwo zero_lt_one zero_lt_one
    rw [show (2 : ℝ) * 1 = 2 by norm_num] at r1 r2
    linarith
  have ha2 : A 2 - u * A (2 * u) = A 1 - u * A u := by
    have r1 := hrel hu htwo zero_lt_one
    have r2 := hrel hu zero_lt_one zero_lt_one
    rw [mul_comm u 2] at r1
    rw [mul_one] at r1 r2
    linarith
  have hAu_mul : u * A u = σ₁ + (2 * A 2 - A 1) * u := by
    dsimp [σ₁]
    nlinarith
  have hb1 : B v - 2 * B (2 * v) = A 1 - 2 * A 2 := by
    have r1 := hrel htwo zero_lt_one hv
    rw [show (2 : ℝ) * 1 = 2 by norm_num] at r1
    linarith
  have hb2 : B 2 - v * B (2 * v) = B 1 - v * B v := by
    have r1 := hrel hv zero_lt_one htwo
    have r2 := hrel hv zero_lt_one zero_lt_one
    rw [mul_comm v 2] at r1
    rw [mul_one] at r1 r2
    linarith
  have hBv_mul : v * B v = σ₂ + (2 * A 2 - A 1) * v := by
    dsimp [σ₂]
    nlinarith
  have hAu : A u = σ₁ / u + (2 * A 2 - A 1) := by
    rw [div_add' _ _ _ hu.ne', eq_div_iff hu.ne']
    linarith
  have hBv : B v = σ₂ / v + (2 * A 2 - A 1) := by
    rw [div_add' _ _ _ hv.ne', eq_div_iff hv.ne']
    linarith
  rw [hAB hu hv, hAu, hBv]
  ring

end Papers.arxiv_2411_11425

end
