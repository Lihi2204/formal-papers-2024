module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Dattoli, Riccardo Droghei, Roberto
   Garra, "A note on exact results for Burgers-like equations involving Laguerre derivatives",
   arXiv:2409.02928 (v1), https://arxiv.org/abs/2409.02928. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02928.FractionalLaguerre

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Hyper-Bessel Eigenvalue Relation, Hyper-Bessel Burgers Solution, and Section 4 Extensions

Formalizes the eigenvalue equation and Burgers-like PDE solution for the three-parameter
hyper-Bessel operator (Example 2) together with the fractional Laguerre-type monomials and
lowering identities (Section 4) of
"A note on exact results for Burgers-like equations involving Laguerre derivatives"
(`arXiv:2409.02928v1`):
- Example 2 (eqs. (2.11)--(2.13)): the eigenvalue relation
  ${}_t\hat{D}_{\alpha,\beta,\nu} \bigl(s \mapsto \mathcal{W}_{\alpha,\beta,\nu}(w s^\beta)\bigr)(t)
  = w \mathcal{W}_{\alpha,\beta,\nu}(w t^\beta)$
  for $\alpha, \beta \in (0, 1)$, $\nu > \alpha - \beta$, $w \in \mathbb{R}$, and $t > 0$, and exact
  solutions $u(x, t) = R e^{k x} \mathcal{W}_{\alpha,\beta,\nu}(-r t^\beta)$ under $r = k^2$
  to ${}_t\hat{D}_{\alpha,\beta,\nu} u + (2 u_x / u) u_x - u_{xx} = 0$;
- Section 4 (eqs. (4.1)--(4.5)): the positive-variable fractional Laguerre
  monomials $l^{(\alpha,\nu)}_{+,n}(x) = x^n / \Gamma(n - \alpha + \nu + 1)$ and normalized
  family $\tilde{l}^{(\alpha,\beta,\nu)}_{+,n}(x)$, proving their lowering formulas under
  ${}_t\hat{D}_{\alpha,\beta,\nu}$.

## Main declarations

- `Papers.arxiv_2409_02928.hyperBesselDeriv_hyperBesselW_mul_rpow`: eigenvalue equation (2.11)
  for $\mathcal{W}_{\alpha,\beta,\nu}(w t^\beta)$ under ${}_t\hat{D}_{\alpha,\beta,\nu}$.
- `Papers.arxiv_2409_02928.hyperBesselBurgersResidual`,
  `Papers.arxiv_2409_02928.hyperBesselBurgers_solution`: Example 2 (eqs. (2.12)--(2.13)) exact
  hyper-Bessel Burgers solution.
- `Papers.arxiv_2409_02928.fracLaguerreMonomial`,
  `Papers.arxiv_2409_02928.fracHyperLaguerreMonomial`,
  `Papers.arxiv_2409_02928.hyperBesselDeriv_rpow`,
  `Papers.arxiv_2409_02928.hyperBesselDeriv_fracLaguerreMonomial`,
  `Papers.arxiv_2409_02928.hyperBesselDeriv_fracHyperLaguerreMonomial`: Section 4 fractional
  Laguerre monomials and lowering formulas (eqs. (4.2)--(4.5)).

## Source correspondence

* `main.tex` (Section 2, lines 192--210; Section 4, lines 286--317):
  - Example 2 (eqs. (2.11)--(2.13)):
    `hyperBesselDeriv_hyperBesselW_mul_rpow`, `hyperBesselBurgersResidual`,
    `hyperBesselBurgers_solution`.
  - Section 4 (eqs. (4.1)--(4.5)): `fracLaguerreMonomial`,
    `fracHyperLaguerreMonomial`, `hyperBesselDeriv_fracLaguerreMonomial`,
    `hyperBesselDeriv_fracHyperLaguerreMonomial`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_02928

/-! ### Hyper-Bessel Eigenvalue Relation and Burgers-Like Solution (Example 2) -/

private lemma summable_succ_mul_hyperBesselCoeff {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ν R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ |hyperBesselCoeff α β ν (k + 1)| * ((k + 1 : ℕ) : ℝ) * R ^ k := by
  let u : ℕ → ℝ := fun k ↦ |hyperBesselCoeff α β ν (k + 1)| * ((k + 1 : ℕ) : ℝ) * R ^ k
  have hs := (summable_norm_hyperBesselW_term hα0 hα1 hβ ν (R + 1)).comp_injective
    (add_left_injective 1)
  have hR1_pos : 0 < R + 1 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge R
  let B : ℝ := (M + 1 : ℕ) + R
  have hB_pos : 0 < B := by simp only [B]; positivity
  have hbound : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (R / (R + 1)) ^ k ≤ B := by
    intro k
    induction k with
    | zero =>
      simp only [B]
      simp
      linarith
    | succ m ih =>
      by_cases hm : m < M
      · have hm_le : ((m + 1 + 1 : ℕ) : ℝ) ≤ (M + 1 : ℕ) := by
          exact_mod_cast (show m + 2 ≤ M + 1 by omega)
        have hpow_le : (R / (R + 1)) ^ (m + 1) ≤ 1 :=
          pow_le_one₀ (div_nonneg hR hR1_pos.le) ((div_le_one hR1_pos).mpr (by linarith))
        simp only [B]
        nlinarith [show (0 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) by positivity]
      · have hR_le : R ≤ (m + 1 : ℕ) := by
          have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show M ≤ m by omega)
          push_cast
          linarith
        have hstep : ((m + 1 + 1 : ℕ) : ℝ) * (R / (R + 1)) ≤ ((m + 1 : ℕ) : ℝ) := by
          rw [← mul_div_assoc, div_le_iff₀ hR1_pos]
          push_cast at hR_le ⊢
          calc ((m : ℝ) + 1 + 1) * R = ((m : ℝ) + 1) * R + R := by ring
            _ ≤ ((m : ℝ) + 1) * R + ((m : ℝ) + 1) := by linarith
            _ = ((m : ℝ) + 1) * (R + 1) := by ring
        have hpow_nn : 0 ≤ (R / (R + 1)) ^ m := pow_nonneg (div_nonneg hR hR1_pos.le) m
        calc ((m + 1 + 1 : ℕ) : ℝ) * (R / (R + 1)) ^ (m + 1)
            = (((m + 1 + 1 : ℕ) : ℝ) * (R / (R + 1))) * (R / (R + 1)) ^ m := by
                rw [pow_succ']
                ring
          _ ≤ ((m + 1 : ℕ) : ℝ) * (R / (R + 1)) ^ m := mul_le_mul_of_nonneg_right hstep hpow_nn
          _ ≤ B := ih
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((hs.mul_left (B / (R + 1))) : Summable fun k : ℕ ↦
      (B / (R + 1)) * ‖hyperBesselCoeff α β ν (k + 1) * (R + 1) ^ (k + 1)‖)
  have hk := hbound k
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hR1_pos k)] at hk
  dsimp only [u, Function.comp_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hR1_pos, pow_succ]
  have hcoeff_nn : 0 ≤ |hyperBesselCoeff α β ν (k + 1)| := abs_nonneg _
  have hmul : (B / (R + 1)) * (|hyperBesselCoeff α β ν (k + 1)| * ((R + 1) ^ k * (R + 1))) =
      |hyperBesselCoeff α β ν (k + 1)| * (B * (R + 1) ^ k) := by
    field_simp [hR1_pos.ne']
  rw [hmul]
  nlinarith

private lemma hasDerivAt_hyperBesselW {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (ν z : ℝ) :
    HasDerivAt (hyperBesselW α β ν)
      (∑' k : ℕ, hyperBesselCoeff α β ν (k + 1) * ((k + 1 : ℕ) : ℝ) * z ^ k) z := by
  let R : ℝ := |z| + 1
  have hR_pos : 0 < R := by positivity
  let u : ℕ → ℝ := fun k ↦ |hyperBesselCoeff α β ν (k + 1)| * ((k + 1 : ℕ) : ℝ) * R ^ k
  have hu : Summable u := summable_succ_mul_hyperBesselCoeff hα0 hα1 hβ ν R hR_pos.le
  have hseries := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball 0 R)
    (g := fun k y ↦ hyperBesselCoeff α β ν k * y ^ k)
    (g' := fun k y ↦ match k with
      | 0 => 0
      | m + 1 => hyperBesselCoeff α β ν (m + 1) * ((m + 1 : ℕ) : ℝ) * y ^ m)
    (u := fun k ↦ match k with | 0 => 0 | m + 1 => u m)
    (by
      rw [← summable_nat_add_iff 1]
      exact hu)
    Metric.isOpen_ball (convex_ball 0 R).isPreconnected
    (fun k y _ ↦ by
      cases k with
      | zero => simpa using hasDerivAt_const y (hyperBesselCoeff α β ν 0)
      | succ m =>
        simpa [mul_assoc] using ((hasDerivAt_pow (m + 1) y).const_mul
          (hyperBesselCoeff α β ν (m + 1))))
    (fun k y hy ↦ by
      cases k with
      | zero => simp
      | succ m =>
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
        dsimp only [u]
        have hm_abs : |((m + 1 : ℕ) : ℝ)| = ((m + 1 : ℕ) : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, hm_abs, abs_pow]
        gcongr)
    (Metric.mem_ball_self hR_pos)
    (by simpa using (summable_norm_hyperBesselW_term hα0 hα1 hβ ν 0).of_norm)
    (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      · dsimp only [R]
        linarith)
  have hsum_deriv : Summable fun n : ℕ ↦ match n with
      | 0 => (0 : ℝ)
      | m + 1 => hyperBesselCoeff α β ν (m + 1) * ((m + 1 : ℕ) : ℝ) * z ^ m := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded hu fun m ↦ ?_
    dsimp only [u]
    have hm_abs : |((m + 1 : ℕ) : ℝ)| = ((m + 1 : ℕ) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hm_abs, abs_pow]
    gcongr
    · dsimp only [R]
      linarith
  have hfun : (fun y : ℝ ↦ ∑' k : ℕ, hyperBesselCoeff α β ν k * y ^ k) = hyperBesselW α β ν :=
    funext fun y ↦ (hyperBesselW_def α β ν y).symm
  rw [hfun] at hseries
  exact hseries.congr_deriv (by rw [hsum_deriv.tsum_eq_zero_add]; simp)

private lemma hyperBesselCoeff_step1 {α β ν : ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (m : ℕ) :
    hyperBesselCoeff α β ν (m + 1) *
      (Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1) /
        Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1 - α)) =
      hyperBesselCoeff α β (β + ν) m := by
  rw [hyperBesselCoeff_def, hyperBesselCoeff_def, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have hG1 : Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1 - α) ≠ 0 := by
    refine (Real.Gamma_pos_of_pos ?_).ne'
    have : 0 < β * ((m + 1 : ℕ) : ℝ) := by positivity
    linarith
  have heq : β * ((m + 1 : ℕ) : ℝ) + 1 - α + ν = β * (m : ℝ) + 1 - α + (β + ν) := by
    push_cast
    ring
  rw [heq]
  field_simp [hG1, hG2]

private lemma hyperBesselCoeff_step {α β ν : ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (hν : α - β < ν) (m : ℕ) :
    hyperBesselCoeff α β ν (m + 1) *
      (Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1) /
        Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1 - α)) *
      (Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1) /
        Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1 - β)) =
      hyperBesselCoeff α β ν m := by
  rw [hyperBesselCoeff_step1 hα1 hβ m, hyperBesselCoeff_def, hyperBesselCoeff_def]
  have hG3 : Real.Gamma (β * (m : ℝ) + 1 - α + (β + ν)) ≠ 0 := by
    refine (Real.Gamma_pos_of_pos ?_).ne'
    have : 0 ≤ β * (m : ℝ) := by positivity
    linarith
  have heq_num : β * ((m + 1 : ℕ) : ℝ) - α + ν + 1 = β * (m : ℝ) + 1 - α + (β + ν) := by
    push_cast
    ring
  have heq_den : β * (m : ℝ) + 1 - α + (β + ν) - β = β * (m : ℝ) + 1 - α + ν := by
    ring
  rw [heq_num, heq_den]
  field_simp [hG3]

private lemma rpow_mul_caputoDeriv_hyperBesselW {α β ν s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (w : ℝ) (hs : 0 < s) :
    s ^ ν * MeasureTheory.caputoDeriv α 0 (fun τ : ℝ ↦ hyperBesselW α β ν (w * τ ^ β)) s =
      w * s ^ (β - α + ν) * hyperBesselW α β (β + ν) (w * s ^ β) := by
  rw [MeasureTheory.caputoDeriv_def]
  let γ : ℕ → ℝ := fun m ↦ β * ((m + 1 : ℕ) : ℝ) - 1
  let a : ℕ → ℝ := fun m ↦
    hyperBesselCoeff α β ν (m + 1) * (β * ((m + 1 : ℕ) : ℝ)) * w ^ (m + 1)
  have hγ_mono : Monotone γ := by
    intro m n hmn
    dsimp only [γ]
    have hmn' : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    nlinarith
  have hγ0 : -1 < γ 0 := by
    dsimp only [γ]
    push_cast
    linarith
  have ha : Summable fun m : ℕ ↦ |a m| * s ^ (γ m + 1) := by
    have hs_sum := (summable_succ_mul_hyperBesselCoeff hα0 hα1 hβ0 ν
      (|w| * s ^ β) (by positivity)).mul_left (|β| * (|w| * s ^ β))
    refine hs_sum.congr fun m ↦ ?_
    dsimp only [a, γ]
    have hpow : s ^ (β * ((m + 1 : ℕ) : ℝ) - 1 + 1) = (s ^ β) ^ (m + 1) := by
      rw [sub_add_cancel, ← Real.rpow_natCast (s ^ β), ← Real.rpow_mul hs.le]
    have hm_abs : |((m + 1 : ℕ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [hpow, abs_mul, abs_mul, abs_mul, hm_abs, abs_pow, pow_succ', mul_pow]
    ring
  have hg : ∀ τ ∈ Ioo 0 s,
      deriv (fun u : ℝ ↦ hyperBesselW α β ν (w * u ^ β)) τ =
        ∑' m : ℕ, a m * τ ^ (γ m) := by
    intro τ hτ
    have hd_in : HasDerivAt (fun u : ℝ ↦ w * u ^ β) (w * (β * τ ^ (β - 1))) τ :=
      (Real.hasDerivAt_rpow_const (Or.inl hτ.1.ne')).const_mul w
    have hd := (hasDerivAt_hyperBesselW hα0 hα1 hβ0 ν (w * τ ^ β)).comp τ hd_in
    change deriv (hyperBesselW α β ν ∘ fun u : ℝ ↦ w * u ^ β) τ = _
    rw [hd.deriv, ← tsum_mul_right]
    congr 1
    ext m
    dsimp only [a, γ]
    have hpow : (τ ^ β) ^ m * τ ^ (β - 1) = τ ^ (β * ((m + 1 : ℕ) : ℝ) - 1) := by
      rw [← Real.rpow_natCast (τ ^ β), ← Real.rpow_mul hτ.1.le, ← Real.rpow_add hτ.1]
      congr 1
      push_cast
      ring
    rw [mul_pow, pow_succ']
    calc hyperBesselCoeff α β ν (m + 1) * ((m + 1 : ℕ) : ℝ) * (w ^ m * (τ ^ β) ^ m) *
          (w * (β * τ ^ (β - 1)))
        = (hyperBesselCoeff α β ν (m + 1) * (β * ((m + 1 : ℕ) : ℝ)) * (w * w ^ m)) *
            ((τ ^ β) ^ m * τ ^ (β - 1)) := by ring
      _ = (hyperBesselCoeff α β ν (m + 1) * (β * ((m + 1 : ℕ) : ℝ)) * (w * w ^ m)) *
            τ ^ (β * ((m + 1 : ℕ) : ℝ) - 1) := by rw [hpow]
  have hsum := riemannLiouvilleIntegral_zero_tsum_rpow
    (by linarith : 0 < 1 - α) hs hγ_mono hγ0 ha hg
  have hW_sum : HasSum (fun m : ℕ ↦
      (w * s ^ (β - α + ν)) * (hyperBesselCoeff α β (β + ν) m * (w * s ^ β) ^ m))
      (w * s ^ (β - α + ν) * hyperBesselW α β (β + ν) (w * s ^ β)) := by
    rw [hyperBesselW_def]
    exact (((summable_norm_hyperBesselW_term
      hα0 hα1 hβ0 (β + ν) (w * s ^ β)).of_norm).hasSum.mul_left
      (w * s ^ (β - α + ν)))
  have hsum_mul := hsum.mul_left (s ^ ν)
  have hterm_eq : (fun m : ℕ ↦
      s ^ ν * (a m * (Real.Gamma (γ m + 1) / Real.Gamma (γ m + 1 + (1 - α)) *
        s ^ (γ m + (1 - α))))) =
      fun m : ℕ ↦ (w * s ^ (β - α + ν)) * (hyperBesselCoeff α β (β + ν) m * (w * s ^ β) ^ m) := by
    ext m
    dsimp only [a, γ]
    have h1 : β * ((m + 1 : ℕ) : ℝ) - 1 + 1 = β * ((m + 1 : ℕ) : ℝ) := by ring
    have h2 : β * ((m + 1 : ℕ) : ℝ) + (1 - α) = β * ((m + 1 : ℕ) : ℝ) + 1 - α := by ring
    have hG_rec : (β * ((m + 1 : ℕ) : ℝ)) * Real.Gamma (β * ((m + 1 : ℕ) : ℝ)) =
        Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1) :=
      (Real.Gamma_add_one (by positivity)).symm
    have hpow : s ^ ν * s ^ (β * ((m + 1 : ℕ) : ℝ) - 1 + (1 - α)) =
        s ^ (β - α + ν) * (s ^ β) ^ m := by
      rw [← Real.rpow_natCast (s ^ β), ← Real.rpow_mul hs.le, ← Real.rpow_add hs,
        ← Real.rpow_add hs]
      congr 1
      push_cast
      ring
    rw [h1, h2, pow_succ', mul_pow]
    calc s ^ ν * (hyperBesselCoeff α β ν (m + 1) * (β * ((m + 1 : ℕ) : ℝ)) * (w * w ^ m) *
          (Real.Gamma (β * ((m + 1 : ℕ) : ℝ)) /
            Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1 - α) *
            s ^ (β * ((m + 1 : ℕ) : ℝ) - 1 + (1 - α))))
        = (hyperBesselCoeff α β ν (m + 1) *
            (((β * ((m + 1 : ℕ) : ℝ)) * Real.Gamma (β * ((m + 1 : ℕ) : ℝ))) /
              Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1 - α))) *
            (w * w ^ m) * (s ^ ν * s ^ (β * ((m + 1 : ℕ) : ℝ) - 1 + (1 - α))) := by ring
      _ = (hyperBesselCoeff α β ν (m + 1) *
            (Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1) /
              Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1 - α))) *
            (w * w ^ m) * (s ^ (β - α + ν) * (s ^ β) ^ m) := by rw [hG_rec, hpow]
      _ = hyperBesselCoeff α β (β + ν) m * (w * w ^ m) * (s ^ (β - α + ν) * (s ^ β) ^ m) := by
          rw [hyperBesselCoeff_step1 hα1 hβ0 m]
      _ = (w * s ^ (β - α + ν)) * (hyperBesselCoeff α β (β + ν) m * (w ^ m * (s ^ β) ^ m)) := by
          ring
  rw [hterm_eq] at hsum_mul
  exact hsum_mul.unique hW_sum

/-- **Eigenvalue equation for the 3-parameter hyper-Bessel operator** (Example 2, eq. (2.11)):
for $\alpha, \beta \in (0, 1)$, $\nu > \alpha - \beta$, $w \in \mathbb{R}$, and $t > 0$,
${}_t\hat{D}_{\alpha,\beta,\nu} \bigl(s \mapsto \mathcal{W}_{\alpha,\beta,\nu}(w s^\beta)\bigr)(t)
= w \mathcal{W}_{\alpha,\beta,\nu}(w t^\beta)$. -/
theorem hyperBesselDeriv_hyperBesselW_mul_rpow {α β ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hν : α - β < ν)
    (w : ℝ) (ht : 0 < t) :
    hyperBesselDeriv α β ν (fun s : ℝ ↦ hyperBesselW α β ν (w * s ^ β)) t =
      w * hyperBesselW α β ν (w * t ^ β) := by
  rw [hyperBesselDeriv_def, MeasureTheory.caputoDeriv_def]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
      (deriv fun s : ℝ ↦ s ^ ν * MeasureTheory.caputoDeriv α 0
        (fun τ : ℝ ↦ hyperBesselW α β ν (w * τ ^ β)) s) t =
      MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
      (deriv fun s : ℝ ↦ w * s ^ (β - α + ν) * hyperBesselW α β (β + ν) (w * s ^ β)) t := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hev : (fun u : ℝ ↦ u ^ ν * MeasureTheory.caputoDeriv α 0
        (fun τ : ℝ ↦ hyperBesselW α β ν (w * τ ^ β)) u) =ᶠ[𝓝 s]
        fun u : ℝ ↦ w * u ^ (β - α + ν) * hyperBesselW α β (β + ν) (w * u ^ β) := by
      filter_upwards [Ioi_mem_nhds hs.1] with u hu
      exact rpow_mul_caputoDeriv_hyperBesselW hα0 hα1 hβ0 w (mem_Ioi.mp hu)
    exact Filter.EventuallyEq.deriv_eq hev
  rw [hcongr]
  let γ : ℕ → ℝ := fun m ↦ β * ((m + 1 : ℕ) : ℝ) - α + ν - 1
  let a : ℕ → ℝ := fun m ↦
    hyperBesselCoeff α β (β + ν) m * (β * ((m + 1 : ℕ) : ℝ) - α + ν) * w ^ (m + 1)
  have hγ_mono : Monotone γ := by
    intro m n hmn
    dsimp only [γ]
    have hmn' : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    nlinarith
  have hγ0 : -1 < γ 0 := by
    dsimp only [γ]
    push_cast
    linarith
  have ha : Summable fun m : ℕ ↦ |a m| * t ^ (γ m + 1) := by
    let R : ℝ := |w| * t ^ β
    have hR_nn : 0 ≤ R := by positivity
    have hR1_pos : 0 < R + 1 := by positivity
    have hs_base := (summable_norm_hyperBesselW_term hα0 hα1 hβ0 (β + ν) (R + 1)).mul_left
      (R * t ^ (-α + ν))
    obtain ⟨M, hM⟩ := exists_nat_ge R
    let B : ℝ := (M + 1 : ℕ) + R
    have hB_pos : 0 < B := by simp only [B]; positivity
    have hbound1 : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * (R / (R + 1)) ^ m ≤ B := by
      intro m
      induction m with
      | zero =>
        simp only [B]
        simp
        linarith
      | succ k ih =>
        by_cases hk : k < M
        · have hk_le : ((k + 1 + 1 : ℕ) : ℝ) ≤ (M + 1 : ℕ) := by
            exact_mod_cast (show k + 2 ≤ M + 1 by omega)
          have hpow_le : (R / (R + 1)) ^ (k + 1) ≤ 1 :=
            pow_le_one₀ (div_nonneg hR_nn hR1_pos.le) ((div_le_one hR1_pos).mpr (by linarith))
          simp only [B]
          nlinarith [show (0 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) by positivity]
        · have hR_le : R ≤ (k + 1 : ℕ) := by
            have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show M ≤ k by omega)
            push_cast
            linarith
          have hstep : ((k + 1 + 1 : ℕ) : ℝ) * (R / (R + 1)) ≤ ((k + 1 : ℕ) : ℝ) := by
            rw [← mul_div_assoc, div_le_iff₀ hR1_pos]
            push_cast at hR_le ⊢
            calc ((k : ℝ) + 1 + 1) * R = ((k : ℝ) + 1) * R + R := by ring
              _ ≤ ((k : ℝ) + 1) * R + ((k : ℝ) + 1) := by linarith
              _ = ((k : ℝ) + 1) * (R + 1) := by ring
          have hpow_nn : 0 ≤ (R / (R + 1)) ^ k := pow_nonneg (div_nonneg hR_nn hR1_pos.le) k
          calc ((k + 1 + 1 : ℕ) : ℝ) * (R / (R + 1)) ^ (k + 1)
              = (((k + 1 + 1 : ℕ) : ℝ) * (R / (R + 1))) * (R / (R + 1)) ^ k := by
                  rw [pow_succ']
                  ring
            _ ≤ ((k + 1 : ℕ) : ℝ) * (R / (R + 1)) ^ k := mul_le_mul_of_nonneg_right hstep hpow_nn
            _ ≤ B := ih
    let C : ℝ := |β| * B + |-α + ν|
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((hs_base.mul_left C) : Summable fun m : ℕ ↦
        C * ((R * t ^ (-α + ν)) * ‖hyperBesselCoeff α β (β + ν) m * (R + 1) ^ m‖))
    have hm1 := hbound1 m
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hR1_pos m)] at hm1
    have hm2 : (R / (R + 1)) ^ m ≤ 1 :=
      pow_le_one₀ (div_nonneg hR_nn hR1_pos.le) ((div_le_one hR1_pos).mpr (by linarith))
    rw [div_pow, div_le_one (pow_pos hR1_pos m)] at hm2
    dsimp only [a, γ]
    have hpow : t ^ (β * ((m + 1 : ℕ) : ℝ) - α + ν - 1 + 1) =
        (t ^ β) ^ (m + 1) * t ^ (-α + ν) := by
      rw [sub_add_cancel, ← Real.rpow_natCast (t ^ β), ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1
      push_cast
      ring
    have hm_abs : |((m + 1 : ℕ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    have habs_lin : |β * ((m + 1 : ℕ) : ℝ) - α + ν| ≤
        |β| * ((m + 1 : ℕ) : ℝ) + |-α + ν| := by
      calc |β * ((m + 1 : ℕ) : ℝ) - α + ν|
          = |β * ((m + 1 : ℕ) : ℝ) + (-α + ν)| := by ring_nf
        _ ≤ |β * ((m + 1 : ℕ) : ℝ)| + |-α + ν| := abs_add_le _ _
        _ = |β| * ((m + 1 : ℕ) : ℝ) + |-α + ν| := by rw [abs_mul, hm_abs]
    rw [hpow, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos hR1_pos, pow_succ', pow_succ']
    have hc_nn : 0 ≤ |hyperBesselCoeff α β (β + ν) m| := abs_nonneg _
    have hrt_nn : 0 ≤ R * t ^ (-α + ν) := by positivity
    have hlin_pow : (|β| * ((m + 1 : ℕ) : ℝ) + |-α + ν|) * R ^ m ≤ C * (R + 1) ^ m := by
      dsimp only [C]
      nlinarith [abs_nonneg β, abs_nonneg (-α + ν)]
    calc |hyperBesselCoeff α β (β + ν) m| * |β * ((m + 1 : ℕ) : ℝ) - α + ν| *
          (|w| * |w| ^ m) * ((t ^ β * (t ^ β) ^ m) * t ^ (-α + ν))
        = (R * t ^ (-α + ν)) * (|hyperBesselCoeff α β (β + ν) m| *
            (|β * ((m + 1 : ℕ) : ℝ) - α + ν| * R ^ m)) := by
          dsimp only [R]
          ring
      _ ≤ (R * t ^ (-α + ν)) * (|hyperBesselCoeff α β (β + ν) m| *
            ((|β| * ((m + 1 : ℕ) : ℝ) + |-α + ν|) * R ^ m)) := by gcongr
      _ ≤ (R * t ^ (-α + ν)) * (|hyperBesselCoeff α β (β + ν) m| * (C * (R + 1) ^ m)) := by
          gcongr
      _ = C * ((R * t ^ (-α + ν)) * (|hyperBesselCoeff α β (β + ν) m| * (R + 1) ^ m)) := by ring
  have hg : ∀ s ∈ Ioo 0 t,
      deriv (fun u : ℝ ↦ w * u ^ (β - α + ν) * hyperBesselW α β (β + ν) (w * u ^ β)) s =
        ∑' m : ℕ, a m * s ^ (γ m) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hd1 : HasDerivAt (fun u : ℝ ↦ w * u ^ (β - α + ν))
        (w * ((β - α + ν) * s ^ (β - α + ν - 1))) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hs0.ne')).const_mul w
    have hd_in : HasDerivAt (fun u : ℝ ↦ w * u ^ β) (w * (β * s ^ (β - 1))) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hs0.ne')).const_mul w
    have hd2 := (hasDerivAt_hyperBesselW hα0 hα1 hβ0 (β + ν) (w * s ^ β)).comp s hd_in
    have hd12 : HasDerivAt
        (fun u : ℝ ↦ w * u ^ (β - α + ν) * hyperBesselW α β (β + ν) (w * u ^ β))
        ((w * ((β - α + ν) * s ^ (β - α + ν - 1))) * hyperBesselW α β (β + ν) (w * s ^ β) +
          (w * s ^ (β - α + ν)) * ((∑' k : ℕ, hyperBesselCoeff α β (β + ν) (k + 1) *
            ((k + 1 : ℕ) : ℝ) * (w * s ^ β) ^ k) * (w * (β * s ^ (β - 1))))) s :=
      hd1.mul hd2
    rw [hd12.deriv]
    have hs1 : (w * ((β - α + ν) * s ^ (β - α + ν - 1))) *
        hyperBesselW α β (β + ν) (w * s ^ β) =
        ∑' m : ℕ, hyperBesselCoeff α β (β + ν) m * (β - α + ν) * w ^ (m + 1) * s ^ (γ m) := by
      rw [hyperBesselW_def, ← tsum_mul_left]
      congr 1
      ext m
      dsimp only [γ]
      have hpow : s ^ (β - α + ν - 1) * (s ^ β) ^ m =
          s ^ (β * ((m + 1 : ℕ) : ℝ) - α + ν - 1) := by
        rw [← Real.rpow_natCast (s ^ β), ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
        congr 1
        push_cast
        ring
      rw [mul_pow, pow_succ']
      calc w * ((β - α + ν) * s ^ (β - α + ν - 1)) *
            (hyperBesselCoeff α β (β + ν) m * (w ^ m * (s ^ β) ^ m))
          = hyperBesselCoeff α β (β + ν) m * (β - α + ν) * (w * w ^ m) *
              (s ^ (β - α + ν - 1) * (s ^ β) ^ m) := by ring
        _ = hyperBesselCoeff α β (β + ν) m * (β - α + ν) * (w * w ^ m) *
              s ^ (β * ((m + 1 : ℕ) : ℝ) - α + ν - 1) := by rw [hpow]
    have hs2 : (w * s ^ (β - α + ν)) *
        ((∑' k : ℕ, hyperBesselCoeff α β (β + ν) (k + 1) * ((k + 1 : ℕ) : ℝ) *
          (w * s ^ β) ^ k) * (w * (β * s ^ (β - 1)))) =
        ∑' m : ℕ, hyperBesselCoeff α β (β + ν) m * (β * (m : ℝ)) * w ^ (m + 1) * s ^ (γ m) := by
      have hshift : (∑' k : ℕ, hyperBesselCoeff α β (β + ν) (k + 1) * ((k + 1 : ℕ) : ℝ) *
          (w * s ^ β) ^ k) * (w * (β * s ^ (β - 1))) =
          ∑' m : ℕ, (if m = 0 then (0 : ℝ) else
            hyperBesselCoeff α β (β + ν) m * (m : ℝ) * (w * s ^ β) ^ (m - 1) *
              (w * (β * s ^ (β - 1)))) := by
        have hsum_s : Summable fun k : ℕ ↦ hyperBesselCoeff α β (β + ν) (k + 1) *
            ((k + 1 : ℕ) : ℝ) * (w * s ^ β) ^ k * (w * (β * s ^ (β - 1))) := by
          have hs_pow_pos : 0 < s ^ (β - 1) := Real.rpow_pos_of_pos hs0 _
          have hs_abs : |s ^ (β - 1)| = s ^ (β - 1) := abs_of_pos hs_pow_pos
          have hsβ_abs : |s ^ β| = s ^ β := abs_of_pos (Real.rpow_pos_of_pos hs0 β)
          refine Summable.of_norm_bounded ((summable_succ_mul_hyperBesselCoeff hα0 hα1 hβ0 (β + ν)
            (|w| * s ^ β) (by positivity)).mul_right (|w| * (|β| * s ^ (β - 1)))) fun k ↦ ?_
          have hk_abs : |((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, hk_abs,
            abs_pow, abs_mul, abs_mul, abs_mul, hsβ_abs, hs_abs]
        have hsum_if : Summable fun m : ℕ ↦ if m = 0 then (0 : ℝ) else
            hyperBesselCoeff α β (β + ν) m * (m : ℝ) * (w * s ^ β) ^ (m - 1) *
              (w * (β * s ^ (β - 1))) := by
          rw [← summable_nat_add_iff 1]
          simpa [Nat.add_sub_cancel] using hsum_s
        rw [← tsum_mul_right, hsum_if.tsum_eq_zero_add]
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, zero_add]
      rw [hshift, ← tsum_mul_left]
      congr 1
      ext m
      rcases m with _ | k
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        dsimp only [γ]
        have hpow : s ^ (β - α + ν) * ((s ^ β) ^ k * s ^ (β - 1)) =
            s ^ (β * ((k + 1 + 1 : ℕ) : ℝ) - α + ν - 1) := by
          rw [← Real.rpow_natCast (s ^ β), ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0,
            ← Real.rpow_add hs0]
          congr 1
          push_cast
          ring
        rw [mul_pow, pow_succ', pow_succ']
        calc (w * s ^ (β - α + ν)) *
              (hyperBesselCoeff α β (β + ν) (k + 1) * ((k + 1 : ℕ) : ℝ) *
                (w ^ k * (s ^ β) ^ k) * (w * (β * s ^ (β - 1))))
            = hyperBesselCoeff α β (β + ν) (k + 1) * (β * ((k + 1 : ℕ) : ℝ)) *
                (w * (w * w ^ k)) * (s ^ (β - α + ν) * ((s ^ β) ^ k * s ^ (β - 1))) := by ring
          _ = hyperBesselCoeff α β (β + ν) (k + 1) * (β * ((k + 1 : ℕ) : ℝ)) *
                (w * (w * w ^ k)) * s ^ (β * ((k + 1 + 1 : ℕ) : ℝ) - α + ν - 1) := by rw [hpow]
    have hsum1 : Summable fun m : ℕ ↦
        hyperBesselCoeff α β (β + ν) m * (β - α + ν) * w ^ (m + 1) * s ^ (γ m) := by
      have hs1_pos : 0 < s ^ (β - α + ν - 1) := Real.rpow_pos_of_pos hs0 _
      have hs1_abs : |s ^ (β - α + ν - 1)| = s ^ (β - α + ν - 1) := abs_of_pos hs1_pos
      refine Summable.of_norm_bounded ((summable_norm_hyperBesselW_term hα0 hα1 hβ0 (β + ν)
        (|w| * s ^ β)).mul_left (|β - α + ν| * |w| * s ^ (β - α + ν - 1))) fun m ↦ ?_
      dsimp only [γ]
      have hpow : s ^ (β * ((m + 1 : ℕ) : ℝ) - α + ν - 1) =
          s ^ (β - α + ν - 1) * (s ^ β) ^ m := by
        rw [← Real.rpow_natCast (s ^ β), ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
        congr 1
        push_cast
        ring
      have hnn : 0 ≤ |w| ^ m * (s ^ β) ^ m := by positivity
      rw [mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hnn, abs_pow, hpow, abs_mul, hs1_abs,
        abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hs0.le β) m), pow_succ']
      ring_nf
      exact le_rfl
    have hsum2 : Summable fun m : ℕ ↦
        hyperBesselCoeff α β (β + ν) m * (β * (m : ℝ)) * w ^ (m + 1) * s ^ (γ m) := by
      have h0 : (fun m : ℕ ↦
          hyperBesselCoeff α β (β + ν) m * (β * (m : ℝ)) * w ^ (m + 1) * s ^ (γ m)) =
          fun m : ℕ ↦ match m with
            | 0 => 0
            | k + 1 => hyperBesselCoeff α β (β + ν) (k + 1) * (β * ((k + 1 : ℕ) : ℝ)) *
                w ^ (k + 1 + 1) * s ^ (γ (k + 1)) := by
        ext m
        cases m <;> simp
      rw [h0, ← summable_nat_add_iff 1]
      have hs2_pos : 0 < s ^ (2 * β - α + ν - 1) := Real.rpow_pos_of_pos hs0 _
      have hs2_abs : |s ^ (2 * β - α + ν - 1)| = s ^ (2 * β - α + ν - 1) := abs_of_pos hs2_pos
      refine Summable.of_norm_bounded ((summable_succ_mul_hyperBesselCoeff hα0 hα1 hβ0 (β + ν)
        (|w| * s ^ β) (by positivity)).mul_left (|β| * |w| ^ 2 * s ^ (2 * β - α + ν - 1)))
        fun k ↦ ?_
      dsimp only [γ]
      have hpow : s ^ (β * ((k + 1 + 1 : ℕ) : ℝ) - α + ν - 1) =
          s ^ (2 * β - α + ν - 1) * (s ^ β) ^ k := by
        rw [← Real.rpow_natCast (s ^ β), ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
        congr 1
        push_cast
        ring
      have hk_abs : |((k + 1 : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [mul_pow, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        hk_abs, abs_pow, hpow, abs_mul, hs2_abs,
        abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hs0.le β) k), pow_succ', pow_succ']
      ring_nf
      exact le_rfl
    rw [hs1, hs2, ← hsum1.tsum_add hsum2]
    congr 1
    ext m
    dsimp only [a]
    push_cast
    ring
  have hsum := riemannLiouvilleIntegral_zero_tsum_rpow
    (by linarith : 0 < 1 - β) ht hγ_mono hγ0 ha hg
  have hW_sum : HasSum (fun m : ℕ ↦ w * (hyperBesselCoeff α β ν m * (w * t ^ β) ^ m))
      (w * hyperBesselW α β ν (w * t ^ β)) := by
    rw [hyperBesselW_def]
    exact (((summable_norm_hyperBesselW_term hα0 hα1 hβ0 ν (w * t ^ β)).of_norm).hasSum.mul_left w)
  have hsum_mul := hsum.mul_left (t ^ (α - ν))
  have hterm_eq : (fun m : ℕ ↦
      t ^ (α - ν) * (a m * (Real.Gamma (γ m + 1) / Real.Gamma (γ m + 1 + (1 - β)) *
        t ^ (γ m + (1 - β))))) =
      fun m : ℕ ↦ w * (hyperBesselCoeff α β ν m * (w * t ^ β) ^ m) := by
    ext m
    dsimp only [a, γ]
    have h1 : β * ((m + 1 : ℕ) : ℝ) - α + ν - 1 + 1 = β * ((m + 1 : ℕ) : ℝ) - α + ν := by ring
    have h2 : β * ((m + 1 : ℕ) : ℝ) - α + ν + (1 - β) =
        β * ((m + 1 : ℕ) : ℝ) - α + ν + 1 - β := by ring
    have hpos_arg : 0 < β * ((m + 1 : ℕ) : ℝ) - α + ν := by
      have : 0 ≤ β * (m : ℝ) := by positivity
      push_cast
      linarith
    have hG_rec : (β * ((m + 1 : ℕ) : ℝ) - α + ν) *
        Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν) =
        Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1) :=
      (Real.Gamma_add_one hpos_arg.ne').symm
    have hpow : t ^ (α - ν) * t ^ (β * ((m + 1 : ℕ) : ℝ) - α + ν - 1 + (1 - β)) =
        (t ^ β) ^ m := by
      rw [← Real.rpow_natCast (t ^ β), ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1
      push_cast
      ring
    rw [h1, h2, pow_succ', mul_pow]
    calc t ^ (α - ν) * (hyperBesselCoeff α β (β + ν) m * (β * ((m + 1 : ℕ) : ℝ) - α + ν) *
          (w * w ^ m) * (Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν) /
            Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1 - β) *
            t ^ (β * ((m + 1 : ℕ) : ℝ) - α + ν - 1 + (1 - β))))
        = (hyperBesselCoeff α β (β + ν) m *
            (((β * ((m + 1 : ℕ) : ℝ) - α + ν) *
              Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν)) /
              Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1 - β))) *
            (w * w ^ m) * (t ^ (α - ν) *
              t ^ (β * ((m + 1 : ℕ) : ℝ) - α + ν - 1 + (1 - β))) := by ring
      _ = (hyperBesselCoeff α β (β + ν) m *
            (Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1) /
              Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1 - β))) *
            (w * w ^ m) * (t ^ β) ^ m := by rw [hG_rec, hpow]
      _ = hyperBesselCoeff α β ν m * (w * w ^ m) * (t ^ β) ^ m := by
          have hstep := hyperBesselCoeff_step hα1 hβ0 hν m
          rw [hyperBesselCoeff_step1 hα1 hβ0 m] at hstep
          rw [hstep]
      _ = w * (hyperBesselCoeff α β ν m * (w ^ m * (t ^ β) ^ m)) := by ring
  rw [hterm_eq] at hsum_mul
  exact hsum_mul.unique hW_sum

/-- PDE residual of the hyper-Bessel Burgers-like equation
${}_t\hat{D}_{\alpha,\beta,\nu} u + \left(\frac{2 u_x}{u}\right) u_x - u_{xx}$
(Example 2, eq. (2.12)). -/
@[nolint defsWithUnderscore]
noncomputable def hyperBesselBurgersResidual
    (α β ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  operatorBurgersResidual (hyperBesselDeriv α β ν) u x t

/-- Definitional unfolding of `hyperBesselBurgersResidual`. -/
lemma hyperBesselBurgersResidual_def (α β ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    hyperBesselBurgersResidual α β ν u x t =
      hyperBesselDeriv α β ν (fun s ↦ u x s) t +
        (2 * deriv (fun y ↦ u y t) x / u x t) * deriv (fun y ↦ u y t) x -
        deriv (deriv (fun y ↦ u y t)) x := by
  rw [hyperBesselBurgersResidual, operatorBurgersResidual_def]

/-- **Example 2 (eqs. (2.12)--(2.13))**: for $\alpha, \beta \in (0, 1)$,
$\nu > \alpha - \beta$, and $t > 0$,
$u(x, t) = R e^{k x} \mathcal{W}_{\alpha,\beta,\nu}(-r t^\beta)$ solves
${}_t\hat{D}_{\alpha,\beta,\nu} u + (2 u_x / u) u_x - u_{xx} = 0$ under $r = k^2$
(whenever $R \ne 0$ and $\mathcal{W}_{\alpha,\beta,\nu}(-r t^\beta) \ne 0$). -/
theorem hyperBesselBurgers_solution {α β ν R k r t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hν : α - β < ν) (ht : 0 < t)
    (hR : R ≠ 0) (hW : hyperBesselW α β ν (-r * t ^ β) ≠ 0)
    (hr : r = k ^ 2) (x : ℝ) :
    hyperBesselBurgersResidual α β ν
      (fun y s ↦ R * Real.exp (k * y) * hyperBesselW α β ν (-r * s ^ β)) x t = 0 := by
  subst hr
  rw [hyperBesselBurgersResidual_def]
  have hHt : hyperBesselDeriv α β ν
      (fun s ↦ R * Real.exp (k * x) * hyperBesselW α β ν (-(k ^ 2) * s ^ β)) t =
      (R * Real.exp (k * x)) * (-(k ^ 2) * hyperBesselW α β ν (-(k ^ 2) * t ^ β)) := by
    rw [hyperBesselDeriv_def]
    have h1 : (fun s : ℝ ↦ s ^ ν * MeasureTheory.caputoDeriv α 0
        (fun τ : ℝ ↦ R * Real.exp (k * x) * hyperBesselW α β ν (-(k ^ 2) * τ ^ β)) s) =
        fun s : ℝ ↦ (R * Real.exp (k * x)) * (s ^ ν * MeasureTheory.caputoDeriv α 0
          (fun τ : ℝ ↦ hyperBesselW α β ν (-(k ^ 2) * τ ^ β)) s) := by
      ext s
      rw [caputoDeriv_zero_const_mul]
      ring
    rw [h1, caputoDeriv_zero_const_mul]
    have h2 := hyperBesselDeriv_hyperBesselW_mul_rpow hα0 hα1 hβ0 hβ1 hν (-(k ^ 2)) ht
    rw [hyperBesselDeriv_def] at h2
    calc t ^ (α - ν) * ((R * Real.exp (k * x)) *
          MeasureTheory.caputoDeriv β 0 (fun s ↦ s ^ ν * MeasureTheory.caputoDeriv α 0
            (fun τ : ℝ ↦ hyperBesselW α β ν (-(k ^ 2) * τ ^ β)) s) t)
        = (R * Real.exp (k * x)) * (t ^ (α - ν) *
            MeasureTheory.caputoDeriv β 0 (fun s ↦ s ^ ν * MeasureTheory.caputoDeriv α 0
              (fun τ : ℝ ↦ hyperBesselW α β ν (-(k ^ 2) * τ ^ β)) s) t) := by ring
      _ = (R * Real.exp (k * x)) * (-(k ^ 2) * hyperBesselW α β ν (-(k ^ 2) * t ^ β)) := by
          rw [h2]
  let c : ℝ := R * hyperBesselW α β ν (-(k ^ 2) * t ^ β)
  have hfun_x : (fun y ↦ R * Real.exp (k * y) * hyperBesselW α β ν (-(k ^ 2) * t ^ β)) =
      fun y ↦ c * Real.exp (k * y) := by
    ext y
    dsimp only [c]
    ring
  have hdx : deriv (fun y : ℝ ↦ c * Real.exp (k * y)) x = k * (c * Real.exp (k * x)) := by
    have hd : HasDerivAt (fun y : ℝ ↦ c * Real.exp (k * y)) (k * (c * Real.exp (k * x))) x :=
      ((Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul c
        |>.congr_deriv (by ring)
    exact hd.deriv
  have hdxx : deriv (deriv (fun y : ℝ ↦ c * Real.exp (k * y))) x =
      k ^ 2 * (c * Real.exp (k * x)) := by
    have hd1 : deriv (fun y : ℝ ↦ c * Real.exp (k * y)) =
        fun y : ℝ ↦ (k * c) * Real.exp (k * y) := by
      ext y
      have hd : HasDerivAt (fun z : ℝ ↦ c * Real.exp (k * z)) ((k * c) * Real.exp (k * y)) y :=
        ((Real.hasDerivAt_exp (k * y)).comp y ((hasDerivAt_id' y).const_mul k)).const_mul c
          |>.congr_deriv (by ring)
      exact hd.deriv
    have hd2 : HasDerivAt (fun y : ℝ ↦ (k * c) * Real.exp (k * y))
        (k ^ 2 * (c * Real.exp (k * x))) x :=
      ((Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul (k * c)
        |>.congr_deriv (by ring)
    rw [hd1, hd2.deriv]
  have hu_ne : R * Real.exp (k * x) * hyperBesselW α β ν (-(k ^ 2) * t ^ β) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hR (Real.exp_ne_zero _)) hW
  rw [hHt, hfun_x, hdx, hdxx]
  dsimp only [c]
  field_simp [hu_ne]
  ring

/-! ### Fractional Laguerre-Type Operators and Monomial Lowering Formulas (Section 4) -/

/-- Positive-variable fractional Laguerre monomial
$l^{(\alpha,\nu)}_{+,n}(x) = \frac{x^n}{\Gamma(n - \alpha + \nu + 1)}$
corresponding to eq. (4.3) on $(0, \infty)$. -/
@[nolint defsWithUnderscore]
noncomputable def fracLaguerreMonomial (α ν : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x ^ (n : ℝ) / Real.Gamma ((n : ℝ) - α + ν + 1)

/-- Definitional unfolding of `fracLaguerreMonomial`. -/
lemma fracLaguerreMonomial_def (α ν : ℝ) (n : ℕ) (x : ℝ) :
    fracLaguerreMonomial α ν n x = x ^ (n : ℝ) / Real.Gamma ((n : ℝ) - α + ν + 1) := by rfl

/-- Normalized positive-variable fractional hyper-Laguerre monomial
$\tilde{l}^{(\alpha,\beta,\nu)}_{+,n}(x) =
\left(\prod_{i=1}^n \frac{\Gamma(\beta i + 1 - \alpha)}{\Gamma(\beta i + 1)}\right)
\frac{x^{\beta n}}{\Gamma(\beta n - \alpha + \nu + 1)}$
corresponding to eq. (4.5) on $(0, \infty)$. -/
@[nolint defsWithUnderscore]
noncomputable def fracHyperLaguerreMonomial (α β ν : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  hyperBesselCoeff α β ν n * x ^ (β * (n : ℝ))

/-- Definitional unfolding of `fracHyperLaguerreMonomial`. -/
lemma fracHyperLaguerreMonomial_def (α β ν : ℝ) (n : ℕ) (x : ℝ) :
    fracHyperLaguerreMonomial α β ν n x = hyperBesselCoeff α β ν n * x ^ (β * (n : ℝ)) := by rfl

/-- Action of the 3-parameter hyper-Bessel operator on a power function $s \mapsto s^\gamma$ on
$(0, \infty)$: for $\alpha < 1$, $\beta < 1$, $\gamma > 0$, $\gamma - \alpha + \nu > 0$, and
$t > 0$,
${}_t\hat{D}_{\alpha,\beta,\nu}(s \mapsto s^\gamma)(t) =
\frac{\Gamma(\gamma + 1)}{\Gamma(\gamma + 1 - \alpha)}
\frac{\Gamma(\gamma - \alpha + \nu + 1)}{\Gamma(\gamma - \alpha + \nu + 1 - \beta)}
t^{\gamma - \beta}$. -/
theorem hyperBesselDeriv_rpow {α β ν γ t : ℝ}
    (hα1 : α < 1) (hβ1 : β < 1) (hγ : 0 < γ) (hγν : 0 < γ - α + ν) (ht : 0 < t) :
    hyperBesselDeriv α β ν (fun s : ℝ ↦ s ^ γ) t =
      (Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α)) *
        (Real.Gamma (γ - α + ν + 1) / Real.Gamma (γ - α + ν + 1 - β)) * t ^ (γ - β) := by
  rw [hyperBesselDeriv_def, MeasureTheory.caputoDeriv_def]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
      (deriv fun s : ℝ ↦ s ^ ν * MeasureTheory.caputoDeriv α 0 (fun u : ℝ ↦ u ^ γ) s) t =
      MeasureTheory.riemannLiouvilleIntegral (1 - β) 0
      (deriv fun s : ℝ ↦ (Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α)) *
        s ^ (γ - α + ν)) t := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hev : (fun u : ℝ ↦ u ^ ν * MeasureTheory.caputoDeriv α 0 (fun τ : ℝ ↦ τ ^ γ) u) =ᶠ[𝓝 s]
        fun u : ℝ ↦ (Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α)) * u ^ (γ - α + ν) := by
      filter_upwards [Ioi_mem_nhds hs.1] with u hu
      have hu_pos : 0 < u := mem_Ioi.mp hu
      rw [caputoDeriv_zero_rpow hα1 hγ hu_pos, mul_comm (u ^ ν), mul_assoc, ← Real.rpow_add hu_pos]
    exact Filter.EventuallyEq.deriv_eq hev
  rw [hcongr, ← MeasureTheory.caputoDeriv_def, caputoDeriv_zero_const_mul,
    caputoDeriv_zero_rpow hβ1 hγν ht]
  have hpow : t ^ (α - ν) * t ^ (γ - α + ν - β) = t ^ (γ - β) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  calc t ^ (α - ν) * ((Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α)) *
        (Real.Gamma (γ - α + ν + 1) / Real.Gamma (γ - α + ν + 1 - β) *
          t ^ (γ - α + ν - β)))
      = (Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α)) *
          (Real.Gamma (γ - α + ν + 1) / Real.Gamma (γ - α + ν + 1 - β)) *
          (t ^ (α - ν) * t ^ (γ - α + ν - β)) := by ring
    _ = (Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α)) *
          (Real.Gamma (γ - α + ν + 1) / Real.Gamma (γ - α + ν + 1 - β)) * t ^ (γ - β) := by
        rw [hpow]

/-- Lowering identity for `fracLaguerreMonomial` under the positive-variable fractional Laguerre
operator (Section 4, eq. (4.2)): for $\alpha < 1$, $\beta < 1$, $\nu > \alpha - 1$ (in particular,
for all $\nu > 0$), $n \ge 1$, and $x > 0$,
${}_t\hat{D}_{\alpha,\beta,\nu} l^{(\alpha,\nu)}_{+,n}(x) =
\frac{n!}{\Gamma(n - \alpha + 1)} \frac{x^{n - \beta}}{\Gamma(n - \beta - \alpha + \nu + 1)}$. -/
theorem hyperBesselDeriv_fracLaguerreMonomial {α β ν x : ℝ}
    (hα1 : α < 1) (hβ1 : β < 1) (hν : α - 1 < ν) {n : ℕ} (hn : 1 ≤ n) (hx : 0 < x) :
    hyperBesselDeriv α β ν (fracLaguerreMonomial α ν n) x =
      ((n.factorial : ℝ) / Real.Gamma ((n : ℝ) - α + 1)) *
        (x ^ ((n : ℝ) - β) / Real.Gamma ((n : ℝ) - β - α + ν + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hγν : 0 < (n : ℝ) - α + ν := by linarith
  have hfun : fracLaguerreMonomial α ν n =
      fun u : ℝ ↦ (Real.Gamma ((n : ℝ) - α + ν + 1))⁻¹ * u ^ (n : ℝ) := by
    ext u
    rw [fracLaguerreMonomial_def, div_eq_inv_mul]
  rw [hyperBesselDeriv_def, hfun]
  have h1 : (fun s : ℝ ↦ s ^ ν * MeasureTheory.caputoDeriv α 0
      (fun u : ℝ ↦ (Real.Gamma ((n : ℝ) - α + ν + 1))⁻¹ * u ^ (n : ℝ)) s) =
      fun s : ℝ ↦ (Real.Gamma ((n : ℝ) - α + ν + 1))⁻¹ *
        (s ^ ν * MeasureTheory.caputoDeriv α 0 (fun u : ℝ ↦ u ^ (n : ℝ)) s) := by
    ext s
    rw [caputoDeriv_zero_const_mul]
    ring
  rw [h1, caputoDeriv_zero_const_mul]
  have hbase := hyperBesselDeriv_rpow hα1 hβ1 hn_pos hγν hx
  rw [hyperBesselDeriv_def] at hbase
  have hG_ne : Real.Gamma ((n : ℝ) - α + ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hfac : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have heq1 : (n : ℝ) + 1 - α = (n : ℝ) - α + 1 := by ring
  have heq2 : (n : ℝ) - α + ν + 1 - β = (n : ℝ) - β - α + ν + 1 := by ring
  calc x ^ (α - ν) * ((Real.Gamma ((n : ℝ) - α + ν + 1))⁻¹ *
        MeasureTheory.caputoDeriv β 0 (fun s : ℝ ↦
          s ^ ν * MeasureTheory.caputoDeriv α 0 (fun u : ℝ ↦ u ^ (n : ℝ)) s) x)
      = (Real.Gamma ((n : ℝ) - α + ν + 1))⁻¹ *
          (x ^ (α - ν) * MeasureTheory.caputoDeriv β 0 (fun s : ℝ ↦
            s ^ ν * MeasureTheory.caputoDeriv α 0 (fun u : ℝ ↦ u ^ (n : ℝ)) s) x) := by ring
    _ = (Real.Gamma ((n : ℝ) - α + ν + 1))⁻¹ *
          ((Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1 - α)) *
            (Real.Gamma ((n : ℝ) - α + ν + 1) / Real.Gamma ((n : ℝ) - α + ν + 1 - β)) *
            x ^ ((n : ℝ) - β)) := by rw [hbase]
    _ = ((n.factorial : ℝ) / Real.Gamma ((n : ℝ) - α + 1)) *
          (x ^ ((n : ℝ) - β) / Real.Gamma ((n : ℝ) - β - α + ν + 1)) := by
        rw [hfac, heq1, heq2]
        field_simp [hG_ne]

/-- Lowering identity for `fracHyperLaguerreMonomial` under the 3-parameter fractional Laguerre
operator (Section 4, eq. (4.4)): for $\alpha < 1$, $\beta > 0$ with $\beta < 1$,
$\nu > \alpha - \beta$, $n \ge 1$, and $x > 0$,
${}_t\hat{D}_{\alpha,\beta,\nu} \tilde{l}^{(\alpha,\beta,\nu)}_{+,n}(x) =
\tilde{l}^{(\alpha,\beta,\nu)}_{+,n - 1}(x)$. -/
theorem hyperBesselDeriv_fracHyperLaguerreMonomial {α β ν x : ℝ}
    (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hν : α - β < ν) {n : ℕ} (hn : 1 ≤ n)
    (hx : 0 < x) :
    hyperBesselDeriv α β ν (fracHyperLaguerreMonomial α β ν n) x =
      fracHyperLaguerreMonomial α β ν (n - 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hγ : 0 < β * ((m + 1 : ℕ) : ℝ) := by positivity
  have hγν : 0 < β * ((m + 1 : ℕ) : ℝ) - α + ν := by
    have : 0 ≤ β * (m : ℝ) := by positivity
    push_cast
    linarith
  have hfun : fracHyperLaguerreMonomial α β ν (m + 1) =
      fun u : ℝ ↦ hyperBesselCoeff α β ν (m + 1) * u ^ (β * ((m + 1 : ℕ) : ℝ)) := by
    ext u
    rw [fracHyperLaguerreMonomial_def]
  rw [hyperBesselDeriv_def, hfun]
  have h1 : (fun s : ℝ ↦ s ^ ν * MeasureTheory.caputoDeriv α 0
      (fun u : ℝ ↦ hyperBesselCoeff α β ν (m + 1) * u ^ (β * ((m + 1 : ℕ) : ℝ))) s) =
      fun s : ℝ ↦ hyperBesselCoeff α β ν (m + 1) *
        (s ^ ν * MeasureTheory.caputoDeriv α 0
          (fun u : ℝ ↦ u ^ (β * ((m + 1 : ℕ) : ℝ))) s) := by
    ext s
    rw [caputoDeriv_zero_const_mul]
    ring
  rw [h1, caputoDeriv_zero_const_mul]
  have hbase := hyperBesselDeriv_rpow hα1 hβ1 hγ hγν hx
  rw [hyperBesselDeriv_def] at hbase
  have hexp : β * ((m + 1 : ℕ) : ℝ) - β = β * (m : ℝ) := by
    push_cast
    ring
  calc x ^ (α - ν) * (hyperBesselCoeff α β ν (m + 1) *
        MeasureTheory.caputoDeriv β 0 (fun s : ℝ ↦
          s ^ ν * MeasureTheory.caputoDeriv α 0
            (fun u : ℝ ↦ u ^ (β * ((m + 1 : ℕ) : ℝ))) s) x)
      = hyperBesselCoeff α β ν (m + 1) *
          (x ^ (α - ν) * MeasureTheory.caputoDeriv β 0 (fun s : ℝ ↦
            s ^ ν * MeasureTheory.caputoDeriv α 0
              (fun u : ℝ ↦ u ^ (β * ((m + 1 : ℕ) : ℝ))) s) x) := by ring
    _ = hyperBesselCoeff α β ν (m + 1) *
          ((Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1) /
            Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1 - α)) *
            (Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1) /
              Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1 - β)) *
            x ^ (β * ((m + 1 : ℕ) : ℝ) - β)) := by rw [hbase]
    _ = (hyperBesselCoeff α β ν (m + 1) *
          (Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1) /
            Real.Gamma (β * ((m + 1 : ℕ) : ℝ) + 1 - α)) *
          (Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1) /
            Real.Gamma (β * ((m + 1 : ℕ) : ℝ) - α + ν + 1 - β))) *
          x ^ (β * (m : ℝ)) := by
        rw [hexp]
        ring
    _ = fracHyperLaguerreMonomial α β ν m x := by
        rw [hyperBesselCoeff_step hα1 hβ0 hν m, fracHyperLaguerreMonomial_def]

end Papers.arxiv_2409_02928
