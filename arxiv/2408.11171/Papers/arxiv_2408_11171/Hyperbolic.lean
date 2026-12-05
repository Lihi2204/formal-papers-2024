module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v1), https://arxiv.org/abs/2408.11171v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11171.WaveDefs
public import Papers.arxiv_2408_11171.LaplaceBVP
public import Papers.arxiv_2408_11171.HyperbolicUniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hyperbolic PDEs with Time Delay: DNWR and NNWR Convergence (`arXiv:2408.11171v1`)

This module formalizes the equal-subdomain DNWR and NNWR convergence theorems and Laplace-domain
amplification formulas for hyperbolic PDEs with time delay in Lean with standard axioms.
Unconditional energy uniqueness lives in `HyperbolicUniqueness`, and Bromwich classical existence,
wave benchmark instantiations, and the literal-sign counterexample live in `HyperbolicExistence`.

## Main declarations

* `hyperbolic_dnwr_step`, `hyperbolic_dnwr_interface_eq`, `hyperbolic_dnwr_linear_convergence`,
  `hyperbolic_dnwr_subdomain_linear_convergence`, `hyperbolic_dnwr_two_iter_convergence`,
  `hyperbolic_dnwr_model_error_convergence`
* `hyperbolic_nnwr_step`, `hyperbolic_nnwr_interface_eq`, `hyperbolic_nnwr_linear_convergence`,
  `hyperbolic_nnwr_subdomain_linear_convergence`, `hyperbolic_nnwr_two_iter_convergence`,
  `hyperbolic_nnwr_model_error_convergence`
* `laplace_hyperbolic_dnwr_iter`, `laplace_hyperbolic_nnwr_iter`

## Source correspondence

* `templateArxiv.tex`: Section 3 (`\label{eq_9}`–`\label{eq_15}`,
  Theorem 3 `\label{thm:thmdnwr}`, Theorem 4 `\label{thm:thmnnwr}`).

## Formalization notes

* In `\label{eq_14}` (line 446), the printed Neumann boundary condition omits the outward-normal
  minus sign on `Ω_2` used in the solution formula on line 472. Here `IsHyperbolicNNWRSeq` encodes
  the outward-normal sign `-∂_x φ_2^k(0, t) = ∂_x e_1^k(0, t) - ∂_x e_2^k(0, t)`, while the literal
  unoriented sign is refuted in `HyperbolicExistence`; see `Papers/arxiv_2408_11171/README.md`
  (`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_2408_11171

open Complex Filter MeasureTheory Set Topology

/-! ### 2. Theorems 3 & 4: Equal-Subdomain DNWR and NNWR Convergence -/

/-- One-step equal-subdomain (`a = b`) hyperbolic DNWR reflection identity:
`e₂ (k + 1) 0 t = -h k t` and `h (k + 1) t = (1 - 2 * θ) * h k t` on `(0, T)`. -/
theorem hyperbolic_dnwr_step {a b c lam τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsHyperbolicDNWRSeq a b c lam τ T θ h e₁ e₂) (k : ℕ) :
    (∀ t ∈ Ioo 0 T, e₂ (k + 1) 0 t = -h k t) ∧
    (∀ t ∈ Ioo 0 T, h (k + 1) t = (1 - 2 * θ) * h k t) := by
  subst hab
  obtain ⟨he₁, he₂, hupd⟩ := (isHyperbolicDNWRSeq_iff a a c lam τ T θ h e₁ e₂).mp hseq k
  obtain ⟨hrefl, htrace⟩ := isHyperbolicNeumannRightSol_neg_reflectOrigin_of_dirichletLeft he₁
  have huniq : ∀ t ∈ Ioo 0 T, e₂ (k + 1) 0 t = -h k t := by
    intro t ht
    have hT : 0 < T := ht.1.trans ht.2
    have heq := hyperbolic_neumann_right_unique ha hτ he₂ hrefl 0 (left_mem_Icc.mpr ha.le) t
      ⟨by linarith [ht.1], ht.2⟩
    exact heq.trans (htrace t ht)
  refine ⟨huniq, fun t ht ↦ ?_⟩
  rw [hupd t ht, dnwrUpdate_of_neg θ (h k) (fun s ↦ e₂ (k + 1) 0 s) (huniq t ht)]

/-- Exact equal-subdomain (`a = b`) hyperbolic DNWR interface error formula
`h k t = (1 - 2 * θ)^k * h 0 t` for all `k : ℕ` and `t ∈ (0, T)`. -/
theorem hyperbolic_dnwr_interface_eq {a b c lam τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsHyperbolicDNWRSeq a b c lam τ T θ h e₁ e₂) :
    ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = (1 - 2 * θ) ^ k * h 0 t :=
  iter_eq_pow_mul fun k ↦ (hyperbolic_dnwr_step ha hab hτ hseq k).2

/-- Equal-subdomain (`a = b`) hyperbolic DNWR linear convergence: for `θ ∈ (0, 1) \ {1 / 2}`,
the hyperbolic DNWR interface error converges linearly to `0` at every `t ∈ (0, T)` with exact
contraction factor `0 < |1 - 2 * θ| < 1`. -/
theorem hyperbolic_dnwr_linear_convergence {a b c lam τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hθhalf : θ ≠ 1 / 2)
    (hseq : IsHyperbolicDNWRSeq a b c lam τ T θ h e₁ e₂) :
    0 < |1 - 2 * θ| ∧ |1 - 2 * θ| < 1 ∧
      (∀ k : ℕ, ∀ t ∈ Ioo 0 T, |h k t| = |1 - 2 * θ| ^ k * |h 0 t|) ∧
      (∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ h k t) atTop (𝓝 0)) := by
  have hstep : ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h (k + 1) t = (1 - 2 * θ) * h k t :=
    fun k ↦ (hyperbolic_dnwr_step ha hab hτ hseq k).2
  exact ⟨abs_one_sub_two_mul_pos hθhalf, abs_one_sub_two_mul_lt_one hθ₀ hθ₁,
    fun k t ht ↦ abs_succ_of_geometric_iter hstep k ht,
    fun t ht ↦ tendsto_geometric_of_iter (abs_one_sub_two_mul_lt_one hθ₀ hθ₁) hstep ht⟩

/-- Subdomain linear convergence of equal-subdomain (`a = b`) hyperbolic DNWR: for `θ ∈ (0, 1)`,
both subdomain errors `e₁ k x t` on `[-a, 0]` and `e₂ k x t` on `[0, b]` converge to `0` for all
`t ∈ [-τ, T)`. -/
theorem hyperbolic_dnwr_subdomain_linear_convergence {a b c lam τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hseq : IsHyperbolicDNWRSeq a b c lam τ T θ h e₁ e₂) :
    (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₁ k x t) atTop (𝓝 0)) ∧
    (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₂ k x t) atTop (𝓝 0)) := by
  subst hab
  have hlt := abs_one_sub_two_mul_lt_one hθ₀ hθ₁
  have he₁_scale : ∀ k : ℕ, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T,
      e₁ (k + 1) x t = (1 - 2 * θ) ^ k * e₁ 1 x t := by
    intro k x hx t ht
    obtain ⟨he₁_0, _, _⟩ := (isHyperbolicDNWRSeq_iff a a c lam τ T θ h e₁ e₂).mp hseq 0
    obtain ⟨he₁_k, _, _⟩ := (isHyperbolicDNWRSeq_iff a a c lam τ T θ h e₁ e₂).mp hseq k
    have hmul := isHyperbolicDirichletLeftSol_const_mul ((1 - 2 * θ) ^ k) he₁_0
    rcases (isHyperbolicDirichletLeftSol_iff a c lam τ T _ _).mp hmul with
      ⟨hm1, hm2, hmpde, hmhist, hmvel, hmout, hmint⟩
    have hcongr : IsHyperbolicDirichletLeftSol a c lam τ T (h k)
        (fun y s ↦ (1 - 2 * θ) ^ k * e₁ 1 y s) :=
      (isHyperbolicDirichletLeftSol_iff a c lam τ T _ _).mpr
        ⟨hm1, hm2, hmpde, hmhist, hmvel, hmout, fun s hs ↦ by
          rw [hmint s hs, hyperbolic_dnwr_interface_eq ha rfl hτ hseq k s hs]⟩
    exact hyperbolic_dirichlet_left_unique ha hτ he₁_k hcongr x hx t ht
  have he₂_refl : ∀ k : ℕ, ∀ x ∈ Icc 0 a, ∀ t ∈ Ico (-τ) T,
      e₂ (k + 1) x t = -reflectOrigin (e₁ (k + 1)) x t := by
    intro k x hx t ht
    obtain ⟨he₁_k, he₂_k, _⟩ := (isHyperbolicDNWRSeq_iff a a c lam τ T θ h e₁ e₂).mp hseq k
    exact hyperbolic_neumann_right_unique ha hτ he₂_k
      (isHyperbolicNeumannRightSol_neg_reflectOrigin_of_dirichletLeft he₁_k).1 x hx t ht
  have hlim {g : ℕ → ℝ} (hg : ∀ k, g (k + 1) = (1 - 2 * θ) ^ k * g 1) :
      Tendsto g atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, funext hg]
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (g 1)
  refine ⟨fun x hx t ht ↦ hlim fun k ↦ he₁_scale k x hx t ht, fun x hx t ht ↦ hlim fun k ↦ ?_⟩
  rw [he₂_refl k x hx t ht, he₂_refl 0 x hx t ht, reflectOrigin_apply, reflectOrigin_apply,
    he₁_scale k (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht]
  ring

/-- Equal-subdomain (`a = b`) hyperbolic DNWR two-iteration convergence: at `θ = 1 / 2`, the
hyperbolic DNWR interface trace vanishes for all `k ≥ 1` and both subdomain errors vanish
identically for all `k ≥ 2`, irrespective of the time window `T`. -/
theorem hyperbolic_dnwr_two_iter_convergence {a b c lam τ T : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsHyperbolicDNWRSeq a b c lam τ T (1 / 2) h e₁ e₂) :
    (∀ k ≥ 1, ∀ t ∈ Ioo 0 T, h k t = 0) ∧
    (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, e₁ k x t = 0) ∧
    (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, e₂ k x t = 0) := by
  subst hab
  have hh : ∀ k ≥ 1, ∀ t ∈ Ioo 0 T, h k t = 0 := by
    intro k hk t ht
    rw [hyperbolic_dnwr_interface_eq ha rfl hτ hseq k t ht, one_sub_two_mul_half,
      zero_pow (by omega), zero_mul]
  have he₁ : ∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, e₁ k x t = 0 := by
    intro k hk x hx t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨he₁m, _, _⟩ := (isHyperbolicDNWRSeq_iff a a c lam τ T (1 / 2) h e₁ e₂).mp hseq (m + 1)
    have hzero : IsHyperbolicDirichletLeftSol a c lam τ T (h (m + 1)) 0 := by
      refine (isHyperbolicDirichletLeftSol_iff a c lam τ T (h (m + 1)) 0).mpr ?_
      have hz := (isHyperbolicDirichletLeftSol_iff a c lam τ T 0 0).mp
        (isHyperbolicDirichletLeftSol_zero a c lam τ T)
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
        fun s hs ↦ (hh (m + 1) (by omega) s hs).symm⟩
    exact hyperbolic_dirichlet_left_unique ha hτ he₁m hzero x hx t ht
  have he₂ : ∀ k ≥ 2, ∀ x ∈ Icc 0 a, ∀ t ∈ Ico (-τ) T, e₂ k x t = 0 := by
    intro k hk x hx t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨_, he₂m, _⟩ := (isHyperbolicDNWRSeq_iff a a c lam τ T (1 / 2) h e₁ e₂).mp hseq (m + 1)
    have hbnd : ∀ s ∈ Ioo 0 T, boundarySpatialDeriv (e₁ (m + 2)) (Icc (-a) 0) 0 s = 0 := by
      intro s hs
      have h_eq : EqOn (fun y ↦ e₁ (m + 2) y s) 0 (Icc (-a) 0) := fun y hy ↦
        he₁ (m + 2) (by omega) y hy s ⟨by linarith [hs.1], hs.2⟩
      have hderiv : HasDerivWithinAt (fun y ↦ e₁ (m + 2) y s) 0 (Icc (-a) 0) 0 :=
        (hasDerivWithinAt_const 0 (Icc (-a) 0) (0 : ℝ)).congr h_eq
          (h_eq (right_mem_Icc.mpr (by linarith)))
      rw [boundarySpatialDeriv_apply]
      exact hderiv.derivWithin (uniqueDiffOn_Icc (by linarith) 0 (right_mem_Icc.mpr (by linarith)))
    have hzero : IsHyperbolicNeumannRightSol a c lam τ T
        (fun s ↦ boundarySpatialDeriv (e₁ (m + 2)) (Icc (-a) 0) 0 s) 0 := by
      refine (isHyperbolicNeumannRightSol_iff a c lam τ T _ 0).mpr ?_
      have hz := (isHyperbolicNeumannRightSol_iff a c lam τ T 0 0).mp
        (isHyperbolicNeumannRightSol_zero a c lam τ T)
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
        fun s hs ↦ by rw [hz.2.2.2.2.2.2 s hs, Pi.zero_apply, hbnd s hs]⟩
    exact hyperbolic_neumann_right_unique ha hτ he₂m hzero x hx t ht
  exact ⟨hh, he₁, he₂⟩

/-- Error-reduction corollary for the inhomogeneous hyperbolic delay model problem under DNWR. -/
theorem hyperbolic_dnwr_model_error_convergence {a b c lam τ T θ : ℝ}
    {f φ φ_t : ℝ → ℝ → ℝ} {g_left h_right : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {u₁ u₂ : ℕ → ℝ → ℝ → ℝ} {h : ℕ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hτ : 0 < τ) (hT : 0 < T)
    (hu : IsHyperbolicDelayModelSol a b c lam τ T f φ φ_t g_left h_right u)
    (hu_err₁ : ∀ k : ℕ, IsHyperbolicDirichletLeftSol a c lam τ T (h k)
      (fun x t ↦ u₁ (k + 1) x t - u x t))
    (hu_err₂ : ∀ k : ℕ, IsHyperbolicNeumannRightSol b c lam τ T
      (fun t ↦ boundarySpatialDeriv (fun x t ↦ u₁ (k + 1) x t - u x t) (Icc (-a) 0) 0 t)
      (fun x t ↦ u₂ (k + 1) x t - u x t))
    (h_upd : ∀ k : ℕ, ∀ t ∈ Ioo 0 T,
      h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ u₂ (k + 1) 0 s - u 0 s) t) :
    (∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = (1 - 2 * θ) ^ k * h 0 t) ∧
      (∀ u_alt : ℝ → ℝ → ℝ,
        IsHyperbolicDelayModelSol a b c lam τ T f φ φ_t g_left h_right u_alt →
        IsHyperbolicDelayModelSol a b c lam τ T 0 0 0 0 0 (fun x t ↦ u_alt x t - u x t)) := by
  have hseq : IsHyperbolicDNWRSeq a b c lam τ T θ h
      (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) :=
    (isHyperbolicDNWRSeq_iff a b c lam τ T θ h _ _).mpr
      fun k ↦ ⟨hu_err₁ k, hu_err₂ k, h_upd k⟩
  exact ⟨hyperbolic_dnwr_interface_eq ha hab hτ hseq,
    fun u_alt halt ↦ isHyperbolicDelayModelSol_sub hT halt hu⟩

/-- One-step equal-subdomain (`a = b`) hyperbolic NNWR reflection identity:
`φ₁ (k + 1) 0 t = 2 * e₁ (k + 1) 0 t`, `φ₂ (k + 1) 0 t = 2 * e₁ (k + 1) 0 t`, and
`h (k + 1) t = (1 - 4 * θ) * h k t` on `(0, T)`. -/
theorem hyperbolic_nnwr_step {a b c lam τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsHyperbolicNNWRSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂) (k : ℕ) :
    (∀ t ∈ Ioo 0 T, φ₁ (k + 1) 0 t = 2 * h k t) ∧
    (∀ t ∈ Ioo 0 T, φ₂ (k + 1) 0 t = 2 * h k t) ∧
    (∀ t ∈ Ioo 0 T, h (k + 1) t = (1 - 4 * θ) * h k t) := by
  subst hab
  obtain ⟨he₁, he₂, hφ₁, hφ₂, hupd⟩ :=
    (isHyperbolicNNWRSeq_iff a a c lam τ T θ h e₁ e₂ φ₁ φ₂).mp hseq k
  rcases (isHyperbolicDirichletLeftSol_iff a c lam τ T (h k) (e₁ (k + 1))).mp he₁ with
    ⟨he₁_c1, he₁_c2, he₁_pde, he₁_hist, he₁_vel, he₁_out, he₁_int⟩
  rcases (isHyperbolicNeumannLeftSol_iff a c lam τ T _ (φ₁ (k + 1))).mp hφ₁ with
    ⟨hφ₁_c1, hφ₁_c2, hφ₁_pde, hφ₁_hist, hφ₁_vel, hφ₁_out, hφ₁_flux⟩
  rcases (isHyperbolicNeumannRightSol_iff a c lam τ T _ (φ₂ (k + 1))).mp hφ₂ with
    ⟨hφ₂_c1, hφ₂_c2, hφ₂_pde, hφ₂_hist, hφ₂_vel, hφ₂_out, hφ₂_flux⟩
  have he₂_eq : ∀ x ∈ Icc 0 a, ∀ t ∈ Ico (-τ) T, e₂ (k + 1) x t = reflectOrigin (e₁ (k + 1)) x t :=
    fun x hx t ht ↦ hyperbolic_dirichlet_right_unique ha hτ he₂
      (isHyperbolicDirichletRightSol_reflectOrigin he₁) x hx t ht
  have hflux_eq : ∀ t ∈ Ioo 0 T,
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 a) 0 t =
      2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t := by
    intro t ht
    have htS : t ∈ Ico (-τ) T := ⟨by linarith [ht.1], ht.2⟩
    have h_bd_eq : boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 a) 0 t =
        boundarySpatialDeriv (reflectOrigin (e₁ (k + 1))) (Icc 0 a) 0 t := by
      simp only [boundarySpatialDeriv_apply]
      exact derivWithin_congr (fun y hy ↦ he₂_eq y hy t htS)
        (he₂_eq 0 (left_mem_Icc.mpr ha.le) t htS)
    rw [h_bd_eq, boundarySpatialDeriv_Icc_right_reflectOrigin]
    ring
  have h2e₁_left : IsHyperbolicNeumannLeftSol a c lam τ T
      (fun t ↦ 2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
      (fun x t ↦ 2 * e₁ (k + 1) x t) := by
    refine isHyperbolicNeumannLeftSol_const_mul 2 ?_
    exact (isHyperbolicNeumannLeftSol_iff a c lam τ T _ _).mpr
      ⟨he₁_c1, he₁_c2, he₁_pde, he₁_hist, he₁_vel, he₁_out, fun _ _ ↦ rfl⟩
  have hφ₁_sol : IsHyperbolicNeumannLeftSol a c lam τ T
      (fun t ↦ 2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (φ₁ (k + 1)) := by
    refine (isHyperbolicNeumannLeftSol_iff a c lam τ T _ _).mpr
      ⟨hφ₁_c1, hφ₁_c2, hφ₁_pde, hφ₁_hist, hφ₁_vel, hφ₁_out, fun t ht ↦ ?_⟩
    rw [hφ₁_flux t ht, hflux_eq t ht]
  have hφ₁_trace : ∀ t ∈ Ioo 0 T, φ₁ (k + 1) 0 t = 2 * h k t := by
    intro t ht
    have heq := hyperbolic_neumann_left_unique ha hτ hφ₁_sol h2e₁_left
      0 (right_mem_Icc.mpr (by linarith)) t ⟨by linarith [ht.1], ht.2⟩
    rw [heq, he₁_int t ht]
  have h2e₁_right' : IsHyperbolicNeumannRightSol a c lam τ T
      (fun t ↦ -(2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t))
      (fun x t ↦ 2 * reflectOrigin (e₁ (k + 1)) x t) := by
    have hrefl := isHyperbolicNeumannRightSol_reflectOrigin
      ((isHyperbolicNeumannLeftSol_iff a c lam τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (e₁ (k + 1))).mpr
        ⟨he₁_c1, he₁_c2, he₁_pde, he₁_hist, he₁_vel, he₁_out, fun _ _ ↦ rfl⟩)
    have h2 := isHyperbolicNeumannRightSol_const_mul 2 hrefl
    rcases (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mp h2 with
      ⟨h2_c1, h2_c2, h2_pde, h2_hist, h2_vel, h2_out, h2_flux⟩
    refine (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mpr
      ⟨h2_c1, h2_c2, h2_pde, h2_hist, h2_vel, h2_out, fun t ht ↦ ?_⟩
    rw [h2_flux t ht]; ring
  have hφ₂_sol : IsHyperbolicNeumannRightSol a c lam τ T
      (fun t ↦ -(2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)) (φ₂ (k + 1)) := by
    refine (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mpr
      ⟨hφ₂_c1, hφ₂_c2, hφ₂_pde, hφ₂_hist, hφ₂_vel, hφ₂_out, fun t ht ↦ ?_⟩
    rw [hφ₂_flux t ht, hflux_eq t ht]
  have hφ₂_trace : ∀ t ∈ Ioo 0 T, φ₂ (k + 1) 0 t = 2 * h k t := by
    intro t ht
    have heq := hyperbolic_neumann_right_unique ha hτ hφ₂_sol h2e₁_right'
      0 (left_mem_Icc.mpr ha.le) t ⟨by linarith [ht.1], ht.2⟩
    simpa [reflectOrigin_apply, he₁_int t ht] using heq
  refine ⟨hφ₁_trace, hφ₂_trace, fun t ht ↦ ?_⟩
  rw [hupd t ht, nnwrUpdate_of_two_add_two θ (h k)
    (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) (hφ₁_trace t ht) (hφ₂_trace t ht)]

/-- Exact equal-subdomain (`a = b`) hyperbolic NNWR interface error formula
`h k t = (1 - 4 * θ)^k * h 0 t` for all `k : ℕ` and `t ∈ (0, T)`. -/
theorem hyperbolic_nnwr_interface_eq {a b c lam τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsHyperbolicNNWRSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂) :
    ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = (1 - 4 * θ) ^ k * h 0 t :=
  iter_eq_pow_mul fun k ↦ (hyperbolic_nnwr_step ha hab hτ hseq k).2.2

/-- Equal-subdomain (`a = b`) hyperbolic NNWR linear convergence: for `θ ∈ (0, 1 / 2) \ {1 / 4}`,
the hyperbolic NNWR interface error converges linearly to `0` at every `t ∈ (0, T)` with exact
contraction factor `0 < |1 - 4 * θ| < 1`. -/
theorem hyperbolic_nnwr_linear_convergence {a b c lam τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2) (hθquarter : θ ≠ 1 / 4)
    (hseq : IsHyperbolicNNWRSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂) :
    0 < |1 - 4 * θ| ∧ |1 - 4 * θ| < 1 ∧
      (∀ k : ℕ, ∀ t ∈ Ioo 0 T, |h k t| = |1 - 4 * θ| ^ k * |h 0 t|) ∧
      (∀ t ∈ Ioo 0 T, Tendsto (fun k ↦ h k t) atTop (𝓝 0)) := by
  have hstep : ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h (k + 1) t = (1 - 4 * θ) * h k t :=
    fun k ↦ (hyperbolic_nnwr_step ha hab hτ hseq k).2.2
  exact ⟨abs_one_sub_four_mul_pos hθquarter, abs_one_sub_four_mul_lt_one hθ₀ hθ₁,
    fun k t ht ↦ abs_succ_of_geometric_iter hstep k ht,
    fun t ht ↦ tendsto_geometric_of_iter (abs_one_sub_four_mul_lt_one hθ₀ hθ₁) hstep ht⟩

private lemma hyperbolic_nnwr_subdomain_rels {a c lam τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (hseq : IsHyperbolicNNWRSeq a a c lam τ T θ h e₁ e₂ φ₁ φ₂) (k : ℕ) :
    (∀ x ∈ Icc 0 a, ∀ t ∈ Ico (-τ) T, e₂ (k + 1) x t = reflectOrigin (e₁ (k + 1)) x t) ∧
    (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, φ₁ (k + 1) x t = 2 * e₁ (k + 1) x t) ∧
    (∀ x ∈ Icc 0 a, ∀ t ∈ Ico (-τ) T,
      φ₂ (k + 1) x t = 2 * reflectOrigin (e₁ (k + 1)) x t) := by
  obtain ⟨he₁, he₂, hφ₁, hφ₂, _⟩ :=
    (isHyperbolicNNWRSeq_iff a a c lam τ T θ h e₁ e₂ φ₁ φ₂).mp hseq k
  rcases (isHyperbolicDirichletLeftSol_iff a c lam τ T (h k) (e₁ (k + 1))).mp he₁ with
    ⟨he₁_c1, he₁_c2, he₁_pde, he₁_hist, he₁_vel, he₁_out, _⟩
  rcases (isHyperbolicNeumannLeftSol_iff a c lam τ T _ (φ₁ (k + 1))).mp hφ₁ with
    ⟨hφ₁_c1, hφ₁_c2, hφ₁_pde, hφ₁_hist, hφ₁_vel, hφ₁_out, hφ₁_flux⟩
  rcases (isHyperbolicNeumannRightSol_iff a c lam τ T _ (φ₂ (k + 1))).mp hφ₂ with
    ⟨hφ₂_c1, hφ₂_c2, hφ₂_pde, hφ₂_hist, hφ₂_vel, hφ₂_out, hφ₂_flux⟩
  have he₂_eq : ∀ x ∈ Icc 0 a, ∀ t ∈ Ico (-τ) T,
      e₂ (k + 1) x t = reflectOrigin (e₁ (k + 1)) x t :=
    hyperbolic_dirichlet_right_unique ha hτ he₂ (isHyperbolicDirichletRightSol_reflectOrigin he₁)
  have hflux_eq : ∀ t ∈ Ioo 0 T,
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 a) 0 t =
      2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t := by
    intro t ht
    have htS : t ∈ Ico (-τ) T := ⟨by linarith [ht.1], ht.2⟩
    have h_bd_eq : boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 a) 0 t =
        boundarySpatialDeriv (reflectOrigin (e₁ (k + 1))) (Icc 0 a) 0 t := by
      simp only [boundarySpatialDeriv_apply]
      exact derivWithin_congr (fun y hy ↦ he₂_eq y hy t htS)
        (he₂_eq 0 (left_mem_Icc.mpr ha.le) t htS)
    rw [h_bd_eq, boundarySpatialDeriv_Icc_right_reflectOrigin]
    ring
  have h2e₁_left : IsHyperbolicNeumannLeftSol a c lam τ T
      (fun t ↦ 2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
      (fun x t ↦ 2 * e₁ (k + 1) x t) :=
    isHyperbolicNeumannLeftSol_const_mul 2 ((isHyperbolicNeumannLeftSol_iff a c lam τ T _ _).mpr
      ⟨he₁_c1, he₁_c2, he₁_pde, he₁_hist, he₁_vel, he₁_out, fun _ _ ↦ rfl⟩)
  have hφ₁_sol : IsHyperbolicNeumannLeftSol a c lam τ T
      (fun t ↦ 2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (φ₁ (k + 1)) :=
    (isHyperbolicNeumannLeftSol_iff a c lam τ T _ _).mpr
      ⟨hφ₁_c1, hφ₁_c2, hφ₁_pde, hφ₁_hist, hφ₁_vel, hφ₁_out,
        fun t ht ↦ (hφ₁_flux t ht).trans (hflux_eq t ht)⟩
  have h2e₁_right : IsHyperbolicNeumannRightSol a c lam τ T
      (fun t ↦ -(2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t))
      (fun x t ↦ 2 * reflectOrigin (e₁ (k + 1)) x t) := by
    have h2 := isHyperbolicNeumannRightSol_const_mul 2 (isHyperbolicNeumannRightSol_reflectOrigin
      ((isHyperbolicNeumannLeftSol_iff a c lam τ T _ (e₁ (k + 1))).mpr
        ⟨he₁_c1, he₁_c2, he₁_pde, he₁_hist, he₁_vel, he₁_out, fun _ _ ↦ rfl⟩))
    rcases (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mp h2 with
      ⟨h2_c1, h2_c2, h2_pde, h2_hist, h2_vel, h2_out, h2_flux⟩
    exact (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mpr
      ⟨h2_c1, h2_c2, h2_pde, h2_hist, h2_vel, h2_out, fun t ht ↦ by rw [h2_flux t ht]; ring⟩
  have hφ₂_sol : IsHyperbolicNeumannRightSol a c lam τ T
      (fun t ↦ -(2 * boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)) (φ₂ (k + 1)) :=
    (isHyperbolicNeumannRightSol_iff a c lam τ T _ _).mpr
      ⟨hφ₂_c1, hφ₂_c2, hφ₂_pde, hφ₂_hist, hφ₂_vel, hφ₂_out,
        fun t ht ↦ (hφ₂_flux t ht).trans (congrArg Neg.neg (hflux_eq t ht))⟩
  exact ⟨he₂_eq, hyperbolic_neumann_left_unique ha hτ hφ₁_sol h2e₁_left,
    hyperbolic_neumann_right_unique ha hτ hφ₂_sol h2e₁_right⟩

/-- Subdomain linear convergence of equal-subdomain (`a = b`) hyperbolic NNWR: for
`θ ∈ (0, 1 / 2)`, all four subdomain fields `e₁`, `φ₁` on `[-a, 0]` and `e₂`, `φ₂` on `[0, b]`
converge to `0` for all `t ∈ [-τ, T)`. -/
theorem hyperbolic_nnwr_subdomain_linear_convergence {a b c lam τ T θ : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2)
    (hseq : IsHyperbolicNNWRSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂) :
    (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₁ k x t) atTop (𝓝 0)) ∧
    (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ e₂ k x t) atTop (𝓝 0)) ∧
    (∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ φ₁ k x t) atTop (𝓝 0)) ∧
    (∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, Tendsto (fun k ↦ φ₂ k x t) atTop (𝓝 0)) := by
  subst hab
  have hlt := abs_one_sub_four_mul_lt_one hθ₀ hθ₁
  have he₁_scale : ∀ k : ℕ, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T,
      e₁ (k + 1) x t = (1 - 4 * θ) ^ k * e₁ 1 x t := by
    intro k x hx t ht
    obtain ⟨he₁_0, _⟩ := (isHyperbolicNNWRSeq_iff a a c lam τ T θ h e₁ e₂ φ₁ φ₂).mp hseq 0
    obtain ⟨he₁_k, _⟩ := (isHyperbolicNNWRSeq_iff a a c lam τ T θ h e₁ e₂ φ₁ φ₂).mp hseq k
    have hmul := isHyperbolicDirichletLeftSol_const_mul ((1 - 4 * θ) ^ k) he₁_0
    rcases (isHyperbolicDirichletLeftSol_iff a c lam τ T _ _).mp hmul with
      ⟨hm1, hm2, hmpde, hmhist, hmvel, hmout, hmint⟩
    have hcongr : IsHyperbolicDirichletLeftSol a c lam τ T (h k)
        (fun y s ↦ (1 - 4 * θ) ^ k * e₁ 1 y s) :=
      (isHyperbolicDirichletLeftSol_iff a c lam τ T _ _).mpr
        ⟨hm1, hm2, hmpde, hmhist, hmvel, hmout, fun s hs ↦ by
          rw [hmint s hs, hyperbolic_nnwr_interface_eq ha rfl hτ hseq k s hs]⟩
    exact hyperbolic_dirichlet_left_unique ha hτ he₁_k hcongr x hx t ht
  have hlim {g : ℕ → ℝ} (hg : ∀ k, g (k + 1) = (1 - 4 * θ) ^ k * g 1) :
      Tendsto g atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1, funext hg]
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (g 1)
  refine ⟨fun x hx t ht ↦ hlim fun k ↦ he₁_scale k x hx t ht,
    fun x hx t ht ↦ hlim fun k ↦ ?_,
    fun x hx t ht ↦ hlim fun k ↦ ?_,
    fun x hx t ht ↦ hlim fun k ↦ ?_⟩
  · rw [(hyperbolic_nnwr_subdomain_rels ha hτ hseq k).1 x hx t ht,
      (hyperbolic_nnwr_subdomain_rels ha hτ hseq 0).1 x hx t ht,
      reflectOrigin_apply, reflectOrigin_apply,
      he₁_scale k (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht]
  · rw [(hyperbolic_nnwr_subdomain_rels ha hτ hseq k).2.1 x hx t ht,
      (hyperbolic_nnwr_subdomain_rels ha hτ hseq 0).2.1 x hx t ht, he₁_scale k x hx t ht]
    ring
  · rw [(hyperbolic_nnwr_subdomain_rels ha hτ hseq k).2.2 x hx t ht,
      (hyperbolic_nnwr_subdomain_rels ha hτ hseq 0).2.2 x hx t ht,
      reflectOrigin_apply, reflectOrigin_apply,
      he₁_scale k (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht]
    ring

/-- Equal-subdomain (`a = b`) hyperbolic NNWR two-iteration convergence: at `θ = 1 / 4`, the
hyperbolic NNWR interface trace vanishes for all `k ≥ 1` and all four subdomain fields
(`e₁`, `e₂`, `φ₁`, `φ₂`) vanish identically for all `k ≥ 2`, irrespective of `T`. -/
theorem hyperbolic_nnwr_two_iter_convergence {a b c lam τ T : ℝ} {h : ℕ → ℝ → ℝ}
    {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hab : a = b) (hτ : 0 < τ)
    (hseq : IsHyperbolicNNWRSeq a b c lam τ T (1 / 4) h e₁ e₂ φ₁ φ₂) :
    (∀ k ≥ 1, ∀ t ∈ Ioo 0 T, h k t = 0) ∧
    (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, e₁ k x t = 0) ∧
    (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, e₂ k x t = 0) ∧
    (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, φ₁ k x t = 0) ∧
    (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t ∈ Ico (-τ) T, φ₂ k x t = 0) := by
  subst hab
  have hh : ∀ k ≥ 1, ∀ t ∈ Ioo 0 T, h k t = 0 := by
    intro k hk t ht
    rw [hyperbolic_nnwr_interface_eq ha rfl hτ hseq k t ht, one_sub_four_mul_quarter,
      zero_pow (by omega), zero_mul]
  have he₁ : ∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, e₁ k x t = 0 := by
    intro k hk x hx t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨he₁m, _⟩ :=
      (isHyperbolicNNWRSeq_iff a a c lam τ T (1 / 4) h e₁ e₂ φ₁ φ₂).mp hseq (m + 1)
    have hzero : IsHyperbolicDirichletLeftSol a c lam τ T (h (m + 1)) 0 := by
      refine (isHyperbolicDirichletLeftSol_iff a c lam τ T (h (m + 1)) 0).mpr ?_
      have hz := (isHyperbolicDirichletLeftSol_iff a c lam τ T 0 0).mp
        (isHyperbolicDirichletLeftSol_zero a c lam τ T)
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
        fun s hs ↦ (hh (m + 1) (by omega) s hs).symm⟩
    exact hyperbolic_dirichlet_left_unique ha hτ he₁m hzero x hx t ht
  have he₂ : ∀ k ≥ 2, ∀ x ∈ Icc 0 a, ∀ t ∈ Ico (-τ) T, e₂ k x t = 0 := by
    intro k hk x hx t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨_, he₂m, _⟩ :=
      (isHyperbolicNNWRSeq_iff a a c lam τ T (1 / 4) h e₁ e₂ φ₁ φ₂).mp hseq (m + 1)
    have hzero : IsHyperbolicDirichletRightSol a c lam τ T (h (m + 1)) 0 := by
      refine (isHyperbolicDirichletRightSol_iff a c lam τ T (h (m + 1)) 0).mpr ?_
      have hz := (isHyperbolicDirichletRightSol_iff a c lam τ T 0 0).mp
        (isHyperbolicDirichletRightSol_zero a c lam τ T)
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
        fun s hs ↦ (hh (m + 1) (by omega) s hs).symm⟩
    exact hyperbolic_dirichlet_right_unique ha hτ he₂m hzero x hx t ht
  have hflux_zero : ∀ k ≥ 2, ∀ t ∈ Ioo 0 T,
      boundarySpatialDeriv (e₁ k) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ k) (Icc 0 a) 0 t = 0 := by
    intro k hk t ht
    have htS : t ∈ Ico (-τ) T := ⟨by linarith [ht.1], ht.2⟩
    have h1 : boundarySpatialDeriv (e₁ k) (Icc (-a) 0) 0 t = 0 := by
      have heq : EqOn (fun y ↦ e₁ k y t) 0 (Icc (-a) 0) := fun y hy ↦ he₁ k hk y hy t htS
      have hderiv : HasDerivWithinAt (fun y ↦ e₁ k y t) 0 (Icc (-a) 0) 0 :=
        (hasDerivWithinAt_const 0 (Icc (-a) 0) (0 : ℝ)).congr heq
          (heq (right_mem_Icc.mpr (by linarith)))
      rw [boundarySpatialDeriv_apply]
      exact hderiv.derivWithin (uniqueDiffOn_Icc (by linarith) 0 (right_mem_Icc.mpr (by linarith)))
    have h2 : boundarySpatialDeriv (e₂ k) (Icc 0 a) 0 t = 0 := by
      have heq : EqOn (fun y ↦ e₂ k y t) 0 (Icc 0 a) := fun y hy ↦ he₂ k hk y hy t htS
      have hderiv : HasDerivWithinAt (fun y ↦ e₂ k y t) 0 (Icc 0 a) 0 :=
        (hasDerivWithinAt_const 0 (Icc 0 a) (0 : ℝ)).congr heq (heq (left_mem_Icc.mpr ha.le))
      rw [boundarySpatialDeriv_apply]
      exact hderiv.derivWithin (uniqueDiffOn_Icc ha 0 (left_mem_Icc.mpr ha.le))
    rw [h1, h2, sub_zero]
  have hφ₁ : ∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t ∈ Ico (-τ) T, φ₁ k x t = 0 := by
    intro k hk x hx t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨_, _, hφ₁m, _, _⟩ :=
      (isHyperbolicNNWRSeq_iff a a c lam τ T (1 / 4) h e₁ e₂ φ₁ φ₂).mp hseq (m + 1)
    have hzero : IsHyperbolicNeumannLeftSol a c lam τ T
        (fun s ↦ boundarySpatialDeriv (e₁ (m + 2)) (Icc (-a) 0) 0 s -
          boundarySpatialDeriv (e₂ (m + 2)) (Icc 0 a) 0 s) 0 := by
      refine (isHyperbolicNeumannLeftSol_iff a c lam τ T _ 0).mpr ?_
      have hz := (isHyperbolicNeumannLeftSol_iff a c lam τ T 0 0).mp
        (isHyperbolicNeumannLeftSol_zero a c lam τ T)
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
        fun s hs ↦ by rw [hz.2.2.2.2.2.2 s hs, Pi.zero_apply, hflux_zero (m + 2) (by omega) s hs]⟩
    exact hyperbolic_neumann_left_unique ha hτ hφ₁m hzero x hx t ht
  have hφ₂ : ∀ k ≥ 2, ∀ x ∈ Icc 0 a, ∀ t ∈ Ico (-τ) T, φ₂ k x t = 0 := by
    intro k hk x hx t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨_, _, _, hφ₂m, _⟩ :=
      (isHyperbolicNNWRSeq_iff a a c lam τ T (1 / 4) h e₁ e₂ φ₁ φ₂).mp hseq (m + 1)
    have hzero : IsHyperbolicNeumannRightSol a c lam τ T
        (fun s ↦ -(boundarySpatialDeriv (e₁ (m + 2)) (Icc (-a) 0) 0 s -
          boundarySpatialDeriv (e₂ (m + 2)) (Icc 0 a) 0 s)) 0 := by
      refine (isHyperbolicNeumannRightSol_iff a c lam τ T _ 0).mpr ?_
      have hz := (isHyperbolicNeumannRightSol_iff a c lam τ T 0 0).mp
        (isHyperbolicNeumannRightSol_zero a c lam τ T)
      exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
        fun s hs ↦ by
          rw [hz.2.2.2.2.2.2 s hs, Pi.zero_apply, hflux_zero (m + 2) (by omega) s hs, neg_zero]⟩
    exact hyperbolic_neumann_right_unique ha hτ hφ₂m hzero x hx t ht
  exact ⟨hh, he₁, he₂, hφ₁, hφ₂⟩

/-- Error-reduction corollary for the inhomogeneous hyperbolic delay model problem under NNWR. -/
theorem hyperbolic_nnwr_model_error_convergence {a b c lam τ T θ : ℝ}
    {f φ φ_t : ℝ → ℝ → ℝ} {g_left h_right : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {u₁ u₂ v₁ v₂ : ℕ → ℝ → ℝ → ℝ} {h : ℕ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hτ : 0 < τ) (hT : 0 < T)
    (hu : IsHyperbolicDelayModelSol a b c lam τ T f φ φ_t g_left h_right u)
    (hu_err₁ : ∀ k : ℕ, IsHyperbolicDirichletLeftSol a c lam τ T (h k)
      (fun x t ↦ u₁ (k + 1) x t - u x t))
    (hu_err₂ : ∀ k : ℕ, IsHyperbolicDirichletRightSol b c lam τ T (h k)
      (fun x t ↦ u₂ (k + 1) x t - u x t))
    (hv_err₁ : ∀ k : ℕ, IsHyperbolicNeumannLeftSol a c lam τ T
      (fun t ↦ boundarySpatialDeriv (fun x t ↦ u₁ (k + 1) x t - u x t) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (fun x t ↦ u₂ (k + 1) x t - u x t) (Icc 0 b) 0 t) (v₁ (k + 1)))
    (hv_err₂ : ∀ k : ℕ, IsHyperbolicNeumannRightSol b c lam τ T
      (fun t ↦ -(boundarySpatialDeriv (fun x t ↦ u₁ (k + 1) x t - u x t) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (fun x t ↦ u₂ (k + 1) x t - u x t) (Icc 0 b) 0 t)) (v₂ (k + 1)))
    (h_upd : ∀ k : ℕ, ∀ t ∈ Ioo 0 T,
      h (k + 1) t = nnwrUpdate θ (h k) (fun s ↦ v₁ (k + 1) 0 s) (fun s ↦ v₂ (k + 1) 0 s) t) :
    (∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = (1 - 4 * θ) ^ k * h 0 t) ∧
      (∀ u_alt : ℝ → ℝ → ℝ,
        IsHyperbolicDelayModelSol a b c lam τ T f φ φ_t g_left h_right u_alt →
        IsHyperbolicDelayModelSol a b c lam τ T 0 0 0 0 0 (fun x t ↦ u_alt x t - u x t)) := by
  have hseq : IsHyperbolicNNWRSeq a b c lam τ T θ h
      (fun k x t ↦ u₁ k x t - u x t) (fun k x t ↦ u₂ k x t - u x t) v₁ v₂ :=
    (isHyperbolicNNWRSeq_iff a b c lam τ T θ h _ _ v₁ v₂).mpr
      fun k ↦ ⟨hu_err₁ k, hu_err₂ k, hv_err₁ k, hv_err₂ k, h_upd k⟩
  exact ⟨hyperbolic_nnwr_interface_eq ha hab hτ hseq,
    fun u_alt halt ↦ isHyperbolicDelayModelSol_sub hT halt hu⟩

/-- Unequal-subdomain (`a, b > 0`) Laplace-domain DNWR iteration and `coth`-ratio amplification
formula for `hyperbolicDispersion c lam τ z`. -/
theorem laplace_hyperbolic_dnwr_iter (θ : ℂ) {a b c lam τ : ℝ} {z : ℂ}
    (hc : c ≠ 0) (hz : z ≠ 0)
    (hsb : Complex.sinh (hyperbolicDispersion c lam τ z * b) ≠ 0)
    (hcb : Complex.cosh (hyperbolicDispersion c lam τ z * b) ≠ 0)
    (hhat : ℕ → ℂ)
    (hrec : ∀ k : ℕ, hhat (k + 1) = θ *
      intervalDNWRNeumannRight a b (hyperbolicDispersion c lam τ z) (hhat k) 0 +
      (1 - θ) * hhat k) (k : ℕ) :
    ((c : ℂ) ^ 2 * hyperbolicDispersion c lam τ z ^ 2 =
        z ^ 2 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) ∧
    hhat k = intervalDNWRFactor θ a b (hyperbolicDispersion c lam τ z) ^ k * hhat 0 ∧
    hhat k = (1 - θ - θ * (Complex.coth (hyperbolicDispersion c lam τ z * a) /
      Complex.coth (hyperbolicDispersion c lam τ z * b))) ^ k * hhat 0 := by
  have hiter := laplace_interval_dnwr_iter θ a b (hyperbolicDispersion c lam τ z) hhat hrec k
  exact ⟨hyperbolicDispersion_sq hc lam τ hz, hiter,
    hiter.trans (by rw [intervalDNWRFactor_eq_coth_div θ a hsb hcb])⟩

/-- Unequal-subdomain (`a, b > 0`) Laplace-domain NNWR iteration and `coth`-ratio amplification
formula for `hyperbolicDispersion c lam τ z`. -/
theorem laplace_hyperbolic_nnwr_iter (θ : ℂ) {a b c lam τ : ℝ} {z : ℂ}
    (hc : c ≠ 0) (hz : z ≠ 0)
    (hsa : Complex.sinh (hyperbolicDispersion c lam τ z * a) ≠ 0)
    (hca : Complex.cosh (hyperbolicDispersion c lam τ z * a) ≠ 0)
    (hsb : Complex.sinh (hyperbolicDispersion c lam τ z * b) ≠ 0)
    (hcb : Complex.cosh (hyperbolicDispersion c lam τ z * b) ≠ 0)
    (ghat : ℕ → ℂ)
    (hrec : ∀ k : ℕ, ghat (k + 1) = ghat k - θ *
      (intervalNNWRNeumannLeft a b (hyperbolicDispersion c lam τ z) (ghat k) 0 +
        intervalNNWRNeumannRight a b (hyperbolicDispersion c lam τ z) (ghat k) 0)) (k : ℕ) :
    ((c : ℂ) ^ 2 * hyperbolicDispersion c lam τ z ^ 2 =
        z ^ 2 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * z)) ∧
    ghat k = intervalNNWRFactor θ a b (hyperbolicDispersion c lam τ z) ^ k * ghat 0 ∧
    ghat k = (1 - θ * (2 + Complex.coth (hyperbolicDispersion c lam τ z * a) /
        Complex.coth (hyperbolicDispersion c lam τ z * b) +
      Complex.coth (hyperbolicDispersion c lam τ z * b) /
        Complex.coth (hyperbolicDispersion c lam τ z * a))) ^ k * ghat 0 := by
  have hiter := laplace_interval_nnwr_iter θ hsa hca hsb hcb ghat hrec k
  exact ⟨hyperbolicDispersion_sq hc lam τ hz, hiter,
    hiter.trans (by rw [intervalNNWRFactor_eq_coth_div θ hsa hca hsb hcb])⟩

end Papers.arxiv_2408_11171
