module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Substantial
public import PaperLib.Analysis.SpecialFunctions.IncompleteMittagLeffler
public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import Papers.arxiv_2411_00014.Definitions

import PaperLib.Analysis.Calculus.IteratedDifferentiable

/-!
# Operational Laplace Calculus for Unified Fractional Derivatives and Incomplete Prabhakar Kernels

Unilateral complex Laplace-transform formulas supporting Dharmendra Kumar Singh,
*On Generalized Free Electron Laser Equation* (`arXiv:2411.00014`):

- Incomplete Pochhammer decomposition `(1.14)`:
  $(\lambda; x)_\nu + [\lambda; x]_\nu = \Gamma(\lambda + \nu) / \Gamma(\lambda)$.
- Unilateral Laplace transforms of integer-order derivatives, unified Riemann–Liouville
  derivatives `(1.5)`, and unified Caputo derivatives `(1.7)` for $n - 1 < a \le n$.
- Unilateral Laplace transform of the causal upper incomplete Prabhakar kernel `(2.9)`, the
  Neumann-series resolvent expansion `(2.12)` / `(2.22)`, and the term-by-term Laplace
  identities `(2.13)` / `(2.23)` for $k$-fold Cauchy-convolution Prabhakar kernels.

## Main declarations

- `Papers.«arxiv-2411.00014».incompletePochhammer_decomp`: incomplete Pochhammer decomposition
  `(1.14)`.
- `Papers.«arxiv-2411.00014».oneSidedLaplace_iteratedDeriv_of_tendsto`: unilateral Laplace
  transform of $n$-th derivatives with right-hand boundary limits at $0^+$.
- `Papers.«arxiv-2411.00014».oneSidedLaplace_rlDeriv`: unilateral Laplace transform `(1.5)` of
  `rlDeriv n a h` on $n - 1 < a \le n$.
- `Papers.«arxiv-2411.00014».oneSidedLaplace_caputoDeriv`: unilateral Laplace transform `(1.7)` of
  `caputoDeriv n a h` on $n - 1 < a \le n$.
- `Papers.«arxiv-2411.00014».felLaplaceMultiplier`: Laplace-domain multiplier
  $\sum_{m=0}^\infty \frac{[c; x]_m}{m!} (i\zeta s^{-\rho})^m$.
- `Papers.«arxiv-2411.00014».oneSidedLaplace_upperIncompletePrabhakarKernel_fel`: Laplace
  transform `(2.9)` of the causal upper incomplete Prabhakar kernel.
- `Papers.«arxiv-2411.00014».felResolvent_hasSum`: Neumann-series resolvent expansion
  `(2.12)` / `(2.22)`.
- `Papers.«arxiv-2411.00014».oneSidedLaplace_cauchyConvPrabhakar_basis`: term-by-term Laplace
  transform `(2.13)` / `(2.23)` of the $k$-fold Cauchy-convolution basis functions.

## Source correspondence

- Equation `(1.5)`: `oneSidedLaplace_rlDeriv`.
- Equation `(1.7)`: `oneSidedLaplace_caputoDeriv`.
- Equation `(1.14)`: `incompletePochhammer_decomp`.
- Equations `(2.8)`–`(2.13)` and `(2.22)`–`(2.23)`: `felLaplaceMultiplier`,
  `oneSidedLaplace_upperIncompletePrabhakarKernel_fel`, `felResolvent_hasSum`, and
  `oneSidedLaplace_cauchyConvPrabhakar_basis`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

namespace Papers.arxiv_2411_00014

/-! ### Incomplete Pochhammer Decomposition `(1.14)` -/

/-- Incomplete Pochhammer decomposition `(1.14)`: for $\mathrm{Re}(\lambda + \nu) > 0$ and
$x \ge 0$, $(\lambda; x)_\nu + [\lambda; x]_\nu = \Gamma(\lambda + \nu) / \Gamma(\lambda)$. -/
theorem incompletePochhammer_decomp {lam ν : ℂ} (h : 0 < (lam + ν).re) {x : ℝ} (hx : 0 ≤ x) :
    Complex.lowerIncompletePochhammer lam x ν + Complex.upperIncompletePochhammer lam x ν =
      Complex.Gamma (lam + ν) / Complex.Gamma lam :=
  Complex.lowerIncompletePochhammer_add_upperIncompletePochhammer h hx

/-! ### Unilateral Laplace Transforms of Fractional Derivatives `(1.5)` and `(1.7)` -/

/-- Unilateral complex Laplace transform of the $n$-th derivative on $(0, \infty)$:
for a function $F : \mathbb{R} \to \mathbb{C}$ that is $C^n$ on $(0, \infty)$ with right-hand
limits $\lim_{t \to 0^+} F^{(j)}(t) = c_j$ ($0 \le j < n$) and half-line Laplace integrability
for all orders $0 \le j \le n$,
$\mathcal{L}[F^{(n)}](s) = s^n \mathcal{L}[F](s) - \sum_{j=0}^{n-1} s^{n - 1 - j} c_j$. -/
theorem oneSidedLaplace_iteratedDeriv_of_tendsto :
    ∀ (n : ℕ) {F : ℝ → ℂ} {s : ℂ} {c : ℕ → ℂ},
      ContDiffOn ℝ n F (Ioi 0) →
      (∀ j < n, Tendsto (iteratedDeriv j F) (𝓝[>] 0) (𝓝 (c j))) →
      (∀ j ≤ n, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * iteratedDeriv j F t)
        (Ioi 0)) →
      PaleyWiener.oneSidedLaplace (iteratedDeriv n F) s =
        s ^ n * PaleyWiener.oneSidedLaplace F s -
          ∑ j ∈ Finset.range n, s ^ (n - 1 - j) * c j
  | 0, _, _, _, _, _, _ => by simp
  | n + 1, F, s, c, hcd, hlim, hint => by
    have hcd_n : ContDiffOn ℝ n F (Ioi 0) :=
      hcd.of_le (by exact_mod_cast Nat.le_add_right n 1)
    have ih := oneSidedLaplace_iteratedDeriv_of_tendsto n hcd_n
      (fun j hj ↦ hlim j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hint j (Nat.le_succ_of_le hj))
    have hdiff : ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv n F) t := fun t ht ↦ by
      have hcd_at : ContDiffAt ℝ (n + 1 : ℕ) F t := by
        simpa using hcd.contDiffAt (isOpen_Ioi.mem_nhds ht)
      exact (hcd_at.iteratedDifferentiableAt).differentiableAt_iteratedDeriv (Nat.lt_succ_self n)
    have hstep := MeasureTheory.oneSidedLaplace_deriv_of_tendsto hdiff
      (hlim n (Nat.lt_succ_self n)) (hint n (Nat.le_succ n))
      (by simpa only [iteratedDeriv_succ] using hint (n + 1) le_rfl)
    rw [iteratedDeriv_succ, hstep, ih, Finset.sum_range_succ]
    have hsum : s * ∑ j ∈ Finset.range n, s ^ (n - 1 - j) * c j =
        ∑ j ∈ Finset.range n, s ^ (n - j) * c j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hexp : n - j = (n - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, pow_succ]
    linear_combination -hsum

/-- Unilateral complex Laplace transform `(1.5)` of the unified Riemann–Liouville derivative
`rlDeriv n a h` for $n - 1 < a \le n$ ($n \ge 1$) and $\mathrm{Re}(s) > 0$:
$\mathcal{L}[D_{0+}^a h](s) = s^a \mathcal{L}[h](s) - \sum_{r=1}^n s^{r - 1} b_r$,
where $b_r = \lim_{\mu \to 0^+} (D_{0+}^{a - r} h)(\mu)$. -/
theorem oneSidedLaplace_rlDeriv {n : ℕ} {a : ℝ} {h : ℝ → ℂ} {s : ℂ} {b : ℕ → ℂ}
    (_hn : 1 ≤ n) (hhi : a ≤ (n : ℝ)) (hs : 0 < s.re)
    (hcd : ContDiffOn ℝ n
      (if a = (n : ℝ) then h else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h)
      (Ioi 0))
    (hinit : ∀ r ∈ Icc 1 n, Tendsto (rlInitTrace n r a h) (𝓝[>] 0) (𝓝 (b r)))
    (hh_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * h t) (Ioi 0))
    (hF_int : ∀ j ≤ n, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      iteratedDeriv j
        (if a = (n : ℝ) then h else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h) t)
      (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (rlDeriv n a h) s =
      s ^ (a : ℂ) * PaleyWiener.oneSidedLaplace h s -
        ∑ r ∈ Finset.Icc 1 n, s ^ (r - 1) * b r := by
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  let F : ℝ → ℂ :=
    if a = (n : ℝ) then h else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h
  have hF_lim : ∀ j < n, Tendsto (iteratedDeriv j F) (𝓝[>] 0) (𝓝 (b (n - j))) := fun j hj ↦ by
    have hr_mem : n - j ∈ Icc 1 n := ⟨by omega, by omega⟩
    have hsub : n - (n - j) = j := Nat.sub_sub_self hj.le
    have hfn : rlInitTrace n (n - j) a h = iteratedDeriv j F := by
      ext y
      by_cases ha_eq : a = (n : ℝ)
      · subst ha_eq; simp [F, rlInitTrace_of_eq, hsub]
      · simp [F, ite_eq_right ha_eq, rlInitTrace_of_ne ha_eq, hsub]
    simpa only [hfn] using hinit (n - j) hr_mem
  have hlap_F := oneSidedLaplace_iteratedDeriv_of_tendsto n hcd hF_lim hF_int
  have hlap_eq : PaleyWiener.oneSidedLaplace (rlDeriv n a h) s =
      PaleyWiener.oneSidedLaplace (iteratedDeriv n F) s := by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    by_cases ha_eq : a = (n : ℝ)
    · subst ha_eq; simp [F, rlDeriv_of_eq]
    · simp [F, ite_eq_right ha_eq, rlDeriv_of_ne ha_eq,
        MeasureTheory.riemannLiouvilleDerivOrder_def]
  have hsum_reindex : ∑ j ∈ Finset.range n, s ^ (n - 1 - j) * b (n - j) =
      ∑ r ∈ Finset.Icc 1 n, s ^ (r - 1) * b r := by
    refine Finset.sum_nbij' (fun j ↦ n - j) (fun r ↦ n - r) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      omega
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrn⟩
      omega
    · intro j hj
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hexp : n - 1 - j = (n - j) - 1 := by omega
      rw [hexp]
  rw [hlap_eq, hlap_F, hsum_reindex]
  congr 1
  rcases hhi.eq_or_lt with rfl | hlt
  · simp [Complex.cpow_natCast]
  · have hrl := MeasureTheory.oneSidedLaplace_riemannLiouvilleSubstantialIntegral
      (α := (n : ℝ) - a) (lam := 0) (z := s) (sub_pos.mpr hlt) (by simpa using hs) hh_int
    have hsub0 : MeasureTheory.riemannLiouvilleSubstantialIntegral ((n : ℝ) - a) 0 h =
        MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h := by
      ext t; simp [MeasureTheory.riemannLiouvilleSubstantialIntegral_def]
    rw [hsub0, add_zero] at hrl
    rw [ite_eq_right hlt.ne, hrl, ← mul_assoc]
    congr 1
    rw [← Complex.cpow_natCast s n, ← Complex.cpow_add _ _ hs_ne]
    congr 1
    push_cast
    ring

/-- Unilateral complex Laplace transform `(1.7)` of the unified Caputo derivative
`caputoDeriv n a h` for $n - 1 < a \le n$ ($n \ge 1$) and $\mathrm{Re}(s) > 0$:
$\mathcal{L}[{}^C D_{0+}^a h](s) = s^a \mathcal{L}[h](s) - \sum_{r=0}^{n-1} s^{a - r - 1} a_r$,
where $a_r = \lim_{\mu \to 0^+} h^{(r)}(\mu)$. -/
theorem oneSidedLaplace_caputoDeriv {n : ℕ} {a : ℝ} {h : ℝ → ℂ} {s : ℂ} {a₀ : ℕ → ℂ}
    (hhi : a ≤ (n : ℝ)) (hs : 0 < s.re)
    (hcd : ContDiffOn ℝ n h (Ioi 0))
    (hinit : ∀ r ∈ Finset.range n, Tendsto (iteratedDeriv r h) (𝓝[>] 0) (𝓝 (a₀ r)))
    (hh_int : ∀ j ≤ n, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * iteratedDeriv j h t)
      (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (caputoDeriv n a h) s =
      s ^ (a : ℂ) * PaleyWiener.oneSidedLaplace h s -
        ∑ r ∈ Finset.range n, s ^ ((a : ℂ) - (r : ℂ) - 1) * a₀ r := by
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  have hlap_h := oneSidedLaplace_iteratedDeriv_of_tendsto n hcd
    (fun j hj ↦ hinit j (Finset.mem_range.mpr hj)) hh_int
  rcases hhi.eq_or_lt with rfl | hlt
  · have hcap_eq : PaleyWiener.oneSidedLaplace (caputoDeriv n (n : ℝ) h) s =
        PaleyWiener.oneSidedLaplace (iteratedDeriv n h) s := by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [caputoDeriv_of_eq]
    rw [hcap_eq, hlap_h, Complex.ofReal_natCast, Complex.cpow_natCast]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < n := Finset.mem_range.mp hr
    have hexp : ((n : ℂ) - (r : ℂ) - 1) = ((n - 1 - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hexp, Complex.cpow_natCast]
  · have hcap_eq : PaleyWiener.oneSidedLaplace (caputoDeriv n a h) s =
        PaleyWiener.oneSidedLaplace
          (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (iteratedDeriv n h)) s := by
      rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [caputoDeriv_of_lt hlt, MeasureTheory.caputoDerivOrder_def]
    have hrl := MeasureTheory.oneSidedLaplace_riemannLiouvilleSubstantialIntegral
      (α := (n : ℝ) - a) (lam := 0) (z := s) (sub_pos.mpr hlt) (by simpa using hs)
      (hh_int n le_rfl)
    have hsub0 :
        MeasureTheory.riemannLiouvilleSubstantialIntegral ((n : ℝ) - a) 0 (iteratedDeriv n h) =
          MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (iteratedDeriv n h) := by
      ext t; simp [MeasureTheory.riemannLiouvilleSubstantialIntegral_def]
    rw [hsub0, add_zero] at hrl
    rw [hcap_eq, hrl, hlap_h, mul_sub, ← mul_assoc, Finset.mul_sum]
    congr 1
    · congr 1
      rw [← Complex.cpow_natCast s n, ← Complex.cpow_add _ _ hs_ne]
      congr 1
      push_cast
      ring
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt : r < n := Finset.mem_range.mp hr
      rw [← mul_assoc]
      congr 1
      rw [← Complex.cpow_natCast s (n - 1 - r), ← Complex.cpow_add _ _ hs_ne]
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      push_cast
      ring

/-! ### Generalized FEL Kernel Laplace Transform `(2.9)` and Resolvent Series `(2.12)`–`(2.23)` -/

/-- Laplace-domain multiplier associated with the generalized FEL kernel
$t^{b - 1} E_{\rho, b}^{[c, x]}(i \zeta t^\rho)$, namely
$\sum_{m=0}^\infty \frac{[c; x]_m}{m!} (i \zeta s^{-\rho})^m$. -/
noncomputable def felLaplaceMultiplier (ρ c s : ℂ) (x : ℝ) (ζ : ℝ) : ℂ :=
  ∑' m : ℕ,
    (Complex.upperIncompletePochhammer c x m / (m.factorial : ℂ)) *
      (((ζ : ℂ) * Complex.I) * s ^ (-ρ)) ^ m

/-- Definitional unfolding of `felLaplaceMultiplier`. -/
lemma felLaplaceMultiplier_def (ρ c s : ℂ) (x : ℝ) (ζ : ℝ) :
    felLaplaceMultiplier ρ c s x ζ =
      ∑' m : ℕ,
        (Complex.upperIncompletePochhammer c x m / (m.factorial : ℂ)) *
          (((ζ : ℂ) * Complex.I) * s ^ (-ρ)) ^ m := rfl

/-- At $x = 0$ with $\mathrm{Re}(c) > 0$ and $\|(i\zeta) s^{-\rho}\| < 1$,
`felLaplaceMultiplier` reduces to the closed binomial form $(1 - i\zeta s^{-\rho})^{-c}$ used in
`(2.9)`. -/
theorem felLaplaceMultiplier_zero_right {ρ c s : ℂ} (hρ : 0 < ρ.re) (hc : 0 < c.re) (hs : 0 < s.re)
    {ζ : ℝ} (hdom : ‖(ζ : ℂ) * Complex.I‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    felLaplaceMultiplier ρ c s 0 ζ = (1 - ((ζ : ℂ) * Complex.I) * s ^ (-ρ)) ^ (-c) := by
  have h1 := PaleyWiener.oneSidedLaplace_upperIncompletePrabhakarKernel
    hρ (by simp : (0 : ℝ) < (1 : ℂ).re) hc le_rfl hs hdom
  have h2 := PaleyWiener.oneSidedLaplace_upperIncompletePrabhakarKernel_zero_right
    hρ (by simp : (0 : ℝ) < (1 : ℂ).re) hc hs hdom
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  have hs1 : s ^ (-(1 : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hs_ne)
  rw [h1, ← felLaplaceMultiplier_def] at h2
  exact mul_left_cancel₀ hs1 h2

/-- Unilateral complex Laplace transform `(2.9)` of the causal upper incomplete Prabhakar kernel
$e_{\rho, b}^{[c, x]}(i\zeta; t) =
\mathbf{1}_{t > 0}\, t^{b - 1} E_{\rho, b}^{[c, x]}(i\zeta t^\rho)$:
$(\mathcal{L} e_{\rho, b}^{[c, x]}(i\zeta; \cdot))(s) =
s^{-b}\,\mathrm{felLaplaceMultiplier}\;\rho\;c\;s\;x\;\zeta$. -/
theorem oneSidedLaplace_upperIncompletePrabhakarKernel_fel {ρ b c s : ℂ} (hρ : 0 < ρ.re)
    (hb : 0 < b.re) (hc : 0 < c.re) {x : ℝ} (hx : 0 ≤ x) (hs : 0 < s.re) {ζ : ℝ}
    (hdom : ‖(ζ : ℂ) * Complex.I‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    PaleyWiener.oneSidedLaplace
        (Complex.upperIncompletePrabhakarKernel ρ b ((ζ : ℂ) * Complex.I) c x) s =
      s ^ (-b) * felLaplaceMultiplier ρ c s x ζ := by
  rw [felLaplaceMultiplier_def]
  exact PaleyWiener.oneSidedLaplace_upperIncompletePrabhakarKernel hρ hb hc hx hs hdom

/-- Neumann-series resolvent expansion `(2.12)` and `(2.22)`: whenever $\mathrm{Re}(s) > 0$ and
$\|\omega s^{-a - b}\,\mathrm{felLaplaceMultiplier}\;\rho\;c\;s\;x\;\zeta\| < 1$,
$(s^a - \omega s^{-b}\,\mathrm{felLaplaceMultiplier}\;\rho\;c\;s\;x\;\zeta)^{-1} =
\sum_{k=0}^\infty \omega^k s^{-a - (a + b)k}
(\mathrm{felLaplaceMultiplier}\;\rho\;c\;s\;x\;\zeta)^k$. -/
theorem felResolvent_hasSum {a : ℝ} {ρ b c «ω» s : ℂ} {x ζ : ℝ} (hs : 0 < s.re)
    (hq : ‖«ω» * s ^ (-((a : ℂ) + b)) * felLaplaceMultiplier ρ c s x ζ‖ < 1) :
    HasSum
      (fun k : ℕ ↦ «ω» ^ k * s ^ (-((a : ℂ) + ((a : ℂ) + b) * (k : ℂ))) *
        felLaplaceMultiplier ρ c s x ζ ^ k)
      ((s ^ (a : ℂ) - «ω» * s ^ (-b) * felLaplaceMultiplier ρ c s x ζ)⁻¹) := by
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  let M : ℂ := felLaplaceMultiplier ρ c s x ζ
  let q : ℂ := «ω» * s ^ (-((a : ℂ) + b)) * M
  have hgeo := (hasSum_geometric_of_norm_lt_one hq).mul_left (s ^ (-(a : ℂ)))
  have hfac : s ^ (-(a : ℂ)) * (1 - q)⁻¹ = (s ^ (a : ℂ) - «ω» * s ^ (-b) * M)⁻¹ := by
    have hsa_ne : s ^ (a : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hs_ne)
    rw [Complex.cpow_neg, ← mul_inv, mul_sub, mul_one]
    congr 1
    have hpow : s ^ (a : ℂ) * s ^ (-((a : ℂ) + b)) = s ^ (-b) := by
      rw [← Complex.cpow_add _ _ hs_ne]
      congr 1
      ring
    dsimp only [q]
    rw [show s ^ (a : ℂ) * («ω» * s ^ (-((a : ℂ) + b)) * M) =
      «ω» * (s ^ (a : ℂ) * s ^ (-((a : ℂ) + b))) * M by ring, hpow]
  rw [hfac] at hgeo
  refine hgeo.congr_fun fun k ↦ ?_
  have hspow : s ^ (-(a : ℂ)) * (s ^ (-((a : ℂ) + b))) ^ k =
      s ^ (-((a : ℂ) + ((a : ℂ) + b) * (k : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.cpow_def_of_ne_zero hs_ne,
      Complex.cpow_def_of_ne_zero hs_ne, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  symm
  calc s ^ (-(a : ℂ)) * («ω» * s ^ (-((a : ℂ) + b)) * felLaplaceMultiplier ρ c s x ζ) ^ k
      = «ω» ^ k * (s ^ (-(a : ℂ)) * (s ^ (-((a : ℂ) + b))) ^ k) *
          felLaplaceMultiplier ρ c s x ζ ^ k := by rw [mul_pow, mul_pow]; ring
    _ = «ω» ^ k * s ^ (-((a : ℂ) + ((a : ℂ) + b) * (k : ℂ))) *
          felLaplaceMultiplier ρ c s x ζ ^ k := by rw [hspow]

/-- Term-by-term unilateral complex Laplace transform `(2.13)` and `(2.23)` of the $k$-fold
Cauchy-convolution incomplete Prabhakar basis functions
$\mu \mapsto \mu^{\beta - 1} E_{\rho, \beta}^{[c; x]\star k}(i\zeta \mu^\rho)$:
$(\mathcal{L}(\mu \mapsto \mu^{\beta - 1} E_{\rho, \beta}^{[c; x]\star k}(i\zeta \mu^\rho)))(s) =
s^{-\beta} (\mathrm{felLaplaceMultiplier}\;\rho\;c\;s\;x\;\zeta)^k$. -/
theorem oneSidedLaplace_cauchyConvPrabhakar_basis {ρ β c s : ℂ} (hρ : 0 < ρ.re)
    (hβ : 0 < β.re) (hc : 0 < c.re) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hs : 0 < s.re) {ζ : ℝ}
    (hdom : ‖(ζ : ℂ) * Complex.I‖ * Real.exp (π * |ρ.im| / 2) < s.re ^ ρ.re) :
    PaleyWiener.oneSidedLaplace
        (fun t : ℝ ↦ (t : ℂ) ^ (β - 1) *
          Complex.cauchyConvPrabhakar ρ β c x k (((ζ : ℂ) * Complex.I) * (t : ℂ) ^ ρ)) s =
      s ^ (-β) * felLaplaceMultiplier ρ c s x ζ ^ k := by
  rw [felLaplaceMultiplier_def]
  exact PaleyWiener.oneSidedLaplace_cauchyConvKernel hρ hβ hc hx hs hdom

end Papers.arxiv_2411_00014
