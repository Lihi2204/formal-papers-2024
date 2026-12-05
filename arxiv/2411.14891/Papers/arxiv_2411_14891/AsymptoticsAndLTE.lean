module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitay Derei, Shmuel Balberg, Shay I.
   Heizler, Elad Steinberg, Ryan G. McClarren, Menahem Krief, "The non-equilibrium Marshak wave
   problem in non-homogeneous media", arXiv:2411.14891 (v1), https://arxiv.org/abs/2411.14891v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14891.ClosedFormPDE
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Near-Origin Asymptotics and Thermodynamic Equilibrium Limit

Formalizes Sections 3.2 and 3.3 (Eqs. `(40)`–`(43)`) of
`manuscript.tex` (`arXiv:2411.14891v1`) under standard Lean axioms:
exact solvability and asymptotics of `g0RootEq`, the near-origin `g_0` trichotomy and boundary
cases, and the `\mathcal{B} \gg 1` LTE gap identity and `O(1 / \mathcal{B})` convergence bounds.
-/

namespace Papers.arxiv_2411_14891

open Filter
open scoped Topology

public section

private lemma tendsto_id_nhdsGT : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
  continuous_id.continuousWithinAt.tendsto

/-! ### 1. Exact Solvability and Asymptotics of the `\omega = 0` Boundary Equation -/

/-- Left-hand side `r (1 + k r^p)` of the near-origin material energy balance equation for
`r = g_0 > 0`, `k = 4 \tau / \mathcal{B}`, and `p = (\alpha' + \beta - 4) / 4`. -/
noncomputable def g0RootEq (k p r : ℝ) : ℝ := r * (1 + k * r ^ p)

/-- Definitional formula for `g0RootEq`. -/
theorem g0RootEq_def : g0RootEq = fun k p r ↦ r * (1 + k * r ^ p) := by rfl

/-- Evaluation lemma for `g0RootEq`. -/
@[simp]
theorem g0RootEq_apply (k p r : ℝ) : g0RootEq k p r = r * (1 + k * r ^ p) := by rfl

/-- For `0 < k` and `0 \le p`, `r \mapsto r (1 + k r^p)` is strictly increasing on `[0, \infty)`. -/
theorem strictMonoOn_g0RootEq {k p : ℝ} (hk : 0 < k) (hp : 0 ≤ p) :
    StrictMonoOn (g0RootEq k p) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy; rw [g0RootEq_apply, g0RootEq_apply]
  exact lt_of_lt_of_le
    (mul_lt_mul_of_pos_right hxy (by linarith [mul_nonneg hk.le (Real.rpow_nonneg hx p)]))
    (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le hp) hk.le]) hy)

/-- For `0 < k` and `0 \le p`, `g0RootEq k p r = 1` admits a unique positive solution. -/
theorem existsUnique_g0Root {k p : ℝ} (hk : 0 < k) (hp : 0 ≤ p) :
    ∃! r : ℝ, 0 < r ∧ g0RootEq k p r = 1 := by
  have hcont : ContinuousOn (g0RootEq k p) (Set.Icc 0 1) := by
    have hc : Continuous (fun r : ℝ ↦ r * (1 + k * r ^ p)) := continuous_id.mul
      (continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hp)))
    simpa [g0RootEq_def] using hc.continuousOn
  have h0 : g0RootEq k p 0 ≤ 1 := by rw [g0RootEq_apply]; norm_num
  have h1 : 1 ≤ g0RootEq k p 1 := by rw [g0RootEq_apply, Real.one_rpow]; linarith
  obtain ⟨r, hm, hreq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont ⟨h0, h1⟩
  have hr0 : 0 < r := hm.1.lt_of_ne' fun h ↦ by rw [h, g0RootEq_apply] at hreq; norm_num at hreq
  exact ⟨r, ⟨hr0, hreq⟩, fun r' ⟨hr', hr'eq⟩ ↦
    (strictMonoOn_g0RootEq hk hp).injOn hr'.le hr0.le (hr'eq.trans hreq.symm)⟩

/-- Any positive solution of `r (1 + k r^p) = 1` with `0 < k` satisfies `r < 1`. -/
theorem g0Root_lt_one {k p r : ℝ} (hk : 0 < k) (hr0 : 0 < r) (hr : g0RootEq k p r = 1) :
    r < 1 := by
  rw [g0RootEq_apply] at hr
  have hfac : 1 < 1 + k * r ^ p := by linarith [mul_pos hk (Real.rpow_pos_of_pos hr0 p)]
  linarith [mul_lt_mul_of_pos_left hfac hr0]

/-- Lower bound `1 / (1 + k) \le r` for positive roots when `0 < k` and `0 \le p`. -/
theorem g0Root_ge_inv {k p r : ℝ} (hk : 0 < k) (hp : 0 ≤ p) (hr0 : 0 < r)
    (hr : g0RootEq k p r = 1) : 1 / (1 + k) ≤ r := by
  have hr1 : r < 1 := g0Root_lt_one hk hr0 hr
  rw [g0RootEq_apply] at hr
  have hfac : 1 + k * r ^ p ≤ 1 + k := by
    linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_one hr0.le hr1.le hp) hk.le]
  exact (div_le_iff₀ (by linarith : 0 < 1 + k)).mpr
    (hr.symm.trans_le (mul_le_mul_of_nonneg_left hfac hr0.le))

/-- Upper bound `r < (1 / k)^(1 / (p + 1))` for positive roots when `0 < k` and `0 \le p`. -/
theorem g0Root_lt_rpow_inv {k p r : ℝ} (hk : 0 < k) (hp : 0 ≤ p) (hr0 : 0 < r)
    (hr : g0RootEq k p r = 1) : r < (1 / k) ^ (1 / (p + 1)) := by
  rw [g0RootEq_apply] at hr; have hp1 : 0 < p + 1 := by linarith
  have hsum : r + k * r ^ (p + 1) = 1 := by
    rw [Real.rpow_add hr0, Real.rpow_one]; linear_combination hr
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hr0.le _)
    ((lt_div_iff₀' hk).mpr (by linarith : k * r ^ (p + 1) < 1)) (div_pos one_pos hp1)
  rwa [← Real.rpow_mul hr0.le, mul_one_div_cancel hp1.ne', Real.rpow_one] at hpow

/-- Strict antitonicity of the unique root `r(k)` in `k > 0`: `0 < k_1 < k_2` gives `r_2 < r_1`. -/
theorem g0Root_strictAnti_in_k {k₁ k₂ p r₁ r₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) (hp : 0 ≤ p)
    (hr₁0 : 0 < r₁) (hr₁ : g0RootEq k₁ p r₁ = 1) (hr₂0 : 0 < r₂)
    (hr₂ : g0RootEq k₂ p r₂ = 1) : r₂ < r₁ := by
  refine ((strictMonoOn_g0RootEq hk₁ hp).lt_iff_lt hr₂0.le hr₁0.le).mp ?_
  rw [hr₁, ← hr₂, g0RootEq_apply, g0RootEq_apply]
  exact mul_lt_mul_of_pos_left
    (by linarith [mul_lt_mul_of_pos_right hk₁₂ (Real.rpow_pos_of_pos hr₂0 p)]) hr₂0

/-- Antitonicity of the unique root `r(k)` in `k > 0`: `0 < k_1 \le k_2` implies `r_2 \le r_1`. -/
theorem g0Root_antitone_in_k {k₁ k₂ p r₁ r₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) (hp : 0 ≤ p)
    (hr₁0 : 0 < r₁) (hr₁ : g0RootEq k₁ p r₁ = 1) (hr₂0 : 0 < r₂)
    (hr₂ : g0RootEq k₂ p r₂ = 1) : r₂ ≤ r₁ := by
  rcases eq_or_lt_of_le hk₁₂ with rfl | hlt
  · exact ((strictMonoOn_g0RootEq hk₁ hp).injOn hr₂0.le hr₁0.le (hr₂.trans hr₁.symm)).le
  · exact (g0Root_strictAnti_in_k hk₁ hlt hp hr₁0 hr₁ hr₂0 hr₂).le

/-- Strongly non-LTE limit (`k \to +\infty`): any root branch `r(k)` tends to `0`. -/
theorem g0Root_tendsto_zero_as_k_atTop {p : ℝ} (hp : 0 ≤ p) {r : ℝ → ℝ}
    (hr : ∀ᶠ k in atTop, 0 < r k ∧ g0RootEq k p (r k) = 1) : Tendsto r atTop (𝓝 0) := by
  have hexp : 0 < 1 / (p + 1) := div_pos one_pos (by linarith)
  have hpow : Tendsto (fun k : ℝ ↦ (1 / k) ^ (1 / (p + 1))) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).rpow_const
      (Or.inr hexp.le)
    rwa [Real.zero_rpow hexp.ne'] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (hr.mono fun _ hk ↦ hk.1.le) ((hr.and (eventually_gt_atTop (0 : ℝ))).mono fun _ ⟨hk, hkp⟩ ↦
      (g0Root_lt_rpow_inv hkp hp hk.1 hk.2).le)

/-- LTE limit (`k \to 0^+`): any root branch `r(k)` tends to `1` via `1 / (1 + k) \le r(k) < 1`. -/
theorem g0Root_tendsto_one_as_k_zero {p : ℝ} (hp : 0 ≤ p) {r : ℝ → ℝ}
    (hr : ∀ᶠ k in 𝓝[>] 0, 0 < r k ∧ g0RootEq k p (r k) = 1) : Tendsto r (𝓝[>] 0) (𝓝 1) := by
  have hkp : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k := eventually_mem_nhdsWithin
  have hinv : Tendsto (fun k : ℝ ↦ 1 / (1 + k)) (𝓝[>] 0) (𝓝 1) := by
    simpa [one_div] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_id_nhdsGT).inv₀ (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
    (by filter_upwards [hr, hkp] with k hk hk0 using g0Root_ge_inv hk0 hp hk.1 hk.2)
    (by filter_upwards [hr, hkp] with k hk hk0 using (g0Root_lt_one hk0 hk.1 hk.2).le)

/-- Strictly increasing monotonicity of `g_0(\mathcal{B})` for `\tau > 0` and `0 \le p`. -/
theorem g0Root_strictMono_in_B {tau p B₁ B₂ r₁ r₂ : ℝ} (htau : 0 < tau) (hB₁ : 0 < B₁)
    (hB₁₂ : B₁ < B₂) (hp : 0 ≤ p) (hr₁0 : 0 < r₁)
    (hr₁ : g0RootEq (4 * tau / B₁) p r₁ = 1) (hr₂0 : 0 < r₂)
    (hr₂ : g0RootEq (4 * tau / B₂) p r₂ = 1) : r₁ < r₂ :=
  g0Root_strictAnti_in_k (div_pos (mul_pos (by norm_num) htau) (hB₁.trans hB₁₂))
    (div_lt_div_of_pos_left (mul_pos (by norm_num) htau) hB₁ hB₁₂) hp hr₂0 hr₂ hr₁0 hr₁

/-- Strongly non-LTE limit `\mathcal{B} \to 0^+` for `\tau > 0`, `0 \le p`: `g_0 \to 0`. -/
theorem g0Root_tendsto_zero_as_B_zero {tau p : ℝ} (htau : 0 < tau) (hp : 0 ≤ p) {r : ℝ → ℝ}
    (hr : ∀ᶠ B in 𝓝[>] 0, 0 < r B ∧ g0RootEq (4 * tau / B) p (r B) = 1) :
    Tendsto r (𝓝[>] 0) (𝓝 0) := by
  have hexp : 0 < 1 / (p + 1) := div_pos one_pos (by linarith)
  have hpow : Tendsto (fun B : ℝ ↦ (B / (4 * tau)) ^ (1 / (p + 1))) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_id_nhdsGT.div_const (4 * tau)).rpow_const (Or.inr hexp.le)
    rwa [zero_div, Real.zero_rpow hexp.ne'] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (hr.mono fun _ hB ↦ hB.1.le)
    (by filter_upwards [hr, (eventually_mem_nhdsWithin : ∀ᶠ B : ℝ in 𝓝[>] 0, 0 < B)] with B hB hB0
        have hlt := g0Root_lt_rpow_inv (div_pos (mul_pos (by norm_num) htau) hB0) hp hB.1 hB.2
        rw [one_div_div] at hlt; exact hlt.le)

/-- LTE limit `\mathcal{B} \to +\infty` for `\tau > 0` and `0 \le p`: `g_0(\mathcal{B}) \to 1`. -/
theorem g0Root_tendsto_one_as_B_atTop {tau p : ℝ} (htau : 0 < tau) (hp : 0 ≤ p) {r : ℝ → ℝ}
    (hr : ∀ᶠ B in atTop, 0 < r B ∧ g0RootEq (4 * tau / B) p (r B) = 1) :
    Tendsto r atTop (𝓝 1) := by
  have hlo : Tendsto (fun B : ℝ ↦ 1 / (1 + 4 * tau / B)) atTop (𝓝 1) := by
    simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (by filter_upwards [hr, eventually_gt_atTop (0 : ℝ)] with B hB hB0 using
      g0Root_ge_inv (div_pos (mul_pos (by norm_num) htau) hB0) hp hB.1 hB.2)
    (by filter_upwards [hr, eventually_gt_atTop (0 : ℝ)] with B hB hB0 using
      (g0Root_lt_one (div_pos (mul_pos (by norm_num) htau) hB0) hB.1 hB.2).le)

/-! ### 2. Near-Origin `g_0` Trichotomy and Boundary Cases -/

/-- Pointwise matter similarity ODE at `\xi`: `HasDerivAt g g' \xi` and
`4 \tau g(\xi) - \delta \xi g' = \mathcal{B} \xi^{-\omega(\lambda' + \mu)}
g(\xi)^{1 - (\alpha' + \beta)/4} (f(\xi) - g(\xi))`. -/
def SatisfiesMatterSimODEAt (m : MaterialModel) (tau omega delta B : ℝ) (f g : ℝ → ℝ)
    (g' xi : ℝ) : Prop :=
  HasDerivAt g g' xi ∧ 4 * tau * g xi - delta * xi * g' =
    B * xi ^ (-(omega * (m.lam' + m.mu))) * (g xi) ^ (1 - (m.alpha' + m.beta) / 4) *
      (f xi - g xi)

/-- Definitional equivalence for `SatisfiesMatterSimODEAt`. -/
theorem satisfiesMatterSimODEAt_iff (m : MaterialModel) (tau omega delta B : ℝ)
    (f g : ℝ → ℝ) (g' xi : ℝ) :
    SatisfiesMatterSimODEAt m tau omega delta B f g g' xi ↔
      HasDerivAt g g' xi ∧ 4 * tau * g xi - delta * xi * g' =
        B * xi ^ (-(omega * (m.lam' + m.mu))) * (g xi) ^ (1 - (m.alpha' + m.beta) / 4) *
          (f xi - g xi) := by rfl

/-- Every pointwise solution of `SatisfiesSimODEAt` satisfies `SatisfiesMatterSimODEAt`. -/
theorem satisfiesMatterSimODEAt_of_simODE {m : MaterialModel} {tau omega delta A B : ℝ}
    {f f' g : ℝ → ℝ} {f'' g' xi : ℝ}
    (h : SatisfiesSimODEAt m tau omega delta A B f f' g f'' g' xi) :
    SatisfiesMatterSimODEAt m tau omega delta B f g g' xi := by
  rw [satisfiesSimODEAt_iff] at h
  exact (satisfiesMatterSimODEAt_iff ..).mpr ⟨h.2.2.1, h.2.2.2.2⟩

private lemma nonneg_of_tendsto_Ioo_pos {g : ℝ → ℝ} {ε g0 : ℝ} (hε : 0 < ε)
    (hg_pos : ∀ xi ∈ Set.Ioo 0 ε, 0 < g xi) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0)) : 0 ≤ g0 :=
  ge_of_tendsto hg (mem_of_superset (Ioo_mem_nhdsGT hε) fun xi hxi ↦ (hg_pos xi hxi).le)

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun xi : ℝ ↦ xi ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_id_nhdsGT.rpow_const (Or.inr hp.le); rwa [Real.zero_rpow hp.ne'] at h

private lemma tendsto_matter_lhs (tau delta : ℝ) {g g' : ℝ → ℝ} {g0 : ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun xi ↦ 4 * tau * g xi - delta * xi * g' xi) (𝓝[>] 0) (𝓝 (4 * tau * g0)) := by
  simpa [mul_assoc] using ((tendsto_const_nhds (x := 4 * tau)).mul hg).sub
    ((tendsto_const_nhds (x := delta)).mul hxg')

private lemma tendsto_matter_rhs (B e g0 : ℝ) {f g : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0)) (hg0 : g0 ≠ 0) :
    Tendsto (fun xi ↦ B * (g xi) ^ e * (f xi - g xi)) (𝓝[>] 0)
      (𝓝 (B * g0 ^ e * (1 - g0))) :=
  ((tendsto_const_nhds (x := B)).mul (hg.rpow_const (Or.inl hg0))).mul (hf.sub hg)

private lemma matter_mul_xi_rpow {m : MaterialModel} {tau omega delta B xi f g g' : ℝ}
    (hxi : 0 < xi)
    (heq : 4 * tau * g - delta * xi * g' =
      B * xi ^ (-(omega * (m.lam' + m.mu))) * g ^ (1 - (m.alpha' + m.beta) / 4) * (f - g)) :
    xi ^ (omega * (m.lam' + m.mu)) * (4 * tau * g - delta * xi * g') =
      B * g ^ (1 - (m.alpha' + m.beta) / 4) * (f - g) := by
  have hm : xi ^ (omega * (m.lam' + m.mu)) * xi ^ (-(omega * (m.lam' + m.mu))) = 1 := by
    rw [← Real.rpow_add hxi, add_neg_cancel, Real.rpow_zero]
  rw [heq]; linear_combination (B * g ^ (1 - (m.alpha' + m.beta) / 4) * (f - g)) * hm

private lemma matter_mul_xi_g_rpow {m : MaterialModel} {tau omega delta B xi f g g' : ℝ}
    (hxi : 0 < xi) (hg : 0 < g)
    (heq : 4 * tau * g - delta * xi * g' =
      B * xi ^ (-(omega * (m.lam' + m.mu))) * g ^ (1 - (m.alpha' + m.beta) / 4) * (f - g)) :
    xi ^ (omega * (m.lam' + m.mu)) * g ^ ((m.alpha' + m.beta) / 4 - 1) *
        (4 * tau * g - delta * xi * g') = B * (f - g) := by
  have hm : g ^ ((m.alpha' + m.beta) / 4 - 1) * g ^ (1 - (m.alpha' + m.beta) / 4) = 1 := by
    rw [← Real.rpow_add hg, show (m.alpha' + m.beta) / 4 - 1 + (1 - (m.alpha' + m.beta) / 4) = 0
      by ring, Real.rpow_zero]
  rw [mul_comm (xi ^ _), mul_assoc, matter_mul_xi_rpow hxi heq]
  linear_combination (B * (f - g)) * hm

section OriginLimits

variable {m : MaterialModel} {tau omega delta B ε g0 : ℝ} {f g g' : ℝ → ℝ}

/-- Positive-coupling branch under `0 < g_0`: `0 < \omega (\lambda' + \mu)` and `0 < \mathcal{B}`
force `g_0 = 1`. -/
theorem origin_limit_eq_one_of_pos_coupling_of_pos (hε : 0 < ε) (hB : 0 < B)
    (hcoup : 0 < omega * (m.lam' + m.mu))
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesMatterSimODEAt m tau omega delta B f g (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0)) (hg0 : 0 < g0) : g0 = 1 := by
  have hlhs : Tendsto (fun xi ↦ xi ^ (omega * (m.lam' + m.mu)) *
      (4 * tau * g xi - delta * xi * g' xi)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_nhdsGT_zero hcoup).mul (tendsto_matter_lhs tau delta hg hxg')
  have hlim := tendsto_nhds_unique (hlhs.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hε] with xi hxi using
      matter_mul_xi_rpow hxi.1 ((satisfiesMatterSimODEAt_iff ..).mp (hODE xi hxi)).2))
    (tendsto_matter_rhs B (1 - (m.alpha' + m.beta) / 4) g0 hf hg hg0.ne')
  exact (mul_eq_zero.mp hlim.symm).elim
    (fun hz ↦ absurd hz (mul_pos hB (Real.rpow_pos_of_pos hg0 _)).ne') (fun h ↦ by linarith)

/-- Impossibility of `g_0 = 0` when `0 < \omega (\lambda' + \mu)`, `4 \le \alpha' + \beta`, and
`4 \tau g(\xi) - \delta \xi g'(\xi)` stays bounded near `0^+`. -/
theorem origin_limit_ne_zero_of_pos_coupling_of_bounded {C : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (hcoup : 0 < omega * (m.lam' + m.mu)) (hab : 4 ≤ m.alpha' + m.beta)
    (hg_pos : ∀ xi ∈ Set.Ioo 0 ε, 0 < g xi)
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesMatterSimODEAt m tau omega delta B f g (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hbd : ∀ xi ∈ Set.Ioo 0 ε, |4 * tau * g xi - delta * xi * g' xi| ≤ C) : g0 ≠ 0 := by
  intro hg0; subst hg0
  have hmul : Tendsto (fun xi ↦ xi ^ (omega * (m.lam' + m.mu)) *
      (g xi) ^ ((m.alpha' + m.beta) / 4 - 1) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_rpow_nhdsGT_zero hcoup).mul
      (hg.rpow_const (Or.inr (by linarith : 0 ≤ (m.alpha' + m.beta) / 4 - 1)))).mul_const C
  have hlhs : ∀ᶠ xi in 𝓝[>] (0 : ℝ), |B * (f xi - g xi)| ≤
      xi ^ (omega * (m.lam' + m.mu)) * (g xi) ^ ((m.alpha' + m.beta) / 4 - 1) * C := by
    filter_upwards [Ioo_mem_nhdsGT hε] with xi hxi
    have h_eq := matter_mul_xi_g_rpow hxi.1 (hg_pos xi hxi)
      ((satisfiesMatterSimODEAt_iff ..).mp (hODE xi hxi)).2
    have hg' := Real.rpow_nonneg (hg_pos xi hxi).le ((m.alpha' + m.beta) / 4 - 1)
    rw [← h_eq, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hxi.1.le _), abs_of_nonneg hg']
    exact mul_le_mul_of_nonneg_left (hbd xi hxi) (mul_nonneg (Real.rpow_nonneg hxi.1.le _) hg')
  have hB_abs := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hlhs
  exact hB.ne' (abs_eq_zero.mp (tendsto_nhds_unique hB_abs (by
    simpa using ((tendsto_const_nhds (x := B)).mul (hf.sub hg)).abs)).symm)

/-- Positive-coupling branch (`4 \le \alpha' + \beta`): `0 < \omega (\lambda' + \mu)` and
`0 < \mathcal{B}` force `g_0 = 1`. -/
theorem origin_limit_eq_one_of_pos_coupling (hε : 0 < ε) (hB : 0 < B)
    (hcoup : 0 < omega * (m.lam' + m.mu)) (hab : 4 ≤ m.alpha' + m.beta)
    (hg_pos : ∀ xi ∈ Set.Ioo 0 ε, 0 < g xi)
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesMatterSimODEAt m tau omega delta B f g (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0)) : g0 = 1 := by
  obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_matter_lhs tau delta hg hxg').abs.eventually_lt tendsto_const_nhds
      (lt_add_one |4 * tau * g0|))
  have hbd : ∀ xi ∈ Set.Ioo 0 (min ε δ'),
      |4 * tau * g xi - delta * xi * g' xi| ≤ |4 * tau * g0| + 1 := fun xi hxi ↦
    (hsub ⟨by simpa [Real.dist_eq, abs_of_pos hxi.1] using hxi.2.trans_le (min_le_right _ _),
      hxi.1⟩).le
  have hg0_ne := origin_limit_ne_zero_of_pos_coupling_of_bounded (lt_min hε hδ') hB hcoup hab
    (fun xi hxi ↦ hg_pos xi ⟨hxi.1, hxi.2.trans_le (min_le_left _ _)⟩)
    (fun xi hxi ↦ hODE xi ⟨hxi.1, hxi.2.trans_le (min_le_left _ _)⟩) hf hg hbd
  exact origin_limit_eq_one_of_pos_coupling_of_pos hε hB hcoup hODE hf hg hxg'
    (lt_of_le_of_ne (nonneg_of_tendsto_Ioo_pos hε hg_pos hg) hg0_ne.symm)

/-- Negative-coupling branch: `\omega (\lambda' + \mu) < 0` and `\tau \ne 0` force `g_0 = 0`. -/
theorem origin_limit_eq_zero_of_neg_coupling (hε : 0 < ε) (hcoup : omega * (m.lam' + m.mu) < 0)
    (htau : tau ≠ 0)
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesMatterSimODEAt m tau omega delta B f g (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0)) : g0 = 0 := by
  by_contra hg0_ne
  have hrhs : Tendsto (fun xi ↦ B * xi ^ (-(omega * (m.lam' + m.mu))) *
      (g xi) ^ (1 - (m.alpha' + m.beta) / 4) * (f xi - g xi)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := B)).mul
      (tendsto_rpow_nhdsGT_zero (neg_pos.mpr hcoup))).mul
      (hg.rpow_const (Or.inl hg0_ne))).mul (hf.sub hg)
  exact (mul_eq_zero.mp (tendsto_nhds_unique ((tendsto_matter_lhs tau delta hg hxg').congr' (by
    filter_upwards [Ioo_mem_nhdsGT hε] with xi hxi using
      ((satisfiesMatterSimODEAt_iff ..).mp (hODE xi hxi)).2)) hrhs)).elim
    (mul_ne_zero (by norm_num) htau) hg0_ne

/-- Zero-coupling balance (`\omega (\lambda' + \mu) = 0`) at `0 < g_0`. -/
theorem origin_limit_balance_of_zero_coupling (hε : 0 < ε) (hcoup : omega * (m.lam' + m.mu) = 0)
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesMatterSimODEAt m tau omega delta B f g (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0)) (hg0 : 0 < g0) :
    4 * tau * g0 = B * g0 ^ (1 - (m.alpha' + m.beta) / 4) * (1 - g0) := by
  exact tendsto_nhds_unique ((tendsto_matter_lhs tau delta hg hxg').congr' (by
    filter_upwards [Ioo_mem_nhdsGT hε] with xi hxi
    have h := ((satisfiesMatterSimODEAt_iff ..).mp (hODE xi hxi)).2
    rwa [hcoup, neg_zero, Real.rpow_zero, mul_one] at h))
    (tendsto_matter_rhs B (1 - (m.alpha' + m.beta) / 4) g0 hf hg hg0.ne')

/-- Non-vanishing of `g_0` when `\omega (\lambda' + \mu) = 0`, `4 \le \alpha' + \beta`, and
`0 < \mathcal{B}`. -/
theorem origin_limit_ne_zero_of_zero_coupling (hε : 0 < ε) (hB : 0 < B)
    (hcoup : omega * (m.lam' + m.mu) = 0) (hab : 4 ≤ m.alpha' + m.beta)
    (hg_pos : ∀ xi ∈ Set.Ioo 0 ε, 0 < g xi)
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesMatterSimODEAt m tau omega delta B f g (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0)) : 0 < g0 := by
  refine lt_of_le_of_ne (nonneg_of_tendsto_Ioo_pos hε hg_pos hg) ?_
  intro h; obtain rfl := h.symm
  have hprod : Tendsto (fun xi ↦ (g xi) ^ ((m.alpha' + m.beta) / 4 - 1) *
      (4 * tau * g xi - delta * xi * g' xi)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hg.rpow_const (Or.inr (by linarith : 0 ≤ (m.alpha' + m.beta) / 4 - 1))).mul
      (tendsto_matter_lhs tau delta hg hxg')
  have heq : (fun xi ↦ (g xi) ^ ((m.alpha' + m.beta) / 4 - 1) *
        (4 * tau * g xi - delta * xi * g' xi)) =ᶠ[𝓝[>] 0] (fun xi ↦ B * (f xi - g xi)) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with xi hxi
    have h := matter_mul_xi_g_rpow hxi.1 (hg_pos xi hxi)
      ((satisfiesMatterSimODEAt_iff ..).mp (hODE xi hxi)).2
    rwa [hcoup, Real.rpow_zero, one_mul] at h
  exact hB.ne' (tendsto_nhds_unique (hprod.congr' heq)
    (by simpa using (tendsto_const_nhds (x := B)).mul (hf.sub hg))).symm

/-- Zero-coupling root equation `g0RootEq (4 \tau / \mathcal{B}) ((\alpha' + \beta - 4) / 4) g_0
= 1` for `0 < g_0`. -/
theorem origin_limit_rootEq_of_zero_coupling (hε : 0 < ε) (hB : B ≠ 0)
    (hcoup : omega * (m.lam' + m.mu) = 0)
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesMatterSimODEAt m tau omega delta B f g (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0)) (hg0 : 0 < g0) :
    g0RootEq (4 * tau / B) ((m.alpha' + m.beta - 4) / 4) g0 = 1 := by
  have hbal := origin_limit_balance_of_zero_coupling hε hcoup hODE hf hg hxg' hg0
  have hg_mul : g0 ^ ((m.alpha' + m.beta - 4) / 4) * g0 ^ (1 - (m.alpha' + m.beta) / 4) = 1 := by
    rw [← Real.rpow_add hg0, show (m.alpha' + m.beta - 4) / 4 + (1 - (m.alpha' + m.beta) / 4) = 0
      by ring, Real.rpow_zero]
  rw [g0RootEq_apply]
  calc g0 * (1 + 4 * tau / B * g0 ^ ((m.alpha' + m.beta - 4) / 4))
      = g0 + (g0 ^ ((m.alpha' + m.beta - 4) / 4) / B) * (4 * tau * g0) := by ring
    _ = g0 + (B / B) * (g0 ^ ((m.alpha' + m.beta - 4) / 4) *
          g0 ^ (1 - (m.alpha' + m.beta) / 4)) * (1 - g0) := by rw [hbal]; ring
    _ = 1 := by rw [div_self hB, hg_mul]; ring

/-- Middle root branch when `\omega = 0`, `4 \le \alpha' + \beta`, and `0 < \mathcal{B}`. -/
theorem origin_limit_rootEq_of_omega_zero (hε : 0 < ε) (hB : 0 < B) (hab : 4 ≤ m.alpha' + m.beta)
    (hg_pos : ∀ xi ∈ Set.Ioo 0 ε, 0 < g xi)
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesMatterSimODEAt m tau 0 delta B f g (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0)) :
    0 < g0 ∧ g0RootEq (4 * tau / B) ((m.alpha' + m.beta - 4) / 4) g0 = 1 := by
  have hg0 := origin_limit_ne_zero_of_zero_coupling hε hB (zero_mul _) hab hg_pos hODE hf hg hxg'
  exact ⟨hg0, origin_limit_rootEq_of_zero_coupling hε hB.ne' (zero_mul _) hODE hf hg hxg' hg0⟩

/-- Specialization of `\omega = 0` to `\beta = 4` (`0 < \alpha'`, `\mu < 1`): `\omega = 0`,
`\tau = 1 / \alpha'`, `0 < g_0 < 1`, and `g_0 (1 + (4 / (\alpha' \mathcal{B})) g_0^{\alpha'/4})
= 1`. -/
theorem origin_limit_beta_four_specialization (hbeta : m.beta = 4) (halpha' : 0 < m.alpha')
    (hmu : m.mu < 1) (hε : 0 < ε) (hB : 0 < B) (hg_pos : ∀ xi ∈ Set.Ioo 0 ε, 0 < g xi)
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesMatterSimODEAt m m.tau m.omega delta B f g (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0)) :
    m.omega = 0 ∧ m.tau = 1 / m.alpha' ∧ 0 < g0 ∧ g0 < 1 ∧
      g0 * (1 + (4 / (m.alpha' * B)) * g0 ^ (m.alpha' / 4)) = 1 := by
  have homega : m.omega = 0 := by rw [MaterialModel.omega_def, hbeta]; ring
  have htau : m.tau = 1 / m.alpha' := by
    rw [MaterialModel.tau_def, MaterialModel.tauDenom_def, hbeta]
    field_simp [sub_ne_zero.mpr hmu.ne', halpha'.ne']; ring
  have hg0 := origin_limit_ne_zero_of_zero_coupling hε hB (by rw [homega, zero_mul])
    (by linarith) hg_pos hODE hf hg hxg'
  have hroot : g0RootEq (4 / (m.alpha' * B)) (m.alpha' / 4) g0 = 1 := by
    have hr := origin_limit_rootEq_of_zero_coupling hε hB.ne' (by rw [homega, zero_mul])
      hODE hf hg hxg' hg0
    rwa [htau, hbeta, show 4 * (1 / m.alpha') / B = 4 / (m.alpha' * B) by
      field_simp [halpha'.ne', hB.ne'], show (m.alpha' + 4 - 4) / 4 = m.alpha' / 4 by ring] at hr
  have hg0_lt := g0Root_lt_one (div_pos (by norm_num) (mul_pos halpha' hB)) hg0 hroot
  rw [g0RootEq_apply] at hroot; exact ⟨homega, htau, hg0, hg0_lt, hroot⟩

/-- Boundary nuance `\lambda' + \mu = 0`: even when `\omega \ne 0`, `\lambda' + \mu = 0` forces
`\xi^{-\omega(\lambda' + \mu)} = 1`, placing positive limits in the middle root branch. -/
theorem origin_limit_lam'_add_mu_zero_nuance (hε : 0 < ε) (hB : B ≠ 0) (hlm : m.lam' + m.mu = 0)
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesMatterSimODEAt m tau omega delta B f g (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0)) (hg0 : 0 < g0) :
    (∀ xi : ℝ, 0 < xi → xi ^ (-(omega * (m.lam' + m.mu))) = 1) ∧
      g0RootEq (4 * tau / B) ((m.alpha' + m.beta - 4) / 4) g0 = 1 :=
  ⟨fun _ _ ↦ by rw [hlm, mul_zero, neg_zero, Real.rpow_zero],
    origin_limit_rootEq_of_zero_coupling hε hB (by rw [hlm, mul_zero]) hODE hf hg hxg' hg0⟩

end OriginLimits

/-- Explicit witness proving `\lambda' + \mu > 0` is essential when `\omega < 0`: a physical
`MaterialModel` (`\lambda' = \mu = 0`, `\omega = -1`, `\tau = 1`) solves the matter ODE with
`0 < g_0 < 1`. -/
theorem zeroLamMu_neg_omega_nonzero_limit_witness :
    ∃ (m : MaterialModel) (f g g' : ℝ → ℝ) (g0 : ℝ),
      m.IsPhysical ∧ m.omega < 0 ∧ m.tau ≠ 0 ∧ m.lam' + m.mu = 0 ∧
        (∀ xi ∈ Set.Ioo (0 : ℝ) 1, 0 < g xi) ∧
        (∀ xi ∈ Set.Ioo (0 : ℝ) 1,
          SatisfiesMatterSimODEAt m m.tau m.omega m.delta 1 f g (g' xi) xi) ∧
        Tendsto f (𝓝[>] 0) (𝓝 1) ∧ Tendsto g (𝓝[>] 0) (𝓝 g0) ∧
        Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0) ∧ 0 < g0 ∧ g0 < 1 := by
  let m : MaterialModel :=
    { c := 1, a := 1, G := 1, G' := 1, Fmat := 1, rho0 := 1, T0 := 1,
      alpha := 2, alpha' := 2, lam := 0, lam' := 0, beta := 3, mu := 0 }
  have ⟨homega, htau, hlm⟩ : m.omega = -1 ∧ m.tau = 1 ∧ m.lam' + m.mu = 0 := by
    rw [MaterialModel.omega_def, MaterialModel.omegaDenom_def,
      MaterialModel.tau_def, MaterialModel.tauDenom_def]; dsimp [m]; norm_num
  obtain ⟨g0, ⟨hg0_pos, hg0_eq⟩, _⟩ :=
    existsUnique_g0Root (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine ⟨m, fun _ ↦ 1, fun _ ↦ g0, fun _ ↦ 0, g0, by constructor <;> norm_num, by linarith,
    by linarith, hlm, fun _ _ ↦ hg0_pos, ?_, tendsto_const_nhds, tendsto_const_nhds, by simp,
    hg0_pos, g0Root_lt_one (by norm_num) hg0_pos hg0_eq⟩
  intro xi _; rw [satisfiesMatterSimODEAt_iff]; refine ⟨hasDerivAt_const xi g0, ?_⟩
  rw [show m.omega * (m.lam' + m.mu) = 0 by rw [hlm, mul_zero], neg_zero, Real.rpow_zero,
    show 1 - (m.alpha' + m.beta) / 4 = -(1 / 4 : ℝ) by dsimp [m]; norm_num, htau, one_mul, one_mul]
  rw [g0RootEq_apply] at hg0_eq
  have hcancel : g0 ^ (-(1 / 4 : ℝ)) * g0 ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hg0_pos, neg_add_cancel, Real.rpow_zero]
  linear_combination g0 ^ (-(1 / 4 : ℝ)) * hg0_eq - 4 * g0 * hcancel

/-- Unified near-origin `g_0` trichotomy for solutions of `SatisfiesSimODEAt`, covering both
coupling-product signs and the `\omega`-sign branches with `0 < \lambda' + \mu`. -/
theorem origin_limit_trichotomy_of_simODE {m : MaterialModel} {tau omega delta A B ε g0 g'0 : ℝ}
    {f f' g f'' g' : ℝ → ℝ} (hε : 0 < ε) (hB : 0 < B) (hg_pos : ∀ xi ∈ Set.Ioo 0 ε, 0 < g xi)
    (hODE : ∀ xi ∈ Set.Ioo 0 ε, SatisfiesSimODEAt m tau omega delta A B f f' g (f'' xi) (g' xi) xi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 1)) (hg : Tendsto g (𝓝[>] 0) (𝓝 g0))
    (hg' : Tendsto g' (𝓝[>] 0) (𝓝 g'0)) :
    ((0 < omega * (m.lam' + m.mu) → 0 < g0 → g0 = 1) ∧
      (0 < omega * (m.lam' + m.mu) → 4 ≤ m.alpha' + m.beta → g0 = 1) ∧
      (0 < omega → 0 < m.lam' + m.mu → 4 ≤ m.alpha' + m.beta → g0 = 1)) ∧
    ((omega * (m.lam' + m.mu) < 0 → tau ≠ 0 → g0 = 0) ∧
      (omega < 0 → 0 < m.lam' + m.mu → tau ≠ 0 → g0 = 0)) ∧
    (omega * (m.lam' + m.mu) = 0 → 0 < g0 →
      g0RootEq (4 * tau / B) ((m.alpha' + m.beta - 4) / 4) g0 = 1) := by
  have hm := fun xi hxi ↦ satisfiesMatterSimODEAt_of_simODE (hODE xi hxi)
  have hxg' : Tendsto (fun xi ↦ xi * g' xi) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_id_nhdsGT.mul hg'
  exact ⟨⟨fun hc hg0 ↦ origin_limit_eq_one_of_pos_coupling_of_pos hε hB hc hm hf hg hxg' hg0,
      fun hc hab ↦ origin_limit_eq_one_of_pos_coupling hε hB hc hab hg_pos hm hf hg hxg',
      fun hω hlm hab ↦
        origin_limit_eq_one_of_pos_coupling hε hB (mul_pos hω hlm) hab hg_pos hm hf hg hxg'⟩,
    ⟨fun hc htau ↦ origin_limit_eq_zero_of_neg_coupling hε hc htau hm hf hg hxg',
      fun hω hlm htau ↦
        origin_limit_eq_zero_of_neg_coupling hε (mul_neg_of_neg_of_pos hω hlm) htau hm hf hg hxg'⟩,
    fun hc hg0 ↦ origin_limit_rootEq_of_zero_coupling hε hB.ne' hc hm hf hg hxg' hg0⟩

/-! ### 3. Thermodynamic Equilibrium (LTE) Limit `\mathcal{B} \gg 1` -/

/-- Exact local equilibrium gap identity from the matter similarity equation. -/
theorem lte_gap_formula {m : MaterialModel} {tau omega delta A B : ℝ}
    {f f' g : ℝ → ℝ} {f'' g' xi : ℝ} (hxi : 0 < xi) (hg : 0 < g xi) (hB : B ≠ 0)
    (hode : SatisfiesSimODEAt m tau omega delta A B f f' g f'' g' xi) :
    f xi - g xi = (4 * tau * g xi - delta * xi * g') /
      (B * xi ^ (-(omega * (m.lam' + m.mu))) * (g xi) ^ (1 - (m.alpha' + m.beta) / 4)) := by
  rw [satisfiesSimODEAt_iff] at hode
  have hden : B * xi ^ (-(omega * (m.lam' + m.mu))) *
      (g xi) ^ (1 - (m.alpha' + m.beta) / 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB (Real.rpow_pos_of_pos hxi _).ne') (Real.rpow_pos_of_pos hg _).ne'
  exact eq_div_of_mul_eq hden (by rw [mul_comm]; exact hode.2.2.2.2.symm)

/-- Explicit `O(1 / \mathcal{B})` pointwise bound on `|f(\xi) - g(\xi)|` for `0 < \mathcal{B}`,
`0 < \xi`, and `0 < g(\xi)`. -/
theorem lte_gap_abs_bound {m : MaterialModel} {tau omega delta A B : ℝ}
    {f f' g : ℝ → ℝ} {f'' g' xi : ℝ} (hxi : 0 < xi) (hg : 0 < g xi) (hB : 0 < B)
    (hode : SatisfiesSimODEAt m tau omega delta A B f f' g f'' g' xi) :
    |f xi - g xi| ≤ (|4 * tau * g xi - delta * xi * g'| /
      (xi ^ (-(omega * (m.lam' + m.mu))) * (g xi) ^ (1 - (m.alpha' + m.beta) / 4))) / |B| := by
  have hgap := lte_gap_formula hxi hg hB.ne' hode
  have hden : 0 < xi ^ (-(omega * (m.lam' + m.mu))) * (g xi) ^ (1 - (m.alpha' + m.beta) / 4) :=
    mul_pos (Real.rpow_pos_of_pos hxi _) (Real.rpow_pos_of_pos hg _)
  exact le_of_eq (by
    rw [hgap, abs_div, mul_assoc B, abs_mul, abs_of_pos hden, div_mul_eq_div_div, div_right_comm])

private lemma tendsto_zero_of_abs_le_const_div {u : ℝ → ℝ} {C : ℝ}
    (hbd : ∀ᶠ B in atTop, |u B| ≤ C / B) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbd

/-- Pointwise LTE convergence at rate `O(1 / \mathcal{B})` as `\mathcal{B} \to +\infty` for
fixed positive point data `(xi, gVal, gDeriv)`. -/
theorem lte_gap_tendsto_zero_of_point_data {m : MaterialModel}
    {tau omega delta A xi gVal gDeriv : ℝ} (hxi : 0 < xi) (hgVal : 0 < gVal)
    {f f' g : ℝ → ℝ → ℝ} {f'' g' : ℝ → ℝ}
    (hode : ∀ᶠ B in atTop, g B xi = gVal ∧ g' B = gDeriv ∧
      SatisfiesSimODEAt m tau omega delta A B (f B) (f' B) (g B) (f'' B) (g' B) xi) :
    let C : ℝ := |4 * tau * gVal - delta * xi * gDeriv| /
      (xi ^ (-(omega * (m.lam' + m.mu))) * gVal ^ (1 - (m.alpha' + m.beta) / 4))
    (∀ᶠ B in atTop, |f B xi - gVal| ≤ C / B) ∧ Tendsto (fun B ↦ f B xi - gVal) atTop (𝓝 0) := by
  intro C
  have hbd : ∀ᶠ B in atTop, |f B xi - gVal| ≤ C / B := by
    filter_upwards [hode, eventually_gt_atTop (0 : ℝ)] with B ⟨hgB, hg'B, hBode⟩ hBp
    have h := lte_gap_abs_bound hxi (by rwa [hgB]) hBp hBode
    rwa [hgB, hg'B, abs_of_pos hBp] at h
  exact ⟨hbd, tendsto_zero_of_abs_le_const_div hbd⟩

/-- Uniform `O(1 / \mathcal{B})` bound on `|f_B(\xi) - g_B(\xi)|` under `0 < gMin \le g_B(\xi)
\le gMax` and `|g'_B| \le M`. -/
theorem lte_gap_uniform_bound {m : MaterialModel} {tau omega delta A B xi gMin gMax M : ℝ}
    {f f' g : ℝ → ℝ} {f'' g' : ℝ} (hxi : 0 < xi) (hB : 0 < B) (hgMin : 0 < gMin)
    (hg_lo : gMin ≤ g xi) (hg_hi : g xi ≤ gMax) (hg' : |g'| ≤ M)
    (hode : SatisfiesSimODEAt m tau omega delta A B f f' g f'' g' xi) :
    |f xi - g xi| ≤ ((4 * |tau| * gMax + |delta| * xi * M) /
      (xi ^ (-(omega * (m.lam' + m.mu))) * min (gMin ^ (1 - (m.alpha' + m.beta) / 4))
        (gMax ^ (1 - (m.alpha' + m.beta) / 4)))) / B := by
  have hg_pos : 0 < g xi := lt_of_lt_of_le hgMin hg_lo
  have hbd := lte_gap_abs_bound hxi hg_pos hB hode; rw [abs_of_pos hB] at hbd
  have h1 : |4 * tau * g xi| ≤ 4 * |tau| * gMax := by
    simpa [abs_mul, abs_of_pos hg_pos] using
      mul_le_mul_of_nonneg_left hg_hi (mul_nonneg (by norm_num) (abs_nonneg tau))
  have h2 : |delta * xi * g'| ≤ |delta| * xi * M := by
    simpa [abs_mul, abs_of_pos hxi] using
      mul_le_mul_of_nonneg_left hg' (mul_nonneg (abs_nonneg delta) hxi.le)
  have hnum : |4 * tau * g xi - delta * xi * g'| ≤ 4 * |tau| * gMax + |delta| * xi * M := by
    linarith [abs_sub (4 * tau * g xi) (delta * xi * g')]
  let q : ℝ := 1 - (m.alpha' + m.beta) / 4
  have hpow_lo : min (gMin ^ q) (gMax ^ q) ≤ (g xi) ^ q := by
    rcases le_total 0 q with hq | hq
    · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow hgMin.le hg_lo hq)
    · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos hg_pos hg_hi hq)
  have hxpow : 0 < xi ^ (-(omega * (m.lam' + m.mu))) := Real.rpow_pos_of_pos hxi _
  have hfrac : |4 * tau * g xi - delta * xi * g'| /
        (xi ^ (-(omega * (m.lam' + m.mu))) * (g xi) ^ q) ≤
      (4 * |tau| * gMax + |delta| * xi * M) /
        (xi ^ (-(omega * (m.lam' + m.mu))) * min (gMin ^ q) (gMax ^ q)) :=
    div_le_div₀ (le_trans (abs_nonneg _) hnum) hnum
      (mul_pos hxpow (lt_min (Real.rpow_pos_of_pos hgMin q)
        (Real.rpow_pos_of_pos (hg_pos.trans_le hg_hi) q)))
      (mul_le_mul_of_nonneg_left hpow_lo hxpow.le)
  exact le_trans hbd (div_le_div_of_nonneg_right hfrac hB.le)

/-- Uniform LTE convergence `f_B(\xi) - g_B(\xi) \to 0` as `\mathcal{B} \to +\infty`. -/
theorem lte_gap_uniform_tendsto_zero {m : MaterialModel} {tau omega delta A xi gMin gMax M : ℝ}
    (hxi : 0 < xi) (hgMin : 0 < gMin) {f f' g : ℝ → ℝ → ℝ} {f'' g' : ℝ → ℝ}
    (hode : ∀ᶠ B in atTop, gMin ≤ g B xi ∧ g B xi ≤ gMax ∧ |g' B| ≤ M ∧
      SatisfiesSimODEAt m tau omega delta A B (f B) (f' B) (g B) (f'' B) (g' B) xi) :
    Tendsto (fun B ↦ f B xi - g B xi) atTop (𝓝 0) := by
  refine tendsto_zero_of_abs_le_const_div (C := (4 * |tau| * gMax + |delta| * xi * M) /
    (xi ^ (-(omega * (m.lam' + m.mu))) *
      min (gMin ^ (1 - (m.alpha' + m.beta) / 4)) (gMax ^ (1 - (m.alpha' + m.beta) / 4)))) ?_
  filter_upwards [hode, eventually_gt_atTop (0 : ℝ)] with B ⟨hlo, hhi, hM, hBode⟩ hBp using
    lte_gap_uniform_bound hxi hBp hgMin hlo hhi hM hBode

/-- Convergence of `f_B(\xi)^{1/4} - g_B(\xi)^{1/4} \to 0` as `\mathcal{B} \to +\infty`. -/
theorem lte_temp_gap_tendsto_zero {m : MaterialModel} {tau omega delta A xi gVal gDeriv : ℝ}
    (hxi : 0 < xi) (hgVal : 0 < gVal) {f f' g : ℝ → ℝ → ℝ} {f'' g' : ℝ → ℝ}
    (hode : ∀ᶠ B in atTop, g B xi = gVal ∧ g' B = gDeriv ∧
      SatisfiesSimODEAt m tau omega delta A B (f B) (f' B) (g B) (f'' B) (g' B) xi) :
    Tendsto (fun B ↦ (f B xi) ^ (1 / 4 : ℝ) - (g B xi) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have hf_t : Tendsto (fun B ↦ f B xi) atTop (𝓝 gVal) := by
    simpa using ((lte_gap_tendsto_zero_of_point_data hxi hgVal hode).2).add
      (tendsto_const_nhds (x := gVal))
  have hg_pow : Tendsto (fun B ↦ (g B xi) ^ (1 / 4 : ℝ)) atTop (𝓝 (gVal ^ (1 / 4 : ℝ))) :=
    tendsto_const_nhds.congr' (by filter_upwards [hode] with B hB; rw [hB.1])
  simpa using (hf_t.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))).sub hg_pow

/-- Non-vacuity witness for the LTE limit on `samplePhysicalModel` at `\xi = 1`. -/
theorem lte_nonvacuity_witness (A : ℝ) :
    ∃ (f f' g : ℝ → ℝ → ℝ) (f'' g' : ℝ → ℝ),
      (∀ B : ℝ, 0 < B → g B 1 = 1 ∧ g' B = 0 ∧
        SatisfiesSimODEAt samplePhysicalModel samplePhysicalModel.tau samplePhysicalModel.omega
          samplePhysicalModel.delta A B (f B) (f' B) (g B) (f'' B) (g' B) 1) ∧
      Tendsto (fun B ↦ f B 1 - g B 1) atTop (𝓝 0) := by
  obtain ⟨_, htau, homega, hdelta⟩ := samplePhysicalModel_isPhysical
  have hlam : samplePhysicalModel.lam = 1 / 5 := by rw [samplePhysicalModel_def]
  let c1 : ℝ → ℝ := fun B ↦ (24 * (1 + 24 / B) + A * (24 / B)) / (1 / 14)
  let f : ℝ → ℝ → ℝ := fun B x ↦ 1 + 24 / B + c1 B * (x - 1)
  let f' : ℝ → ℝ → ℝ := fun B _ ↦ c1 B
  let g : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hsim : ∀ B : ℝ, 0 < B → g B 1 = 1 ∧ (0 : ℝ) = 0 ∧
      SatisfiesSimODEAt samplePhysicalModel samplePhysicalModel.tau samplePhysicalModel.omega
        samplePhysicalModel.delta A B (f B) (f' B) (g B) 0 0 1 := by
    intro B hB; refine ⟨rfl, rfl, ?_⟩; rw [satisfiesSimODEAt_iff]
    refine ⟨by simpa [f, f'] using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul
      (c1 B)).const_add (1 + 24 / B), hasDerivAt_const 1 (c1 B), hasDerivAt_const 1 1, ?_, ?_⟩
    · simp only [f, g, f', c1, sub_self, mul_zero, add_zero, Real.one_rpow, htau, homega, hdelta,
        hlam]
      field_simp [hB.ne']; ring
    · simp only [f, g, sub_self, mul_zero, add_zero, Real.one_rpow, htau, hdelta]
      field_simp [hB.ne']; ring
  refine ⟨f, f', g, fun _ ↦ 0, fun _ ↦ 0, hsim, ?_⟩
  simpa [g] using (lte_gap_tendsto_zero_of_point_data zero_lt_one zero_lt_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun B hB ↦ hsim B hB)).2

end

end Papers.arxiv_2411_14891
