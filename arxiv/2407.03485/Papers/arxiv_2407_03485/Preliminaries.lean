module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, J. E. Navarro Caballero,
   M. Geremia, R. T. Marcavillaca, "A strongly convergent inertial inexact proximal-point
   algorithm for monotone inclusions with applications to variational inequalities",
   arXiv:2407.03485, https://arxiv.org/abs/2407.03485. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Optimization.MonotoneOperator.EnlargementCalculus
public import PaperLib.Optimization.MonotoneOperator.HaugazeauInertial
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminaries for the Inertial Inexact Proximal-Point Algorithm (`arXiv:2407.03485`, §2 & App. B)

This module formalizes Section 2 and Appendix B of Marques Alves, Navarro Caballero, Geremia, and
Marcavillaca (`arXiv:2407.03485`), building directly on the canonical carriers from
`MonotoneOperator`, `VariationalAnalysis`, `TauCeti`, and `Metric.nearestPointProj`:

- $\varepsilon$-enlargement properties (`pr_teps_a`–`pr_teps_g`, Proposition 2.1), indicator /
  normal-cone bridges $N_C = \partial \delta_C$ and
  $N_C^\varepsilon = \partial_\varepsilon \delta_C$;
- Relative-error $\sigma$-approximate proximal solutions `IsApproxProxSol` (Definition 2.2) and the
  exact case $\sigma = 0$;
- Equivalent inner-product characterization and zero-point equivalences (`lm_equiv_iff`,
  `lm_equiv_tfae`, Lemma 2.3);
- Half-space separator `proxSeparator` and lower bound on the projection residual (`lm_olimp`,
  Lemma 2.4);
- Orthogonal projection firm nonexpansiveness and variational characterization
  (`proj_firmly_nonexpansive`, `proj_characterization`, eqs. `(11)`–`(12)`);
- Auxiliary Hilbert identities and constrained quadratic minimization (`lm_imp01_a`–`lm_imp01_c`,
  `lm_min`, Lemmas B.1–B.2).

## Main declarations

- `Papers.arxiv_2407_03485.pr_teps_a` through `Papers.arxiv_2407_03485.pr_teps_g`
- `Papers.arxiv_2407_03485.enlargement_convexNormalCone_eq_epsSubdifferential_charIndicator`
- `Papers.arxiv_2407_03485.IsApproxProxSol`
- `Papers.arxiv_2407_03485.lm_equiv_iff`, `Papers.arxiv_2407_03485.lm_equiv_tfae`
- `Papers.arxiv_2407_03485.proxSeparator`, `Papers.arxiv_2407_03485.lm_olimp`
- `Papers.arxiv_2407_03485.proj_firmly_nonexpansive`,
  `Papers.arxiv_2407_03485.proj_characterization`
- `Papers.arxiv_2407_03485.lm_imp01_a`, `Papers.arxiv_2407_03485.lm_imp01_b`,
  `Papers.arxiv_2407_03485.lm_imp01_c`, `Papers.arxiv_2407_03485.lm_min`
-/

public section

namespace Papers.arxiv_2407_03485

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Enlargement Properties and Indicator/Normal-Cone Bridges (§2) -/

section EnlargementProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Paper-sign characterization of the $\varepsilon$-enlargement eq. `(5)`:
$v \in T^\varepsilon(x) \iff \forall (y, u) \in \mathrm{gra}(T),\;
\langle u - v, y - x \rangle \ge -\varepsilon$. -/
theorem mem_enlargement_iff_paper {ε : ℝ} {T : H → Set H} {x v : H} :
    v ∈ MonotoneOperator.enlargement ε T x ↔
      ∀ ⦃y u : H⦄, u ∈ T y → -ε ≤ ⟪u - v, y - x⟫_ℝ := by
  simp only [MonotoneOperator.mem_enlargement_iff]
  refine ⟨fun h y u hu ↦ ?_, fun h y u hu ↦ ?_⟩
  · have hxy : ⟪x - y, v - u⟫_ℝ = ⟪u - v, y - x⟫_ℝ := by
      rw [show x - y = -(y - x) by abel, show v - u = -(u - v) by abel,
        inner_neg_neg, real_inner_comm]
    exact hxy ▸ h hu
  · have hxy : ⟪x - y, v - u⟫_ℝ = ⟪u - v, y - x⟫_ℝ := by
      rw [show x - y = -(y - x) by abel, show v - u = -(u - v) by abel,
        inner_neg_neg, real_inner_comm]
    exact hxy.symm ▸ h hu

/-- `VariationalAnalysis.charIndicator C` coincides pointwise with
`MonotoneOperator.indicatorEReal C`. -/
@[simp]
theorem charIndicator_eq_indicatorEReal {E : Type*} (C : Set E) :
    VariationalAnalysis.charIndicator C = MonotoneOperator.indicatorEReal C := by
  funext x
  by_cases hx : x ∈ C <;> simp [hx]

/-- The subdifferential of the characteristic indicator $\delta_C$ equals the convex normal cone
$N_C$. -/
theorem subdifferential_charIndicator_eq_convexNormalCone (C : Set H) :
    TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator C) =
      VariationalAnalysis.convexNormalCone C := by
  rw [charIndicator_eq_indicatorEReal,
    MonotoneOperator.subdifferential_indicatorEReal_eq_convexNormalCone]

/-- Membership characterization of the $\varepsilon$-enlargement of the normal cone $N_C$ of a
nonempty closed convex set $C$ in a real Hilbert space:
$v \in N_C^\varepsilon(x) \iff x \in C \wedge \forall y \in C,\; \langle v, y - x \rangle \le
\varepsilon$. -/
theorem mem_enlargement_convexNormalCone_iff [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {ε : ℝ} {x v : H} :
    v ∈ MonotoneOperator.enlargement ε (VariationalAnalysis.convexNormalCone C) x ↔
      x ∈ C ∧ ∀ y ∈ C, ⟪v, y - x⟫_ℝ ≤ ε := by
  constructor
  · intro hv
    by_cases hx : x ∈ C
    · refine ⟨hx, fun y hy ↦ ?_⟩
      have h0 : (0 : H) ∈ VariationalAnalysis.convexNormalCone C y :=
        VariationalAnalysis.zero_mem_convexNormalCone hy
      have hin := hv h0
      rw [sub_zero, show x - y = -(y - x) by abel, inner_neg_left, real_inner_comm] at hin
      linarith
    · exfalso
      let y : H := Metric.nearestPointProj C x
      have hunp : x ∈ Metric.unpSet C :=
        Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv ▸ mem_univ x
      have hyC : y ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet hunp
      have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr fun heq ↦ hx (heq ▸ hyC)
      have hxy_sq : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxy_ne)
      have hnorm : x - y ∈ VariationalAnalysis.convexNormalCone C y :=
        VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv x
      let t : ℝ := max 0 ((ε + ⟪x - y, v⟫_ℝ + 1) / ‖x - y‖ ^ 2)
      have ht_nonneg : 0 ≤ t := le_max_left 0 _
      have hu : t • (x - y) ∈ VariationalAnalysis.convexNormalCone C y :=
        VariationalAnalysis.smul_mem_convexNormalCone ht_nonneg hnorm
      have hin := hv hu
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
      have ht_le : (ε + ⟪x - y, v⟫_ℝ + 1) / ‖x - y‖ ^ 2 ≤ t := le_max_right 0 _
      have hmul : ε + ⟪x - y, v⟫_ℝ + 1 ≤ t * ‖x - y‖ ^ 2 := (div_le_iff₀ hxy_sq).mp ht_le
      linarith
  · rintro ⟨hx, hv⟩ y u hu
    have hu_in : ⟪u, x - y⟫_ℝ ≤ 0 := hu.2 x hx
    have h1 : ⟪x - y, v⟫_ℝ = -⟪v, y - x⟫_ℝ := by
      rw [real_inner_comm, show x - y = -(y - x) by abel, inner_neg_right]
    have h2 : ⟪x - y, u⟫_ℝ = ⟪u, x - y⟫_ℝ := real_inner_comm _ _
    rw [inner_sub_right, h1, h2]
    linarith [hv y hu.1]

/-- For a nonempty closed convex set $C$ in a real Hilbert space, $N_C^\varepsilon =
\partial_\varepsilon \delta_C$ (Section 2, p. 5). -/
theorem enlargement_convexNormalCone_eq_epsSubdifferential_charIndicator [CompleteSpace H]
    {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (ε : ℝ) :
    MonotoneOperator.enlargement ε (VariationalAnalysis.convexNormalCone C) =
      TauCeti.epsSubdifferential (innerₗ H) (VariationalAnalysis.charIndicator C) ε := by
  classical
  funext x
  ext v
  rw [mem_enlargement_convexNormalCone_iff hC_ne hC_closed hC_conv,
    TauCeti.mem_epsSubdifferential_iff]
  by_cases hx : x ∈ C
  · simp only [hx, true_and, VariationalAnalysis.charIndicator_of_mem hx, ne_eq,
      EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add]
    refine ⟨fun h y ↦ ?_, fun h y hy ↦ ?_⟩
    · by_cases hy : y ∈ C
      · simp only [VariationalAnalysis.charIndicator_of_mem hy, EReal.coe_nonpos,
          sub_nonpos, innerₗ_apply_apply]
        rw [real_inner_comm]
        exact h y hy
      · simp [hy]
    · have hin := h y
      simp only [VariationalAnalysis.charIndicator_of_mem hy, EReal.coe_nonpos,
        sub_nonpos, innerₗ_apply_apply] at hin
      rwa [real_inner_comm] at hin
  · simp [hx]

/-- Proposition 2.1(a): $\varepsilon_1 \le \varepsilon_2 \implies T^{\varepsilon_1}(x) \subseteq
T^{\varepsilon_2}(x)$. -/
theorem pr_teps_a {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (T : H → Set H) (x : H) :
    MonotoneOperator.enlargement ε₁ T x ⊆ MonotoneOperator.enlargement ε₂ T x :=
  MonotoneOperator.enlargement_mono hε

/-- Proposition 2.1(b): $T^{\varepsilon_1}(x) + S^{\varepsilon_2}(x) \subseteq
(T + S)^{\varepsilon_1 + \varepsilon_2}(x)$. -/
theorem pr_teps_b (T S : H → Set H) (x : H) (ε₁ ε₂ : ℝ) :
    MonotoneOperator.opAdd (MonotoneOperator.enlargement ε₁ T)
      (MonotoneOperator.enlargement ε₂ S) x ⊆
      MonotoneOperator.enlargement (ε₁ + ε₂) (MonotoneOperator.opAdd T S) x :=
  MonotoneOperator.opAdd_enlargement_subset T S x

/-- Proposition 2.1(c): $T$ is monotone if and only if $\mathrm{gra}(T) \subseteq
\mathrm{gra}(T^0)$. -/
theorem pr_teps_c (T : H → Set H) :
    MonotoneOperator.IsSetMonotone T ↔
      MonotoneOperator.graph T ⊆ MonotoneOperator.graph (MonotoneOperator.enlargement 0 T) :=
  MonotoneOperator.isSetMonotone_iff_graph_subset_enlargement_zero

/-- Proposition 2.1(d): $T$ is maximal monotone if and only if $T = T^0$. -/
theorem pr_teps_d (T : H → Set H) :
    MonotoneOperator.IsMaximalMonotone T ↔ T = MonotoneOperator.enlargement 0 T :=
  MonotoneOperator.isMaximalMonotone_iff_enlargement_zero_eq

/-- Proposition 2.1(e) (generalized):
$\partial_\varepsilon f(x) \subseteq (\partial f)^\varepsilon(x)$
for every $f : H \to \overline{\mathbb{R}}$, $x \in H$, and $\varepsilon \in \mathbb{R}$. -/
theorem pr_teps_e (f : H → EReal) (x : H) (ε : ℝ) :
    TauCeti.epsSubdifferential (innerₗ H) f ε x ⊆
      MonotoneOperator.enlargement ε (TauCeti.subdifferential (innerₗ H) f) x := by
  intro v hv y u hu
  have hfx_top : f x ≠ ⊤ := TauCeti.ne_top_of_mem_epsSubdifferential (innerₗ H) hv
  have hfy_top : f y ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu
  have h1 := TauCeti.toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ H) hv hfy_top
  have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu hfx_top
  rw [innerₗ_apply_apply] at h1 h2
  have hswap : ⟪x - y, v⟫_ℝ = -⟪y - x, v⟫_ℝ := by
    rw [show x - y = -(y - x) by abel, inner_neg_left]
  rw [inner_sub_right, hswap]
  linarith

/-- Proposition 2.1(f) (generalized): sequential weak-strong closure of $\varepsilon$-enlargements
under $v_k \in T^{\varepsilon_k}(y_k)$, $y_k \rightharpoonup y$, $v_k \to v$, and
$\varepsilon_k \to \varepsilon$. -/
theorem pr_teps_f {T : H → Set H} {y v : ℕ → H} {ε : ℕ → ℝ} {y₀ v₀ : H} {ε₀ : ℝ}
    (hmem : ∀ k, v k ∈ MonotoneOperator.enlargement (ε k) T (y k))
    (hy : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H y₀)))
    (hv : Tendsto v atTop (𝓝 v₀)) (hε : Tendsto ε atTop (𝓝 ε₀)) :
    v₀ ∈ MonotoneOperator.enlargement ε₀ T y₀ :=
  MonotoneOperator.mem_enlargement_of_tendsto_toWeakSpace_of_tendsto hmem hy hv hε

/-- Proposition 2.1(g): if $u \in \partial f(x)$ and $y \in \mathrm{dom}(f)$
(i.e. $f(y) \neq \top$), then $u \in \partial_\varepsilon f(y)$ with
$\varepsilon = f(y) - (f(x) + \langle y - x, u \rangle)$. -/
theorem pr_teps_g {f : H → EReal} {x y u : H} (hu : u ∈ TauCeti.subdifferential (innerₗ H) f x)
    (hy : f y ≠ ⊤) :
    u ∈ TauCeti.epsSubdifferential (innerₗ H) f
      ((f y).toReal - ((f x).toReal + ⟪y - x, u⟫_ℝ)) y := by
  have hbot : ∀ w, f w ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hu
  rw [TauCeti.mem_epsSubdifferential_iff_forall_toReal_add_sub_le (innerₗ H) hbot hy]
  intro z hz
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu hz
  rw [innerₗ_apply_apply] at hsub ⊢
  have hlin : ⟪z - y, u⟫_ℝ + ⟪y - x, u⟫_ℝ = ⟪z - x, u⟫_ℝ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  linarith

/-- Specialization of Proposition 2.1(g) to the normal cone $N_C$: if $u \in N_C(x)$ and
$y \in C$, then $u \in N_C^\varepsilon(y)$ for $\varepsilon = \langle u, x - y \rangle$. -/
theorem mem_enlargement_convexNormalCone_of_mem [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x y u : H}
    (hu : u ∈ VariationalAnalysis.convexNormalCone C x) (hy : y ∈ C) :
    u ∈ MonotoneOperator.enlargement ⟪u, x - y⟫_ℝ (VariationalAnalysis.convexNormalCone C) y := by
  rw [enlargement_convexNormalCone_eq_epsSubdifferential_charIndicator hC_ne hC_closed hC_conv]
  rw [← subdifferential_charIndicator_eq_convexNormalCone] at hu
  have hε : ⟪u, x - y⟫_ℝ =
      (VariationalAnalysis.charIndicator C y).toReal -
        ((VariationalAnalysis.charIndicator C x).toReal + ⟪y - x, u⟫_ℝ) := by
    have hx : x ∈ C := by
      rw [subdifferential_charIndicator_eq_convexNormalCone] at hu; exact hu.1
    rw [VariationalAnalysis.charIndicator_of_mem hy, VariationalAnalysis.charIndicator_of_mem hx]
    simp only [EReal.toReal_zero, zero_add, zero_sub]
    rw [show y - x = -(x - y) by abel, inner_neg_left, real_inner_comm]
    ring
  rw [hε]
  exact pr_teps_g hu (by simp [hy])

end EnlargementProps

/-! ### Relative-Error Approximate Proximal Solutions (§2, Def. 2.2 – Lem. 2.4) -/

section ApproxProxSol

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Definition 2.2 (`def:ine-sol`): a triple $(y, v, \varepsilon) \in \mathcal{H} \times
\mathcal{H} \times \mathbb{R}_+$ is a $\sigma$-approximate solution of the proximal system
$v \in T(y)$, $\lambda v + y - x = 0$ at $(x, \lambda) \in \mathcal{H} \times \mathbb{R}_{++}$
if $\sigma \in [0, 1)$, $v \in T^\varepsilon(y)$, and
$\|\lambda v + y - x\|^2 + 2\lambda\varepsilon \le \sigma^2 (\|\lambda v\|^2 + \|y - x\|^2)$. -/
def IsApproxProxSol (T : H → Set H) (σ : ℝ) (x : H) (lam : ℝ) (y v : H) (ε : ℝ) : Prop :=
  0 ≤ σ ∧ σ < 1 ∧ 0 < lam ∧ 0 ≤ ε ∧ v ∈ MonotoneOperator.enlargement ε T y ∧
    ‖lam • v + y - x‖ ^ 2 + 2 * lam * ε ≤ σ ^ 2 * (‖lam • v‖ ^ 2 + ‖y - x‖ ^ 2)

/-- Unfolding definition of `IsApproxProxSol`. -/
theorem isApproxProxSol_def (T : H → Set H) (σ : ℝ) (x : H) (lam : ℝ) (y v : H) (ε : ℝ) :
    IsApproxProxSol T σ x lam y v ε ↔
      0 ≤ σ ∧ σ < 1 ∧ 0 < lam ∧ 0 ≤ ε ∧ v ∈ MonotoneOperator.enlargement ε T y ∧
        ‖lam • v + y - x‖ ^ 2 + 2 * lam * ε ≤ σ ^ 2 * (‖lam • v‖ ^ 2 + ‖y - x‖ ^ 2) := by
  rw [IsApproxProxSol]

/-- Logical characterization of `IsApproxProxSol`. -/
@[simp, grind =]
theorem isApproxProxSol_iff {T : H → Set H} {σ : ℝ} {x : H} {lam : ℝ} {y v : H} {ε : ℝ} :
    IsApproxProxSol T σ x lam y v ε ↔
      0 ≤ σ ∧ σ < 1 ∧ 0 < lam ∧ 0 ≤ ε ∧ v ∈ MonotoneOperator.enlargement ε T y ∧
        ‖lam • v + y - x‖ ^ 2 + 2 * lam * ε ≤ σ ^ 2 * (‖lam • v‖ ^ 2 + ‖y - x‖ ^ 2) := by
  rw [IsApproxProxSol]

/-- Exact-case characterization (remark following Definition 2.2): when $\sigma = 0$, a
$0$-approximate solution satisfies $\varepsilon = 0$, $\lambda v + y - x = 0$,
and $v \in T^0(y)$. -/
theorem isApproxProxSol_zero_iff {T : H → Set H} {x : H} {lam : ℝ} {y v : H} {ε : ℝ} :
    IsApproxProxSol T 0 x lam y v ε ↔
      0 < lam ∧ ε = 0 ∧ lam • v + y - x = 0 ∧ v ∈ MonotoneOperator.enlargement 0 T y := by
  simp only [isApproxProxSol_iff, le_refl, zero_lt_one, true_and, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul]
  constructor
  · rintro ⟨hlam, hε, hv, hle⟩
    have hnorm0 : ‖lam • v + y - x‖ ^ 2 ≤ 0 := by nlinarith
    have hε0 : ε = 0 := by
      have hlamε : 2 * lam * ε ≤ 0 := by linarith [sq_nonneg ‖lam • v + y - x‖]
      nlinarith
    subst hε0
    refine ⟨hlam, rfl, sub_eq_zero.mp ?_, hv⟩
    rw [sub_eq_zero]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (lam • v + y - x)])
  · rintro ⟨hlam, rfl, heq, hv⟩
    exact ⟨hlam, le_rfl, hv, by simp [heq]⟩

/-- When $T$ is maximal monotone and $\lambda > 0$, the exact resolvent triple
$(J_{\lambda T}(x),\, \lambda^{-1}(x - J_{\lambda T}(x)),\, 0)$ is a $0$-approximate solution. -/
theorem isApproxProxSol_resolvent_zero [CompleteSpace H] {T : H → Set H}
    (hT : MonotoneOperator.IsMaximalMonotone T) {x : H} {lam : ℝ} (hlam : 0 < lam) :
    IsApproxProxSol T 0 x lam (MonotoneOperator.resolvent T lam x)
      (lam⁻¹ • (x - MonotoneOperator.resolvent T lam x)) 0 := by
  rw [isApproxProxSol_zero_iff]
  refine ⟨hlam, rfl, ?_, ?_⟩
  · rw [smul_inv_smul₀ hlam.ne']; abel
  · rw [MonotoneOperator.enlargement_zero_eq_of_isMaximalMonotone hT]
    exact hT.sub_resolvent_mem hlam x

/-- Converse exact-resolvent identification: when $T$ is maximal monotone and $\sigma = 0$, any
$0$-approximate solution has $y = J_{\lambda T}(x)$ and $v = \lambda^{-1}(x - y)$. -/
theorem eq_resolvent_of_isApproxProxSol_zero [CompleteSpace H] {T : H → Set H}
    (hT : MonotoneOperator.IsMaximalMonotone T) {x : H} {lam : ℝ} {y v : H} {ε : ℝ}
    (h : IsApproxProxSol T 0 x lam y v ε) :
    y = MonotoneOperator.resolvent T lam x ∧ v = lam⁻¹ • (x - y) ∧ ε = 0 := by
  obtain ⟨hlam, rfl, heq, hv⟩ := isApproxProxSol_zero_iff.mp h
  rw [MonotoneOperator.enlargement_zero_eq_of_isMaximalMonotone hT] at hv
  have hv_eq : v = lam⁻¹ • (x - y) := by
    have h1 : lam • v = x - y := by
      have heq' : lam • v + y = x := sub_eq_zero.mp heq
      calc lam • v = lam • v + y - y := (add_sub_cancel_right _ _).symm
        _ = x - y := by rw [heq']
    rw [← h1, inv_smul_smul₀ hlam.ne']
  have hy_eq : y = MonotoneOperator.resolvent T lam x :=
    (hT.eq_resolvent_iff_mem hlam).mpr (hv_eq ▸ hv)
  exact ⟨hy_eq, hv_eq, rfl⟩

/-- Lemma 2.3 (`lm:equiv`), first equivalence: under $\sigma \in [0, 1)$, $\lambda > 0$,
$\varepsilon \ge 0$, and $v \in T^\varepsilon(y)$, $(y, v, \varepsilon)$ is a $\sigma$-approximate
solution at $(x, \lambda)$ if and only if
$\langle x - y, v \rangle - \varepsilon \ge \frac{1 - \sigma^2}{2\lambda}(\|\lambda v\|^2 +
\|x - y\|^2)$. -/
theorem lm_equiv_iff {T : H → Set H} {σ : ℝ} {x : H} {lam : ℝ} {y v : H} {ε : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1) (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hv : v ∈ MonotoneOperator.enlargement ε T y) :
    IsApproxProxSol T σ x lam y v ε ↔
      (1 - σ ^ 2) / (2 * lam) * (‖lam • v‖ ^ 2 + ‖x - y‖ ^ 2) ≤ ⟪x - y, v⟫_ℝ - ε := by
  have hexp : ‖lam • v + y - x‖ ^ 2 =
      ‖lam • v‖ ^ 2 - 2 * lam * ⟪x - y, v⟫_ℝ + ‖x - y‖ ^ 2 := by
    rw [show lam • v + y - x = lam • v - (x - y) by abel, norm_sub_sq_real,
      real_inner_smul_left, real_inner_comm v (x - y)]
    ring
  rw [isApproxProxSol_iff]
  simp only [hσ₀, hσ₁, hlam, hε, hv, true_and]
  rw [hexp, norm_sub_rev y x]
  have h2lam : 0 < 2 * lam := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h2lam]
  constructor <;> intro h <;> linarith

/-- Helper for Lemma 2.3: unconditionally on $T$, `v = 0` and `y = x` are equivalent and each
implies `ε = 0`, and `x ∈ zeroSet T` implies all three. -/
theorem lm_equiv_partial {T : H → Set H} {σ : ℝ} {x : H} {lam : ℝ} {y v : H} {ε : ℝ}
    (hsol : IsApproxProxSol T σ x lam y v ε) :
    (v = 0 ↔ y = x) ∧ (v = 0 → ε = 0) ∧ (x ∈ MonotoneOperator.zeroSet T → v = 0) := by
  obtain ⟨hσ₀, hσ₁, hlam, hε, hv, hle⟩ := hsol
  have hineq : (1 - σ ^ 2) / (2 * lam) * (‖lam • v‖ ^ 2 + ‖x - y‖ ^ 2) ≤ ⟪x - y, v⟫_ℝ - ε :=
    (lm_equiv_iff hσ₀ hσ₁ hlam hε hv).mp ⟨hσ₀, hσ₁, hlam, hε, hv, hle⟩
  have hcoef : 0 < (1 - σ ^ 2) / (2 * lam) :=
    div_pos (by nlinarith) (by linarith)
  have hv0_iff : v = 0 ↔ y = x := by
    constructor
    · rintro rfl
      simp only [smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, inner_zero_right, zero_sub] at hineq
      have hnonneg : 0 ≤ (1 - σ ^ 2) / (2 * lam) * ‖x - y‖ ^ 2 := by positivity
      have h0 : (1 - σ ^ 2) / (2 * lam) * ‖x - y‖ ^ 2 = 0 := by linarith
      have hnorm0 : ‖x - y‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hcoef.ne'
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))).symm
    · rintro rfl
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, inner_zero_left, zero_sub] at hineq
      have hnonneg : 0 ≤ (1 - σ ^ 2) / (2 * lam) * ‖lam • v‖ ^ 2 := by positivity
      have h0 : (1 - σ ^ 2) / (2 * lam) * ‖lam • v‖ ^ 2 = 0 := by linarith
      have hnorm0 : ‖lam • v‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hcoef.ne'
      have hlamv : lam • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      exact (smul_eq_zero.mp hlamv).resolve_left hlam.ne'
  have hv_imp_ε : v = 0 → ε = 0 := by
    rintro rfl
    have hyx : y = x := hv0_iff.mp rfl
    subst hyx
    simp only [smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_self, add_zero, mul_zero, inner_zero_right, zero_sub] at hineq
    linarith
  have hx_imp_v : x ∈ MonotoneOperator.zeroSet T → v = 0 := fun hx ↦ by
    have hin : -ε ≤ ⟪y - x, v - 0⟫_ℝ := hv hx
    rw [sub_zero, show y - x = -(x - y) by abel, inner_neg_left] at hin
    have hnonpos : ⟪x - y, v⟫_ℝ - ε ≤ 0 := by linarith
    have hnorm0 : ‖lam • v‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 0 := by
      have hmul : (1 - σ ^ 2) / (2 * lam) * (‖lam • v‖ ^ 2 + ‖x - y‖ ^ 2) ≤ 0 :=
        hineq.trans hnonpos
      nlinarith
    have hlamv : lam • v = 0 :=
      norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x - y‖, norm_nonneg (lam • v)])
    exact (smul_eq_zero.mp hlamv).resolve_left hlam.ne'
  exact ⟨hv0_iff, hv_imp_ε, hx_imp_v⟩

/-- Lemma 2.3 (`lm:equiv`), second part: when $T$ is maximal monotone and $(y, v, \varepsilon)$ is
a $\sigma$-approximate solution at $(x, \lambda)$, the statements $v = 0$, $x \in T^{-1}(0)$, and
$y = x$ are equivalent, and any of them implies $\varepsilon = 0$. -/
theorem lm_equiv_tfae {T : H → Set H} (hT : MonotoneOperator.IsMaximalMonotone T)
    {σ : ℝ} {x : H} {lam : ℝ} {y v : H} {ε : ℝ}
    (hsol : IsApproxProxSol T σ x lam y v ε) :
    List.TFAE [v = 0, x ∈ MonotoneOperator.zeroSet T, y = x] ∧
      ((v = 0 ∨ x ∈ MonotoneOperator.zeroSet T ∨ y = x) → ε = 0) := by
  obtain ⟨hv0_iff, hv_imp_ε, hx_imp_v⟩ := lm_equiv_partial hsol
  have hv_imp_x : v = 0 → x ∈ MonotoneOperator.zeroSet T := by
    rintro rfl
    have hyx : y = x := hv0_iff.mp rfl
    have hε0 : ε = 0 := hv_imp_ε rfl
    have hv := hsol.2.2.2.2.1
    rw [hyx, hε0, MonotoneOperator.enlargement_zero_eq_of_isMaximalMonotone hT] at hv
    exact hv
  have htfae : List.TFAE [v = 0, x ∈ MonotoneOperator.zeroSet T, y = x] := by
    refine List.tfae_of_forall (b := (v = 0)) fun p hp ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Iff.rfl
    · exact ⟨hx_imp_v, hv_imp_x⟩
    · exact hv0_iff.symm
  refine ⟨htfae, fun hdisj ↦ ?_⟩
  rcases hdisj with hv | hx | hy
  · exact hv_imp_ε hv
  · exact hv_imp_ε (hx_imp_v hx)
  · exact hv_imp_ε (hv0_iff.mpr hy)

/-- The separating half-space $H = \{z \mid \langle z - y, v \rangle \le \varepsilon\}$ used in
Lemma 2.4 (`lm:olimp`) and Algorithm 1 (`eq:wood02`). -/
def proxSeparator (y v : H) (ε : ℝ) : Set H := {z | ⟪z - y, v⟫_ℝ ≤ ε}

/-- Definitional unfolding of `proxSeparator`. -/
theorem proxSeparator_def (y v : H) (ε : ℝ) :
    proxSeparator y v ε = {z | ⟪z - y, v⟫_ℝ ≤ ε} := by
  rw [proxSeparator]

/-- Membership characterization for `proxSeparator`. -/
@[simp, grind =]
theorem mem_proxSeparator_iff {y v z : H} {ε : ℝ} :
    z ∈ proxSeparator y v ε ↔ ⟪z - y, v⟫_ℝ ≤ ε := by
  rw [proxSeparator]; exact Iff.rfl

/-- Equivalence between `proxSeparator y v ε` and `MonotoneOperator.affineSublevel`. -/
theorem proxSeparator_eq_affineSublevel (y v : H) (ε : ℝ) :
    proxSeparator y v ε = MonotoneOperator.affineSublevel v (-(⟪y, v⟫_ℝ + ε)) := by
  ext z
  simp only [mem_proxSeparator_iff, MonotoneOperator.mem_affineSublevel_iff, inner_sub_left]
  constructor <;> intro h <;> linarith

/-- Every `proxSeparator y v ε` is closed. -/
theorem isClosed_proxSeparator (y v : H) (ε : ℝ) : IsClosed (proxSeparator y v ε) := by
  rw [proxSeparator_eq_affineSublevel]
  exact MonotoneOperator.isClosed_affineSublevel v _

/-- Every `proxSeparator y v ε` is convex. -/
theorem convex_proxSeparator (y v : H) (ε : ℝ) : Convex ℝ (proxSeparator y v ε) := by
  rw [proxSeparator_eq_affineSublevel]
  exact MonotoneOperator.convex_affineSublevel v _

/-- If $v \in T^\varepsilon(y)$, then the zero set $T^{-1}(0)$ is contained in
`proxSeparator y v ε`. -/
theorem zeroSet_subset_proxSeparator {T : H → Set H} {y v : H} {ε : ℝ}
    (hv : v ∈ MonotoneOperator.enlargement ε T y) :
    MonotoneOperator.zeroSet T ⊆ proxSeparator y v ε := fun z hz ↦ by
  have hin := hv hz
  rw [mem_proxSeparator_iff]
  have hrew : ⟪z - y, v⟫_ℝ = -⟪y - z, v - 0⟫_ℝ := by
    rw [sub_zero, show z - y = -(y - z) by abel, inner_neg_left]
  rw [hrew]
  linarith

/-- Lemma 2.4 (`lm:olimp`): if $(y, v, \varepsilon)$ is a $\sigma$-approximate solution of the
proximal system at $(x, \lambda)$ and $H = \{z \mid \langle z - y, v \rangle \le \varepsilon\}$,
then $\|P_H(x) - x\| \ge \frac{1 - \sigma^2}{2} \max\{\|\lambda v\|, \|x - y\|\}$. -/
theorem lm_olimp {T : H → Set H} {σ : ℝ} {x : H} {lam : ℝ} {y v : H} {ε : ℝ}
    (hsol : IsApproxProxSol T σ x lam y v ε) :
    (1 - σ ^ 2) / 2 * max ‖lam • v‖ ‖x - y‖ ≤
      ‖Metric.nearestPointProj (proxSeparator y v ε) x - x‖ := by
  obtain ⟨hσ₀, hσ₁, hlam, hε, hv, hle⟩ := hsol
  have hineq := (lm_equiv_iff hσ₀ hσ₁ hlam hε hv).mp ⟨hσ₀, hσ₁, hlam, hε, hv, hle⟩
  by_cases hv0 : v = 0
  · obtain ⟨hv0_iff, -, -⟩ := lm_equiv_partial ⟨hσ₀, hσ₁, hlam, hε, hv, hle⟩
    have hyx : y = x := hv0_iff.mp hv0
    rw [hv0, hyx, smul_zero, sub_self, norm_zero, max_self, mul_zero]
    exact norm_nonneg _
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hnonneg : 0 ≤ ⟪x, v⟫_ℝ + -(⟪y, v⟫_ℝ + ε) := by
      have h0 : 0 ≤ (1 - σ ^ 2) / (2 * lam) * (‖lam • v‖ ^ 2 + ‖x - y‖ ^ 2) := by
        have h1 : 0 ≤ 1 - σ ^ 2 := by nlinarith
        positivity
      rw [show ⟪x, v⟫_ℝ + -(⟪y, v⟫_ℝ + ε) = ⟪x - y, v⟫_ℝ - ε by rw [inner_sub_left]; ring]
      linarith [hineq.trans' h0]
    rw [proxSeparator_eq_affineSublevel,
      MonotoneOperator.norm_nearestPointProj_affineSublevel_sub_of_nonneg hv0 hnonneg]
    have hnorm_div : (⟪x - y, v⟫_ℝ - ε) / ‖v‖ =
        (⟪x, v⟫_ℝ + -(⟪y, v⟫_ℝ + ε)) / ‖v‖ := by
      rw [inner_sub_left]; ring
    rw [← hnorm_div]
    have hstep1 : (1 - σ ^ 2) / 2 * (lam * ‖v‖ + ‖x - y‖ ^ 2 / (lam * ‖v‖)) ≤
        (⟪x - y, v⟫_ℝ - ε) / ‖v‖ := by
      have hmul : (1 - σ ^ 2) / (2 * lam) * ((lam * ‖v‖) ^ 2 + ‖x - y‖ ^ 2) ≤
          ⟪x - y, v⟫_ℝ - ε := by
        rwa [norm_smul, Real.norm_of_nonneg hlam.le] at hineq
      have hdiv := div_le_div_of_nonneg_right hmul hv_pos.le
      have heq : (1 - σ ^ 2) / (2 * lam) * ((lam * ‖v‖) ^ 2 + ‖x - y‖ ^ 2) / ‖v‖ =
          (1 - σ ^ 2) / 2 * (lam * ‖v‖ + ‖x - y‖ ^ 2 / (lam * ‖v‖)) := by
        field_simp [hlam.ne', hv_pos.ne']
      rwa [heq] at hdiv
    have hlamv_norm : ‖lam • v‖ = lam * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
    have ha_pos : 0 < lam * ‖v‖ := mul_pos hlam hv_pos
    have h1 : (1 - σ ^ 2) / 2 * ‖lam • v‖ ≤ (⟪x - y, v⟫_ℝ - ε) / ‖v‖ := by
      have hnn : 0 ≤ 1 - σ ^ 2 := by nlinarith
      have hle2 : lam * ‖v‖ ≤ lam * ‖v‖ + ‖x - y‖ ^ 2 / (lam * ‖v‖) :=
        le_add_of_nonneg_right (div_nonneg (sq_nonneg _) ha_pos.le)
      rw [hlamv_norm]
      exact (mul_le_mul_of_nonneg_left hle2 (by positivity)).trans hstep1
    have h2 : (1 - σ ^ 2) / 2 * ‖x - y‖ ≤ (⟪x - y, v⟫_ℝ - ε) / ‖v‖ := by
      have hnn : 0 ≤ 1 - σ ^ 2 := by nlinarith
      have h_amgm : ‖x - y‖ ≤ lam * ‖v‖ + ‖x - y‖ ^ 2 / (lam * ‖v‖) := by
        have hsq : 0 ≤ (lam * ‖v‖ - ‖x - y‖) ^ 2 := sq_nonneg _
        have hmul2 : ‖x - y‖ * (lam * ‖v‖) ≤ (lam * ‖v‖) ^ 2 + ‖x - y‖ ^ 2 := by nlinarith
        have h2' : ‖x - y‖ ≤ ((lam * ‖v‖) ^ 2 + ‖x - y‖ ^ 2) / (lam * ‖v‖) :=
          (le_div_iff₀ ha_pos).mpr hmul2
        have heq2 : ((lam * ‖v‖) ^ 2 + ‖x - y‖ ^ 2) / (lam * ‖v‖) =
            lam * ‖v‖ + ‖x - y‖ ^ 2 / (lam * ‖v‖) := by
          field_simp [ha_pos.ne']
        exact h2'.trans_eq heq2
      exact (mul_le_mul_of_nonneg_left h_amgm (by positivity)).trans hstep1
    rw [mul_max_of_nonneg _ _ (by nlinarith : 0 ≤ (1 - σ ^ 2) / 2)]
    exact max_le h1 h2

end ApproxProxSol

/-! ### Projection Properties (§2, Eqs. (11)–(12)) -/

section ProjectionProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Equation `(11)` (`projetion-no-expasive`): orthogonal projection onto a nonempty closed convex
set $C \subseteq \mathcal{H}$ is firmly nonexpansive:
$\|P_C(x) - P_C(y)\|^2 \le \|x - y\|^2 - \|(x - P_C(x)) - (y - P_C(y))\|^2$. -/
theorem proj_firmly_nonexpansive {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (x y : H) :
    ‖Metric.nearestPointProj C x - Metric.nearestPointProj C y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 -
        ‖(x - Metric.nearestPointProj C x) - (y - Metric.nearestPointProj C y)‖ ^ 2 := by
  have h1 : ∀ z, Metric.nearestPointProj C z =
      MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone C) 1 z := fun z ↦
    (MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hC_ne hC_closed hC_conv
      zero_lt_one z).symm
  have hfne : IsFirmlyNonexpansive
      (MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone C) 1) :=
    (MonotoneOperator.isMaximalMonotone_convexNormalCone hC_ne hC_closed
      hC_conv).isFirmlyNonexpansive_resolvent zero_lt_one
  have hineq := (isFirmlyNonexpansive_iff.mp hfne) x y
  rw [← h1 x, ← h1 y] at hineq
  linarith

/-- Equation `(12)` (`projetion-caracterization`): variational inequality characterization of
$P_C(x)$ for nonempty closed convex $C \subseteq \mathcal{H}$:
$\langle x - P_C(x), z - P_C(x) \rangle \le 0$ for all $z \in C$. -/
theorem proj_characterization {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (x : H) {z : H} (hz : z ∈ C) :
    ⟪x - Metric.nearestPointProj C x, z - Metric.nearestPointProj C x⟫_ℝ ≤ 0 := by
  have hunp : x ∈ Metric.unpSet C :=
    Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv ▸ mem_univ x
  have hmem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  exact ((Metric.mem_metricProjSet_iff_inner_le_zero hC_conv).mp hmem).2 z hz

end ProjectionProperties

/-! ### Auxiliary Results (Appendix B, Lemmas B.1–B.2) -/

section AppendixB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lemma B.1(a) (`lm:imp01`): affine combination norm identity
$\|t x + (1 - t) y\|^2 = t\|x\|^2 + (1 - t)\|y\|^2 - t(1 - t)\|x - y\|^2$. -/
theorem lm_imp01_a (x y : H) (t : ℝ) :
    ‖t • x + (1 - t) • y‖ ^ 2 = t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  rw [add_comm (t • x), norm_one_sub_smul_add_smul_sq t y x, norm_sub_rev y x]
  ring

/-- Lemma B.1(b) (`lm:imp01`): polarization identity
$2\langle x - y, x - z \rangle = \|x - y\|^2 + \|x - z\|^2 - \|y - z\|^2$. -/
theorem lm_imp01_b (x y z : H) :
    2 * ⟪x - y, x - z⟫_ℝ = ‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 - ‖y - z‖ ^ 2 := by
  have h := norm_sub_sq_real (x - y) (x - z)
  rw [show (x - y) - (x - z) = z - y by abel, norm_sub_rev z y] at h
  linarith

/-- Lemma B.1(c) (`lm:imp01`): in any real inner product space, $x_n \to x$ strongly if and only
if $x_n \rightharpoonup x$ weakly and $\|x_n\| \to \|x\|$. -/
theorem lm_imp01_c {x : ℕ → H} {x₀ : H} :
    Tendsto x atTop (𝓝 x₀) ↔
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)) ∧
        Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖x₀‖) := by
  constructor
  · intro hx
    refine ⟨((toWeakSpaceCLM ℝ H).continuous.tendsto x₀).comp hx, ?_⟩
    exact (continuous_norm.tendsto x₀).comp hx
  · rintro ⟨hw, hnorm⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : Tendsto (fun n ↦ ‖x n‖ ^ 2) atTop (𝓝 (‖x₀‖ ^ 2)) := hnorm.pow 2
    have hinner : Tendsto (fun n ↦ ⟪x n, x₀⟫_ℝ) atTop (𝓝 ⟪x₀, x₀⟫_ℝ) := by
      have h0 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (innerSL ℝ x₀)
      simp only [innerSL_apply_apply] at h0
      exact h0.congr fun n ↦ real_inner_comm (x n) x₀
    have hsq_lim : Tendsto (fun n ↦ ‖x n - x₀‖ ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ ‖x n‖ ^ 2 - 2 * ⟪x n, x₀⟫_ℝ + ‖x₀‖ ^ 2) atTop
          (𝓝 (‖x₀‖ ^ 2 - 2 * ⟪x₀, x₀⟫_ℝ + ‖x₀‖ ^ 2)) :=
        (hnorm_sq.sub (hinner.const_mul 2)).add tendsto_const_nhds
      rw [real_inner_self_eq_norm_sq, show ‖x₀‖ ^ 2 - 2 * ‖x₀‖ ^ 2 + ‖x₀‖ ^ 2 = 0 by ring] at h0
      exact h0.congr fun n ↦ (norm_sub_sq_real (x n) x₀).symm
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim

/-- Lower bound form of Lemma B.2 (`lm:min`): for $a, b \ge 0$ with $a + b > 0$ and
$s, t \ge 0$ satisfying $s + t \ge c \ge 0$, $\frac{ab}{a + b} c^2 \le a s^2 + b t^2$. -/
private lemma lm_min_le {a b c s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : c ≤ s + t) :
    a * b / (a + b) * c ^ 2 ≤ a * s ^ 2 + b * t ^ 2 := by
  have hc_sq : c ^ 2 ≤ (s + t) ^ 2 := by nlinarith
  have h1 : a * b * c ^ 2 ≤ a * b * (s + t) ^ 2 :=
    mul_le_mul_of_nonneg_left hc_sq (mul_nonneg ha hb)
  have h2 : a * b * (s + t) ^ 2 ≤ (a + b) * (a * s ^ 2 + b * t ^ 2) := by
    have hdiff : (a + b) * (a * s ^ 2 + b * t ^ 2) - a * b * (s + t) ^ 2 = (a * s - b * t) ^ 2 :=
      by ring
    linarith [sq_nonneg (a * s - b * t)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hab]
  linarith

/-- Lemma B.2 (`lm:min`): for $a, b \ge 0$ with $a + b > 0$ and $c \in \mathbb{R}_+$,
$\min \{a s^2 + b t^2 \mid s, t \ge 0,\, s + t \ge c\} = \frac{ab}{a + b} c^2$. -/
theorem lm_min {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hc : 0 ≤ c) :
    IsLeast {r : ℝ | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ c ≤ s + t ∧ r = a * s ^ 2 + b * t ^ 2}
      (a * b / (a + b) * c ^ 2) := by
  refine ⟨⟨b / (a + b) * c, a / (a + b) * c, by positivity, by positivity, ?_, ?_⟩, ?_⟩
  · have hsum : b / (a + b) * c + a / (a + b) * c = c := by field_simp [hab.ne']; ring
    linarith
  · field_simp [hab.ne']; ring
  · rintro r ⟨s, t, hs, ht, hst, rfl⟩
    exact lm_min_le ha hb hab hc hs ht hst

end AppendixB

end Papers.arxiv_2407_03485
