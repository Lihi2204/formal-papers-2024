module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.ConservationAndJump

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Converse Multi-Interface Conservation, Interaction Times, and Erratum 4

Converse deduction of the spatial integral conservation law from the piecewise PDE and
Rankine–Hugoniot jump conditions across finitely many non-intersecting interfaces, extension
across finitely many crossing and shock-interaction times, Half N-wave and N-wave mass
conservation, and refutation of the sign typo in `\label{eq:int_conv_u}`, from Appendix C.3 of
Kouskiya and Acharya, *Inviscid Burgers as a degenerate elliptic problem* (`arXiv:2401.08814v1`,
`new_appendix.tex`).

## Main declarations

* `hasDerivAt_multiInterfaceIntegral`, `hasDerivAt_of_multiInterface_pde_rh`,
  `isIntegralConservationOn_of_zero_interface_pde`:
  fixed-partition and global-interface converse conservation laws across $K + 1$ smooth strips
  away from endpoint crossings $s_j(t) \in \{l, r\}$, together with the $K = 0$ domain-wide
  corollary.
* `hasDerivAt_zero_of_isIntegralConservationOn_zero_flux`,
  `hasDerivAt_zero_of_multiInterface_zero_flux`:
  Half N-wave mass conservation under zero boundary flux.
* `integral_conservation_across_interaction_times`,
  `integral_conservation_of_multiInterface_pde_rh`,
  `mass_conserved_across_interaction_times_of_ae_zero_flux`:
  time-integrated conservation across finite crossing and shock-interaction times and N-wave mass
  conservation.
* `multiInterface_nonvacuity_witness`:
  explicit two-interface ($K = 2$) witness validating `hasDerivAt_of_multiInterface_pde_rh` and
  `integral_conservation_of_multiInterface_pde_rh` across subintervals with 0, 1, and 2
  interfaces.
* `conservIntegralPrinted`, `conservIntegralPrinted_rarefaction_counterexample`:
  refutation of the `+` sign typo in `\label{eq:int_conv_u}` on $u(x, t) = x / (t + 1)$.

## Source correspondence

- Source paper: `new_appendix.tex` (`arXiv:2401.08814v1`).
- Section `\subsection{Burgers equation and the jump condition imply...}` and
  `\label{eq:int_conv_u}`: all declarations in `ConverseConservationAndErratum`.

## Formalization notes

- **Endpoint crossings for moving interfaces** (`new_appendix.tex:239–245`): for a global family
  of $K$ non-intersecting interfaces $s_j(t)$ on $(x_l, x_r) \times (t_0, t_1)$,
  `hasDerivAt_of_multiInterface_pde_rh` restricts the partition to the $i_R - i_L$ interfaces
  strictly inside $(l, r)$ at each $t$ with $s_j(t) \notin \{l, r\}$ (since $\frac{d}{dt}
  \int_l^r u(x, t)\,dx$ can fail to exist at exact crossing instants $s_j(t) \in \{l, r\}$), and
  `integral_conservation_of_multiInterface_pde_rh` integrates across finitely many crossing and
  interaction instants $0 = t^*_0 < \cdots < t^*_{n+1} = T$.
- **Sign discrepancy in `\label{eq:int_conv_u}`** (`new_appendix.tex:260–261`,
  `arXiv:2401.08814v1`): the printed equation writes `+` in front of
  $\int_0^t (F(r, z) - F(l, z))\,dz$ instead of `-`; refuted in
  `conservIntegralPrinted_rarefaction_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

private lemma intervalIntegral_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegrable_congr_Ioo {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact ((hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun h
    measurableSet_Ioo

private lemma exists_thickening_rect {a b t : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hseg : ∀ x ∈ uIcc a b, (x, t) ∈ U) :
    ∃ ε > 0,
      Set.Icc (min a b - ε / 2) (max a b + ε / 2) ×ˢ Set.Icc (t - ε / 2) (t + ε / 2) ⊆ U := by
  obtain ⟨ε, hε, hth⟩ := (isCompact_uIcc.prod isCompact_singleton).exists_thickening_subset_open hU
    (by rintro ⟨x, τ⟩ ⟨hx, hτ⟩; simp only [mem_singleton_iff] at hτ; rw [hτ]; exact hseg x hx)
  refine ⟨ε, hε, fun ⟨x, τ⟩ ⟨hx, hτ⟩ ↦ hth <| Metric.mem_thickening_iff.mpr
    ⟨(max (min a b) (min (max a b) x), t), ⟨⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩,
      rfl⟩, ?_⟩⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hτ_le : |τ - t| ≤ ε / 2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine max_lt ?_ (by linarith)
  rcases le_total x (min a b) with h1 | h2
  · rw [min_eq_right (h1.trans min_le_max), max_eq_left h1, abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith [hx.1]
  · rcases le_total x (max a b) with h3 | h4
    · rw [min_eq_right h3, max_eq_right h2, sub_self, abs_zero]; linarith
    · rw [min_eq_left h4, max_eq_right min_le_max, abs_of_nonneg (sub_nonneg.mpr h4)]
      linarith [hx.2]

private lemma c1_props_of_contDiffAt {S : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hu : ∀ p ∈ S, ContDiffAt ℝ 1 u p) :
    ContinuousOn u S ∧ (∀ p ∈ S, HasFDerivAt u (fderiv ℝ u p) p) ∧
      (∀ p ∈ S, HasDerivAt (fun y ↦ u (y, p.2)) (partialX u p.1 p.2) p.1) ∧
      (∀ p ∈ S, HasDerivAt (fun s ↦ u (p.1, s)) (partialT u p.1 p.2) p.2) ∧
      ContinuousOn (fun p ↦ partialX u p.1 p.2) S ∧
      ContinuousOn (fun p ↦ partialT u p.1 p.2) S := by
  have hdx : ∀ q, DifferentiableAt ℝ u q →
      HasDerivAt (fun y ↦ u (y, q.2)) (fderiv ℝ u q (1, 0)) q.1 := fun q hq ↦
    hq.hasFDerivAt.comp_hasDerivAt q.1
      (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))
  have hdt : ∀ q, DifferentiableAt ℝ u q →
      HasDerivAt (fun s ↦ u (q.1, s)) (fderiv ℝ u q (0, 1)) q.2 := fun q hq ↦
    hq.hasFDerivAt.comp_hasDerivAt q.2
      (HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2))
  refine ⟨fun p hp ↦ (hu p hp).continuousAt.continuousWithinAt,
    fun p hp ↦ ((hu p hp).differentiableAt one_ne_zero).hasFDerivAt,
    fun p hp ↦ by
      have hd := hdx p ((hu p hp).differentiableAt one_ne_zero); rwa [partialX_apply, hd.deriv],
    fun p hp ↦ by
      have hd := hdt p ((hu p hp).differentiableAt one_ne_zero); rwa [partialT_apply, hd.deriv],
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · exact ((((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).congr
      (by filter_upwards [(hu p hp).eventually (by simp)] with q hq
          rw [partialX_apply, (hdx q (hq.differentiableAt one_ne_zero)).deriv])).continuousWithinAt
  · exact ((((hu p hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).congr
      (by filter_upwards [(hu p hp).eventually (by simp)] with q hq
          rw [partialT_apply, (hdt q (hq.differentiableAt one_ne_zero)).deriv])).continuousWithinAt

/-! ### Converse conservation across interfaces, interaction times, and erratum refutation -/

section ConverseConservationAndErratum

/-- **Multi-interface converse conservation law**: if $l = \gamma_0(t) < \gamma_1(t) < \cdots <
\gamma_{k+1}(t) = r$ partition $[l, r]$ into $k + 1$ strips on each of which $u$ agrees with a
$C^1$ extension $u_i$ solving $\partial_t u_i + \partial_x \tilde{F}(u_i) = 0$ and satisfying the
Rankine–Hugoniot jump condition across every internal interface $\gamma_{j+1}(t)$, then the
spatial integral $\int_l^r u(x, \tau)\,dx$ differentiates at $t$ with derivative
$-(\tilde{F}(u)(r, t) - \tilde{F}(u)(l, t))$. -/
theorem hasDerivAt_multiInterfaceIntegral {k : ℕ} {ν l r t : ℝ} {u : ℝ × ℝ → ℝ}
    {γ : Fin (k + 2) → ℝ → ℝ} {uStrip : Fin (k + 1) → ℝ × ℝ → ℝ}
    {UStrip : Fin (k + 1) → Set (ℝ × ℝ)}
    (hγ_left : γ 0 = fun _ ↦ l) (hγ_right : γ (Fin.last (k + 1)) = fun _ ↦ r)
    (hγ_mono : StrictMono (fun j ↦ γ j t))
    (hγ_deriv : ∀ j : Fin (k + 2), HasDerivAt (γ j) (deriv (γ j) t) t)
    (hU_open : ∀ i : Fin (k + 1), IsOpen (UStrip i))
    (hU_seg : ∀ i : Fin (k + 1),
      ∀ x ∈ Set.Icc (γ (Fin.castSucc i) t) (γ i.succ t), (x, t) ∈ UStrip i)
    (huStrip_c1 : ∀ i : Fin (k + 1), ∀ p ∈ UStrip i, ContDiffAt ℝ 1 (uStrip i) p)
    (hu_eq_strip : ∀ i : Fin (k + 1), ∀ᶠ τ in 𝓝 t,
      ∀ x ∈ Set.Ioo (γ (Fin.castSucc i) τ) (γ i.succ τ), u (x, τ) = uStrip i (x, τ))
    (hpde_strip : ∀ i : Fin (k + 1), ∀ x ∈ Set.Ioo (γ (Fin.castSucc i) t) (γ i.succ t),
      partialT (uStrip i) x t +
        partialX (fun q ↦ burgersGeneralFlux ν (uStrip i) q.1 q.2) x t = 0)
    (hflux_dx : ∀ i : Fin (k + 1), ∀ x ∈ Set.Icc (γ (Fin.castSucc i) t) (γ i.succ t),
      HasDerivAt (fun y ↦ burgersGeneralFlux ν (uStrip i) y t)
        (partialX (fun q ↦ burgersGeneralFlux ν (uStrip i) q.1 q.2) x t) x)
    (hflux_px_cont : ∀ i : Fin (k + 1),
      ContinuousOn (fun x ↦ partialX (fun q ↦ burgersGeneralFlux ν (uStrip i) q.1 q.2) x t)
        (Set.Icc (γ (Fin.castSucc i) t) (γ i.succ t)))
    (hrh_inner : ∀ j : Fin k,
      (burgersGeneralFlux ν (uStrip (Fin.castSucc j)) (γ j.succ.castSucc t) t -
        burgersGeneralFlux ν (uStrip j.succ) (γ j.succ.castSucc t) t) -
      (uStrip (Fin.castSucc j) (γ j.succ.castSucc t, t) -
        uStrip j.succ (γ j.succ.castSucc t, t)) * deriv (γ j.succ.castSucc) t = 0)
    (hflux_left : burgersGeneralFlux ν u l t = burgersGeneralFlux ν (uStrip 0) l t)
    (hflux_right : burgersGeneralFlux ν u r t = burgersGeneralFlux ν (uStrip (Fin.last k)) r t) :
    HasDerivAt (fun τ ↦ ∫ x in l..r, u (x, τ))
      (-(burgersGeneralFlux ν u r t - burgersGeneralFlux ν u l t)) t := by
  let dStrip : Fin (k + 1) → ℝ := fun i ↦
    -(burgersGeneralFlux ν (uStrip i) (γ i.succ t) t -
        burgersGeneralFlux ν (uStrip i) (γ (Fin.castSucc i) t) t) +
      uStrip i (γ i.succ t, t) * deriv (γ i.succ) t -
      uStrip i (γ (Fin.castSucc i) t, t) * deriv (γ (Fin.castSucc i)) t
  have hstrip_deriv : ∀ i : Fin (k + 1),
      HasDerivAt (fun τ ↦ ∫ x in γ (Fin.castSucc i) τ..γ i.succ τ, u (x, τ)) (dStrip i) t := by
    intro i
    have hab_lt : γ (Fin.castSucc i) t < γ i.succ t := hγ_mono (Fin.castSucc_lt_succ (i := i))
    have hd_mov := hasDerivAt_movingIntervalIntegral (hU_open i)
      (by rw [uIcc_of_le hab_lt.le]; exact hU_seg i) (huStrip_c1 i)
      (hγ_deriv (Fin.castSucc i)) (hγ_deriv i.succ)
    have hftc_x : (∫ x in γ (Fin.castSucc i) t..γ i.succ t, partialT (uStrip i) x t) =
        -(burgersGeneralFlux ν (uStrip i) (γ i.succ t) t -
          burgersGeneralFlux ν (uStrip i) (γ (Fin.castSucc i) t) t) := by
      have hneg_eq : (∫ x in γ (Fin.castSucc i) t..γ i.succ t, partialT (uStrip i) x t) =
          ∫ x in γ (Fin.castSucc i) t..γ i.succ t,
            -partialX (fun q ↦ burgersGeneralFlux ν (uStrip i) q.1 q.2) x t :=
        intervalIntegral_congr_Ioo hab_lt.le fun x hx ↦
          eq_neg_of_add_eq_zero_left (hpde_strip i x hx)
      rw [hneg_eq, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab_lt.le
          (fun x hx ↦ (hflux_dx i x hx).continuousAt.continuousWithinAt)
          (fun x hx ↦ hflux_dx i x (Ioo_subset_Icc_self hx))
          ((hflux_px_cont i).intervalIntegrable_of_Icc hab_lt.le)]
    have hd_eq : (∫ x in γ (Fin.castSucc i) t..γ i.succ t, partialT (uStrip i) x t) +
        uStrip i (γ i.succ t, t) * deriv (γ i.succ) t -
        uStrip i (γ (Fin.castSucc i) t, t) * deriv (γ (Fin.castSucc i)) t = dStrip i := by
      rw [hftc_x]
    rw [hd_eq] at hd_mov
    have hev_lt : ∀ᶠ τ in 𝓝 t, γ (Fin.castSucc i) τ < γ i.succ τ :=
      (((hγ_deriv (Fin.castSucc i)).continuousAt.sub (hγ_deriv i.succ).continuousAt).eventually
        (Iio_mem_nhds (sub_neg.mpr hab_lt))).mono fun τ hτ ↦ sub_neg.mp hτ
    refine hd_mov.congr_of_eventuallyEq ?_
    filter_upwards [hev_lt, hu_eq_strip i] with τ hlt hu_eq
    exact intervalIntegral_congr_Ioo hlt.le (hu_eq)
  have hsum_deriv : HasDerivAt
      (fun τ ↦ ∑ i : Fin (k + 1), ∫ x in γ (Fin.castSucc i) τ..γ i.succ τ, u (x, τ))
      (∑ i : Fin (k + 1), dStrip i) t :=
    HasDerivAt.fun_sum fun i _ ↦ hstrip_deriv i
  have hev_all : ∀ᶠ τ in 𝓝 t, ∀ i : Fin (k + 1),
      γ (Fin.castSucc i) τ < γ i.succ τ ∧
      (∀ x ∈ Set.Ioo (γ (Fin.castSucc i) τ) (γ i.succ τ), u (x, τ) = uStrip i (x, τ)) ∧
      (∀ x ∈ Set.Icc (γ (Fin.castSucc i) τ) (γ i.succ τ), (x, τ) ∈ UStrip i) := by
    rw [eventually_all]
    intro i
    have hab_lt : γ (Fin.castSucc i) t < γ i.succ t := hγ_mono (Fin.castSucc_lt_succ (i := i))
    obtain ⟨ε, hε, hRect⟩ := exists_thickening_rect (hU_open i)
      (by rw [uIcc_of_le hab_lt.le]; exact hU_seg i)
    rw [min_eq_left hab_lt.le, max_eq_right hab_lt.le] at hRect
    have hlt_ev : ∀ᶠ τ in 𝓝 t, γ (Fin.castSucc i) τ < γ i.succ τ :=
      (((hγ_deriv (Fin.castSucc i)).continuousAt.sub (hγ_deriv i.succ).continuousAt).eventually
        (Iio_mem_nhds (sub_neg.mpr hab_lt))).mono fun τ hτ ↦ sub_neg.mp hτ
    have ha_ev : ∀ᶠ τ in 𝓝 t, γ (Fin.castSucc i) t - ε / 2 ≤ γ (Fin.castSucc i) τ :=
      (hγ_deriv (Fin.castSucc i)).continuousAt.eventually (Ici_mem_nhds (by linarith))
    have hb_ev : ∀ᶠ τ in 𝓝 t, γ i.succ τ ≤ γ i.succ t + ε / 2 :=
      (hγ_deriv i.succ).continuousAt.eventually (Iic_mem_nhds (by linarith))
    have ht_ev : ∀ᶠ τ in 𝓝 t, τ ∈ Set.Icc (t - ε / 2) (t + ε / 2) :=
      Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hlt_ev, hu_eq_strip i, ha_ev, hb_ev, ht_ev] with τ hlt hu_eq haτ hbτ htτ
    exact ⟨hlt, hu_eq, fun x hx ↦ hRect ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, htτ⟩⟩
  have hev_int_sum : (fun τ ↦ ∫ x in l..r, u (x, τ)) =ᶠ[𝓝 t]
      fun τ ↦ ∑ i : Fin (k + 1), ∫ x in γ (Fin.castSucc i) τ..γ i.succ τ, u (x, τ) := by
    filter_upwards [hev_all] with τ hτ
    have hii : ∀ i : Fin (k + 1),
        IntervalIntegrable (fun x ↦ u (x, τ)) volume (γ (Fin.castSucc i) τ) (γ i.succ τ) := by
      intro i
      obtain ⟨hu_c, _, _, _, _, _⟩ := c1_props_of_contDiffAt (huStrip_c1 i)
      have hc : ContinuousOn (fun x ↦ uStrip i (x, τ))
          (Set.Icc (γ (Fin.castSucc i) τ) (γ i.succ τ)) :=
        hu_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ (hτ i).2.2 x hx
      exact intervalIntegrable_congr_Ioo (hτ i).1.le hc fun x hx ↦ ((hτ i).2.1 x hx).symm
    let idx : ∀ m : ℕ, m ≤ k + 1 → Fin (k + 2) := fun m hm ↦ ⟨m, Nat.lt_succ_of_le hm⟩
    have hii_pref : ∀ (p : ℕ) (hp : p ≤ k + 1),
        IntervalIntegrable (fun x ↦ u (x, τ)) volume
          (γ (idx 0 (Nat.zero_le _)) τ) (γ (idx p hp) τ) := by
      intro p hp
      induction p with
      | zero => simp
      | succ p ihp =>
        have hp_lt : p < k + 1 := hp
        exact (ihp (Nat.le_of_lt hp_lt)).trans (hii ⟨p, hp_lt⟩)
    have hpart : ∀ (m : ℕ) (hm : m ≤ k + 1),
        ((Finset.range m).sum fun j ↦
          if hj : j < k + 1 then
            ∫ x in γ (idx j (Nat.le_of_lt hj)) τ..γ (idx (j + 1) hj) τ, u (x, τ)
          else 0) =
          ∫ x in γ (idx 0 (Nat.zero_le _)) τ..γ (idx m hm) τ, u (x, τ) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hm' : m ≤ k + 1 := Nat.le_of_succ_le hm
        have hm_lt : m < k + 1 := hm
        rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hm_lt), ih hm']
        exact intervalIntegral.integral_add_adjacent_intervals (hii_pref m hm') (hii ⟨m, hm⟩)
    have htot := hpart (k + 1) le_rfl
    have h0_eq : γ (idx 0 (Nat.zero_le _)) τ = l := by
      change γ 0 τ = l; rw [hγ_left]
    have hlast_eq : γ (idx (k + 1) le_rfl) τ = r := by
      change γ (Fin.last (k + 1)) τ = r; rw [hγ_right]
    have hsum_eq : (∑ i : Fin (k + 1), ∫ x in γ (Fin.castSucc i) τ..γ i.succ τ, u (x, τ)) =
        (Finset.range (k + 1)).sum fun j ↦
          if hj : j < k + 1 then
            ∫ x in γ (idx j (Nat.le_of_lt hj)) τ..γ (idx (j + 1) hj) τ, u (x, τ)
          else 0 := by
      let g : ℕ → ℝ := fun j ↦
        if hj : j < k + 1 then
          ∫ x in γ (idx j (Nat.le_of_lt hj)) τ..γ (idx (j + 1) hj) τ, u (x, τ)
        else 0
      have hcongr : ∑ i : Fin (k + 1), (∫ x in γ (Fin.castSucc i) τ..γ i.succ τ, u (x, τ)) =
          ∑ i : Fin (k + 1), g i.val :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [g, idx]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]; rfl
      rw [hcongr, Fin.sum_univ_eq_sum_range g]
    rw [h0_eq, hlast_eq, ← hsum_eq] at htot
    exact htot.symm
  have hsum_val : (∑ i : Fin (k + 1), dStrip i) =
      -(burgersGeneralFlux ν u r t - burgersGeneralFlux ν u l t) := by
    have htel : ∀ (p : ℕ) (hp : p < k + 1),
        ((Finset.range (p + 1)).sum fun j ↦ if hj : j < k + 1 then dStrip ⟨j, hj⟩ else 0) =
          -(burgersGeneralFlux ν (uStrip ⟨p, hp⟩) (γ (⟨p, hp⟩ : Fin (k + 1)).succ t) t -
              burgersGeneralFlux ν (uStrip 0) l t) +
            uStrip ⟨p, hp⟩ (γ (⟨p, hp⟩ : Fin (k + 1)).succ t, t) *
              deriv (γ (⟨p, hp⟩ : Fin (k + 1)).succ) t -
            uStrip 0 (l, t) * deriv (γ 0) t := by
      intro p hp
      induction p with
      | zero =>
        rw [Finset.range_one, Finset.sum_singleton, dite_eq_left_of_eq_true (eq_true hp)]
        have h0 : (⟨0, hp⟩ : Fin (k + 1)) = 0 := rfl
        have h0t : γ 0 t = l := by rw [hγ_left]
        rw [h0]; dsimp only [dStrip]; simp only [Fin.castSucc_zero, h0t]
      | succ p ih =>
        have hp' : p < k + 1 := Nat.lt_of_succ_lt hp
        have hp_k : p < k := Nat.lt_of_succ_lt_succ hp
        rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hp), ih hp']
        have hrh_p := hrh_inner ⟨p, hp_k⟩
        change (burgersGeneralFlux ν (uStrip ⟨p, hp'⟩) (γ (⟨p, hp'⟩ : Fin (k + 1)).succ t) t -
            burgersGeneralFlux ν (uStrip ⟨p + 1, hp⟩) (γ (⟨p, hp'⟩ : Fin (k + 1)).succ t) t) -
          (uStrip ⟨p, hp'⟩ (γ (⟨p, hp'⟩ : Fin (k + 1)).succ t, t) -
            uStrip ⟨p + 1, hp⟩ (γ (⟨p, hp'⟩ : Fin (k + 1)).succ t, t)) *
            deriv (γ (⟨p, hp'⟩ : Fin (k + 1)).succ) t = 0 at hrh_p
        have hmid2 : (⟨p + 1, hp⟩ : Fin (k + 1)).castSucc = (⟨p, hp'⟩ : Fin (k + 1)).succ := rfl
        dsimp only [dStrip]
        rw [hmid2]
        linear_combination -hrh_p
    have hfull := htel k (Nat.lt_succ_self k)
    have hsum_d : (∑ i : Fin (k + 1), dStrip i) =
        (Finset.range (k + 1)).sum fun j ↦ if hj : j < k + 1 then dStrip ⟨j, hj⟩ else 0 := by
      let g : ℕ → ℝ := fun j ↦ if hj : j < k + 1 then dStrip ⟨j, hj⟩ else 0
      have hcongr : (∑ i : Fin (k + 1), dStrip i) = ∑ i : Fin (k + 1), g i.val :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
      rw [hcongr, Fin.sum_univ_eq_sum_range g]
    have hlast_k : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
    have hlast_k1 : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    have hd0 : deriv (γ 0) t = 0 := by rw [hγ_left]; simp
    have hdlast : deriv (γ (Fin.last (k + 1))) t = 0 := by rw [hγ_right]; simp
    have hrlast : γ (Fin.last (k + 1)) t = r := by rw [hγ_right]
    rw [← hsum_d, hlast_k, hlast_k1, hd0, hdlast, hrlast, ← hflux_left, ← hflux_right] at hfull
    linarith
  rw [hsum_val] at hsum_deriv
  exact hsum_deriv.congr_of_eventuallyEq hev_int_sum

private lemma mem_filter_lt_iff_val_lt_card {K : ℕ} {f : Fin K → ℝ}
    (hf : StrictMono f) (x : ℝ) (j : Fin K) :
    f j < x ↔ j.val < (Finset.univ.filter fun m : Fin K ↦ f m < x).card := by
  set S : Finset (Fin K) := Finset.univ.filter fun m : Fin K ↦ f m < x
  have hmem : ∀ m : Fin K, m ∈ S ↔ f m < x := by
    intro m; simp [S]
  constructor
  · intro hlt
    let img : Finset (Fin K) :=
      Finset.image
        (fun m : Fin (j.val + 1) ↦ (⟨m.val, Nat.lt_of_lt_of_le m.isLt j.isLt⟩ : Fin K))
        Finset.univ
    have hsub : img ⊆ S := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨m, _, rfl⟩
      rw [hmem]
      exact (hf.monotone (by rw [Fin.le_def]; simp; have := m.isLt; omega)).trans_lt hlt
    have hinj : Function.Injective
        (fun m : Fin (j.val + 1) ↦ (⟨m.val, Nat.lt_of_lt_of_le m.isLt j.isLt⟩ : Fin K)) := by
      intro a b hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hcard : img.card = j.val + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    omega
  · intro hj
    by_contra hnot
    have hge : x ≤ f j := not_lt.mp hnot
    let img : Finset (Fin K) :=
      Finset.image (fun m : Fin j.val ↦ (⟨m.val, Nat.lt_trans m.isLt j.isLt⟩ : Fin K))
        Finset.univ
    have hsub : S ⊆ img := by
      intro a ha
      rw [hmem] at ha
      have hal : a.val < j.val := by
        by_contra hna
        have hja : j ≤ a := by rw [Fin.le_def]; omega
        exact lt_irrefl x ((hge.trans (hf.monotone hja)).trans_lt ha)
      exact Finset.mem_image.mpr ⟨⟨a.val, hal⟩, Finset.mem_univ _, by ext; rfl⟩
    have hinj : Function.Injective
        (fun m : Fin j.val ↦ (⟨m.val, Nat.lt_trans m.isLt j.isLt⟩ : Fin K)) := by
      intro a b hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hcard : img.card = j.val := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    omega

private lemma gamma_castSucc_zero {K : ℕ} {xl xr : ℝ} {s : Fin K → ℝ → ℝ}
    {i : Fin (K + 1)} (hi : i.val = 0) :
    (Fin.cases (fun _ ↦ xl) (Fin.lastCases (fun _ ↦ xr) s) :
      Fin (K + 2) → ℝ → ℝ) (Fin.castSucc i) = fun _ ↦ xl := by
  have hi0 : i = 0 := Fin.ext hi
  rw [hi0, Fin.castSucc_zero]
  dsimp only
  exact Fin.cases_zero

private lemma gamma_castSucc_succ {K : ℕ} {xl xr : ℝ} {s : Fin K → ℝ → ℝ}
    {i : Fin (K + 1)} {m : ℕ} (hm : m < K) (hi : i.val = m + 1) :
    (Fin.cases (fun _ ↦ xl) (Fin.lastCases (fun _ ↦ xr) s) :
      Fin (K + 2) → ℝ → ℝ) (Fin.castSucc i) = s ⟨m, hm⟩ := by
  have hi_eq : i = (⟨m, hm⟩ : Fin K).succ := Fin.ext (by simp [hi])
  rw [hi_eq, ← Fin.succ_castSucc]
  dsimp only
  rw [Fin.cases_succ, Fin.lastCases_castSucc]

private lemma gamma_succ_last {K : ℕ} {xl xr : ℝ} {s : Fin K → ℝ → ℝ}
    {i : Fin (K + 1)} (hi : i.val = K) :
    (Fin.cases (fun _ ↦ xl) (Fin.lastCases (fun _ ↦ xr) s) :
      Fin (K + 2) → ℝ → ℝ) i.succ = fun _ ↦ xr := by
  have hi_eq : i = Fin.last K := Fin.ext hi
  rw [hi_eq, Fin.succ_last, ← Fin.succ_last K]
  dsimp only
  rw [Fin.cases_succ, Fin.lastCases_last]

private lemma gamma_succ_lt {K : ℕ} {xl xr : ℝ} {s : Fin K → ℝ → ℝ}
    {i : Fin (K + 1)} (hi : i.val < K) :
    (Fin.cases (fun _ ↦ xl) (Fin.lastCases (fun _ ↦ xr) s) :
      Fin (K + 2) → ℝ → ℝ) i.succ = s ⟨i.val, hi⟩ := by
  have hi_eq : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
  conv_lhs => rw [hi_eq]
  dsimp only
  rw [Fin.cases_succ, Fin.lastCases_castSucc]

/-- **Multi-interface converse conservation law on dynamic spatial subintervals**: given a global
family of $K$ non-intersecting $C^1$ interfaces $x_l < s_0(t) < \cdots < s_{K-1}(t) < x_r$ on
$(t_0, t_1)$ separating $K + 1$ strips on each of which $u$ agrees with a $C^1$ extension $u_i$
solving $\partial_t u_i + \partial_x \tilde{F}(u_i) = 0$ and the Rankine–Hugoniot jump condition
across each $s_j$, then for every subinterval $(l, r) \subset (x_l, x_r)$ and every $t \in
(t_0, t_1)$ with $s_j(t) \notin \{l, r\}$ for all $j$, $\frac{d}{dt}\int_l^r u(x, t)\,dx =
-(\tilde{F}(u)(r, t) - \tilde{F}(u)(l, t))$. -/
theorem hasDerivAt_of_multiInterface_pde_rh {K : ℕ} {ν xl xr t0 t1 : ℝ}
    {u : ℝ × ℝ → ℝ} {s : Fin K → ℝ → ℝ} {uStrip : Fin (K + 1) → ℝ × ℝ → ℝ}
    {UStrip : Fin (K + 1) → Set (ℝ × ℝ)} :
    let Γ : Fin (K + 2) → ℝ → ℝ :=
      Fin.cases (fun _ ↦ xl) (Fin.lastCases (fun _ ↦ xr) s)
    (hs_in : ∀ t ∈ Set.Ioo t0 t1, ∀ j : Fin K, s j t ∈ Set.Ioo xl xr) →
    (hs_mono : ∀ t ∈ Set.Ioo t0 t1, StrictMono (fun j : Fin K ↦ s j t)) →
    (hs_deriv : ∀ t ∈ Set.Ioo t0 t1, ∀ j : Fin K, HasDerivAt (s j) (deriv (s j) t) t) →
    (hU_open : ∀ i : Fin (K + 1), IsOpen (UStrip i)) →
    (hU_seg : ∀ t ∈ Set.Ioo t0 t1, ∀ i : Fin (K + 1),
      ∀ x ∈ Set.Icc (Γ (Fin.castSucc i) t) (Γ i.succ t) ∩ Set.Ioo xl xr,
        (x, t) ∈ UStrip i) →
    (huStrip_c1 : ∀ i : Fin (K + 1), ∀ p ∈ UStrip i, ContDiffAt ℝ 1 (uStrip i) p) →
    (hu_eq_strip : ∀ t ∈ Set.Ioo t0 t1, ∀ i : Fin (K + 1),
      ∀ x ∈ Set.Ioo (Γ (Fin.castSucc i) t) (Γ i.succ t), u (x, t) = uStrip i (x, t)) →
    (hpde_strip : ∀ t ∈ Set.Ioo t0 t1, ∀ i : Fin (K + 1),
      ∀ x ∈ Set.Ioo (Γ (Fin.castSucc i) t) (Γ i.succ t),
        partialT (uStrip i) x t +
          partialX (fun q ↦ burgersGeneralFlux ν (uStrip i) q.1 q.2) x t = 0) →
    (hflux_dx : ∀ t ∈ Set.Ioo t0 t1, ∀ i : Fin (K + 1),
      ∀ x ∈ Set.Icc (Γ (Fin.castSucc i) t) (Γ i.succ t) ∩ Set.Ioo xl xr,
        HasDerivAt (fun y ↦ burgersGeneralFlux ν (uStrip i) y t)
          (partialX (fun q ↦ burgersGeneralFlux ν (uStrip i) q.1 q.2) x t) x) →
    (hflux_px_cont : ∀ t ∈ Set.Ioo t0 t1, ∀ i : Fin (K + 1),
      ContinuousOn
        (fun x ↦ partialX (fun q ↦ burgersGeneralFlux ν (uStrip i) q.1 q.2) x t)
        (Set.Icc (Γ (Fin.castSucc i) t) (Γ i.succ t) ∩ Set.Ioo xl xr)) →
    (hrh_inner : ∀ t ∈ Set.Ioo t0 t1, ∀ j : Fin K,
      (burgersGeneralFlux ν (uStrip (Fin.castSucc j)) (s j t) t -
        burgersGeneralFlux ν (uStrip j.succ) (s j t) t) -
      (uStrip (Fin.castSucc j) (s j t, t) -
        uStrip j.succ (s j t, t)) * deriv (s j) t = 0) →
    ∀ l r, xl < l → l < r → r < xr → ∀ t ∈ Set.Ioo t0 t1,
      (∀ j : Fin K, s j t ≠ l ∧ s j t ≠ r) →
      HasDerivAt (fun τ ↦ ∫ x in l..r, u (x, τ))
        (-(burgersGeneralFlux ν u r t - burgersGeneralFlux ν u l t)) t := by
  intro Γ hs_in hs_mono hs_deriv hU_open hU_seg huStrip_c1 hu_eq_strip hpde_strip hflux_dx
    hflux_px_cont hrh_inner l r hxl hlr hrx t ht hs_avoid
  let iL : ℕ := (Finset.univ.filter fun j : Fin K ↦ s j t < l).card
  let iR : ℕ := (Finset.univ.filter fun j : Fin K ↦ s j t < r).card
  have hiL_le_iR : iL ≤ iR := by
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans hlr
  have hiR_le_K : iR ≤ K :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hs_lt_l : ∀ j : Fin K, j.val < iL → s j t < l :=
    fun j hj ↦ (mem_filter_lt_iff_val_lt_card (hs_mono t ht) l j).mpr hj
  have hl_lt_s : ∀ j : Fin K, iL ≤ j.val → l < s j t := by
    intro j hj
    have hnot : ¬ s j t < l :=
      fun hlt ↦ Nat.not_lt_of_le hj ((mem_filter_lt_iff_val_lt_card (hs_mono t ht) l j).mp hlt)
    exact lt_of_le_of_ne (not_lt.mp hnot) (hs_avoid j).1.symm
  have hs_lt_r : ∀ j : Fin K, j.val < iR → s j t < r :=
    fun j hj ↦ (mem_filter_lt_iff_val_lt_card (hs_mono t ht) r j).mpr hj
  have hr_lt_s : ∀ j : Fin K, iR ≤ j.val → r < s j t := by
    intro j hj
    have hnot : ¬ s j t < r :=
      fun hlt ↦ Nat.not_lt_of_le hj ((mem_filter_lt_iff_val_lt_card (hs_mono t ht) r j).mp hlt)
    exact lt_of_le_of_ne (not_lt.mp hnot) (hs_avoid j).2.symm
  let k' : ℕ := iR - iL
  have hiL_k' : iL + k' = iR := Nat.add_sub_of_le hiL_le_iR
  let s' : Fin k' → ℝ → ℝ := fun m ↦ s ⟨iL + m.val, by omega⟩
  let γ : Fin (k' + 2) → ℝ → ℝ :=
    Fin.cases (fun _ ↦ l) (Fin.lastCases (fun _ ↦ r) s')
  let uStrip' : Fin (k' + 1) → ℝ × ℝ → ℝ := fun p ↦ uStrip ⟨iL + p.val, by omega⟩
  let UStrip' : Fin (k' + 1) → Set (ℝ × ℝ) := fun p ↦ UStrip ⟨iL + p.val, by omega⟩
  have hγ_left : γ 0 = fun _ ↦ l := Fin.cases_zero
  have hγ_right : γ (Fin.last (k' + 1)) = fun _ ↦ r := by
    rw [← Fin.succ_last k']
    dsimp only [γ]
    rw [Fin.cases_succ, Fin.lastCases_last]
  have hγ_mono : StrictMono (fun j ↦ γ j t) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro p
    have hp_lt : p.val < k' + 1 := p.isLt
    rcases Nat.eq_zero_or_pos p.val with hp0 | hp_pos
    · have h0 : γ (Fin.castSucc p) = fun _ ↦ l :=
        gamma_castSucc_zero (K := k') (xl := l) (xr := r) (s := s') (i := p) hp0
      rw [h0]
      rcases Nat.eq_zero_or_pos k' with hk0 | hk_pos
      · have h1 : γ p.succ = fun _ ↦ r :=
          gamma_succ_last (K := k') (xl := l) (xr := r) (s := s') (i := p) (by omega)
        rw [h1]; exact hlr
      · have h1 : γ p.succ = s' ⟨p.val, by omega⟩ :=
          gamma_succ_lt (K := k') (xl := l) (xr := r) (s := s') (i := p) (by omega)
        rw [h1]; exact hl_lt_s ⟨iL + p.val, by omega⟩ (by simp)
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp_pos)
      have hm : γ (Fin.castSucc p) = s' ⟨m, by omega⟩ :=
        gamma_castSucc_succ (K := k') (xl := l) (xr := r) (s := s') (i := p)
          (m := m) (by omega) hm_eq
      rw [hm]
      rcases Nat.lt_or_ge p.val k' with hpk | hpk
      · have h1 : γ p.succ = s' ⟨p.val, hpk⟩ :=
          gamma_succ_lt (K := k') (xl := l) (xr := r) (s := s') (i := p) hpk
        rw [h1]; exact hs_mono t ht (by rw [Fin.lt_def]; simp; omega)
      · have h1 : γ p.succ = fun _ ↦ r :=
          gamma_succ_last (K := k') (xl := l) (xr := r) (s := s') (i := p) (by omega)
        rw [h1]; exact hs_lt_r ⟨iL + m, by omega⟩ (by change iL + m < iR; omega)
  have hγ_deriv : ∀ j : Fin (k' + 2), HasDerivAt (γ j) (deriv (γ j) t) t := by
    intro j
    refine Fin.cases ?_ (Fin.lastCases ?_ fun m ↦ ?_) j
    · have h0 : γ 0 = fun _ ↦ l := Fin.cases_zero
      rw [h0]; simpa using hasDerivAt_const t l
    · have h1 : γ (Fin.last k').succ = fun _ ↦ r := by
        dsimp only [γ]; rw [Fin.cases_succ, Fin.lastCases_last]
      rw [h1]; simpa using hasDerivAt_const t r
    · have hm_lt : m.val < k' := m.isLt
      have hm : γ m.castSucc.succ = s' m := by
        dsimp only [γ]; rw [Fin.cases_succ, Fin.lastCases_castSucc]
      rw [hm]; exact hs_deriv t ht ⟨iL + m.val, by omega⟩
  have h_left_ev : ∀ p : Fin (k' + 1),
      ∀ᶠ τ in 𝓝 t, Γ (Fin.castSucc ⟨iL + p.val, by omega⟩) τ ≤ γ (Fin.castSucc p) τ := by
    intro p
    rcases Nat.eq_zero_or_pos p.val with hp0 | hp_pos
    · have hγ0 : γ (Fin.castSucc p) = fun _ ↦ l :=
        gamma_castSucc_zero (K := k') (xl := l) (xr := r) (s := s') (i := p) hp0
      rw [hγ0]
      rcases Nat.eq_zero_or_pos iL with hiL0 | hiL_pos
      · have hΓ0 : Γ (Fin.castSucc ⟨iL + p.val, by omega⟩) = fun _ ↦ xl :=
          gamma_castSucc_zero (K := K) (xl := xl) (xr := xr) (s := s)
            (i := ⟨iL + p.val, by omega⟩) (by simp [hp0, hiL0])
        exact Eventually.of_forall fun τ ↦ by rw [hΓ0]; exact hxl.le
      · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hiL_pos)
        have hΓm : Γ (Fin.castSucc ⟨iL + p.val, by omega⟩) = s ⟨m, by omega⟩ :=
          gamma_castSucc_succ (K := K) (xl := xl) (xr := xr) (s := s)
            (i := ⟨iL + p.val, by omega⟩) (m := m) (by omega) (by simp; omega)
        have hlt : s ⟨m, by omega⟩ t < l := hs_lt_l ⟨m, by omega⟩ (by simp; omega)
        exact (((hs_deriv t ht ⟨m, by omega⟩).continuousAt.eventually
          (Iio_mem_nhds hlt)).mono fun τ hτ ↦ by rw [hΓm]; exact hτ.le)
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp_pos)
      have hγm : γ (Fin.castSucc p) = s' ⟨m, by omega⟩ :=
        gamma_castSucc_succ (K := k') (xl := l) (xr := r) (s := s') (i := p)
          (m := m) (by omega) hm_eq
      have hΓm : Γ (Fin.castSucc ⟨iL + p.val, by omega⟩) = s ⟨iL + m, by omega⟩ :=
        gamma_castSucc_succ (K := K) (xl := xl) (xr := xr) (s := s)
          (i := ⟨iL + p.val, by omega⟩) (m := iL + m) (by omega) (by simp; omega)
      exact Eventually.of_forall fun τ ↦ by rw [hγm, hΓm]
  have h_right_ev : ∀ p : Fin (k' + 1),
      ∀ᶠ τ in 𝓝 t, γ p.succ τ ≤ Γ (⟨iL + p.val, by omega⟩ : Fin (K + 1)).succ τ := by
    intro p
    rcases Nat.lt_or_ge p.val k' with hpk | hpk
    · have hγp : γ p.succ = s' ⟨p.val, hpk⟩ :=
        gamma_succ_lt (K := k') (xl := l) (xr := r) (s := s') (i := p) hpk
      have hΓp : Γ (⟨iL + p.val, by omega⟩ : Fin (K + 1)).succ = s ⟨iL + p.val, by omega⟩ :=
        gamma_succ_lt (K := K) (xl := xl) (xr := xr) (s := s)
          (i := ⟨iL + p.val, by omega⟩) (by simp; omega)
      exact Eventually.of_forall fun τ ↦ by rw [hγp, hΓp]
    · have hp_eq : p.val = k' := by omega
      have hγr : γ p.succ = fun _ ↦ r :=
        gamma_succ_last (K := k') (xl := l) (xr := r) (s := s') (i := p) hp_eq
      rw [hγr]
      rcases Nat.lt_or_ge iR K with hiRK | hiRK
      · have hΓR : Γ (⟨iL + p.val, by omega⟩ : Fin (K + 1)).succ = s ⟨iR, hiRK⟩ := by
          have h := gamma_succ_lt (K := K) (xl := xl) (xr := xr) (s := s)
            (i := ⟨iL + p.val, by omega⟩) (by simp; omega)
          simpa only [show (⟨(⟨iL + p.val, by omega⟩ : Fin (K + 1)).val, by simp; omega⟩ :
            Fin K) = ⟨iR, hiRK⟩ from Fin.ext (by simp; omega)] using h
        have hlt : r < s ⟨iR, hiRK⟩ t := hr_lt_s ⟨iR, hiRK⟩ le_rfl
        exact (((hs_deriv t ht ⟨iR, hiRK⟩).continuousAt.eventually
          (Ioi_mem_nhds hlt)).mono fun τ hτ ↦ by rw [hΓR]; exact hτ.le)
      · have hΓK : Γ (⟨iL + p.val, by omega⟩ : Fin (K + 1)).succ = fun _ ↦ xr :=
          gamma_succ_last (K := K) (xl := xl) (xr := xr) (s := s)
            (i := ⟨iL + p.val, by omega⟩) (by simp; omega)
        exact Eventually.of_forall fun τ ↦ by rw [hΓK]; exact hrx.le
  have hsub_Icc : ∀ p : Fin (k' + 1),
      Set.Icc (γ (Fin.castSucc p) t) (γ p.succ t) ⊆
        Set.Icc (Γ (Fin.castSucc ⟨iL + p.val, by omega⟩) t)
          (Γ (⟨iL + p.val, by omega⟩ : Fin (K + 1)).succ t) ∩ Set.Ioo xl xr := by
    intro p x hx
    have hL : Γ (Fin.castSucc ⟨iL + p.val, by omega⟩) t ≤ γ (Fin.castSucc p) t :=
      (h_left_ev p).self_of_nhds
    have hR : γ p.succ t ≤ Γ (⟨iL + p.val, by omega⟩ : Fin (K + 1)).succ t :=
      (h_right_ev p).self_of_nhds
    have hl_le : l ≤ γ (Fin.castSucc p) t := by
      have h0 := hγ_mono.monotone (Fin.zero_le (Fin.castSucc p))
      rwa [show γ 0 t = l from congrFun hγ_left t] at h0
    have hr_ge : γ p.succ t ≤ r := by
      have h1 := hγ_mono.monotone (Fin.le_last p.succ)
      rwa [show γ (Fin.last (k' + 1)) t = r from congrFun hγ_right t] at h1
    exact ⟨⟨hL.trans hx.1, hx.2.trans hR⟩,
      ⟨hxl.trans_le (hl_le.trans hx.1), (hx.2.trans hr_ge).trans_lt hrx⟩⟩
  have hflux_in : ∀ (x₀ : ℝ) (idx : Fin (K + 1)),
      x₀ ∈ Set.Ioo (Γ (Fin.castSucc idx) t) (Γ idx.succ t) →
      burgersGeneralFlux ν u x₀ t = burgersGeneralFlux ν (uStrip idx) x₀ t := by
    intro x₀ idx hx₀
    have hev : (fun y ↦ u (y, t)) =ᶠ[𝓝 x₀] (fun y ↦ uStrip idx (y, t)) := by
      filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with y hy
      exact hu_eq_strip t ht idx y hy
    have hu0 : u (x₀, t) = uStrip idx (x₀, t) := hu_eq_strip t ht idx x₀ hx₀
    have hdx0 : partialX u x₀ t = partialX (uStrip idx) x₀ t := by
      simp only [partialX_apply]
      exact hev.deriv_eq
    simp only [burgersGeneralFlux_apply, hu0, hdx0]
  have h_in_strip : ∀ (x₀ : ℝ) (_ : xl < x₀) (_ : x₀ < xr)
      (_ : ∀ j : Fin K, s j t ≠ x₀)
      (hidx_le : (Finset.univ.filter fun j : Fin K ↦ s j t < x₀).card ≤ K),
      let idx : ℕ := (Finset.univ.filter fun j : Fin K ↦ s j t < x₀).card
      x₀ ∈ Set.Ioo (Γ (Fin.castSucc ⟨idx, Nat.lt_succ_of_le hidx_le⟩) t)
        (Γ (⟨idx, Nat.lt_succ_of_le hidx_le⟩ : Fin (K + 1)).succ t) := by
    intro x₀ hx₀l hx₀r hx₀_avoid hidx_le idx
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos idx with h0 | hpos
      · have hΓs : Γ (Fin.castSucc ⟨idx, Nat.lt_succ_of_le hidx_le⟩) = fun _ ↦ xl :=
          gamma_castSucc_zero (K := K) (xl := xl) (xr := xr) (s := s)
            (i := ⟨idx, Nat.lt_succ_of_le hidx_le⟩) h0
        rw [hΓs]; exact hx₀l
      · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        have hΓs : Γ (Fin.castSucc ⟨idx, Nat.lt_succ_of_le hidx_le⟩) = s ⟨m, by omega⟩ :=
          gamma_castSucc_succ (K := K) (xl := xl) (xr := xr) (s := s)
            (i := ⟨idx, Nat.lt_succ_of_le hidx_le⟩) (m := m) (by omega) hm_eq
        rw [hΓs]
        exact (mem_filter_lt_iff_val_lt_card (hs_mono t ht) x₀ ⟨m, by omega⟩).mpr
          (by change m < idx; omega)
    · rcases Nat.lt_or_ge idx K with hlt | hge
      · have hΓs : Γ (⟨idx, Nat.lt_succ_of_le hidx_le⟩ : Fin (K + 1)).succ = s ⟨idx, hlt⟩ :=
          gamma_succ_lt (K := K) (xl := xl) (xr := xr) (s := s)
            (i := ⟨idx, Nat.lt_succ_of_le hidx_le⟩) hlt
        rw [hΓs]
        have hnot : ¬ s ⟨idx, hlt⟩ t < x₀ := fun h ↦
          Nat.lt_irrefl idx
            ((mem_filter_lt_iff_val_lt_card (hs_mono t ht) x₀ ⟨idx, hlt⟩).mp h)
        exact lt_of_le_of_ne (not_lt.mp hnot) (hx₀_avoid ⟨idx, hlt⟩).symm
      · have hΓs : Γ (⟨idx, Nat.lt_succ_of_le hidx_le⟩ : Fin (K + 1)).succ = fun _ ↦ xr :=
          gamma_succ_last (K := K) (xl := xl) (xr := xr) (s := s)
            (i := ⟨idx, Nat.lt_succ_of_le hidx_le⟩) (by simp; omega)
        rw [hΓs]
        exact hx₀r
  have hflux_left : burgersGeneralFlux ν u l t = burgersGeneralFlux ν (uStrip' 0) l t := by
    have hl_mem := h_in_strip l hxl (hlr.trans hrx) (fun j ↦ (hs_avoid j).1)
      (hiL_le_iR.trans hiR_le_K)
    simpa [uStrip'] using hflux_in l ⟨iL, by omega⟩ hl_mem
  have hflux_right :
      burgersGeneralFlux ν u r t = burgersGeneralFlux ν (uStrip' (Fin.last k')) r t := by
    have hr_mem := h_in_strip r (hxl.trans hlr) hrx (fun j ↦ (hs_avoid j).2) hiR_le_K
    have hidx : (⟨iL + (Fin.last k').val, by omega⟩ : Fin (K + 1)) = ⟨iR, by omega⟩ :=
      Fin.ext (by simp [Fin.last, hiL_k'])
    have hstrip_eq : uStrip' (Fin.last k') = uStrip ⟨iR, by omega⟩ := by
      dsimp only [uStrip']; rw [hidx]
    rw [hstrip_eq]
    exact hflux_in r ⟨iR, by omega⟩ hr_mem
  refine hasDerivAt_multiInterfaceIntegral hγ_left hγ_right hγ_mono hγ_deriv
    (fun p ↦ hU_open ⟨iL + p.val, by omega⟩)
    (fun p x hx ↦ hU_seg t ht ⟨iL + p.val, by omega⟩ x (hsub_Icc p hx))
    (fun p ↦ huStrip_c1 ⟨iL + p.val, by omega⟩)
    (fun p ↦ ?_)
    (fun p x hx ↦ hpde_strip t ht ⟨iL + p.val, by omega⟩ x
      ⟨(h_left_ev p).self_of_nhds.trans_lt hx.1, hx.2.trans_le (h_right_ev p).self_of_nhds⟩)
    (fun p x hx ↦ hflux_dx t ht ⟨iL + p.val, by omega⟩ x (hsub_Icc p hx))
    (fun p ↦ (hflux_px_cont t ht ⟨iL + p.val, by omega⟩).mono (hsub_Icc p))
    (fun m ↦ ?_)
    hflux_left hflux_right
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2, h_left_ev p, h_right_ev p] with τ hτ hL hR x hx
    exact hu_eq_strip τ hτ ⟨iL + p.val, by omega⟩ x ⟨hL.trans_lt hx.1, hx.2.trans_le hR⟩
  · have hγm : γ m.succ.castSucc = s' m := by
      dsimp only [γ]; rw [← Fin.succ_castSucc, Fin.cases_succ, Fin.lastCases_castSucc]
    have hcast : (⟨iL + (Fin.castSucc m).val, by omega⟩ : Fin (K + 1)) =
        Fin.castSucc ⟨iL + m.val, by omega⟩ := Fin.ext rfl
    have hsucc : (⟨iL + m.succ.val, by omega⟩ : Fin (K + 1)) =
        (⟨iL + m.val, by omega⟩ : Fin K).succ := Fin.ext rfl
    simpa only [hγm, s', uStrip', hcast, hsucc] using hrh_inner t ht ⟨iL + m.val, by omega⟩

/-- **Zero-interface domain-wide converse conservation law**: $K = 0$ specialization of
`hasDerivAt_of_multiInterface_pde_rh` on a smooth open neighborhood $U \supseteq (x_l, x_r) \times
(t_0, t_1)$, yielding `IsIntegralConservationOn ν xl xr t0 t1 u`. -/
theorem isIntegralConservationOn_of_zero_interface_pde {ν xl xr t0 t1 : ℝ}
    {u : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_sub : Set.Ioo xl xr ×ˢ Set.Ioo t0 t1 ⊆ U)
    (hu_c1 : ∀ p ∈ U, ContDiffAt ℝ 1 u p)
    (hpde : ∀ x ∈ Set.Ioo xl xr, ∀ t ∈ Set.Ioo t0 t1,
      partialT u x t + partialX (fun q ↦ burgersGeneralFlux ν u q.1 q.2) x t = 0)
    (hflux_dx : ∀ x ∈ Set.Ioo xl xr, ∀ t ∈ Set.Ioo t0 t1,
      HasDerivAt (fun y ↦ burgersGeneralFlux ν u y t)
        (partialX (fun q ↦ burgersGeneralFlux ν u q.1 q.2) x t) x)
    (hflux_px_cont : ∀ t ∈ Set.Ioo t0 t1,
      ContinuousOn (fun x ↦ partialX (fun q ↦ burgersGeneralFlux ν u q.1 q.2) x t)
        (Set.Ioo xl xr)) :
    IsIntegralConservationOn ν xl xr t0 t1 u := by
  rw [isIntegralConservationOn_iff]
  intro l r hxl hlr hrx t ht
  refine hasDerivAt_of_multiInterface_pde_rh (K := 0) (s := Fin.elim0)
    (uStrip := fun _ ↦ u) (UStrip := fun _ ↦ U)
    (fun _ _ j ↦ j.elim0) (fun _ _ j ↦ j.elim0) (fun _ _ j ↦ j.elim0)
    (fun _ ↦ hU_open) (fun τ hτ _ x hx ↦ hU_sub ⟨hx.2, hτ⟩)
    (fun _ ↦ hu_c1) (fun _ _ _ _ _ ↦ rfl)
    (fun τ hτ i x hx ↦ ?_)
    (fun τ hτ _ x hx ↦ hflux_dx x hx.2 τ hτ)
    (fun τ hτ _ ↦ (hflux_px_cont τ hτ).mono Set.inter_subset_right)
    (fun _ _ j ↦ j.elim0) l r hxl hlr hrx t ht (fun j ↦ j.elim0)
  have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
  subst hi0
  have h1 : (Fin.cases (fun _ ↦ xl) (Fin.lastCases (fun _ ↦ xr) Fin.elim0) :
      Fin 2 → ℝ → ℝ) (0 : Fin 1).succ = fun _ ↦ xr :=
    gamma_succ_last (K := 0) (xl := xl) (xr := xr) (s := Fin.elim0) (i := 0) rfl
  rw [show (0 : Fin 1).castSucc = 0 from rfl, h1] at hx
  exact hpde x hx τ hτ

/-- **Half N-wave mass conservation**: when a solution satisfies the integral conservation law on
$(x_l, x_r) \times (t_0, t_1)$ and the flux vanishes at both endpoints $l$ and $r$ at time $t$,
$\frac{d}{dt}\int_l^r u(x, t)\,dx = 0$. -/
theorem hasDerivAt_zero_of_isIntegralConservationOn_zero_flux {ν xl xr t0 t1 l r t : ℝ}
    {u : ℝ × ℝ → ℝ} (hcons : IsIntegralConservationOn ν xl xr t0 t1 u)
    (hxl : xl < l) (hlr : l < r) (hrx : r < xr) (ht : t ∈ Set.Ioo t0 t1)
    (hFl : burgersGeneralFlux ν u l t = 0) (hFr : burgersGeneralFlux ν u r t = 0) :
    HasDerivAt (fun τ ↦ ∫ x in l..r, u (x, τ)) 0 t := by
  have hd := isIntegralConservationOn_iff.mp hcons l r hxl hlr hrx t ht
  rwa [hFl, hFr, sub_zero, neg_zero] at hd

/-- **Multi-interface Half N-wave mass conservation**: under the global piecewise PDE and
Rankine–Hugoniot hypotheses of `hasDerivAt_of_multiInterface_pde_rh`, if $(l, r) \subset (x_l, x_r)$
avoids every interface $s_j(t)$ at time $t \in (t_0, t_1)$ and the boundary fluxes vanish at $l$ and
$r$, then $\frac{d}{dt}\int_l^r u(x, t)\,dx = 0$. -/
theorem hasDerivAt_zero_of_multiInterface_zero_flux {K : ℕ} {ν xl xr t0 t1 l r t : ℝ}
    {u : ℝ × ℝ → ℝ} {s : Fin K → ℝ → ℝ} {uStrip : Fin (K + 1) → ℝ × ℝ → ℝ}
    {UStrip : Fin (K + 1) → Set (ℝ × ℝ)} :
    let Γ : Fin (K + 2) → ℝ → ℝ :=
      Fin.cases (fun _ ↦ xl) (Fin.lastCases (fun _ ↦ xr) s)
    (hs_in : ∀ t ∈ Set.Ioo t0 t1, ∀ j : Fin K, s j t ∈ Set.Ioo xl xr) →
    (hs_mono : ∀ t ∈ Set.Ioo t0 t1, StrictMono (fun j : Fin K ↦ s j t)) →
    (hs_deriv : ∀ t ∈ Set.Ioo t0 t1, ∀ j : Fin K, HasDerivAt (s j) (deriv (s j) t) t) →
    (hU_open : ∀ i : Fin (K + 1), IsOpen (UStrip i)) →
    (hU_seg : ∀ t ∈ Set.Ioo t0 t1, ∀ i : Fin (K + 1),
      ∀ x ∈ Set.Icc (Γ (Fin.castSucc i) t) (Γ i.succ t) ∩ Set.Ioo xl xr,
        (x, t) ∈ UStrip i) →
    (huStrip_c1 : ∀ i : Fin (K + 1), ∀ p ∈ UStrip i, ContDiffAt ℝ 1 (uStrip i) p) →
    (hu_eq_strip : ∀ t ∈ Set.Ioo t0 t1, ∀ i : Fin (K + 1),
      ∀ x ∈ Set.Ioo (Γ (Fin.castSucc i) t) (Γ i.succ t), u (x, t) = uStrip i (x, t)) →
    (hpde_strip : ∀ t ∈ Set.Ioo t0 t1, ∀ i : Fin (K + 1),
      ∀ x ∈ Set.Ioo (Γ (Fin.castSucc i) t) (Γ i.succ t),
        partialT (uStrip i) x t +
          partialX (fun q ↦ burgersGeneralFlux ν (uStrip i) q.1 q.2) x t = 0) →
    (hflux_dx : ∀ t ∈ Set.Ioo t0 t1, ∀ i : Fin (K + 1),
      ∀ x ∈ Set.Icc (Γ (Fin.castSucc i) t) (Γ i.succ t) ∩ Set.Ioo xl xr,
        HasDerivAt (fun y ↦ burgersGeneralFlux ν (uStrip i) y t)
          (partialX (fun q ↦ burgersGeneralFlux ν (uStrip i) q.1 q.2) x t) x) →
    (hflux_px_cont : ∀ t ∈ Set.Ioo t0 t1, ∀ i : Fin (K + 1),
      ContinuousOn
        (fun x ↦ partialX (fun q ↦ burgersGeneralFlux ν (uStrip i) q.1 q.2) x t)
        (Set.Icc (Γ (Fin.castSucc i) t) (Γ i.succ t) ∩ Set.Ioo xl xr)) →
    (hrh_inner : ∀ t ∈ Set.Ioo t0 t1, ∀ j : Fin K,
      (burgersGeneralFlux ν (uStrip (Fin.castSucc j)) (s j t) t -
        burgersGeneralFlux ν (uStrip j.succ) (s j t) t) -
      (uStrip (Fin.castSucc j) (s j t, t) -
        uStrip j.succ (s j t, t)) * deriv (s j) t = 0) →
    (hxl : xl < l) → (hlr : l < r) → (hrx : r < xr) → (ht : t ∈ Set.Ioo t0 t1) →
    (hs_avoid : ∀ j : Fin K, s j t ≠ l ∧ s j t ≠ r) →
    (hFl : burgersGeneralFlux ν u l t = 0) → (hFr : burgersGeneralFlux ν u r t = 0) →
    HasDerivAt (fun τ ↦ ∫ x in l..r, u (x, τ)) 0 t := by
  intro Γ hs_in hs_mono hs_deriv hU_open hU_seg huStrip_c1 hu_eq_strip hpde_strip hflux_dx
    hflux_px_cont hrh_inner hxl hlr hrx ht hs_avoid hFl hFr
  have hd := hasDerivAt_of_multiInterface_pde_rh hs_in hs_mono hs_deriv hU_open hU_seg huStrip_c1
    hu_eq_strip hpde_strip hflux_dx hflux_px_cont hrh_inner l r hxl hlr hrx t ht hs_avoid
  rwa [hFl, hFr, sub_zero, neg_zero] at hd

/-- **Time-integrated conservation across finite shock-interaction times**: if $0 = t^*_0 <
t^*_1 < \cdots < t^*_n < t^*_{n+1} = T$ partition $[0, T]$, $I : \mathbb{R} \to \mathbb{R}$ is
continuous on $[0, T]$ and satisfies $\frac{dI}{dt}(t) = -(F_r(t) - F_l(t))$ on every open
subinterval $(t^*_i, t^*_{i+1})$ with $F_r - F_l$ integrable on $[0, T]$, then for all
$t \in [0, T]$,
$$I(t) = I(0) - \int_0^t \bigl(F_r(z) - F_l(z)\bigr)\,dz.$$ -/
theorem integral_conservation_across_interaction_times {n : ℕ} {T : ℝ}
    {tStar : Fin (n + 2) → ℝ} {I Fr Fl : ℝ → ℝ}
    (ht0 : tStar 0 = 0) (htLast : tStar (Fin.last (n + 1)) = T) (htMono : StrictMono tStar)
    (hI_cont : ContinuousOn I (Set.Icc 0 T))
    (hF_int : IntervalIntegrable (fun z ↦ Fr z - Fl z) volume 0 T)
    (hderiv : ∀ i : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc i)) (tStar i.succ),
      HasDerivAt I (-(Fr t - Fl t)) t) :
    ∀ t ∈ Set.Icc 0 T, I t = I 0 - ∫ z in (0 : ℝ)..t, (Fr z - Fl z) := by
  have hT_nonneg : 0 ≤ T := by
    rw [← ht0, ← htLast]; exact htMono.monotone (Fin.zero_le _)
  have hsub_le : ∀ (i : Fin (n + 1)) (t : ℝ),
      t ∈ Set.Icc (tStar (Fin.castSucc i)) (tStar i.succ) →
      Set.Icc (tStar (Fin.castSucc i)) t ⊆ Set.Icc 0 T := by
    intro i t ht z hz
    refine ⟨?_, ?_⟩
    · rw [← ht0]; exact (htMono.monotone (Fin.zero_le _)).trans hz.1
    · rw [← htLast]; exact (hz.2.trans ht.2).trans (htMono.monotone (Fin.le_last _))
  have hstep : ∀ (i : Fin (n + 1)) (t : ℝ),
      t ∈ Set.Icc (tStar (Fin.castSucc i)) (tStar i.succ) →
      I t = I (tStar (Fin.castSucc i)) - ∫ z in tStar (Fin.castSucc i)..t, (Fr z - Fl z) := by
    intro i t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hI_cont.mono (hsub_le i t ht))
      (fun z hz ↦ hderiv i z ⟨hz.1, hz.2.trans_le ht.2⟩)
      ((hF_int.mono_set (by
        rw [uIcc_of_le hT_nonneg, uIcc_of_le ht.1]; exact hsub_le i t ht)).neg)
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  let idx : ∀ m : ℕ, m ≤ n + 1 → Fin (n + 2) := fun m hm ↦ ⟨m, Nat.lt_succ_of_le hm⟩
  have hind : ∀ (m : ℕ) (hm : m ≤ n + 1), ∀ t ∈ Set.Icc 0 (tStar (idx m hm)),
      I t = I 0 - ∫ z in (0 : ℝ)..t, (Fr z - Fl z) := by
    intro m hm
    induction m with
    | zero =>
      intro t ht
      have h0 : tStar (idx 0 hm) = 0 := ht0
      rw [h0] at ht
      have ht_eq : t = 0 := le_antisymm ht.2 ht.1
      subst ht_eq; simp
    | succ m ih =>
      intro t ht
      have hm' : m ≤ n + 1 := Nat.le_of_succ_le hm
      rcases le_total t (tStar (idx m hm')) with hle | hge
      · exact ih hm' t ⟨ht.1, hle⟩
      · have hst := hstep ⟨m, hm⟩ t ⟨hge, ht.2⟩
        have hprev := ih hm' (tStar (idx m hm'))
          ⟨by rw [← ht0]; exact htMono.monotone (Fin.zero_le _), le_rfl⟩
        have hint_1 : IntervalIntegrable (fun z ↦ Fr z - Fl z) volume 0 (tStar (idx m hm')) :=
          hF_int.mono_set (by
            rw [uIcc_of_le hT_nonneg, uIcc_of_le (by
              rw [← ht0]; exact htMono.monotone (Fin.zero_le _))]
            exact fun z hz ↦ ⟨hz.1, hz.2.trans (by
              rw [← htLast]; exact htMono.monotone (Fin.le_last _))⟩)
        have hint_2 : IntervalIntegrable (fun z ↦ Fr z - Fl z) volume
            (tStar (idx m hm')) t :=
          hF_int.mono_set (by
            rw [uIcc_of_le hT_nonneg, uIcc_of_le hge]
            exact hsub_le ⟨m, hm⟩ t ⟨hge, ht.2⟩)
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2
        change I t = I (tStar (idx m hm')) - ∫ z in tStar (idx m hm')..t, (Fr z - Fl z) at hst
        linarith
  intro t ht
  have hlast : tStar (idx (n + 1) le_rfl) = T := htLast
  exact hind (n + 1) le_rfl t (by rwa [hlast])

/-- **Time-integrated multi-interface converse conservation law across crossing and
interaction times**: if $0 = t^*_0 < t^*_1 < \cdots < t^*_{n+1} = T$ partition $[0, T]$, and on
each open time strip $(t^*_m, t^*_{m+1})$ the solution $u$ satisfies the piecewise Burgers PDE and
Rankine–Hugoniot jump conditions across $k(m)$ non-intersecting interfaces avoiding $l$ and $r$,
with $t \mapsto \int_l^r u(x, t)\,dx$ continuous on $[0, T]$ and $z \mapsto \tilde{F}(u)(r, z) -
\tilde{F}(u)(l, z)$ interval-integrable on $[0, T]$, then for all $t \in [0, T]$,
$$\int_l^r u(x, t)\,dx = \int_l^r u(x, 0)\,dx -
  \int_0^t \bigl(\tilde{F}(u)(r, z) - \tilde{F}(u)(l, z)\bigr)\,dz.$$ -/
theorem integral_conservation_of_multiInterface_pde_rh {n : ℕ} {ν xl xr T l r : ℝ}
    {u : ℝ × ℝ → ℝ} {tStar : Fin (n + 2) → ℝ} {k : Fin (n + 1) → ℕ}
    {s : ∀ m : Fin (n + 1), Fin (k m) → ℝ → ℝ}
    {uStrip : ∀ m : Fin (n + 1), Fin (k m + 1) → ℝ × ℝ → ℝ}
    {UStrip : ∀ m : Fin (n + 1), Fin (k m + 1) → Set (ℝ × ℝ)} :
    let Γ : ∀ m : Fin (n + 1), Fin (k m + 2) → ℝ → ℝ :=
      fun m ↦ Fin.cases (fun _ ↦ xl) (Fin.lastCases (fun _ ↦ xr) (s m))
    (ht0 : tStar 0 = 0) → (htLast : tStar (Fin.last (n + 1)) = T) → (htMono : StrictMono tStar) →
    (hxl : xl < l) → (hlr : l < r) → (hrx : r < xr) →
    (hs_in : ∀ m : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ j : Fin (k m), s m j t ∈ Set.Ioo xl xr) →
    (hs_mono : ∀ m : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      StrictMono (fun j : Fin (k m) ↦ s m j t)) →
    (hs_deriv : ∀ m : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ j : Fin (k m), HasDerivAt (s m j) (deriv (s m j) t) t) →
    (hU_open : ∀ m : Fin (n + 1), ∀ i : Fin (k m + 1), IsOpen (UStrip m i)) →
    (hU_seg : ∀ m : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ i : Fin (k m + 1),
      ∀ x ∈ Set.Icc (Γ m (Fin.castSucc i) t) (Γ m i.succ t) ∩ Set.Ioo xl xr,
        (x, t) ∈ UStrip m i) →
    (huStrip_c1 : ∀ m : Fin (n + 1), ∀ i : Fin (k m + 1),
      ∀ p ∈ UStrip m i, ContDiffAt ℝ 1 (uStrip m i) p) →
    (hu_eq_strip : ∀ m : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ i : Fin (k m + 1),
      ∀ x ∈ Set.Ioo (Γ m (Fin.castSucc i) t) (Γ m i.succ t), u (x, t) = uStrip m i (x, t)) →
    (hpde_strip : ∀ m : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ i : Fin (k m + 1),
      ∀ x ∈ Set.Ioo (Γ m (Fin.castSucc i) t) (Γ m i.succ t),
        partialT (uStrip m i) x t +
          partialX (fun q ↦ burgersGeneralFlux ν (uStrip m i) q.1 q.2) x t = 0) →
    (hflux_dx : ∀ m : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ i : Fin (k m + 1),
      ∀ x ∈ Set.Icc (Γ m (Fin.castSucc i) t) (Γ m i.succ t) ∩ Set.Ioo xl xr,
        HasDerivAt (fun y ↦ burgersGeneralFlux ν (uStrip m i) y t)
          (partialX (fun q ↦ burgersGeneralFlux ν (uStrip m i) q.1 q.2) x t) x) →
    (hflux_px_cont : ∀ m : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ i : Fin (k m + 1), ContinuousOn
        (fun x ↦ partialX (fun q ↦ burgersGeneralFlux ν (uStrip m i) q.1 q.2) x t)
        (Set.Icc (Γ m (Fin.castSucc i) t) (Γ m i.succ t) ∩ Set.Ioo xl xr)) →
    (hrh_inner : ∀ m : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ j : Fin (k m),
        (burgersGeneralFlux ν (uStrip m (Fin.castSucc j)) (s m j t) t -
          burgersGeneralFlux ν (uStrip m j.succ) (s m j t) t) -
        (uStrip m (Fin.castSucc j) (s m j t, t) -
          uStrip m j.succ (s m j t, t)) * deriv (s m j) t = 0) →
    (hs_avoid : ∀ m : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ j : Fin (k m), s m j t ≠ l ∧ s m j t ≠ r) →
    (hI_cont : ContinuousOn (fun t ↦ ∫ x in l..r, u (x, t)) (Set.Icc 0 T)) →
    (hF_int : IntervalIntegrable
      (fun z ↦ burgersGeneralFlux ν u r z - burgersGeneralFlux ν u l z) volume 0 T) →
    ∀ t ∈ Set.Icc 0 T, (∫ x in l..r, u (x, t)) = (∫ x in l..r, u (x, 0)) -
      ∫ z in (0 : ℝ)..t, (burgersGeneralFlux ν u r z - burgersGeneralFlux ν u l z) := by
  intro Γ ht0 htLast htMono hxl hlr hrx hs_in hs_mono hs_deriv hU_open hU_seg huStrip_c1
    hu_eq_strip hpde_strip hflux_dx hflux_px_cont hrh_inner hs_avoid hI_cont hF_int
  refine integral_conservation_across_interaction_times ht0 htLast htMono hI_cont hF_int
    (fun m t ht ↦ ?_)
  exact hasDerivAt_of_multiInterface_pde_rh (hs_in m) (hs_mono m) (hs_deriv m) (hU_open m)
    (hU_seg m) (huStrip_c1 m) (hu_eq_strip m) (hpde_strip m) (hflux_dx m) (hflux_px_cont m)
    (hrh_inner m) l r hxl hlr hrx t ht (hs_avoid m t ht)

/-- **N-wave global mass conservation across interaction times**: if the net boundary flux
$F_r(z) - F_l(z)$ vanishes almost everywhere on $(0, T)$ in addition to the hypotheses of
`integral_conservation_across_interaction_times`, then $I(t) = I(0)$ for all $t \in [0, T]$. -/
theorem mass_conserved_across_interaction_times_of_ae_zero_flux {n : ℕ} {T : ℝ}
    {tStar : Fin (n + 2) → ℝ} {I Fr Fl : ℝ → ℝ}
    (ht0 : tStar 0 = 0) (htLast : tStar (Fin.last (n + 1)) = T) (htMono : StrictMono tStar)
    (hI_cont : ContinuousOn I (Set.Icc 0 T))
    (hF_int : IntervalIntegrable (fun z ↦ Fr z - Fl z) volume 0 T)
    (hderiv : ∀ i : Fin (n + 1), ∀ t ∈ Set.Ioo (tStar (Fin.castSucc i)) (tStar i.succ),
      HasDerivAt I (-(Fr t - Fl t)) t)
    (hF_ae : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T), Fr z - Fl z = 0) :
    ∀ t ∈ Set.Icc 0 T, I t = I 0 := by
  intro t ht
  rw [integral_conservation_across_interaction_times ht0 htLast htMono hI_cont hF_int hderiv t ht,
    intervalIntegral.integral_of_le ht.1, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hae_sub : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 t), Fr z - Fl z = 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) hF_ae
  rw [MeasureTheory.integral_eq_zero_of_ae hae_sub, sub_zero]

/-- **Two-interface non-vacuity witness ($K = 2$)**: explicit inviscid ($\nu = 0$) two-shock
configuration on $(0, 10) \times [0, 1]$ with interfaces $s_0(t) = 1 + \frac{3}{2}t$ and
$s_1(t) = 4 + \frac{1}{2}t$ separating constant states $2, 1, 0$, validating
`hasDerivAt_of_multiInterface_pde_rh` at $t = 1/2$ across subintervals with $0$, $1$, and $2$
interfaces, and validating `integral_conservation_of_multiInterface_pde_rh` on $(2, 6)$ across
the boundary-crossing partition $t^* = [0, 2/3, 1]$ with $\int_2^6 u(x, 0)\,dx = 2$ and
$\int_2^6 u(x, 1)\,dx = 3$. -/
theorem multiInterface_nonvacuity_witness :
    let u : ℝ × ℝ → ℝ := fun p ↦
      if p.1 < 1 + (3 / 2) * p.2 then 2 else if p.1 < 4 + (1 / 2) * p.2 then 1 else 0
    let s : Fin 2 → ℝ → ℝ := ![fun t ↦ 1 + (3 / 2) * t, fun t ↦ 4 + (1 / 2) * t]
    let uStrip : Fin 3 → ℝ × ℝ → ℝ := ![fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0]
    let UStrip : Fin 3 → Set (ℝ × ℝ) := fun _ ↦ Set.univ
    let Γ : Fin 4 → ℝ → ℝ :=
      Fin.cases (fun _ ↦ (0 : ℝ)) (Fin.lastCases (fun _ ↦ (10 : ℝ)) s)
    let tStar : Fin 3 → ℝ := ![0, 2 / 3, 1]
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ j : Fin 2, s j t ∈ Set.Ioo (0 : ℝ) 10) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, StrictMono (fun j : Fin 2 ↦ s j t)) ∧
    (∀ i : Fin 3, IsOpen (UStrip i) ∧ ∀ p ∈ UStrip i, ContDiffAt ℝ 1 (uStrip i) p) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin 3,
      ∀ x ∈ Set.Ioo (Γ (Fin.castSucc i) t) (Γ i.succ t),
        u (x, t) = uStrip i (x, t) ∧
        partialT (uStrip i) x t +
          partialX (fun q ↦ burgersGeneralFlux 0 (uStrip i) q.1 q.2) x t = 0) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ j : Fin 2,
      (burgersGeneralFlux 0 (uStrip (Fin.castSucc j)) (s j t) t -
        burgersGeneralFlux 0 (uStrip j.succ) (s j t) t) -
      (uStrip (Fin.castSucc j) (s j t, t) -
        uStrip j.succ (s j t, t)) * deriv (s j) t = 0) ∧
    HasDerivAt (fun τ ↦ ∫ x in (1 / 10 : ℝ)..(1 / 2), u (x, τ))
      (-(burgersGeneralFlux 0 u (1 / 2) (1 / 2) - burgersGeneralFlux 0 u (1 / 10) (1 / 2)))
      (1 / 2) ∧
    HasDerivAt (fun τ ↦ ∫ x in (1 / 2 : ℝ)..3, u (x, τ))
      (-(burgersGeneralFlux 0 u 3 (1 / 2) - burgersGeneralFlux 0 u (1 / 2) (1 / 2)))
      (1 / 2) ∧
    HasDerivAt (fun τ ↦ ∫ x in (1 / 2 : ℝ)..6, u (x, τ))
      (-(burgersGeneralFlux 0 u 6 (1 / 2) - burgersGeneralFlux 0 u (1 / 2) (1 / 2)))
      (1 / 2) ∧
    s 0 (2 / 3) = 2 ∧
    (∀ m : Fin 2, ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ j : Fin 2, s j t ≠ (2 : ℝ) ∧ s j t ≠ (6 : ℝ)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (∫ x in (2 : ℝ)..6, u (x, t)) =
      (∫ x in (2 : ℝ)..6, u (x, 0)) -
        ∫ z in (0 : ℝ)..t, (burgersGeneralFlux 0 u 6 z - burgersGeneralFlux 0 u 2 z)) ∧
    (∫ x in (2 : ℝ)..6, u (x, 0)) = 2 ∧
    (∫ x in (2 : ℝ)..6, u (x, 1)) = 3 := by
  dsimp only
  set u : ℝ × ℝ → ℝ := fun p ↦
    if p.1 < 1 + (3 / 2) * p.2 then 2 else if p.1 < 4 + (1 / 2) * p.2 then 1 else 0
  set s : Fin 2 → ℝ → ℝ := ![fun t ↦ 1 + (3 / 2) * t, fun t ↦ 4 + (1 / 2) * t]
  set uStrip : Fin 3 → ℝ × ℝ → ℝ := ![fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0]
  set UStrip : Fin 3 → Set (ℝ × ℝ) := fun _ ↦ Set.univ
  set Γ : Fin 4 → ℝ → ℝ :=
    Fin.cases (fun _ ↦ (0 : ℝ)) (Fin.lastCases (fun _ ↦ (10 : ℝ)) s)
  set tStar : Fin 3 → ℝ := ![0, 2 / 3, 1]
  have hs0_eq : s 0 = fun t ↦ 1 + (3 / 2) * t := rfl
  have hs1_eq : s 1 = fun t ↦ 4 + (1 / 2) * t := rfl
  have hs0_deriv : ∀ t : ℝ, HasDerivAt (s 0) (3 / 2) t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).add
      ((hasDerivAt_id t).const_mul (3 / 2 : ℝ))).congr_deriv (by ring)
  have hs1_deriv : ∀ t : ℝ, HasDerivAt (s 1) (1 / 2) t := fun t ↦
    ((hasDerivAt_const t (4 : ℝ)).add
      ((hasDerivAt_id t).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have hs_in : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ j : Fin 2, s j t ∈ Set.Ioo (0 : ℝ) 10 := by
    intro t ht
    rw [Fin.forall_fin_two, hs0_eq, hs1_eq]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hs_mono : ∀ t ∈ Set.Ioo (0 : ℝ) 1, StrictMono (fun j : Fin 2 ↦ s j t) := by
    intro t ht
    rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one]
    change s 0 t < s 1 t
    rw [hs0_eq, hs1_eq]
    linarith [ht.2]
  have hs_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ j : Fin 2, HasDerivAt (s j) (deriv (s j) t) t := by
    intro t _
    rw [Fin.forall_fin_two]
    exact ⟨by rw [(hs0_deriv t).deriv]; exact hs0_deriv t,
      by rw [(hs1_deriv t).deriv]; exact hs1_deriv t⟩
  have hU_open : ∀ i : Fin 3, IsOpen (UStrip i) := fun _ ↦ isOpen_univ
  have hu_const : ∀ i : Fin 3, ∃ c : ℝ, uStrip i = fun _ ↦ c := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  have huStrip_c1 : ∀ i : Fin 3, ∀ p ∈ UStrip i, ContDiffAt ℝ 1 (uStrip i) p := by
    intro i p _
    obtain ⟨c, hc⟩ := hu_const i
    rw [hc]; exact contDiffAt_const
  have hflux_c : ∀ c : ℝ,
      (fun q : ℝ × ℝ ↦ burgersGeneralFlux 0 (fun _ ↦ c) q.1 q.2) = fun _ ↦ c ^ 2 / 2 := by
    intro c; ext q; simp [burgersGeneralFlux_apply]
  have hflux_px0 : ∀ (i : Fin 3) (x t : ℝ),
      partialX (fun q ↦ burgersGeneralFlux 0 (uStrip i) q.1 q.2) x t = 0 := by
    intro i x t
    obtain ⟨c, hc⟩ := hu_const i
    rw [hc, hflux_c, partialX_const]
  have hΓ_eq : ∀ t : ℝ,
      Γ 0 t = 0 ∧ Γ 1 t = 1 + (3 / 2) * t ∧ Γ 2 t = 4 + (1 / 2) * t ∧ Γ 3 t = 10 := by
    intro t
    refine ⟨rfl, rfl, rfl, ?_⟩
    change Γ (Fin.last 3) t = 10
    have h3 := gamma_succ_last (K := 2) (xl := 0) (xr := 10) (s := s) (i := Fin.last 2) rfl
    exact congrFun h3 t
  have hu_eq_strip : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin 3,
      ∀ x ∈ Set.Ioo (Γ (Fin.castSucc i) t) (Γ i.succ t), u (x, t) = uStrip i (x, t) := by
    intro t ht
    obtain ⟨h0, h1, h2, h3⟩ := hΓ_eq t
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · change x ∈ Set.Ioo (Γ 0 t) (Γ 1 t) at hx
      rw [h0, h1] at hx
      change (if x < 1 + (3 / 2) * t then (2 : ℝ) else
        if x < 4 + (1 / 2) * t then 1 else 0) = 2
      split_ifs <;> first | rfl | linarith [hx.2]
    · change x ∈ Set.Ioo (Γ 1 t) (Γ 2 t) at hx
      rw [h1, h2] at hx
      change (if x < 1 + (3 / 2) * t then (2 : ℝ) else
        if x < 4 + (1 / 2) * t then 1 else 0) = 1
      split_ifs <;> first | rfl | linarith [hx.1, hx.2]
    · change x ∈ Set.Ioo (Γ 2 t) (Γ 3 t) at hx
      rw [h2, h3] at hx
      change (if x < 1 + (3 / 2) * t then (2 : ℝ) else
        if x < 4 + (1 / 2) * t then 1 else 0) = 0
      split_ifs <;> first | rfl | linarith [hx.1, ht.2]
  have hpde_strip : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin 3,
      ∀ x ∈ Set.Ioo (Γ (Fin.castSucc i) t) (Γ i.succ t),
        partialT (uStrip i) x t +
          partialX (fun q ↦ burgersGeneralFlux 0 (uStrip i) q.1 q.2) x t = 0 := by
    intro t _ i x _
    obtain ⟨c, hc⟩ := hu_const i
    rw [hflux_px0 i x t, add_zero, hc, partialT_const]
  have hflux_dx : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin 3,
      ∀ x ∈ Set.Icc (Γ (Fin.castSucc i) t) (Γ i.succ t) ∩ Set.Ioo (0 : ℝ) 10,
        HasDerivAt (fun y ↦ burgersGeneralFlux 0 (uStrip i) y t)
          (partialX (fun q ↦ burgersGeneralFlux 0 (uStrip i) q.1 q.2) x t) x := by
    intro t _ i x _
    obtain ⟨c, hc⟩ := hu_const i
    rw [hflux_px0 i x t, hc]
    have hconst : (fun y ↦ burgersGeneralFlux 0 (fun _ ↦ c) y t) = fun _ ↦ c ^ 2 / 2 :=
      funext fun y ↦ congrFun (hflux_c c) (y, t)
    rw [hconst]
    exact hasDerivAt_const x _
  have hflux_px_cont : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i : Fin 3,
      ContinuousOn (fun x ↦ partialX (fun q ↦ burgersGeneralFlux 0 (uStrip i) q.1 q.2) x t)
        (Set.Icc (Γ (Fin.castSucc i) t) (Γ i.succ t) ∩ Set.Ioo (0 : ℝ) 10) := by
    intro t _ i
    have heq : (fun x ↦ partialX (fun q ↦ burgersGeneralFlux 0 (uStrip i) q.1 q.2) x t) =
        fun _ ↦ 0 := funext fun x ↦ hflux_px0 i x t
    rw [heq]; exact continuousOn_const
  have hrh_inner : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ j : Fin 2,
      (burgersGeneralFlux 0 (uStrip (Fin.castSucc j)) (s j t) t -
        burgersGeneralFlux 0 (uStrip j.succ) (s j t) t) -
      (uStrip (Fin.castSucc j) (s j t, t) -
        uStrip j.succ (s j t, t)) * deriv (s j) t = 0 := by
    intro t _
    rw [Fin.forall_fin_two]
    constructor
    · change (burgersGeneralFlux 0 (uStrip 0) (s 0 t) t -
          burgersGeneralFlux 0 (uStrip 1) (s 0 t) t) -
        (uStrip 0 (s 0 t, t) - uStrip 1 (s 0 t, t)) * deriv (s 0) t = 0
      rw [(hs0_deriv t).deriv]
      simp only [uStrip, Matrix.cons_val_zero, Matrix.cons_val_one, burgersGeneralFlux_apply,
        zero_mul, sub_zero]
      norm_num
    · change (burgersGeneralFlux 0 (uStrip 1) (s 1 t) t -
          burgersGeneralFlux 0 (uStrip 2) (s 1 t) t) -
        (uStrip 1 (s 1 t, t) - uStrip 2 (s 1 t, t)) * deriv (s 1) t = 0
      rw [(hs1_deriv t).deriv]
      simp only [uStrip, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
        burgersGeneralFlux_apply, zero_mul, sub_zero]
      norm_num
  have hcons_sub : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (l r : ℝ)
      (hxl : (0 : ℝ) < l) (hlr : l < r) (hrx : r < 10) (t : ℝ) (ht : t ∈ Set.Ioo a b)
      (havoid : ∀ j : Fin 2, s j t ≠ l ∧ s j t ≠ r),
      HasDerivAt (fun τ ↦ ∫ x in l..r, u (x, τ))
        (-(burgersGeneralFlux 0 u r t - burgersGeneralFlux 0 u l t)) t := by
    intro a b ha hb l r hxl hlr hrx t ht havoid
    have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo ha hb
    exact hasDerivAt_of_multiInterface_pde_rh
      (fun τ hτ ↦ hs_in τ (hsub hτ))
      (fun τ hτ ↦ hs_mono τ (hsub hτ))
      (fun τ hτ ↦ hs_deriv τ (hsub hτ))
      hU_open
      (fun _ _ _ _ _ ↦ Set.mem_univ _)
      huStrip_c1
      (fun τ hτ ↦ hu_eq_strip τ (hsub hτ))
      (fun τ hτ ↦ hpde_strip τ (hsub hτ))
      (fun τ hτ ↦ hflux_dx τ (hsub hτ))
      (fun τ hτ ↦ hflux_px_cont τ (hsub hτ))
      (fun τ hτ ↦ hrh_inner τ (hsub hτ))
      l r hxl hlr hrx t ht havoid
  have ht_half : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd0 : HasDerivAt (fun τ ↦ ∫ x in (1 / 10 : ℝ)..(1 / 2), u (x, τ))
      (-(burgersGeneralFlux 0 u (1 / 2) (1 / 2) - burgersGeneralFlux 0 u (1 / 10) (1 / 2)))
      (1 / 2) := by
    refine hcons_sub 0 1 le_rfl le_rfl (1 / 10) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (1 / 2) ht_half ?_
    rw [Fin.forall_fin_two, hs0_eq, hs1_eq]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hd1 : HasDerivAt (fun τ ↦ ∫ x in (1 / 2 : ℝ)..3, u (x, τ))
      (-(burgersGeneralFlux 0 u 3 (1 / 2) - burgersGeneralFlux 0 u (1 / 2) (1 / 2)))
      (1 / 2) := by
    refine hcons_sub 0 1 le_rfl le_rfl (1 / 2) 3
      (by norm_num) (by norm_num) (by norm_num) (1 / 2) ht_half ?_
    rw [Fin.forall_fin_two, hs0_eq, hs1_eq]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hd2 : HasDerivAt (fun τ ↦ ∫ x in (1 / 2 : ℝ)..6, u (x, τ))
      (-(burgersGeneralFlux 0 u 6 (1 / 2) - burgersGeneralFlux 0 u (1 / 2) (1 / 2)))
      (1 / 2) := by
    refine hcons_sub 0 1 le_rfl le_rfl (1 / 2) 6
      (by norm_num) (by norm_num) (by norm_num) (1 / 2) ht_half ?_
    rw [Fin.forall_fin_two, hs0_eq, hs1_eq]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hs0_cross : s 0 (2 / 3) = 2 := by rw [hs0_eq]; norm_num
  have hs_avoid_tStar : ∀ m : Fin 2,
      ∀ t ∈ Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ),
      ∀ j : Fin 2, s j t ≠ (2 : ℝ) ∧ s j t ≠ (6 : ℝ) := by
    rw [Fin.forall_fin_two]
    constructor
    · intro t ht
      change t ∈ Set.Ioo (tStar 0) (tStar 1) at ht
      have ht' : (0 : ℝ) < t ∧ t < 2 / 3 := ht
      rw [Fin.forall_fin_two, hs0_eq, hs1_eq]
      exact ⟨⟨by linarith [ht'.2], by linarith [ht'.2]⟩,
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩⟩
    · intro t ht
      change t ∈ Set.Ioo (tStar 1) (tStar 2) at ht
      have ht' : (2 / 3 : ℝ) < t ∧ t < 1 := ht
      rw [Fin.forall_fin_two, hs0_eq, hs1_eq]
      exact ⟨⟨by linarith [ht'.1], by linarith [ht'.2]⟩,
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩⟩
  have hint_const_sub : ∀ (a b t c : ℝ), a ≤ b →
      (∀ x ∈ Set.Ioo a b, u (x, t) = c) →
      IntervalIntegrable (fun x ↦ u (x, t)) volume a b ∧
        (∫ x in a..b, u (x, t)) = (b - a) * c := by
    intro a b t c hab heq
    refine ⟨intervalIntegrable_congr_Ioo hab continuousOn_const fun x hx ↦ (heq x hx).symm, ?_⟩
    rw [intervalIntegral_congr_Ioo hab heq, intervalIntegral.integral_const, smul_eq_mul]
  have hint_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ x in (2 : ℝ)..6, u (x, t)) = max (2 + (1 / 2) * t) (1 + 2 * t) := by
    intro t ht
    rcases le_total t (2 / 3 : ℝ) with htle | htge
    · have h24 : (2 : ℝ) ≤ 4 + (1 / 2) * t := by linarith [ht.1]
      have h46 : 4 + (1 / 2) * t ≤ 6 := by linarith
      obtain ⟨hi1, he1⟩ := hint_const_sub 2 (4 + (1 / 2) * t) t 1 h24 fun x hx ↦ by
        dsimp only [u]; split_ifs <;> first | rfl | linarith [hx.1, hx.2]
      obtain ⟨hi2, he2⟩ := hint_const_sub (4 + (1 / 2) * t) 6 t 0 h46 fun x hx ↦ by
        dsimp only [u]; split_ifs <;> first | rfl | linarith [hx.1, ht.2]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, he1, he2]
      have hmax : max (2 + (1 / 2) * t) (1 + 2 * t) = 2 + (1 / 2) * t :=
        max_eq_left (by linarith)
      linarith
    · have h21 : (2 : ℝ) ≤ 1 + (3 / 2) * t := by linarith
      have h14 : 1 + (3 / 2) * t ≤ 4 + (1 / 2) * t := by linarith [ht.2]
      have h46 : 4 + (1 / 2) * t ≤ 6 := by linarith [ht.2]
      obtain ⟨hi1, he1⟩ := hint_const_sub 2 (1 + (3 / 2) * t) t 2 h21 fun x hx ↦ by
        dsimp only [u]; split_ifs <;> first | rfl | linarith [hx.2]
      obtain ⟨hi2, he2⟩ := hint_const_sub (1 + (3 / 2) * t) (4 + (1 / 2) * t) t 1 h14
        fun x hx ↦ by dsimp only [u]; split_ifs <;> first | rfl | linarith [hx.1, hx.2]
      obtain ⟨hi3, he3⟩ := hint_const_sub (4 + (1 / 2) * t) 6 t 0 h46 fun x hx ↦ by
        dsimp only [u]; split_ifs <;> first | rfl | linarith [hx.1, ht.2]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, he1, he2, he3]
      have hmax : max (2 + (1 / 2) * t) (1 + 2 * t) = 1 + 2 * t :=
        max_eq_right (by linarith)
      linarith
  have hI_cont : ContinuousOn (fun t ↦ ∫ x in (2 : ℝ)..6, u (x, t)) (Set.Icc 0 1) := by
    have hcont : Continuous (fun t : ℝ ↦ max (2 + (1 / 2) * t) (1 + 2 * t)) := by fun_prop
    exact hcont.continuousOn.congr (fun t ht ↦ hint_t t ht)
  have hF_int : IntervalIntegrable
      (fun z ↦ burgersGeneralFlux 0 u 6 z - burgersGeneralFlux 0 u 2 z) volume 0 1 := by
    have h0 : IntervalIntegrable
        (fun z ↦ burgersGeneralFlux 0 u 6 z - burgersGeneralFlux 0 u 2 z) volume 0 (2 / 3) := by
      refine intervalIntegrable_congr_Ioo (by norm_num)
        (continuousOn_const (c := -(1 / 2 : ℝ))) fun z hz ↦ ?_
      have hu6 : u (6, z) = 0 := by
        dsimp only [u]
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [hz.2]),
          ite_eq_right_iff.mpr (fun h ↦ by linarith [hz.2])]
      have hu2 : u (2, z) = 1 := by
        dsimp only [u]
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [hz.2]),
          ite_eq_left_iff.mpr (fun h ↦ by linarith [hz.1])]
      simp only [burgersGeneralFlux_apply, zero_mul, sub_zero, hu6, hu2]
      norm_num
    have h1 : IntervalIntegrable
        (fun z ↦ burgersGeneralFlux 0 u 6 z - burgersGeneralFlux 0 u 2 z) volume (2 / 3) 1 := by
      refine intervalIntegrable_congr_Ioo (by norm_num)
        (continuousOn_const (c := (-2 : ℝ))) fun z hz ↦ ?_
      have hu6 : u (6, z) = 0 := by
        dsimp only [u]
        rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [hz.2]),
          ite_eq_right_iff.mpr (fun h ↦ by linarith [hz.2])]
      have hu2 : u (2, z) = 2 := by
        dsimp only [u]
        exact ite_eq_left_iff.mpr (fun h ↦ by linarith [hz.1])
      simp only [burgersGeneralFlux_apply, zero_mul, sub_zero, hu6, hu2]
      norm_num
    exact h0.trans h1
  have htMono : StrictMono tStar := by
    rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_two]
    exact ⟨by change (0 : ℝ) < 2 / 3; norm_num, by change (2 / 3 : ℝ) < 1; norm_num⟩
  have hsub_tStar : ∀ m : Fin 2, Set.Ioo (tStar (Fin.castSucc m)) (tStar m.succ) ⊆
      Set.Ioo (0 : ℝ) 1 := by
    rw [Fin.forall_fin_two]
    exact ⟨Set.Ioo_subset_Ioo (by change (0 : ℝ) ≤ 0; rfl) (by change (2 / 3 : ℝ) ≤ 1; norm_num),
      Set.Ioo_subset_Ioo (by change (0 : ℝ) ≤ 2 / 3; norm_num) (by change (1 : ℝ) ≤ 1; rfl)⟩
  have hcons_int := integral_conservation_of_multiInterface_pde_rh (n := 1) (ν := 0)
    (xl := 0) (xr := 10) (T := 1) (l := 2) (r := 6) (u := u) (tStar := tStar) (k := fun _ ↦ 2)
    (s := fun _ ↦ s) (uStrip := fun _ ↦ uStrip) (UStrip := fun _ ↦ UStrip)
    rfl rfl htMono (by norm_num) (by norm_num) (by norm_num)
    (fun m t ht ↦ hs_in t (hsub_tStar m ht))
    (fun m t ht ↦ hs_mono t (hsub_tStar m ht))
    (fun m t ht ↦ hs_deriv t (hsub_tStar m ht))
    (fun _ ↦ hU_open)
    (fun _ _ _ _ _ _ ↦ Set.mem_univ _)
    (fun _ ↦ huStrip_c1)
    (fun m t ht ↦ hu_eq_strip t (hsub_tStar m ht))
    (fun m t ht ↦ hpde_strip t (hsub_tStar m ht))
    (fun m t ht ↦ hflux_dx t (hsub_tStar m ht))
    (fun m t ht ↦ hflux_px_cont t (hsub_tStar m ht))
    (fun m t ht ↦ hrh_inner t (hsub_tStar m ht))
    hs_avoid_tStar hI_cont hF_int
  have hI0 : (∫ x in (2 : ℝ)..6, u (x, 0)) = 2 := by
    rw [hint_t 0 ⟨le_rfl, zero_le_one⟩]; norm_num
  have hI1 : (∫ x in (2 : ℝ)..6, u (x, 1)) = 3 := by
    rw [hint_t 1 ⟨zero_le_one, le_rfl⟩]; norm_num
  exact ⟨hs_in, hs_mono, fun i ↦ ⟨hU_open i, huStrip_c1 i⟩,
    fun t ht i x hx ↦ ⟨hu_eq_strip t ht i x hx, hpde_strip t ht i x hx⟩,
    hrh_inner, hd0, hd1, hd2, hs0_cross, hs_avoid_tStar, hcons_int, hI0, hI1⟩

/-- **Erratum 4 target formula**: the printed right-hand side
$I_{(l, r)}(0) + \int_0^t \bigl(F(r, z) - F(l, z)\bigr)\,dz$ in `new_appendix.tex`, which carries a
`+` sign in front of the boundary-flux time integral instead of the `-` sign required by
$\frac{dI_{(l, r)}}{dt} + (F(r, t) - F(l, t)) = 0$. -/
def conservIntegralPrinted (I0 : ℝ) (Fr Fl : ℝ → ℝ) (t : ℝ) : ℝ :=
  I0 + ∫ z in (0 : ℝ)..t, (Fr z - Fl z)

/-- Definitional expansion of `conservIntegralPrinted`. -/
theorem conservIntegralPrinted_def (I0 : ℝ) (Fr Fl : ℝ → ℝ) :
    conservIntegralPrinted I0 Fr Fl = fun t ↦ I0 + ∫ z in (0 : ℝ)..t, (Fr z - Fl z) := (rfl)

/-- Pointwise evaluation of `conservIntegralPrinted`. -/
@[grind =]
theorem conservIntegralPrinted_apply (I0 : ℝ) (Fr Fl : ℝ → ℝ) (t : ℝ) :
    conservIntegralPrinted I0 Fr Fl t = I0 + ∫ z in (0 : ℝ)..t, (Fr z - Fl z) := (rfl)

/-- **Erratum 4 counterexample**: on the exact classical inviscid ($\nu = 0$) Burgers rarefaction
solution $u(x, t) = \frac{x}{t + 1}$ on $(0, 1) \times (0, 1)$, $u$ satisfies both the pointwise
conservation PDE and `IsIntegralConservationOn 0 0 1 0 1 u`, its spatial mass is
$I(t) = \int_0^1 u(x, t)\,dx = \frac{1}{2(t + 1)}$, and $I(t)$ obeys
$I(t) = I(0) - \int_0^t (F(1, z) - F(0, z))\,dz$, strictly disagreeing with
`conservIntegralPrinted` for every $t \in (0, 1]$. -/
theorem conservIntegralPrinted_rarefaction_counterexample :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1 / (p.2 + 1)
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      partialT u x t + partialX (fun q ↦ burgersGeneralFlux 0 u q.1 q.2) x t = 0) ∧
    IsIntegralConservationOn 0 0 1 0 1 u ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (∫ x in (0 : ℝ)..1, u (x, t)) = 1 / (2 * (t + 1))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..1, u (x, t)) =
        (∫ x in (0 : ℝ)..1, u (x, 0)) -
          ∫ z in (0 : ℝ)..t, (burgersGeneralFlux 0 u 1 z - burgersGeneralFlux 0 u 0 z)) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..1, u (x, t)) ≠
        conservIntegralPrinted (∫ x in (0 : ℝ)..1, u (x, 0))
          (fun z ↦ burgersGeneralFlux 0 u 1 z) (fun z ↦ burgersGeneralFlux 0 u 0 z) t) := by
  dsimp only
  set u : ℝ × ℝ → ℝ := fun p ↦ p.1 / (p.2 + 1)
  have hflux_eq : ∀ x t : ℝ, burgersGeneralFlux 0 u x t = (x / (t + 1)) ^ 2 / 2 := by
    intro x t; simp [burgersGeneralFlux_apply, u]
  have hpde : ∀ x : ℝ, ∀ t : ℝ, t ≠ -1 →
      partialT u x t + partialX (fun q ↦ burgersGeneralFlux 0 u q.1 q.2) x t = 0 := by
    intro x t ht1
    have ht_ne : t + 1 ≠ 0 := by intro h; exact ht1 (by linarith)
    have hdt : HasDerivAt (fun τ ↦ u (x, τ)) (-(x / (t + 1) ^ 2)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ + 1) 1 t := (hasDerivAt_id t).add_const 1
      have hinv := (h1.inv ht_ne).const_mul x
      refine hinv.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
      · simp [u, div_eq_mul_inv]
      · field_simp [ht_ne]
    have hdx : HasDerivAt (fun y ↦ burgersGeneralFlux 0 u y t) (x / (t + 1) ^ 2) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
      have h2 := h1.div_const ((t + 1) ^ 2)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
      · rw [hflux_eq]; field_simp [ht_ne]
      · field_simp [ht_ne]
    rw [partialT_apply, hdt.deriv, partialX_apply, hdx.deriv]
    ring
  have hmass_lr : ∀ l r t : ℝ, t ≠ -1 →
      (∫ x in l..r, u (x, t)) = (r ^ 2 - l ^ 2) / (2 * (t + 1)) := by
    intro l r t ht1
    have ht_ne : t + 1 ≠ 0 := by intro h; exact ht1 (by linarith)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := l) (b := r) (f := fun x ↦ x ^ 2 / (2 * (t + 1)))
      (f' := fun x ↦ u (x, t))
      (fun x _ ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
          simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
        exact (h1.div_const (t + 1)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          field_simp [ht_ne]))
      (Continuous.intervalIntegrable (by dsimp only [u]; fun_prop) l r)
    rw [hftc]; field_simp [ht_ne]
  have hcons : IsIntegralConservationOn 0 0 1 0 1 u := by
    rw [isIntegralConservationOn_iff]
    intro l r _ _ _ t ht
    have ht_ne : t + 1 ≠ 0 := by linarith [ht.1]
    have hd : HasDerivAt (fun τ ↦ (r ^ 2 - l ^ 2) / (2 * (τ + 1)))
        (-(burgersGeneralFlux 0 u r t - burgersGeneralFlux 0 u l t)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ + 1) 1 t := (hasDerivAt_id t).add_const 1
      have h2 := ((h1.const_mul (2 : ℝ)).inv (mul_ne_zero two_ne_zero ht_ne)).const_mul
        (r ^ 2 - l ^ 2)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
      · simp [div_eq_mul_inv]
      · rw [hflux_eq, hflux_eq]; field_simp [ht_ne]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by linarith [ht.1] : (-1 : ℝ) < t)] with τ hτ
    exact hmass_lr l r τ hτ.ne'
  have hmass01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∫ x in (0 : ℝ)..1, u (x, t)) = 1 / (2 * (t + 1)) := by
    intro t ht
    rw [hmass_lr 0 1 t (by linarith [ht.1])]
    ring
  have hflux_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ z in (0 : ℝ)..t, (burgersGeneralFlux 0 u 1 z - burgersGeneralFlux 0 u 0 z)) =
        1 / 2 - 1 / (2 * (t + 1)) := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := t) (f := fun z ↦ 1 / 2 - 1 / (2 * (z + 1)))
      (f' := fun z ↦ burgersGeneralFlux 0 u 1 z - burgersGeneralFlux 0 u 0 z)
      (fun z hz ↦ by
        rw [uIcc_of_le ht.1] at hz
        have hz_ne : z + 1 ≠ 0 := by linarith [hz.1]
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ + 1) 1 z := (hasDerivAt_id z).add_const 1
        have h2 := ((h1.const_mul (2 : ℝ)).inv (mul_ne_zero two_ne_zero hz_ne)).const_mul (1 : ℝ)
        have h3 := (hasDerivAt_const z (1 / 2 : ℝ)).sub h2
        refine h3.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
        · simp [div_eq_mul_inv]
        · rw [hflux_eq, hflux_eq]; field_simp [hz_ne]; ring)
      (ContinuousOn.intervalIntegrable_of_Icc ht.1 (by
        intro z hz; simp only [hflux_eq]
        have hz_ne : z + 1 ≠ 0 := by linarith [hz.1]
        fun_prop (disch := assumption)))
    rw [hftc]; norm_num
  refine ⟨fun x _ t ht ↦ hpde x t (by linarith [ht.1]), hcons, hmass01, ?_, ?_⟩
  · intro t ht
    rw [hmass01 t ht, hmass01 0 ⟨le_rfl, zero_le_one⟩, hflux_int t ht]
    norm_num
  · intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [conservIntegralPrinted_apply, hmass01 t ht_icc, hmass01 0 ⟨le_rfl, zero_le_one⟩,
      hflux_int t ht_icc]
    intro h_eq
    have ht_pos : 0 < t := ht.1
    have hden_pos : 0 < 2 * (t + 1) := by linarith
    have h1 : 1 / (2 * (t + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden_pos two_pos]; linarith
    linarith

end ConverseConservationAndErratum

end Papers.arxiv_2401_08814
