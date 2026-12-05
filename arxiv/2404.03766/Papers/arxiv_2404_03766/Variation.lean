module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_03766.ProblemStatement

import Mathlib.MeasureTheory.Integral.Prod

/-!
# First-Variation Cost Expansion and Strict Optimality for Radial Degree-0 PDAEs

This module formalizes Proposition 3.1 (`\label{proposition1}` / `\label{Th1}`) and the
variational uniqueness / strict-optimality consequences for Section 3 of Ala' Alalabi and
Kirsten Morris, *Finite-time Linear-Quadratic optimal control of partial differential-algebraic
equations* (`arXiv:2404.03766v1`).

## Main declarations

* `RadialPDAE.QuadraticWeights.costGrad`: the first-variation gradient functional `z_u`
  (Proposition 3.1, equation (3.2)).
* `RadialPDAE.QuadraticWeights.costGrad_eq_reduced`: reduced form of `z_u` using `R̃`.
* `RadialPDAE.continuousOn_backward_duhamel`: continuity of the backward adjoint-semigroup
  convolution `t ↦ ∫ r in t..t_f, T†(r - t) g(r)`.
* `RadialPDAE.QuadraticWeights.cost_add_variation` (Proposition 3.1):
  exact quadratic-plus-linear expansion of `J(x_i, u + h; t₀, t_f) - J(x_i, u; t₀, t_f)`.
* `RadialPDAE.QuadraticWeights.quadratic_variation_ge`: coercivity lower bound for the quadratic
  variation term.
* `RadialPDAE.QuadraticWeights.cost_le_of_costGrad_eq_zero`,
  `RadialPDAE.QuadraticWeights.cost_lt_of_costGrad_eq_zero`,
  `RadialPDAE.QuadraticWeights.eqOn_of_costGrad_eq_zero`: global optimality and uniqueness of
  continuous stationary controls solving `z_u = 0`.

## Source correspondence

Corresponds to `ex_article.tex` (`arXiv:2404.03766v1`):
* `\label{proposition1}` / `\label{Th1}` (Proposition 3.1, equations (3.2)–(3.8)): `costGrad`,
  `cost_add_variation`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 3.2 in `OptimalControl.lean`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_03766

namespace RadialPDAE

variable {X Z U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Continuity of the backward adjoint-semigroup convolution
`t ↦ ∫ r in t..t_f, T†(r - t) g(r)` on `[t₀, t_f]` for any continuous `g` on `[t₀, t_f]`. -/
theorem continuousOn_backward_duhamel (sys : RadialPDAE X Z U) {g : ℝ → sys.X1}
    {t0 tf : ℝ} (ht : t0 ≤ tf) (hg : ContinuousOn g (Icc t0 tf)) :
    ContinuousOn (fun t ↦ ∫ r in t..tf, sys.TAdj.realOperator (r - t) (g r)) (Icc t0 tf) := by
  let gRev : ℝ → sys.X1 := fun s ↦ g (max (tf - s) t0)
  have hgRev : ContinuousOn gRev (Ici 0) := by
    refine hg.comp ((continuous_const.sub continuous_id).max continuous_const).continuousOn ?_
    intro s hs
    exact ⟨le_max_right _ _, max_le (by linarith [mem_Ici.mp hs]) ht⟩
  have hdu : ContinuousOn (fun t ↦ sys.TAdj.duhamel gRev 0 (tf - t)) (Icc t0 tf) :=
    (sys.TAdj.continuousOn_duhamel hgRev 0).comp
      (continuous_const.sub continuous_id).continuousOn
      (fun t (ht' : t ∈ Icc t0 tf) ↦ sub_nonneg.mpr ht'.2)
  refine hdu.congr fun t ht' ↦ ?_
  dsimp only
  have h0 : 0 ≤ tf - t := sub_nonneg.mpr ht'.2
  rw [sys.TAdj.duhamel_eq_add_intervalIntegral _ 0 h0, map_zero, zero_add]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r ↦ sys.TAdj.realOperator (r - t) (g r)) tf (a := 0) (b := tf - t)
  simp only [sub_zero, sub_sub_cancel] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le h0] at hs
  have hmax : max (tf - s) t0 = tf - s := max_eq_left (by linarith [hs.2, ht'.1])
  have harg : tf - t - s = tf - s - t := by ring
  simp [gRev, hmax, harg]

namespace QuadraticWeights

variable {sys : RadialPDAE X Z U}

/-- The cost gradient (first-variation Riesz representative) `z_u(t)` on `[t₀, t_f]` from
Proposition 3.1 (equation (3.2)):
$$z_u(t) = 2\Bigl[\tilde{B}_1^\dagger T^\dagger(t_f - t) G_1 x_1(t_f)
  + \tilde{B}_1^\dagger \int_t^{t_f} T^\dagger(r - t) Q_1 x_1(r)\,dr
  - \tilde{B}_0^\dagger Q_0 x_0(t) + R u(t)\Bigr].$$ -/
def costGrad (w : QuadraticWeights sys) (xi : X) (u : ℝ → U) (t0 tf t : ℝ) : U :=
  (2 : ℝ) •
    (sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - t)
        (w.G1 (sys.state1 (sys.projX1 xi) u t0 tf)))
      + sys.B1Tilde.adjoint
          (∫ r in t..tf, sys.TAdj.realOperator (r - t)
            (w.Q1 (sys.state1 (sys.projX1 xi) u t0 r)))
      - sys.B0Tilde.adjoint (w.Q0 (sys.state0 u t))
      + w.R (u t))

theorem costGrad_def (w : QuadraticWeights sys) (xi : X) (u : ℝ → U) (t0 tf t : ℝ) :
    w.costGrad xi u t0 tf t =
      (2 : ℝ) •
        (sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - t)
            (w.G1 (sys.state1 (sys.projX1 xi) u t0 tf)))
          + sys.B1Tilde.adjoint
              (∫ r in t..tf, sys.TAdj.realOperator (r - t)
                (w.Q1 (sys.state1 (sys.projX1 xi) u t0 r)))
          - sys.B0Tilde.adjoint (w.Q0 (sys.state0 u t))
          + w.R (u t)) := by rfl

/-- Reduced form of `costGrad` using `x₀(t) = -B̃₀ u(t)` and `R̃ = R + B̃₀† Q₀ B̃₀`. -/
theorem costGrad_eq_reduced (w : QuadraticWeights sys) (xi : X) (u : ℝ → U) (t0 tf t : ℝ) :
    w.costGrad xi u t0 tf t =
      (2 : ℝ) •
        (sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - t)
            (w.G1 (sys.state1 (sys.projX1 xi) u t0 tf)))
          + sys.B1Tilde.adjoint
              (∫ r in t..tf, sys.TAdj.realOperator (r - t)
                (w.Q1 (sys.state1 (sys.projX1 xi) u t0 r)))
          + w.RTilde (u t)) := by
  rw [costGrad_def, state0_def, RTilde_apply]
  simp only [map_neg, sub_neg_eq_add]
  congr 1
  abel

/-- Continuity of `t ↦ z_u(t)` on `[t₀, t_f]` whenever `u` is continuous on `[t₀, t_f]`. -/
theorem continuousOn_costGrad (w : QuadraticWeights sys) (xi : X) {u : ℝ → U}
    {t0 tf : ℝ} (ht : t0 ≤ tf) (hu : ContinuousOn u (Icc t0 tf)) :
    ContinuousOn (fun t ↦ w.costGrad xi u t0 tf t) (Icc t0 tf) := by
  have hx1 := sys.continuousOn_state1 (sys.projX1 xi) ht hu
  have hterm1 : ContinuousOn
      (fun t ↦ sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - t)
        (w.G1 (sys.state1 (sys.projX1 xi) u t0 tf)))) (Icc t0 tf) :=
    sys.B1Tilde.adjoint.continuous.comp_continuousOn <|
      sys.TAdj.continuousOn_realOperator_apply
        (continuous_const.sub continuous_id).continuousOn continuousOn_const
  have hterm2 : ContinuousOn
      (fun t ↦ sys.B1Tilde.adjoint
        (∫ r in t..tf, sys.TAdj.realOperator (r - t)
          (w.Q1 (sys.state1 (sys.projX1 xi) u t0 r)))) (Icc t0 tf) :=
    sys.B1Tilde.adjoint.continuous.comp_continuousOn <|
      sys.continuousOn_backward_duhamel ht (w.Q1.continuous.comp_continuousOn hx1)
  have hterm3 : ContinuousOn (fun t ↦ w.RTilde (u t)) (Icc t0 tf) :=
    w.RTilde.continuous.comp_continuousOn hu
  refine (((hterm1.add hterm2).add hterm3).const_smul (2 : ℝ)).congr fun t _ ↦ ?_
  exact w.costGrad_eq_reduced xi u t0 tf t

/-- Adjoint-exchange identity for the terminal term in Proposition 3.1. -/
private lemma inner_G1_stateVar1_eq_integral (w : QuadraticWeights sys) (x1f : sys.X1)
    {h : ℝ → U} {t0 tf : ℝ} (ht : t0 ≤ tf) (hh : ContinuousOn h (Icc t0 tf)) :
    ⟪x1f, w.G1 (sys.stateVar1 h t0 tf)⟫ =
      ∫ s in t0..tf,
        ⟪sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s) (w.G1 x1f)), h s⟫ := by
  have hint := sys.intervalIntegrable_semigroup_B1Tilde ht hh
  rw [stateVar1_def, ← w.adjoint_G1, ContinuousLinearMap.adjoint_inner_right, w.adjoint_G1,
    ← innerSL_apply_apply ℝ (w.G1 x1f),
    ← (innerSL ℝ (w.G1 x1f)).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    TAdj_realOperator, ContinuousLinearMap.adjoint_inner_left]

/-- Fubini / adjoint-exchange identity for the double integral in Proposition 3.1
(equation (3.8)). -/
private lemma integral_inner_Q1_stateVar1_eq (w : QuadraticWeights sys) {x1 : ℝ → sys.X1}
    {h : ℝ → U} {t0 tf : ℝ} (ht : t0 ≤ tf)
    (hx1 : ContinuousOn x1 (Icc t0 tf)) (hh : ContinuousOn h (Icc t0 tf)) :
    (∫ s in t0..tf, ⟪x1 s, w.Q1 (sys.stateVar1 h t0 s)⟫) =
      ∫ s in t0..tf,
        ⟪sys.B1Tilde.adjoint
            (∫ r in s..tf, sys.TAdj.realOperator (r - s) (w.Q1 (x1 r))),
          h s⟫ := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    ⟪w.Q1 (x1 p.1), sys.T.realOperator (p.1 - p.2) (sys.B1Tilde (h p.2))⟫
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then F p else 0
  have hF_cont : ContinuousOn F (Icc t0 tf ×ˢ Icc t0 tf) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ w.Q1 (x1 p.1)) (Icc t0 tf ×ˢ Icc t0 tf) :=
      (w.Q1.continuous.comp_continuousOn hx1).comp continuous_fst.continuousOn
        (fun _ hp ↦ hp.1)
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ sys.T.realOperator (p.1 - p.2) (sys.B1Tilde (h p.2)))
        (Icc t0 tf ×ˢ Icc t0 tf) :=
      sys.T.continuousOn_realOperator_apply
        (continuous_fst.sub continuous_snd).continuousOn
        ((sys.B1Tilde.continuous.comp_continuousOn hh).comp continuous_snd.continuousOn
          (fun _ hp ↦ hp.2))
    exact h1.inner h2
  have hF_int :
      Integrable F ((volume.restrict (Ioc t0 tf)).prod (volume.restrict (Ioc t0 tf))) := by
    rw [Measure.prod_restrict]
    exact (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hmeas_tri : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hK_int :
      Integrable K ((volume.restrict (Ioc t0 tf)).prod (volume.restrict (Ioc t0 tf))) := by
    have hK_eq : K = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} F := by
      ext p; simp [K, F, Set.indicator]
    rw [hK_eq]
    exact hF_int.indicator hmeas_tri
  have hfub :
      (∫ s in Ioc t0 tf, ∫ r in Ioc t0 tf, K (s, r)) =
      ∫ r in Ioc t0 tf, ∫ s in Ioc t0 tf, K (s, r) :=
    MeasureTheory.integral_integral_swap (f := fun s r ↦ K (s, r)) hK_int
  have hlhs :
      (∫ s in t0..tf, ⟪x1 s, w.Q1 (sys.stateVar1 h t0 s)⟫) =
      ∫ s in Ioc t0 tf, ∫ r in Ioc t0 tf, K (s, r) := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_le : t0 ≤ s := hs.1.le
    have hint := sys.intervalIntegrable_semigroup_B1Tilde hs_le
      (hh.mono (Icc_subset_Icc_right hs.2))
    have hQ1_eq : ⟪x1 s, w.Q1 (sys.stateVar1 h t0 s)⟫ =
        ⟪w.Q1 (x1 s), sys.stateVar1 h t0 s⟫ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp w.isSelfAdjoint_Q1 _ _).symm
    rw [hQ1_eq, stateVar1_def, ← innerSL_apply_apply ℝ (w.Q1 (x1 s)),
      ← (innerSL ℝ (w.Q1 (x1 s))).intervalIntegral_comp_comm hint,
      intervalIntegral.integral_of_le hs_le]
    have hsplit : Ioc t0 tf = Ioc t0 s ∪ Ioc s tf := (Ioc_union_Ioc_eq_Ioc hs_le hs.2).symm
    have hdisj : Disjoint (Ioc t0 s) (Ioc s tf) := Ioc_disjoint_Ioc_of_le le_rfl
    have hK_s : IntegrableOn (fun r ↦ K (s, r)) (Ioc t0 tf) volume := by
      have hFs : ContinuousOn (fun r ↦ F (s, r)) (Icc t0 tf) :=
        hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun r hr ↦ ⟨⟨hs_le, hs.2⟩, hr⟩
      have hFsi : IntegrableOn (fun r ↦ F (s, r)) (Ioc t0 tf) volume :=
        (hFs.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hKeq : (fun r ↦ K (s, r)) = Set.indicator (Iic s) (fun r ↦ F (s, r)) := by
        ext r; simp [K, F, Set.indicator]
      rw [hKeq]
      exact hFsi.indicator measurableSet_Iic
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hK_s.mono_set (Ioc_subset_Ioc_right hs.2))
      (hK_s.mono_set (Ioc_subset_Ioc_left hs_le))]
    have hzero : ∫ r in Ioc s tf, K (s, r) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [K, not_le.mpr hr.1]
    rw [hzero, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    simp [K, F, hr.2, innerSL_apply_apply]
  have hrhs :
      (∫ r in t0..tf,
        ⟪sys.B1Tilde.adjoint
            (∫ s in r..tf, sys.TAdj.realOperator (s - r) (w.Q1 (x1 s))),
          h r⟫) =
      ∫ r in Ioc t0 tf, ∫ s in Ioc t0 tf, K (s, r) := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr_le : r ≤ tf := hr.2
    have hcont_s : ContinuousOn
        (fun s ↦ sys.TAdj.realOperator (s - r) (w.Q1 (x1 s))) (Icc r tf) :=
      sys.TAdj.continuousOn_realOperator_apply
        (continuous_id.sub continuous_const).continuousOn
        ((w.Q1.continuous.comp_continuousOn hx1).mono (Icc_subset_Icc_left hr.1.le))
    have hint_s : IntervalIntegrable
        (fun s ↦ sys.TAdj.realOperator (s - r) (w.Q1 (x1 s))) volume r tf := by
      rw [← uIcc_of_le hr_le] at hcont_s
      exact hcont_s.intervalIntegrable
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
      ← innerSL_apply_apply ℝ (sys.B1Tilde (h r)),
      ← (innerSL ℝ (sys.B1Tilde (h r))).intervalIntegral_comp_comm hint_s,
      intervalIntegral.integral_of_le hr_le]
    have hsplit : Ioc t0 tf = Ioc t0 r ∪ Ioc r tf := (Ioc_union_Ioc_eq_Ioc hr.1.le hr_le).symm
    have hdisj : Disjoint (Ioc t0 r) (Ioc r tf) := Ioc_disjoint_Ioc_of_le le_rfl
    have hK_r : IntegrableOn (fun s ↦ K (s, r)) (Ioc t0 tf) volume := by
      have hFr : ContinuousOn (fun s ↦ F (s, r)) (Icc t0 tf) :=
        hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, ⟨hr.1.le, hr_le⟩⟩
      have hFri : IntegrableOn (fun s ↦ F (s, r)) (Ioc t0 tf) volume :=
        (hFr.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hKeq : (fun s ↦ K (s, r)) = Set.indicator (Ici r) (fun s ↦ F (s, r)) := by
        ext s; simp [K, F, Set.indicator]
      rw [hKeq]
      exact hFri.indicator measurableSet_Ici
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hK_r.mono_set (Ioc_subset_Ioc_right hr_le))
      (hK_r.mono_set (Ioc_subset_Ioc_left hr.1.le))]
    have hzero : ∫ s in Ioc t0 r, K (s, r) = 0 := by
      have hIoo : ∫ s in Ioo t0 r, K (s, r) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [K, not_le.mpr hs.2]
      rwa [← integral_Ioc_eq_integral_Ioo] at hIoo
    rw [hzero, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [K, F, hs.1.le, ↓reduceIte, innerSL_apply_apply, TAdj_realOperator,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rw [hlhs, hfub, ← hrhs]

/-- **Proposition 3.1** (`\label{proposition1}` / `\label{Th1}`, equation (3.4)):
For any continuous control `u` and continuous variation `h` on `[t₀, t_f]` (in particular for
`u ∈ 𝒰_a` and `h ∈ 𝒱_a`),
$$J(x_i, u + h; t_0, t_f) - J(x_i, u; t_0, t_f)
  = \int_{t_0}^{t_f} \langle z_u(s), h(s)\rangle_U\,ds
    + \langle \phi(h)(t_f), G \phi(h)(t_f)\rangle_X
    + \int_{t_0}^{t_f} \bigl(\langle \phi(h)(s), Q \phi(h)(s)\rangle_X
        + \langle h(s), R h(s)\rangle_U\bigr)\,ds.$$ -/
theorem cost_add_variation (w : QuadraticWeights sys) (xi : X) {u h : ℝ → U}
    {t0 tf : ℝ} (ht : t0 ≤ tf)
    (hu : ContinuousOn u (Icc t0 tf)) (hh : ContinuousOn h (Icc t0 tf)) :
    w.cost xi (u + h) t0 tf - w.cost xi u t0 tf =
      (∫ s in t0..tf, ⟪w.costGrad xi u t0 tf s, h s⟫)
      + ⟪sys.stateVar h t0 tf, w.G (sys.stateVar h t0 tf)⟫
      + ∫ s in t0..tf,
          (⟪sys.stateVar h t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪h s, w.R (h s)⟫) := by
  have hx1_cont := sys.continuousOn_state1 (sys.projX1 xi) ht hu
  have hx_cont := sys.continuousOn_state xi ht hu
  have hphi_cont := sys.continuousOn_stateVar ht hh
  have hterm :
      ⟪sys.state xi (u + h) t0 tf, w.G (sys.state xi (u + h) t0 tf)⟫ -
        ⟪sys.state xi u t0 tf, w.G (sys.state xi u t0 tf)⟫ =
      2 * ⟪sys.state xi u t0 tf, w.G (sys.stateVar h t0 tf)⟫ +
        ⟪sys.stateVar h t0 tf, w.G (sys.stateVar h t0 tf)⟫ := by
    rw [sys.state_add xi ht hu hh, map_add, inner_add_left, inner_add_right, inner_add_right]
    rw [w.inner_G_comm (sys.stateVar h t0 tf), real_inner_comm (w.G (sys.stateVar h t0 tf))]
    ring
  have hrun_pt : ∀ s ∈ Icc t0 tf,
      (⟪sys.state xi (u + h) t0 s, w.Q (sys.state xi (u + h) t0 s)⟫ +
          ⟪(u + h) s, w.R ((u + h) s)⟫) -
        (⟪sys.state xi u t0 s, w.Q (sys.state xi u t0 s)⟫ + ⟪u s, w.R (u s)⟫) =
      2 * (⟪sys.state xi u t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪u s, w.R (h s)⟫) +
        (⟪sys.stateVar h t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪h s, w.R (h s)⟫) := by
    intro s hs
    rw [sys.state_add xi hs.1 (hu.mono (Icc_subset_Icc_right hs.2))
      (hh.mono (Icc_subset_Icc_right hs.2))]
    simp only [Pi.add_apply, map_add, inner_add_left, inner_add_right]
    have hQ : ⟪sys.stateVar h t0 s, w.Q (sys.state xi u t0 s)⟫ =
        ⟪sys.state xi u t0 s, w.Q (sys.stateVar h t0 s)⟫ := by
      rw [w.inner_Q_comm, real_inner_comm]
    have hR : ⟪h s, w.R (u s)⟫ = ⟪u s, w.R (h s)⟫ := by
      rw [w.inner_R_comm, real_inner_comm]
    rw [hQ, hR]
    ring
  have hint_uh : IntervalIntegrable
      (fun s ↦ ⟪sys.state xi (u + h) t0 s, w.Q (sys.state xi (u + h) t0 s)⟫ +
        ⟪(u + h) s, w.R ((u + h) s)⟫) volume t0 tf := by
    have hcont : ContinuousOn
        (fun s ↦ ⟪sys.state xi (u + h) t0 s, w.Q (sys.state xi (u + h) t0 s)⟫ +
          ⟪(u + h) s, w.R ((u + h) s)⟫) (Icc t0 tf) :=
      ((sys.continuousOn_state xi ht (hu.add hh)).inner
        (w.Q.continuous.comp_continuousOn (sys.continuousOn_state xi ht (hu.add hh)))).add
        ((hu.add hh).inner (w.R.continuous.comp_continuousOn (hu.add hh)))
    rw [← uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hint_u : IntervalIntegrable
      (fun s ↦ ⟪sys.state xi u t0 s, w.Q (sys.state xi u t0 s)⟫ + ⟪u s, w.R (u s)⟫)
      volume t0 tf := by
    have hcont : ContinuousOn
        (fun s ↦ ⟪sys.state xi u t0 s, w.Q (sys.state xi u t0 s)⟫ + ⟪u s, w.R (u s)⟫)
        (Icc t0 tf) :=
      (hx_cont.inner (w.Q.continuous.comp_continuousOn hx_cont)).add
        (hu.inner (w.R.continuous.comp_continuousOn hu))
    rw [← uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hint_lin : IntervalIntegrable
      (fun s ↦ 2 * (⟪sys.state xi u t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪u s, w.R (h s)⟫))
      volume t0 tf := by
    have hcont : ContinuousOn
        (fun s ↦ 2 * (⟪sys.state xi u t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪u s, w.R (h s)⟫))
        (Icc t0 tf) :=
      ((hx_cont.inner (w.Q.continuous.comp_continuousOn hphi_cont)).add
        (hu.inner (w.R.continuous.comp_continuousOn hh))).const_smul (2 : ℝ)
    rw [← uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hint_quad : IntervalIntegrable
      (fun s ↦ ⟪sys.stateVar h t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪h s, w.R (h s)⟫)
      volume t0 tf := by
    have hcont : ContinuousOn
        (fun s ↦ ⟪sys.stateVar h t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪h s, w.R (h s)⟫)
        (Icc t0 tf) :=
      (hphi_cont.inner (w.Q.continuous.comp_continuousOn hphi_cont)).add
        (hh.inner (w.R.continuous.comp_continuousOn hh))
    rw [← uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hdiff :
      w.cost xi (u + h) t0 tf - w.cost xi u t0 tf =
        (2 * ⟪sys.state xi u t0 tf, w.G (sys.stateVar h t0 tf)⟫ +
          ∫ s in t0..tf,
            2 * (⟪sys.state xi u t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪u s, w.R (h s)⟫))
        + ⟪sys.stateVar h t0 tf, w.G (sys.stateVar h t0 tf)⟫
        + ∫ s in t0..tf,
            (⟪sys.stateVar h t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪h s, w.R (h s)⟫) := by
    rw [cost_def, cost_def]
    have hsub_int :
        (∫ s in t0..tf,
          (⟪sys.state xi (u + h) t0 s, w.Q (sys.state xi (u + h) t0 s)⟫ +
            ⟪(u + h) s, w.R ((u + h) s)⟫)) -
        (∫ s in t0..tf,
          (⟪sys.state xi u t0 s, w.Q (sys.state xi u t0 s)⟫ + ⟪u s, w.R (u s)⟫)) =
        (∫ s in t0..tf,
          2 * (⟪sys.state xi u t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪u s, w.R (h s)⟫)) +
        ∫ s in t0..tf,
          (⟪sys.stateVar h t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪h s, w.R (h s)⟫) := by
      rw [← intervalIntegral.integral_sub hint_uh hint_u,
        ← intervalIntegral.integral_add hint_lin hint_quad]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      exact hrun_pt s hs
    linarith [hterm, hsub_int]
  rw [hdiff]
  congr 2
  have hpx1_state : ∀ s, sys.PX1 (sys.state xi u t0 s) =
      (sys.state1 (sys.projX1 xi) u t0 s : X) := fun s ↦ by
    rw [state_def, map_add, sys.mem_X1_iff.mp (sys.state1 _ _ _ _).2]
    have h0 : sys.PX1 (sys.state0 u s : X) = 0 := by
      rw [← sys.mem_X0_iff.mp (sys.state0 u s).2]
      exact DFunLike.congr_fun sys.PX1_comp_PX0 _
    rw [h0, add_zero]
  have hpx0_state : ∀ s, sys.PX0 (sys.state xi u t0 s) = (sys.state0 u s : X) := fun s ↦ by
    rw [state_def, map_add, sys.mem_X0_iff.mp (sys.state0 u s).2]
    have h1 : sys.PX0 (sys.state1 (sys.projX1 xi) u t0 s : X) = 0 := by
      rw [← sys.mem_X1_iff.mp (sys.state1 _ _ _ _).2]
      exact DFunLike.congr_fun sys.PX0_comp_PX1 _
    rw [h1, zero_add]
  have hpx1_var : ∀ s, sys.PX1 (sys.stateVar h t0 s) = (sys.stateVar1 h t0 s : X) := fun s ↦ by
    rw [stateVar_def, map_sub, sys.mem_X1_iff.mp (sys.stateVar1 _ _ _).2]
    have h0 : sys.PX1 (sys.B0Tilde (h s) : X) = 0 := by
      rw [← sys.mem_X0_iff.mp (sys.B0Tilde (h s)).2]
      exact DFunLike.congr_fun sys.PX1_comp_PX0 _
    rw [h0, sub_zero]
  have hpx0_var : ∀ s, sys.PX0 (sys.stateVar h t0 s) = -(sys.B0Tilde (h s) : X) := fun s ↦ by
    rw [stateVar_def, map_sub, sys.mem_X0_iff.mp (sys.B0Tilde (h s)).2]
    have h1 : sys.PX0 (sys.stateVar1 h t0 s : X) = 0 := by
      rw [← sys.mem_X1_iff.mp (sys.stateVar1 _ _ _).2]
      exact DFunLike.congr_fun sys.PX0_comp_PX1 _
    rw [h1, zero_sub]
  have hG_eq : ⟪sys.state xi u t0 tf, w.G (sys.stateVar h t0 tf)⟫ =
      ∫ s in t0..tf,
        ⟪sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s)
          (w.G1 (sys.state1 (sys.projX1 xi) u t0 tf))), h s⟫ := by
    rw [w.inner_G_split, hpx1_state, hpx1_var, ← w.inner_G1]
    exact inner_G1_stateVar1_eq_integral w _ ht hh
  have hQ_split : ∀ s,
      ⟪sys.state xi u t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪u s, w.R (h s)⟫ =
      ⟪sys.state1 (sys.projX1 xi) u t0 s, w.Q1 (sys.stateVar1 h t0 s)⟫ +
        (⟪-(sys.B0Tilde.adjoint (w.Q0 (sys.state0 u s))), h s⟫ + ⟪w.R (u s), h s⟫) := fun s ↦ by
    have hB0 : ⟪sys.state0 u s, w.Q0 (-(sys.B0Tilde (h s)))⟫ =
        ⟪-(sys.B0Tilde.adjoint (w.Q0 (sys.state0 u s))), h s⟫ := by
      have hsym : ⟪sys.state0 u s, w.Q0 (sys.B0Tilde (h s))⟫ =
          ⟪w.Q0 (sys.state0 u s), sys.B0Tilde (h s)⟫ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp w.isSelfAdjoint_Q0 _ _).symm
      rw [map_neg, inner_neg_right, hsym, ← ContinuousLinearMap.adjoint_inner_left,
        inner_neg_left]
    rw [w.inner_Q_split, hpx1_state, hpx0_state, hpx1_var, hpx0_var, ← w.inner_Q1,
      show -(sys.B0Tilde (h s) : X) = ((-(sys.B0Tilde (h s)) : sys.X0) : X) from rfl,
      ← w.inner_Q0, hB0, w.inner_R_comm]
    ring
  have hint_Q1_var : IntervalIntegrable
      (fun s ↦ ⟪sys.state1 (sys.projX1 xi) u t0 s, w.Q1 (sys.stateVar1 h t0 s)⟫)
      volume t0 tf := by
    have hcont : ContinuousOn
        (fun s ↦ ⟪sys.state1 (sys.projX1 xi) u t0 s, w.Q1 (sys.stateVar1 h t0 s)⟫)
        (Icc t0 tf) :=
      hx1_cont.inner (w.Q1.continuous.comp_continuousOn (sys.continuousOn_stateVar1 ht hh))
    rw [← uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hint_B0R : IntervalIntegrable
      (fun s ↦ ⟪-(sys.B0Tilde.adjoint (w.Q0 (sys.state0 u s))), h s⟫ + ⟪w.R (u s), h s⟫)
      volume t0 tf := by
    have hcont : ContinuousOn
        (fun s ↦ ⟪-(sys.B0Tilde.adjoint (w.Q0 (sys.state0 u s))), h s⟫ + ⟪w.R (u s), h s⟫)
        (Icc t0 tf) :=
      (((sys.B0Tilde.adjoint.continuous.comp (w.Q0.continuous.comp
        sys.B0Tilde.continuous.neg)).comp_continuousOn hu).neg.inner hh).add
        ((w.R.continuous.comp_continuousOn hu).inner hh)
    rw [← uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hint_t1 : IntervalIntegrable
      (fun s ↦ ⟪sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s)
        (w.G1 (sys.state1 (sys.projX1 xi) u t0 tf))), h s⟫) volume t0 tf := by
    have hcont : ContinuousOn
        (fun s ↦ ⟪sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s)
          (w.G1 (sys.state1 (sys.projX1 xi) u t0 tf))), h s⟫) (Icc t0 tf) :=
      (sys.B1Tilde.adjoint.continuous.comp_continuousOn
        (sys.TAdj.continuousOn_realOperator_apply
          (continuous_const.sub continuous_id).continuousOn continuousOn_const)).inner hh
    rw [← uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hint_t2 : IntervalIntegrable
      (fun s ↦ ⟪sys.B1Tilde.adjoint
        (∫ r in s..tf, sys.TAdj.realOperator (r - s)
          (w.Q1 (sys.state1 (sys.projX1 xi) u t0 r))), h s⟫) volume t0 tf := by
    have hcont : ContinuousOn
        (fun s ↦ ⟪sys.B1Tilde.adjoint
          (∫ r in s..tf, sys.TAdj.realOperator (r - s)
            (w.Q1 (sys.state1 (sys.projX1 xi) u t0 r))), h s⟫) (Icc t0 tf) :=
      (sys.B1Tilde.adjoint.continuous.comp_continuousOn
        (sys.continuousOn_backward_duhamel ht
          (w.Q1.continuous.comp_continuousOn hx1_cont))).inner hh
    rw [← uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hlin_eq :
      (∫ s in t0..tf,
        2 * (⟪sys.state xi u t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪u s, w.R (h s)⟫)) =
      2 * ((∫ s in t0..tf,
              ⟪sys.B1Tilde.adjoint
                (∫ r in s..tf, sys.TAdj.realOperator (r - s)
                  (w.Q1 (sys.state1 (sys.projX1 xi) u t0 r))), h s⟫)
            + ∫ s in t0..tf,
              (⟪-(sys.B0Tilde.adjoint (w.Q0 (sys.state0 u s))), h s⟫ + ⟪w.R (u s), h s⟫)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    calc (∫ s in t0..tf,
            (⟪sys.state xi u t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪u s, w.R (h s)⟫))
        = ∫ s in t0..tf,
            (⟪sys.state1 (sys.projX1 xi) u t0 s, w.Q1 (sys.stateVar1 h t0 s)⟫ +
              (⟪-(sys.B0Tilde.adjoint (w.Q0 (sys.state0 u s))), h s⟫ + ⟪w.R (u s), h s⟫)) :=
          intervalIntegral.integral_congr fun s _ ↦ hQ_split s
      _ = (∫ s in t0..tf, ⟪sys.state1 (sys.projX1 xi) u t0 s, w.Q1 (sys.stateVar1 h t0 s)⟫) +
            ∫ s in t0..tf,
              (⟪-(sys.B0Tilde.adjoint (w.Q0 (sys.state0 u s))), h s⟫ + ⟪w.R (u s), h s⟫) :=
          intervalIntegral.integral_add hint_Q1_var hint_B0R
      _ = _ := by rw [integral_inner_Q1_stateVar1_eq w ht hx1_cont hh]
  rw [hG_eq, hlin_eq]
  have hcombine :
      2 * (∫ s in t0..tf,
            ⟪sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s)
              (w.G1 (sys.state1 (sys.projX1 xi) u t0 tf))), h s⟫) +
        2 * ((∫ s in t0..tf,
                ⟪sys.B1Tilde.adjoint
                  (∫ r in s..tf, sys.TAdj.realOperator (r - s)
                    (w.Q1 (sys.state1 (sys.projX1 xi) u t0 r))), h s⟫) +
              ∫ s in t0..tf,
                (⟪-(sys.B0Tilde.adjoint (w.Q0 (sys.state0 u s))), h s⟫ + ⟪w.R (u s), h s⟫)) =
      ∫ s in t0..tf,
        2 * (⟪sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s)
                (w.G1 (sys.state1 (sys.projX1 xi) u t0 tf))), h s⟫ +
             ⟪sys.B1Tilde.adjoint
                (∫ r in s..tf, sys.TAdj.realOperator (r - s)
                  (w.Q1 (sys.state1 (sys.projX1 xi) u t0 r))), h s⟫ +
             (⟪-(sys.B0Tilde.adjoint (w.Q0 (sys.state0 u s))), h s⟫ + ⟪w.R (u s), h s⟫)) := by
    rw [← mul_add, ← add_assoc, ← intervalIntegral.integral_add hint_t1 hint_t2,
      ← intervalIntegral.integral_add (hint_t1.add hint_t2) hint_B0R,
      ← intervalIntegral.integral_const_mul]
  rw [hcombine]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [costGrad_def, inner_smul_left]
  simp only [RCLike.conj_to_real, sub_eq_add_neg, inner_add_left]
  ring

/-- Quadratic lower bound for the variation term in Proposition 3.1. -/
theorem quadratic_variation_ge (w : QuadraticWeights sys) {h : ℝ → U} {t0 tf : ℝ}
    (ht : t0 ≤ tf) (hh : ContinuousOn h (Icc t0 tf)) :
    w.eps * (∫ s in t0..tf, ‖h s‖ ^ 2) ≤
      ⟪sys.stateVar h t0 tf, w.G (sys.stateVar h t0 tf)⟫ +
        ∫ s in t0..tf,
          (⟪sys.stateVar h t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪h s, w.R (h s)⟫) := by
  have hphi_cont := sys.continuousOn_stateVar ht hh
  have hint_lhs : IntervalIntegrable (fun s ↦ w.eps * ‖h s‖ ^ 2) volume t0 tf := by
    have hcont : ContinuousOn (fun s ↦ w.eps * ‖h s‖ ^ 2) (Icc t0 tf) :=
      ((hh.norm.pow 2).const_smul w.eps)
    rw [← uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hint_rhs : IntervalIntegrable
      (fun s ↦ ⟪sys.stateVar h t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪h s, w.R (h s)⟫)
      volume t0 tf := by
    have hcont : ContinuousOn
        (fun s ↦ ⟪sys.stateVar h t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪h s, w.R (h s)⟫)
        (Icc t0 tf) :=
      (hphi_cont.inner (w.Q.continuous.comp_continuousOn hphi_cont)).add
        (hh.inner (w.R.continuous.comp_continuousOn hh))
    rw [← uIcc_of_le ht] at hcont
    exact hcont.intervalIntegrable
  have hint_le : (∫ s in t0..tf, w.eps * ‖h s‖ ^ 2) ≤
      ∫ s in t0..tf,
        (⟪sys.stateVar h t0 s, w.Q (sys.stateVar h t0 s)⟫ + ⟪h s, w.R (h s)⟫) := by
    refine intervalIntegral.integral_mono_on ht hint_lhs hint_rhs fun s _ ↦ ?_
    linarith [w.Q_nonneg (sys.stateVar h t0 s), w.R_coercive (h s)]
  rw [intervalIntegral.integral_const_mul] at hint_le
  linarith [w.G_nonneg (sys.stateVar h t0 tf)]

omit [InnerProductSpace ℝ U] [CompleteSpace U] in
/-- Strict positivity of `∫_{t₀}^{t_f} ‖h(s)‖² ds` when `t₀ < t_f` and `h` is continuous and
not identically zero on `[t₀, t_f]`. -/
private lemma integral_norm_sq_pos_of_ne {h : ℝ → U} {t0 tf : ℝ}
    (ht : t0 < tf) (hh : ContinuousOn h (Icc t0 tf))
    (hne : ∃ s ∈ Icc t0 tf, h s ≠ 0) :
    0 < ∫ s in t0..tf, ‖h s‖ ^ 2 := by
  obtain ⟨s0, hs0, hne0⟩ := hne
  have hcont : ContinuousOn (fun s ↦ ‖h s‖ ^ 2) (Icc t0 tf) := hh.norm.pow 2
  have hpos0 : 0 < ‖h s0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne0)
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont s0 hs0) (‖h s0‖ ^ 2 / 2) (half_pos hpos0)
  let a := max t0 (s0 - δ / 2)
  let b := min tf (s0 + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨ht, by linarith [hs0.2]⟩, ⟨by linarith [hs0.1], by linarith⟩⟩
  have ha_ge : t0 ≤ a := le_max_left _ _
  have hb_le : b ≤ tf := min_le_left _ _
  have hsub_ball : ∀ s ∈ Icc a b, ‖h s0‖ ^ 2 / 2 < ‖h s‖ ^ 2 := fun s hs ↦ by
    have hdist : dist s s0 < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : s0 - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
      have h2 : s ≤ s0 + δ / 2 := hs.2.trans (min_le_right _ _)
      constructor <;> linarith
    have hval := hδ_ball ⟨ha_ge.trans hs.1, hs.2.trans hb_le⟩ hdist
    rw [Real.dist_eq, abs_lt] at hval
    linarith
  have hint_full : IntervalIntegrable (fun s ↦ ‖h s‖ ^ 2) volume t0 tf := by
    rw [← uIcc_of_le ht.le] at hcont
    exact hcont.intervalIntegrable
  have hint_sub : IntervalIntegrable (fun s ↦ ‖h s‖ ^ 2) volume a b :=
    hint_full.mono_set
      (by rw [uIcc_of_le ht.le, uIcc_of_le hab.le]; exact Icc_subset_Icc ha_ge hb_le)
  have hle1 : (∫ s in a..b, ‖h s0‖ ^ 2 / 2) ≤ ∫ s in a..b, ‖h s‖ ^ 2 :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint_sub
      fun s hs ↦ (hsub_ball s hs).le
  have hle2 : (∫ s in a..b, ‖h s‖ ^ 2) ≤ ∫ s in t0..tf, ‖h s‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le ht.le]
    exact setIntegral_mono_set
      (hint_full.1)
      (Eventually.of_forall fun s ↦ sq_nonneg _)
      (Eventually.of_forall fun s hs ↦ ⟨ha_ge.trans_lt hs.1, hs.2.trans hb_le⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle1
  have hpos_sub : 0 < (b - a) * (‖h s0‖ ^ 2 / 2) := mul_pos (sub_pos.mpr hab) (half_pos hpos0)
  linarith

/-- If a continuous control `u` satisfies `z_u(t) = 0` for all `t ∈ [t₀, t_f]`, then `u`
minimizes `J(x_i, ·; t₀, t_f)` over all continuous controls on `[t₀, t_f]`. -/
theorem cost_le_of_costGrad_eq_zero (w : QuadraticWeights sys) (xi : X) {u v : ℝ → U}
    {t0 tf : ℝ} (ht : t0 ≤ tf)
    (hu : ContinuousOn u (Icc t0 tf)) (hv : ContinuousOn v (Icc t0 tf))
    (hgrad : ∀ t ∈ Icc t0 tf, w.costGrad xi u t0 tf t = 0) :
    w.cost xi u t0 tf ≤ w.cost xi v t0 tf := by
  have hv_eq : u + (v - u) = v := by ext s; simp
  have hdiff := w.cost_add_variation xi ht hu (hv.sub hu)
  rw [hv_eq] at hdiff
  have hzero : (∫ s in t0..tf, ⟪w.costGrad xi u t0 tf s, (v - u) s⟫) = 0 := by
    calc (∫ s in t0..tf, ⟪w.costGrad xi u t0 tf s, (v - u) s⟫)
        = ∫ _ in t0..tf, (0 : ℝ) := intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht] at hs
            rw [hgrad s hs, inner_zero_left]
      _ = 0 := intervalIntegral.integral_zero
  have hquad := w.quadratic_variation_ge ht (hv.sub hu)
  have hnn : 0 ≤ w.eps * (∫ s in t0..tf, ‖(v - u) s‖ ^ 2) :=
    mul_nonneg w.eps_pos.le (intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg _)
  linarith

/-- Strict optimality when `t₀ < t_f` and `v` differs from `u` at some point of `[t₀, t_f]`. -/
theorem cost_lt_of_costGrad_eq_zero (w : QuadraticWeights sys) (xi : X) {u v : ℝ → U}
    {t0 tf : ℝ} (ht : t0 < tf)
    (hu : ContinuousOn u (Icc t0 tf)) (hv : ContinuousOn v (Icc t0 tf))
    (hgrad : ∀ t ∈ Icc t0 tf, w.costGrad xi u t0 tf t = 0)
    (hne : ∃ t ∈ Icc t0 tf, v t ≠ u t) :
    w.cost xi u t0 tf < w.cost xi v t0 tf := by
  have hv_eq : u + (v - u) = v := by ext s; simp
  have hdiff := w.cost_add_variation xi ht.le hu (hv.sub hu)
  rw [hv_eq] at hdiff
  have hzero : (∫ s in t0..tf, ⟪w.costGrad xi u t0 tf s, (v - u) s⟫) = 0 := by
    calc (∫ s in t0..tf, ⟪w.costGrad xi u t0 tf s, (v - u) s⟫)
        = ∫ _ in t0..tf, (0 : ℝ) := intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht.le] at hs
            rw [hgrad s hs, inner_zero_left]
      _ = 0 := intervalIntegral.integral_zero
  have hquad := w.quadratic_variation_ge ht.le (hv.sub hu)
  obtain ⟨t, ht_mem, hne_t⟩ := hne
  have hpos_int := integral_norm_sq_pos_of_ne ht (hv.sub hu)
    ⟨t, ht_mem, sub_ne_zero.mpr hne_t⟩
  have hpos : 0 < w.eps * (∫ s in t0..tf, ‖(v - u) s‖ ^ 2) :=
    mul_pos w.eps_pos hpos_int
  linarith

/-- Uniqueness of continuous solutions to `z_u = 0` on `[t₀, t_f]` (for all `t₀ ≤ t_f`). -/
theorem eqOn_of_costGrad_eq_zero (w : QuadraticWeights sys) (xi : X) {u₁ u₂ : ℝ → U}
    {t0 tf : ℝ} (ht : t0 ≤ tf)
    (hu₁ : ContinuousOn u₁ (Icc t0 tf)) (hu₂ : ContinuousOn u₂ (Icc t0 tf))
    (h1 : ∀ t ∈ Icc t0 tf, w.costGrad xi u₁ t0 tf t = 0)
    (h2 : ∀ t ∈ Icc t0 tf, w.costGrad xi u₂ t0 tf t = 0) :
    Set.EqOn u₁ u₂ (Icc t0 tf) := by
  rcases eq_or_lt_of_le ht with heq | hlt
  · intro t ht'
    have hteq : t = t0 := le_antisymm (ht'.2.trans heq.symm.le) ht'.1
    have htf : tf = t0 := heq.symm
    subst htf
    subst hteq
    have hz1 := h1 t ⟨le_rfl, le_rfl⟩
    have hz2 := h2 t ⟨le_rfl, le_rfl⟩
    rw [w.costGrad_eq_reduced, smul_eq_zero] at hz1 hz2
    have hz1' := hz1.resolve_left (by norm_num)
    have hz2' := hz2.resolve_left (by norm_num)
    simp only [sub_self, intervalIntegral.integral_same, map_zero, add_zero,
      state1_self] at hz1' hz2'
    have hRT : w.RTilde (u₁ t) = w.RTilde (u₂ t) := add_left_cancel (hz1'.trans hz2'.symm)
    calc u₁ t = w.RTildeInv (w.RTilde (u₁ t)) := (w.RTildeInv_RTilde_apply _).symm
      _ = w.RTildeInv (w.RTilde (u₂ t)) := congrArg w.RTildeInv hRT
      _ = u₂ t := w.RTildeInv_RTilde_apply _
  · intro t ht'
    by_contra hne
    have hlt1 := w.cost_lt_of_costGrad_eq_zero xi hlt hu₁ hu₂ h1 ⟨t, ht', Ne.symm hne⟩
    have hle2 := w.cost_le_of_costGrad_eq_zero xi hlt.le hu₂ hu₁ h2
    linarith

end QuadraticWeights

end RadialPDAE

end Papers.arxiv_2404_03766
