module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Analytic Identity Principle and Algebraic-Holomorphic Maps (`arXiv:2409.12867v1`)

This module formalizes Exercise 5.6, Exercise 5.7, and Lemma 3.3 from Vahagn Aslanyan,
*Complex solutions of polynomial equations on the unit circle* (`arXiv:2409.12867v1`),
together with explicit sharpness witnesses for the connectedness and nonzero-denominator
hypotheses. All results use only standard Lean axioms.

## Main results
- `analyticOnNhd_eqOn_zero_of_unitTorus` and `exercise_5_6_unrepaired_counterexample`:
  identity principle for holomorphic functions vanishing on a nonempty intersection with `𝕊₁^n`,
  and sharpness witness without connectedness.
- `exercise_5_7_part1`, `exercise_5_7_part2`, `lemma_3_3_part1`, `lemma_3_3_part2`, and
  `lem_3_3_part1_unrepaired_counterexample`, `lem_3_3_part2_unrepaired_counterexample`:
  holomorphic and algebraic-holomorphic map characterizations (Lemma 3.3 and Exercise 5.7) and
  sharpness witnesses.
-/

public section

namespace Papers.arxiv_2409_12867

open Filter
open scoped Topology

/-! ### Section 1: Analytic Identity Principle on `𝕊₁^n` (Exercise 5.6) -/

private lemma analyticOnNhd_ball_zero_eq_zero_of_real :
    ∀ {n : ℕ} {r : ℝ}, 0 < r → ∀ {g : (Fin n → ℂ) → ℂ},
      AnalyticOnNhd ℂ g (Metric.ball 0 r) →
      (∀ x : Fin n → ℝ, (∀ i, |x i| < r) → g (fun i ↦ (x i : ℂ)) = 0) →
      ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, g w = 0
  | 0, _, _, g, _, hreal, w, _ => by
    have hw : w = fun _ ↦ (0 : ℂ) := funext fun i ↦ Fin.elim0 i
    rw [hw]
    exact hreal (fun _ ↦ 0) Fin.elim0
  | n + 1, r, hr, g, hg, hreal, w, hw => by
    have hcons_mem : ∀ {t : ℂ} {y : Fin n → ℂ},
        t ∈ Metric.ball (0 : ℂ) r → y ∈ Metric.ball (0 : Fin n → ℂ) r →
        Fin.cons t y ∈ Metric.ball (0 : Fin (n + 1) → ℂ) r := by
      intro t y ht hy
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at hy ⊢
      refine Fin.cases ?_ (fun i ↦ hy i)
      simpa [mem_ball_zero_iff] using ht
    have hslice : ∀ (x' : Fin n → ℝ), (∀ i, |x' i| < r) →
        ∀ t ∈ Metric.ball (0 : ℂ) r, g (Fin.cons t (fun i ↦ (x' i : ℂ))) = 0 := by
      intro x' hx' t ht
      let c : Fin n → ℂ := fun i ↦ (x' i : ℂ)
      have hc : c ∈ Metric.ball (0 : Fin n → ℂ) r := by
        rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
        intro i
        simpa [c, Complex.norm_real, Real.norm_eq_abs] using hx' i
      let φ : ℂ → (Fin (n + 1) → ℂ) := fun u ↦ Fin.cons u c
      have hφ : AnalyticOnNhd ℂ φ Set.univ := by
        refine AnalyticOnNhd.pi fun j ↦ ?_
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · exact analyticOnNhd_id
        · exact analyticOnNhd_const
      have hgφ : AnalyticOnNhd ℂ (g ∘ φ) (Metric.ball 0 r) :=
        hg.comp (hφ.mono (Set.subset_univ _)) fun u hu ↦ hcons_mem hu hc
      have hcl : (0 : ℂ) ∈ closure ({u : ℂ | (g ∘ φ) u = 0} \ {0}) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ : ℝ := min (r / 2) (ε / 2)
        have hδpos : 0 < δ := lt_min (half_pos hr) (half_pos hε)
        have hδr : |δ| < r := by
          rw [abs_of_pos hδpos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
        refine ⟨(δ : ℂ), ⟨?_, Complex.ofReal_ne_zero.2 hδpos.ne'⟩, ?_⟩
        · change g (Fin.cons (δ : ℂ) c) = 0
          let v : Fin (n + 1) → ℝ := Fin.cons δ x'
          have heq : Fin.cons (δ : ℂ) c = fun j ↦ (v j : ℂ) := by
            ext j
            refine Fin.cases rfl (fun _ ↦ rfl) j
          rw [heq]
          exact hreal v (Fin.cases hδr hx')
        · simp only [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
      exact hgφ.eqOn_zero_of_preconnected_of_mem_closure
        (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) hcl ht
    have hw0 : w 0 ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at hw
      simpa [mem_ball_zero_iff] using hw 0
    have hwtail : Fin.tail w ∈ Metric.ball (0 : Fin n → ℂ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at hw ⊢
      intro i
      exact hw i.succ
    let ψ : (Fin n → ℂ) → (Fin (n + 1) → ℂ) := fun y ↦ Fin.cons (w 0) y
    have hψ : AnalyticOnNhd ℂ ψ Set.univ := by
      refine AnalyticOnNhd.pi fun j ↦ ?_
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact analyticOnNhd_const
      · exact fun y _ ↦
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt y
    have hgψ : AnalyticOnNhd ℂ (g ∘ ψ) (Metric.ball 0 r) :=
      hg.comp (hψ.mono (Set.subset_univ _)) fun y hy ↦ hcons_mem hw0 hy
    have hih := analyticOnNhd_ball_zero_eq_zero_of_real hr hgψ
      (fun x' hx' ↦ hslice x' hx' (w 0) hw0) (Fin.tail w) hwtail
    simpa [ψ, Fin.cons_self_tail] using hih

/-- Repaired Exercise 5.6 (`tori.tex:651`): a holomorphic function on a connected open set
`U ⊆ ℂ^n` vanishing on a nonempty intersection `U ∩ 𝕊₁^n` vanishes identically on `U`. -/
theorem analyticOnNhd_eqOn_zero_of_unitTorus {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hne : (U ∩ unitTorus n).Nonempty)
    (hf : AnalyticOnNhd ℂ f U) (hzero : ∀ z ∈ U ∩ unitTorus n, f z = 0) :
    ∀ z ∈ U, f z = 0 := by
  obtain ⟨z₀, hz₀U, hz₀T⟩ := hne
  rw [mem_unitTorus_iff] at hz₀T
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.1 hU_open z₀ hz₀U
  let Φ : (Fin n → ℂ) → (Fin n → ℂ) := fun θ i ↦ z₀ i * Complex.exp (θ i * Complex.I)
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦
    continuous_const.mul (Complex.continuous_exp.comp ((continuous_apply i).mul continuous_const))
  have hΦ0 : Φ 0 = z₀ := by ext i; simp [Φ]
  have hΦ_nhds : ∀ᶠ θ in 𝓝 (0 : Fin n → ℂ), Φ θ ∈ Metric.ball z₀ δ :=
    hΦ_cont.continuousAt.preimage_mem_nhds (by rw [hΦ0]; exact Metric.ball_mem_nhds z₀ hδpos)
  obtain ⟨r, hrpos, hrball⟩ := Metric.eventually_nhds_iff_ball.1 hΦ_nhds
  have hΦ_an : AnalyticOnNhd ℂ Φ Set.univ := by
    refine AnalyticOnNhd.pi fun i ↦ ?_
    have harg : AnalyticOnNhd ℂ (fun θ : Fin n → ℂ ↦ θ i * Complex.I) Set.univ :=
      fun θ _ ↦
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt θ).mul
          analyticAt_const
    exact analyticOnNhd_const.mul fun θ _ ↦
      (Complex.differentiable_exp.analyticAt _).comp (harg θ (Set.mem_univ θ))
  have hg_an : AnalyticOnNhd ℂ (f ∘ Φ) (Metric.ball 0 r) :=
    hf.comp (hΦ_an.mono (Set.subset_univ _)) fun θ hθ ↦ hδball (hrball θ hθ)
  have hreal : ∀ x : Fin n → ℝ, (∀ i, |x i| < r) → f (Φ (fun i ↦ (x i : ℂ))) = 0 := by
    intro x hx
    have hx_ball : (fun i ↦ (x i : ℂ)) ∈ Metric.ball (0 : Fin n → ℂ) r := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hrpos]
      intro i
      simpa [Complex.norm_real, Real.norm_eq_abs] using hx i
    refine hzero _ ⟨hδball (hrball _ hx_ball), mem_unitTorus_iff.2 fun i ↦ ?_⟩
    exact mul_mem_unitCircle (hz₀T i) (exp_I_mul_mem_unitCircle (x i))
  have hball0 : ∀ θ ∈ Metric.ball (0 : Fin n → ℂ) r, f (Φ θ) = 0 :=
    analyticOnNhd_ball_zero_eq_zero_of_real hrpos hg_an hreal
  let Ψ : (Fin n → ℂ) → (Fin n → ℂ) := fun w i ↦ -Complex.I * Complex.log (w i / z₀ i)
  have hΨ_cont : ContinuousAt Ψ z₀ := by
    refine continuousAt_pi.2 fun i ↦ continuousAt_const.mul ?_
    have hlog : ContinuousAt Complex.log (1 : ℂ) :=
      _root_.continuousAt_clog Complex.one_mem_slitPlane
    exact hlog.comp_of_eq (((continuous_apply i).continuousAt (x := z₀)).div_const (z₀ i))
      (div_self (ne_zero_of_mem_unitCircle (hz₀T i)))
  have hΨ0 : Ψ z₀ = 0 := by
    ext i
    simp [Ψ, ne_zero_of_mem_unitCircle (hz₀T i)]
  have hΨ_ev : ∀ᶠ w in 𝓝 z₀, Ψ w ∈ Metric.ball (0 : Fin n → ℂ) r :=
    hΨ_cont.preimage_mem_nhds (by rw [hΨ0]; exact Metric.ball_mem_nhds 0 hrpos)
  have hne_ev : ∀ᶠ w in 𝓝 z₀, ∀ i, w i ≠ 0 := by
    rw [eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually_ne (ne_zero_of_mem_unitCircle (hz₀T i))
  have hfev : f =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hΨ_ev, hne_ev] with w hwΨ hwne
    have hΦΨ : Φ (Ψ w) = w := by
      ext i
      have hdiv : w i / z₀ i ≠ 0 := div_ne_zero (hwne i) (ne_zero_of_mem_unitCircle (hz₀T i))
      have hmul :
          (-Complex.I * Complex.log (w i / z₀ i)) * Complex.I = Complex.log (w i / z₀ i) := by
        calc (-Complex.I * Complex.log (w i / z₀ i)) * Complex.I
            = -(Complex.I * Complex.I) * Complex.log (w i / z₀ i) := by ring
          _ = Complex.log (w i / z₀ i) := by simp
      dsimp [Φ, Ψ]
      rw [hmul, Complex.exp_log hdiv, mul_div_cancel₀ _ (ne_zero_of_mem_unitCircle (hz₀T i))]
    rw [← hΦΨ]
    exact hball0 (Ψ w) hwΨ
  exact fun z hz ↦ hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hz₀U hfev hz

/-- Sharpness witness for connectedness in Exercise 5.6 (`tori.tex:651`): without assuming `U` is
connected, a holomorphic function vanishing on `U ∩ 𝕊₁^n` need not vanish on `U`. -/
theorem exercise_5_6_unrepaired_counterexample :
    ∃ (U : Set (Fin 1 → ℂ)) (f : (Fin 1 → ℂ) → ℂ),
      IsOpen U ∧ (U ∩ unitTorus 1).Nonempty ∧ AnalyticOnNhd ℂ f U ∧
      (∀ z ∈ U ∩ unitTorus 1, f z = 0) ∧ ∃ z ∈ U, f z ≠ 0 := by
  classical
  let c₁ : Fin 1 → ℂ := fun _ ↦ 1
  let c₃ : Fin 1 → ℂ := fun _ ↦ 3
  let B₁ : Set (Fin 1 → ℂ) := Metric.ball c₁ (1 / 2)
  let B₃ : Set (Fin 1 → ℂ) := Metric.ball c₃ (1 / 2)
  let f : (Fin 1 → ℂ) → ℂ := fun z ↦ if z ∈ B₁ then 0 else 1
  have hdisj : ∀ w ∈ B₃, w ∉ B₁ := by
    intro w hw hw1
    have hd3 : ‖w 0 - 3‖ < 1 / 2 := by simpa [B₃, c₃, dist_eq_norm, Pi.norm_def] using hw
    have hd1 : ‖w 0 - 1‖ < 1 / 2 := by simpa [B₁, c₁, dist_eq_norm, Pi.norm_def] using hw1
    have htri : ‖(3 : ℂ) - 1‖ ≤ ‖w 0 - 3‖ + ‖w 0 - 1‖ := by
      calc ‖(3 : ℂ) - 1‖ = ‖(3 - w 0) + (w 0 - 1)‖ := by ring_nf
        _ ≤ ‖3 - w 0‖ + ‖w 0 - 1‖ := norm_add_le _ _
        _ = ‖w 0 - 3‖ + ‖w 0 - 1‖ := by rw [norm_sub_rev]
    norm_num at htri
    linarith
  refine ⟨B₁ ∪ B₃, f, Metric.isOpen_ball.union Metric.isOpen_ball, ?_, ?_, ?_, ?_⟩
  · exact ⟨c₁, Or.inl (Metric.mem_ball_self (by norm_num)),
      mem_unitTorus_iff.2 fun _ ↦ one_mem_unitCircle⟩
  · intro z hz
    rcases hz with hz1 | hz3
    · have hf1 : f =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz1) fun w hw ↦ by
          dsimp only [f]; exact ite_eq_left_iff.2 fun h ↦ absurd hw h
      exact (analyticAt_const (v := (0 : ℂ))).congr hf1.symm
    · have hf3 : f =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz3) fun w hw ↦ by
          dsimp only [f]; exact ite_eq_right_iff.2 fun h ↦ absurd h (hdisj w hw)
      exact (analyticAt_const (v := (1 : ℂ))).congr hf3.symm
  · rintro z ⟨hz1 | hz3, hzT⟩
    · dsimp only [f]; exact ite_eq_left_iff.2 fun h ↦ absurd hz1 h
    · have hnorm : ‖z 0‖ = 1 := mem_unitCircle_iff.1 ((mem_unitTorus_iff.1 hzT) 0)
      have hd3 : ‖z 0 - 3‖ < 1 / 2 := by simpa [B₃, c₃, dist_eq_norm, Pi.norm_def] using hz3
      have htri : ‖(3 : ℂ)‖ ≤ ‖z 0‖ + ‖z 0 - 3‖ := by
        calc ‖(3 : ℂ)‖ = ‖z 0 - (z 0 - 3)‖ := by ring_nf
          _ ≤ ‖z 0‖ + ‖z 0 - 3‖ := norm_sub_le _ _
      norm_num [hnorm] at htri
      linarith
  · refine ⟨c₃, Or.inr (Metric.mem_ball_self (by norm_num)), ?_⟩
    dsimp only [f]
    rw [ite_eq_right_iff.2 fun h ↦ absurd h (hdisj c₃ (Metric.mem_ball_self (by norm_num)))]
    exact one_ne_zero

/-! ### Section 2: Algebraic Holomorphic Closure, Lemma 3.3, and Exercise 5.7 -/

private def finSuccLastEquiv (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.lastCases none some
  invFun := fun o ↦ Option.elim o (Fin.last n) Fin.castSucc
  left_inv := Fin.lastCases (by simp) (fun _ ↦ by simp)
  right_inv o := by cases o <;> simp

private noncomputable def finSuccLastAlgEquiv (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ) :=
  (MvPolynomial.renameEquiv ℂ (finSuccLastEquiv n)).trans (MvPolynomial.optionEquivLeft ℂ (Fin n))

private lemma eval_eval_finSuccLastAlgEquiv {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ)
    (z : Fin n → ℂ) (w : ℂ) :
    Polynomial.eval w ((finSuccLastAlgEquiv n p).map (MvPolynomial.eval z)) =
      MvPolynomial.eval (Fin.snoc z w) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [finSuccLastAlgEquiv]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [finSuccLastAlgEquiv, finSuccLastEquiv, MvPolynomial.renameEquiv_apply]

private lemma isAlgebraicHolomorphic_comp_invTuple {n : ℕ} {h : (Fin n → ℂ) → ℂ}
    {W V : Set (Fin n → ℂ)} (hh : IsAlgebraicHolomorphic h W)
    (hVW : ∀ z ∈ V, z ∈ nonzeroTorus n ∧ invTuple z ∈ W) :
    IsAlgebraicHolomorphic (fun z ↦ h (invTuple z)) V := by
  rw [isAlgebraicHolomorphic_def] at hh ⊢
  refine ⟨fun z hz ↦ (hh.1 (invTuple z) (hVW z hz).2).comp
    (analyticOnNhd_invTuple n z (hVW z hz).1), ?_⟩
  obtain ⟨P, hP0, hP⟩ := hh.2
  let D : ℕ := P.totalDegree
  let flipDeg (d : Fin (n + 1) →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i ↦ D - d (Fin.castSucc i)) (d (Fin.last n)))
  have hd_le : ∀ d ∈ P.support, ∀ i : Fin n, d (Fin.castSucc i) ≤ D := fun d hd i ↦ by
    have hsum : (∑ j : Fin (n + 1), d j) ≤ D := by
      rw [← Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)]
      exact MvPolynomial.le_totalDegree hd
    exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (Fin.castSucc i))) hsum
  have hflip_inj : Set.InjOn flipDeg (P.support : Set (Fin (n + 1) →₀ ℕ)) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hfun : ∀ j, flipDeg d₁ j = flipDeg d₂ j := fun j ↦ congrArg (· j) heq
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [flipDeg] using hfun (Fin.last n)
    · have h1 := hd_le d₁ hd₁ i
      have h2 := hd_le d₂ hd₂ i
      have hi : D - d₁ (Fin.castSucc i) = D - d₂ (Fin.castSucc i) := by
        simpa [flipDeg] using hfun (Fin.castSucc i)
      omega
  let Q : MvPolynomial (Fin (n + 1)) ℂ :=
    ∑ d ∈ P.support, MvPolynomial.monomial (flipDeg d) (P.coeff d)
  refine ⟨Q, ?_, ?_⟩
  · obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.2 hP0
    intro hQ0
    have hcoeff : Q.coeff (flipDeg d₀) = P.coeff d₀ := by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single d₀]
      · simp
      · intro d hd hne
        split_ifs with h
        · exact absurd (hflip_inj hd hd₀ h) hne
        · rfl
      · intro hd0; exact absurd hd₀ hd0
    have hz : Q.coeff (flipDeg d₀) = 0 := by simp [hQ0]
    rw [hcoeff] at hz
    exact (MvPolynomial.mem_support_iff.1 hd₀) hz
  · intro z hz
    have hznz := mem_nonzeroTorus_iff.1 (hVW z hz).1
    have hinvW := (hVW z hz).2
    have hid : ∀ w : ℂ, MvPolynomial.eval (Fin.snoc z w) Q =
        (∏ i : Fin n, z i ^ D) * MvPolynomial.eval (Fin.snoc (invTuple z) w) P := by
      intro w
      dsimp only [Q]
      rw [map_sum]
      conv_rhs => rw [P.as_sum]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hprod1 : (∏ j : Fin (n + 1), Fin.snoc z w j ^ (flipDeg d j)) =
          (∏ i : Fin n, z i ^ (D - d (Fin.castSucc i))) * w ^ d (Fin.last n) := by
        rw [Fin.prod_univ_castSucc]; simp [flipDeg]
      have hprod2 : (∏ j : Fin (n + 1), Fin.snoc (invTuple z) w j ^ d j) =
          (∏ i : Fin n, (z i)⁻¹ ^ d (Fin.castSucc i)) * w ^ d (Fin.last n) := by
        rw [Fin.prod_univ_castSucc]; simp [invTuple_apply]
      have hpow : ∏ i : Fin n, z i ^ (D - d (Fin.castSucc i)) =
          (∏ i : Fin n, z i ^ D) * ∏ i : Fin n, (z i)⁻¹ ^ d (Fin.castSucc i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [pow_sub₀ _ (hznz i) (hd_le d hd i), inv_pow]
      rw [hprod1, hprod2, hpow]
      ring
    rw [hid (h (invTuple z)), hP (invTuple z) hinvW, mul_zero]

private lemma isAlgebraicHolomorphic_div {n : ℕ} {f₁ f₂ : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hV_open : IsOpen V) (hf₁ : IsAlgebraicHolomorphic f₁ V)
    (hf₂ : IsAlgebraicHolomorphic f₂ V) (hne : ∀ z ∈ V, f₂ z ≠ 0) :
    IsAlgebraicHolomorphic (fun z ↦ f₁ z / f₂ z) V := by
  rw [isAlgebraicHolomorphic_def] at hf₁ hf₂ ⊢
  refine ⟨hf₁.1.div hf₂.1 hne, ?_⟩
  obtain ⟨p₁, hp₁0, hp₁⟩ := hf₁.2
  obtain ⟨p₂, hp₂0, hp₂⟩ := hf₂.2
  let R := MvPolynomial (Fin n) ℂ
  let K := FractionRing R
  let P₁ : Polynomial R := finSuccLastAlgEquiv n p₁
  let P₂₀ : Polynomial R := finSuccLastAlgEquiv n p₂
  have hP₁0 : P₁ ≠ 0 := by simpa [P₁] using hp₁0
  have hP₂₀0 : P₂₀ ≠ 0 := by simpa [P₂₀] using hp₂0
  have hstrip : ∀ (m : ℕ) (P : Polynomial R), P.natDegree ≤ m → P ≠ 0 →
      (∀ z ∈ V, (P.map (MvPolynomial.eval z)).eval (f₂ z) = 0) →
      ∃ Q : Polynomial R, Q.coeff 0 ≠ 0 ∧
        ∀ z ∈ V, (Q.map (MvPolynomial.eval z)).eval (f₂ z) = 0 := by
    intro m
    induction m with
    | zero =>
      intro P hdeg hP0 hPV
      refine ⟨P, fun h0 ↦ hP0 ?_, hPV⟩
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg] at h0 ⊢
      simpa using h0
    | succ m ih =>
      intro P hdeg hP0 hPV
      by_cases hc0 : P.coeff 0 = 0
      · obtain ⟨P', hPP'⟩ := Polynomial.X_dvd_iff.2 hc0
        have hP'0 : P' ≠ 0 := fun h ↦ hP0 (by simp [hPP', h])
        have hdeg' : P'.natDegree ≤ m := by
          have hadd : P.natDegree = P'.natDegree + 1 := by
            rw [hPP', Polynomial.natDegree_X_mul hP'0]
          omega
        refine ih P' hdeg' hP'0 fun z hz ↦ ?_
        have hzero := hPV z hz
        rw [hPP', Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X]
          at hzero
        exact (mul_eq_zero.1 hzero).resolve_left (hne z hz)
      · exact ⟨P, hc0, hPV⟩
  obtain ⟨P₂', hP₂'_c0, hP₂'V⟩ := hstrip P₂₀.natDegree P₂₀ le_rfl hP₂₀0 fun z hz ↦ by
    simpa [P₂₀, eval_eval_finSuccLastAlgEquiv] using hp₂ z hz
  let Q₂ : Polynomial R := P₂'.reverse
  have hQ₂0 : Q₂ ≠ 0 := mt Polynomial.reverse_eq_zero.1 fun h ↦ hP₂'_c0 (by simp [h])
  have hQ₂V : ∀ z ∈ V, (Q₂.map (MvPolynomial.eval z)).eval (f₂ z)⁻¹ = 0 := by
    intro z hz
    have hmul : f₂ z ^ P₂'.natDegree * (Q₂.map (MvPolynomial.eval z)).eval (f₂ z)⁻¹ =
        (P₂'.map (MvPolynomial.eval z)).eval (f₂ z) := by
      rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt
          (Nat.lt_succ_of_le (Polynomial.reverse_natDegree_le P₂'))),
        Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _)),
        Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (P₂'.natDegree + 1),
          f₂ z ^ P₂'.natDegree * ((Q₂.map (MvPolynomial.eval z)).coeff i * (f₂ z)⁻¹ ^ i) =
            MvPolynomial.eval z (P₂'.coeff (P₂'.natDegree - i)) * f₂ z ^ (P₂'.natDegree - i) := by
        intro i hi
        have hilt : i ≤ P₂'.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        simp only [Polynomial.coeff_map, Q₂, Polynomial.coeff_reverse,
          Polynomial.revAt_le hilt, inv_pow]
        have hpow : f₂ z ^ P₂'.natDegree * (f₂ z ^ i)⁻¹ = f₂ z ^ (P₂'.natDegree - i) := by
          rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ (hne z hz)), ← pow_add,
            Nat.sub_add_cancel hilt]
        calc f₂ z ^ P₂'.natDegree * (MvPolynomial.eval z (P₂'.coeff (P₂'.natDegree - i)) *
              (f₂ z ^ i)⁻¹)
            = MvPolynomial.eval z (P₂'.coeff (P₂'.natDegree - i)) *
                (f₂ z ^ P₂'.natDegree * (f₂ z ^ i)⁻¹) := by ring
          _ = _ := by rw [hpow]
      rw [Finset.sum_congr rfl hterm]
      have hrefl := Finset.sum_range_reflect
        (fun i ↦ MvPolynomial.eval z (P₂'.coeff i) * f₂ z ^ i) (P₂'.natDegree + 1)
      simp only [Nat.succ_sub_succ_eq_sub, Polynomial.coeff_map] at hrefl ⊢
      exact hrefl
    have hzero := hP₂'V z hz
    rw [← hmul] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left (pow_ne_zero _ (hne z hz))
  by_cases hd₁ : P₁.natDegree = 0
  · refine ⟨(finSuccLastAlgEquiv n).symm (Polynomial.C (P₁.coeff 0)), ?_, fun z hz ↦ ?_⟩
    · intro h0
      have : Polynomial.C (P₁.coeff 0) = 0 := by simpa using congrArg (finSuccLastAlgEquiv n) h0
      exact hP₁0 (by rw [Polynomial.eq_C_of_natDegree_le_zero hd₁.le]; simpa using this)
    · rw [← eval_eval_finSuccLastAlgEquiv]
      simp only [AlgEquiv.apply_symm_apply, Polynomial.map_C, Polynomial.eval_C]
      have h1 := hp₁ z hz
      rw [← eval_eval_finSuccLastAlgEquiv] at h1
      change Polynomial.eval (f₁ z) (Polynomial.map (MvPolynomial.eval z) P₁) = 0 at h1
      rwa [Polynomial.eq_C_of_natDegree_le_zero hd₁.le, Polynomial.map_C, Polynomial.eval_C] at h1
  · by_cases hd₂ : Q₂.natDegree = 0
    · refine ⟨(finSuccLastAlgEquiv n).symm (Polynomial.C (Q₂.coeff 0)), ?_, fun z hz ↦ ?_⟩
      · intro h0
        have : Polynomial.C (Q₂.coeff 0) = 0 := by simpa using congrArg (finSuccLastAlgEquiv n) h0
        exact hQ₂0 (by rw [Polynomial.eq_C_of_natDegree_le_zero hd₂.le]; simpa using this)
      · rw [← eval_eval_finSuccLastAlgEquiv]
        simp only [AlgEquiv.apply_symm_apply, Polynomial.map_C, Polynomial.eval_C]
        have h2 := hQ₂V z hz
        rwa [Polynomial.eq_C_of_natDegree_le_zero hd₂.le, Polynomial.map_C, Polynomial.eval_C] at h2
    · let d₁ := P₁.natDegree
      let d₂ := Q₂.natDegree
      have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero hd₁
      have hd₂_pos : 0 < d₂ := Nat.pos_of_ne_zero hd₂
      let P₁K : Polynomial K := P₁.map (algebraMap R K)
      let Q₂K : Polynomial K := Q₂.map (algebraMap R K)
      have hP₁K0 : P₁K ≠ 0 :=
        (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).2 hP₁0
      have hQ₂K0 : Q₂K ≠ 0 :=
        (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).2 hQ₂0
      have hdegP₁K : P₁K.natDegree = d₁ :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) P₁
      have hdegQ₂K : Q₂K.natDegree = d₂ :=
        Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) Q₂
      let N := d₁ * d₂
      let r₁ (k : Fin (N + 1)) : Polynomial K := (Polynomial.X ^ (k : ℕ) : Polynomial K) % P₁K
      let q₁ (k : Fin (N + 1)) : Polynomial K := (Polynomial.X ^ (k : ℕ) : Polynomial K) / P₁K
      let r₂ (k : Fin (N + 1)) : Polynomial K := (Polynomial.X ^ (k : ℕ) : Polynomial K) % Q₂K
      let q₂ (k : Fin (N + 1)) : Polynomial K := (Polynomial.X ^ (k : ℕ) : Polynomial K) / Q₂K
      let v : Fin (N + 1) → (Fin d₁ × Fin d₂ → K) := fun k p ↦
        (r₁ k).coeff (p.1 : ℕ) * (r₂ k).coeff (p.2 : ℕ)
      have hnotind : ¬ LinearIndependent K v := by
        intro hli
        have hle := hli.fintype_card_le_finrank
        rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin] at hle
        omega
      rw [not_linearIndependent_iff] at hnotind
      obtain ⟨s, c, hsum, k₀, hk₀s, hk₀ne⟩ := hnotind
      let cs : Fin (N + 1) → K := fun k ↦ if k ∈ s then c k else 0
      have hcs_sum : ∑ k : Fin (N + 1), cs k • v k = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · simpa [cs] using hsum
        · intro k _ hk; simp [cs, hk]
      obtain ⟨⟨denom, hdenom_mem⟩, hden⟩ :=
        IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) (Finset.univ.image cs)
      have hc'_ex : ∀ k : Fin (N + 1), ∃ r : R, algebraMap R K r = denom • cs k :=
        fun k ↦ hden (cs k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      choose c' hc' using hc'_ex
      have hdenom_ne : denom ≠ 0 := nonZeroDivisors.ne_zero hdenom_mem
      let S : Polynomial R := ∑ k : Fin (N + 1), Polynomial.C (c' k) * Polynomial.X ^ (k : ℕ)
      have hS0 : S ≠ 0 := by
        intro h0
        have hc0 : S.coeff (k₀ : ℕ) = 0 := by simp [h0]
        have hsc : S.coeff (k₀ : ℕ) = c' k₀ := by
          dsimp only [S]
          rw [← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single k₀
            (fun k _ hk ↦ ite_eq_right_iff.2 fun h ↦ absurd (Fin.ext h.symm) hk)
            (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]
          simp
        have hmk : algebraMap R K (c' k₀) = algebraMap R K denom * cs k₀ := by
          simpa [Algebra.smul_def] using hc' k₀
        rw [hsc.symm, hc0, map_zero] at hmk
        have hdnz : (algebraMap R K denom : K) ≠ 0 :=
          (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).2 hdenom_ne
        have hcs0 : cs k₀ = 0 := (mul_eq_zero.1 hmk.symm).resolve_left hdnz
        exact hk₀ne (by simpa [cs, hk₀s] using hcs0)
      let polys (k : Fin (N + 1)) : List (Polynomial K) := [q₁ k, r₁ k, q₂ k, r₂ k]
      let sK : Finset K := Finset.univ.biUnion fun k ↦
        (polys k).toFinset.biUnion fun p ↦ p.support.image p.coeff
      have hsK : ∀ {k} {p : Polynomial K}, p ∈ polys k → ∀ j ∈ p.support, p.coeff j ∈ sK :=
        fun {k p} hp j hj ↦ Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k,
          Finset.mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, Finset.mem_image_of_mem _ hj⟩⟩
      obtain ⟨⟨D, hD_mem⟩, hdenD⟩ :=
        IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) sK
      have hfD_ex : ∀ x : K, ∃ r : R, x ∈ sK → algebraMap R K r = D • x := fun x ↦ by
        by_cases hx : x ∈ sK
        · obtain ⟨r, hr⟩ := hdenD x hx
          exact ⟨r, fun _ ↦ hr⟩
        · exact ⟨0, fun h ↦ absurd h hx⟩
      choose fD hfD using hfD_ex
      have hD_ne : D ≠ 0 := nonZeroDivisors.ne_zero hD_mem
      let clearD (p : Polynomial K) : Polynomial R :=
        ∑ j ∈ p.support, Polynomial.C (fD (p.coeff j)) * Polynomial.X ^ j
      have hclear_coeff : ∀ (p : Polynomial K), (∀ j ∈ p.support, p.coeff j ∈ sK) →
          ∀ j : ℕ, algebraMap R K ((clearD p).coeff j) = algebraMap R K D * p.coeff j := by
        intro p hp j
        dsimp only [clearD]
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        by_cases hj : j ∈ p.support
        · rw [Finset.sum_eq_single j
            (fun m _ hm ↦ ite_eq_right_iff.2 fun h ↦ absurd h.symm hm)
            (fun hj' ↦ absurd hj hj'),
            ite_eq_left_iff.2 fun h ↦ absurd rfl h]
          simpa [Algebra.smul_def] using hfD (p.coeff j) (hp j hj)
        · have h0 : ∀ m ∈ p.support, (if j = m then fD (p.coeff m) else 0) = 0 := fun m hm ↦ by
            simp [show j ≠ m from fun h ↦ hj (h ▸ hm)]
          rw [Finset.sum_eq_zero h0, map_zero, Polynomial.notMem_support_iff.1 hj, mul_zero]
      have hclear_map : ∀ (p : Polynomial K), (∀ j ∈ p.support, p.coeff j ∈ sK) →
          (clearD p).map (algebraMap R K) = Polynomial.C (algebraMap R K D) * p := fun p hp ↦ by
        ext j; simp [Polynomial.coeff_map, hclear_coeff p hp j]
      have hdiv_gen : ∀ {P : Polynomial R} {q r : Polynomial K} (k : Fin (N + 1)),
          (∀ j ∈ q.support, q.coeff j ∈ sK) → (∀ j ∈ r.support, r.coeff j ∈ sK) →
          P.map (algebraMap R K) * q + r = Polynomial.X ^ (k : ℕ) →
          Polynomial.C D * Polynomial.X ^ (k : ℕ) = P * clearD q + clearD r := by
        intro P q r k hq hr hrem
        apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, hclear_map q hq, hclear_map r hr]
        calc Polynomial.C (algebraMap R K D) * Polynomial.X ^ (k : ℕ)
            = Polynomial.C (algebraMap R K D) * (P.map (algebraMap R K) * q + r) := by rw [hrem]
          _ = P.map (algebraMap R K) * (Polynomial.C (algebraMap R K D) * q) +
                Polynomial.C (algebraMap R K D) * r := by ring
      have hdiv1 (k : Fin (N + 1)) :
          Polynomial.C D * Polynomial.X ^ (k : ℕ) = P₁ * clearD (q₁ k) + clearD (r₁ k) :=
        hdiv_gen k (hsK (k := k) (by simp [polys])) (hsK (k := k) (by simp [polys]))
          (EuclideanDomain.div_add_mod (Polynomial.X ^ (k : ℕ) : Polynomial K) P₁K)
      have hdiv2 (k : Fin (N + 1)) :
          Polynomial.C D * Polynomial.X ^ (k : ℕ) = Q₂ * clearD (q₂ k) + clearD (r₂ k) :=
        hdiv_gen k (hsK (k := k) (by simp [polys])) (hsK (k := k) (by simp [polys]))
          (EuclideanDomain.div_add_mod (Polynomial.X ^ (k : ℕ) : Polynomial K) Q₂K)
      have hlin_R : ∀ (i : Fin d₁) (j : Fin d₂),
          ∑ k : Fin (N + 1), c' k * (clearD (r₁ k)).coeff (i : ℕ) *
            (clearD (r₂ k)).coeff (j : ℕ) = 0 := by
        intro i j
        apply IsFractionRing.injective R K
        rw [map_sum, map_zero]
        have hterm : ∀ k : Fin (N + 1),
            algebraMap R K (c' k * (clearD (r₁ k)).coeff i * (clearD (r₂ k)).coeff j) =
              algebraMap R K (denom * D * D) * (cs k • v k) (i, j) := by
          intro k
          have hck : algebraMap R K (c' k) = algebraMap R K denom * cs k := by
            simpa [Algebra.smul_def] using hc' k
          rw [map_mul, map_mul, hck, hclear_coeff (r₁ k) (hsK (k := k) (by simp [polys])) i,
            hclear_coeff (r₂ k) (hsK (k := k) (by simp [polys])) j]
          simp only [map_mul, Pi.smul_apply, smul_eq_mul, v]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        have h0 : (∑ k : Fin (N + 1), cs k • v k) (i, j) = 0 := congrArg (· (i, j)) hcs_sum
        simp only [Finset.sum_apply] at h0
        rw [h0, mul_zero]
      have hmod_lt : ∀ {PK : Polynomial K} {d : ℕ}, 0 < d → PK ≠ 0 → PK.natDegree = d →
          ∀ k : Fin (N + 1), ((Polynomial.X ^ (k : ℕ) : Polynomial K) % PK).natDegree < d := by
        intro PK d hd hPK0 hdeg k
        have hlt := Polynomial.degree_mod_lt (Polynomial.X ^ (k : ℕ)) hPK0
        by_cases hmod0 : (Polynomial.X ^ (k : ℕ) : Polynomial K) % PK = 0
        · simpa [hmod0] using hd
        · rw [← hdeg]
          exact Polynomial.natDegree_lt_natDegree hmod0 hlt
      have hrem_eval : ∀ {P : Polynomial R} {q r : Polynomial K} {d : ℕ} (k : Fin (N + 1))
          {z : Fin n → ℂ} {x : ℂ}, 0 < d → r.natDegree < d →
          Polynomial.C D * Polynomial.X ^ (k : ℕ) = P * clearD q + clearD r →
          (P.map (MvPolynomial.eval z)).eval x = 0 →
          MvPolynomial.eval z D * x ^ (k : ℕ) =
            ∑ i : Fin d, MvPolynomial.eval z ((clearD r).coeff i) * x ^ (i : ℕ) := by
        intro P q r d k z x hd hr_deg hdiv hPz
        have hdeg_cl : (clearD r).natDegree < d := by
          have hcz : ∀ j, d ≤ j → (clearD r).coeff j = 0 := fun j hj ↦ by
            dsimp only [clearD]
            rw [← Polynomial.lcoeff_apply, map_sum]
            simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hm_lt : m < d := lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp _ hm) hr_deg
            simp [show j ≠ m by omega]
          by_cases h0 : clearD r = 0
          · simp [h0, hd]
          · by_contra hge
            push Not at hge
            exact Polynomial.leadingCoeff_ne_zero.2 h0 (hcz _ hge)
        have hev := congrArg (fun T : Polynomial R ↦ (T.map (MvPolynomial.eval z)).eval x) hdiv
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, hPz, zero_mul, zero_add] at hev
        rw [hev, Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt hdeg_cl),
          ← Fin.sum_univ_eq_sum_range]
        simp [Polynomial.coeff_map]
      refine ⟨(finSuccLastAlgEquiv n).symm S, fun h0 ↦ hS0 ?_, fun z₀ hz₀ ↦ ?_⟩
      · simpa using congrArg (finSuccLastAlgEquiv n) h0
      · have hprod_zero : ∀ z ∈ V, (MvPolynomial.eval z D) ^ 2 *
            ((S.map (MvPolynomial.eval z)).eval (f₁ z / f₂ z)) = 0 := by
          intro z hz
          let x := f₁ z
          let y := (f₂ z)⁻¹
          have hx_rem (k : Fin (N + 1)) : MvPolynomial.eval z D * x ^ (k : ℕ) =
              ∑ i : Fin d₁, MvPolynomial.eval z ((clearD (r₁ k)).coeff i) * x ^ (i : ℕ) :=
            hrem_eval k hd₁_pos (hmod_lt hd₁_pos hP₁K0 hdegP₁K k) (hdiv1 k)
              (by simpa [P₁, eval_eval_finSuccLastAlgEquiv] using hp₁ z hz)
          have hy_rem (k : Fin (N + 1)) : MvPolynomial.eval z D * y ^ (k : ℕ) =
              ∑ j : Fin d₂, MvPolynomial.eval z ((clearD (r₂ k)).coeff j) * y ^ (j : ℕ) :=
            hrem_eval k hd₂_pos (hmod_lt hd₂_pos hQ₂K0 hdegQ₂K k) (hdiv2 k) (hQ₂V z hz)
          calc (MvPolynomial.eval z D) ^ 2 * ((S.map (MvPolynomial.eval z)).eval (f₁ z / f₂ z))
              = ∑ k : Fin (N + 1), MvPolynomial.eval z (c' k) *
                  ((MvPolynomial.eval z D * x ^ (k : ℕ)) *
                    (MvPolynomial.eval z D * y ^ (k : ℕ))) := by
                have hevS : (S.map (MvPolynomial.eval z)).eval (f₁ z / f₂ z) =
                    ∑ k : Fin (N + 1),
                      MvPolynomial.eval z (c' k) * (f₁ z * (f₂ z)⁻¹) ^ (k : ℕ) := by
                  dsimp only [S]
                  rw [Polynomial.map_sum]
                  change (Polynomial.evalRingHom (f₁ z / f₂ z))
                    (∑ k : Fin (N + 1),
                      (Polynomial.C (c' k) * Polynomial.X ^ (k : ℕ)).map (MvPolynomial.eval z)) = _
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  simp [div_eq_mul_inv]
                rw [hevS, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by dsimp [x, y]; rw [mul_pow]; ring
            _ = ∑ k : Fin (N + 1), MvPolynomial.eval z (c' k) *
                  ((∑ i : Fin d₁, MvPolynomial.eval z ((clearD (r₁ k)).coeff i) * x ^ (i : ℕ)) *
                    (∑ j : Fin d₂, MvPolynomial.eval z ((clearD (r₂ k)).coeff j) *
                      y ^ (j : ℕ))) := by
                refine Finset.sum_congr rfl fun k _ ↦ by rw [hx_rem k, hy_rem k]
            _ = ∑ i : Fin d₁, ∑ j : Fin d₂, MvPolynomial.eval z (∑ k : Fin (N + 1),
                    c' k * (clearD (r₁ k)).coeff i * (clearD (r₂ k)).coeff j) *
                    (x ^ (i : ℕ) * y ^ (j : ℕ)) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
            _ = 0 := by
                refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
                rw [hlin_R i j, map_zero, zero_mul]
        rw [← eval_eval_finSuccLastAlgEquiv, AlgEquiv.apply_symm_apply]
        by_contra hne_val
        have hcont : ContinuousOn (fun z ↦ (S.map (MvPolynomial.eval z)).eval (f₁ z / f₂ z)) V := by
          let q := (finSuccLastAlgEquiv n).symm S
          have heq : (fun z ↦ (S.map (MvPolynomial.eval z)).eval (f₁ z / f₂ z)) =
              fun z ↦ MvPolynomial.eval (Fin.snoc z (f₁ z / f₂ z)) q := by
            ext z; rw [← eval_eval_finSuccLastAlgEquiv]; simp [q]
          rw [heq]
          refine (MvPolynomial.continuous_eval q).continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _)
          refine continuousOn_pi.2 (Fin.lastCases ?_ fun i ↦ ?_)
          · simpa using (hf₁.1.div hf₂.1 hne).continuousOn
          · simpa using (continuous_apply i).continuousOn
        obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 hV_open z₀ hz₀
        have hnz_nhds : ∀ᶠ z in 𝓝 z₀, (S.map (MvPolynomial.eval z)).eval (f₁ z / f₂ z) ≠ 0 :=
          (hcont.continuousAt (hV_open.mem_nhds hz₀)).eventually_ne hne_val
        obtain ⟨ε, hεpos, hεball⟩ := Metric.eventually_nhds_iff_ball.1 hnz_nhds
        let r := min δ ε
        have hD_zero : ∀ z ∈ Metric.ball z₀ r, MvPolynomial.eval z D = 0 := fun z hz ↦ by
          have hzV := hδsub (Metric.ball_subset_ball (min_le_left _ _) hz)
          have hne_z := hεball z (Metric.ball_subset_ball (min_le_right _ _) hz)
          exact sq_eq_zero_iff.1 ((mul_eq_zero.1 (hprod_zero z hzV)).resolve_right hne_z)
        exact hD_ne (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior
          ⟨z₀, by
            rw [Metric.isOpen_ball.interior_eq]
            exact Metric.mem_ball_self (lt_min hδpos hεpos)⟩
          hD_zero)

/-- Exercise 5.7, Part 1 (`tori.tex:653`): analytic version of Lemma 3.3(i). -/
theorem exercise_5_7_part1 {n : ℕ} {g : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hne : (U ∩ unitTorus n).Nonempty)
    (hg : AnalyticOnNhd ℂ g U) (hden : ∀ z ∈ U ∩ starSet U, conjFn g (invTuple z) ≠ 0) :
    AnalyticOnNhd ℂ (fun z ↦ g z / conjFn g (invTuple z)) (U ∩ starSet U) ∧
      (U ∩ starSet U ∩ unitTorus n).Nonempty ∧
      ∀ z ∈ U ∩ starSet U ∩ unitTorus n, g z / conjFn g (invTuple z) ∈ unitCircle := by
  have hconj : AnalyticOnNhd ℂ (fun z ↦ conjFn g (invTuple z)) (U ∩ starSet U) :=
    (analyticOnNhd_conjFn_invTuple hg).mono Set.inter_subset_right
  refine ⟨(hg.mono Set.inter_subset_left).div hconj hden, ?_, ?_⟩
  · simpa [Set.inter_assoc, ← unitTorus_inter_starSet U] using hne
  · rintro z ⟨⟨hzU, _⟩, hzT⟩
    have hz_inv : conjTuple (invTuple z) = z := by
      rw [← starTuple_eq_conjTuple_invTuple]
      exact starTuple_eq_self_of_mem_unitTorus hzT
    have hden_z : conjFn g (invTuple z) ≠ 0 := hden z ⟨hzU, by
      rw [mem_starSet_iff]
      exact ⟨unitTorus_subset_nonzeroTorus n hzT, by
        rwa [starTuple_eq_self_of_mem_unitTorus hzT]⟩⟩
    have hceq : conjFn g (invTuple z) = starRingEnd ℂ (g z) := by
      rw [conjFn_apply, hz_inv]
    rw [hceq] at hden_z ⊢
    rw [mem_unitCircle_iff, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.2 (star_ne_zero.1 hden_z))]

/-- Exercise 5.7, Part 2 (`tori.tex:653`): repaired analytic version of Lemma 3.3(ii) requiring
`IsPreconnected (U ∩ U*)`. -/
theorem exercise_5_7_part2 {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected (U ∩ starSet U))
    (hne : (U ∩ unitTorus n).Nonempty) (hf : AnalyticOnNhd ℂ f U)
    (hunit : ∀ z ∈ U ∩ unitTorus n, f z ∈ unitCircle) :
    ∀ z ∈ U ∩ starSet U,
      f z * conjFn f (invTuple z) = 1 ∧ f z ^ 2 = f z / conjFn f (invTuple z) := by
  have hV_open : IsOpen (U ∩ starSet U) := hU_open.inter (isOpen_starSet hU_open)
  have hV_ne : ((U ∩ starSet U) ∩ unitTorus n).Nonempty := by
    simpa [← unitTorus_inter_starSet U] using hne
  have hprod_an : AnalyticOnNhd ℂ (fun z ↦ f z * conjFn f (invTuple z) - 1) (U ∩ starSet U) :=
    ((hf.mono Set.inter_subset_left).mul
      ((analyticOnNhd_conjFn_invTuple hf).mono Set.inter_subset_right)).sub
      analyticOnNhd_const
  have hprod_zero : ∀ z ∈ (U ∩ starSet U) ∩ unitTorus n, f z * conjFn f (invTuple z) - 1 = 0 := by
    rintro z ⟨⟨hzU, _⟩, hzT⟩
    have hz_inv : conjTuple (invTuple z) = z := by
      rw [← starTuple_eq_conjTuple_invTuple]
      exact starTuple_eq_self_of_mem_unitTorus hzT
    have hmul : f z * starRingEnd ℂ (f z) = 1 :=
      mem_unitCircle_iff_mul_star_eq_one.1 (hunit z ⟨hzU, hzT⟩)
    rw [conjFn_apply, hz_inv, hmul, sub_self]
  have hid := analyticOnNhd_eqOn_zero_of_unitTorus hV_open hU_conn hV_ne hprod_an hprod_zero
  intro z hz
  have hmul1 : f z * conjFn f (invTuple z) = 1 := sub_eq_zero.1 (hid z hz)
  refine ⟨hmul1, ?_⟩
  have hinv_eq : (conjFn f (invTuple z))⁻¹ = f z := inv_eq_of_mul_eq_one_left hmul1
  rw [div_eq_mul_inv, hinv_eq, sq]

/-- Repaired Lemma 3.3, Part 1 (`tori.tex:482-484`). -/
theorem lemma_3_3_part1 {n : ℕ} {g : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hg : IsAlgebraicHolomorphic g U) (hU_open : IsOpen U) (hne : (U ∩ unitTorus n).Nonempty)
    (hden : ∀ z ∈ U ∩ starSet U, conjFn g (invTuple z) ≠ 0) :
    IsAlgebraicHolomorphic (fun z ↦ g z / conjFn g (invTuple z)) (U ∩ starSet U) ∧
      (U ∩ starSet U ∩ unitTorus n).Nonempty ∧
      ∀ z ∈ U ∩ starSet U ∩ unitTorus n, g z / conjFn g (invTuple z) ∈ unitCircle := by
  have hV_open : IsOpen (U ∩ starSet U) := hU_open.inter (isOpen_starSet hU_open)
  have hconj_alg : IsAlgebraicHolomorphic (fun z ↦ conjFn g (invTuple z)) (U ∩ starSet U) := by
    refine isAlgebraicHolomorphic_comp_invTuple (isAlgebraicHolomorphic_conjFn hg) ?_
    rintro z ⟨_, hzS⟩
    rw [mem_starSet_iff] at hzS
    refine ⟨hzS.1, ?_⟩
    rw [mem_conjSet_iff, ← starTuple_eq_conjTuple_invTuple]
    exact hzS.2
  have hdiv : IsAlgebraicHolomorphic (fun z ↦ g z / conjFn g (invTuple z)) (U ∩ starSet U) :=
    isAlgebraicHolomorphic_div hV_open (hg.mono Set.inter_subset_left) hconj_alg hden
  rw [isAlgebraicHolomorphic_def] at hg
  exact ⟨hdiv, (exercise_5_7_part1 hne hg.1 hden).2⟩

/-- Repaired Lemma 3.3, Part 2 (`tori.tex:482-484`) requiring `IsPreconnected (U ∩ U*)`. -/
theorem lemma_3_3_part2 {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : IsAlgebraicHolomorphic f U) (hU_open : IsOpen U)
    (hU_conn : IsPreconnected (U ∩ starSet U))
    (hne : (U ∩ unitTorus n).Nonempty) (hunit : ∀ z ∈ U ∩ unitTorus n, f z ∈ unitCircle) :
    ∀ z ∈ U ∩ starSet U,
      f z * conjFn f (invTuple z) = 1 ∧ f z ^ 2 = f z / conjFn f (invTuple z) := by
  rw [isAlgebraicHolomorphic_def] at hf
  exact exercise_5_7_part2 hU_open hU_conn hne hf.1 hunit

/-- Sharpness witness for the nonzero-denominator guard in Lemma 3.3, Part 1 (`tori.tex:482-484`):
under totalized division `z / 0 = 0`, without excluding zeros of `ḡ(z⁻¹)` on `U ∩ U*`, the ratio
`g(z) / ḡ(z⁻¹)` evaluates to `0 ∉ 𝕊₁` at points of `U ∩ U* ∩ 𝕊₁^n` where `g` vanishes. -/
theorem lem_3_3_part1_unrepaired_counterexample :
    ∃ (U : Set (Fin 1 → ℂ)) (g : (Fin 1 → ℂ) → ℂ),
      IsOpen U ∧ U ⊆ nonzeroTorus 1 ∧ IsAlgebraicHolomorphic g U ∧
      (U ∩ unitTorus 1).Nonempty ∧
      ∃ z ∈ U ∩ starSet U ∩ unitTorus 1,
        conjFn g (invTuple z) = 0 ∧ g z / conjFn g (invTuple z) ∉ unitCircle := by
  let c₁ : Fin 1 → ℂ := fun _ ↦ 1
  let U : Set (Fin 1 → ℂ) := Metric.ball c₁ (1 / 2)
  let g : (Fin 1 → ℂ) → ℂ := fun z ↦ z 0 - 1
  refine ⟨U, g, Metric.isOpen_ball, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_nonzeroTorus_iff]
    intro i
    fin_cases i
    have hd : ‖z 0 - 1‖ < 1 / 2 := by simpa [U, c₁, dist_eq_norm, Pi.norm_def] using hz
    intro h0
    change z 0 = 0 at h0
    rw [h0, zero_sub, norm_neg, norm_one] at hd
    norm_num at hd
  · rw [isAlgebraicHolomorphic_def]
    refine ⟨fun z _ ↦ ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ)
        0).analyticAt z).sub analyticAt_const,
      MvPolynomial.X 1 - (MvPolynomial.X 0 - 1), ?_, fun z _ ↦ ?_⟩
    · intro h0
      have hc := congrArg (MvPolynomial.eval (Fin.snoc c₁ 3)) h0
      have h0' : (0 : Fin 2) = Fin.castSucc 0 := rfl
      have h1' : (1 : Fin 2) = Fin.last 1 := rfl
      rw [h0', h1'] at hc
      simp only [map_zero, map_sub, map_one, MvPolynomial.eval_X, Fin.snoc_castSucc,
        Fin.snoc_last] at hc
      have h0val : c₁ 0 = 1 := rfl
      rw [h0val] at hc
      norm_num at hc
    · have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
      have h1 : (1 : Fin 2) = Fin.last 1 := rfl
      rw [h0, h1]
      simp only [map_sub, map_one, MvPolynomial.eval_X, Fin.snoc_castSucc, Fin.snoc_last, g]
      ring
  · exact ⟨c₁, Metric.mem_ball_self (by norm_num), mem_unitTorus_iff.2 fun _ ↦ one_mem_unitCircle⟩
  · refine ⟨c₁, ⟨⟨Metric.mem_ball_self (by norm_num), ?_⟩,
      mem_unitTorus_iff.2 fun _ ↦ one_mem_unitCircle⟩, ?_, ?_⟩
    · rw [mem_starSet_iff]
      refine ⟨mem_nonzeroTorus_iff.2 fun _ ↦ one_ne_zero, ?_⟩
      have hstar : starTuple c₁ = c₁ := by ext i; rw [starTuple_apply]; simp [c₁]
      rw [hstar]
      exact Metric.mem_ball_self (by norm_num)
    · simp [g, conjFn_apply, c₁]
    · simp [g, conjFn_apply, c₁]

/-- Sharpness witness for connectedness in Lemma 3.3, Part 2 (`tori.tex:482-484`): without
`IsPreconnected (U ∩ U*)`, an algebraic holomorphic function mapping `U ∩ 𝕊₁^n` to `𝕊₁` need not
satisfy `f^2 = f / f̄(z⁻¹)` on components of `U ∩ U*` disjoint from `𝕊₁^n`. -/
theorem lem_3_3_part2_unrepaired_counterexample :
    ∃ (U : Set (Fin 1 → ℂ)) (f : (Fin 1 → ℂ) → ℂ),
      IsOpen U ∧ U ⊆ nonzeroTorus 1 ∧ IsAlgebraicHolomorphic f U ∧
      (U ∩ unitTorus 1).Nonempty ∧ (∀ z ∈ U ∩ unitTorus 1, f z ∈ unitCircle) ∧
      ∃ z ∈ U ∩ starSet U, f z ^ 2 ≠ f z / conjFn f (invTuple z) := by
  classical
  let c₁ : Fin 1 → ℂ := fun _ ↦ 1
  let c₃ : Fin 1 → ℂ := fun _ ↦ 3
  let B₁ : Set (Fin 1 → ℂ) := Metric.ball c₁ (1 / 2)
  let B₃ : Set (Fin 1 → ℂ) := Metric.ball c₃ (1 / 2)
  let U : Set (Fin 1 → ℂ) := B₁ ∪ B₃ ∪ starSet B₃
  let f : (Fin 1 → ℂ) → ℂ := fun z ↦ if z ∈ B₁ then 1 else 2
  have hB1 : ∀ z, z ∈ B₁ → ‖z 0 - 1‖ < 1 / 2 := fun z hz ↦ by
    simpa [B₁, c₁, dist_eq_norm, Pi.norm_def] using hz
  have hB3 : ∀ z, z ∈ B₃ → ‖z 0 - 3‖ < 1 / 2 := fun z hz ↦ by
    simpa [B₃, c₃, dist_eq_norm, Pi.norm_def] using hz
  have hB₁_disj : ∀ z, z ∈ B₃ ∪ starSet B₃ → z ∉ B₁ := by
    intro z hz hz1
    have hd1 := hB1 z hz1
    rcases hz with hz3 | hzS
    · have hd3 := hB3 z hz3
      have htri : ‖(3 : ℂ) - 1‖ ≤ ‖z 0 - 3‖ + ‖z 0 - 1‖ := by
        calc ‖(3 : ℂ) - 1‖ = ‖(3 - z 0) + (z 0 - 1)‖ := by ring_nf
          _ ≤ ‖3 - z 0‖ + ‖z 0 - 1‖ := norm_add_le _ _
          _ = ‖z 0 - 3‖ + ‖z 0 - 1‖ := by rw [norm_sub_rev]
      norm_num at htri
      linarith
    · rw [mem_starSet_iff] at hzS
      have hznz := (mem_nonzeroTorus_iff.1 hzS.1) 0
      have hd3 := hB3 (starTuple z) hzS.2
      rw [starTuple_apply] at hd3
      have hnorm_inv : (5 / 2 : ℝ) < ‖z 0‖⁻¹ := by
        have htri : ‖(3 : ℂ)‖ ≤ ‖(starRingEnd ℂ (z 0))⁻¹‖ + ‖(starRingEnd ℂ (z 0))⁻¹ - 3‖ := by
          calc ‖(3 : ℂ)‖ = ‖(starRingEnd ℂ (z 0))⁻¹ - ((starRingEnd ℂ (z 0))⁻¹ - 3)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        simp only [norm_inv, Complex.norm_conj, Complex.norm_ofNat] at htri
        linarith
      have hnorm_z : ‖z 0‖ < 2 / 5 := by
        have hpos : 0 < ‖z 0‖ := norm_pos_iff.2 hznz
        have hlt : ‖z 0‖ < (5 / 2 : ℝ)⁻¹ := (lt_inv_comm₀ hpos (by norm_num)).2 hnorm_inv
        norm_num at hlt
        exact hlt
      have htri : ‖(1 : ℂ)‖ ≤ ‖z 0‖ + ‖z 0 - 1‖ := by
        calc ‖(1 : ℂ)‖ = ‖z 0 - (z 0 - 1)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      norm_num at htri
      linarith
  refine ⟨U, f, (Metric.isOpen_ball.union Metric.isOpen_ball).union
    (isOpen_starSet Metric.isOpen_ball), ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_nonzeroTorus_iff]
    intro i
    fin_cases i
    rcases hz with (hz1 | hz3) | hzS
    · have hd1 := hB1 z hz1; intro h0; change z 0 = 0 at h0; rw [h0] at hd1; norm_num at hd1
    · have hd3 := hB3 z hz3; intro h0; change z 0 = 0 at h0; rw [h0] at hd3; norm_num at hd3
    · exact (mem_nonzeroTorus_iff.1 (mem_starSet_iff.1 hzS).1) 0
  · rw [isAlgebraicHolomorphic_def]
    refine ⟨?_, (MvPolynomial.X 1 - 1) * (MvPolynomial.X 1 - 2), ?_, fun z _ ↦ ?_⟩
    · intro z hz
      rcases hz with (hz1 | hz3) | hzS
      · exact (analyticAt_const (v := (1 : ℂ))).congr
          (Filter.EventuallyEq.symm (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz1)
            fun w hw ↦ by dsimp only [f]; exact ite_eq_left_iff.2 fun h ↦ absurd hw h))
      · exact (analyticAt_const (v := (2 : ℂ))).congr
          (Filter.EventuallyEq.symm (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz3)
            fun w hw ↦ by
              dsimp only [f]; exact ite_eq_right_iff.2 fun h ↦ absurd h (hB₁_disj w (Or.inl hw))))
      · exact (analyticAt_const (v := (2 : ℂ))).congr
          (Filter.EventuallyEq.symm
            (Filter.eventually_of_mem ((isOpen_starSet Metric.isOpen_ball).mem_nhds hzS)
              fun w hw ↦ by
                dsimp only [f]; exact ite_eq_right_iff.2 fun h ↦ absurd h (hB₁_disj w (Or.inr hw))))
    · have h1 : (1 : Fin 2) = Fin.last 1 := rfl
      intro h0
      have hc := congrArg (MvPolynomial.eval (Fin.snoc c₁ 3)) h0
      rw [h1] at hc
      simp only [map_zero, map_mul, map_sub, MvPolynomial.eval_X, map_one, map_ofNat,
        Fin.snoc_last] at hc
      norm_num at hc
    · have h1 : (1 : Fin 2) = Fin.last 1 := rfl
      rw [h1]
      dsimp only [f]
      split_ifs <;>
        simp only [map_mul, map_sub, MvPolynomial.eval_X, map_one, map_ofNat, Fin.snoc_last] <;>
        norm_num
  · exact ⟨c₁, Or.inl (Or.inl (Metric.mem_ball_self (by norm_num))),
      mem_unitTorus_iff.2 fun _ ↦ one_mem_unitCircle⟩
  · rintro z ⟨(hz1 | hz3) | hzS, hzT⟩
    · dsimp only [f]
      rw [ite_eq_left_iff.2 fun h ↦ absurd hz1 h]
      exact one_mem_unitCircle
    · have hnorm : ‖z 0‖ = 1 := mem_unitCircle_iff.1 ((mem_unitTorus_iff.1 hzT) 0)
      have hd3 := hB3 z hz3
      have htri : ‖(3 : ℂ)‖ ≤ ‖z 0‖ + ‖z 0 - 3‖ := by
        calc ‖(3 : ℂ)‖ = ‖z 0 - (z 0 - 3)‖ := by ring_nf
          _ ≤ ‖z 0‖ + ‖z 0 - 3‖ := norm_sub_le _ _
      norm_num [hnorm] at htri; linarith
    · rw [mem_starSet_iff] at hzS
      have hnorm : ‖(starRingEnd ℂ (z 0))⁻¹‖ = 1 := by
        simp [mem_unitCircle_iff.1 ((mem_unitTorus_iff.1 hzT) 0)]
      have hd3 := hB3 (starTuple z) hzS.2
      rw [starTuple_apply] at hd3
      have htri : ‖(3 : ℂ)‖ ≤ ‖(starRingEnd ℂ (z 0))⁻¹‖ + ‖(starRingEnd ℂ (z 0))⁻¹ - 3‖ := by
        calc ‖(3 : ℂ)‖ = ‖(starRingEnd ℂ (z 0))⁻¹ - ((starRingEnd ℂ (z 0))⁻¹ - 3)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      norm_num [hnorm] at htri; linarith
  · have hstar_mem : starTuple c₃ ∈ starSet B₃ := by
      rw [mem_starSet_iff]
      refine ⟨mem_nonzeroTorus_iff.2 fun _ ↦ by simp [starTuple_apply, c₃], ?_⟩
      rw [starTuple_starTuple]
      exact Metric.mem_ball_self (by norm_num)
    refine ⟨c₃, ⟨Or.inl (Or.inr (Metric.mem_ball_self (by norm_num))), ?_⟩, ?_⟩
    · rw [mem_starSet_iff]
      exact ⟨mem_nonzeroTorus_iff.2 fun _ ↦ by norm_num [c₃], Or.inr hstar_mem⟩
    · have hc3_not : c₃ ∉ B₁ := hB₁_disj c₃ (Or.inl (Metric.mem_ball_self (by norm_num)))
      have hstar_c3 : conjTuple (invTuple c₃) = starTuple c₃ :=
        (starTuple_eq_conjTuple_invTuple c₃).symm
      have hstar_not : starTuple c₃ ∉ B₁ := hB₁_disj (starTuple c₃) (Or.inr hstar_mem)
      rw [conjFn_apply, hstar_c3]
      dsimp only [f]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hc3_not,
        ite_eq_right_iff.2 fun h ↦ absurd h hstar_not]
      simp only [map_ofNat]
      norm_num

end Papers.arxiv_2409_12867

end
