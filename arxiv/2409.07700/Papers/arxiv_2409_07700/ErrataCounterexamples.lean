module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. J. van Wijk, Samuel Coogan, Tamas
   G. Molnar, Manoranjan Majji, Kerianne L. Hobbs, "Disturbance-Robust Backup Control Barrier
   Functions: Safety Under Uncertain Dynamics", arXiv:2409.07700 (v1),
   https://arxiv.org/abs/2409.07700v1, DOI: https://doi.org/10.1109/LCSYS.2024.3514998. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07700.Defs
public import Papers.arxiv_2409_07700.Preliminaries
public import Papers.arxiv_2409_07700.DisturbanceRobustness

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Formal Counterexamples for Errata in `arXiv:2409.07700v1`

Constructs explicit, self-contained counterexamples on canonical Euclidean carriers
(`EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)`) demonstrating the three source
discrepancies documented in `README.md#formalization-notes`:

1. **Non-autonomous flow semigroup failure & non-invariance of fixed-disturbance
   $\mathcal{C}_{\mathrm{D}}$ (`sections/04_DisturbanceRobustness.tex`, `\label{lemma: cd_inv}`
   and `\label{thm: controlInv_cd}`)**: even when $\mathcal{C}_{\mathrm{B}} \subseteq
   \mathcal{C}_{\mathrm{S}}$ is robustly forward invariant under all piecewise-continuous
   disturbances `‖d t‖ ≤ ξ`, a time-varying piecewise-continuous disturbance violates the
   autonomous semigroup identity $\phi^d_{\mathrm{b}}(\tau + \vartheta, x) =
   \phi^d_{\mathrm{b}}(\tau, \phi^d_{\mathrm{b}}(\vartheta, x))$ assumed in `\label{lemma: cd_inv}`,
   and $\mathcal{C}_{\mathrm{D}}$ defined for a fixed disturbance signal fails to be robustly
   invariant across admissible disturbances.
2. **Degenerate boundary gradient failure in Theorem 3
(`sections/04_DisturbanceRobustness.tex`)**: without a boundary regularity condition ($\nabla h
\neq 0$ on
   $\partial \mathcal{C}_{\mathrm{I}}$) or the neighborhood CBF hypothesis of
   `mainResult_tightenedBackupSet_forwardInvariant`, a system can satisfy `\label{eq:
   mainthmConstraints}` at every point of $\mathcal{C}_{\mathrm{I}} = \{0\}$ while its unique
   trajectory exits $\mathcal{C}_{\mathrm{I}}$ immediately for all `t > 0`.
3. **Non-invariance of the unshifted double-integrator backup set $\mathcal{C}_{\mathrm{B}}$
   (`sections/05_NumericalExamples.tex`, eq. (27))**: under matched disturbance bound `ξ ∈ (0, 1)`
   (including `ξ = 0.08`), the unshifted set `{-x₁ ≥ 0, -x₂ ≥ 0}` is not forward invariant under
   the backup controller `u_b = -1`, whereas shifting the velocity threshold to `-x₂ ≥ ξ`
   restores robust backup invariance.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_07700

/-! ## Private Euclidean Vector Helpers -/

section Helpers

private abbrev E₁ := EuclideanSpace ℝ (Fin 1)
private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private noncomputable def vec1 (r : ℝ) : E₁ := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

@[simp]
private lemma vec1_apply (r : ℝ) (i : Fin 1) : vec1 r i = r := rfl

private lemma vec1_zero : vec1 0 = 0 := by ext i; rfl

private lemma vec1_smul (c a : ℝ) : vec1 (c * a) = c • vec1 a := by ext i; rfl

private lemma norm_vec1 (r : ℝ) : ‖vec1 r‖ = |r| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma abs_apply_le_norm_E₁ (x : E₁) (i : Fin 1) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma continuous_vec1 {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (fun t ↦ vec1 (u t)) := by
  have heq : (fun t ↦ vec1 (u t)) = fun t ↦ u t • vec1 1 := by ext t i; simp
  exact heq ▸ hu.smul continuous_const

private lemma hasDerivAt_vec1 {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ vec1 (u s)) (vec1 u') t := by
  have heq : (fun s ↦ vec1 (u s)) = fun s ↦ u s • vec1 1 := by ext s i; simp
  rw [heq, show vec1 u' = u' • vec1 1 by simp [← vec1_smul]]
  exact hu.smul_const (vec1 1)

private noncomputable def vec2 (a b : ℝ) : E₂ :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

@[simp]
private lemma vec2_zero_idx (a b : ℝ) : vec2 a b 0 = a := rfl

@[simp]
private lemma vec2_one_idx (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma vec2_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl

private lemma vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 (a₁ + a₂) (b₁ + b₂) = vec2 a₁ b₁ + vec2 a₂ b₂ := by
  ext i; fin_cases i <;> rfl

private lemma vec2_smul (c a b : ℝ) : vec2 (c * a) (c * b) = c • vec2 a b := by
  ext i; fin_cases i <;> rfl

private lemma norm_vec2_fst (r : ℝ) : ‖vec2 r 0‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]

private lemma abs_apply_le_norm_E₂ (x : E₂) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma continuous_vec2 {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t ↦ vec2 (u t) (v t)) := by
  have heq : (fun t ↦ vec2 (u t) (v t)) = fun t ↦ u t • vec2 1 0 + v t • vec2 0 1 := by
    ext t i; fin_cases i <;> simp
  exact heq ▸ (hu.smul continuous_const).add (hv.smul continuous_const)

private lemma hasDerivAt_vec2 {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ vec2 (u s) (v s)) (vec2 u' v') t := by
  have heq : (fun s ↦ vec2 (u s) (v s)) = fun s ↦ u s • vec2 1 0 + v s • vec2 0 1 := by
    ext s i; fin_cases i <;> simp
  have hder : vec2 u' v' = u' • vec2 1 0 + v' • vec2 0 1 := by
    ext i; fin_cases i <;> simp
  rw [heq, hder]
  exact (hu.smul_const (vec2 1 0)).add (hv.smul_const (vec2 0 1))

private lemma scalar_nonneg_of_Ioo_deriv_nonneg {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hnonneg : ∀ s ∈ Ioo a b, 0 ≤ g' s) : ∀ t ∈ Icc a b, 0 ≤ g t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · exact hga
  · by_contra hneg; push Not at hneg
    have hg_cc : ContinuousOn g (Icc a t) := hg.mono (Icc_subset_Icc_right ht.2)
    set tstar : ℝ := sSup {s ∈ Icc a t | 0 ≤ g s}
    have hmem : tstar ∈ {s ∈ Icc a t | 0 ≤ g s} :=
      (hg_cc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
        ⟨a, ⟨le_rfl, hat.le⟩, hga⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
    have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by linarith [heq ▸ hmem.2]
    have hgt_le : ∀ u ∈ Ioo tstar t, g u ≤ g t := fun u hu ↦ by
      have hg_ut : ContinuousOn g (Icc u t) :=
        hg.mono fun r hr ↦ ⟨hmem.1.1.trans (hu.1.le.trans hr.1), hr.2.trans ht.2⟩
      have hsub : Ico u t ⊆ Ioo a b := fun s hs ↦
        ⟨lt_of_le_of_lt hmem.1.1 (hu.1.trans_le hs.1), lt_of_lt_of_le hs.2 ht.2⟩
      have hle := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc
        (a := u) (b := t) (g := fun r ↦ g r - g u) (g' := g')
        (hg_ut.sub continuousOn_const) (by simp)
        (fun s hs ↦ ((hgd s (hsub hs)).sub_const (g u)).hasDerivWithinAt)
        (fun s hs _ ↦ hnonneg s (hsub hs)) t ⟨hu.2.le, le_rfl⟩
      linarith
    have _ : (𝓝[Ioo tstar t] tstar).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hlt]; infer_instance
    have hcr : ContinuousWithinAt g (Ioo tstar t) tstar :=
      (hg_cc tstar hmem.1).mono fun _ hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2.le⟩
    linarith [le_of_tendsto hcr (eventually_nhdsWithin_of_forall hgt_le), hmem.2]

private lemma scalar_nonneg_of_piecewise_deriv_nonneg {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg_cont : ContinuousOn g (Icc a b)) (hga : 0 ≤ g a)
    (s : Finset ℝ) (hgd : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt g (g' t) t)
    (hnonneg : ∀ t ∈ Ioo a b, t ∉ s → 0 ≤ g' t) :
    ∀ t ∈ Icc a b, 0 ≤ g t := by
  classical
  have hind : ∀ (n : ℕ) {u w : ℝ}, u ≤ w → ContinuousOn g (Icc u w) → 0 ≤ g u →
      (s.filter (· ∈ Ioo u w)).card ≤ n →
      (∀ t ∈ Ioo u w, t ∉ s → HasDerivAt g (g' t) t) →
      (∀ t ∈ Ioo u w, t ∉ s → 0 ≤ g' t) → ∀ t ∈ Icc u w, 0 ≤ g t := by
    intro n; induction n with
    | zero =>
      intro u w _ hcont hgu hcard hderiv hder_nn
      have hnot_all : ∀ r ∈ Ioo u w, r ∉ s := fun r hr hrs ↦
        (Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hrs, hr⟩⟩).not_ge hcard
      exact scalar_nonneg_of_Ioo_deriv_nonneg hcont hgu
        (fun r hr ↦ hderiv r hr (hnot_all r hr)) (fun r hr ↦ hder_nn r hr (hnot_all r hr))
    | succ n ih =>
      intro u w huw hcont hgu hcard hderiv hder_nn t ht
      by_cases hemp : (s.filter (· ∈ Ioo u w)).Nonempty
      · obtain ⟨c, hc⟩ := hemp; have hmem_f := hc; rw [Finset.mem_filter] at hc
        have hcard_sub : ∀ {p q : ℝ}, u ≤ p → q ≤ w → (q ≤ c ∨ c ≤ p) →
            (s.filter (· ∈ Ioo p q)).card ≤ n := fun {p q} hup hqw hor ↦ by
          have h1 := Finset.card_le_card (s := s.filter (· ∈ Ioo p q))
            (t := (s.filter (· ∈ Ioo u w)).erase c) fun r hr ↦ by
              rw [Finset.mem_filter] at hr
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
                ⟨hr.1, hup.trans_lt hr.2.1, hr.2.2.trans_le hqw⟩⟩
              rcases hor with hqc | hcp
              · exact (hr.2.2.trans_le hqc).ne
              · exact (hcp.trans_lt hr.2.1).ne'
          rw [Finset.card_erase_of_mem hmem_f] at h1; omega
        have hleft := ih hc.2.1.le (hcont.mono (Icc_subset_Icc_right hc.2.2.le)) hgu
          (hcard_sub le_rfl hc.2.2.le (Or.inl le_rfl))
          (fun r hr hrs ↦ hderiv r ⟨hr.1, hr.2.trans hc.2.2⟩ hrs)
          (fun r hr hrs ↦ hder_nn r ⟨hr.1, hr.2.trans hc.2.2⟩ hrs)
        rcases le_total t c with htc | hct
        · exact hleft t ⟨ht.1, htc⟩
        · exact ih hc.2.2.le (hcont.mono (Icc_subset_Icc_left hc.2.1.le))
            (hleft c ⟨hc.2.1.le, le_rfl⟩) (hcard_sub hc.2.1.le le_rfl (Or.inr le_rfl))
            (fun r hr hrs ↦ hderiv r ⟨hc.2.1.trans hr.1, hr.2⟩ hrs)
            (fun r hr hrs ↦ hder_nn r ⟨hc.2.1.trans hr.1, hr.2⟩ hrs) t ⟨hct, ht.2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ih huw hcont hgu (by rw [hemp]; simp) hderiv hder_nn t ht
  exact hind (s.filter (· ∈ Ioo a b)).card hab hg_cont hga le_rfl hgd hnonneg

end Helpers

/-! ## Counterexample 1: Non-Autonomous Flow Semigroup Failure -/

section Counterexample1

/-- Drift field `f(x) = -x` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def cex1Drift (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := -x

/-- Input matrix `g(x) = [[1]]` on `EuclideanSpace ℝ (Fin 1)`. -/
def cex1InputMat (_ : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Zero backup feedback controller `u_b(x) = 0`. -/
noncomputable def cex1BackupCtrl (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  vec1 0

/-- Safe barrier `h(x) = (x₀ + 1)(1 - x₀)` defining `C_S = [-1, 1]`. -/
def cex1SafeBarrier (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (x 0 + 1) * (1 - x 0)

/-- Terminal backup barrier `h_b(x) = (x₀ + 1)(1 - x₀)` defining `C_B = [-1, 1]`. -/
def cex1BackupBarrier (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (x 0 + 1) * (1 - x 0)

/-- Time-varying piecewise-continuous disturbance `d(t) = -1` for `t < 1` and `d(t) = 1` for
`t ≥ 1`. -/
noncomputable def cex1Disturbance (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if t < 1 then vec1 (-1) else vec1 1

/-- Flow map `φ_d(τ, x) = -1 + (x + 1) exp(-τ)` starting at `t = 0` under `cex1Disturbance`. -/
noncomputable def cex1FlowFromZero (τ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  vec1 (-1 + (x 0 + 1) * Real.exp (-τ))

/-- Exact global piecewise trajectory starting at `x₀ = 1` under `cex1Disturbance`. -/
noncomputable def cex1Trajectory (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if t ≤ 1 then vec1 (-1 + 2 * Real.exp (-t))
  else vec1 (1 - 2 * Real.exp (-(t - 1)) + 2 * Real.exp (-t))

private lemma cex1_closedLoopField (x : E₁) :
    closedLoopField cex1Drift cex1InputMat cex1BackupCtrl x = -x := by
  ext i; fin_cases i
  simp [closedLoopField_apply, cex1Drift, cex1InputMat, cex1BackupCtrl]

private lemma cex1_hasFDerivAt_backupBarrier (x : E₁) :
    HasFDerivAt cex1BackupBarrier
      ((-2 * x 0) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0) x := by
  have hp : HasFDerivAt (fun y : E₁ ↦ y 0)
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0) x :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hfun : cex1BackupBarrier = fun y : E₁ ↦ (y 0 + 1) * (1 - y 0) := rfl
  rw [hfun]
  convert (hp.add_const 1).mul ((hasFDerivAt_const (1 : ℝ) x).sub hp) using 1
  ext v
  simp only [smul_apply, add_apply, sub_apply, PiLp.proj_apply, zero_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

private lemma cex1_robustBackupInvariant :
    IsRobustBackupInvariant
      (closedLoopField cex1Drift cex1InputMat cex1BackupCtrl) univ
      (superlevelSet univ cex1BackupBarrier) 1 := by
  have hα : IsExtendedClassKInf (fun r : ℝ ↦ 1 * r) := isExtendedClassKInf_mul_left zero_lt_one
  refine fun x₀ hx₀ d hd hd_bd T hT γ hγ t ht ↦
    isPiecewiseODESolOn_superlevelSet_of_extendedClassKInf hα
      (fun x _ ↦ (cex1_hasFDerivAt_backupBarrier x).fderiv ▸
        cex1_hasFDerivAt_backupBarrier x)
      (fun x _ s ↦ ?_) hx₀ hγ t ht
  rw [(cex1_hasFDerivAt_backupBarrier x).fderiv, cex1_closedLoopField]
  simp only [smul_apply, PiLp.proj_apply, WithLp.ofLp_add, WithLp.ofLp_neg,
    Pi.add_apply, Pi.neg_apply, smul_eq_mul, cex1BackupBarrier]
  have hd0 : |d s 0| ≤ 1 := (abs_apply_le_norm_E₁ (d s) 0).trans (hd_bd s)
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hd0
  set a : ℝ := x.ofLp 0
  set b : ℝ := (d s).ofLp 0
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hab : 2 * a * b ≤ a ^ 2 + b ^ 2 := two_mul_le_add_sq a b
  ring_nf at *
  linarith

private lemma cex1Disturbance_piecewiseContinuous :
    IsPiecewiseContinuousVec cex1Disturbance :=
  (isPiecewiseContinuousVec_const (vec1 (-1))).splice
    (isPiecewiseContinuousVec_const (vec1 1)) 1

private lemma cex1Disturbance_norm_le (t : ℝ) : ‖cex1Disturbance t‖ ≤ 1 := by
  dsimp only [cex1Disturbance]; split_ifs <;> simp [norm_vec1]

private lemma cex1Trajectory_isGlobalPiecewiseODESol :
    IsGlobalPiecewiseODESol
      (closedLoopField cex1Drift cex1InputMat cex1BackupCtrl)
      cex1Disturbance univ (vec1 1) cex1Trajectory := by
  intro T hT
  have hcont : ContinuousOn cex1Trajectory (Icc 0 T) := by
    have hf1 : Continuous (fun t : ℝ ↦ vec1 (-1 + 2 * Real.exp (-t))) :=
      continuous_vec1 (continuous_const.add
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)))
    have hf2 : Continuous (fun t : ℝ ↦
        vec1 (1 - 2 * Real.exp (-(t - 1)) + 2 * Real.exp (-t))) :=
      continuous_vec1 (((continuous_const.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg))).add
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg))))
    have h1 : ContinuousOn cex1Trajectory (Icc 0 1) :=
      hf1.continuousOn.congr fun t ht ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht.2)
    have h2 : ContinuousOn cex1Trajectory (Ici 1) :=
      hf2.continuousOn.congr fun t ht ↦ by
        rcases (mem_Ici.mp ht).eq_or_lt with rfl | hgt
        · simp only [cex1Trajectory, le_refl, ↓reduceIte, sub_self, neg_zero, Real.exp_zero]
          congr 1; ring
        · exact ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr hgt) hle)
    exact (h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici).mono fun t ht ↦ by
      rcases le_total t 1 with hle | hgt
      · exact Or.inl ⟨ht.1, hle⟩
      · exact Or.inr hgt
  have hinit : cex1Trajectory 0 = vec1 1 := by
    simp only [cex1Trajectory, zero_le_one, ↓reduceIte, neg_zero, Real.exp_zero]
    congr 1; norm_num
  refine ⟨hT, hinit, hcont, fun _ _ ↦ trivial, {1}, fun t ht hne ↦ ?_⟩
  have ht1 : t ≠ 1 := fun heq ↦ hne (by simp [heq])
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · have hleft_der : HasDerivAt (fun s ↦ vec1 (-1 + 2 * Real.exp (-s)))
        (closedLoopField cex1Drift cex1InputMat cex1BackupCtrl (cex1Trajectory t) +
          cex1Disturbance t) t := by
      have hd_s : HasDerivAt (fun s : ℝ ↦ -1 + 2 * Real.exp (-s))
          (0 + 2 * (Real.exp (-t) * (-1))) t :=
        (hasDerivAt_const t (-1)).add ((hasDerivAt_neg t).exp.const_mul 2)
      convert hasDerivAt_vec1 hd_s using 1
      rw [cex1_closedLoopField]; ext i; fin_cases i
      simp [cex1Trajectory, cex1Disturbance, hlt.le, hlt]
    exact hleft_der.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        simp [cex1Trajectory, (Set.mem_Iio.mp hs).le])
  · have hright_der : HasDerivAt
        (fun s ↦ vec1 (1 - 2 * Real.exp (-(s - 1)) + 2 * Real.exp (-s)))
        (closedLoopField cex1Drift cex1InputMat cex1BackupCtrl (cex1Trajectory t) +
          cex1Disturbance t) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (-(s - 1)))
          (2 * (Real.exp (-(t - 1)) * (-1))) t :=
        ((hasDerivAt_id t).sub_const 1).neg.exp.const_mul 2
      have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (-s))
          (2 * (Real.exp (-t) * (-1))) t :=
        (hasDerivAt_neg t).exp.const_mul 2
      convert hasDerivAt_vec1 (((hasDerivAt_const t (1 : ℝ)).sub hd1).add hd2) using 1
      rw [cex1_closedLoopField]; ext i; fin_cases i
      simp [cex1Trajectory, cex1Disturbance, not_le.mpr hgt, not_lt.mpr hgt.le]
      ring
    exact hright_der.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        simp [cex1Trajectory, not_le.mpr (Set.mem_Ioi.mp hs)])

/-- **Counterexample 1**:
Even when `C_B = [-1, 1] ⊆ C_S` is robustly forward invariant under all piecewise-continuous
disturbances `‖d t‖ ≤ 1`, for `x₀ = 1 ∈ disturbedBackupSetOf univ h h_b 1 φ_d` the non-autonomous
flow `φ_d` starting at `t = 0` coincides with the true solution `γ_d` on `[0, 1]` yet fails the
autonomous semigroup identity `φ_d (1 + 1) x₀ = φ_d 1 (φ_d 1 x₀)` assumed in `\label{lemma: cd_inv}`
(`γ_d 2 ≠ φ_d 1 (φ_d 1 x₀)`). -/
theorem counterexample_nonautonomous_semigroup_failure :
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    IsRobustBackupInvariant
        (closedLoopField cex1Drift cex1InputMat cex1BackupCtrl) univ
        (superlevelSet univ cex1BackupBarrier) 1 ∧
      IsPiecewiseContinuousVec cex1Disturbance ∧
      (∀ t, ‖cex1Disturbance t‖ ≤ 1) ∧
      IsGlobalPiecewiseODESol
        (closedLoopField cex1Drift cex1InputMat cex1BackupCtrl)
        cex1Disturbance univ x₀ cex1Trajectory ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, cex1Trajectory τ = cex1FlowFromZero τ x₀) ∧
      x₀ ∈ disturbedBackupSetOf univ cex1SafeBarrier cex1BackupBarrier 1 cex1FlowFromZero ∧
      cex1Trajectory (1 + 1) ≠ cex1FlowFromZero 1 (cex1FlowFromZero 1 x₀) := by
  dsimp only
  refine ⟨cex1_robustBackupInvariant, cex1Disturbance_piecewiseContinuous,
    cex1Disturbance_norm_le, cex1Trajectory_isGlobalPiecewiseODESol, ?_, ?_, ?_⟩
  · intro τ hτ
    simp only [cex1Trajectory, cex1FlowFromZero, hτ.2, ↓reduceIte]; ring_nf
  · rw [mem_disturbedBackupSetOf_iff]
    refine ⟨trivial, fun τ hτ ↦ ?_, ?_⟩
    · simp only [cex1FlowFromZero, cex1SafeBarrier, vec1_apply]
      have hexp_pos : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
      have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
      nlinarith
    · simp only [cex1FlowFromZero, cex1BackupBarrier, vec1_apply]
      have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have hexp_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith
  · intro heq
    have h0 := congr_arg (fun v : E₁ ↦ v 0) heq
    simp only [cex1Trajectory, cex1FlowFromZero, vec1_apply, show ¬((1 : ℝ) + 1 ≤ 1) by norm_num,
      ↓reduceIte] at h0
    rw [show -(1 + 1 - 1 : ℝ) = -1 by ring, show -(1 + 1 : ℝ) = -1 + -1 by ring,
      Real.exp_add] at h0
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

/-- **Counterexample 1b (Non-invariance of fixed-disturbance $\mathcal{C}_{\mathrm{D}}$ under
admissible perturbations)**:
When $\mathcal{C}_{\mathrm{D}}$ is defined for the constant disturbance `d_fix(t) = -1` on
`C_S = [-1, 4]` and `C_B = [-1, 1]`, the state `x₀ = 4` belongs to $\mathcal{C}_{\mathrm{D}}$,
yet under the admissible disturbance `d_adv(t) = 1` (`‖d_adv(t)‖ = 1 ≤ 1`), the solution
`γ_adv(t) = 1 + 3 exp(-t)` exits `C_B` at `t = 1` (`γ_adv 1 ∉ superlevelSet univ h_b`). -/
theorem counterexample_fixed_disturbance_cd_not_robust :
    let hS : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0 + 1) * (4 - x 0)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 4)
    let d_adv : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    let γ_adv : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + 3 * Real.exp (-t))
    IsPiecewiseContinuousVec d_adv ∧
      (∀ t, ‖d_adv t‖ ≤ 1) ∧
      IsGlobalPiecewiseODESol
        (closedLoopField cex1Drift cex1InputMat cex1BackupCtrl)
        d_adv univ x₀ γ_adv ∧
      x₀ ∈ disturbedBackupSetOf univ hS cex1BackupBarrier 1 cex1FlowFromZero ∧
      γ_adv 1 ∉ superlevelSet univ cex1BackupBarrier := by
  dsimp only
  refine ⟨isPiecewiseContinuousVec_const (vec1 1),
    fun _ ↦ (norm_vec1 1).trans_le (by norm_num),
    fun T hT ↦ ⟨hT, ?_, ?_, fun _ _ ↦ trivial, ∅, fun t _ _ ↦ ?_⟩, ?_, ?_⟩
  · dsimp only; congr 1; funext i; norm_num
  · exact (continuous_vec1 (continuous_const.add
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)))).continuousOn
  · have hfun : (fun s : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 + 3 * Real.exp (-s))) =
        fun s : ℝ ↦ vec1 (1 + 3 * Real.exp (-s)) := rfl
    have hd_s : HasDerivAt (fun s : ℝ ↦ 1 + 3 * Real.exp (-s))
        (0 + 3 * (Real.exp (-t) * (-1))) t :=
      (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_neg t).exp.const_mul 3)
    rw [hfun]
    convert hasDerivAt_vec1 hd_s using 1
    rw [cex1_closedLoopField]; ext i; fin_cases i; simp [vec1_apply]
  · rw [mem_disturbedBackupSetOf_iff]
    refine ⟨trivial, fun τ hτ ↦ ?_, ?_⟩
    · simp only [cex1FlowFromZero, vec1_apply]
      have hexp_pos : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
      have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
      nlinarith
    · simp only [cex1FlowFromZero, cex1BackupBarrier, vec1_apply]
      have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      have hexp_ge : (5 : ℝ) / 2 ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
          at hsum
        norm_num at hsum; linarith
      have h5 : 5 * Real.exp (-1) ≤ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]; linarith
      nlinarith
  · rw [mem_superlevelSet_iff]
    simp only [cex1BackupBarrier, not_and, not_le]
    intro _
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    nlinarith

end Counterexample1

/-! ## Counterexample 2: Degenerate Boundary Gradient in Theorem 3 -/

section Counterexample2

/-- Constant unit drift `f(x) = 1` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def cex2Drift (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := vec1 1

/-- Zero input matrix `g(x) = 0`. -/
def cex2InputMat (_ : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Zero feedback controller `k(x) = 0`. -/
noncomputable def cex2Ctrl (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := vec1 0

/-- Quadratic barrier `h(x) = -x₀²` with degenerate gradient `∇h(0) = 0`. -/
def cex2Barrier (x : EuclideanSpace ℝ (Fin 1)) : ℝ := -(x 0) ^ 2

/-- Identity backup flow `φ_n(τ, x) = x` at horizon `T = 0`. -/
def cex2Flow (_ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := x

/-- Linear trajectory `γ(t) = t` starting from `x₀ = 0`. -/
noncomputable def cex2Trajectory (t : ℝ) : EuclideanSpace ℝ (Fin 1) := vec1 t

private lemma cex2_closedLoopField (x : E₁) :
    closedLoopField cex2Drift cex2InputMat cex2Ctrl x = vec1 1 := by
  ext i; fin_cases i; simp [closedLoopField_apply, cex2Drift, cex2InputMat, cex2Ctrl]

private lemma cex2_fderiv_barrier_zero : fderiv ℝ cex2Barrier 0 = 0 := by
  have hp : HasFDerivAt (fun y : E₁ ↦ y 0)
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0) 0 :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hsq := (hp.pow 2).neg
  have hzero : -(((2 : ℕ) • ((0 : E₁) 0 ^ (2 - 1))) •
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0) = 0 := by
    ext v; simp
  exact hzero ▸ hsq.fderiv

/-- **Counterexample 2**:
For `f(x) = 1`, `g(x) = 0`, `k(x) = 0`, `ξ = 0`, `T = 0`, `h(x) = h_b(x) = -x₀²`, `ε ≡ 0`,
`ε_b = 0`, `α(r) = α_b(r) = r`, and `φ_n(τ, x) = x`, we have `C_I = {0}`, `fderiv ℝ h 0 = 0`,
and the CBF constraints `\label{eq: mainthmConstraints}` hold at every `x ∈ C_I`, yet the unique
ODE solution `γ(t) = t` starting at `x₀ = 0 ∈ C_I` exits `C_I` for every `t > 0`. -/
theorem counterexample_theorem3_degenerate_gradient :
    IsExtendedClassKInf id ∧
      tightenedBackupSet univ cex2Barrier cex2Barrier 0 cex2Flow (fun _ ↦ 0) 0 = {0} ∧
      fderiv ℝ cex2Barrier 0 = 0 ∧
      (∀ x ∈ tightenedBackupSet univ cex2Barrier cex2Barrier 0 cex2Flow (fun _ ↦ 0) 0,
        (∀ τ ∈ Icc (0 : ℝ) 0,
          -id (cex2Barrier (cex2Flow τ x) - 0) ≤
            fderiv ℝ cex2Barrier (cex2Flow τ x)
              (sensitivityMap cex2Flow τ x
                (affineField cex2Drift cex2InputMat (cex2Ctrl x) x)) -
              robustnessTerm 0 cex2Barrier cex2Flow τ x) ∧
        -id (cex2Barrier (cex2Flow 0 x) - 0) ≤
          fderiv ℝ cex2Barrier (cex2Flow 0 x)
            (sensitivityMap cex2Flow 0 x
              (affineField cex2Drift cex2InputMat (cex2Ctrl x) x)) -
            robustnessTerm 0 cex2Barrier cex2Flow 0 x) ∧
      IsGlobalPiecewiseODESol
        (closedLoopField cex2Drift cex2InputMat cex2Ctrl)
        (fun _ ↦ 0) univ 0 cex2Trajectory ∧
      ∀ t : ℝ, 0 < t →
        cex2Trajectory t ∉
          tightenedBackupSet univ cex2Barrier cex2Barrier 0 cex2Flow
            (fun _ ↦ 0) 0 := by
  have hid : IsExtendedClassKInf id :=
    (by ext r; exact one_mul r : (fun r : ℝ ↦ 1 * r) = id) ▸
      isExtendedClassKInf_mul_left zero_lt_one
  have hCI : tightenedBackupSet univ cex2Barrier cex2Barrier 0 cex2Flow
      (fun _ ↦ 0) 0 = {0} := by
    ext x
    simp only [mem_tightenedBackupSet_iff, mem_univ, true_and, mem_Icc, cex2Barrier, cex2Flow,
      mem_singleton_iff]
    constructor
    · rintro ⟨_, h0⟩
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
      ext i; fin_cases i; exact hx0
    · rintro rfl; simp
  refine ⟨hid, hCI, cex2_fderiv_barrier_zero, ?_, ?_, ?_⟩
  · intro x hx
    rw [hCI, mem_singleton_iff] at hx; subst hx
    simp [cex2Barrier, cex2Flow, cex2_fderiv_barrier_zero]
  · intro T hT
    have hfun : cex2Trajectory = fun s : ℝ ↦ vec1 (id s) := rfl
    refine ⟨hT, vec1_zero, (continuous_vec1 continuous_id).continuousOn,
      fun _ _ ↦ trivial, ∅, fun t _ _ ↦ ?_⟩
    rw [hfun]
    convert hasDerivAt_vec1 (hasDerivAt_id t) using 1
    rw [cex2_closedLoopField, add_zero]
  · intro t ht
    rw [hCI, mem_singleton_iff]; intro h0
    have ht0 : t = 0 := by simpa [cex2Trajectory] using congr_arg (fun v : E₁ ↦ v 0) h0
    linarith

end Counterexample2

/-! ## Counterexample 3: Unshifted Double-Integrator Backup Set -/

section Counterexample3

/-- Double-integrator drift `f(x) = (x₂, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def cex3Drift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (x 1) 0

/-- Double-integrator input matrix `g(x) = [[0], [1]]`. -/
def cex3InputMat (_ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 1

/-- Constant braking backup controller `u_b(x) = -1`. -/
noncomputable def cex3BackupCtrl (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  vec1 (-1)

/-- Unshifted double-integrator backup set `{x ∈ ℝ² | -x₁ ≥ 0 ∧ -x₂ ≥ 0}` from eq. (27). -/
def unshiftedDoubleIntegratorBackupSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ -x 0 ∧ 0 ≤ -x 1}

/-- Shifted double-integrator backup set `{x ∈ ℝ² | -x₁ ≥ 0 ∧ -x₂ ≥ ξ}` accounting for `ξ`. -/
def shiftedDoubleIntegratorBackupSet (ξ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ -x 0 ∧ ξ ≤ -x 1}

/-- Constant matched disturbance `d(t) = (ξ, 0)`. -/
noncomputable def cex3Disturbance (ξ : ℝ) (_ : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 ξ 0

/-- Explicit disturbed trajectory `γ(t) = (ξ t - t² / 2, -t)` from `x₀ = (0, 0)`. -/
noncomputable def cex3Trajectory (ξ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (ξ * t - t ^ 2 / 2) (-t)

private lemma cex3_closedLoopField (x : E₂) :
    closedLoopField cex3Drift cex3InputMat cex3BackupCtrl x = vec2 (x 1) (-1) := by
  ext i; fin_cases i <;>
    simp [closedLoopField_apply, cex3Drift, cex3InputMat, cex3BackupCtrl,
      Matrix.mulVec, dotProduct]

private lemma cex3Trajectory_isGlobalPiecewiseODESol (ξ : ℝ) :
    IsGlobalPiecewiseODESol
      (closedLoopField cex3Drift cex3InputMat cex3BackupCtrl)
      (cex3Disturbance ξ) univ 0 (cex3Trajectory ξ) := by
  intro T hT
  have hcont : ContinuousOn (cex3Trajectory ξ) (Icc 0 T) :=
    (continuous_vec2 ((continuous_const.mul continuous_id).sub
      ((continuous_id.pow 2).div_const 2)) continuous_neg).continuousOn
  refine ⟨hT, by simp [cex3Trajectory, vec2_zero], hcont, fun _ _ ↦ trivial, ∅, fun t _ _ ↦ ?_⟩
  have h1_raw : HasDerivAt (fun s : ℝ ↦ ξ * id s - (id s ^ 2) / 2)
      (ξ * 1 - ((2 : ℕ) : ℝ) * id t ^ 1 * 1 / 2) t :=
    ((hasDerivAt_id t).const_mul ξ).sub (((hasDerivAt_id t).pow 2).div_const 2)
  have h1 : HasDerivAt (fun s : ℝ ↦ ξ * s - s ^ 2 / 2) (ξ - t) t := by
    convert h1_raw using 1
    · rfl
    · dsimp only [id_eq]; norm_num
  have hfun : cex3Trajectory ξ = fun s : ℝ ↦ vec2 (ξ * s - s ^ 2 / 2) (-s) := rfl
  rw [hfun]
  convert hasDerivAt_vec2 h1 (hasDerivAt_neg t) using 1
  rw [cex3_closedLoopField]
  ext i; fin_cases i <;> simp [cex3Disturbance]; ring

/-- **Counterexample 3 (`sections/05_NumericalExamples.tex`, line 19)**:
For any disturbance bound `ξ ∈ (0, 1)` (including the paper's `ξ = 0.08`), starting at
`x₀ = (0, 0) ∈ {-x₁ ≥ 0, -x₂ ≥ 0}` under the constant disturbance `d(t) = (ξ, 0)` with
`‖d(t)‖ = ξ`, the trajectory `γ(t) = (ξ t - t² / 2, -t)` satisfies `γ(ξ) = (ξ² / 2, -ξ)` with
`γ(ξ)₁ = ξ² / 2 > 0`, so the unshifted backup set `{-x₁ ≥ 0, -x₂ ≥ 0}` is not robustly forward
invariant. -/
theorem counterexample_double_integrator_unshifted_backup_set {ξ : ℝ}
    (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1) :
    0 ∈ unshiftedDoubleIntegratorBackupSet ∧
      IsPiecewiseContinuousVec (cex3Disturbance ξ) ∧
      (∀ t, ‖cex3Disturbance ξ t‖ = ξ) ∧
      IsGlobalPiecewiseODESol
        (closedLoopField cex3Drift cex3InputMat cex3BackupCtrl)
        (cex3Disturbance ξ) univ 0 (cex3Trajectory ξ) ∧
      cex3Trajectory ξ ξ ∉ unshiftedDoubleIntegratorBackupSet ∧
      ¬ IsRobustBackupInvariant
        (closedLoopField cex3Drift cex3InputMat cex3BackupCtrl)
        univ unshiftedDoubleIntegratorBackupSet ξ := by
  have _ := hξ_lt
  have hnorm : ∀ t, ‖cex3Disturbance ξ t‖ = ξ := fun _ ↦ by
    simp [cex3Disturbance, norm_vec2_fst, abs_of_pos hξ_pos]
  have hexit : cex3Trajectory ξ ξ ∉ unshiftedDoubleIntegratorBackupSet := by
    simp only [unshiftedDoubleIntegratorBackupSet, cex3Trajectory, mem_ofPred_eq, vec2_zero_idx,
      not_and, not_le]
    intro _
    nlinarith [sq_pos_of_pos hξ_pos]
  refine ⟨⟨by simp, by simp⟩,
    isPiecewiseContinuousVec_const (vec2 ξ 0), hnorm,
    cex3Trajectory_isGlobalPiecewiseODESol ξ, hexit, fun hinv ↦ hexit ?_⟩
  exact hinv 0 ⟨by simp, by simp⟩
    (cex3Disturbance ξ) (isPiecewiseContinuousVec_const (vec2 ξ 0))
    (fun t ↦ (hnorm t).le) ξ hξ_pos.le (cex3Trajectory ξ)
    (cex3Trajectory_isGlobalPiecewiseODESol ξ ξ hξ_pos.le) ξ ⟨hξ_pos.le, le_rfl⟩

/-- Specialization of `counterexample_double_integrator_unshifted_backup_set` at the paper's
parameter value `ξ = 0.08` (`8 / 100`). -/
theorem counterexample_double_integrator_unshifted_at_paper_xi :
    ¬ IsRobustBackupInvariant
      (closedLoopField cex3Drift cex3InputMat cex3BackupCtrl)
      univ unshiftedDoubleIntegratorBackupSet (8 / 100) :=
  (counterexample_double_integrator_unshifted_backup_set (by norm_num) (by norm_num)).2.2.2.2.2

/-- **Repaired Shifted Double-Integrator Backup Set (`sections/05_NumericalExamples.tex`)**:
For `ξ ∈ [0, 1]`, shifting the velocity threshold to `{-x₁ ≥ 0, -x₂ ≥ ξ}` restores robust
forward invariance under all piecewise-continuous disturbances `‖d(t)‖ ≤ ξ`. -/
theorem shiftedDoubleIntegratorBackupSet_isRobustBackupInvariant {ξ : ℝ}
    (hξ_nn : 0 ≤ ξ) (hξ_le : ξ ≤ 1) :
    IsRobustBackupInvariant
      (closedLoopField cex3Drift cex3InputMat cex3BackupCtrl)
      univ (shiftedDoubleIntegratorBackupSet ξ) ξ := by
  have _ := hξ_nn
  let p0 : E₂ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : E₂ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  intro x₀ hx₀ d _ hd_bd T hT γ hγ t ht
  rcases hγ with ⟨_, hγ0, hγ_cont, _, s, hderiv⟩
  have hvel_all : ∀ r ∈ Icc 0 T, 0 ≤ -γ r 1 - ξ := by
    refine scalar_nonneg_of_piecewise_deriv_nonneg hT
      ((p1.continuous.comp_continuousOn hγ_cont).neg.sub continuousOn_const)
      (by simpa [hγ0] using sub_nonneg.mpr hx₀.2) s
      (fun r hr hrs ↦ ((p1.hasFDerivAt.comp_hasDerivAt r (hderiv r hr hrs)).neg.sub_const ξ))
      (fun r hr hrs ↦ ?_)
    rw [cex3_closedLoopField]
    simp only [p1, PiLp.proj_apply, WithLp.ofLp_add, Pi.add_apply, vec2_one_idx]
    have hd1 : |d r 1| ≤ ξ := (abs_apply_le_norm_E₂ (d r) 1).trans (hd_bd r)
    linarith [(abs_le.mp hd1).2]
  have hpos_all : ∀ r ∈ Icc 0 T, 0 ≤ -γ r 0 := by
    refine scalar_nonneg_of_piecewise_deriv_nonneg hT
      (p0.continuous.comp_continuousOn hγ_cont).neg
      (by simpa [hγ0] using hx₀.1) s
      (fun r hr hrs ↦ (p0.hasFDerivAt.comp_hasDerivAt r (hderiv r hr hrs)).neg)
      (fun r hr hrs ↦ ?_)
    rw [cex3_closedLoopField]
    simp only [p0, PiLp.proj_apply, WithLp.ofLp_add, Pi.add_apply, vec2_zero_idx]
    have hd0 : |d r 0| ≤ ξ := (abs_apply_le_norm_E₂ (d r) 0).trans (hd_bd r)
    have hv : γ r 1 ≤ -ξ := by linarith [hvel_all r (Ioo_subset_Icc_self hr)]
    linarith [(abs_le.mp hd0).2]
  exact ⟨hpos_all t ht, sub_nonneg.mp (hvel_all t ht)⟩

end Counterexample3

end Papers.arxiv_2409_07700
