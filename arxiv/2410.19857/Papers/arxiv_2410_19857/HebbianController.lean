module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Guillermo Venegas-Pineda, Hildeberto
   Jardón-Kojakhmetov, Ming Cao, "Co-evolutionary control of a class of coupled mixed-feedback
   systems", arXiv:2410.19857 (v2), https://arxiv.org/abs/2410.19857v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2410_19857.ErrorDynamics

/-!
# Neuromodulation-Inspired (Hebbian) Integral Controller (`arXiv:2410.19857v2`, §2.3)

Formalizes Section 2.3 (`main.tex:448-563`, `\eqref{eq:errorr}`, `\eqref{eq:u_hebbian}`, and
`Proposition \ref{prop:u_hebbian}`) of `arXiv:2410.19857v2` under standard Lean axioms:
1. Internal input maps `zetaRef`, `zetaPlant`, `zetaBound`, and `abs_staticFastInput_le`.
2. MVT/completeness inward-drift trapping (`eventually_le_of_inward_deriv`,
   `eventually_abs_le_of_inward_deriv`).
3. Three-step proof of `Proposition \ref{prop:u_hebbian}` (`prop_u_hebbian_error_limsup_le`,
   `prop_u_hebbian_closedLoop_limsup_le`, `prop_u_hebbian_limsup_isBigO`,
   `prop_u_hebbian_norm_limsup_isBigO`, `prop_u_hebbian_tendsto_isBigO`,
   `prop_u_hebbian_locallyOddSigmoid_limsup_isBigO`) and an $N = 2$ non-vacuity witness.
-/

public section

namespace Papers.arxiv_2410_19857

open Matrix Filter Topology BigOperators Set Asymptotics

/-! ## Reference and Plant Internal Inputs (`main.tex:491-497`) -/

/-- Reference internal input $\zeta_i^r(z) = \alpha_r z_i + \beta_r \sum_j (A_r)_{ij} z_j$. -/
@[expose] def zetaRef {N : ℕ} (α_r β_r : ℝ)
    (A_r : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  staticFastInput α_r β_r A_r z i

theorem zetaRef_def {N : ℕ} (α_r β_r : ℝ)
    (A_r : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) (i : Fin N) :
    zetaRef α_r β_r A_r z i = staticFastInput α_r β_r A_r z i := rfl

/-- Plant internal input $\zeta_i^p(z) = \alpha_p z_i + \beta_p \sum_j (A_p)_{ij} z_j$. -/
@[expose] def zetaPlant {N : ℕ} (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  staticFastInput α_p β_p A_p z i

theorem zetaPlant_def {N : ℕ} (α_p β_p : ℝ)
    (A_p : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) (i : Fin N) :
    zetaPlant α_p β_p A_p z i = staticFastInput α_p β_p A_p z i := rfl

/-- Row-wise $\ell^1$ bound $(|\alpha| + |\beta| \sum_j |A_{ij}|) M_{\mathrm{state}}$. -/
@[expose] def zetaBound {N : ℕ} (α β M_state : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  (|α| + |β| * ∑ j : Fin N, |A i j|) * M_state

theorem zetaBound_def {N : ℕ} (α β M_state : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    zetaBound α β M_state A i = (|α| + |β| * ∑ j : Fin N, |A i j|) * M_state := rfl

theorem zetaBound_nonneg {N : ℕ} (α β : ℝ) {M_state : ℝ} (hM : 0 ≤ M_state)
    (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : 0 ≤ zetaBound α β M_state A i := by
  rw [zetaBound_def]
  have hsum : 0 ≤ ∑ j : Fin N, |A i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  positivity

/-- Uniform bound on `staticFastInput α β A z i` when `|z j| ≤ M_state` for all `j`. -/
theorem abs_staticFastInput_le {N : ℕ} (α β M_state : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) {z : Fin N → ℝ}
    (hz : ∀ j : Fin N, |z j| ≤ M_state) (i : Fin N) :
    |staticFastInput α β A z i| ≤ zetaBound α β M_state A i := by
  rw [staticFastInput_def, zetaBound_def]
  have hterm : |α * z i| ≤ |α| * M_state := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg α)
  have hsum : |∑ j : Fin N, A i j * z j| ≤ (∑ j : Fin N, |A i j|) * M_state := by
    calc |∑ j : Fin N, A i j * z j|
      _ ≤ ∑ j : Fin N, |A i j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin N, |A i j| * |z j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin N, |A i j| * M_state :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = (∑ j : Fin N, |A i j|) * M_state := (Finset.sum_mul _ _ _).symm
  calc |α * z i + β * ∑ j : Fin N, A i j * z j|
    _ ≤ |α * z i| + |β * ∑ j : Fin N, A i j * z j| := abs_add_le _ _
    _ = |α * z i| + |β| * |∑ j : Fin N, A i j * z j| := by rw [abs_mul, abs_mul]
    _ ≤ |α| * M_state + |β| * ((∑ j : Fin N, |A i j|) * M_state) := by gcongr
    _ = (|α| + |β| * ∑ j : Fin N, |A i j|) * M_state := by ring

/-! ## Elementary MVT / Completeness Inward-Drift Trapping Lemmas -/

private theorem inward_deriv_invariant {f f' : ℝ → ℝ} {c R t₁ : ℝ} (hc : 0 < c)
    (hderiv : ∀ s ∈ Ici t₁, HasDerivAt f (f' s) s)
    (hdrift : ∀ s ∈ Ici t₁, R ≤ f s → f' s ≤ -c) (ht₁ : f t₁ ≤ R) :
    ∀ t ∈ Ici t₁, f t ≤ R := by
  intro t ht
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {s ∈ Icc t₁ t | f s ≤ R}
  have hcont : ContinuousOn f (Icc t₁ t) :=
    fun s hs => (hderiv s hs.1).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
  set s₀ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨t₁, ⟨le_rfl, ht⟩, ht₁⟩ hS_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq => by
    have : f t ≤ R := heq ▸ hs₀_mem.2; linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hs₀_lt
    (hcont.mono (Icc_subset_Icc hs₀_mem.1.1 le_rfl))
    (fun s hs => hderiv s (hs₀_mem.1.1.trans hs.1.le))
  have hξ_Icc : ξ ∈ Icc t₁ t := ⟨hs₀_mem.1.1.trans hξ.1.le, hξ.2.le⟩
  have hξ_gt : R < f ξ := by
    by_contra hle; push Not at hle
    exact absurd (le_csSup hS_bdd ⟨hξ_Icc, hle⟩) (not_le_of_gt hξ.1)
  have hf'_neg : f' ξ ≤ -c := hdrift ξ hξ_Icc.1 hξ_gt.le
  have hslope_pos : 0 < (f t - f s₀) / (t - s₀) :=
    div_pos (by linarith [hs₀_mem.2]) (sub_pos.mpr hs₀_lt)
  linarith

/-- One-sided inward-drift trapping: if $c > 0$ and $f'(s) \le -c$ whenever $s \ge t_2$ and
$f(s) \ge R$, then eventually $f(t) \le R$. -/
theorem eventually_le_of_inward_deriv {f f' : ℝ → ℝ} {c R t₂ : ℝ} (hc : 0 < c)
    (hderiv : ∀ s ∈ Ici t₂, HasDerivAt f (f' s) s)
    (hdrift : ∀ s ∈ Ici t₂, R ≤ f s → f' s ≤ -c) :
    ∃ t₃ ≥ t₂, ∀ t ≥ t₃, f t ≤ R := by
  by_cases hentry : ∃ t₁ ≥ t₂, f t₁ ≤ R
  · rcases hentry with ⟨t₁, ht₁_ge, ht₁_le⟩
    exact ⟨t₁, ht₁_ge, fun t ht => inward_deriv_invariant hc
      (fun s hs => hderiv s (ht₁_ge.trans hs))
      (fun s hs => hdrift s (ht₁_ge.trans hs)) ht₁_le t ht⟩
  · exfalso
    have hgt : ∀ t ≥ t₂, R < f t := fun t ht => by
      by_contra hle; push Not at hle; exact hentry ⟨t, ht, hle⟩
    set T : ℝ := t₂ + (f t₂ - R) / c + 1
    have hT_gt : t₂ < T := by
      have hpos : 0 < (f t₂ - R) / c := div_pos (sub_pos.mpr (hgt t₂ le_rfl)) hc
      dsimp [T]; linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hT_gt
      (fun s hs => (hderiv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => hderiv s hs.1.le)
    have hdrift_ξ : f' ξ ≤ -c := hdrift ξ hξ.1.le (hgt ξ hξ.1.le).le
    have hmul := mul_le_mul_of_nonneg_right (hslope ▸ hdrift_ξ) (sub_pos.mpr hT_gt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hT_gt).ne'] at hmul
    have hT_sub : -c * (T - t₂) = -(f t₂ - R) - c := by
      dsimp [T]; field_simp [hc.ne']; ring
    rw [hT_sub] at hmul
    linarith [hgt T hT_gt.le]

/-- Two-sided inward-drift trapping: if $c > 0$, $f'(s) \le -c$ for $f(s) \ge R$, and
$f'(s) \ge c$ for $f(s) \le -R$ on $[t_2, \infty)$, then eventually $|f(t)| \le R$. -/
theorem eventually_abs_le_of_inward_deriv {f f' : ℝ → ℝ} {c R t₂ : ℝ} (hc : 0 < c)
    (hderiv : ∀ s ∈ Ici t₂, HasDerivAt f (f' s) s)
    (hpos : ∀ s ∈ Ici t₂, R ≤ f s → f' s ≤ -c)
    (hneg : ∀ s ∈ Ici t₂, f s ≤ -R → c ≤ f' s) :
    ∃ t₃ ≥ t₂, ∀ t ≥ t₃, |f t| ≤ R := by
  obtain ⟨t_u, ht_u_ge, ht_u⟩ := eventually_le_of_inward_deriv hc hderiv hpos
  obtain ⟨t_l, ht_l_ge, ht_l⟩ := eventually_le_of_inward_deriv (f := fun s => -f s)
    (f' := fun s => -f' s) (R := R) hc (fun s hs => (hderiv s hs).neg)
    (fun s hs hle => by linarith [hneg s hs (by linarith)])
  refine ⟨max t_u t_l, le_trans ht_u_ge (le_max_left _ _), fun t ht => ?_⟩
  exact abs_le.mpr ⟨by linarith [ht_l t ((le_max_right _ _).trans ht)],
    ht_u t ((le_max_left _ _).trans ht)⟩

/-! ## Gain-Independent Constants & Three-Step Proof of `Proposition \ref{prop:u_hebbian}` -/

/-- Gain-independent numerator $C_* = \lambda (B_r + B_p + 3)$. -/
@[expose] def hebbianTrackingNumerator (lam B_r B_p : ℝ) : ℝ :=
  lam * (B_r + B_p + 3)

theorem hebbianTrackingNumerator_def (lam B_r B_p : ℝ) :
    hebbianTrackingNumerator lam B_r B_p = lam * (B_r + B_p + 3) :=
  rfl

theorem hebbianTrackingNumerator_pos {lam B_r B_p : ℝ}
    (hlam : 0 < lam) (hBr : 0 ≤ B_r) (hBp : 0 ≤ B_p) :
    0 < hebbianTrackingNumerator lam B_r B_p := by
  rw [hebbianTrackingNumerator_def]; nlinarith

/-- Strict monotonicity gap $c_0 = \min(S(B_r + 1) - S(B_r), S(-B_r) - S(-B_r - 1)) > 0$. -/
@[expose] def hebbianStrictGap (S : ℝ → ℝ) (B_r : ℝ) : ℝ :=
  min (S (B_r + 1) - S B_r) (S (-B_r) - S (-B_r - 1))

theorem hebbianStrictGap_def (S : ℝ → ℝ) (B_r : ℝ) :
    hebbianStrictGap S B_r = min (S (B_r + 1) - S B_r) (S (-B_r) - S (-B_r - 1)) :=
  rfl

theorem hebbianStrictGap_pos {S : ℝ → ℝ} (hS : StrictMono S) (B_r : ℝ) :
    0 < hebbianStrictGap S B_r := by
  rw [hebbianStrictGap_def]
  exact lt_min (sub_pos.mpr (hS (by linarith))) (sub_pos.mpr (hS (by linarith)))

private theorem strictMono_bounded_pos {S : ℝ → ℝ} {S_max : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max) : 0 < S_max := by
  have hlt : S 0 < S 1 := hS_mono zero_lt_one
  linarith [(abs_le.mp (hS_bd 0)).1, (abs_le.mp (hS_bd 1)).2]

private theorem hebbian_quasiSteadyState_eventually {τ lam k M_eDeriv t₀ : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) (hk : 0 < k) (hM : 0 ≤ M_eDeriv)
    (hτ_ge : k * M_eDeriv / lam ^ 2 ≤ τ) {e_Xi e_Xi' u_i : ℝ → ℝ}
    (heX : ∀ s ∈ Ici t₀, HasDerivAt e_Xi (e_Xi' s) s)
    (heX_bd : ∀ s ∈ Ici t₀, |e_Xi' s| ≤ M_eDeriv)
    (hu : ∀ s ∈ Ici t₀, HasDerivAt u_i (hebbianControllerRHS τ lam k (e_Xi s) (u_i s)) s) :
    ∀ᶠ s in atTop, |u_i s - (k / lam) * e_Xi s| ≤ 2 := by
  let z_star : ℝ → ℝ := fun s => (k / lam) * e_Xi s
  have hz_bd : ∀ s ∈ Ici t₀, |(k / lam) * e_Xi' s| ≤ (k / lam) * M_eDeriv := fun s hs => by
    rw [abs_mul, abs_of_pos (div_pos hk hlam)]
    exact mul_le_mul_of_nonneg_left (heX_bd s hs) (div_pos hk hlam).le
  have hu_adapt : ∀ s ∈ Ici t₀,
      HasDerivAt u_i (adaptiveCouplingRHS (τ * lam) (z_star s) (u_i s)) s := fun s hs =>
    (hu s hs).congr_deriv (by
      rw [hebbianControllerRHS_def, adaptiveCouplingRHS_def]
      dsimp [z_star]; field_simp [hlam.ne']; ring)
  have hexp_lim : Tendsto
      (fun t => |z_star t₀ - u_i t₀| * Real.exp (-(τ * lam * (t - t₀)))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t => (τ * lam) * (t - t₀)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (mul_pos hτ hlam)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul |z_star t₀ - u_i t₀|
  have hM_div_le : ((k / lam) * M_eDeriv) / (τ * lam) ≤ 1 := by
    rw [show ((k / lam) * M_eDeriv) / (τ * lam) = (k * M_eDeriv / lam ^ 2) / τ by
      field_simp [hlam.ne', hτ.ne']]
    exact (div_le_one hτ).mpr hτ_ge
  filter_upwards [eventually_ge_atTop t₀, hexp_lim.eventually (ge_mem_nhds zero_lt_one)] with
    t ht hsmall
  have hbd := (adaptiveCoupling_error_bound (mul_pos hτ hlam)
    (mul_nonneg (div_pos hk hlam).le hM) (fun s hs => (heX s hs).const_mul (k / lam))
    hz_bd hu_adapt ht).2
  rw [abs_sub_comm]; linarith

private theorem hebbian_sigmoid_mismatch_bounds {S : ℝ → ℝ}
    {lam k B_r B_p z_r z_p u_val e_val : ℝ}
    (hS : StrictMono S) (hlam : 0 < lam) (hk : 0 < k)
    (hzr : |z_r| ≤ B_r) (hzp : |z_p| ≤ B_p) (hu : |u_val - (k / lam) * e_val| ≤ 2) :
    (hebbianTrackingNumerator lam B_r B_p / k ≤ e_val →
      S z_r - S (z_p + u_val) ≤ -hebbianStrictGap S B_r) ∧
    (e_val ≤ -(hebbianTrackingNumerator lam B_r B_p / k) →
      hebbianStrictGap S B_r ≤ S z_r - S (z_p + u_val)) ∧
    (hebbianTrackingNumerator lam B_r B_p / k ≤ |e_val| →
      e_val * (S z_r - S (z_p + u_val)) ≤ 0) := by
  set C_star := hebbianTrackingNumerator lam B_r B_p
  set c₀ := hebbianStrictGap S B_r
  have hC_pos : 0 < C_star :=
    hebbianTrackingNumerator_pos hlam ((abs_nonneg _).trans hzr) ((abs_nonneg _).trans hzp)
  have hzr_abs := abs_le.mp hzr; have hzp_abs := abs_le.mp hzp; have hu_abs := abs_le.mp hu
  have hpos : C_star / k ≤ e_val → S z_r - S (z_p + u_val) ≤ -c₀ := by
    intro he
    have hke : C_star ≤ k * e_val := by linarith [(div_le_iff₀ hk).mp he]
    have hk_lam : B_r + B_p + 3 ≤ (k / lam) * e_val := by
      rw [show (k / lam) * e_val = (k * e_val) / lam by ring, le_div_iff₀ hlam]
      linarith [hebbianTrackingNumerator_def lam B_r B_p]
    have hc₀_le : c₀ ≤ S (B_r + 1) - S B_r := min_le_left _ _
    linarith [hS.monotone (show B_r + 1 ≤ z_p + u_val by linarith), hS.monotone hzr_abs.2]
  have hneg : e_val ≤ -(C_star / k) → c₀ ≤ S z_r - S (z_p + u_val) := by
    intro he
    have hmul := mul_le_mul_of_nonneg_right he hk.le
    rw [neg_mul, div_mul_cancel₀ _ hk.ne'] at hmul
    have hk_lam : (k / lam) * e_val ≤ -(B_r + B_p + 3) := by
      rw [show (k / lam) * e_val = (k * e_val) / lam by ring, div_le_iff₀ hlam]
      linarith [hebbianTrackingNumerator_def lam B_r B_p]
    have hc₀_le : c₀ ≤ S (-B_r) - S (-B_r - 1) := min_le_right _ _
    linarith [hS.monotone (show z_p + u_val ≤ -B_r - 1 by linarith), hS.monotone hzr_abs.1]
  refine ⟨hpos, hneg, fun habs => ?_⟩
  rcases le_abs.mp habs with he_pos | he_neg
  · exact mul_nonpos_of_nonneg_of_nonpos ((div_pos hC_pos hk).le.trans he_pos)
      (by linarith [hpos he_pos, hebbianStrictGap_pos hS B_r])
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [div_pos hC_pos hk])
      (by linarith [hneg (by linarith), hebbianStrictGap_pos hS B_r])

private theorem hebbian_slowError_eventually_lt {S : ℝ → ℝ}
    {S_max ε lam k B_r B_p t₀ t₁ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam) (hk : 0 < k) (ht₁ : t₀ ≤ t₁)
    (hk_gt : 16 * ε * S_max * hebbianTrackingNumerator lam B_r B_p /
      ((2 * min 1 ε) * hebbianStrictGap S B_r ^ 2) < k)
    {e_X e_Y z_r z_p u_i : ℝ → ℝ}
    (heX : ∀ s ∈ Ici t₀,
      HasDerivAt e_X (-e_X s - e_Y s + (S (z_r s) - S (z_p s + u_i s))) s)
    (heY : ∀ s ∈ Ici t₀, HasDerivAt e_Y (ε * (e_X s - e_Y s)) s)
    (hzr : ∀ s ∈ Ici t₁, |z_r s| ≤ B_r) (hzp : ∀ s ∈ Ici t₁, |z_p s| ≤ B_p)
    (hu : ∀ s ∈ Ici t₁, |u_i s - (k / lam) * e_X s| ≤ 2) :
    ∀ᶠ s in atTop, |e_Y s| < hebbianStrictGap S B_r / 2 := by
  set C_star := hebbianTrackingNumerator lam B_r B_p
  set c₀ := hebbianStrictGap S B_r; set μ₂ := 2 * min 1 ε
  have hS_nn : 0 ≤ S_max := (strictMono_bounded_pos hS_mono hS_bd).le
  have hC_pos : 0 < C_star :=
    hebbianTrackingNumerator_pos hlam ((abs_nonneg _).trans (hzr t₁ le_rfl))
      ((abs_nonneg _).trans (hzp t₁ le_rfl))
  have hc₀_pos : 0 < c₀ := hebbianStrictGap_pos hS_mono B_r
  have hμ₂ : 0 < μ₂ := by positivity
  set B_V : ℝ := 2 * S_max * C_star / (μ₂ * k)
  let g : ℝ → ℝ := fun s => errorLyapunov ε (e_X s) (e_Y s) - B_V
  have hg_deriv : ∀ s ∈ Ici t₁,
      HasDerivAt g (-e_X s ^ 2 - e_Y s ^ 2 +
        e_X s * (S (z_r s) - S (z_p s + u_i s))) s := fun s hs =>
    (hasDerivAt_errorLyapunov (d := fun r => S (z_r r) - S (z_p r + u_i r))
      hε.ne' (heX s (ht₁.trans hs)) (heY s (ht₁.trans hs))).sub_const B_V
  have hg_le : ∀ s ∈ Ici t₁,
      -e_X s ^ 2 - e_Y s ^ 2 + e_X s * (S (z_r s) - S (z_p s + u_i s)) ≤ -μ₂ * g s := by
    intro s hs
    have hV_lin : -e_X s ^ 2 - e_Y s ^ 2 ≤ -μ₂ * errorLyapunov ε (e_X s) (e_Y s) := by
      rw [errorLyapunov_def]
      have ht1 : min 1 ε * e_X s ^ 2 ≤ e_X s ^ 2 := by
        nlinarith [min_le_left 1 ε, sq_nonneg (e_X s)]
      have ht2 : (min 1 ε / ε) * e_Y s ^ 2 ≤ e_Y s ^ 2 := by
        have hdiv : min 1 ε / ε ≤ 1 := (div_le_one hε).mpr (min_le_right 1 ε)
        nlinarith [sq_nonneg (e_Y s)]
      have hrew : -μ₂ * (1 / 2 * e_X s ^ 2 + 1 / (2 * ε) * e_Y s ^ 2) =
          -(min 1 ε * e_X s ^ 2 + (min 1 ε / ε) * e_Y s ^ 2) := by
        dsimp [μ₂]; field_simp [hε.ne']
      linarith
    have hcross : e_X s * (S (z_r s) - S (z_p s + u_i s)) ≤ 2 * S_max * C_star / k := by
      by_cases hex : C_star / k ≤ |e_X s|
      · exact ((hebbian_sigmoid_mismatch_bounds hS_mono hlam hk (hzr s hs)
          (hzp s hs) (hu s hs)).2.2 hex).trans (by positivity)
      · have hSdiff : |S (z_r s) - S (z_p s + u_i s)| ≤ 2 * S_max := by
          calc |S (z_r s) - S (z_p s + u_i s)|
            _ ≤ |S (z_r s)| + |S (z_p s + u_i s)| := abs_sub _ _
            _ ≤ S_max + S_max := add_le_add (hS_bd _) (hS_bd _)
            _ = 2 * S_max := by ring
        calc e_X s * (S (z_r s) - S (z_p s + u_i s))
          _ ≤ |e_X s| * |S (z_r s) - S (z_p s + u_i s)| := (le_abs_self _).trans (abs_mul _ _).le
          _ ≤ (C_star / k) * (2 * S_max) := mul_le_mul (not_le.mp hex).le hSdiff
              (abs_nonneg _) (div_pos hC_pos hk).le
          _ = 2 * S_max * C_star / k := by ring
    have hrew : -μ₂ * g s = -μ₂ * errorLyapunov ε (e_X s) (e_Y s) + 2 * S_max * C_star / k := by
      dsimp [g, B_V]; field_simp [hμ₂.ne', hk.ne']; ring
    linarith
  have h2εBV_lt : 2 * ε * B_V < c₀ ^ 2 / 4 := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < μ₂ * c₀ ^ 2)).mp hk_gt
    rw [show 2 * ε * B_V = 4 * ε * S_max * C_star / (μ₂ * k) by dsimp [B_V]; ring,
      div_lt_div_iff₀ (mul_pos hμ₂ hk) zero_lt_four]
    linarith
  have hexp_lim : Tendsto
      (fun s => 2 * ε * g t₁ * Real.exp (-(μ₂ * (s - t₁)))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun s => μ₂ * (s - t₁)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hμ₂
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul (2 * ε * g t₁)
  filter_upwards [eventually_ge_atTop t₁,
    hexp_lim.eventually (gt_mem_nhds (sub_pos.mpr h2εBV_lt))] with s hs hsmall
  have hg_bd := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hg_deriv hg_le hs
  have hV_bd : 2 * ε * errorLyapunov ε (e_X s) (e_Y s) < c₀ ^ 2 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hg_bd (show 0 ≤ 2 * ε by positivity)
    dsimp [g] at hmul; linarith
  have hsq : e_Y s ^ 2 < (c₀ / 2) ^ 2 := by
    linarith [sq_le_two_mul_eps_mul_errorLyapunov hε (e_X s) (e_Y s),
      show (c₀ / 2) ^ 2 = c₀ ^ 2 / 4 by ring]
  simpa only [abs_of_pos (half_pos hc₀_pos)] using sq_lt_sq.mp hsq

private theorem norm_limsup_le_of_eventually_le {f : ℝ → ℝ} {B : ℝ}
    (hnn : ∀ t, 0 ≤ f t) (hev : ∀ᶠ t in atTop, f t ≤ B) :
    0 ≤ Filter.limsup f atTop ∧ Filter.limsup f atTop ≤ B := by
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop f :=
    (isBoundedUnder_of ⟨0, hnn⟩).isCoboundedUnder_le
  refine ⟨le_limsup_of_le ⟨_, hev⟩ fun b hb => ?_, limsup_le_of_le hcobdd hev⟩
  rcases (hb.and (Eventually.of_forall hnn)).exists with ⟨t, ht1, ht2⟩
  exact ht2.trans ht1

/-- Eventual componentwise $O(1/k)$ bound for the Hebbian error system `\eqref{eq:errorr}` +
`\eqref{eq:u_hebbian}`. -/
theorem prop_u_hebbian_error_eventually_le {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε τ lam k M_state R_e t₀ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam) (hk : 0 < k)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (X x u e_X e_Y : ℝ → Fin N → ℝ) (i : Fin N)
    (hsol : IsHebbianErrorSolution S α_r α_p β_r β_p ε τ lam k A_p A_r X x u e_X e_Y (Ici t₀))
    (hX_bd : ∀ s ∈ Ici t₀, ∀ j : Fin N, |X s j| ≤ M_state)
    (hx_bd : ∀ s ∈ Ici t₀, ∀ j : Fin N, |x s j| ≤ M_state)
    (heX₀ : |e_X t₀ i| ≤ R_e) (heY₀ : |e_Y t₀ i| ≤ R_e)
    (hτ_ge : k * oscDerivBound ε (2 * S_max) R_e / lam ^ 2 ≤ τ)
    (hk_gt :
      let B_r := zetaBound α_r β_r M_state A_r i
      let B_p := zetaBound α_p β_p M_state A_p i
      16 * ε * S_max * hebbianTrackingNumerator lam B_r B_p /
        ((2 * min 1 ε) * hebbianStrictGap S B_r ^ 2) < k) :
    ∀ᶠ t in atTop,
      |e_X t i| ≤ hebbianTrackingNumerator lam
        (zetaBound α_r β_r M_state A_r i) (zetaBound α_p β_p M_state A_p i) / k := by
  set B_r := zetaBound α_r β_r M_state A_r i
  set B_p := zetaBound α_p β_p M_state A_p i
  set C_star := hebbianTrackingNumerator lam B_r B_p
  set c₀ := hebbianStrictGap S B_r
  set M_eDeriv := oscDerivBound ε (2 * S_max) R_e
  have hS_pos : 0 < S_max := strictMono_bounded_pos hS_mono hS_bd
  have hRe : 0 ≤ R_e := (abs_nonneg _).trans heX₀
  have hM_pos : 0 < M_eDeriv := by
    change 0 < oscStateBound ε (2 * S_max) R_e + oscSlowBound ε (2 * S_max) R_e + 2 * S_max
    linarith [oscStateBound_nonneg ε (2 * S_max) R_e, oscSlowBound_nonneg ε (2 * S_max) R_e]
  have hτ : 0 < τ := lt_of_lt_of_le (div_pos (mul_pos hk hM_pos) (sq_pos_of_pos hlam)) hτ_ge
  let z_r : ℝ → ℝ := fun s => zetaRef α_r β_r A_r (X s) i
  let z_p : ℝ → ℝ := fun s => zetaPlant α_p β_p A_p (x s) i
  let d : ℝ → ℝ := fun s => S (z_r s) - S (z_p s + u s i)
  have hd_bd : ∀ s ∈ Ici t₀, |d s| ≤ 2 * S_max := fun s _ => by
    calc |S (z_r s) - S (z_p s + u s i)|
      _ ≤ |S (z_r s)| + |S (z_p s + u s i)| := abs_sub _ _
      _ ≤ S_max + S_max := add_le_add (hS_bd _) (hS_bd _)
      _ = 2 * S_max := by ring
  have heX_d : ∀ s ∈ Ici t₀, HasDerivAt (fun r => e_X r i) (-e_X s i - e_Y s i + d s) s :=
    fun s hs => ((hsol.1 s hs i).1).congr_deriv (by
      simp only [errorFastRHS_def, d, z_r, z_p, zetaRef_def, zetaPlant_def,
        closedLoopPlantInput_def]
      ring)
  have heY_d : ∀ s ∈ Ici t₀, HasDerivAt (fun r => e_Y r i) (ε * (e_X s i - e_Y s i)) s :=
    fun s hs => (hsol.1 s hs i).2
  have heX'_bd : ∀ s ∈ Ici t₀, |-e_X s i - e_Y s i + d s| ≤ M_eDeriv := fun s hs =>
    (oscillator_uniform_bound hε (by positivity : 0 ≤ 2 * S_max) hRe
      heX₀ heY₀ heX_d heY_d hd_bd hs).2.2
  have hqss := hebbian_quasiSteadyState_eventually hτ hlam hk
    (oscDerivBound_nonneg (by positivity : 0 ≤ 2 * S_max) ε R_e) hτ_ge
    heX_d heX'_bd (fun s hs => hsol.2 s hs i)
  obtain ⟨t₁, ht₁_qss⟩ := eventually_atTop.mp ((eventually_ge_atTop t₀).and hqss)
  have ht₁_ge : t₀ ≤ t₁ := (ht₁_qss t₁ le_rfl).1
  have hzr_bd : ∀ s ∈ Ici t₁, |z_r s| ≤ B_r := fun s hs =>
    abs_staticFastInput_le α_r β_r M_state A_r (hX_bd s (ht₁_ge.trans hs)) i
  have hzp_bd : ∀ s ∈ Ici t₁, |z_p s| ≤ B_p := fun s hs =>
    abs_staticFastInput_le α_p β_p M_state A_p (hx_bd s (ht₁_ge.trans hs)) i
  have hslow := hebbian_slowError_eventually_lt hS_mono hS_bd hε hlam hk ht₁_ge hk_gt
    heX_d heY_d hzr_bd hzp_bd (fun s hs => (ht₁_qss s hs).2)
  obtain ⟨t₂, ht₂_all⟩ := eventually_atTop.mp ((eventually_ge_atTop t₁).and hslow)
  have ht₂_ge : t₁ ≤ t₂ := (ht₂_all t₂ le_rfl).1
  have hC_pos : 0 < C_star / k := div_pos (hebbianTrackingNumerator_pos hlam
    ((abs_nonneg _).trans (hzr_bd t₁ le_rfl)) ((abs_nonneg _).trans (hzp_bd t₁ le_rfl))) hk
  have htrap := eventually_abs_le_of_inward_deriv (f := fun s => e_X s i)
    (f' := fun s => -e_X s i - e_Y s i + d s) (R := C_star / k) (t₂ := t₂)
    (half_pos (hebbianStrictGap_pos hS_mono B_r))
    (fun s hs => heX_d s (ht₁_ge.trans (ht₂_ge.trans hs)))
    (fun s hs he => by
      have hs1 : s ∈ Ici t₁ := ht₂_ge.trans hs
      have hS_le := (hebbian_sigmoid_mismatch_bounds hS_mono hlam hk
        (hzr_bd s hs1) (hzp_bd s hs1) (ht₁_qss s hs1).2).1 he
      dsimp [d]; linarith [hC_pos, (abs_lt.mp (ht₂_all s hs).2).1])
    (fun s hs he => by
      have hs1 : s ∈ Ici t₁ := ht₂_ge.trans hs
      have hS_ge := (hebbian_sigmoid_mismatch_bounds hS_mono hlam hk
        (hzr_bd s hs1) (hzp_bd s hs1) (ht₁_qss s hs1).2).2.1 he
      dsimp [d]; linarith [hC_pos, (abs_lt.mp (ht₂_all s hs).2).2])
  rcases htrap with ⟨t₃, _, ht₃⟩
  exact eventually_atTop.mpr ⟨t₃, ht₃⟩

/-- **Proposition** — Error-System `Filter.limsup` Bound:
$0 \le \limsup_{t \to \infty} |e_{X_i}(t)| \le C_* / k$. -/
theorem prop_u_hebbian_error_limsup_le {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε τ lam k M_state R_e t₀ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam) (hk : 0 < k)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (X x u e_X e_Y : ℝ → Fin N → ℝ) (i : Fin N)
    (hsol : IsHebbianErrorSolution S α_r α_p β_r β_p ε τ lam k A_p A_r X x u e_X e_Y (Ici t₀))
    (hX_bd : ∀ s ∈ Ici t₀, ∀ j : Fin N, |X s j| ≤ M_state)
    (hx_bd : ∀ s ∈ Ici t₀, ∀ j : Fin N, |x s j| ≤ M_state)
    (heX₀ : |e_X t₀ i| ≤ R_e) (heY₀ : |e_Y t₀ i| ≤ R_e)
    (hτ_ge : k * oscDerivBound ε (2 * S_max) R_e / lam ^ 2 ≤ τ)
    (hk_gt :
      let B_r := zetaBound α_r β_r M_state A_r i
      let B_p := zetaBound α_p β_p M_state A_p i
      16 * ε * S_max * hebbianTrackingNumerator lam B_r B_p /
        ((2 * min 1 ε) * hebbianStrictGap S B_r ^ 2) < k) :
    0 ≤ Filter.limsup (fun t => |e_X t i|) atTop ∧
    Filter.limsup (fun t => |e_X t i|) atTop ≤
      hebbianTrackingNumerator lam
        (zetaBound α_r β_r M_state A_r i) (zetaBound α_p β_p M_state A_p i) / k :=
  norm_limsup_le_of_eventually_le (fun t => abs_nonneg (e_X t i))
    (prop_u_hebbian_error_eventually_le hS_mono hS_bd hε hlam hk A_p A_r
      X x u e_X e_Y i hsol hX_bd hx_bd heX₀ heY₀ hτ_ge hk_gt)

/-- Eventual componentwise $O(1/k)$ bound derived directly from `IsHebbianClosedLoopSolution`
and initial bounds $|x(t_0)|, |y(t_0)|, |X(t_0)|, |Y(t_0)| \le R_0$ with zero auxiliary
boundedness hypotheses. -/
theorem prop_u_hebbian_closedLoop_eventually_le {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε τ lam k R₀ t₀ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam) (hk : 0 < k)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (u x y X Y : ℝ → Fin N → ℝ) (i : Fin N)
    (hsol : IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε τ lam k A_p A_r u x y X Y (Ici t₀))
    (hinit : ∀ j : Fin N,
      |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀)
    (hτ_ge : k * oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2 ≤ τ)
    (hk_gt :
      let M_state := oscStateBound ε S_max R₀
      let B_r := zetaBound α_r β_r M_state A_r i
      let B_p := zetaBound α_p β_p M_state A_p i
      16 * ε * S_max * hebbianTrackingNumerator lam B_r B_p /
        ((2 * min 1 ε) * hebbianStrictGap S B_r ^ 2) < k) :
    let M_state := oscStateBound ε S_max R₀
    ∀ᶠ t in atTop,
      |errorCoord (X t) (x t) i| ≤
        hebbianTrackingNumerator lam
          (zetaBound α_r β_r M_state A_r i) (zetaBound α_p β_p M_state A_p i) / k := by
  have hS_nn : 0 ≤ S_max := (strictMono_bounded_pos hS_mono hS_bd).le
  have hR : 0 ≤ R₀ := (abs_nonneg _).trans (hinit i).1
  have hX_bd : ∀ s ∈ Ici t₀, ∀ j : Fin N, |X s j| ≤ oscStateBound ε S_max R₀ := fun s hs j =>
    (oscillator_uniform_bound hε hS_nn hR (hinit j).2.2.1 (hinit j).2.2.2
      (fun r hr => ((hsol.1 r hr j).1).congr_deriv (by rw [staticFastRHS_def]))
      (fun r hr => (hsol.1 r hr j).2.1) (fun r _ => hS_bd _) hs).1
  have hx_bd : ∀ s ∈ Ici t₀, ∀ j : Fin N, |x s j| ≤ oscStateBound ε S_max R₀ := fun s hs j =>
    (oscillator_uniform_bound hε hS_nn hR (hinit j).1 (hinit j).2.1
      (fun r hr => ((hsol.1 r hr j).2.2.1).congr_deriv (by rw [closedLoopPlantFastRHS_def]))
      (fun r hr => (hsol.1 r hr j).2.2.2) (fun r _ => hS_bd _) hs).1
  have heX₀ : |errorCoord (X t₀) (x t₀) i| ≤ 2 * R₀ := by
    rw [errorCoord_apply]
    exact (abs_sub _ _).trans (by linarith [(hinit i).2.2.1, (hinit i).1])
  have heY₀ : |errorCoord (Y t₀) (y t₀) i| ≤ 2 * R₀ := by
    rw [errorCoord_apply]
    exact (abs_sub _ _).trans (by linarith [(hinit i).2.2.2, (hinit i).2.1])
  exact prop_u_hebbian_error_eventually_le hS_mono hS_bd hε hlam hk A_p A_r X x u
    (fun t => errorCoord (X t) (x t)) (fun t => errorCoord (Y t) (y t)) i
    (isHebbianErrorSolution_of_closedLoop S α_r α_p β_r β_p ε τ lam k A_p A_r u x y X Y
      (Ici t₀) hsol)
    hX_bd hx_bd heX₀ heY₀ hτ_ge hk_gt

/-- **Proposition** — Direct Closed-Loop `Filter.limsup` Bound:
$0 \le \limsup_{t \to \infty} |e_{X_i}(t)| \le C_* / k$. -/
theorem prop_u_hebbian_closedLoop_limsup_le {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε τ lam k R₀ t₀ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam) (hk : 0 < k)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (u x y X Y : ℝ → Fin N → ℝ) (i : Fin N)
    (hsol : IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε τ lam k A_p A_r u x y X Y (Ici t₀))
    (hinit : ∀ j : Fin N,
      |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀)
    (hτ_ge : k * oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2 ≤ τ)
    (hk_gt :
      let M_state := oscStateBound ε S_max R₀
      let B_r := zetaBound α_r β_r M_state A_r i
      let B_p := zetaBound α_p β_p M_state A_p i
      16 * ε * S_max * hebbianTrackingNumerator lam B_r B_p /
        ((2 * min 1 ε) * hebbianStrictGap S B_r ^ 2) < k) :
    let M_state := oscStateBound ε S_max R₀
    0 ≤ Filter.limsup (fun t => |errorCoord (X t) (x t) i|) atTop ∧
    Filter.limsup (fun t => |errorCoord (X t) (x t) i|) atTop ≤
      hebbianTrackingNumerator lam
        (zetaBound α_r β_r M_state A_r i) (zetaBound α_p β_p M_state A_p i) / k :=
  norm_limsup_le_of_eventually_le (fun t => abs_nonneg (errorCoord (X t) (x t) i))
    (prop_u_hebbian_closedLoop_eventually_le hS_mono hS_bd hε hlam hk
      A_p A_r u x y X Y i hsol hinit hτ_ge hk_gt)

/-- **Proposition** — Componentwise `Asymptotics.IsBigO` Theorem:
$\limsup_{t \to \infty} |e_{X_i}(k, t)| = O(1 / k)$ as $k \to \infty$. -/
theorem prop_u_hebbian_limsup_isBigO {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε lam R₀ t₀ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    (K T : ℝ → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, k ≤ K k)
    (hT : ∀ᶠ k in atTop,
      (oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2) * K k ≤ T k)
    (hsol : ∀ᶠ k in atTop,
      IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε (T k) lam (K k)
        A_p A_r (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop, ∀ j : Fin N,
      |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => |errorCoord (X k t) (x k t) i|) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) := by
  set M_state := oscStateBound ε S_max R₀
  set B_r := zetaBound α_r β_r M_state A_r i
  set B_p := zetaBound α_p β_p M_state A_p i
  set C_star := hebbianTrackingNumerator lam B_r B_p
  set k_req := 16 * ε * S_max * C_star / ((2 * min 1 ε) * hebbianStrictGap S B_r ^ 2)
  have hC_nn : 0 ≤ C_star := (hebbianTrackingNumerator_pos hlam
    (zetaBound_nonneg α_r β_r (oscStateBound_nonneg ε S_max R₀) A_r i)
    (zetaBound_nonneg α_p β_p (oscStateBound_nonneg ε S_max R₀) A_p i)).le
  refine IsBigO.of_bound C_star ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop k_req,
    hK, hT, hsol, hinit] with k hk_pos hk_req hKk hTk hsol_k hinit_k
  have hK_pos : 0 < K k := lt_of_lt_of_le hk_pos hKk
  have hτ_ge : K k * oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2 ≤ T k := by
    linarith [show K k * oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2 =
      (oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2) * K k by ring]
  have hlim := prop_u_hebbian_closedLoop_limsup_le hS_mono hS_bd hε hlam hK_pos
    A_p A_r (u k) (x k) (y k) (X k) (Y k) i hsol_k hinit_k hτ_ge
    (lt_of_lt_of_le hk_req hKk)
  rw [Real.norm_eq_abs, abs_of_nonneg hlim.1, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hk_pos)]
  calc Filter.limsup (fun t => |errorCoord (X k t) (x k t) i|) atTop
    _ ≤ C_star / K k := hlim.2
    _ ≤ C_star / k := div_le_div_of_nonneg_left hC_nn hk_pos hKk
    _ = C_star * (1 / k) := by ring

/-- **Proposition** — Vector-Norm `Asymptotics.IsBigO` Theorem:
$\limsup_{t \to \infty} \|e_X(k, t)\| = O(1 / k)$ as $k \to \infty$. -/
theorem prop_u_hebbian_norm_limsup_isBigO {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε lam R₀ t₀ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K T : ℝ → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, k ≤ K k)
    (hT : ∀ᶠ k in atTop,
      (oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2) * K k ≤ T k)
    (hsol : ∀ᶠ k in atTop,
      IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε (T k) lam (K k)
        A_p A_r (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop, ∀ j : Fin N,
      |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) := by
  set M_state := oscStateBound ε S_max R₀
  let C_i : Fin N → ℝ := fun i =>
    hebbianTrackingNumerator lam
      (zetaBound α_r β_r M_state A_r i) (zetaBound α_p β_p M_state A_p i)
  set C_total : ℝ := ∑ i : Fin N, C_i i
  have hCi_nn : ∀ i : Fin N, 0 ≤ C_i i := fun i =>
    (hebbianTrackingNumerator_pos hlam
      (zetaBound_nonneg α_r β_r (oscStateBound_nonneg ε S_max R₀) A_r i)
      (zetaBound_nonneg α_p β_p (oscStateBound_nonneg ε S_max R₀) A_p i)).le
  have hC_nn : 0 ≤ C_total := Finset.sum_nonneg fun i _ => hCi_nn i
  let k_req : Fin N → ℝ := fun i =>
    16 * ε * S_max * C_i i /
      ((2 * min 1 ε) * hebbianStrictGap S (zetaBound α_r β_r M_state A_r i) ^ 2)
  have hk_req_ev : ∀ᶠ k in atTop, ∀ i : Fin N, k_req i < k :=
    Filter.eventually_all.mpr fun i => eventually_gt_atTop (k_req i)
  refine IsBigO.of_bound C_total ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hk_req_ev,
    hK, hT, hsol, hinit] with k hk_pos hk_req hKk hTk hsol_k hinit_k
  have hK_pos : 0 < K k := lt_of_lt_of_le hk_pos hKk
  have hτ_ge : K k * oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2 ≤ T k := by
    linarith [show K k * oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2 =
      (oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2) * K k by ring]
  have hev_all : ∀ i : Fin N, ∀ᶠ t in atTop, |errorCoord (X k t) (x k t) i| ≤ C_i i / K k :=
    fun i => prop_u_hebbian_closedLoop_eventually_le hS_mono hS_bd hε hlam hK_pos
      A_p A_r (u k) (x k) (y k) (X k) (Y k) i hsol_k hinit_k hτ_ge
      (lt_of_lt_of_le (hk_req i) hKk)
  have hev_norm : ∀ᶠ t in atTop, ‖errorCoord (X k t) (x k t)‖ ≤ C_total / K k := by
    filter_upwards [Filter.eventually_all.mpr hev_all] with t ht
    refine (pi_norm_le_iff_of_nonneg (x := errorCoord (X k t) (x k t))
      (div_nonneg hC_nn hK_pos.le)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    have hle : C_i i ≤ C_total := Finset.single_le_sum (fun j _ => hCi_nn j) (Finset.mem_univ i)
    exact (ht i).trans (div_le_div_of_nonneg_right hle hK_pos.le)
  have hlim := norm_limsup_le_of_eventually_le (fun t => norm_nonneg _) hev_norm
  rw [Real.norm_eq_abs, abs_of_nonneg hlim.1, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hk_pos)]
  calc Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop
    _ ≤ C_total / K k := hlim.2
    _ ≤ C_total / k := div_le_div_of_nonneg_left hC_nn hk_pos hKk
    _ = C_total * (1 / k) := by ring

/-- **Proposition** — Limit-Form `Asymptotics.IsBigO` Theorem:
whenever $\ell(k) = \lim_{t \to \infty} \|e_X(k, t)\|$ exists for large $k$, $\ell(k) = O(1/k)$. -/
theorem prop_u_hebbian_tendsto_isBigO {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε lam R₀ t₀ : ℝ}
    (hS_mono : StrictMono S) (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam) (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K T : ℝ → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ) (ℓ : ℝ → ℝ)
    (hK : ∀ᶠ k in atTop, k ≤ K k)
    (hT : ∀ᶠ k in atTop,
      (oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2) * K k ≤ T k)
    (hsol : ∀ᶠ k in atTop,
      IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε (T k) lam (K k)
        A_p A_r (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop, ∀ j : Fin N,
      |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀)
    (htend : ∀ᶠ k in atTop,
      Tendsto (fun t => ‖errorCoord (X k t) (x k t)‖) atTop (𝓝 (ℓ k))) :
    ℓ =O[atTop] (fun k : ℝ => 1 / k) := by
  have hO := prop_u_hebbian_norm_limsup_isBigO hS_mono hS_bd hε hlam A_p A_r
    K T u x y X Y hK hT hsol hinit
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [htend] with k hk
  exact hk.limsup_eq

/-- **Proposition** — Locally Odd Sigmoid Instantiation:
for any `IsLocallyOddSigmoid S S'` bounded by `S_max`,
$\limsup_{t \to \infty} \|e_X(k, t)\| = O(1 / k)$ as $k \to \infty$. -/
theorem prop_u_hebbian_locallyOddSigmoid_limsup_isBigO {N : ℕ}
    {S S' : ℝ → ℝ} {S_max α_r α_p β_r β_p ε lam R₀ t₀ : ℝ}
    (hS : IsLocallyOddSigmoid S S') (hS_bd : ∀ v : ℝ, |S v| ≤ S_max)
    (hε : 0 < ε) (hlam : 0 < lam) (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K T : ℝ → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, k ≤ K k)
    (hT : ∀ᶠ k in atTop,
      (oscDerivBound ε (2 * S_max) (2 * R₀) / lam ^ 2) * K k ≤ T k)
    (hsol : ∀ᶠ k in atTop,
      IsHebbianClosedLoopSolution S α_r α_p β_r β_p ε (T k) lam (K k)
        A_p A_r (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop, ∀ j : Fin N,
      |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) :=
  prop_u_hebbian_norm_limsup_isBigO hS.strictMono hS_bd hε hlam A_p A_r
    K T u x y X Y hK hT hsol hinit

/-- Concrete instantiation of `prop_u_hebbian_locallyOddSigmoid_limsup_isBigO` for $S = \tanh$.
-/
theorem prop_u_hebbian_tanh_limsup_isBigO {N : ℕ}
    {α_r α_p β_r β_p ε lam R₀ t₀ : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K T : ℝ → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, k ≤ K k)
    (hT : ∀ᶠ k in atTop, (oscDerivBound ε 2 (2 * R₀) / lam ^ 2) * K k ≤ T k)
    (hsol : ∀ᶠ k in atTop,
      IsHebbianClosedLoopSolution Real.tanh α_r α_p β_r β_p ε (T k) lam (K k)
        A_p A_r (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop, ∀ j : Fin N,
      |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) :=
  prop_u_hebbian_locallyOddSigmoid_limsup_isBigO isLocallyOddSigmoid_tanh
    (fun v => (abs_tanh_lt_one v).le) hε hlam A_p A_r K T u x y X Y hK
    (by simpa only [mul_one] using hT) hsol hinit

/-! ## Joint Non-Vacuity Witness ($N = 2$, $S = \tanh$) -/

/-- Non-degenerate $N = 2$ non-vacuity witness for `prop_u_hebbian_closedLoop_limsup_le`:
exhibits nonzero parameters, nonzero trajectories $(X, Y, x, y, u)$ with $X \neq x$, and large
gains `(k, τ)` satisfying all hypotheses and conclusion simultaneously. -/
theorem prop_u_hebbian_closedLoop_nonvacuous :
    ∃ (α_r τ k : ℝ) (u x y X Y : ℝ → Fin 2 → ℝ),
      0 < α_r ∧ 0 < τ ∧ 0 < k ∧
      (∀ t, X t ≠ 0 ∧ x t ≠ 0 ∧ u t ≠ 0 ∧ X t ≠ x t) ∧
      IsHebbianClosedLoopSolution Real.tanh α_r 1 1 1 1 τ 1 k
        (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) u x y X Y (Ici 0) ∧
      (0 ≤ Filter.limsup (fun t => |errorCoord (X t) (x t) 0|) atTop ∧
       Filter.limsup (fun t => |errorCoord (X t) (x t) 0|) atTop ≤
         hebbianTrackingNumerator 1
           (zetaBound α_r 1 (oscStateBound 1 1 1) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0)
           (zetaBound 1 1 (oscStateBound 1 1 1) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0) / k) := by
  let c₀ : ℝ := (1 / 2 : ℝ) * Real.tanh 1
  have ht_one_pos : 0 < Real.tanh 1 := by
    simpa [Real.tanh_zero] using isLocallyOddSigmoid_tanh.strictMono zero_lt_one
  have ht_one_lt : Real.tanh 1 < 1 := Real.tanh_lt_one 1
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₀_lt : c₀ < 1 / 2 := by dsimp [c₀]; linarith
  let α_r : ℝ := 1 / c₀
  have hα_r_pos : 0 < α_r := div_pos one_pos hc₀_pos
  let B_r := zetaBound α_r 1 (oscStateBound 1 1 1) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0
  let B_p := zetaBound 1 1 (oscStateBound 1 1 1) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0
  let C₀ := 16 * 1 * 1 * hebbianTrackingNumerator 1 B_r B_p /
    ((2 * min 1 1) * hebbianStrictGap Real.tanh B_r ^ 2)
  let k : ℝ := max 1 C₀ + 1
  have hk_pos : 0 < k := by dsimp [k]; positivity
  let τ : ℝ := k * oscDerivBound 1 (2 * 1) (2 * 1) / 1 ^ 2 + 1
  have hτ_pos : 0 < τ := by
    have hnn := oscDerivBound_nonneg (show 0 ≤ (2 : ℝ) * 1 by norm_num) 1 (2 * 1)
    dsimp [τ]; positivity
  let f : ℝ → ℝ := fun z => 2 * z - Real.tanh (z + k * (c₀ - z))
  have hf_cont : ContinuousOn f (Icc 0 c₀) := Continuous.continuousOn <|
    (continuous_const.mul continuous_id).sub (Real.continuous_tanh.comp
      (continuous_id.add (continuous_const.mul (continuous_const.sub continuous_id))))
  have hf0 : f 0 < 0 := by
    have hth : 0 < Real.tanh (k * c₀) := by
      simpa [Real.tanh_zero] using isLocallyOddSigmoid_tanh.strictMono (mul_pos hk_pos hc₀_pos)
    simp only [f, mul_zero, zero_add, sub_zero]; linarith
  have hfc₀ : 0 < f c₀ := by
    have hth : Real.tanh c₀ < Real.tanh 1 := isLocallyOddSigmoid_tanh.strictMono (by linarith)
    simp only [f, sub_self, mul_zero, add_zero, c₀]; linarith
  obtain ⟨x₀, hx₀_Icc, hx₀_root⟩ :=
    intermediate_value_Icc hc₀_pos.le hf_cont ⟨hf0.le, hfc₀.le⟩
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_Icc.1 fun h0 => by rw [← h0] at hx₀_root; linarith
  have hx₀_lt : x₀ < c₀ := lt_of_le_of_ne hx₀_Icc.2 fun hc => by rw [hc] at hx₀_root; linarith
  have hx₀_eq : 2 * x₀ = Real.tanh (x₀ + k * (c₀ - x₀)) := by dsimp [f] at hx₀_root; linarith
  let u₀ : ℝ := k * (c₀ - x₀)
  have hu₀_pos : 0 < u₀ := mul_pos hk_pos (sub_pos.mpr hx₀_lt)
  let X : ℝ → Fin 2 → ℝ := fun _ _ => c₀; let Y : ℝ → Fin 2 → ℝ := fun _ _ => c₀
  let x : ℝ → Fin 2 → ℝ := fun _ _ => x₀; let y : ℝ → Fin 2 → ℝ := fun _ _ => x₀
  let u : ℝ → Fin 2 → ℝ := fun _ _ => u₀
  have hsol : IsHebbianClosedLoopSolution Real.tanh α_r 1 1 1 1 τ 1 k
      (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) u x y X Y (Ici 0) := by
    refine ⟨fun t _ i => ⟨?_, ?_, ?_, ?_⟩, fun t _ i => ?_⟩
    · have hrhs : staticFastRHS Real.tanh α_r 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) (X t) (Y t) i =
          0 := by
        simp only [staticFastRHS_def, staticFastInput_def, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, mul_zero, add_zero, X, Y, α_r]
        rw [div_mul_cancel₀ _ hc₀_pos.ne']; dsimp [c₀]; ring
      rw [hrhs]; exact hasDerivAt_const t c₀
    · simp only [staticSlowRHS_def, X, Y, sub_self, mul_zero]; exact hasDerivAt_const t c₀
    · have hrhs : closedLoopPlantFastRHS Real.tanh 1 1
          (0 : Matrix (Fin 2) (Fin 2) ℝ) (x t) (y t) (u t) i = 0 := by
        simp only [closedLoopPlantFastRHS_def, closedLoopPlantInput_def, staticFastInput_def,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, one_mul,
          x, y, u, u₀]
        linarith
      rw [hrhs]; exact hasDerivAt_const t x₀
    · simp only [staticSlowRHS_def, x, y, sub_self, mul_zero]; exact hasDerivAt_const t x₀
    · have hrhs : hebbianControllerRHS τ 1 k (errorCoord (X t) (x t) i) (u t i) = 0 := by
        simp only [hebbianControllerRHS_def, errorCoord_apply, X, x, u, u₀]; ring
      rw [hrhs]; exact hasDerivAt_const t u₀
  have hinit : ∀ j : Fin 2, |x 0 j| ≤ 1 ∧ |y 0 j| ≤ 1 ∧ |X 0 j| ≤ 1 ∧ |Y 0 j| ≤ 1 := by
    intro j
    have hc_le : |c₀| ≤ 1 := by rw [abs_of_pos hc₀_pos]; linarith
    have hx_le : |x₀| ≤ 1 := by rw [abs_of_pos hx₀_pos]; linarith
    exact ⟨hx_le, hx_le, hc_le, hc_le⟩
  have hk_gt : C₀ < k := by
    have hle : C₀ ≤ max (1 : ℝ) C₀ := le_max_right _ _
    dsimp [k]; linarith
  have hlim := prop_u_hebbian_closedLoop_limsup_le isLocallyOddSigmoid_tanh.strictMono
    (fun v => (abs_tanh_lt_one v).le) one_pos one_pos hk_pos
    (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) u x y X Y 0 hsol hinit
    (by dsimp [τ]; linarith) (by simpa only [B_r, B_p, C₀] using hk_gt)
  refine ⟨α_r, τ, k, u, x, y, X, Y, hα_r_pos, hτ_pos, hk_pos, fun t => ?_, hsol, hlim⟩
  exact ⟨fun h => hc₀_pos.ne' (congrFun h 0), fun h => hx₀_pos.ne' (congrFun h 0),
    fun h => hu₀_pos.ne' (congrFun h 0), fun h => hx₀_lt.ne' (congrFun h 0)⟩

end Papers.arxiv_2410_19857
