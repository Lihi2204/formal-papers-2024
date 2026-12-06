module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, Janardhan Chevala,
   Prashant M. Gade, "Dynamical Analysis Of Fractional Order Generalized Logistic Map",
   arXiv:2409.07174, https://arxiv.org/abs/2409.07174v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07174.MapAndEquilibria

/-!
# Master–Slave Synchronization of the Fractional-Order Generalized Logistic Map

Formalizes the controlled master–slave synchronization theory for the fractional-order
generalized logistic map (GLM) and its logistic $r = 0$ / Wu–Baleanu specializations under
standard Lean axioms, corresponding to Section 6 of S. Bhalekar, J. Chevala, and P. M. Gade,
*Dynamical Analysis Of Fractional Order Generalized Logistic Map* (`arXiv:2409.07174v1`,
`GLM-Arxiv.tex`, lines 342–436).

## Main declarations

- `Papers.arxiv_2409_07174.glmSlaveOrbit`, `Papers.arxiv_2409_07174.glmSlaveSol`,
  `Papers.arxiv_2409_07174.syncError`, `Papers.arxiv_2409_07174.IsSynchronized`: controlled
  slave dynamics and asymptotic synchronization predicate.
- `Papers.arxiv_2409_07174.glmControllerH1`, `Papers.arxiv_2409_07174.glmControllerH2`,
  `Papers.arxiv_2409_07174.glm_sync_H1`, `Papers.arxiv_2409_07174.glm_sync_H2_local`:
  nonlinear rational controllers $H_1, H_2$ and global/local synchronization theorems.
- `Papers.arxiv_2409_07174.wuBaleanuMasterSol`, `Papers.arxiv_2409_07174.wuBaleanuSlaveSol`,
  `Papers.arxiv_2409_07174.glmControllerH3`, `Papers.arxiv_2409_07174.glmControllerH4`,
  `Papers.arxiv_2409_07174.wuBaleanu_sync_H3`,
  `Papers.arxiv_2409_07174.wuBaleanu_sync_H4_local`: Wu–Baleanu $r = 0$ master–slave systems and
  synchronization theorems under polynomial controllers $H_3, H_4$.

## Source correspondence

- `GLM-Arxiv.tex:347–367`: controlled slave trajectory `glmSlaveOrbit`, summation predicate
  `glmSlaveSol`, Gamma-kernel equivalence `glmSlaveSol_iff_gamma`, synchronization error
  `syncError`, synchronization predicate `IsSynchronized`, and exact error Volterra equation
  `syncError_glm_volterra_eq`.
- `GLM-Arxiv.tex:353–386`: nonlinear feedback controllers `glmControllerH1` and
  `glmControllerH2`, linear error reduction `syncError_glm_H1_eq_linearVolterraOrbit`, global
  synchronization `glm_sync_H1` and pole-free corollary `glm_sync_H1_of_poleFree`, quadratic
  error equation `syncError_glm_H2_volterra_eq`, and local synchronization theorems
  `glm_sync_H2_local` and `glm_sync_H2_of_poleFree`.
- `GLM-Arxiv.tex:389–410`: Wu–Baleanu master–slave systems `wuBaleanuMasterOrbit`,
  `wuBaleanuMasterSol`, `wuBaleanuSlaveOrbit`, `wuBaleanuSlaveSol`, polynomial controllers
  `glmControllerH3` and `glmControllerH4`, synchronization on the shifted gain interval
  `wuBaleanu_sync_H3` and `wuBaleanu_sync_H4_local`, $r = 0$ GLM synchronization on the
  unshifted interval `glm_zero_right_sync_H3` and `glm_zero_right_sync_H4_local`, explicit
  gain-interval verification `wuBaleanu_note1_example`, Note 2 parameter synchronization
  `wuBaleanu_note2_example`, and sufficiency-vs-necessity witness
  `wuBaleanu_sufficient_not_necessary`.
- `GLM-Arxiv.tex:412–436`: concrete numerical gain-bound and synchronization instantiations
  `example_6_1_gain_bounds` and `example_6_2_gain_bounds_and_local_sync`.

## Formalization Notes

1. In `GLM-Arxiv.tex:356–358` and `GLM-Arxiv.tex:400–401` (`arXiv:2409.07174v1`),
   synchronization under the quadratic-remainder controllers $H_2$ and $H_4$ is stated without a
   local initial-error bound $|x(0) - y(0)| < \delta$ (and bounded pole separation for
   $r \neq 0$); `glm_sync_H2_local`, `glm_sync_H2_of_poleFree`, `wuBaleanu_sync_H4_local`, and
   `glm_zero_right_sync_H4_local` prove the sharp local statements, while `Counterexamples.lean`
   constructs pole-free non-synchronizing initial conditions.
2. In `GLM-Arxiv.tex:397–401` (`arXiv:2409.07174v1`), the gain interval
   $\mu - 1 < k < \mu - 1 + 2^\alpha$ is stated for Eqs. (7)–(8), which omit $-x(j - 1)$ and
   $-y(j - 1)$ and therefore require the shifted interval $\mu < k < \mu + 2^\alpha$ (as noted at
   `GLM-Arxiv.tex:406`); both the shifted statements for Eqs. (7)–(8) and the unshifted
   statements for Eqs. (1) and (4) at $r = 0$ are formalized here, with counterexamples on
   $(\mu - 1, \mu)$ in `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2409_07174

open DiscreteFractional Dynamics Filter
open scoped Topology

/-! ### Private Fractional-Volterra Utilities -/

private lemma sum_Icc_one_succ_eq_range (g : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.Icc 1 (t + 1), g j = ∑ j ∈ Finset.range (t + 1), g (j + 1) := by
  have hIcc : Finset.Icc 1 (t + 1) = (Finset.range (t + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_map]; rfl

private lemma volterra_sum_gamma (α : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * g j =
      (Real.Gamma α)⁻¹ * ∑ j ∈ Finset.Icc 1 t,
        (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) * g j := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fracKernel_def, add_comm α ((t - j : ℕ) : ℝ)]; ring

private lemma volterra_sol_iff_eq_orbit {α : ℝ} {F : ℕ → ℝ → ℝ} {orb : ℝ → ℕ → ℝ}
    (h0 : ∀ y₀, orb y₀ 0 = y₀)
    (hs : ∀ y₀ t, orb y₀ (t + 1) = y₀ + ∑ j ∈ Finset.range (t + 1),
      fracKernel α (t - j) * F j (orb y₀ j)) {y : ℕ → ℝ} :
    (∀ t : ℕ, y t = y 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * F (j - 1) (y (j - 1))) ↔
      y = orb (y 0) := by
  constructor
  · intro hy; ext t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => rw [h0]
      | succ t =>
        rw [hy (t + 1), hs, sum_Icc_one_succ_eq_range]; congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by
          simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih j (Finset.mem_range.mp hj)]
  · intro hy t; rw [hy]; cases t with
    | zero => simp [h0]
    | succ t =>
      rw [hs, h0, sum_Icc_one_succ_eq_range]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.succ_sub_succ_eq_sub]

private noncomputable def forcedVolterraOrbit (α : ℝ) (F : ℕ → ℝ → ℝ) (e₀ : ℝ) : ℕ → ℝ
  | 0 => e₀
  | t + 1 => e₀ + ∑ j ∈ (Finset.range (t + 1)).attach,
      fracKernel α (t - j.1) * F j.1 (forcedVolterraOrbit α F e₀ j.1)
termination_by t => t
decreasing_by exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp j.2))

private lemma forcedVolterraOrbit_zero (α : ℝ) (F : ℕ → ℝ → ℝ) (e₀ : ℝ) :
    forcedVolterraOrbit α F e₀ 0 = e₀ := by simp [forcedVolterraOrbit]

private lemma forcedVolterraOrbit_succ (α : ℝ) (F : ℕ → ℝ → ℝ) (e₀ : ℝ) (t : ℕ) :
    forcedVolterraOrbit α F e₀ (t + 1) = e₀ + ∑ j ∈ Finset.range (t + 1),
      fracKernel α (t - j) * F j (forcedVolterraOrbit α F e₀ j) := by
  conv_lhs => rw [forcedVolterraOrbit]
  rw [Finset.sum_attach (Finset.range (t + 1)) fun j ↦
    fracKernel α (t - j) * F j (forcedVolterraOrbit α F e₀ j)]

private lemma forcedVolterraOrbit_sol (α : ℝ) (F : ℕ → ℝ → ℝ) (e₀ : ℝ) (t : ℕ) :
    forcedVolterraOrbit α F e₀ t = e₀ + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * F (j - 1) (forcedVolterraOrbit α F e₀ (j - 1)) := by
  have h := (volterra_sol_iff_eq_orbit (y := forcedVolterraOrbit α F e₀)
    (forcedVolterraOrbit_zero α F) (forcedVolterraOrbit_succ α F)).mpr
    (by rw [forcedVolterraOrbit_zero]) t
  rwa [forcedVolterraOrbit_zero] at h

private lemma sum_reflect_le_Ico_local {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) {a b K t : ℕ}
    (h1 : b ≤ t) (h2 : K ≤ t - b) :
    ∑ j ∈ Finset.Ico a b, r (t - 1 - j) ≤ ∑ k ∈ Finset.Ico K (t - a), r k := by
  have hinj : Set.InjOn (fun j ↦ t - 1 - j) (Finset.Ico a b) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    dsimp only at heq; have := (Finset.mem_Ico.mp hj₁).2; have := (Finset.mem_Ico.mp hj₂).2; omega
  have hsub : (Finset.Ico a b).image (fun j ↦ t - 1 - j) ⊆ Finset.Ico K (t - a) := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_image hinj]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hr _

private lemma abs_sum_mul_le_local (s : Finset ℕ) (f g : ℕ → ℝ) {M : ℝ}
    (hg : ∀ j ∈ s, |g j| ≤ M) :
    |∑ j ∈ s, f j * g j| ≤ (∑ j ∈ s, |f j|) * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _).trans_le
    ((Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hg j hj) (abs_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm))

private lemma quadratic_volterra_tendsto_zero_uniform {α a L : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : 1 - (2 : ℝ) ^ α < a) (hhi : a < 1) (hL : 0 ≤ L) :
    ∃ δ > 0, ∀ e q : ℕ → ℝ,
      (∀ t : ℕ, e t = e 0 + ∑ j ∈ Finset.Icc 1 t,
        fracKernel α (t - j) * ((a - 1) * e (j - 1) + q (j - 1))) →
      (∀ j : ℕ, |q j| ≤ L * |e j| ^ 2) → |e 0| < δ → Tendsto e atTop (𝓝 0) := by
  let C : ℝ := ∑' k : ℕ, |volterraResolventCoeff α a k|
  have hCpos : 0 < C := tsum_norm_volterraResolventCoeff_pos h0 h1 hlo hhi
  have hC1 : 1 ≤ C := by
    simpa [C, volterraResolventCoeff_zero h0 h1 hlo hhi] using
      (summable_norm_volterraResolventCoeff α a).le_tsum 0 fun _ _ ↦ abs_nonneg _
  let K : ℝ := L + 1; have hK : 0 < K := by positivity
  let ρ : ℝ := 1 / (2 * C * K); have hρ : 0 < ρ := by positivity
  let η : ℝ := K * ρ; have hη0 : 0 ≤ η := by positivity
  have hηC : η * C = 1 / 2 := by dsimp [η, ρ]; field_simp [hK.ne', hCpos.ne']
  let δ : ℝ := ρ / (2 * (C + 1)); have hδpos : 0 < δ := by positivity
  let B : ℝ := 2 * C * δ
  have hB_lt : B < ρ := by
    have hBeq : B = ρ * (C / (C + 1)) := by dsimp [B, δ]; field_simp
    have hCdiv : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [hBeq]; nlinarith
  refine ⟨δ, hδpos, fun e q he hq h0e ↦ ?_⟩
  have hq_lin : ∀ j : ℕ, |e j| < ρ → |q j| ≤ η * |e j| := fun j hj ↦
    (hq j).trans ((by ring : L * |e j| ^ 2 = L * |e j| * |e j|).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul (by dsimp [K]; linarith) hj.le
        (abs_nonneg _) hK.le) (abs_nonneg _)))
  have hleC_Ico : ∀ m t : ℕ, t ≤ m →
      ∑ j ∈ Finset.Ico t m, |volterraResolventCoeff α a (m - 1 - j)| ≤ C := fun m t _ ↦ by
    have hsub := sum_reflect_le_Ico_local (r := fun k ↦ |volterraResolventCoeff α a k|)
      (fun _ ↦ abs_nonneg _) (a := t) (b := m) (K := 0) (t := m) le_rfl (by omega)
    rw [← Finset.range_eq_Ico] at hsub
    exact hsub.trans ((summable_norm_volterraResolventCoeff α a).sum_le_tsum _
      fun _ _ ↦ abs_nonneg _)
  have hltB : ∀ k : ℕ, |e k| < B := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => linarith [show δ ≤ B by dsimp [B]; nlinarith]
      | succ m =>
        have hvoc := volterra_variation_of_constants h0 h1 hlo hhi e q he (m + 1)
        have hG : |linearVolterraFund α a (m + 1) * e 0| < C * δ := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right (abs_linearVolterraFund_le h0 h1 a (m + 1))
            (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h0e hCpos)
        have hle1 := abs_sum_mul_le_local (Finset.range (m + 1))
          (fun j ↦ volterraResolventCoeff α a (m - j)) q (M := η * B) fun j hj ↦
            (hq_lin j (lt_trans (ih j (Finset.mem_range.mp hj)) hB_lt)).trans
              (mul_le_mul_of_nonneg_left (ih j (Finset.mem_range.mp hj)).le hη0)
        have hleC : ∑ j ∈ Finset.range (m + 1), |volterraResolventCoeff α a (m - j)| ≤ C := by
          rw [Finset.range_eq_Ico]; exact hleC_Ico (m + 1) 0 (by omega)
        have hsum : |∑ j ∈ Finset.range (m + 1),
            volterraResolventCoeff α a (m - j) * q j| ≤ (1 / 2 : ℝ) * B :=
          hle1.trans ((mul_le_mul_of_nonneg_right hleC (by positivity)).trans_eq
            (by linear_combination B * hηC))
        have htri : |e (m + 1)| ≤ |linearVolterraFund α a (m + 1) * e 0| +
            |∑ j ∈ Finset.range (m + 1), volterraResolventCoeff α a (m - j) * q j| := by
          rw [hvoc, Nat.add_sub_cancel]; exact abs_add_le _ _
        linarith [show C * δ + 1 / 2 * B = B by dsimp [B]; ring]
  have hρbd : ∀ t : ℕ, |e t| < ρ := fun t ↦ lt_trans (hltB t) hB_lt
  have hshrink : ∀ n : ℕ, ∃ T : ℕ, ∀ t ≥ T, |e t| ≤ (3 / 4 : ℝ) ^ n * ρ := fun n ↦ by
    induction n with
    | zero => exact ⟨0, fun t _ ↦ by simpa using (hρbd t).le⟩
    | succ n ih =>
      obtain ⟨Tn, hTn⟩ := ih
      let gap : ℝ := (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n * ρ; have hgap : 0 < gap := by positivity
      have hGlim : Tendsto (fun t : ℕ ↦ linearVolterraFund α a t * e 0) atTop (𝓝 0) := by
        simpa using (linearVolterraFund_tendsto_zero h0 h1 a).mul_const (e 0)
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hGlim (gap / 2) (half_pos hgap)
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
        (summable_norm_volterraResolventCoeff α a).hasSum.tendsto_sum_nat
        (gap / (2 * (η * ρ + 1))) (div_pos hgap (by positivity))
      have hCK : C - ∑ k ∈ Finset.range K₀, |volterraResolventCoeff α a k| <
          gap / (2 * (η * ρ + 1)) := by
        have h := hK₀ K₀ le_rfl; rw [Real.dist_eq, abs_sub_lt_iff] at h; exact h.2
      refine ⟨max T₁ (Tn + K₀), fun t ht ↦ ?_⟩
      have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
      have htK : Tn + K₀ ≤ t := le_trans (le_max_right _ _) ht
      have hvoc := volterra_variation_of_constants h0 h1 hlo hhi e q he t
      have hGbd : |linearVolterraFund α a t * e 0| ≤ gap / 2 := by
        have h := hT₁ t ht1; rw [Real.dist_eq, sub_zero] at h; exact h.le
      have hsplit := (Finset.sum_range_add_sum_Ico
        (fun j ↦ volterraResolventCoeff α a (t - 1 - j) * q j) (by omega : Tn ≤ t)).symm
      have hhead : |∑ j ∈ Finset.range Tn, volterraResolventCoeff α a (t - 1 - j) * q j| ≤
          gap / 2 := by
        have hle1 := abs_sum_mul_le_local (Finset.range Tn)
          (fun j ↦ volterraResolventCoeff α a (t - 1 - j)) q (M := η * ρ)
          fun j _ ↦ (hq_lin j (hρbd j)).trans (mul_le_mul_of_nonneg_left (hρbd j).le hη0)
        have hsub : ∑ j ∈ Finset.range Tn, |volterraResolventCoeff α a (t - 1 - j)| ≤
            C - ∑ k ∈ Finset.range K₀, |volterraResolventCoeff α a k| := by
          rw [Finset.range_eq_Ico]
          have hs := sum_reflect_le_Ico_local (r := fun k ↦ |volterraResolventCoeff α a k|)
            (fun _ ↦ abs_nonneg _) (a := 0) (b := Tn) (K := K₀) (t := t) (by omega) (by omega)
          rw [Nat.sub_zero] at hs
          have hadd := Finset.sum_range_add_sum_Ico
            (fun k ↦ |volterraResolventCoeff α a k|) (by omega : K₀ ≤ t)
          have hle := (summable_norm_volterraResolventCoeff α a).sum_le_tsum (Finset.range t)
            fun _ _ ↦ abs_nonneg _
          linarith
        have hnn1 : 0 ≤ C - ∑ k ∈ Finset.range K₀, |volterraResolventCoeff α a k| := by
          linarith [(summable_norm_volterraResolventCoeff α a).sum_le_tsum (Finset.range K₀)
            fun _ _ ↦ abs_nonneg _]
        have hlt2 : (C - ∑ k ∈ Finset.range K₀, |volterraResolventCoeff α a k|) * (η * ρ) ≤
            gap / 2 := by
          have h1' := (mul_le_mul_of_nonneg_left (by linarith : η * ρ ≤ η * ρ + 1) hnn1).trans
            (mul_le_mul_of_nonneg_right hCK.le (by positivity))
          rwa [show (gap / (2 * (η * ρ + 1))) * (η * ρ + 1) = gap / 2 by
            field_simp [show η * ρ + 1 ≠ 0 by positivity]] at h1'
        exact hle1.trans ((mul_le_mul_of_nonneg_right hsub (by positivity)).trans hlt2)
      have htail : |∑ j ∈ Finset.Ico Tn t, volterraResolventCoeff α a (t - 1 - j) * q j| ≤
          (1 / 2 : ℝ) * ((3 / 4 : ℝ) ^ n * ρ) := by
        have hle1 := abs_sum_mul_le_local (Finset.Ico Tn t)
          (fun j ↦ volterraResolventCoeff α a (t - 1 - j)) q (M := η * ((3 / 4 : ℝ) ^ n * ρ))
          fun j hj ↦ (hq_lin j (hρbd j)).trans
            (mul_le_mul_of_nonneg_left (hTn j (Finset.mem_Ico.mp hj).1) hη0)
        exact hle1.trans ((mul_le_mul_of_nonneg_right (hleC_Ico t Tn (by omega))
          (by positivity)).trans_eq (by linear_combination ((3 / 4 : ℝ) ^ n * ρ) * hηC))
      have htri : |e t| ≤ |linearVolterraFund α a t * e 0| +
          (|∑ j ∈ Finset.range Tn, volterraResolventCoeff α a (t - 1 - j) * q j| +
            |∑ j ∈ Finset.Ico Tn t, volterraResolventCoeff α a (t - 1 - j) * q j|) := by
        rw [hvoc, hsplit]; exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      linarith [show gap / 2 + gap / 2 + (1 / 2 : ℝ) * ((3 / 4 : ℝ) ^ n * ρ) =
        (3 / 4 : ℝ) ^ (n + 1) * ρ by dsimp [gap]; rw [pow_succ']; ring]
  rw [Metric.tendsto_atTop]; intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n * ρ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const ρ
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hpow ε hε
  have hn_lt : (3 / 4 : ℝ) ^ n * ρ < ε := by
    have h := hn n le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  obtain ⟨T, hT⟩ := hshrink n
  exact ⟨T, fun t ht ↦ by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hT t ht) hn_lt⟩

/-! ### Controlled Slave System and Synchronization Error -/

section ControlledSlaveSystem

/-- Controlled slave trajectory $y : \mathbb{N} \to \mathbb{R}$ driven by a master sequence $x$
and feedback controller $H : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ for the fractional-order
generalized logistic map:
$$y(t) = y_0 + \sum_{j=1}^t \frac{\Gamma(t - j + \alpha)}{\Gamma(\alpha)\,\Gamma(t - j + 1)}
  \bigl(f(y(j - 1)) - y(j - 1) + H(x(j - 1), y(j - 1))\bigr).$$ -/
noncomputable def glmSlaveOrbit (α μ r : ℝ) (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | t + 1 => y₀ + ∑ j ∈ (Finset.range (t + 1)).attach,
      fracKernel α (t - j.1) * (glmMap μ r (glmSlaveOrbit α μ r H x y₀ j.1) -
        glmSlaveOrbit α μ r H x y₀ j.1 + H (x j.1) (glmSlaveOrbit α μ r H x y₀ j.1))
termination_by t => t
decreasing_by exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp j.2))

/-- Initial value of `glmSlaveOrbit` at $t = 0$. -/
@[simp, grind =]
theorem glmSlaveOrbit_zero (α μ r : ℝ) (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ) :
    glmSlaveOrbit α μ r H x y₀ 0 = y₀ := by simp [glmSlaveOrbit]

/-- Successor step of `glmSlaveOrbit`. -/
theorem glmSlaveOrbit_succ (α μ r : ℝ) (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ) (t : ℕ) :
    glmSlaveOrbit α μ r H x y₀ (t + 1) = y₀ + ∑ j ∈ Finset.range (t + 1),
      fracKernel α (t - j) * (glmMap μ r (glmSlaveOrbit α μ r H x y₀ j) -
        glmSlaveOrbit α μ r H x y₀ j + H (x j) (glmSlaveOrbit α μ r H x y₀ j)) := by
  conv_lhs => rw [glmSlaveOrbit]
  rw [Finset.sum_attach (Finset.range (t + 1)) fun j ↦ fracKernel α (t - j) *
    (glmMap μ r (glmSlaveOrbit α μ r H x y₀ j) - glmSlaveOrbit α μ r H x y₀ j +
      H (x j) (glmSlaveOrbit α μ r H x y₀ j))]

/-- Predicate stating that $y : \mathbb{N} \to \mathbb{R}$ solves the controlled fractional
Volterra slave summation equation for `glmMap μ r` driven by $x$ and controller $H$. -/
@[expose] def glmSlaveSol (α μ r : ℝ) (H : ℝ → ℝ → ℝ) (x y : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, y t = y 0 + ∑ j ∈ Finset.Icc 1 t,
    fracKernel α (t - j) * (glmMap μ r (y (j - 1)) - y (j - 1) + H (x (j - 1)) (y (j - 1)))

/-- Definitional characterization of `glmSlaveSol`. -/
theorem glmSlaveSol_def (α μ r : ℝ) (H : ℝ → ℝ → ℝ) (x y : ℕ → ℝ) :
    glmSlaveSol α μ r H x y = (∀ t : ℕ, y t = y 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) *
        (glmMap μ r (y (j - 1)) - y (j - 1) + H (x (j - 1)) (y (j - 1)))) := rfl

/-- Explicit Gamma-function formulation of `glmSlaveSol`. -/
theorem glmSlaveSol_iff_gamma (α μ r : ℝ) (H : ℝ → ℝ → ℝ) (x y : ℕ → ℝ) :
    glmSlaveSol α μ r H x y ↔ ∀ t : ℕ, y t = y 0 + (Real.Gamma α)⁻¹ * ∑ j ∈ Finset.Icc 1 t,
      (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) *
        (glmMap μ r (y (j - 1)) - y (j - 1) + H (x (j - 1)) (y (j - 1))) := by
  rw [glmSlaveSol_def]; exact forall_congr' fun _ ↦ by rw [volterra_sum_gamma]

/-- Uniqueness equivalence: $y$ satisfies `glmSlaveSol α μ r H x y` if and only if
$y = \mathrm{glmSlaveOrbit}(\alpha, \mu, r, H, x, y(0))$. -/
@[simp, grind =]
theorem glmSlaveSol_iff_eq_glmSlaveOrbit {α μ r : ℝ} {H : ℝ → ℝ → ℝ} {x y : ℕ → ℝ} :
    glmSlaveSol α μ r H x y ↔ y = glmSlaveOrbit α μ r H x (y 0) :=
  volterra_sol_iff_eq_orbit (F := fun j u ↦ glmMap μ r u - u + H (x j) u)
    (glmSlaveOrbit_zero α μ r H x) (glmSlaveOrbit_succ α μ r H x)

/-- Every `glmSlaveOrbit` satisfies `glmSlaveSol`. -/
theorem glmSlaveSol_glmSlaveOrbit (α μ r : ℝ) (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ) :
    glmSlaveSol α μ r H x (glmSlaveOrbit α μ r H x y₀) :=
  glmSlaveSol_iff_eq_glmSlaveOrbit.mpr (by rw [glmSlaveOrbit_zero])

/-- Synchronization error sequence $E(t) = x(t) - y(t)$ between master $x$ and slave $y$. -/
@[expose] def syncError (x y : ℕ → ℝ) (t : ℕ) : ℝ := x t - y t

/-- Unapplied functional form of `syncError`. -/
theorem syncError_def (x y : ℕ → ℝ) : syncError x y = fun t ↦ x t - y t := rfl

/-- Pointwise evaluation of `syncError`. -/
@[simp, grind =]
theorem syncError_apply (x y : ℕ → ℝ) (t : ℕ) : syncError x y t = x t - y t := rfl

/-- Master–slave synchronization predicate $\lim_{t \to \infty} (x(t) - y(t)) = 0$. -/
@[expose] def IsSynchronized (x y : ℕ → ℝ) : Prop := Tendsto (syncError x y) atTop (𝓝 0)

/-- Definitional characterization of `IsSynchronized`. -/
theorem isSynchronized_def (x y : ℕ → ℝ) :
    IsSynchronized x y = Tendsto (syncError x y) atTop (𝓝 0) := rfl

/-- Equivalence characterization of `IsSynchronized` as $\lim_{t \to \infty} E(t) = 0$. -/
@[simp, grind =]
theorem isSynchronized_iff {x y : ℕ → ℝ} :
    IsSynchronized x y ↔ Tendsto (syncError x y) atTop (𝓝 0) := Iff.rfl

private lemma glmMap_sub_glmMap {μ r x y : ℝ} (hdx : glmDenom μ r x ≠ 0)
    (hdy : glmDenom μ r y ≠ 0) :
    glmMap μ r x - glmMap μ r y =
      (μ * (x - y) - μ * (x ^ 2 - y ^ 2)) / (glmDenom μ r x * glmDenom μ r y) := by
  rw [glmMap_apply, glmMap_apply, div_sub_div _ _ hdx hdy]; congr 1
  rw [glmDenom_eq_expanded, glmDenom_eq_expanded, Dynamics.logisticMap_apply,
    Dynamics.logisticMap_apply]; ring

/-- Exact Volterra summation equation for the synchronization error $E(t) = x(t) - y(t)$ between a
master solution $x$ of `glmMap μ r` and a controlled slave solution $y$ away from poles. -/
theorem syncError_glm_volterra_eq {α μ r : ℝ} {H : ℝ → ℝ → ℝ} {x y : ℕ → ℝ}
    (hx : volterraMapSol α (glmMap μ r) x) (hy : glmSlaveSol α μ r H x y) {t : ℕ}
    (hpole : ∀ j < t, glmDenom μ r (x j) ≠ 0 ∧ glmDenom μ r (y j) ≠ 0) :
    syncError x y t = syncError x y 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) *
        ((μ * (x (j - 1) - y (j - 1)) - μ * (x (j - 1) ^ 2 - y (j - 1) ^ 2)) /
            (glmDenom μ r (x (j - 1)) * glmDenom μ r (y (j - 1))) -
          syncError x y (j - 1) - H (x (j - 1)) (y (j - 1))) := by
  have hxt := (volterraMapSol_def α (glmMap μ r) x ▸ hx) t
  have hyt := (glmSlaveSol_def α μ r H x y ▸ hy) t
  rw [syncError_apply, syncError_apply, hxt, hyt,
    show (x 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (glmMap μ r (x (j - 1)) - x (j - 1))) -
        (y 0 + ∑ j ∈ Finset.Icc 1 t,
          fracKernel α (t - j) * (glmMap μ r (y (j - 1)) - y (j - 1) + H (x (j - 1)) (y (j - 1)))) =
      (x 0 - y 0) +
        (∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (glmMap μ r (x (j - 1)) - x (j - 1)) -
          ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) *
            (glmMap μ r (y (j - 1)) - y (j - 1) + H (x (j - 1)) (y (j - 1)))) by ring,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
  obtain ⟨hdx, hdy⟩ := hpole (j - 1) (by omega)
  rw [← mul_sub]; congr 1; have hdiff := glmMap_sub_glmMap hdx hdy; rw [syncError_apply]; linarith

end ControlledSlaveSystem

/-! ### Nonlinear Feedback Controllers $H_1$ and $H_2$ for the Generalized Logistic Map -/

section ControllersH1AndH2

/-- First nonlinear feedback controller
$$H_1(x, y) = \frac{p (x - y) - p (x^2 - y^2)}{(1 + r \mu x (1 - x))(1 + r \mu y (1 - y))}
  + k (x - y)$$
achieving exact nonlinear cancellation when $p = \mu$. -/
@[expose] noncomputable def glmControllerH1 (μ r p k x y : ℝ) : ℝ :=
  (p * (x - y) - p * (x ^ 2 - y ^ 2)) / ((1 + r * μ * x * (1 - x)) * (1 + r * μ * y * (1 - y))) +
    k * (x - y)

/-- Unapplied functional form of `glmControllerH1`. -/
theorem glmControllerH1_def (μ r p k : ℝ) :
    glmControllerH1 μ r p k = fun x y ↦ (p * (x - y) - p * (x ^ 2 - y ^ 2)) /
      ((1 + r * μ * x * (1 - x)) * (1 + r * μ * y * (1 - y))) + k * (x - y) := rfl

/-- Pointwise evaluation of `glmControllerH1`. -/
@[simp, grind =]
theorem glmControllerH1_apply (μ r p k x y : ℝ) :
    glmControllerH1 μ r p k x y = (p * (x - y) - p * (x ^ 2 - y ^ 2)) /
      ((1 + r * μ * x * (1 - x)) * (1 + r * μ * y * (1 - y))) + k * (x - y) := rfl

/-- Second nonlinear feedback controller
$$H_2(x, y) = \frac{p (x - y) (1 - 2 x)}{(1 + r \mu x (1 - x))(1 + r \mu y (1 - y))}
  + k (x - y)$$
leaving a purely quadratic synchronization error remainder when $p = \mu$. -/
@[expose] noncomputable def glmControllerH2 (μ r p k x y : ℝ) : ℝ :=
  (p * (x - y) * (1 - 2 * x)) / ((1 + r * μ * x * (1 - x)) * (1 + r * μ * y * (1 - y))) +
    k * (x - y)

/-- Unapplied functional form of `glmControllerH2`. -/
theorem glmControllerH2_def (μ r p k : ℝ) :
    glmControllerH2 μ r p k = fun x y ↦ (p * (x - y) * (1 - 2 * x)) /
      ((1 + r * μ * x * (1 - x)) * (1 + r * μ * y * (1 - y))) + k * (x - y) := rfl

/-- Pointwise evaluation of `glmControllerH2`. -/
@[simp, grind =]
theorem glmControllerH2_apply (μ r p k x y : ℝ) :
    glmControllerH2 μ r p k x y = (p * (x - y) * (1 - 2 * x)) /
      ((1 + r * μ * x * (1 - x)) * (1 + r * μ * y * (1 - y))) + k * (x - y) := rfl

/-- Exact linear Volterra reduction of the synchronization error under `glmControllerH1` when
$p = \mu$ and both trajectories avoid poles of `glmMap μ r`. -/
theorem syncError_glm_H1_eq_linearVolterraOrbit {α μ r p k : ℝ} {x y : ℕ → ℝ} (hp : p = μ)
    (hx : volterraMapSol α (glmMap μ r) x) (hy : glmSlaveSol α μ r (glmControllerH1 μ r p k) x y)
    (hpole : ∀ t : ℕ, glmDenom μ r (x t) ≠ 0 ∧ glmDenom μ r (y t) ≠ 0) :
    syncError x y = linearVolterraOrbit α (-k) (syncError x y 0) := by
  refine linearVolterraSol_iff_eq.mp (linearVolterraSol_iff_forall_eq.mpr fun t ↦ ?_)
  rw [syncError_glm_volterra_eq hx hy fun j _ ↦ hpole j]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [glmControllerH1_apply, hp, ← glmDenom_eq_expanded, ← glmDenom_eq_expanded, syncError_apply]
  ring

/-- Global synchronization of the fractional GLM master–slave pair under `glmControllerH1` when
$0 < \alpha \le 1$, $p = \mu$, $-1 < k < -1 + 2^\alpha$, and poles are avoided. -/
theorem glm_sync_H1 {α μ r p k : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hp : p = μ)
    (hklo : -1 < k) (hkhi : k < -1 + (2 : ℝ) ^ α) {x y : ℕ → ℝ}
    (hx : volterraMapSol α (glmMap μ r) x) (hy : glmSlaveSol α μ r (glmControllerH1 μ r p k) x y)
    (hpole : ∀ t : ℕ, glmDenom μ r (x t) ≠ 0 ∧ glmDenom μ r (y t) ≠ 0) :
    IsSynchronized x y := by
  rw [isSynchronized_iff, syncError_glm_H1_eq_linearVolterraOrbit hp hx hy hpole]
  exact linearVolterraOrbit_tendsto_zero h0 h1 (by linarith) (by linarith) (syncError x y 0)

/-- Unconditional global synchronization under `glmControllerH1` in the pole-free parameter regime
$-4 < r \mu \le 0$: for all initial states $x_0, y_0 \in \mathbb{R}$, the master and slave
trajectories synchronize with zero trajectory hypotheses. -/
theorem glm_sync_H1_of_poleFree {α μ r p k : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : -4 < r * μ) (hhi : r * μ ≤ 0) (hp : p = μ)
    (hklo : -1 < k) (hkhi : k < -1 + (2 : ℝ) ^ α) (x₀ y₀ : ℝ) :
    IsSynchronized (volterraMapOrbit α (glmMap μ r) x₀)
      (glmSlaveOrbit α μ r (glmControllerH1 μ r p k)
        (volterraMapOrbit α (glmMap μ r) x₀) y₀) := by
  have hpole_all : ∀ z : ℝ, glmDenom μ r z ≠ 0 := (forall_glmDenom_ne_zero_iff μ r).mpr ⟨hlo, hhi⟩
  exact glm_sync_H1 h0 h1 hp hklo hkhi (volterraMapSol_volterraMapOrbit α (glmMap μ r) x₀)
    (glmSlaveSol_glmSlaveOrbit α μ r (glmControllerH1 μ r p k) _ y₀)
    fun _ ↦ ⟨hpole_all _, hpole_all _⟩

/-- Exact quadratic Volterra error equation under `glmControllerH2` when $p = \mu$ and poles are
avoided up to time $t$. -/
theorem syncError_glm_H2_volterra_eq {α μ r p k : ℝ} (hp : p = μ) {x y : ℕ → ℝ}
    (hx : volterraMapSol α (glmMap μ r) x) (hy : glmSlaveSol α μ r (glmControllerH2 μ r p k) x y)
    {t : ℕ} (hpole : ∀ j < t, glmDenom μ r (x j) ≠ 0 ∧ glmDenom μ r (y j) ≠ 0) :
    syncError x y t = syncError x y 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) *
      ((-k - 1) * syncError x y (j - 1) +
        μ * syncError x y (j - 1) ^ 2 / (glmDenom μ r (x (j - 1)) * glmDenom μ r (y (j - 1)))) := by
  rw [syncError_glm_volterra_eq hx hy hpole]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [glmControllerH2_apply, hp, ← glmDenom_eq_expanded, ← glmDenom_eq_expanded, syncError_apply]
  set D : ℝ := glmDenom μ r (x (j - 1)) * glmDenom μ r (y (j - 1))
  have hnum : (μ * (x (j - 1) - y (j - 1)) - μ * (x (j - 1) ^ 2 - y (j - 1) ^ 2)) / D -
      (x (j - 1) - y (j - 1)) -
      (μ * (x (j - 1) - y (j - 1)) * (1 - 2 * x (j - 1)) / D + k * (x (j - 1) - y (j - 1))) =
    ((-k - 1) * (x (j - 1) - y (j - 1))) +
      ((μ * (x (j - 1) - y (j - 1)) - μ * (x (j - 1) ^ 2 - y (j - 1) ^ 2)) / D -
        μ * (x (j - 1) - y (j - 1)) * (1 - 2 * x (j - 1)) / D) := by ring
  rw [hnum, ← sub_div]; congr 2; ring

private lemma abs_glmDenom_sub_le (μ r x u : ℝ) :
    |glmDenom μ r x - glmDenom μ r (x - u)| ≤ |r| * |μ| * (1 + 2 * |x| + |u|) * |u| := by
  have hid : glmDenom μ r x - glmDenom μ r (x - u) = r * μ * u * (1 - 2 * x + u) := by
    rw [glmDenom_eq_expanded, glmDenom_eq_expanded]; ring
  have h1 : |1 - 2 * x + u| ≤ 1 + 2 * |x| + |u| := by
    have ha := abs_add_le (1 - 2 * x) u; have hb := abs_sub (1 : ℝ) (2 * x)
    rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb; linarith
  rw [hid, abs_mul, abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

/-- Local master–slave synchronization under `glmControllerH2` around any bounded master orbit $x$
uniformly separated from the poles of `glmMap μ r`: for $0 < \alpha \le 1$, $p = \mu$, and
$-1 < k < -1 + 2^\alpha$, there exists $\delta > 0$ such that every slave solution $y$ with
$|x(0) - y(0)| < \delta$ remains pole-free for all $t \in \mathbb{N}$ and synchronizes with $x$. -/
theorem glm_sync_H2_local {α μ r p k : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hp : p = μ)
    (hklo : -1 < k) (hkhi : k < -1 + (2 : ℝ) ^ α) {x : ℕ → ℝ}
    (hx : volterraMapSol α (glmMap μ r) x) (hbd : ∃ M : ℝ, ∀ t : ℕ, |x t| ≤ M)
    (hpole : ∃ δp > 0, ∀ t : ℕ, δp ≤ |glmDenom μ r (x t)|) :
    ∃ δ > 0, ∀ y : ℕ → ℝ, glmSlaveSol α μ r (glmControllerH2 μ r p k) x y →
      |x 0 - y 0| < δ → (∀ t : ℕ, glmDenom μ r (y t) ≠ 0) ∧ IsSynchronized x y := by
  obtain ⟨M₀, hM₀⟩ := hbd; let M : ℝ := max M₀ 0
  have hM : ∀ t : ℕ, |x t| ≤ M := fun t ↦ (hM₀ t).trans (le_max_left M₀ 0)
  obtain ⟨δp, hδp, hδpx⟩ := hpole
  have hlo : 1 - (2 : ℝ) ^ α < -k := by linarith
  have hhi : -k < 1 := by linarith
  let C : ℝ := ∑' n : ℕ, |volterraResolventCoeff α (-k) n|
  have hCpos : 0 < C := tsum_norm_volterraResolventCoeff_pos h0 h1 hlo hhi
  let K₁ : ℝ := |r| * |μ| * (2 + 2 * M) + 1
  have hK₁ : 0 < K₁ := by have : 0 ≤ M := le_max_right M₀ 0; positivity
  let K₂ : ℝ := 2 * |μ| / δp ^ 2 + 1; have hK₂ : 0 < K₂ := by positivity
  let ρ : ℝ := min 1 (min (δp / (2 * K₁)) (1 / (2 * C * K₂)))
  have hρ : 0 < ρ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρK₁ : ρ ≤ δp / (2 * K₁) := (min_le_right _ _).trans (min_le_left _ _)
  have hρK₂ : ρ ≤ 1 / (2 * C * K₂) := (min_le_right _ _).trans (min_le_right _ _)
  have hdenom_half : ∀ j : ℕ, ∀ u : ℝ, |u| < ρ → δp / 2 ≤ |glmDenom μ r (x j - u)| := by
    intro j u hu; have hu1 : |u| ≤ 1 := hu.le.trans hρ1
    have hdiff : |glmDenom μ r (x j) - glmDenom μ r (x j - u)| ≤ K₁ * ρ :=
      (abs_glmDenom_sub_le μ r (x j) u).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [hM j] : 1 + 2 * |x j| + |u| ≤ 2 + 2 * M)
          (by positivity)) (abs_nonneg u)).trans
        ((mul_le_mul_of_nonneg_right (by dsimp [K₁]; linarith) (abs_nonneg u)).trans
          (mul_le_mul_of_nonneg_left hu.le hK₁.le)))
    have hK₁ρ : K₁ * ρ ≤ δp / 2 := by
      have := mul_le_mul_of_nonneg_left hρK₁ hK₁.le
      rwa [show K₁ * (δp / (2 * K₁)) = δp / 2 by field_simp [hK₁.ne']] at this
    linarith [abs_sub_abs_le_abs_sub (glmDenom μ r (x j)) (glmDenom μ r (x j - u)), hδpx j]
  let R : ℕ → ℝ → ℝ := fun j u ↦
    if |u| < ρ then μ * u ^ 2 / (glmDenom μ r (x j) * glmDenom μ r (x j - u)) else 0
  let η : ℝ := K₂ * ρ; have hη0 : 0 ≤ η := by positivity
  have hηC : η * C < 1 := by
    have hle : K₂ * ρ * C ≤ K₂ * (1 / (2 * C * K₂)) * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρK₂ hK₂.le) hCpos.le
    have heq : K₂ * (1 / (2 * C * K₂)) * C = 1 / 2 := by field_simp [hK₂.ne', hCpos.ne']
    dsimp [η]; linarith
  have hR : ∀ j : ℕ, ∀ u : ℝ, |u| < ρ → |R j u| ≤ η * |u| := by
    intro j u hu; dsimp [R]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, abs_div, abs_mul, abs_mul, abs_pow]
    have hdx_pos : 0 < |glmDenom μ r (x j)| := lt_of_lt_of_le hδp (hδpx j)
    have hprod : δp ^ 2 / 2 ≤ |glmDenom μ r (x j)| * |glmDenom μ r (x j - u)| := by
      rw [show δp ^ 2 / 2 = δp * (δp / 2) by ring]
      exact mul_le_mul (hδpx j) (hdenom_half j u hu) (by positivity) hdx_pos.le
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod).trans
      ((by field_simp [hδp.ne'] : |μ| * |u| ^ 2 / (δp ^ 2 / 2) =
        (2 * |μ| / δp ^ 2) * |u| * |u|).trans_le (mul_le_mul_of_nonneg_right
          (mul_le_mul (by dsimp [K₂]; linarith) hu.le (abs_nonneg u) hK₂.le) (abs_nonneg u)))
  obtain ⟨_, δ₀, hδ₀, hconv⟩ :=
    nonautonomous_volterra_asymptotically_stable h0 h1 hlo hhi R hρ hη0 hηC hR
  refine ⟨δ₀, hδ₀, fun y hy h0y ↦ ?_⟩
  let e := forcedVolterraOrbit α (fun j u ↦ ((-k) - 1) * u + R j u) (syncError x y 0)
  have he0 : e 0 = syncError x y 0 := forcedVolterraOrbit_zero _ _ _
  have he_eq : ∀ t : ℕ, e t = e 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * (((-k) - 1) * e (j - 1) + R (j - 1) (e (j - 1))) := fun t ↦ by
    rw [he0]; exact forcedVolterraOrbit_sol _ _ _ t
  obtain ⟨he_bd, he_tend⟩ := hconv e he_eq (by rwa [he0])
  have hsync_eq_e : ∀ t : ℕ, syncError x y t = e t := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hpole_lt : ∀ j < t, glmDenom μ r (x j) ≠ 0 ∧ glmDenom μ r (y j) ≠ 0 := fun j hj ↦ by
        have hdx : glmDenom μ r (x j) ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδp (hδpx j))
        have huj : |syncError x y j| < ρ := ih j hj ▸ he_bd j
        have hyj : y j = x j - syncError x y j := by rw [syncError_apply]; ring
        exact ⟨hdx, hyj ▸ abs_pos.mp (lt_of_lt_of_le (half_pos hδp) (hdenom_half j _ huj))⟩
      rw [syncError_glm_H2_volterra_eq hp hx hy hpole_lt, he_eq t, he0]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_; congr 1
      have hej : syncError x y (j - 1) = e (j - 1) :=
        ih (j - 1) (by have := Finset.mem_Icc.mp hj; omega)
      have hd_eq : x (j - 1) - e (j - 1) = y (j - 1) := by rw [← hej, syncError_apply]; ring
      rw [hej]; dsimp [R]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (he_bd (j - 1)) h, hd_eq]
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hyt : y t = x t - syncError x y t := by rw [syncError_apply]; ring
    rw [hyt]; exact abs_pos.mp (lt_of_lt_of_le (half_pos hδp)
      (hdenom_half t _ (hsync_eq_e t ▸ he_bd t)))
  · rw [isSynchronized_iff, show syncError x y = e from funext hsync_eq_e]; exact he_tend

/-- Uniform local synchronization under `glmControllerH2` in the pole-free parameter regime
$-4 < r \mu \le 0$: there exists a single threshold $\delta > 0$ independent of $x_0$ and $y_0$
such that $|x_0 - y_0| < \delta$ guarantees synchronization of the master and slave orbits. -/
theorem glm_sync_H2_of_poleFree {α μ r p k : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hlo : -4 < r * μ) (hhi : r * μ ≤ 0) (hp : p = μ)
    (hklo : -1 < k) (hkhi : k < -1 + (2 : ℝ) ^ α) :
    ∃ δ > 0, ∀ x₀ y₀ : ℝ, |x₀ - y₀| < δ →
      IsSynchronized (volterraMapOrbit α (glmMap μ r) x₀)
        (glmSlaveOrbit α μ r (glmControllerH2 μ r p k)
          (volterraMapOrbit α (glmMap μ r) x₀) y₀) := by
  let c : ℝ := 1 + r * μ / 4; have hc : 0 < c := by dsimp [c]; linarith
  have hden_ge : ∀ z : ℝ, c ≤ glmDenom μ r z := glmDenom_ge_of_mul_nonpos hhi
  have hpole_all : ∀ z : ℝ, glmDenom μ r z ≠ 0 := fun z ↦ (lt_of_lt_of_le hc (hden_ge z)).ne'
  obtain ⟨δ, hδ, hunif⟩ := quadratic_volterra_tendsto_zero_uniform h0 h1
    (a := -k) (L := |μ| / c ^ 2) (by linarith) (by linarith) (by positivity)
  refine ⟨δ, hδ, fun x₀ y₀ hxy ↦ ?_⟩
  let x := volterraMapOrbit α (glmMap μ r) x₀
  let y := glmSlaveOrbit α μ r (glmControllerH2 μ r p k) x y₀
  let q : ℕ → ℝ := fun j ↦ μ * syncError x y j ^ 2 / (glmDenom μ r (x j) * glmDenom μ r (y j))
  have herr : ∀ t : ℕ, syncError x y t = syncError x y 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * (((-k) - 1) * syncError x y (j - 1) + q (j - 1)) := fun t ↦
    syncError_glm_H2_volterra_eq hp (volterraMapSol_volterraMapOrbit α (glmMap μ r) x₀)
      (glmSlaveSol_glmSlaveOrbit α μ r (glmControllerH2 μ r p k) x y₀)
      fun _ _ ↦ ⟨hpole_all _, hpole_all _⟩
  have hq_bd : ∀ j : ℕ, |q j| ≤ (|μ| / c ^ 2) * |syncError x y j| ^ 2 := fun j ↦ by
    have hdx_pos : 0 < glmDenom μ r (x j) := lt_of_lt_of_le hc (hden_ge (x j))
    have hdy_pos : 0 < glmDenom μ r (y j) := lt_of_lt_of_le hc (hden_ge (y j))
    have hprod : c ^ 2 ≤ glmDenom μ r (x j) * glmDenom μ r (y j) := by
      rw [sq]; exact mul_le_mul (hden_ge (x j)) (hden_ge (y j)) hc.le hdx_pos.le
    change |μ * syncError x y j ^ 2 / (glmDenom μ r (x j) * glmDenom μ r (y j))| ≤ _
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (mul_pos hdx_pos hdy_pos)]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod).trans_eq (by ring)
  exact isSynchronized_iff.mpr (hunif (syncError x y) q herr hq_bd
    (by simpa [x, y, syncError_apply] using hxy))

end ControllersH1AndH2

/-! ### Wu–Baleanu Logistic Master–Slave Systems and Controllers $H_3$, $H_4$ -/

section WuBaleanuAndZeroRight

/-- Master trajectory of the Wu–Baleanu fractional logistic summation system
$$x(t) = x_0 + \sum_{j=1}^t \frac{\Gamma(t - j + \alpha)}{\Gamma(\alpha)\,\Gamma(t - j + 1)}
  \,\mu x(j - 1)(1 - x(j - 1)).$$ -/
noncomputable def wuBaleanuMasterOrbit (α μ x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => x₀ + ∑ j ∈ (Finset.range (t + 1)).attach,
      fracKernel α (t - j.1) *
        (μ * wuBaleanuMasterOrbit α μ x₀ j.1 * (1 - wuBaleanuMasterOrbit α μ x₀ j.1))
termination_by t => t
decreasing_by exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp j.2))

/-- Initial value of `wuBaleanuMasterOrbit` at $t = 0$. -/
@[simp, grind =]
theorem wuBaleanuMasterOrbit_zero (α μ x₀ : ℝ) : wuBaleanuMasterOrbit α μ x₀ 0 = x₀ := by
  simp [wuBaleanuMasterOrbit]

/-- Successor step of `wuBaleanuMasterOrbit`. -/
theorem wuBaleanuMasterOrbit_succ (α μ x₀ : ℝ) (t : ℕ) :
    wuBaleanuMasterOrbit α μ x₀ (t + 1) = x₀ + ∑ j ∈ Finset.range (t + 1),
      fracKernel α (t - j) *
        (μ * wuBaleanuMasterOrbit α μ x₀ j * (1 - wuBaleanuMasterOrbit α μ x₀ j)) := by
  conv_lhs => rw [wuBaleanuMasterOrbit]
  rw [Finset.sum_attach (Finset.range (t + 1)) fun j ↦ fracKernel α (t - j) *
    (μ * wuBaleanuMasterOrbit α μ x₀ j * (1 - wuBaleanuMasterOrbit α μ x₀ j))]

/-- Solution predicate for the Wu–Baleanu fractional logistic master system. -/
@[expose] def wuBaleanuMasterSol (α μ : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, x t =
    x 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (μ * x (j - 1) * (1 - x (j - 1)))

/-- Definitional characterization of `wuBaleanuMasterSol`. -/
theorem wuBaleanuMasterSol_def (α μ : ℝ) (x : ℕ → ℝ) :
    wuBaleanuMasterSol α μ x = (∀ t : ℕ, x t =
      x 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (μ * x (j - 1) * (1 - x (j - 1)))) := rfl

/-- Explicit Gamma-function formulation of `wuBaleanuMasterSol`. -/
theorem wuBaleanuMasterSol_iff_gamma (α μ : ℝ) (x : ℕ → ℝ) :
    wuBaleanuMasterSol α μ x ↔ ∀ t : ℕ, x t = x 0 + (Real.Gamma α)⁻¹ * ∑ j ∈ Finset.Icc 1 t,
      (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) *
        (μ * x (j - 1) * (1 - x (j - 1))) := by
  rw [wuBaleanuMasterSol_def]; exact forall_congr' fun _ ↦ by rw [volterra_sum_gamma]

/-- Uniqueness equivalence for `wuBaleanuMasterSol`. -/
@[simp, grind =]
theorem wuBaleanuMasterSol_iff_eq_orbit {α μ : ℝ} {x : ℕ → ℝ} :
    wuBaleanuMasterSol α μ x ↔ x = wuBaleanuMasterOrbit α μ (x 0) :=
  volterra_sol_iff_eq_orbit (F := fun _ u ↦ μ * u * (1 - u))
    (wuBaleanuMasterOrbit_zero α μ) (wuBaleanuMasterOrbit_succ α μ)

/-- Every `wuBaleanuMasterOrbit` satisfies `wuBaleanuMasterSol`. -/
theorem wuBaleanuMasterSol_wuBaleanuMasterOrbit (α μ x₀ : ℝ) :
    wuBaleanuMasterSol α μ (wuBaleanuMasterOrbit α μ x₀) :=
  wuBaleanuMasterSol_iff_eq_orbit.mpr (by rw [wuBaleanuMasterOrbit_zero])

/-- Controlled slave trajectory of the Wu–Baleanu fractional logistic summation system
$$y(t) = y_0 + \sum_{j=1}^t \frac{\Gamma(t - j + \alpha)}{\Gamma(\alpha)\,\Gamma(t - j + 1)}
  \bigl(\mu y(j - 1)(1 - y(j - 1)) + H(x(j - 1), y(j - 1))\bigr).$$ -/
noncomputable def wuBaleanuSlaveOrbit (α μ : ℝ) (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | t + 1 => y₀ + ∑ j ∈ (Finset.range (t + 1)).attach, fracKernel α (t - j.1) *
      (μ * wuBaleanuSlaveOrbit α μ H x y₀ j.1 * (1 - wuBaleanuSlaveOrbit α μ H x y₀ j.1) +
        H (x j.1) (wuBaleanuSlaveOrbit α μ H x y₀ j.1))
termination_by t => t
decreasing_by exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp j.2))

/-- Initial value of `wuBaleanuSlaveOrbit` at $t = 0$. -/
@[simp, grind =]
theorem wuBaleanuSlaveOrbit_zero (α μ : ℝ) (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ) :
    wuBaleanuSlaveOrbit α μ H x y₀ 0 = y₀ := by simp [wuBaleanuSlaveOrbit]

/-- Successor step of `wuBaleanuSlaveOrbit`. -/
theorem wuBaleanuSlaveOrbit_succ (α μ : ℝ) (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ) (t : ℕ) :
    wuBaleanuSlaveOrbit α μ H x y₀ (t + 1) = y₀ + ∑ j ∈ Finset.range (t + 1),
      fracKernel α (t - j) * (μ * wuBaleanuSlaveOrbit α μ H x y₀ j *
        (1 - wuBaleanuSlaveOrbit α μ H x y₀ j) + H (x j) (wuBaleanuSlaveOrbit α μ H x y₀ j)) := by
  conv_lhs => rw [wuBaleanuSlaveOrbit]
  rw [Finset.sum_attach (Finset.range (t + 1)) fun j ↦ fracKernel α (t - j) *
    (μ * wuBaleanuSlaveOrbit α μ H x y₀ j * (1 - wuBaleanuSlaveOrbit α μ H x y₀ j) +
      H (x j) (wuBaleanuSlaveOrbit α μ H x y₀ j))]

/-- Solution predicate for the controlled Wu–Baleanu fractional logistic slave system. -/
@[expose] def wuBaleanuSlaveSol (α μ : ℝ) (H : ℝ → ℝ → ℝ) (x y : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, y t = y 0 + ∑ j ∈ Finset.Icc 1 t,
    fracKernel α (t - j) * (μ * y (j - 1) * (1 - y (j - 1)) + H (x (j - 1)) (y (j - 1)))

/-- Definitional characterization of `wuBaleanuSlaveSol`. -/
theorem wuBaleanuSlaveSol_def (α μ : ℝ) (H : ℝ → ℝ → ℝ) (x y : ℕ → ℝ) :
    wuBaleanuSlaveSol α μ H x y = (∀ t : ℕ, y t = y 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * (μ * y (j - 1) * (1 - y (j - 1)) + H (x (j - 1)) (y (j - 1)))) := rfl

/-- Explicit Gamma-function formulation of `wuBaleanuSlaveSol`. -/
theorem wuBaleanuSlaveSol_iff_gamma (α μ : ℝ) (H : ℝ → ℝ → ℝ) (x y : ℕ → ℝ) :
    wuBaleanuSlaveSol α μ H x y ↔ ∀ t : ℕ, y t = y 0 + (Real.Gamma α)⁻¹ * ∑ j ∈ Finset.Icc 1 t,
      (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) *
        (μ * y (j - 1) * (1 - y (j - 1)) + H (x (j - 1)) (y (j - 1))) := by
  rw [wuBaleanuSlaveSol_def]; exact forall_congr' fun _ ↦ by rw [volterra_sum_gamma]

/-- Uniqueness equivalence for `wuBaleanuSlaveSol`. -/
@[simp, grind =]
theorem wuBaleanuSlaveSol_iff_eq_orbit {α μ : ℝ} {H : ℝ → ℝ → ℝ} {x y : ℕ → ℝ} :
    wuBaleanuSlaveSol α μ H x y ↔ y = wuBaleanuSlaveOrbit α μ H x (y 0) :=
  volterra_sol_iff_eq_orbit (F := fun j u ↦ μ * u * (1 - u) + H (x j) u)
    (wuBaleanuSlaveOrbit_zero α μ H x) (wuBaleanuSlaveOrbit_succ α μ H x)

/-- Every `wuBaleanuSlaveOrbit` satisfies `wuBaleanuSlaveSol`. -/
theorem wuBaleanuSlaveSol_wuBaleanuSlaveOrbit (α μ : ℝ) (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ) :
    wuBaleanuSlaveSol α μ H x (wuBaleanuSlaveOrbit α μ H x y₀) :=
  wuBaleanuSlaveSol_iff_eq_orbit.mpr (by rw [wuBaleanuSlaveOrbit_zero])

/-- Third feedback controller $H_3(x, y) = k (x - y) - p (x^2 - y^2)$. -/
@[expose] def glmControllerH3 (p k x y : ℝ) : ℝ := k * (x - y) - p * (x ^ 2 - y ^ 2)

/-- Unapplied functional form of `glmControllerH3`. -/
theorem glmControllerH3_def (p k : ℝ) :
    glmControllerH3 p k = fun x y ↦ k * (x - y) - p * (x ^ 2 - y ^ 2) := rfl

/-- Pointwise evaluation of `glmControllerH3`. -/
@[simp, grind =]
theorem glmControllerH3_apply (p k x y : ℝ) :
    glmControllerH3 p k x y = k * (x - y) - p * (x ^ 2 - y ^ 2) := rfl

/-- Fourth feedback controller $H_4(x, y) = k (x - y) + 2 p (x y - x^2)$. -/
@[expose] def glmControllerH4 (p k x y : ℝ) : ℝ := k * (x - y) + 2 * p * (x * y - x ^ 2)

/-- Unapplied functional form of `glmControllerH4`. -/
theorem glmControllerH4_def (p k : ℝ) :
    glmControllerH4 p k = fun x y ↦ k * (x - y) + 2 * p * (x * y - x ^ 2) := rfl

/-- Pointwise evaluation of `glmControllerH4`. -/
@[simp, grind =]
theorem glmControllerH4_apply (p k x y : ℝ) :
    glmControllerH4 p k x y = k * (x - y) + 2 * p * (x * y - x ^ 2) := rfl

private lemma syncError_wuBaleanu_volterra_eq {α μ : ℝ} {H : ℝ → ℝ → ℝ} {x y : ℕ → ℝ}
    (hx : wuBaleanuMasterSol α μ x) (hy : wuBaleanuSlaveSol α μ H x y) (t : ℕ) :
    syncError x y t = syncError x y 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) *
      (μ * x (j - 1) * (1 - x (j - 1)) - μ * y (j - 1) * (1 - y (j - 1)) -
        H (x (j - 1)) (y (j - 1))) := by
  have hxt := (wuBaleanuMasterSol_def α μ x ▸ hx) t
  have hyt := (wuBaleanuSlaveSol_def α μ H x y ▸ hy) t
  rw [syncError_apply, syncError_apply, hxt, hyt,
    show (x 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (μ * x (j - 1) * (1 - x (j - 1)))) -
        (y 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) *
          (μ * y (j - 1) * (1 - y (j - 1)) + H (x (j - 1)) (y (j - 1)))) =
      (x 0 - y 0) +
        (∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (μ * x (j - 1) * (1 - x (j - 1))) -
          ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) *
            (μ * y (j - 1) * (1 - y (j - 1)) + H (x (j - 1)) (y (j - 1)))) by ring,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← mul_sub]; congr 1; ring

/-- Global synchronization of the Wu–Baleanu master–slave pair under `glmControllerH3` on the
shifted gain interval $\mu < k < \mu + 2^\alpha$ when $0 < \alpha \le 1$ and $p = \mu$. -/
theorem wuBaleanu_sync_H3 {α μ p k : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hp : p = μ)
    (hklo : μ < k) (hkhi : k < μ + (2 : ℝ) ^ α) {x y : ℕ → ℝ}
    (hx : wuBaleanuMasterSol α μ x) (hy : wuBaleanuSlaveSol α μ (glmControllerH3 p k) x y) :
    IsSynchronized x y := by
  have hlin : linearVolterraSol α (1 + μ - k) (syncError x y) := by
    refine linearVolterraSol_iff_forall_eq.mpr fun t ↦ ?_
    rw [syncError_wuBaleanu_volterra_eq hx hy t]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [glmControllerH3_apply, hp, syncError_apply]; ring
  rw [isSynchronized_iff, linearVolterraSol_iff_eq.mp hlin]
  exact linearVolterraOrbit_tendsto_zero h0 h1 (by linarith) (by linarith) (syncError x y 0)

/-- Uniform local synchronization of the Wu–Baleanu master–slave pair under `glmControllerH4` on
the shifted gain interval $\mu < k < \mu + 2^\alpha$ when $0 < \alpha \le 1$ and $p = \mu$. -/
theorem wuBaleanu_sync_H4_local {α μ p k : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hp : p = μ)
    (hklo : μ < k) (hkhi : k < μ + (2 : ℝ) ^ α) :
    ∃ δ > 0, ∀ x y : ℕ → ℝ, wuBaleanuMasterSol α μ x →
      wuBaleanuSlaveSol α μ (glmControllerH4 p k) x y → |x 0 - y 0| < δ →
        IsSynchronized x y := by
  obtain ⟨δ, hδ, hunif⟩ := quadratic_volterra_tendsto_zero_uniform h0 h1
    (a := 1 + μ - k) (L := |μ|) (by linarith) (by linarith) (abs_nonneg μ)
  refine ⟨δ, hδ, fun x y hx hy hxy ↦ ?_⟩
  have herr : ∀ t : ℕ, syncError x y t = syncError x y 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * (((1 + μ - k) - 1) * syncError x y (j - 1) +
        μ * syncError x y (j - 1) ^ 2) := fun t ↦ by
    rw [syncError_wuBaleanu_volterra_eq hx hy t]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [glmControllerH4_apply, hp, syncError_apply]; ring
  exact isSynchronized_iff.mpr (hunif (syncError x y) (fun j ↦ μ * syncError x y j ^ 2)
    herr (fun j ↦ by rw [abs_mul, abs_pow]) (by simpa [syncError_apply] using hxy))

/-- Global synchronization at $r = 0$ for the standard fractional GLM master–slave pair under
`glmControllerH3` on the unshifted gain interval $\mu - 1 < k < \mu - 1 + 2^\alpha$ when
$0 < \alpha \le 1$ and $p = \mu$. -/
theorem glm_zero_right_sync_H3 {α μ p k : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hp : p = μ)
    (hklo : μ - 1 < k) (hkhi : k < μ - 1 + (2 : ℝ) ^ α) (x₀ y₀ : ℝ) :
    IsSynchronized (volterraMapOrbit α (glmMap μ 0) x₀)
      (glmSlaveOrbit α μ 0 (glmControllerH3 p k)
        (volterraMapOrbit α (glmMap μ 0) x₀) y₀) := by
  subst hp
  let x := volterraMapOrbit α (glmMap p 0) x₀
  let y := glmSlaveOrbit α p 0 (glmControllerH3 p k) x y₀
  have hlin : linearVolterraSol α (p - k) (syncError x y) := by
    refine linearVolterraSol_iff_forall_eq.mpr fun t ↦ ?_
    rw [syncError_glm_volterra_eq (volterraMapSol_volterraMapOrbit α (glmMap p 0) x₀)
      (glmSlaveSol_glmSlaveOrbit α p 0 (glmControllerH3 p k) x y₀)
      fun _ _ ↦ ⟨by rw [glmDenom_zero_right]; exact one_ne_zero,
        by rw [glmDenom_zero_right]; exact one_ne_zero⟩]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [glmDenom_zero_right, glmDenom_zero_right, glmControllerH3_apply, syncError_apply]
    dsimp [x, y]; ring
  rw [isSynchronized_iff, linearVolterraSol_iff_eq.mp hlin]
  exact linearVolterraOrbit_tendsto_zero h0 h1 (by linarith) (by linarith) (syncError x y 0)

/-- Uniform local synchronization at $r = 0$ for the standard fractional GLM master–slave pair
under `glmControllerH4` on the unshifted gain interval $\mu - 1 < k < \mu - 1 + 2^\alpha$ when
$0 < \alpha \le 1$ and $p = \mu$. -/
theorem glm_zero_right_sync_H4_local {α μ p k : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hp : p = μ)
    (hklo : μ - 1 < k) (hkhi : k < μ - 1 + (2 : ℝ) ^ α) :
    ∃ δ > 0, ∀ x₀ y₀ : ℝ, |x₀ - y₀| < δ →
      IsSynchronized (volterraMapOrbit α (glmMap μ 0) x₀)
        (glmSlaveOrbit α μ 0 (glmControllerH4 p k)
          (volterraMapOrbit α (glmMap μ 0) x₀) y₀) := by
  subst hp
  obtain ⟨δ, hδ, hunif⟩ := quadratic_volterra_tendsto_zero_uniform h0 h1
    (a := p - k) (L := |p|) (by linarith) (by linarith) (abs_nonneg p)
  refine ⟨δ, hδ, fun x₀ y₀ hxy ↦ ?_⟩
  let x := volterraMapOrbit α (glmMap p 0) x₀
  let y := glmSlaveOrbit α p 0 (glmControllerH4 p k) x y₀
  have herr : ∀ t : ℕ, syncError x y t = syncError x y 0 + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) * (((p - k) - 1) * syncError x y (j - 1) +
        p * syncError x y (j - 1) ^ 2) := fun t ↦ by
    rw [syncError_glm_volterra_eq (volterraMapSol_volterraMapOrbit α (glmMap p 0) x₀)
      (glmSlaveSol_glmSlaveOrbit α p 0 (glmControllerH4 p k) x y₀)
      fun _ _ ↦ ⟨by rw [glmDenom_zero_right]; exact one_ne_zero,
        by rw [glmDenom_zero_right]; exact one_ne_zero⟩]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [glmDenom_zero_right, glmDenom_zero_right, glmControllerH4_apply, syncError_apply]
    dsimp [x, y]; ring
  exact isSynchronized_iff.mpr (hunif (syncError x y) (fun j ↦ p * syncError x y j ^ 2)
    herr (fun j ↦ by rw [abs_mul, abs_pow]) (by simpa [x, y, syncError_apply] using hxy))

private lemma two_rpow_four_fifths_bounds :
    1741101 / 1000000 < (2 : ℝ) ^ (4 / 5 : ℝ) ∧ (2 : ℝ) ^ (4 / 5 : ℝ) < 1741102 / 1000000 := by
  have hpow : ((2 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = 16 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  constructor <;> (by_contra h; push Not at h)
  · have h5 := pow_le_pow_left₀ (by positivity) h 5; rw [hpow] at h5; norm_num at h5
  · have h5 := pow_le_pow_left₀ (by norm_num) h 5; rw [hpow] at h5; norm_num at h5

private lemma two_rpow_one_fifth_bounds :
    1148698 / 1000000 < (2 : ℝ) ^ (1 / 5 : ℝ) ∧ (2 : ℝ) ^ (1 / 5 : ℝ) < 1148699 / 1000000 := by
  have hpow : ((2 : ℝ) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  constructor <;> (by_contra h; push Not at h)
  · have h5 := pow_le_pow_left₀ (by positivity) h 5; rw [hpow] at h5; norm_num at h5
  · have h5 := pow_le_pow_left₀ (by norm_num) h 5; rw [hpow] at h5; norm_num at h5

/-- Explicit gain-interval enclosure and synchronization verification for the Wu–Baleanu
benchmark at $\alpha = 4 / 5$, $\mu = p = 5 / 2$, $k = 4$, $x_0 = 1 / 5$, and $y_0 = 3 / 10$
(with exact upper-endpoint enclosure $5 / 2 + 2^{4 / 5} \in (4.241101, 4.241102)$). -/
theorem wuBaleanu_note1_example :
    (5 / 2 : ℝ) < 4 ∧ (4 : ℝ) < 5 / 2 + (2 : ℝ) ^ (4 / 5 : ℝ) ∧
      4241101 / 1000000 < 5 / 2 + (2 : ℝ) ^ (4 / 5 : ℝ) ∧
      5 / 2 + (2 : ℝ) ^ (4 / 5 : ℝ) < 4241102 / 1000000 ∧
      IsSynchronized (wuBaleanuMasterOrbit (4 / 5) (5 / 2) (1 / 5))
        (wuBaleanuSlaveOrbit (4 / 5) (5 / 2) (glmControllerH3 (5 / 2) 4)
          (wuBaleanuMasterOrbit (4 / 5) (5 / 2) (1 / 5)) (3 / 10)) := by
  obtain ⟨hlo, hhi⟩ := two_rpow_four_fifths_bounds
  refine ⟨by norm_num, by linarith, by linarith, by linarith, ?_⟩
  exact wuBaleanu_sync_H3 (by norm_num) (by norm_num) rfl (by norm_num) (by linarith)
    (wuBaleanuMasterSol_wuBaleanuMasterOrbit (4 / 5) (5 / 2) (1 / 5))
    (wuBaleanuSlaveSol_wuBaleanuSlaveOrbit (4 / 5) (5 / 2) (glmControllerH3 (5 / 2) 4) _ (3 / 10))

private lemma wuBaleanuMasterOrbit_one_step (μ x₀ : ℝ) (t : ℕ) :
    wuBaleanuMasterOrbit 1 μ x₀ (t + 1) = wuBaleanuMasterOrbit 1 μ x₀ t +
      μ * wuBaleanuMasterOrbit 1 μ x₀ t * (1 - wuBaleanuMasterOrbit 1 μ x₀ t) := by
  rw [wuBaleanuMasterOrbit_succ, Finset.sum_range_succ, fracKernel_one, one_mul, ← add_assoc]
  congr 1; cases t with
  | zero => simp
  | succ t =>
    rw [wuBaleanuMasterOrbit_succ]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [fracKernel_one]

private lemma wuBaleanuSlaveOrbit_one_step (μ : ℝ) (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ)
    (t : ℕ) :
    wuBaleanuSlaveOrbit 1 μ H x y₀ (t + 1) = wuBaleanuSlaveOrbit 1 μ H x y₀ t +
      μ * wuBaleanuSlaveOrbit 1 μ H x y₀ t * (1 - wuBaleanuSlaveOrbit 1 μ H x y₀ t) +
        H (x t) (wuBaleanuSlaveOrbit 1 μ H x y₀ t) := by
  rw [wuBaleanuSlaveOrbit_succ, Finset.sum_range_succ, fracKernel_one, one_mul]
  cases t with
  | zero => simp [wuBaleanuSlaveOrbit_zero]; ring
  | succ t =>
    rw [wuBaleanuSlaveOrbit_succ]
    have hsum : ∑ j ∈ Finset.range (t + 1), fracKernel 1 (t + 1 - j) *
        (μ * wuBaleanuSlaveOrbit 1 μ H x y₀ j * (1 - wuBaleanuSlaveOrbit 1 μ H x y₀ j) +
          H (x j) (wuBaleanuSlaveOrbit 1 μ H x y₀ j)) =
      ∑ j ∈ Finset.range (t + 1), fracKernel 1 (t - j) *
        (μ * wuBaleanuSlaveOrbit 1 μ H x y₀ j * (1 - wuBaleanuSlaveOrbit 1 μ H x y₀ j) +
          H (x j) (wuBaleanuSlaveOrbit 1 μ H x y₀ j)) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [fracKernel_one]
    rw [hsum]; ring

private def note2LogisticQ : ℕ → ℚ
  | 0 => 3 / 20
  | t + 1 => 4 * note2LogisticQ t * (1 - note2LogisticQ t)

private lemma note2LogisticQ_step_den_dvd {q : ℚ} (hdvd : 5 ∣ q.den) :
    5 ∣ (4 * q * (1 - q)).den := by
  let q' : ℚ := 4 * q * (1 - q)
  have hq_eq : (q'.num : ℤ) * (q.den : ℤ) ^ 2 =
      (q'.den : ℤ) * (4 * q.num * ((q.den : ℤ) - q.num)) := by
    have hrat : ((q'.num : ℤ) * (q.den : ℤ) ^ 2 : ℚ) =
        ((q'.den : ℤ) * (4 * q.num * ((q.den : ℤ) - q.num)) : ℚ) := by
      calc ((q'.num : ℤ) * (q.den : ℤ) ^ 2 : ℚ)
          = (q'.num : ℚ) * (q.den : ℚ) ^ 2 := by push_cast; rfl
        _ = (q' * (q'.den : ℚ)) * (q.den : ℚ) ^ 2 := by rw [Rat.mul_den_eq_num]
        _ = (q'.den : ℚ) * (4 * (q * (q.den : ℚ)) * ((q.den : ℚ) - q * (q.den : ℚ))) := by
            dsimp [q']; ring
        _ = ((q'.den : ℤ) * (4 * q.num * ((q.den : ℤ) - q.num)) : ℚ) := by
            rw [Rat.mul_den_eq_num]; push_cast; ring
    exact_mod_cast hrat
  have hnat : q'.num.natAbs * q.den ^ 2 =
      q'.den * (4 * q.num.natAbs * ((q.den : ℤ) - q.num).natAbs) := by
    have h := congrArg Int.natAbs hq_eq
    simpa [Int.natAbs_mul, Int.natAbs_pow, show (4 : ℤ).natAbs = 4 from rfl] using h
  have hp5 : Nat.Prime 5 := by decide
  have h5_rhs : 5 ∣ q'.den * (4 * q.num.natAbs * ((q.den : ℤ) - q.num).natAbs) := by
    rw [← hnat]
    exact dvd_mul_of_dvd_right (dvd_pow hdvd (by decide)) _
  rcases hp5.dvd_mul.mp h5_rhs with h | h
  · exact h
  · exfalso
    have h5q : 5 ∣ q.num.natAbs := by
      rcases hp5.dvd_mul.mp h with h4q | hdiff
      · rcases hp5.dvd_mul.mp h4q with h4 | hnum
        · exact absurd h4 (by decide)
        · exact hnum
      · have h5i : (5 : ℤ) ∣ (q.den : ℤ) - q.num := Int.natCast_dvd.mpr hdiff
        have h5num : (5 : ℤ) ∣ q.num :=
          (Int.dvd_iff_dvd_of_dvd_sub h5i).mp (Int.natCast_dvd_natCast.mpr hdvd)
        exact Int.natCast_dvd.mp h5num
    have h5gcd : 5 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h5q hdvd
    rw [q.reduced] at h5gcd
    omega

private lemma note2LogisticQ_bounds (t : ℕ) :
    0 < note2LogisticQ t ∧ note2LogisticQ t < 1 ∧ 5 ∣ (note2LogisticQ t).den := by
  induction t with
  | zero =>
    refine ⟨by norm_num [note2LogisticQ], by norm_num [note2LogisticQ], ?_⟩
    have h0_eq : (note2LogisticQ 0).num * 20 = 3 * ((note2LogisticQ 0).den : ℤ) := by
      have hrat : (((note2LogisticQ 0).num * 20 : ℤ) : ℚ) =
          ((3 * ((note2LogisticQ 0).den : ℤ) : ℤ) : ℚ) := by
        calc (((note2LogisticQ 0).num * 20 : ℤ) : ℚ)
            = (note2LogisticQ 0 * ((note2LogisticQ 0).den : ℚ)) * 20 := by
                push_cast; rw [Rat.mul_den_eq_num]
          _ = ((3 * ((note2LogisticQ 0).den : ℤ) : ℤ) : ℚ) := by
                rw [note2LogisticQ]; push_cast; ring
      exact_mod_cast hrat
    have h5_3d : 5 ∣ 3 * (note2LogisticQ 0).den := by
      have h5z : (5 : ℤ) ∣ 3 * ((note2LogisticQ 0).den : ℤ) := by
        rw [← h0_eq]
        exact dvd_mul_of_dvd_right (by decide : (5 : ℤ) ∣ 20) _
      exact Int.natCast_dvd_natCast.mp h5z
    exact ((by decide : Nat.Prime 5).dvd_mul.mp h5_3d).resolve_left (by decide)
  | succ t ih =>
    obtain ⟨h0, h1, hdvd⟩ := ih
    have h5_den : 5 ∣ (note2LogisticQ (t + 1)).den := note2LogisticQ_step_den_dvd hdvd
    have hpos : 0 < note2LogisticQ (t + 1) := by rw [note2LogisticQ]; nlinarith
    have hle : note2LogisticQ (t + 1) ≤ 1 := by
      have hsq : 0 ≤ (2 * note2LogisticQ t - 1) ^ 2 := sq_nonneg _
      rw [note2LogisticQ]; linarith
    have hne : note2LogisticQ (t + 1) ≠ 1 := fun heq ↦ by
      have hden1 : (note2LogisticQ (t + 1)).den = 1 := by rw [heq]; rfl
      rw [hden1] at h5_den
      omega
    exact ⟨hpos, lt_of_le_of_ne hle hne, h5_den⟩

private lemma wuBaleanuMasterOrbit_note2_eq (t : ℕ) :
    (3 / 4 : ℝ) * wuBaleanuMasterOrbit 1 3 (1 / 5) t = (note2LogisticQ t : ℝ) := by
  induction t with
  | zero => simp [note2LogisticQ]; norm_num
  | succ t ih =>
    rw [wuBaleanuMasterOrbit_one_step, note2LogisticQ]
    push_cast; rw [← ih]; ring

private lemma wuBaleanu_note2_sync :
    IsSynchronized (wuBaleanuMasterOrbit 1 3 (1 / 5))
      (wuBaleanuSlaveOrbit 1 3 (glmControllerH3 (29 / 10) 3)
        (wuBaleanuMasterOrbit 1 3 (1 / 5)) (3 / 10)) := by
  let x := wuBaleanuMasterOrbit 1 3 (1 / 5)
  let y := wuBaleanuSlaveOrbit 1 3 (glmControllerH3 (29 / 10) 3) x (3 / 10)
  let E := syncError x y
  have hx_bounds : ∀ t : ℕ, 0 < x t ∧ x t < 4 / 3 := fun t ↦ by
    obtain ⟨h0, h1, _⟩ := note2LogisticQ_bounds t
    have h0r : (0 : ℝ) < (note2LogisticQ t : ℝ) := by exact_mod_cast h0
    have h1r : (note2LogisticQ t : ℝ) < 1 := by exact_mod_cast h1
    have hEq := wuBaleanuMasterOrbit_note2_eq t
    dsimp [x]; constructor <;> linarith
  have hE0 : E 0 = -(1 / 10) := by
    simp [E, x, y, syncError_apply]; norm_num
  have hE_step : ∀ t : ℕ, E (t + 1) = (1 - (x t + y t) / 10) * E t := fun t ↦ by
    rw [show E (t + 1) = syncError x y (t + 1) from rfl,
      show E t = syncError x y t from rfl, syncError_apply, syncError_apply]
    dsimp [x, y]
    rw [wuBaleanuMasterOrbit_one_step, wuBaleanuSlaveOrbit_one_step, glmControllerH3_apply]
    ring
  have hE_bounds : ∀ t : ℕ,
      -(1 / 10 : ℝ) ≤ E t ∧ E t < 0 ∧
        -E (t + 1) ≤ (1 - x t / 5) * (-E t) ∧ -E (t + 1) ≤ -E t := by
    have hinv : ∀ t : ℕ, -(1 / 10 : ℝ) ≤ E t ∧ E t < 0 := fun t ↦ by
      induction t with
      | zero => rw [hE0]; constructor <;> norm_num
      | succ t ih =>
        obtain ⟨hx0, hx1⟩ := hx_bounds t
        obtain ⟨hElo, hEhi⟩ := ih
        have hy_eq : y t = x t - E t := by simp [E, syncError_apply]
        have hxy_lo : 2 * x t < x t + y t := by linarith
        have hxy_hi : x t + y t < 8 / 3 + 1 / 10 := by linarith
        have hm_lo : 0 < 1 - (x t + y t) / 10 := by linarith
        have hm_lt1 : 1 - (x t + y t) / 10 < 1 := by linarith
        rw [hE_step]
        exact ⟨by nlinarith, mul_neg_of_pos_of_neg hm_lo hEhi⟩
    intro t
    obtain ⟨hx0, _⟩ := hx_bounds t
    obtain ⟨hElo, hEhi⟩ := hinv t
    have hy_eq : y t = x t - E t := by simp [E, syncError_apply]
    have hm_hi : 1 - (x t + y t) / 10 < 1 - x t / 5 := by linarith
    have hm_lt1 : 1 - (x t + y t) / 10 < 1 := by linarith
    refine ⟨hElo, hEhi, ?_, ?_⟩
    · rw [hE_step]; nlinarith
    · rw [hE_step]; nlinarith
  let u : ℕ → ℝ := fun t ↦ -E t
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun t ↦ (hE_bounds t).2.2.2
  have hu_bdd : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨t, rfl⟩; linarith [(hE_bounds t).2.1]⟩
  let L : ℝ := ⨅ t : ℕ, u t
  have hL_tend : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hL_nonneg : 0 ≤ L := le_ciInf fun t ↦ by linarith [(hE_bounds t).2.1]
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    have hsum_le : ∀ N : ℕ, ∑ t ∈ Finset.range N, x t ≤ 1 / (2 * L) := fun N ↦ by
      have hterm : ∀ t : ℕ, L * x t ≤ 5 * (u t - u (t + 1)) := fun t ↦ by
        have hLu : L ≤ u t := ciInf_le hu_bdd t
        have hx0 : 0 ≤ x t := (hx_bounds t).1.le
        have hstep : x t * u t ≤ 5 * (u t - u (t + 1)) := by
          have := (hE_bounds t).2.2.1; dsimp [u]; linarith
        exact (mul_le_mul_of_nonneg_right hLu hx0).trans (by linarith)
      have htot : L * ∑ t ∈ Finset.range N, x t ≤ 5 * (u 0 - u N) := by
        rw [Finset.mul_sum]
        calc ∑ t ∈ Finset.range N, L * x t
            ≤ ∑ t ∈ Finset.range N, 5 * (u t - u (t + 1)) :=
              Finset.sum_le_sum fun t _ ↦ hterm t
          _ = 5 * ∑ t ∈ Finset.range N, (u t - u (t + 1)) := by rw [← Finset.mul_sum]
          _ = 5 * (u 0 - u N) := by rw [Finset.sum_range_sub' u N]
      have hu0 : u 0 = 1 / 10 := by dsimp [u]; linarith [hE0]
      have huN : 0 ≤ u N := by dsimp [u]; linarith [(hE_bounds N).2.1]
      exact (le_div_iff₀' (mul_pos two_pos hL_pos)).mpr (by linarith)
    have hx_summable : Summable x :=
      summable_of_sum_range_le (fun t ↦ (hx_bounds t).1.le) hsum_le
    have hx_tend : Tendsto x atTop (𝓝 0) := hx_summable.tendsto_atTop_zero
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hx_tend (1 / 3) (by norm_num)
    have hT_ge : ∀ k : ℕ, x T ≤ x (k + T) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : x (k + T) < 1 / 3 := by
          have := hT (k + T) (Nat.le_add_left T k)
          rw [Real.dist_eq, sub_zero, abs_of_pos (hx_bounds (k + T)).1] at this
          exact this
        have hx_pos : 0 < x (k + T) := (hx_bounds (k + T)).1
        rw [Nat.succ_add]
        dsimp [x] at *; rw [wuBaleanuMasterOrbit_one_step]
        nlinarith
    have hx_shift : Tendsto (fun k : ℕ ↦ x (k + T)) atTop (𝓝 0) :=
      hx_tend.comp (tendsto_add_atTop_nat T)
    have hxT_le : x T ≤ 0 := ge_of_tendsto hx_shift (Eventually.of_forall hT_ge)
    linarith [(hx_bounds T).1]
  rw [hL_zero] at hL_tend
  rw [isSynchronized_iff]
  change Tendsto E atTop (𝓝 0)
  simpa [u] using hL_tend.neg

/-- Exact parameter and trajectory verification for Note 2 (`GLM-Arxiv.tex:408–409`): at
$\alpha = 1$, $\mu = 3$, $p = 2.9$, $k = 3$, $x_0 = 0.2$, and $y_0 = 0.3$, both parameter
hypotheses $p = \mu$ and $\mu < k < \mu + 2^\alpha$ fail, yet the Wu–Baleanu master and slave
trajectories synchronize. -/
theorem wuBaleanu_note2_example :
    (29 / 10 : ℝ) ≠ 3 ∧ (3 : ℝ) ∉ Set.Ioo 3 (3 + (2 : ℝ) ^ (1 : ℝ)) ∧
      (1 / 5 : ℝ) ≠ 3 / 10 ∧
      IsSynchronized (wuBaleanuMasterOrbit 1 3 (1 / 5))
        (wuBaleanuSlaveOrbit 1 3 (glmControllerH3 (29 / 10) 3)
          (wuBaleanuMasterOrbit 1 3 (1 / 5)) (3 / 10)) :=
  ⟨by norm_num, fun h ↦ lt_irrefl _ h.1, by norm_num, wuBaleanu_note2_sync⟩

/-- Sufficiency without necessity of the parameter conditions $p = \mu$ and
$\mu < k < \mu + 2^\alpha$: instantiated by the exact Note 2 benchmark of Wu–Baleanu
($\alpha = 1$, $\mu = 3$, $p = 2.9 \neq \mu$, $k = 3 \notin (\mu, \mu + 2^\alpha)$,
$x_0 = 0.2 \neq 0.3 = y_0$). -/
theorem wuBaleanu_sufficient_not_necessary :
    ∃ α μ p k x₀ y₀ : ℝ, 0 < α ∧ α ≤ 1 ∧ p ≠ μ ∧
      k ∉ Set.Ioo μ (μ + (2 : ℝ) ^ α) ∧ x₀ ≠ y₀ ∧
      IsSynchronized (wuBaleanuMasterOrbit α μ x₀)
        (wuBaleanuSlaveOrbit α μ (glmControllerH3 p k) (wuBaleanuMasterOrbit α μ x₀) y₀) := by
  obtain ⟨hp, hk, hxy, hsync⟩ := wuBaleanu_note2_example
  exact ⟨1, 3, 29 / 10, 3, 1 / 5, 3 / 10, one_pos, le_rfl, hp, hk, hxy, hsync⟩

end WuBaleanuAndZeroRight

/-! ### Numerical Gain Bounds and Synchronization Examples -/

section NumericalExamples

/-- Gain-interval bounds $-1 + 2^{4 / 5} \in (0.741101, 0.741102)$, membership
$7 / 10 \in (-1, -1 + 2^{4 / 5})$, and global synchronization under `glmControllerH1` at
$\alpha = 4 / 5$, $\mu = p = 19 / 5$, $r = 1 / 10$, and $k = 7 / 10$. -/
theorem example_6_1_gain_bounds :
    741101 / 1000000 < -1 + (2 : ℝ) ^ (4 / 5 : ℝ) ∧
      -1 + (2 : ℝ) ^ (4 / 5 : ℝ) < 741102 / 1000000 ∧
      (7 / 10 : ℝ) ∈ Set.Ioo (-1) (-1 + (2 : ℝ) ^ (4 / 5 : ℝ)) ∧
      ∀ x y : ℕ → ℝ,
        volterraMapSol (4 / 5) (glmMap (19 / 5) (1 / 10)) x →
        glmSlaveSol (4 / 5) (19 / 5) (1 / 10)
          (glmControllerH1 (19 / 5) (1 / 10) (19 / 5) (7 / 10)) x y →
        (∀ t : ℕ, glmDenom (19 / 5) (1 / 10) (x t) ≠ 0 ∧
          glmDenom (19 / 5) (1 / 10) (y t) ≠ 0) →
        IsSynchronized x y := by
  obtain ⟨hlo, hhi⟩ := two_rpow_four_fifths_bounds
  refine ⟨by linarith, by linarith, ⟨by norm_num, by linarith⟩, fun x y hx hy hpole ↦ ?_⟩
  exact glm_sync_H1 (by norm_num) (by norm_num) rfl (by norm_num) (by linarith) hx hy hpole

/-- Gain-interval bounds $-1 + 2^{1 / 5} \in (0.148698, 0.148699)$, membership
$-1 / 2 \in (-1, -1 + 2^{1 / 5})$, and local synchronization under `glmControllerH2` at
$\alpha = 1 / 5$, $\mu = p = -19 / 5$, $r = 7 / 2$, and $k = -1 / 2$ around any bounded master
trajectory uniformly separated from the poles of `glmMap (-19 / 5) (7 / 2)`. -/
theorem example_6_2_gain_bounds_and_local_sync :
    148698 / 1000000 < -1 + (2 : ℝ) ^ (1 / 5 : ℝ) ∧
      -1 + (2 : ℝ) ^ (1 / 5 : ℝ) < 148699 / 1000000 ∧
      (-1 / 2 : ℝ) ∈ Set.Ioo (-1) (-1 + (2 : ℝ) ^ (1 / 5 : ℝ)) ∧
      ∀ x : ℕ → ℝ,
        volterraMapSol (1 / 5) (glmMap (-19 / 5) (7 / 2)) x →
        (∃ M : ℝ, ∀ t : ℕ, |x t| ≤ M) →
        (∃ δp > 0, ∀ t : ℕ, δp ≤ |glmDenom (-19 / 5) (7 / 2) (x t)|) →
        ∃ δ > 0, ∀ y : ℕ → ℝ,
          glmSlaveSol (1 / 5) (-19 / 5) (7 / 2)
            (glmControllerH2 (-19 / 5) (7 / 2) (-19 / 5) (-1 / 2)) x y →
          |x 0 - y 0| < δ →
          (∀ t : ℕ, glmDenom (-19 / 5) (7 / 2) (y t) ≠ 0) ∧
            IsSynchronized x y := by
  obtain ⟨hlo, hhi⟩ := two_rpow_one_fifth_bounds
  refine ⟨by linarith, by linarith, ⟨by norm_num, by linarith⟩, fun x hx hbd hpole ↦ ?_⟩
  exact glm_sync_H2_local (by norm_num) (by norm_num) rfl (by norm_num) (by linarith) hx hbd hpole

end NumericalExamples

end Papers.arxiv_2409_07174
