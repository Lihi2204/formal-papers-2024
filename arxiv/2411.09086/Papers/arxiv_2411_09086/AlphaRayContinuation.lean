module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.Continuation

/-!
# The Uniform $\alpha$-Ray Condition, Backward Light-Cone Geometry, and Blowup

Uniform $\alpha$-ray condition, backward light-cone triangle
`backwardConeTriangle` (`\eqref{Ddel}`), non-accumulation of interaction times under
`AlphaRayConditionAt`, and contrapositive $BV$-blowup characterization from Section 6 of Manas
Bhatnagar and Robin Young, *Weak\* solutions III: A
convergent front tracking scheme* (`arXiv:2411.09086`), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 3. The Uniform $\alpha$-Ray Condition -/

section AlphaRayCondition

variable {N : ℕ}

/-- Ray trace $V_\alpha(t) := U^\varepsilon(t, x_* + \alpha(t - t_*))$ along the characteristic ray
of slope $\alpha$ terminating at $(x_*, t_*)$. -/
def rayTrace (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)) (xStar tStar α t : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  u t (xStar + α * (t - tStar))

theorem rayTrace_def (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)) (xStar tStar α t : ℝ) :
    rayTrace u xStar tStar α t = u t (xStar + α * (t - tStar)) := by
  rw [rayTrace]

/-- The $\alpha$-ray condition at $(x_*, t_*)$: $\lim_{t \to t_*^-} V_\alpha(t)$ exists uniformly
for $\alpha$ in compact intervals $[a, b]$. -/
def AlphaRayConditionAt (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)) (xStar tStar : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b →
    ∃ V : ℝ → EuclideanSpace ℝ (Fin N),
      TendstoUniformlyOn (fun t α ↦ rayTrace u xStar tStar α t) V (𝓝[<] tStar) (Set.Icc a b)

theorem alphaRayConditionAt_def (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)) (xStar tStar : ℝ) :
    AlphaRayConditionAt u xStar tStar ↔
      ∀ a b : ℝ, a ≤ b →
        ∃ V : ℝ → EuclideanSpace ℝ (Fin N),
          TendstoUniformlyOn (fun t α ↦ rayTrace u xStar tStar α t) V (𝓝[<] tStar) (Set.Icc a b) :=
  Iff.rfl

/-- Metric $\varepsilon$-$\delta$ characterization of `AlphaRayConditionAt`. -/
theorem alphaRayConditionAt_iff_metric (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)) (xStar tStar : ℝ) :
    AlphaRayConditionAt u xStar tStar ↔
      ∀ a b : ℝ, a ≤ b →
        ∃ V : ℝ → EuclideanSpace ℝ (Fin N),
          ∀ η > 0, ∃ δ > 0, ∀ t, tStar - δ < t → t < tStar →
            ∀ α ∈ Set.Icc a b, ‖rayTrace u xStar tStar α t - V α‖ < η := by
  refine forall₃_congr fun a b _ ↦ exists_congr fun V ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]
  refine forall₂_congr fun η _ ↦ ?_
  rw [(nhdsLT_basis tStar).eventually_iff]
  constructor
  · rintro ⟨b₀, hb₀, h⟩
    refine ⟨tStar - b₀, sub_pos.mpr hb₀, fun t ht1 ht2 α hα ↦ ?_⟩
    have h1 := h ⟨by linarith, ht2⟩ α hα
    rw [dist_comm, dist_eq_norm] at h1
    exact h1
  · rintro ⟨δ, hδ, h⟩
    refine ⟨tStar - δ, sub_lt_self tStar hδ, fun t ht α hα ↦ ?_⟩
    have h1 := h t ht.1 ht.2 α hα
    rw [dist_comm, dist_eq_norm]
    exact h1

/-- Uniform oscillation bound near $t_*^-$ implied by `AlphaRayConditionAt`. -/
theorem AlphaRayConditionAt.exists_oscillation_lt {u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)}
    {xStar tStar : ℝ} (hray : AlphaRayConditionAt u xStar tStar)
    {a b : ℝ} (hab : a ≤ b) {η : ℝ} (hη : 0 < η) :
    ∃ t₀ < tStar, ∀ t₁ ∈ Ioo t₀ tStar, ∀ t₂ ∈ Ioo t₀ tStar, ∀ α ∈ Set.Icc a b,
      ‖rayTrace u xStar tStar α t₁ - rayTrace u xStar tStar α t₂‖ < η := by
  obtain ⟨V, hV⟩ := (alphaRayConditionAt_iff_metric u xStar tStar).mp hray a b hab
  obtain ⟨δ, hδ, hbd⟩ := hV (η / 2) (half_pos hη)
  refine ⟨tStar - δ, by linarith, fun t₁ ht₁ t₂ ht₂ α hα ↦ ?_⟩
  have h1 := hbd t₁ ht₁.1 ht₁.2 α hα
  have h2 := hbd t₂ ht₂.1 ht₂.2 α hα
  have hrev : ‖V α - rayTrace u xStar tStar α t₂‖ = ‖rayTrace u xStar tStar α t₂ - V α‖ :=
    norm_sub_rev _ _
  calc ‖rayTrace u xStar tStar α t₁ - rayTrace u xStar tStar α t₂‖
    _ = ‖(rayTrace u xStar tStar α t₁ - V α) + (V α - rayTrace u xStar tStar α t₂)‖ := by
        congr 1; abel
    _ ≤ ‖rayTrace u xStar tStar α t₁ - V α‖ + ‖V α - rayTrace u xStar tStar α t₂‖ :=
        norm_add_le _ _
    _ = ‖rayTrace u xStar tStar α t₁ - V α‖ + ‖rayTrace u xStar tStar α t₂ - V α‖ := by
        rw [hrev]
    _ < η / 2 + η / 2 := add_lt_add h1 h2
    _ = η := add_halves η

end AlphaRayCondition

/-! ### 4. Backward Light-Cone Triangle $D_\Delta$, No Finite Accumulation, and Blowup -/

section NoAccumulationAndBlowup

variable {N : ℕ}

/-- Backward light-cone triangle
$D_\Delta := \{(x, t) : t_{\mathrm{base}} \le t \le t_\infty,\;
x_\infty + \overline{\lambda}(t - t_\infty) \le x \le x_\infty + \underline{\lambda}(t -
t_\infty)\}$
with apex $(x_\infty, t_\infty)$ and characteristic speed bounds $[\underline{\lambda},
  \overline{\lambda}]$. -/
def backwardConeTriangle (xInf tInf tBase lamMin lamMax : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | tBase ≤ p.2 ∧ p.2 ≤ tInf ∧
    xInf + lamMax * (p.2 - tInf) ≤ p.1 ∧ p.1 ≤ xInf + lamMin * (p.2 - tInf)}

theorem mem_backwardConeTriangle_iff {xInf tInf tBase lamMin lamMax x t : ℝ} :
    (x, t) ∈ backwardConeTriangle xInf tInf tBase lamMin lamMax ↔
      tBase ≤ t ∧ t ≤ tInf ∧
      xInf + lamMax * (t - tInf) ≤ x ∧ x ≤ xInf + lamMin * (t - tInf) := Iff.rfl

/-- At the apex time $t = t_\infty$, the backward light-cone slice collapses to $\{x_\infty\}$. -/
theorem backwardConeTriangle_slice_at_apex {xInf tInf tBase lamMin lamMax x : ℝ} :
    (x, tInf) ∈ backwardConeTriangle xInf tInf tBase lamMin lamMax ↔
      tBase ≤ tInf ∧ x = xInf := by
  simp only [mem_backwardConeTriangle_iff, sub_self, mul_zero, add_zero, le_rfl, true_and]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, le_antisymm h3 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.ge, h2.le⟩⟩

/-- Ray parametrization of `backwardConeTriangle` for $t < t_\infty$. -/
theorem backwardConeTriangle_ray_parametrization {xInf tInf tBase lamMin lamMax x t : ℝ}
    (ht : t < tInf) :
    (x, t) ∈ backwardConeTriangle xInf tInf tBase lamMin lamMax ↔
      tBase ≤ t ∧ ∃ α ∈ Set.Icc lamMin lamMax, x = xInf + α * (t - tInf) := by
  have hneg : t - tInf < 0 := sub_neg.mpr ht
  constructor
  · rintro ⟨htb, _, hlo, hhi⟩
    refine ⟨htb, (x - xInf) / (t - tInf), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff_of_neg hneg]; linarith
    · rw [div_le_iff_of_neg hneg]; linarith
    · rw [div_mul_cancel₀ _ hneg.ne]; ring
  · rintro ⟨htb, α, ⟨hmin, hmax⟩, rfl⟩
    refine ⟨htb, ht.le, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonpos_right hmax hneg.le]
    · linarith [mul_le_mul_of_nonpos_right hmin hneg.le]

/-- Backward cone invariance for speeds $s \in [\underline{\lambda}, \overline{\lambda}]$. -/
theorem backwardConeTriangle_cone_invariance {xInf tInf tBase lamMin lamMax x₁ t₁ t₀ s : ℝ}
    (hp : (x₁, t₁) ∈ backwardConeTriangle xInf tInf tBase lamMin lamMax)
    (ht₀ : tBase ≤ t₀) (ht01 : t₀ ≤ t₁) (hs : s ∈ Set.Icc lamMin lamMax) :
    (x₁ - s * (t₁ - t₀), t₀) ∈ backwardConeTriangle xInf tInf tBase lamMin lamMax := by
  refine ⟨ht₀, ht01.trans hp.2.1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr ht01); linarith [hp.2.2.1]
  · have := mul_le_mul_of_nonneg_right hs.1 (sub_nonneg.mpr ht01); linarith [hp.2.2.2]

/-- Two rays with distinct speeds $s_1 \ne s_2$ terminating at $(x_\infty, t_\infty)$ cannot
intersect at any time $t < t_\infty$. -/
theorem rays_to_apex_disjoint_before_apex {xInf tInf s₁ s₂ t : ℝ}
    (hne : s₁ ≠ s₂) (ht : t < tInf) :
    xInf + s₁ * (t - tInf) ≠ xInf + s₂ * (t - tInf) := by
  intro heq; have h0 : (s₁ - s₂) * (t - tInf) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact hne (sub_eq_zero.mp h1)
  · linarith

private lemma jump_norm_le_of_ray_oscillation_aux (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) {xInf tInf tLo tHi lamMin lamMax η tStar : ℝ}
    (hosc : ∀ t₁ ∈ Ioo tLo tHi, ∀ t₂ ∈ Ioo tLo tHi, ∀ α ∈ Set.Icc lamMin lamMax,
      ‖rayTrace (waveSeqRealization uLeft Γ) xInf tInf α t₁ -
        rayTrace (waveSeqRealization uLeft Γ) xInf tInf α t₂‖ < η)
    (j₀ : Fin Γ.count)
    (hisol : ∀ j : Fin Γ.count, (Γ.waves j).pos tStar = (Γ.waves j₀).pos tStar → j = j₀)
    (α : ℝ) (hα_mem : α ∈ Set.Icc lamMin lamMax)
    (hα_pos : xInf + α * (tStar - tInf) = (Γ.waves j₀).pos tStar)
    (hα_ne_spd : α ≠ (Γ.waves j₀).speed)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_t0 : δ < tStar - tLo) (hδ_tHi : δ < tHi - tStar)
    (hdrift : ∀ j : Fin Γ.count, j ≠ j₀ →
      |α - (Γ.waves j).speed| * δ < |(Γ.waves j₀).pos tStar - (Γ.waves j).pos tStar|) :
    ‖(Γ.waves j₀).rightLevel - (Γ.waves j₀).leftLevel‖ < η := by
  have hother_eq : ∀ j : Fin Γ.count, j ≠ j₀ →
      heavisideMidpoint ((xInf + α * ((tStar + δ) - tInf)) - (Γ.waves j).pos (tStar + δ)) =
        heavisideMidpoint ((xInf + α * ((tStar - δ) - tInf)) - (Γ.waves j).pos (tStar - δ)) := by
    intro j hj
    have hlin : ∀ t : ℝ, (xInf + α * (t - tInf)) - (Γ.waves j).pos t =
        ((Γ.waves j₀).pos tStar - (Γ.waves j).pos tStar) +
          (α - (Γ.waves j).speed) * (t - tStar) := fun t ↦ by
      have hp : (Γ.waves j).pos t = (Γ.waves j).pos tStar + (Γ.waves j).speed * (t - tStar) := by
        simp only [WaveFront.pos_apply]; ring
      rw [hp, ← hα_pos]; ring
    have hd := hdrift j hj
    rw [hlin (tStar + δ), hlin (tStar - δ), add_sub_cancel_left, sub_sub_cancel_left]
    have h1 : |α - (Γ.waves j).speed| * δ ≥ (α - (Γ.waves j).speed) * δ :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_of_pos hδ_pos])
    have h2 : |α - (Γ.waves j).speed| * δ ≥ (α - (Γ.waves j).speed) * (-δ) := by
      have := neg_le_abs ((α - (Γ.waves j).speed) * δ)
      rw [abs_mul, abs_of_pos hδ_pos] at this; linarith
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr fun h ↦ hj (hisol j h.symm)) with hneg_c | hpos_c
    · have := abs_of_neg hneg_c
      rw [heavisideMidpoint_of_neg (by linarith), heavisideMidpoint_of_neg (by linarith)]
    · have := abs_of_pos hpos_c
      rw [heavisideMidpoint_of_pos (by linarith), heavisideMidpoint_of_pos (by linarith)]
  have hj0_lin : ∀ t : ℝ, (xInf + α * (t - tInf)) - (Γ.waves j₀).pos t =
      (α - (Γ.waves j₀).speed) * (t - tStar) := fun t ↦ by
    have hp : (Γ.waves j₀).pos t = (Γ.waves j₀).pos tStar + (Γ.waves j₀).speed * (t - tStar) := by
      simp only [WaveFront.pos_apply]; ring
    rw [hp, ← hα_pos]; ring
  have hdiff_ray :
      rayTrace (waveSeqRealization uLeft Γ) xInf tInf α (tStar + δ) -
        rayTrace (waveSeqRealization uLeft Γ) xInf tInf α (tStar - δ) =
      (heavisideMidpoint ((α - (Γ.waves j₀).speed) * δ) -
        heavisideMidpoint ((α - (Γ.waves j₀).speed) * (-δ))) •
          ((Γ.waves j₀).rightLevel - (Γ.waves j₀).leftLevel) := by
    rw [rayTrace_def, rayTrace_def, waveSeqRealization_def, waveSeqRealization_def,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
    · rw [hj0_lin (tStar + δ), hj0_lin (tStar - δ), add_sub_cancel_left, sub_sub_cancel_left,
        ← sub_smul]
    · intro j _ hne; rw [hother_eq j hne, sub_self]
    · intro hi; exact absurd (Finset.mem_univ j₀) hi
  have hj0_step :
      |heavisideMidpoint ((α - (Γ.waves j₀).speed) * δ) -
        heavisideMidpoint ((α - (Γ.waves j₀).speed) * (-δ))| = 1 := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hα_ne_spd) with hneg_s | hpos_s
    · rw [heavisideMidpoint_of_neg (mul_neg_of_neg_of_pos hneg_s hδ_pos),
        heavisideMidpoint_of_pos (mul_pos_of_neg_of_neg hneg_s (neg_lt_zero.mpr hδ_pos))]
      norm_num
    · rw [heavisideMidpoint_of_pos (mul_pos hpos_s hδ_pos),
        heavisideMidpoint_of_neg (mul_neg_of_pos_of_neg hpos_s (neg_lt_zero.mpr hδ_pos))]
      norm_num
  have hnorm_eq : ‖rayTrace (waveSeqRealization uLeft Γ) xInf tInf α (tStar + δ) -
      rayTrace (waveSeqRealization uLeft Γ) xInf tInf α (tStar - δ)‖ =
      ‖(Γ.waves j₀).rightLevel - (Γ.waves j₀).leftLevel‖ := by
    rw [hdiff_ray, norm_smul, Real.norm_eq_abs, hj0_step, one_mul]
  rw [← hnorm_eq]
  exact hosc (tStar + δ) ⟨by linarith, by linarith⟩ (tStar - δ) ⟨by linarith, by linarith⟩ α hα_mem

private lemma jump_norm_le_of_ray_oscillation_sub (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) {xInf tInf t₀ tLo tHi lamMin lamMax η tStar : ℝ}
    (htStar : tStar ∈ Ioo tLo tHi) (hHi_le : tHi ≤ tInf)
    (hosc : ∀ t₁ ∈ Ioo tLo tHi, ∀ t₂ ∈ Ioo tLo tHi, ∀ α ∈ Set.Icc lamMin lamMax,
      ‖rayTrace (waveSeqRealization uLeft Γ) xInf tInf α t₁ -
        rayTrace (waveSeqRealization uLeft Γ) xInf tInf α t₂‖ < η)
    (j₀ : Fin Γ.count)
    (hcone : ((Γ.waves j₀).pos tStar, tStar) ∈
      backwardConeTriangle xInf tInf t₀ lamMin lamMax)
    (hnot_ray : (Γ.waves j₀).pos tStar ≠ xInf + (Γ.waves j₀).speed * (tStar - tInf))
    (hisol : ∀ j : Fin Γ.count, (Γ.waves j).pos tStar = (Γ.waves j₀).pos tStar → j = j₀) :
    ‖(Γ.waves j₀).rightLevel - (Γ.waves j₀).leftLevel‖ < η := by
  let α : ℝ := ((Γ.waves j₀).pos tStar - xInf) / (tStar - tInf)
  have htStar_lt_inf : tStar < tInf := lt_of_lt_of_le htStar.2 hHi_le
  have ht_neg : tStar - tInf < 0 := sub_neg.mpr htStar_lt_inf
  have hα_mem : α ∈ Set.Icc lamMin lamMax := by
    obtain ⟨_, α', hα', hx'⟩ := (backwardConeTriangle_ray_parametrization htStar_lt_inf).mp hcone
    have hα_eq : α = α' := by
      dsimp only [α]; rw [hx', add_sub_cancel_left, mul_div_cancel_right₀ _ ht_neg.ne]
    rwa [hα_eq]
  have hα_pos : xInf + α * (tStar - tInf) = (Γ.waves j₀).pos tStar := by
    dsimp only [α]; rw [div_mul_cancel₀ _ ht_neg.ne]; ring
  have hα_ne_spd : α ≠ (Γ.waves j₀).speed := fun heq ↦ hnot_ray (by rw [← hα_pos, heq])
  let gap (j : Fin Γ.count) : ℝ :=
    if j = j₀ then 1
    else |(Γ.waves j₀).pos tStar - (Γ.waves j).pos tStar| / (|α - (Γ.waves j).speed| + 1)
  let δ₀ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨j₀⟩) gap
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ by
    dsimp only [gap]; split_ifs with hj
    · exact zero_lt_one
    · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hj (hisol j h.symm))) (by positivity)
  let m0 : ℝ := min (min (tStar - tLo) (tHi - tStar)) δ₀
  have hm0_pos : 0 < m0 := lt_min (lt_min (sub_pos.mpr htStar.1) (sub_pos.mpr htStar.2)) hδ₀_pos
  let δ : ℝ := m0 / 2
  have hδ_pos : 0 < δ := half_pos hm0_pos
  have hδ_lt_m0 : δ < m0 := half_lt_self hm0_pos
  have hδ_t0 : δ < tStar - tLo :=
    hδ_lt_m0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_tHi : δ < tHi - tStar :=
    hδ_lt_m0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdrift : ∀ j : Fin Γ.count, j ≠ j₀ →
      |α - (Γ.waves j).speed| * δ < |(Γ.waves j₀).pos tStar - (Γ.waves j).pos tStar| := by
    intro j hj
    have hg : δ < gap j :=
      (hδ_lt_m0.trans_le (min_le_right _ _)).trans_le (Finset.inf'_le _ (Finset.mem_univ j))
    simp only [gap, hj, ↓reduceIte] at hg
    have hmul := (lt_div_iff₀ (by positivity : 0 < |α - (Γ.waves j).speed| + 1)).mp hg
    nlinarith [abs_nonneg (α - (Γ.waves j).speed)]
  exact jump_norm_le_of_ray_oscillation_aux uLeft Γ hosc j₀ hisol
    α hα_mem hα_pos hα_ne_spd δ hδ_pos hδ_t0 hδ_tHi hdrift

/-- **Ray-oscillation jump bound**: an isolated front $\gamma = \Gamma_{j_0}$ in $D_\Delta$ that
does not lie on a ray into $(x_\infty, t_\infty)$ has jump norm $\|[u]_{j_0}\| < \eta$ whenever
`rayTrace` oscillates by strictly less than $\eta$. -/
theorem jump_norm_le_of_ray_oscillation (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N)
    {xInf tInf t₀ lamMin lamMax η tStar : ℝ}
    (htStar : tStar ∈ Ioo t₀ tInf)
    (hosc : ∀ t₁ ∈ Ioo t₀ tInf, ∀ t₂ ∈ Ioo t₀ tInf, ∀ α ∈ Set.Icc lamMin lamMax,
      ‖rayTrace (waveSeqRealization uLeft Γ) xInf tInf α t₁ -
        rayTrace (waveSeqRealization uLeft Γ) xInf tInf α t₂‖ < η)
    (j₀ : Fin Γ.count)
    (hcone : ((Γ.waves j₀).pos tStar, tStar) ∈
      backwardConeTriangle xInf tInf t₀ lamMin lamMax)
    (hnot_ray : (Γ.waves j₀).pos tStar ≠ xInf + (Γ.waves j₀).speed * (tStar - tInf))
    (hisol : ∀ j : Fin Γ.count, (Γ.waves j).pos tStar = (Γ.waves j₀).pos tStar → j = j₀) :
    ‖(Γ.waves j₀).rightLevel - (Γ.waves j₀).leftLevel‖ < η :=
  jump_norm_le_of_ray_oscillation_sub uLeft Γ htStar le_rfl hosc j₀ hcone hnot_ray hisol

private lemma wave_in_backwardConeTriangle_ray_or_weak_sub (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) {xInf tInf t₀ tLo tHi lamMin lamMax c₀ epsP : ℝ}
    (hc₀ : 0 < c₀)
    {tStar : ℝ} (htStar : tStar ∈ Ioo tLo tHi) (hHi_le : tHi ≤ tInf)
    (hosc : ∀ t₁ ∈ Ioo tLo tHi, ∀ t₂ ∈ Ioo tLo tHi, ∀ α ∈ Set.Icc lamMin lamMax,
      ‖rayTrace (waveSeqRealization uLeft Γ) xInf tInf α t₁ -
        rayTrace (waveSeqRealization uLeft Γ) xInf tInf α t₂‖ < c₀ * epsP)
    (j₀ : Fin Γ.count)
    (hcone : ((Γ.waves j₀).pos tStar, tStar) ∈
      backwardConeTriangle xInf tInf t₀ lamMin lamMax)
    (hjump_ge : c₀ * |(Γ.waves j₀).strength| ≤
      ‖(Γ.waves j₀).rightLevel - (Γ.waves j₀).leftLevel‖)
    (hisol : ∀ j : Fin Γ.count, (Γ.waves j).pos tStar = (Γ.waves j₀).pos tStar → j = j₀) :
    (Γ.waves j₀).pos tStar = xInf + (Γ.waves j₀).speed * (tStar - tInf) ∨
      |(Γ.waves j₀).strength| < epsP := by
  by_cases hray : (Γ.waves j₀).pos tStar = xInf + (Γ.waves j₀).speed * (tStar - tInf)
  · exact Or.inl hray
  · refine Or.inr ?_
    have hlt := jump_norm_le_of_ray_oscillation_sub uLeft Γ htStar hHi_le hosc j₀ hcone hray hisol
    exact (mul_lt_mul_iff_of_pos_left hc₀).mp (lt_of_le_of_lt hjump_ge hlt)

/-- **Lonely weak wave dichotomy inside $D_\Delta$**: under the $\alpha$-ray condition at
$(x_\infty, t_\infty)$, any separated front inside $D_\Delta$ with jump lower bound
$c_0 |\zeta| \le \|[u]\|$ either lies on a ray into $(x_\infty, t_\infty)$ or is a lonely weak
wave ($|\zeta| < \varepsilon_p$). -/
theorem wave_in_backwardConeTriangle_ray_or_weak (uLeft : EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) {xInf tInf t₀ lamMin lamMax c₀ epsP : ℝ}
    (hc₀ : 0 < c₀)
    {tStar : ℝ} (htStar : tStar ∈ Ioo t₀ tInf)
    (hosc : ∀ t₁ ∈ Ioo t₀ tInf, ∀ t₂ ∈ Ioo t₀ tInf, ∀ α ∈ Set.Icc lamMin lamMax,
      ‖rayTrace (waveSeqRealization uLeft Γ) xInf tInf α t₁ -
        rayTrace (waveSeqRealization uLeft Γ) xInf tInf α t₂‖ < c₀ * epsP)
    (j₀ : Fin Γ.count)
    (hcone : ((Γ.waves j₀).pos tStar, tStar) ∈
      backwardConeTriangle xInf tInf t₀ lamMin lamMax)
    (hjump_ge : c₀ * |(Γ.waves j₀).strength| ≤
      ‖(Γ.waves j₀).rightLevel - (Γ.waves j₀).leftLevel‖)
    (hisol : ∀ j : Fin Γ.count, (Γ.waves j).pos tStar = (Γ.waves j₀).pos tStar → j = j₀) :
    (Γ.waves j₀).pos tStar = xInf + (Γ.waves j₀).speed * (tStar - tInf) ∨
      |(Γ.waves j₀).strength| < epsP :=
  wave_in_backwardConeTriangle_ray_or_weak_sub uLeft Γ hc₀ htStar le_rfl hosc j₀ hcone hjump_ge
    hisol

/-- Omitting `tInf` inside `(tInf - t)` in `\eqref{Ddel}` (`scheme-1.6.tex:7624`) fails to collapse
the backward cone slice at `t = tInf` to `{xInf}` whenever `lamMax * tInf ≠ 0`. -/
theorem backwardConeFormula_without_tInf_not_collapse {xInf tInf lamMax : ℝ}
    (hlam : lamMax ≠ 0) (ht : tInf ≠ 0) :
    ∃ x : ℝ, (xInf - lamMax * tInf ≤ x ∧ x ≤ xInf - lamMax * tInf) ∧ x ≠ xInf := by
  refine ⟨xInf - lamMax * tInf, ⟨le_rfl, le_rfl⟩, fun h ↦ ?_⟩
  have hmul : lamMax * tInf = 0 := by linarith
  exact (mul_ne_zero hlam ht) hmul

private lemma waveSeqRealization_oscillation_of_mftApprox {N : ℕ}
    (uLeft : EuclideanSpace ℝ (Fin N)) {t : ℕ → ℝ} (ht : Monotone t)
    (Γ : ℕ → WaveSequence N) (k : ℕ) {lamMin lamMax c₀ epsP t₀ : ℝ} (xInf tInf : ℝ)
    (hosc : ∀ t₁ ∈ Ioo t₀ tInf, ∀ t₂ ∈ Ioo t₀ tInf, ∀ α ∈ Set.Icc lamMin lamMax,
      ‖rayTrace (mftApprox uLeft t Γ) xInf tInf α t₁ -
        rayTrace (mftApprox uLeft t Γ) xInf tInf α t₂‖ < c₀ * epsP) :
    ∀ t₁ ∈ Ioo (max t₀ (t k)) (min tInf (t (k + 1))),
      ∀ t₂ ∈ Ioo (max t₀ (t k)) (min tInf (t (k + 1))),
      ∀ α ∈ Set.Icc lamMin lamMax,
      ‖rayTrace (waveSeqRealization uLeft (Γ k)) xInf tInf α t₁ -
        rayTrace (waveSeqRealization uLeft (Γ k)) xInf tInf α t₂‖ < c₀ * epsP := by
  intro t₁ ht₁ t₂ ht₂ α hα
  have ht₁_c : t₁ ∈ Ioo t₀ tInf :=
    ⟨lt_of_le_of_lt (le_max_left _ _) ht₁.1, lt_of_lt_of_le ht₁.2 (min_le_left _ _)⟩
  have ht₂_c : t₂ ∈ Ioo t₀ tInf :=
    ⟨lt_of_le_of_lt (le_max_left _ _) ht₂.1, lt_of_lt_of_le ht₂.2 (min_le_left _ _)⟩
  have ht₁_i : t₁ ∈ Ioo (t k) (t (k + 1)) :=
    ⟨lt_of_le_of_lt (le_max_right _ _) ht₁.1, lt_of_lt_of_le ht₁.2 (min_le_right _ _)⟩
  have ht₂_i : t₂ ∈ Ioo (t k) (t (k + 1)) :=
    ⟨lt_of_le_of_lt (le_max_right _ _) ht₂.1, lt_of_lt_of_le ht₂.2 (min_le_right _ _)⟩
  have h0 := hosc t₁ ht₁_c t₂ ht₂_c α hα
  have h1 : rayTrace (mftApprox uLeft t Γ) xInf tInf α t₁ =
      rayTrace (waveSeqRealization uLeft (Γ k)) xInf tInf α t₁ := by
    rw [rayTrace_def, rayTrace_def]
    exact mftApprox_eq_of_mem_Ico uLeft ht Γ ht₁_i.1.le ht₁_i.2 _
  have h2 : rayTrace (mftApprox uLeft t Γ) xInf tInf α t₂ =
      rayTrace (waveSeqRealization uLeft (Γ k)) xInf tInf α t₂ := by
    rw [rayTrace_def, rayTrace_def]
    exact mftApprox_eq_of_mem_Ico uLeft ht Γ ht₂_i.1.le ht₂_i.2 _
  rwa [← h1, ← h2]

private lemma monotone_noninc_coneCount_ge {coneCount : ℕ → ℕ}
    (hle : ∀ k : ℕ, coneCount (k + 1) ≤ coneCount k)
    (hlt : ∀ k : ℕ, coneCount (k + 1) < coneCount k) :
    ∀ d : ℕ, coneCount d + d ≤ coneCount 0 := fun d ↦ by
  induction d with
  | zero => simp
  | succ d ih => have := hle d; have := hlt d; omega

private lemma bddAbove_of_isLUB_const {f : ℕ → ℝ} {tInf : ℝ} (hlub : IsLUB (Set.range f) tInf) :
    ∀ i : ℕ, f i ≤ tInf := fun i ↦ hlub.1 ⟨i, rfl⟩

/-- **Accumulating cone-trajectory dynamics**: for a sequence of interaction times `t` with
finite least upper bound `IsLUB (Set.range t) tInf`, there exist an accumulation spatial point
`xInf` and interaction positions `xInt : ℕ → ℝ` such that:
1. for every `t₀ < tInf`, eventually (`∀ k ≥ k₀`), step `k` occurs at `(xInt k, t (k + 1))`
   inside `backwardConeTriangle xInf tInf t₀ lamMin lamMax` with two distinct colliding fronts
   `j₁ ≠ j₂` of `Γ k` whose open-interval trajectories `((Γ k).waves j).pos s` lie in
   `backwardConeTriangle xInf tInf t₀ lamMin lamMax` on `Ioo (t k) (t (k + 1))` and converge to
   `xInt k` at `t (k + 1)`; and
2. for every `t₀ < tInf`, there is a `ℕ`-valued cone wave-count functional `coneCount : ℕ → ℕ`
   such that every step `k` whose collision at `(xInt k, t (k + 1)) ∈ backwardConeTriangle`
   involves at least one lonely weak front (`|strength| < epsP`) strictly decreases
   `coneCount (k + 1) < coneCount k`. -/
def IsAccumulatingConeTrajectory {N : ℕ} (t : ℕ → ℝ) (Γ : ℕ → WaveSequence N)
    (lamMin lamMax epsP : ℝ) : Prop :=
  ∀ tInf : ℝ, IsLUB (Set.range t) tInf →
    ∃ (xInf : ℝ) (xInt : ℕ → ℝ),
      (∀ t₀ < tInf, ∃ k₀ : ℕ, t₀ ≤ t k₀ ∧
        ∀ k ≥ k₀,
          (xInt k, t (k + 1)) ∈ backwardConeTriangle xInf tInf t₀ lamMin lamMax ∧
          ∃ j₁ j₂ : Fin (Γ k).count, j₁ ≠ j₂ ∧
            (∀ s ∈ Ioo (t k) (t (k + 1)),
              (((Γ k).waves j₁).pos s, s) ∈
                backwardConeTriangle xInf tInf t₀ lamMin lamMax ∧
              (((Γ k).waves j₂).pos s, s) ∈
                backwardConeTriangle xInf tInf t₀ lamMin lamMax) ∧
            ((Γ k).waves j₁).pos (t (k + 1)) = xInt k ∧
            ((Γ k).waves j₂).pos (t (k + 1)) = xInt k) ∧
      (∀ t₀ < tInf, ∃ coneCount : ℕ → ℕ, ∀ k : ℕ,
        (xInt k, t (k + 1)) ∈ backwardConeTriangle xInf tInf t₀ lamMin lamMax →
        (∃ j : Fin (Γ k).count,
          ((Γ k).waves j).pos (t (k + 1)) = xInt k ∧
          |((Γ k).waves j).strength| < epsP) →
        coneCount (k + 1) < coneCount k)

@[simp]
theorem isAccumulatingConeTrajectory_def {N : ℕ} (t : ℕ → ℝ) (Γ : ℕ → WaveSequence N)
    (lamMin lamMax epsP : ℝ) :
    IsAccumulatingConeTrajectory t Γ lamMin lamMax epsP ↔
      ∀ tInf : ℝ, IsLUB (Set.range t) tInf →
        ∃ (xInf : ℝ) (xInt : ℕ → ℝ),
          (∀ t₀ < tInf, ∃ k₀ : ℕ, t₀ ≤ t k₀ ∧
            ∀ k ≥ k₀,
              (xInt k, t (k + 1)) ∈ backwardConeTriangle xInf tInf t₀ lamMin lamMax ∧
              ∃ j₁ j₂ : Fin (Γ k).count, j₁ ≠ j₂ ∧
                (∀ s ∈ Ioo (t k) (t (k + 1)),
                  (((Γ k).waves j₁).pos s, s) ∈
                    backwardConeTriangle xInf tInf t₀ lamMin lamMax ∧
                  (((Γ k).waves j₂).pos s, s) ∈
                    backwardConeTriangle xInf tInf t₀ lamMin lamMax) ∧
                ((Γ k).waves j₁).pos (t (k + 1)) = xInt k ∧
                ((Γ k).waves j₂).pos (t (k + 1)) = xInt k) ∧
          (∀ t₀ < tInf, ∃ coneCount : ℕ → ℕ, ∀ k : ℕ,
            (xInt k, t (k + 1)) ∈ backwardConeTriangle xInf tInf t₀ lamMin lamMax →
            (∃ j : Fin (Γ k).count,
              ((Γ k).waves j).pos (t (k + 1)) = xInt k ∧
              |((Γ k).waves j).strength| < epsP) →
            coneCount (k + 1) < coneCount k) :=
  Iff.rfl

/-- **Non-accumulation of interaction times at the supremum time (`thm:noacc` / `thm:noaccum`)**:
if `t` is strictly increasing (`StrictMono t`), `mftApprox uLeft t Γ` satisfies
`AlphaRayConditionAt` at every `(xStar, sSup (Set.range t))`, and
`IsAccumulatingConeTrajectory t Γ lamMin lamMax epsP` holds whenever `t` is bounded above, then
`¬ BddAbove (Set.range t)`. -/
theorem no_finite_accumulation_of_alphaRayCondition_at_sup
    (uLeft : EuclideanSpace ℝ (Fin N)) {t : ℕ → ℝ} (ht : IsMFTTimeSequence t)
    (ht_strict : StrictMono t)
    (Γ : ℕ → WaveSequence N) {lamMin lamMax c₀ epsP : ℝ}
    (hlam : lamMin ≤ lamMax) (hc₀ : 0 < c₀) (hepsP : 0 < epsP)
    (hjump_ge : ∀ k : ℕ, ∀ j : Fin (Γ k).count,
      c₀ * |((Γ k).waves j).strength| ≤
        ‖((Γ k).waves j).rightLevel - ((Γ k).waves j).leftLevel‖)
    (hsep : ∀ k : ℕ, ∀ s ∈ Ioo (t k) (t (k + 1)),
      Function.Injective fun j : Fin (Γ k).count ↦ ((Γ k).waves j).pos s)
    (hray_sup : ∀ xStar : ℝ,
      AlphaRayConditionAt (mftApprox uLeft t Γ) xStar (sSup (Set.range t)))
    (haccum_cone : IsAccumulatingConeTrajectory t Γ lamMin lamMax epsP) :
    ¬ BddAbove (Set.range t) := by
  intro hbdd
  have ht' := (isMFTTimeSequence_def t).mp ht
  let tInf : ℝ := sSup (Set.range t)
  have hlub : IsLUB (Set.range t) tInf := isLUB_csSup ⟨t 0, ⟨0, rfl⟩⟩ hbdd
  have hle_tInf : ∀ i : ℕ, t i ≤ tInf := bddAbove_of_isLUB_const hlub
  have hlt_tInf : ∀ i : ℕ, t i < tInf := fun i ↦
    lt_of_lt_of_le (ht_strict (Nat.lt_succ_self i)) (hle_tInf (i + 1))
  obtain ⟨xInf, xInt, htraj, hcone_dec⟩ := haccum_cone tInf hlub
  obtain ⟨t₀, ht₀_lt, hosc⟩ := (hray_sup xInf).exists_oscillation_lt hlam (mul_pos hc₀ hepsP)
  obtain ⟨k₀, hk₀_ge, hk₀_coll⟩ := htraj t₀ ht₀_lt
  obtain ⟨coneCount, hdec⟩ := hcone_dec t₀ ht₀_lt
  have hstep_dec : ∀ k ≥ k₀, coneCount (k + 1) < coneCount k := by
    intro k hk
    obtain ⟨hcone_k, j₁, j₂, hj_ne, hcone_open, hpos1, hpos2⟩ := hk₀_coll k hk
    have htk : t₀ ≤ t k := hk₀_ge.trans (ht'.2.2 hk)
    obtain ⟨s, hs⟩ := exists_between (ht_strict (Nat.lt_succ_self k))
    have hlt_s : t₀ < s := lt_of_le_of_lt htk hs.1
    have hs_sub : s ∈ Ioo (max t₀ (t k)) (min tInf (t (k + 1))) :=
      ⟨max_lt hlt_s hs.1, lt_min (hs.2.trans (hlt_tInf (k + 1))) hs.2⟩
    have hosc_k := waveSeqRealization_oscillation_of_mftApprox uLeft ht'.2.2 Γ k xInf tInf hosc
    have hcone_s := hcone_open s hs
    have hor1 := wave_in_backwardConeTriangle_ray_or_weak_sub uLeft (Γ k) hc₀ hs_sub
      (min_le_left tInf (t (k + 1))) hosc_k j₁ hcone_s.1 (hjump_ge k j₁)
      (fun j' hj' ↦ hsep k s hs hj')
    have hor2 := wave_in_backwardConeTriangle_ray_or_weak_sub uLeft (Γ k) hc₀ hs_sub
      (min_le_left tInf (t (k + 1))) hosc_k j₂ hcone_s.2 (hjump_ge k j₂)
      (fun j' hj' ↦ hsep k s hs hj')
    have hweak : |((Γ k).waves j₁).strength| < epsP ∨ |((Γ k).waves j₂).strength| < epsP := by
      rcases hor1 with hray1 | hw1
      · rcases hor2 with hray2 | hw2
        · exfalso
          have hne_pos : ((Γ k).waves j₁).pos s ≠ ((Γ k).waves j₂).pos s :=
            fun heq ↦ hj_ne (hsep k s hs heq)
          by_cases hspd : ((Γ k).waves j₁).speed = ((Γ k).waves j₂).speed
          · have h1 : ((Γ k).waves j₁).pos (t (k + 1)) =
                ((Γ k).waves j₁).pos s + ((Γ k).waves j₁).speed * (t (k + 1) - s) := by
              simp only [WaveFront.pos_apply]; ring
            have h2 : ((Γ k).waves j₂).pos (t (k + 1)) =
                ((Γ k).waves j₂).pos s + ((Γ k).waves j₂).speed * (t (k + 1) - s) := by
              simp only [WaveFront.pos_apply]; ring
            have heq_pos : ((Γ k).waves j₁).pos s = ((Γ k).waves j₂).pos s := by
              rw [hspd] at h1
              linarith [hpos1, hpos2, h1, h2]
            exact hne_pos heq_pos
          · have h1 : ((Γ k).waves j₁).pos (t (k + 1)) =
                ((Γ k).waves j₁).pos s + ((Γ k).waves j₁).speed * (t (k + 1) - s) := by
              simp only [WaveFront.pos_apply]; ring
            have h2 : ((Γ k).waves j₂).pos (t (k + 1)) =
                ((Γ k).waves j₂).pos s + ((Γ k).waves j₂).speed * (t (k + 1) - s) := by
              simp only [WaveFront.pos_apply]; ring
            have heq_apex :
                xInf + ((Γ k).waves j₁).speed * (t (k + 1) - tInf) =
                  xInf + ((Γ k).waves j₂).speed * (t (k + 1) - tInf) := by
              linarith [hpos1, hpos2, h1, h2, hray1, hray2]
            exact rays_to_apex_disjoint_before_apex hspd (hlt_tInf (k + 1)) heq_apex
        · exact Or.inr hw2
      · exact Or.inl hw1
    rcases hweak with hw1 | hw2
    · exact hdec k hcone_k ⟨j₁, hpos1, hw1⟩
    · exact hdec k hcone_k ⟨j₂, hpos2, hw2⟩
  have hshift_dec : ∀ d : ℕ, coneCount (k₀ + d + 1) < coneCount (k₀ + d) :=
    fun d ↦ hstep_dec (k₀ + d) (Nat.le_add_right k₀ d)
  have hbound := monotone_noninc_coneCount_ge (coneCount := fun d ↦ coneCount (k₀ + d))
    (fun d ↦ (hshift_dec d).le) hshift_dec (coneCount k₀ + 1)
  simp only [Nat.add_zero] at hbound
  omega

/-- **Non-accumulation of interaction times (`thm:noacc` / `thm:noaccum`)**: if `t` is strictly
increasing (`StrictMono t`), `mftApprox uLeft t Γ` satisfies `AlphaRayConditionAt` at every
`(x, tStar)` with `∀ i, t i ≤ tStar`, and `IsAccumulatingConeTrajectory t Γ lamMin lamMax epsP`
holds whenever `t` is bounded above, then `¬ BddAbove (Set.range t)`. -/
theorem no_finite_accumulation_of_alphaRayCondition
    (uLeft : EuclideanSpace ℝ (Fin N)) {t : ℕ → ℝ} (ht : IsMFTTimeSequence t)
    (ht_strict : StrictMono t)
    (Γ : ℕ → WaveSequence N) {lamMin lamMax c₀ epsP : ℝ}
    (hlam : lamMin ≤ lamMax) (hc₀ : 0 < c₀) (hepsP : 0 < epsP)
    (hjump_ge : ∀ k : ℕ, ∀ j : Fin (Γ k).count,
      c₀ * |((Γ k).waves j).strength| ≤
        ‖((Γ k).waves j).rightLevel - ((Γ k).waves j).leftLevel‖)
    (hsep : ∀ k : ℕ, ∀ s ∈ Ioo (t k) (t (k + 1)),
      Function.Injective fun j : Fin (Γ k).count ↦ ((Γ k).waves j).pos s)
    (hray_all : ∀ xStar tStar : ℝ, (∀ i : ℕ, t i ≤ tStar) →
      AlphaRayConditionAt (mftApprox uLeft t Γ) xStar tStar)
    (haccum_cone : IsAccumulatingConeTrajectory t Γ lamMin lamMax epsP) :
    ¬ BddAbove (Set.range t) := fun hbdd ↦
  no_finite_accumulation_of_alphaRayCondition_at_sup uLeft ht ht_strict Γ hlam hc₀ hepsP
    hjump_ge hsep (fun xStar ↦ hray_all xStar (sSup (Set.range t)) (fun i ↦ le_csSup hbdd ⟨i, rfl⟩))
    haccum_cone hbdd

/-- **Contrapositive blowup characterization (finite accumulation)**: if the interaction-time
sequence `t` is strictly monotone and bounded above (`BddAbove (Set.range t)`) under the
hypotheses of `no_finite_accumulation_of_alphaRayCondition_at_sup`, then `AlphaRayConditionAt` must
fail at the accumulation time `tStar = sSup (Set.range t)` for some spatial point `xStar`. -/
theorem exists_not_alphaRayConditionAt_of_finite_accumulation
    (uLeft : EuclideanSpace ℝ (Fin N)) {t : ℕ → ℝ} (ht : IsMFTTimeSequence t)
    (ht_strict : StrictMono t)
    (Γ : ℕ → WaveSequence N) {lamMin lamMax c₀ epsP : ℝ}
    (hlam : lamMin ≤ lamMax) (hc₀ : 0 < c₀) (hepsP : 0 < epsP)
    (hjump_ge : ∀ k : ℕ, ∀ j : Fin (Γ k).count,
      c₀ * |((Γ k).waves j).strength| ≤
        ‖((Γ k).waves j).rightLevel - ((Γ k).waves j).leftLevel‖)
    (hsep : ∀ k : ℕ, ∀ s ∈ Ioo (t k) (t (k + 1)),
      Function.Injective fun j : Fin (Γ k).count ↦ ((Γ k).waves j).pos s)
    (haccum_cone : IsAccumulatingConeTrajectory t Γ lamMin lamMax epsP)
    (hbdd : BddAbove (Set.range t)) :
    ∃ xStar tStar : ℝ, tStar = sSup (Set.range t) ∧ (∀ i : ℕ, t i ≤ tStar) ∧
      ¬ AlphaRayConditionAt (mftApprox uLeft t Γ) xStar tStar := by
  by_contra hall
  push Not at hall
  have hray_sup : ∀ xStar : ℝ,
      AlphaRayConditionAt (mftApprox uLeft t Γ) xStar (sSup (Set.range t)) :=
    fun xStar ↦ hall xStar (sSup (Set.range t)) rfl (fun i ↦ le_csSup hbdd ⟨i, rfl⟩)
  exact no_finite_accumulation_of_alphaRayCondition_at_sup uLeft ht ht_strict Γ hlam hc₀ hepsP
    hjump_ge hsep hray_sup haccum_cone hbdd

/-- **Contrapositive $BV$-blowup characterization (`cor:blowup`)**: if the total variation of
$U^\varepsilon(s, \cdot)$ blows up as $s \to t_{\mathrm{blowup}}^-$ while each finite-step slice
$[0, t_{i+1})$ has bounded variation, then interaction times accumulate at
$t_* = t_\infty = \sup_i t_i \le t_{\mathrm{blowup}}$ and `AlphaRayConditionAt` fails at
$(x_*, t_*)$ for some spatial point $x_*$. -/
theorem exists_not_alphaRayConditionAt_of_bv_blowup
    (uLeft : EuclideanSpace ℝ (Fin N)) {t : ℕ → ℝ} (ht : IsMFTTimeSequence t)
    (ht_strict : StrictMono t)
    (Γ : ℕ → WaveSequence N) {lamMin lamMax c₀ epsP : ℝ}
    (hlam : lamMin ≤ lamMax) (hc₀ : 0 < c₀) (hepsP : 0 < epsP)
    (hjump_ge : ∀ k : ℕ, ∀ j : Fin (Γ k).count,
      c₀ * |((Γ k).waves j).strength| ≤
        ‖((Γ k).waves j).rightLevel - ((Γ k).waves j).leftLevel‖)
    (hsep : ∀ k : ℕ, ∀ s ∈ Ioo (t k) (t (k + 1)),
      Function.Injective fun j : Fin (Γ k).count ↦ ((Γ k).waves j).pos s)
    (haccum_cone : IsAccumulatingConeTrajectory t Γ lamMin lamMax epsP)
    (hstep_bv : ∀ i : ℕ, ∃ V : ℝ, ∀ s ∈ Ico 0 (t (i + 1)),
      (eVariationOn (mftApprox uLeft t Γ s) Set.univ).toReal ≤ V)
    {tBlowup : ℝ} (htBlowup : 0 < tBlowup)
    (hblowup : Tendsto (fun s ↦ (eVariationOn (mftApprox uLeft t Γ s) Set.univ).toReal)
      (𝓝[<] tBlowup) atTop) :
    BddAbove (Set.range t) ∧ sSup (Set.range t) ≤ tBlowup ∧
    ∃ xStar tStar : ℝ, tStar = sSup (Set.range t) ∧ tStar ≤ tBlowup ∧ (∀ i : ℕ, t i ≤ tStar) ∧
      ¬ AlphaRayConditionAt (mftApprox uLeft t Γ) xStar tStar := by
  have ht' := (isMFTTimeSequence_def t).mp ht
  have hbdd_tBlowup : ∀ i : ℕ, t i ≤ tBlowup := by
    intro i; by_contra hgt
    have hlt : tBlowup < t i := not_le.mp hgt
    obtain ⟨V, hV⟩ := hstep_bv i
    have hev : ∀ᶠ s in 𝓝[<] tBlowup,
        (eVariationOn (mftApprox uLeft t Γ s) Set.univ).toReal ≤ V := by
      filter_upwards [Ioo_mem_nhdsLT htBlowup] with s hs
      exact hV s ⟨hs.1.le, hs.2.trans_le (hlt.le.trans (ht'.2.2 (Nat.le_succ i)))⟩
    obtain ⟨s, hs1, hs2⟩ := ((tendsto_atTop.mp hblowup (V + 1)).and hev).exists
    linarith
  have hbdd : BddAbove (Set.range t) := ⟨tBlowup, by rintro _ ⟨i, rfl⟩; exact hbdd_tBlowup i⟩
  have hinf_le : sSup (Set.range t) ≤ tBlowup := csSup_le ⟨t 0, ⟨0, rfl⟩⟩
    (by rintro _ ⟨i, rfl⟩; exact hbdd_tBlowup i)
  obtain ⟨xStar, tStar, htStar_eq, hle, hnot⟩ :=
    exists_not_alphaRayConditionAt_of_finite_accumulation uLeft ht ht_strict Γ hlam hc₀ hepsP
      hjump_ge hsep haccum_cone hbdd
  exact ⟨hbdd, hinf_le, xStar, tStar, htStar_eq, htStar_eq ▸ hinf_le, hle, hnot⟩

/-- **Non-vacuity on a bounded accumulating interaction sequence**: for $t_k = 1 - 2^{-k}$
($\sup_k t_k = 1$) with two opposite-speed strong fronts ($|\zeta| = 1 \ge \varepsilon_p = 1/2$)
colliding at $x_{\mathrm{int}}(k) = 0$ at each step $t_{k+1}$, all hypotheses of
`exists_not_alphaRayConditionAt_of_finite_accumulation` — including `IsMFTTimeSequence t`,
`StrictMono t`, `BddAbove (Set.range t)`, `hjump_ge`, `hsep`, and
`IsAccumulatingConeTrajectory t Γ (-2) 2 (1 / 2)` — hold simultaneously with zero axioms,
yielding a genuine failure of `AlphaRayConditionAt` at the exact accumulation time
`tStar = sSup (Set.range t) = 1`. -/
theorem bounded_accumulating_cone_witness :
    let uLeft : EuclideanSpace ℝ (Fin 2) := 0
    let t : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ k
    let uMid : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let uRight : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let Γ : ℕ → WaveSequence 2 := fun k ↦
      { count := 2
        waves := fun j ↦ if j = 0 then
          { strength := 1, family := 0, leftLevel := uLeft, rightLevel := uMid,
            speed := -1, width := 0, widthRefTime := t (k + 1), centerPos := 0,
            centerTime := t (k + 1), widthRate := 0, nextInteractTime := t (k + 1),
            precond := ContinuousLinearMap.id ℝ _ }
        else
          { strength := 1, family := 1, leftLevel := uMid, rightLevel := uRight,
            speed := 1, width := 0, widthRefTime := t (k + 1), centerPos := 0,
            centerTime := t (k + 1), widthRate := 0, nextInteractTime := t (k + 1),
            precond := ContinuousLinearMap.id ℝ _ } }
    IsMFTTimeSequence t ∧ StrictMono t ∧ BddAbove (Set.range t) ∧
    sSup (Set.range t) = 1 ∧
    IsAccumulatingConeTrajectory t Γ (-2) 2 (1 / 2) ∧
    ∃ xStar tStar : ℝ, tStar = sSup (Set.range t) ∧ tStar = 1 ∧ (∀ i : ℕ, t i ≤ tStar) ∧
      ¬ AlphaRayConditionAt (mftApprox uLeft t Γ) xStar tStar := by
  intro uLeft t uMid uRight Γ
  have ht_pos : ∀ k : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ k := fun k ↦ by positivity
  have ht_strict : StrictMono t := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [t]
    have hpow : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]; linarith [ht_pos k]
    linarith
  have ht_seq : IsMFTTimeSequence t :=
    (isMFTTimeSequence_def t).mpr
      ⟨by simp [t], (by dsimp [t]; norm_num : 0 < t 1), ht_strict.monotone⟩
  have hbdd : BddAbove (Set.range t) := ⟨1, by
    rintro _ ⟨k, rfl⟩; dsimp only [t]; linarith [ht_pos k]⟩
  have hlub_eq : ∀ tInf : ℝ, IsLUB (Set.range t) tInf → tInf = 1 := fun tInf hlub ↦
    le_antisymm
      (hlub.2 (by rintro _ ⟨k, rfl⟩; dsimp only [t]; linarith [ht_pos k]))
      (by
        by_contra hlt
        have hpos : 0 < 1 - tInf := sub_pos.mpr (not_le.mp hlt)
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
        have htk := hlub.1 ⟨k, rfl⟩
        dsimp only [t] at htk
        linarith)
  have hsup_eq : sSup (Set.range t) = 1 := hlub_eq _ (isLUB_csSup ⟨t 0, ⟨0, rfl⟩⟩ hbdd)
  have haccum : IsAccumulatingConeTrajectory t Γ (-2) 2 (1 / 2) := by
    rw [isAccumulatingConeTrajectory_def]
    intro tInf hlub
    have htInf_eq : tInf = 1 := hlub_eq tInf hlub
    subst htInf_eq
    refine ⟨0, fun _ ↦ 0, fun t₀ ht₀ ↦ ?_, fun _ _ ↦ ⟨fun _ ↦ 0, fun k _ ⟨j, _, hjw⟩ ↦ ?_⟩⟩
    · obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ht₀) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨k₀, by dsimp only [t]; linarith, fun k hk ↦ ?_⟩
      have htk : t₀ ≤ t k := (by dsimp only [t]; linarith : t₀ ≤ t k₀).trans (ht_strict.monotone hk)
      have htk1_le : t (k + 1) ≤ 1 := by dsimp only [t]; linarith [ht_pos (k + 1)]
      refine ⟨⟨htk.trans (ht_strict (Nat.lt_succ_self k)).le, htk1_le,
          by linarith, by linarith⟩,
        0, 1, (by decide : (0 : Fin 2) ≠ 1), fun s hs ↦ ?_, ?_, ?_⟩
      · have hs_cone : t₀ ≤ s ∧ s ≤ 1 := ⟨htk.trans hs.1.le, hs.2.le.trans htk1_le⟩
        have hsub : s - t (k + 1) < 0 := sub_neg.mpr hs.2
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Γ, WaveFront.pos_apply, ↓reduceIte, hne10]
        refine ⟨⟨hs_cone.1, hs_cone.2, ?_, ?_⟩, ⟨hs_cone.1, hs_cone.2, ?_, ?_⟩⟩ <;> nlinarith
      · simp [Γ, WaveFront.pos_apply]
      · simp [Γ, WaveFront.pos_apply]
    · fin_cases j <;> simp [Γ] at hjw <;> norm_num at hjw
  obtain ⟨xStar, tStar, htStar_eq, hle, hnot⟩ :=
    exists_not_alphaRayConditionAt_of_finite_accumulation uLeft ht_seq ht_strict Γ
      (by norm_num : (-2 : ℝ) ≤ 2) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (fun k j ↦ by
        fin_cases j <;> simp [Γ, uLeft, uMid, uRight,
          EuclideanSpace.orthonormal_single.norm_eq_one])
      (fun k s hs j₁ j₂ hpos ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exfalso
          simp only [Γ, WaveFront.pos_apply] at hpos
          norm_num [show (0 : Fin 2) = 0 from rfl, show (1 : Fin 2) ≠ 0 by decide] at hpos
          linarith [hs.2]
        · exfalso
          simp only [Γ, WaveFront.pos_apply] at hpos
          norm_num [show (0 : Fin 2) = 0 from rfl, show (1 : Fin 2) ≠ 0 by decide] at hpos
          linarith [hs.2]
        · rfl)
      haccum hbdd
  exact ⟨ht_seq, ht_strict, hbdd, hsup_eq, haccum,
    xStar, tStar, htStar_eq, htStar_eq.trans hsup_eq, hle, hnot⟩

end NoAccumulationAndBlowup

end Papers.arxiv_2411_09086
