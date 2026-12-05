module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Acu, Heiner Gonska,
"Overiteration of d-variate tensor product Bernstein operators: a quantitative result",
arXiv:2402.16485 (v1), https://arxiv.org/abs/2402.16485. Original paper copyright (c) 2024
Ana-Maria Acu, Heiner Gonska, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2402_16485.ZhukExtension

/-!
# Bivariate and Multivariate Second-Order Moduli and Partial Zhuk Extensions

Partial moduli of smoothness and coordinate-slice Zhuk smoothing bounds on $[0, 1]^2$ and
$[0, 1]^d$ (`arXiv:2402.16485v1`, Subsections 3.2 and 3.3):

- **Multivariate second-order modulus**: `ContinuousMap.mvSecondModulus` on
  `C(Fin d → unitInterval, ℝ)`, monotonicity, vanishing at zero, continuity at zero
  `ContinuousMap.tendsto_mvSecondModulus_zero`, coordinate-slice dominance
  `ContinuousMap.secondModulusOfContinuity_le_mvSecondModulus_single`, supremum identity
  `ContinuousMap.mvSecondModulus_single_eq_ciSup`, and univariate Zhuk bounds along coordinate
  slices.
- **Bivariate second-order modulus and slices**: `ContinuousMap.bivSecondModulus`,
  `ContinuousMap.bivSliceY`, `ContinuousMap.bivSliceX`, bridge
  `ContinuousMap.bivSecondModulus_eq_mvSecondModulus`, partial-modulus dominance and supremum
  identities, and univariate Zhuk smoothing bounds along horizontal and vertical slices.

## Main declarations

- `ContinuousMap.mvSecondModulus`, `ContinuousMap.tendsto_mvSecondModulus_zero`,
  `ContinuousMap.secondModulusOfContinuity_le_mvSecondModulus_single`,
  `ContinuousMap.mvSecondModulus_single_eq_ciSup`,
  `ContinuousMap.norm_sub_zhukSmooth_slice_le_mvSecondModulus`,
  `ContinuousMap.eLpNorm_secondDeriv_zhukSmoothFn_slice_toReal_le_mvSecondModulus`.
- `ContinuousMap.bivSecondModulus`, `ContinuousMap.bivSliceY`, `ContinuousMap.bivSliceX`,
  `ContinuousMap.bivSecondModulus_eq_mvSecondModulus`,
  `ContinuousMap.secondModulusOfContinuity_bivSliceY_le`,
  `ContinuousMap.ciSup_secondModulusOfContinuity_bivSliceY`,
  `ContinuousMap.secondModulusOfContinuity_bivSliceX_le`,
  `ContinuousMap.ciSup_secondModulusOfContinuity_bivSliceX`.

## Source correspondence

- `Acu_Gonska.tex` (`arXiv:2402.16485v1`), Section 3:
  - Subsection 3.2 (lines 213–249): bivariate partial functions $f_y, f_x$, partial Zhuk
    extensions $S_h f_y, S_h f_x$, and partial moduli $\omega_2(f; h, 0)$, $\omega_2(f; 0, h)$.
  - Subsection 3.3 (lines 251–262): $d$-variate coordinate-slice Zhuk extensions and partial
    modulus dominance $\omega_2(f_{s_2, \dots, s_d}; h) \le \omega_2(f; 0, \dots, h, \dots, 0)$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2402_16485

open ContinuousMap

private lemma abs_secondDiff_le_four_mul_norm_mv {α : Type*} [TopologicalSpace α]
    [CompactSpace α] (f : C(α, ℝ)) (u v w : α) : |f u - 2 * f v + f w| ≤ 4 * ‖f‖ := by
  have b0 : |f u| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm u
  have b1 : |f v| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm v
  have b2 : |f w| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm w
  have t1 := abs_add_le (f u - 2 * f v) (f w)
  have t2 := abs_sub_le (f u) 0 (2 * f v)
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_two] at t2; linarith

/-! ### Multivariate second-order modulus and partial $d$-variate Zhuk extensions -/

section MultivariateZhuk

/-- Multivariate second-order modulus of smoothness $\omega_2(f; h_1, \dots, h_d)$ on
`C(Fin d → unitInterval, ℝ)` via centered vector second differences. -/
noncomputable def mvSecondModulus {d : ℕ} (f : C(Fin d → unitInterval, ℝ))
    (h : Fin d → ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ (x : Fin d → unitInterval) (δ : Fin d → ℝ)
    (hx_sub : ∀ i, (x i : ℝ) - δ i ∈ unitInterval)
    (hx_add : ∀ i, (x i : ℝ) + δ i ∈ unitInterval),
    (∀ i, |δ i| ≤ h i) ∧
      r = |f (fun i ↦ ⟨(x i : ℝ) - δ i, hx_sub i⟩) - 2 * f x +
        f (fun i ↦ ⟨(x i : ℝ) + δ i, hx_add i⟩)|})

/-- Explicit unfolding of `ContinuousMap.mvSecondModulus`. -/
theorem mvSecondModulus_def {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) (h : Fin d → ℝ) :
    mvSecondModulus f h =
      sSup ({0} ∪ {r : ℝ | ∃ (x : Fin d → unitInterval) (δ : Fin d → ℝ)
        (hx_sub : ∀ i, (x i : ℝ) - δ i ∈ unitInterval)
        (hx_add : ∀ i, (x i : ℝ) + δ i ∈ unitInterval),
        (∀ i, |δ i| ≤ h i) ∧
          r = |f (fun i ↦ ⟨(x i : ℝ) - δ i, hx_sub i⟩) - 2 * f x +
            f (fun i ↦ ⟨(x i : ℝ) + δ i, hx_add i⟩)|}) := rfl

private lemma bddAbove_mvSecondModulusSet {d : ℕ}
    (f : C(Fin d → unitInterval, ℝ)) (h : Fin d → ℝ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ (x : Fin d → unitInterval) (δ : Fin d → ℝ)
      (hx_sub : ∀ i, (x i : ℝ) - δ i ∈ unitInterval)
      (hx_add : ∀ i, (x i : ℝ) + δ i ∈ unitInterval),
      (∀ i, |δ i| ≤ h i) ∧
        r = |f (fun i ↦ ⟨(x i : ℝ) - δ i, hx_sub i⟩) - 2 * f x +
          f (fun i ↦ ⟨(x i : ℝ) + δ i, hx_add i⟩)|}) := by
  refine ⟨4 * ‖f‖, ?_⟩; rintro r (rfl | ⟨x, δ, hx_sub, hx_add, _, rfl⟩)
  · positivity
  · exact abs_secondDiff_le_four_mul_norm_mv f
      (fun i ↦ ⟨(x i : ℝ) - δ i, hx_sub i⟩) x (fun i ↦ ⟨(x i : ℝ) + δ i, hx_add i⟩)

/-- Nonnegativity $0 \le \omega_2(f; h)$ for `mvSecondModulus`. -/
theorem mvSecondModulus_nonneg {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) (h : Fin d → ℝ) :
    0 ≤ mvSecondModulus f h :=
  le_csSup (bddAbove_mvSecondModulusSet f h) (Set.mem_union_left _ (Set.mem_singleton 0))

/-- Global upper bound $\omega_2(f; h) \le 4 \|f\|_{C([0, 1]^d)}$. -/
theorem mvSecondModulus_le_four_mul_norm {d : ℕ} (f : C(Fin d → unitInterval, ℝ))
    (h : Fin d → ℝ) : mvSecondModulus f h ≤ 4 * ‖f‖ := by
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x, δ, hx_sub, hx_add, _, rfl⟩)
  · positivity
  · exact abs_secondDiff_le_four_mul_norm_mv f
      (fun i ↦ ⟨(x i : ℝ) - δ i, hx_sub i⟩) x (fun i ↦ ⟨(x i : ℝ) + δ i, hx_add i⟩)

/-- Coordinatewise monotonicity of `mvSecondModulus f`. -/
theorem mvSecondModulus_mono {d : ℕ} (f : C(Fin d → unitInterval, ℝ))
    {h₁ h₂ : Fin d → ℝ} (hh : ∀ i, h₁ i ≤ h₂ i) :
    mvSecondModulus f h₁ ≤ mvSecondModulus f h₂ := by
  rw [mvSecondModulus_def]; refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x, δ, hx_sub, hx_add, hδ, rfl⟩)
  · exact mvSecondModulus_nonneg f h₂
  · exact le_csSup (bddAbove_mvSecondModulusSet f h₂)
      (Set.mem_union_right _ ⟨x, δ, hx_sub, hx_add, fun i ↦ (hδ i).trans (hh i), rfl⟩)

/-- Vanishing $\omega_2(f; h) = 0$ whenever $h_i \le 0$ for all coordinates $i$. -/
theorem mvSecondModulus_of_forall_nonpos {d : ℕ} (f : C(Fin d → unitInterval, ℝ))
    {h : Fin d → ℝ} (hh : ∀ i, h i ≤ 0) : mvSecondModulus f h = 0 := by
  refine le_antisymm ?_ (mvSecondModulus_nonneg f h)
  rw [mvSecondModulus_def]; refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x, δ, hx_sub, hx_add, hδ, rfl⟩)
  · exact le_rfl
  · have hδ0 : ∀ i, δ i = 0 := fun i ↦
      abs_eq_zero.mp (le_antisymm ((hδ i).trans (hh i)) (abs_nonneg _))
    have e1 : (fun i ↦ (⟨(x i : ℝ) - δ i, hx_sub i⟩ : unitInterval)) = x := by
      ext i; simp [hδ0 i]
    have e2 : (fun i ↦ (⟨(x i : ℝ) + δ i, hx_add i⟩ : unitInterval)) = x := by
      ext i; simp [hδ0 i]
    rw [e1, e2, show f x - 2 * f x + f x = 0 by ring, abs_zero]

@[simp, grind =]
theorem mvSecondModulus_zero {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) :
    mvSecondModulus f 0 = 0 := mvSecondModulus_of_forall_nonpos f fun _ ↦ le_rfl

/-- Continuity at zero $\lim_{h \to 0} \omega_2(f; h) = 0$ for every $f \in C([0, 1]^d,
\mathbb{R})$. -/
theorem tendsto_mvSecondModulus_zero {d : ℕ} (f : C(Fin d → unitInterval, ℝ)) :
    Tendsto (mvSecondModulus f) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 3) (by positivity)
  refine ⟨η, hη_pos, fun h hh ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mvSecondModulus_nonneg f h)]
  rw [dist_eq_norm, sub_zero] at hh
  have hle_two : mvSecondModulus f h ≤ 2 * (ε / 3) := by
    rw [mvSecondModulus_def]; refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
    rintro r (rfl | ⟨x, δ, hx_sub, hx_add, hδ, rfl⟩)
    · positivity
    · have hcoord : ∀ i, |δ i| < η := fun i ↦ by
        rcases le_or_gt (h i) 0 with hhi | hhi
        · rw [le_antisymm ((hδ i).trans hhi) (abs_nonneg _)]; exact hη_pos
        · exact (hδ i).trans_lt ((le_abs_self (h i)).trans_lt
            ((Real.norm_eq_abs (h i) ▸ norm_le_pi_norm h i).trans_lt hh))
      have hd_sub : dist (fun i ↦ (⟨(x i : ℝ) - δ i, hx_sub i⟩ : unitInterval)) x < η := by
        rw [dist_pi_lt_iff hη_pos]; intro i
        simpa [Subtype.dist_eq, Real.dist_eq, abs_neg] using hcoord i
      have hd_add : dist (fun i ↦ (⟨(x i : ℝ) + δ i, hx_add i⟩ : unitInterval)) x < η := by
        rw [dist_pi_lt_iff hη_pos]; intro i
        simpa [Subtype.dist_eq, Real.dist_eq] using hcoord i
      have b1 := hη hd_sub; have b2 := hη hd_add; rw [Real.dist_eq] at b1 b2
      have htri := abs_add_le
        (f (fun i ↦ ⟨(x i : ℝ) - δ i, hx_sub i⟩) - f x)
        (f (fun i ↦ ⟨(x i : ℝ) + δ i, hx_add i⟩) - f x)
      rw [show f (fun i ↦ ⟨(x i : ℝ) - δ i, hx_sub i⟩) - 2 * f x +
          f (fun i ↦ ⟨(x i : ℝ) + δ i, hx_add i⟩) =
        (f (fun i ↦ ⟨(x i : ℝ) - δ i, hx_sub i⟩) - f x) +
          (f (fun i ↦ ⟨(x i : ℝ) + δ i, hx_add i⟩) - f x) by ring]
      linarith
  linarith

/-- Every univariate coordinate slice $t \mapsto f(\mathrm{update}\ x\ i\ t)$ has second-order
modulus bounded by `mvSecondModulus f (Pi.single i h)`. -/
theorem secondModulusOfContinuity_le_mvSecondModulus_single {d : ℕ}
    (f : C(Fin d → unitInterval, ℝ)) (i : Fin d) (x : Fin d → unitInterval)
    {g : C(unitInterval, ℝ)} (hg : ∀ t : unitInterval, g t = f (Function.update x i t))
    (h : ℝ) :
    g.secondModulusOfContinuity h ≤ mvSecondModulus f (Pi.single i h) := by
  rw [← intervalSecondModulus_unitInterval_eq, intervalSecondModulus_def]
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨δ, t, ht_sub, ht, ht_add, hδ, rfl⟩)
  · exact mvSecondModulus_nonneg f _
  · let x' : Fin d → unitInterval := Function.update x i ⟨t, ht⟩
    let δv : Fin d → ℝ := Pi.single i δ
    have hx'_sub : ∀ j, (x' j : ℝ) - δv j ∈ unitInterval := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [x', δv] using ht_sub
      · simp [x', δv, hji, (x j).2]
    have hx'_add : ∀ j, (x' j : ℝ) + δv j ∈ unitInterval := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [x', δv] using ht_add
      · simp [x', δv, hji, (x j).2]
    have hδv : ∀ j, |δv j| ≤ Pi.single (M := fun _ : Fin d ↦ ℝ) i h j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [δv] using hδ
      · simp [δv, hji]
    have e_sub : (fun j ↦ (⟨(x' j : ℝ) - δv j, hx'_sub j⟩ : unitInterval)) =
        Function.update x i ⟨t - δ, ht_sub⟩ := by
      ext j; by_cases hji : j = i
      · subst hji; simp [x', δv]
      · simp [x', δv, hji]
    have e_add : (fun j ↦ (⟨(x' j : ℝ) + δv j, hx'_add j⟩ : unitInterval)) =
        Function.update x i ⟨t + δ, ht_add⟩ := by
      ext j; by_cases hji : j = i
      · subst hji; simp [x', δv]
      · simp [x', δv, hji]
    rw [hg ⟨t - δ, ht_sub⟩, hg ⟨t, ht⟩, hg ⟨t + δ, ht_add⟩]
    refine le_csSup (bddAbove_mvSecondModulusSet f (Pi.single i h))
      (Set.mem_union_right _ ⟨x', δv, hx'_sub, hx'_add, hδv, ?_⟩)
    rw [show (fun j ↦ (⟨(x' j : ℝ) - δv j, hx'_sub j⟩ : unitInterval)) =
        Function.update x i ⟨t - δ, ht_sub⟩ from e_sub,
      show (fun j ↦ (⟨(x' j : ℝ) + δv j, hx'_add j⟩ : unitInterval)) =
        Function.update x i ⟨t + δ, ht_add⟩ from e_add]

private lemma continuous_update_coord {d : ℕ} (x : Fin d → unitInterval) (i : Fin d) :
    Continuous (fun t : unitInterval ↦ Function.update x i t) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact continuous_id
  · simp only [Function.update_of_ne hji]; exact continuous_const

/-- For $h \ge 0$, `mvSecondModulus f (Pi.single i h)` equals the supremum of univariate
second-order moduli across all coordinate-$i$ slices of `f`. -/
theorem mvSecondModulus_single_eq_ciSup {d : ℕ} (f : C(Fin d → unitInterval, ℝ))
    (i : Fin d) {h : ℝ} (hh : 0 ≤ h) :
    mvSecondModulus f (Pi.single i h) =
      ⨆ x : Fin d → unitInterval,
        (⟨fun t ↦ f (Function.update x i t),
          f.continuous.comp (continuous_pi fun j ↦ by
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hji]; exact continuous_const)⟩ :
          C(unitInterval, ℝ)).secondModulusOfContinuity h := by
  let slice : (Fin d → unitInterval) → C(unitInterval, ℝ) := fun x ↦
    ⟨fun t ↦ f (Function.update x i t), f.continuous.comp (continuous_update_coord x i)⟩
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simp only [Pi.single_zero, mvSecondModulus_zero,
      secondModulusOfContinuity_of_nonpos _ le_rfl, ciSup_const]
  · have hbdd : BddAbove (Set.range fun x ↦ (slice x).secondModulusOfContinuity h) :=
      ⟨mvSecondModulus f (Pi.single i h), by
        rintro _ ⟨x, rfl⟩
        exact secondModulusOfContinuity_le_mvSecondModulus_single f i x (fun _ ↦ rfl) h⟩
    refine le_antisymm ?_ (ciSup_le fun x ↦
      secondModulusOfContinuity_le_mvSecondModulus_single f i x (fun _ ↦ rfl) h)
    rw [mvSecondModulus_def]; refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
    rintro r (rfl | ⟨x, δ, hx_sub, hx_add, hδ, rfl⟩)
    · exact ((slice (fun _ ↦ 0)).secondModulusOfContinuity_nonneg h).trans (le_ciSup hbdd _)
    · have hδ_other : ∀ j, j ≠ i → δ j = 0 := fun j hji ↦
        abs_eq_zero.mp (le_antisymm ((hδ j).trans (by simp [hji])) (abs_nonneg _))
      have e_sub : (fun j ↦ (⟨(x j : ℝ) - δ j, hx_sub j⟩ : unitInterval)) =
          Function.update x i ⟨(x i : ℝ) - δ i, hx_sub i⟩ := by
        ext j; by_cases hji : j = i
        · subst hji; simp
        · simp [hji, hδ_other j hji]
      have e_mid : x = Function.update x i (x i) := (Function.update_eq_self i x).symm
      have e_add : (fun j ↦ (⟨(x j : ℝ) + δ j, hx_add j⟩ : unitInterval)) =
          Function.update x i ⟨(x i : ℝ) + δ i, hx_add i⟩ := by
        ext j; by_cases hji : j = i
        · subst hji; simp
        · simp [hji, hδ_other j hji]
      have hslice_le : |slice x ⟨(x i : ℝ) - δ i, hx_sub i⟩ - 2 * slice x (x i) +
          slice x ⟨(x i : ℝ) + δ i, hx_add i⟩| ≤ (slice x).secondModulusOfContinuity h := by
        rw [← intervalSecondModulus_unitInterval_eq]
        exact abs_centeredSecondDiff_le_intervalSecondModulus (slice x) (by simpa using hδ i)
          (hx_sub i) (x i).2 (hx_add i)
      have heq_val : |f (fun j ↦ ⟨(x j : ℝ) - δ j, hx_sub j⟩) - 2 * f x +
          f (fun j ↦ ⟨(x j : ℝ) + δ j, hx_add j⟩)| =
          |slice x ⟨(x i : ℝ) - δ i, hx_sub i⟩ - 2 * slice x (x i) +
            slice x ⟨(x i : ℝ) + δ i, hx_add i⟩| := by
        dsimp [slice]; rw [e_sub, e_add]; conv_lhs => arg 1; arg 1; arg 2; arg 2; rw [e_mid]
      rw [heq_val]; exact hslice_le.trans (le_ciSup hbdd x)

/-- Uniform error bound for Zhuk smoothing of a $d$-variate coordinate slice in terms of
`mvSecondModulus f (Pi.single i h)` ($0 < h \le 1 / 2$). -/
theorem norm_sub_zhukSmooth_slice_le_mvSecondModulus {d : ℕ}
    (f : C(Fin d → unitInterval, ℝ)) (i : Fin d) (x : Fin d → unitInterval)
    {g : C(unitInterval, ℝ)} (hg : ∀ t : unitInterval, g t = f (Function.update x i t))
    {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2) :
    ‖g - zhukSmooth hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) g‖ ≤
      (3 / 4) * mvSecondModulus f (Pi.single i h) :=
  (norm_sub_zhukSmooth_unitInterval_le hh0 hhb g).trans (mul_le_mul_of_nonneg_left
    (secondModulusOfContinuity_le_mvSecondModulus_single f i x hg h) (by norm_num))

/-- $L^\infty[0, 1]$ second-derivative bound for Zhuk smoothing of a $d$-variate coordinate slice
in terms of `mvSecondModulus f (Pi.single i h)` ($0 < h \le 1 / 2$). -/
theorem eLpNorm_secondDeriv_zhukSmoothFn_slice_toReal_le_mvSecondModulus {d : ℕ}
    (f : C(Fin d → unitInterval, ℝ)) (i : Fin d) (x : Fin d → unitInterval)
    {g : C(unitInterval, ℝ)} (hg : ∀ t : unitInterval, g t = f (Function.update x i t))
    {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2) :
    (MeasureTheory.eLpNorm (derivWithin
        (derivWithin (zhukSmoothFn hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) g) unitInterval)
        unitInterval) ⊤ (MeasureTheory.volume.restrict unitInterval)).toReal ≤
      (3 / 2) * h⁻¹ ^ 2 * mvSecondModulus f (Pi.single i h) :=
  (eLpNorm_secondDeriv_zhukSmoothFn_unitInterval_toReal_le hh0 hhb g).trans
    (mul_le_mul_of_nonneg_left
      (secondModulusOfContinuity_le_mvSecondModulus_single f i x hg h) (by positivity))

end MultivariateZhuk

/-! ### Bivariate second-order modulus and partial Zhuk extensions -/

section BivariateZhuk

/-- Bivariate second-order modulus of smoothness $\omega_2(f; h_1, h_2)$ on
`C(unitInterval × unitInterval, ℝ)`. -/
noncomputable def bivSecondModulus (f : C(unitInterval × unitInterval, ℝ)) (h₁ h₂ : ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ (x y δ₁ δ₂ : ℝ)
    (hx_sub : x - δ₁ ∈ unitInterval) (hx : x ∈ unitInterval) (hx_add : x + δ₁ ∈ unitInterval)
    (hy_sub : y - δ₂ ∈ unitInterval) (hy : y ∈ unitInterval) (hy_add : y + δ₂ ∈ unitInterval),
    |δ₁| ≤ h₁ ∧ |δ₂| ≤ h₂ ∧
      r = |f (⟨x - δ₁, hx_sub⟩, ⟨y - δ₂, hy_sub⟩) - 2 * f (⟨x, hx⟩, ⟨y, hy⟩) +
        f (⟨x + δ₁, hx_add⟩, ⟨y + δ₂, hy_add⟩)|})

/-- Explicit unfolding of `ContinuousMap.bivSecondModulus`. -/
theorem bivSecondModulus_def (f : C(unitInterval × unitInterval, ℝ)) (h₁ h₂ : ℝ) :
    bivSecondModulus f h₁ h₂ =
      sSup ({0} ∪ {r : ℝ | ∃ (x y δ₁ δ₂ : ℝ)
        (hx_sub : x - δ₁ ∈ unitInterval) (hx : x ∈ unitInterval) (hx_add : x + δ₁ ∈ unitInterval)
        (hy_sub : y - δ₂ ∈ unitInterval) (hy : y ∈ unitInterval) (hy_add : y + δ₂ ∈ unitInterval),
        |δ₁| ≤ h₁ ∧ |δ₂| ≤ h₂ ∧
          r = |f (⟨x - δ₁, hx_sub⟩, ⟨y - δ₂, hy_sub⟩) - 2 * f (⟨x, hx⟩, ⟨y, hy⟩) +
            f (⟨x + δ₁, hx_add⟩, ⟨y + δ₂, hy_add⟩)|}) := rfl

/-- Exact bridge between `bivSecondModulus` and `mvSecondModulus` on `Fin 2 → unitInterval`. -/
theorem bivSecondModulus_eq_mvSecondModulus (f : C(unitInterval × unitInterval, ℝ))
    (F : C(Fin 2 → unitInterval, ℝ)) (hfF : ∀ x y : unitInterval, f (x, y) = F ![x, y])
    (h₁ h₂ : ℝ) :
    bivSecondModulus f h₁ h₂ = mvSecondModulus F ![h₁, h₂] := by
  rw [bivSecondModulus_def, mvSecondModulus_def]; congr 2; ext r; constructor
  · rintro ⟨x, y, δ₁, δ₂, hx_sub, hx, hx_add, hy_sub, hy, hy_add, hδ₁, hδ₂, rfl⟩
    let z : Fin 2 → unitInterval := ![⟨x, hx⟩, ⟨y, hy⟩]; let δ : Fin 2 → ℝ := ![δ₁, δ₂]
    have hz_sub : ∀ i, (z i : ℝ) - δ i ∈ unitInterval := fun i ↦ by
      fin_cases i
      · simpa [z, δ] using hx_sub
      · simpa [z, δ] using hy_sub
    have hz_add : ∀ i, (z i : ℝ) + δ i ∈ unitInterval := fun i ↦ by
      fin_cases i
      · simpa [z, δ] using hx_add
      · simpa [z, δ] using hy_add
    refine ⟨z, δ, hz_sub, hz_add, fun i ↦ by fin_cases i <;> simpa [δ], ?_⟩
    rw [hfF, hfF, hfF]
    have es : (fun i ↦ (⟨(z i : ℝ) - δ i, hz_sub i⟩ : unitInterval)) =
        ![⟨x - δ₁, hx_sub⟩, ⟨y - δ₂, hy_sub⟩] := by ext i; fin_cases i <;> rfl
    have ea : (fun i ↦ (⟨(z i : ℝ) + δ i, hz_add i⟩ : unitInterval)) =
        ![⟨x + δ₁, hx_add⟩, ⟨y + δ₂, hy_add⟩] := by ext i; fin_cases i <;> rfl
    rw [es, ea]
  · rintro ⟨z, δ, hz_sub, hz_add, hδ, rfl⟩
    refine ⟨(z 0 : ℝ), (z 1 : ℝ), δ 0, δ 1, hz_sub 0, (z 0).2, hz_add 0,
      hz_sub 1, (z 1).2, hz_add 1, by simpa using hδ 0, by simpa using hδ 1, ?_⟩
    rw [hfF, hfF, hfF]
    have es : (fun i ↦ (⟨(z i : ℝ) - δ i, hz_sub i⟩ : unitInterval)) =
        ![⟨(z 0 : ℝ) - δ 0, hz_sub 0⟩, ⟨(z 1 : ℝ) - δ 1, hz_sub 1⟩] := by
      ext i; fin_cases i <;> rfl
    have em : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
    have ea : (fun i ↦ (⟨(z i : ℝ) + δ i, hz_add i⟩ : unitInterval)) =
        ![⟨(z 0 : ℝ) + δ 0, hz_add 0⟩, ⟨(z 1 : ℝ) + δ 1, hz_add 1⟩] := by
      ext i; fin_cases i <;> rfl
    rw [es, ea]; conv_lhs => arg 1; arg 1; arg 2; arg 2; rw [em]

private def bivToFin2 (f : C(unitInterval × unitInterval, ℝ)) : C(Fin 2 → unitInterval, ℝ) :=
  ⟨fun z ↦ f (z 0, z 1), f.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩

/-- Nonnegativity $0 \le \omega_2(f; h_1, h_2)$ for `bivSecondModulus`. -/
theorem bivSecondModulus_nonneg (f : C(unitInterval × unitInterval, ℝ)) (h₁ h₂ : ℝ) :
    0 ≤ bivSecondModulus f h₁ h₂ := by
  rw [bivSecondModulus_eq_mvSecondModulus f (bivToFin2 f) (fun _ _ ↦ rfl)]
  exact mvSecondModulus_nonneg _ _

/-- Monotonicity of `bivSecondModulus f` in both step arguments. -/
theorem bivSecondModulus_mono (f : C(unitInterval × unitInterval, ℝ))
    {h₁ h₁' h₂ h₂' : ℝ} (hh₁ : h₁ ≤ h₁') (hh₂ : h₂ ≤ h₂') :
    bivSecondModulus f h₁ h₂ ≤ bivSecondModulus f h₁' h₂' := by
  rw [bivSecondModulus_eq_mvSecondModulus f (bivToFin2 f) (fun _ _ ↦ rfl),
    bivSecondModulus_eq_mvSecondModulus f (bivToFin2 f) (fun _ _ ↦ rfl)]
  exact mvSecondModulus_mono _ fun i ↦ by fin_cases i <;> simpa

/-- Global upper bound $\omega_2(f; h_1, h_2) \le 4 \|f\|_{C([0, 1]^2)}$. -/
theorem bivSecondModulus_le_four_mul_norm (f : C(unitInterval × unitInterval, ℝ)) (h₁ h₂ : ℝ) :
    bivSecondModulus f h₁ h₂ ≤ 4 * ‖f‖ := by
  rw [bivSecondModulus_eq_mvSecondModulus f (bivToFin2 f) (fun _ _ ↦ rfl)]
  refine (mvSecondModulus_le_four_mul_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]; exact fun z ↦ f.norm_coe_le_norm (z 0, z 1)

/-- Horizontal partial function $f_y(x) = f(x, y)$ at fixed $y \in [0, 1]$. -/
def bivSliceY (f : C(unitInterval × unitInterval, ℝ)) (y : unitInterval) : C(unitInterval, ℝ) :=
  ⟨fun x ↦ f (x, y), f.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Explicit unfolding of `ContinuousMap.bivSliceY`. -/
theorem bivSliceY_def (f : C(unitInterval × unitInterval, ℝ)) (y : unitInterval) :
    bivSliceY f y =
      ⟨fun x ↦ f (x, y), f.continuous.comp (continuous_id.prodMk continuous_const)⟩ := rfl

@[simp, grind =]
theorem bivSliceY_apply (f : C(unitInterval × unitInterval, ℝ)) (y x : unitInterval) :
    bivSliceY f y x = f (x, y) := rfl

/-- Vertical partial function $f_x(y) = f(x, y)$ at fixed $x \in [0, 1]$. -/
def bivSliceX (f : C(unitInterval × unitInterval, ℝ)) (x : unitInterval) : C(unitInterval, ℝ) :=
  ⟨fun y ↦ f (x, y), f.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Explicit unfolding of `ContinuousMap.bivSliceX`. -/
theorem bivSliceX_def (f : C(unitInterval × unitInterval, ℝ)) (x : unitInterval) :
    bivSliceX f x =
      ⟨fun y ↦ f (x, y), f.continuous.comp (continuous_const.prodMk continuous_id)⟩ := rfl

@[simp, grind =]
theorem bivSliceX_apply (f : C(unitInterval × unitInterval, ℝ)) (x y : unitInterval) :
    bivSliceX f x y = f (x, y) := rfl

/-- Partial-modulus dominance $\omega_2(f_y; h) \le \omega_2(f; h, 0)$. -/
theorem secondModulusOfContinuity_bivSliceY_le (f : C(unitInterval × unitInterval, ℝ))
    (y : unitInterval) (h : ℝ) :
    (bivSliceY f y).secondModulusOfContinuity h ≤ bivSecondModulus f h 0 := by
  rw [bivSecondModulus_eq_mvSecondModulus f (bivToFin2 f) (fun _ _ ↦ rfl),
    show (![h, 0] : Fin 2 → ℝ) = Pi.single 0 h by ext i; fin_cases i <;> simp]
  exact secondModulusOfContinuity_le_mvSecondModulus_single (bivToFin2 f) 0 ![0, y] (fun _ ↦ rfl) h

/-- Supremum identity $\sup_{y \in [0, 1]} \omega_2(f_y; h) = \omega_2(f; h, 0)$. -/
theorem ciSup_secondModulusOfContinuity_bivSliceY (f : C(unitInterval × unitInterval, ℝ))
    (h : ℝ) :
    (⨆ y : unitInterval, (bivSliceY f y).secondModulusOfContinuity h) = bivSecondModulus f h 0 := by
  rcases lt_or_ge h 0 with hh | hh
  · rw [bivSecondModulus_eq_mvSecondModulus f (bivToFin2 f) (fun _ _ ↦ rfl),
      mvSecondModulus_of_forall_nonpos _ (fun i ↦ by fin_cases i <;> simp [hh.le])]
    simp [secondModulusOfContinuity_of_nonpos _ hh.le]
  · have hbdd : BddAbove (Set.range fun y ↦ (bivSliceY f y).secondModulusOfContinuity h) :=
      ⟨bivSecondModulus f h 0, by
        rintro _ ⟨y, rfl⟩; exact secondModulusOfContinuity_bivSliceY_le f y h⟩
    refine le_antisymm (ciSup_le fun y ↦ secondModulusOfContinuity_bivSliceY_le f y h) ?_
    rw [bivSecondModulus_eq_mvSecondModulus f (bivToFin2 f) (fun _ _ ↦ rfl),
      show (![h, 0] : Fin 2 → ℝ) = Pi.single 0 h by ext i; fin_cases i <;> simp,
      mvSecondModulus_single_eq_ciSup (bivToFin2 f) 0 hh]
    refine ciSup_le fun z ↦ ?_
    have hslice_eq : (⟨fun t ↦ bivToFin2 f (Function.update z 0 t),
        (bivToFin2 f).continuous.comp (continuous_update_coord z 0)⟩ :
        C(unitInterval, ℝ)) = bivSliceY f (z 1) := by ext t; rfl
    rw [hslice_eq]; exact le_ciSup hbdd (z 1)

/-- Partial-modulus dominance $\omega_2(f_x; h) \le \omega_2(f; 0, h)$. -/
theorem secondModulusOfContinuity_bivSliceX_le (f : C(unitInterval × unitInterval, ℝ))
    (x : unitInterval) (h : ℝ) :
    (bivSliceX f x).secondModulusOfContinuity h ≤ bivSecondModulus f 0 h := by
  rw [bivSecondModulus_eq_mvSecondModulus f (bivToFin2 f) (fun _ _ ↦ rfl),
    show (![0, h] : Fin 2 → ℝ) = Pi.single 1 h by ext i; fin_cases i <;> simp]
  exact secondModulusOfContinuity_le_mvSecondModulus_single (bivToFin2 f) 1 ![x, 0] (fun _ ↦ rfl) h

/-- Supremum identity $\sup_{x \in [0, 1]} \omega_2(f_x; h) = \omega_2(f; 0, h)$. -/
theorem ciSup_secondModulusOfContinuity_bivSliceX (f : C(unitInterval × unitInterval, ℝ))
    (h : ℝ) :
    (⨆ x : unitInterval, (bivSliceX f x).secondModulusOfContinuity h) = bivSecondModulus f 0 h := by
  rcases lt_or_ge h 0 with hh | hh
  · rw [bivSecondModulus_eq_mvSecondModulus f (bivToFin2 f) (fun _ _ ↦ rfl),
      mvSecondModulus_of_forall_nonpos _ (fun i ↦ by fin_cases i <;> simp [hh.le])]
    simp [secondModulusOfContinuity_of_nonpos _ hh.le]
  · have hbdd : BddAbove (Set.range fun x ↦ (bivSliceX f x).secondModulusOfContinuity h) :=
      ⟨bivSecondModulus f 0 h, by
        rintro _ ⟨x, rfl⟩; exact secondModulusOfContinuity_bivSliceX_le f x h⟩
    refine le_antisymm (ciSup_le fun x ↦ secondModulusOfContinuity_bivSliceX_le f x h) ?_
    rw [bivSecondModulus_eq_mvSecondModulus f (bivToFin2 f) (fun _ _ ↦ rfl),
      show (![0, h] : Fin 2 → ℝ) = Pi.single 1 h by ext i; fin_cases i <;> simp,
      mvSecondModulus_single_eq_ciSup (bivToFin2 f) 1 hh]
    refine ciSup_le fun z ↦ ?_
    have hslice_eq : (⟨fun t ↦ bivToFin2 f (Function.update z 1 t),
        (bivToFin2 f).continuous.comp (continuous_update_coord z 1)⟩ :
        C(unitInterval, ℝ)) = bivSliceX f (z 0) := by ext t; rfl
    rw [hslice_eq]; exact le_ciSup hbdd (z 0)

/-- Uniform error bound $\|f_y - S_h f_y\|_{C[0, 1]} \le \frac{3}{4}\,\omega_2(f_y; h)$. -/
theorem norm_sub_zhukSmooth_bivSliceY_le (f : C(unitInterval × unitInterval, ℝ))
    (y : unitInterval) {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2) :
    ‖bivSliceY f y - zhukSmooth hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) (bivSliceY f y)‖ ≤
      (3 / 4) * (bivSliceY f y).secondModulusOfContinuity h :=
  norm_sub_zhukSmooth_unitInterval_le hh0 hhb (bivSliceY f y)

/-- Uniform error bound $\|f_y - S_h f_y\|_{C[0, 1]} \le \frac{3}{4}\,\omega_2(f; h, 0)$. -/
theorem norm_sub_zhukSmooth_bivSliceY_le_bivSecondModulus (f : C(unitInterval × unitInterval, ℝ))
    (y : unitInterval) {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2) :
    ‖bivSliceY f y - zhukSmooth hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) (bivSliceY f y)‖ ≤
      (3 / 4) * bivSecondModulus f h 0 :=
  (norm_sub_zhukSmooth_bivSliceY_le f y hh0 hhb).trans
    (mul_le_mul_of_nonneg_left (secondModulusOfContinuity_bivSliceY_le f y h) (by norm_num))

/-- $L^\infty[0, 1]$ second-derivative bound $\|(S_h f_y)''\|_{L^\infty[0, 1]} \le
\frac{3}{2}\,h^{-2}\,\omega_2(f_y; h)$. -/
theorem eLpNorm_secondDeriv_zhukSmoothFn_bivSliceY_toReal_le
    (f : C(unitInterval × unitInterval, ℝ)) (y : unitInterval)
    {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2) :
    (MeasureTheory.eLpNorm (derivWithin
        (derivWithin (zhukSmoothFn hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) (bivSliceY f y))
          unitInterval) unitInterval) ⊤ (MeasureTheory.volume.restrict unitInterval)).toReal ≤
      (3 / 2) * h⁻¹ ^ 2 * (bivSliceY f y).secondModulusOfContinuity h :=
  eLpNorm_secondDeriv_zhukSmoothFn_unitInterval_toReal_le hh0 hhb (bivSliceY f y)

/-- $L^\infty[0, 1]$ second-derivative bound $\|(S_h f_y)''\|_{L^\infty[0, 1]} \le
\frac{3}{2}\,h^{-2}\,\omega_2(f; h, 0)$. -/
theorem eLpNorm_secondDeriv_zhukSmoothFn_bivSliceY_toReal_le_bivSecondModulus
    (f : C(unitInterval × unitInterval, ℝ)) (y : unitInterval)
    {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2) :
    (MeasureTheory.eLpNorm (derivWithin
        (derivWithin (zhukSmoothFn hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) (bivSliceY f y))
          unitInterval) unitInterval) ⊤ (MeasureTheory.volume.restrict unitInterval)).toReal ≤
      (3 / 2) * h⁻¹ ^ 2 * bivSecondModulus f h 0 :=
  (eLpNorm_secondDeriv_zhukSmoothFn_bivSliceY_toReal_le f y hh0 hhb).trans
    (mul_le_mul_of_nonneg_left (secondModulusOfContinuity_bivSliceY_le f y h) (by positivity))

/-- Uniform error bound $\|f_x - S_h f_x\|_{C[0, 1]} \le \frac{3}{4}\,\omega_2(f_x; h)$. -/
theorem norm_sub_zhukSmooth_bivSliceX_le (f : C(unitInterval × unitInterval, ℝ))
    (x : unitInterval) {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2) :
    ‖bivSliceX f x - zhukSmooth hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) (bivSliceX f x)‖ ≤
      (3 / 4) * (bivSliceX f x).secondModulusOfContinuity h :=
  norm_sub_zhukSmooth_unitInterval_le hh0 hhb (bivSliceX f x)

/-- Uniform error bound $\|f_x - S_h f_x\|_{C[0, 1]} \le \frac{3}{4}\,\omega_2(f; 0, h)$. -/
theorem norm_sub_zhukSmooth_bivSliceX_le_bivSecondModulus (f : C(unitInterval × unitInterval, ℝ))
    (x : unitInterval) {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2) :
    ‖bivSliceX f x - zhukSmooth hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) (bivSliceX f x)‖ ≤
      (3 / 4) * bivSecondModulus f 0 h :=
  (norm_sub_zhukSmooth_bivSliceX_le f x hh0 hhb).trans
    (mul_le_mul_of_nonneg_left (secondModulusOfContinuity_bivSliceX_le f x h) (by norm_num))

/-- $L^\infty[0, 1]$ second-derivative bound $\|(S_h f_x)''\|_{L^\infty[0, 1]} \le
\frac{3}{2}\,h^{-2}\,\omega_2(f_x; h)$. -/
theorem eLpNorm_secondDeriv_zhukSmoothFn_bivSliceX_toReal_le
    (f : C(unitInterval × unitInterval, ℝ)) (x : unitInterval)
    {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2) :
    (MeasureTheory.eLpNorm (derivWithin
        (derivWithin (zhukSmoothFn hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) (bivSliceX f x))
          unitInterval) unitInterval) ⊤ (MeasureTheory.volume.restrict unitInterval)).toReal ≤
      (3 / 2) * h⁻¹ ^ 2 * (bivSliceX f x).secondModulusOfContinuity h :=
  eLpNorm_secondDeriv_zhukSmoothFn_unitInterval_toReal_le hh0 hhb (bivSliceX f x)

/-- $L^\infty[0, 1]$ second-derivative bound $\|(S_h f_x)''\|_{L^\infty[0, 1]} \le
\frac{3}{2}\,h^{-2}\,\omega_2(f; 0, h)$. -/
theorem eLpNorm_secondDeriv_zhukSmoothFn_bivSliceX_toReal_le_bivSecondModulus
    (f : C(unitInterval × unitInterval, ℝ)) (x : unitInterval)
    {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2) :
    (MeasureTheory.eLpNorm (derivWithin
        (derivWithin (zhukSmoothFn hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) (bivSliceX f x))
          unitInterval) unitInterval) ⊤ (MeasureTheory.volume.restrict unitInterval)).toReal ≤
      (3 / 2) * h⁻¹ ^ 2 * bivSecondModulus f 0 h :=
  (eLpNorm_secondDeriv_zhukSmoothFn_bivSliceX_toReal_le f x hh0 hhb).trans
    (mul_le_mul_of_nonneg_left (secondModulusOfContinuity_bivSliceX_le f x h) (by positivity))

end BivariateZhuk

end Papers.arxiv_2402_16485
end
