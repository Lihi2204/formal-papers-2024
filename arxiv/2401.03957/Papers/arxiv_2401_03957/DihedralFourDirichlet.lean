module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Stempak, "Genuinely sharp
   estimates for heat kernels on some planar cones being Weyl chambers", arXiv:2401.03957,
   https://arxiv.org/abs/2401.03957, DOI: https://doi.org/10.1016/j.jde.2024.05.052. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.03957/README.md.
-/

public import Papers.arxiv_2401_03957.DihedralFourMixed
public import Papers.arxiv_2401_03957.DihedralFourDirichletClaims
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Sharp Dirichlet Heat Kernel Estimate (Theorem 1.3) and Long-Time Decay on $I_2(4)$

Claims 2–3 (`\eqref{cl2}`, `\eqref{cl1}`), `\eqref{ort}`, **Theorem 1.3 (`\label{thm:2}`,
`\eqref{sgn}`)**, boundary vanishing, and **Remark 4.4 (`\label{long2}`)** (`arXiv:2401.03957v1`).
Errata: `main.tex:782` (`not_min_inv_add_one_div_le_two`); `main.tex:735` (Claim 1 split at $X=1$).
-/

public section
namespace Papers.arxiv_2401_03957
open WeylChamber
open scoped InnerProductSpace RealInnerProductSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private lemma mul_one_ucomp {α : Type*} {S : Set α} {X₁ X₂ Z₁ : α → ℝ}
    (h1 : IsUniformlyComparableOn S X₁ Z₁) (h2 : IsUniformlyComparableOn S X₂ (fun _ ↦ 1)) :
    IsUniformlyComparableOn S (fun p ↦ X₁ p * X₂ p) Z₁ :=
  (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) (fun _ _ ↦ mul_one _)).mp (h1.mul h2)

private lemma div_add_one_le_one {α : Type*} {S : Set α} (f : α → ℝ)
    (hf0 : ∀ p ∈ S, 0 < f p) (hf1 : ∀ p ∈ S, f p ≤ 1) :
    IsUniformlyComparableOn S (fun p ↦ f p / (f p + 1)) f :=
  ⟨2, by norm_num, fun p hp ↦ ⟨hf0 p hp,
    by rw [inv_mul_eq_div, div_le_div_iff₀ two_pos (by linarith [hf0 p hp])]
       nlinarith [hf0 p hp, hf1 p hp],
    by rw [div_le_iff₀ (by linarith [hf0 p hp])]; nlinarith [hf0 p hp]⟩⟩

private lemma div_add_one_ge_one {α : Type*} {S : Set α} (f : α → ℝ) (hf1 : ∀ p ∈ S, 1 ≤ f p) :
    IsUniformlyComparableOn S (fun p ↦ f p / (f p + 1)) (fun _ ↦ 1) :=
  ⟨2, by norm_num, fun p hp ↦ ⟨one_pos,
    by rw [mul_one, inv_eq_one_div, div_le_div_iff₀ two_pos (by linarith [hf1 p hp])]
       linarith [hf1 p hp],
    by rw [mul_one, div_le_iff₀ (by linarith [hf1 p hp])]; linarith [hf1 p hp]⟩⟩

/-! ### Claim 2 (`\eqref{cl2}`): $L_X(s)$, `\eqref{inacz}`, `\eqref{ble}`, and `\eqref{new}` -/
section Claim2

/-- Claim 2 parameter region `0 < s < 1`, `0 < Y`, `max 1 Y < X ≤ Y + 1 / (1 - s)`. -/
def dihedralFourMidRegion : Set (ℝ × ℝ × ℝ) :=
  {p ∈ dihedralFourLayer | 1 < p.2.1 ∧ p.2.1 ≤ p.2.2 + 1 / (1 - p.1)}
theorem dihedralFourMidRegion_def : dihedralFourMidRegion =
    {p ∈ dihedralFourLayer | 1 < p.2.1 ∧ p.2.1 ≤ p.2.2 + 1 / (1 - p.1)} := by rfl
@[simp, grind =] theorem mem_dihedralFourMidRegion_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralFourMidRegion ↔
      0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.2 ∧ max 1 p.2.2 < p.2.1 ∧ p.2.1 ≤ p.2.2 + 1 / (1 - p.1) := by
  rw [dihedralFourMidRegion_def]
  simp only [Set.mem_ofPred_eq, mem_dihedralFourLayer_iff, max_lt_iff]; tauto

/-- Auxiliary function $L_X(s) = \frac{\sinh((1+s)X) - \frac{1+s}{1-s}\sinh((1-s)X)}{\sinh(s X)}$
(`main.tex:753`). -/
noncomputable def dihedralFourL (X s : ℝ) : ℝ :=
  (Real.sinh ((1 + s) * X) - ((1 + s) / (1 - s)) * Real.sinh ((1 - s) * X)) / Real.sinh (s * X)
theorem dihedralFourL_def (X s : ℝ) : dihedralFourL X s =
    (Real.sinh ((1 + s) * X) - ((1 + s) / (1 - s)) * Real.sinh ((1 - s) * X)) /
      Real.sinh (s * X) := by rfl

private lemma sinh_lt_mul_cosh_pos {u : ℝ} (hu : 0 < u) : Real.sinh u < u * Real.cosh u := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t ↦ t * Real.cosh t - Real.sinh t) (x * Real.sinh x) x :=
    fun x ↦ (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
  simpa using (strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hd x).deriv]
      exact mul_pos hx (Real.sinh_pos_iff.mpr hx)) le_rfl hu.le hu

private lemma hasDerivAt_dihedralFourL {X s : ℝ} (hX : 0 < X) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (dihedralFourL X) (((2 * s * X ^ 2 / (1 - s)) * (Real.sinh X / X -
      (Real.sinh (s * X) / (s * X)) * (Real.sinh ((1 - s) * X) / ((1 - s) * X)))) /
        Real.sinh (s * X) ^ 2) s := by
  have h1s := (sub_pos.mpr hs1).ne'; have hsx := (Real.sinh_pos_iff.mpr (mul_pos hs0 hX)).ne'
  have hX0 := hX.ne'; have hs0' := hs0.ne'
  let hA := (hasDerivAt_const s 1).add (hasDerivAt_id s)
  let hB := (hasDerivAt_const s 1).sub (hasDerivAt_id s)
  refine ((((hA.mul_const X).sinh.sub ((hA.div hB h1s).mul (hB.mul_const X).sinh)).div
    ((hasDerivAt_id s).mul_const X).sinh hsx).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (dihedralFourL_def X t).symm)).congr_deriv ?_
  have h1a := Real.sinh_add X (s * X); have h1b := Real.sinh_sub X (s * X)
  have h2a := Real.cosh_add X (s * X); have h2b := Real.cosh_sub X (s * X)
  rw [show X + s * X = (1 + s) * X by ring] at h1a h2a
  rw [show X - s * X = (1 - s) * X by ring] at h1b h2b
  congr 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply, id_eq, zero_add,
    zero_sub, h1a, h1b, h2a, h2b]; field_simp
  linear_combination 2 * s * (1 - s) * X * Real.sinh X * Real.cosh_sq_sub_sinh_sq (s * X)

/-- Strict monotonicity of $s \mapsto L_X(s)$ on $(0, 1)$ for $X > 0$ (`main.tex:797–812`). -/
theorem strictMonoOn_dihedralFourL {X : ℝ} (hX : 0 < X) :
    StrictMonoOn (dihedralFourL X) (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun s hs ↦ (hasDerivAt_dihedralFourL hX hs.1 hs.2).continuousAt.continuousWithinAt)
    fun s hs ↦ ?_
  rw [interior_Ioo] at hs; rw [(hasDerivAt_dihedralFourL hX hs.1 hs.2).deriv]
  have hine := sinh_div_mul_sinh_div_lt (mul_pos hs.1 hX) (mul_pos (sub_pos.mpr hs.2) hX)
  rw [show s * X + (1 - s) * X = X by ring] at hine
  exact div_pos (mul_pos (div_pos (mul_pos (mul_pos two_pos hs.1) (sq_pos_of_pos hX))
    (sub_pos.mpr hs.2)) (sub_pos.mpr hine))
    (sq_pos_of_pos (Real.sinh_pos_iff.mpr (mul_pos hs.1 hX)))

/-- Right limit $L_X(0^+) = 2 \cosh X - 2 \frac{\sinh X}{X}$ (`main.tex:816`). -/
theorem tendsto_dihedralFourL_zero_right {X : ℝ} (hX : 0 < X) :
    Filter.Tendsto (dihedralFourL X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * Real.cosh X - 2 * Real.sinh X / X)) := by
  have hev : (fun s : ℝ ↦ 2 * Real.cosh X - ((2 / (1 - s)) * (Real.sinh ((1 - s) * X) / X)) /
      (Real.sinh (X * s) / (X * s))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (dihedralFourL X) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)] with s hs1 hs2
    have hs0 := (Set.mem_Ioi.mp hs1).ne'; have h1s := (sub_pos.mpr hs2).ne'
    have hX0 := hX.ne'; have hsx := (Real.sinh_pos_iff.mpr (mul_pos hs1 hX)).ne'
    rw [dihedralFourL_def, show (1 + s) * X = X + s * X by ring,
      show (1 - s) * X = X - s * X by ring, Real.sinh_add, Real.sinh_sub, mul_comm X s]
    field_simp; ring
  have hc : ContinuousAt (fun s : ℝ ↦ (2 / (1 - s)) * (Real.sinh ((1 - s) * X) / X)) 0 :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)).mul
      (((Real.continuous_sinh.comp ((continuous_const.sub continuous_id).mul
        continuous_const)).div_const X).continuousAt)
  simpa only [sub_zero, div_one, one_mul, mul_div_assoc'] using
    (tendsto_const_nhds.sub ((hc.tendsto.mono_left nhdsWithin_le_nhds).div
      (tendsto_sinh_mul_div_zero hX.ne') one_ne_zero)).congr' hev

/-- Left limit $L_X(1^-) = 2 \cosh X - 2 \frac{X}{\sinh X}$ (`main.tex:820`). -/
theorem tendsto_dihedralFourL_one_left {X : ℝ} (hX : 0 < X) :
    Filter.Tendsto (dihedralFourL X) (nhdsWithin 1 (Set.Iio 1))
      (nhds (2 * Real.cosh X - 2 * X / Real.sinh X)) := by
  have hev : (fun s : ℝ ↦ (Real.sinh ((1 + s) * X) - (1 + s) * X * (Real.sinh (X * (1 - s)) /
      (X * (1 - s)))) / Real.sinh (s * X)) =ᶠ[nhdsWithin 1 (Set.Iio 1)] (dihedralFourL X) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
    have h1s := (sub_pos.mpr hs).ne'; have hX0 := hX.ne'
    rw [dihedralFourL_def, mul_comm X (1 - s)]; field_simp
  have h1s : Filter.Tendsto (fun s : ℝ ↦ 1 - s) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (continuousAt_id (x := (1 : ℝ)).const_sub 1).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs ↦ sub_pos.mpr (Set.mem_Iio.mp hs)⟩
  rw [← show (Real.sinh ((1 + 1) * X) - (1 + 1) * X * 1) / Real.sinh (1 * X) =
      2 * Real.cosh X - 2 * X / Real.sinh X by
    rw [show (1 + 1) * X = 2 * X by ring, one_mul, mul_one, Real.sinh_two_mul]; field_simp]
  refine ((((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds).sub
    (((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds).mul
      ((tendsto_sinh_mul_div_zero hX.ne').comp h1s))).div
    ((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds)
    (by simpa using (Real.sinh_pos_iff.mpr hX).ne')).congr' hev

theorem dihedralFourL_bounds {X s : ℝ} (hX : 0 < X) (hs0 : 0 < s) (hs1 : s < 1) :
    2 * Real.cosh X - 2 * Real.sinh X / X < dihedralFourL X s ∧
      dihedralFourL X s < 2 * Real.cosh X - 2 * X / Real.sinh X := by
  have hm := strictMonoOn_dihedralFourL hX
  have hlt1 : 2 * Real.cosh X - 2 * Real.sinh X / X ≤ dihedralFourL X (s / 2) :=
    le_of_tendsto (tendsto_dihedralFourL_zero_right hX) <| by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (half_pos hs0))]
        with t t1 t2; exact (hm ⟨t1, by linarith⟩ ⟨by linarith, by linarith⟩ t2).le
  have hrt2 : dihedralFourL X ((s + 1) / 2) ≤ 2 * Real.cosh X - 2 * X / Real.sinh X :=
    ge_of_tendsto (tendsto_dihedralFourL_one_left hX) <| by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds (by linarith :
        (s + 1) / 2 < 1))] with t t1 t2
      exact (hm ⟨by linarith, by linarith⟩ ⟨by linarith, t1⟩ t2).le
  exact ⟨hlt1.trans_lt (hm ⟨by linarith, by linarith⟩ ⟨hs0, hs1⟩ (by linarith)),
    (hm ⟨hs0, hs1⟩ ⟨by linarith, by linarith⟩ (by linarith)).trans_le hrt2⟩

theorem dihedralFourL_pos {X s : ℝ} (hX : 0 < X) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < dihedralFourL X s :=
  (sub_pos.mpr ((div_lt_iff₀ hX).mpr (by linarith [sinh_lt_mul_cosh_pos hX]))).trans
    (dihedralFourL_bounds hX hs0 hs1).1

/-- Asymptotic `\eqref{inacz}`: $L_X(s) \simeq e^X$ for $X > 1$ and $0 < s < 1$. -/
theorem isUniformlyComparableOn_dihedralFourL :
    IsUniformlyComparableOn {q : ℝ × ℝ | 1 < q.1 ∧ 0 < q.2 ∧ q.2 < 1}
      (fun q ↦ dihedralFourL q.1 q.2) (fun q ↦ Real.exp q.1) := by
  have ht1 : Real.tanh 1 < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1)]
    linarith [Real.cosh_sub_sinh 1, Real.exp_pos (-1)]
  refine isUniformlyComparableOn_iff_exists_pos.mpr
    ⟨1 - Real.tanh 1, 2, sub_pos.mpr ht1, two_pos, fun q ⟨hX, hs0, hs1⟩ ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := dihedralFourL_bounds (zero_lt_one.trans hX) hs0 hs1
  have hanti : Real.tanh q.1 / q.1 < Real.tanh 1 := by
    simpa using strictAntiOn_tanh_div_self (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr (zero_lt_one.trans hX)) hX
  have hc0 := Real.cosh_pos q.1
  have hch : Real.exp q.1 / 2 ≤ Real.cosh q.1 ∧ Real.cosh q.1 ≤ Real.exp q.1 := by
    rw [Real.cosh_eq]; exact ⟨by linarith [Real.exp_pos (-q.1)],
      by linarith [Real.exp_le_exp.mpr (by linarith : -q.1 ≤ q.1)]⟩
  have hlo2 : (1 - Real.tanh 1) * Real.exp q.1 ≤ 2 * Real.cosh q.1 - 2 * Real.sinh q.1 / q.1 :=
    (mul_le_mul (by linarith : 1 - Real.tanh 1 ≤ 1 - Real.tanh q.1 / q.1)
      (by linarith : Real.exp q.1 ≤ 2 * Real.cosh q.1) (Real.exp_pos q.1).le
      (by linarith)).trans_eq (by rw [Real.tanh_eq_sinh_div_cosh]; field_simp)
  have hpos := div_pos (by linarith : 0 < 2 * q.1) (Real.sinh_pos_iff.mpr (zero_lt_one.trans hX))
  exact ⟨Real.exp_pos q.1, by linarith, by linarith⟩

/-- Explicit refutation of `main.tex:782`: $\min(1/s, 1 + 1/(1-s)) \le 2$ fails at $s = 1 / 3$
(where it equals $5 / 2$), while $\min(1/s, 1 + 1/(1-s)) < 3$ holds for all $s \in (0, 1)$. -/
theorem not_min_inv_add_one_div_le_two :
    min ((1 : ℝ) / (1 / 3)) (1 + 1 / (1 - 1 / 3)) = 5 / 2 ∧
      ¬ min ((1 : ℝ) / (1 / 3)) (1 + 1 / (1 - 1 / 3)) ≤ 2 ∧
      ∀ s : ℝ, 0 < s → s < 1 → min (1 / s) (1 + 1 / (1 - s)) < 3 := by
  refine ⟨by norm_num, by norm_num, fun s hs0 hs1 ↦ ?_⟩
  rcases le_or_gt s (1 / 3) with hs | hs
  · have : 1 / (1 - s) ≤ 3 / 2 := (div_le_div_iff₀ (sub_pos.mpr hs1) two_pos).mpr (by linarith)
    exact (min_le_right _ _).trans_lt (by linarith)
  · exact (min_le_left _ _).trans_lt ((div_lt_iff₀ hs0).mpr (by linarith))

/-- Equivalence `\eqref{ble}`: $\frac{\sinh Y \sinh(s X)}{\sinh^2 X \sinh(s Y)} e^X \simeq 1$ on
`dihedralFourMidRegion`. -/
theorem isUniformlyComparableOn_ble_claim2 :
    IsUniformlyComparableOn dihedralFourMidRegion
      (fun p ↦ (Real.sinh p.2.2 * Real.sinh (p.1 * p.2.1)) /
        (Real.sinh p.2.1 ^ 2 * Real.sinh (p.1 * p.2.2)) * Real.exp p.2.1) (fun _ ↦ 1) := by
  let S := dihedralFourMidRegion
  have hm := fun {p : ℝ × ℝ × ℝ} (hp : p ∈ S) ↦ mem_dihedralFourMidRegion_iff.mp hp
  let hsh (f : ℝ × ℝ × ℝ → ℝ) (hf : ∀ p ∈ S, 0 < f p) :=
    isUniformlyComparableOn_sinh.comp_mapsTo (f := f) (T := S) hf
  have hX : IsUniformlyComparableOn S (fun p ↦ Real.sinh p.2.1) (fun p ↦ Real.exp p.2.1) :=
    (hsh (fun p ↦ p.2.1) fun p hp ↦ zero_lt_one.trans (max_lt_iff.mp (hm hp).2.2.2.1).1).trans <|
      (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) (fun _ _ ↦ one_mul _)).mp
        ((div_add_one_ge_one (fun p ↦ p.2.1) fun p hp ↦ (max_lt_iff.mp (hm hp).2.2.2.1).1.le).mul
          (IsUniformlyComparableOn.refl fun p _ ↦ Real.exp_pos p.2.1))
  have h1s : ∀ p ∈ S, (1 - p.1) * (p.2.1 - p.2.2) ≤ 1 := fun p hp ↦ by
    have := hm hp; rw [mul_comm, ← le_div_iff₀ (sub_pos.mpr this.2.1)]; linarith
  have hexp : IsUniformlyComparableOn S
      (fun p ↦ Real.exp (-(1 - p.1) * (p.2.1 - p.2.2))) (fun _ ↦ 1) :=
    isUniformlyComparableOn_iff_exists_pos.mpr ⟨Real.exp (-1), 1, Real.exp_pos _, one_pos,
      fun p hp ↦ ⟨one_pos, by simpa using Real.exp_le_exp.mpr (by linarith [h1s p hp]), by
        simpa using Real.exp_le_exp.mpr
          (by nlinarith [(hm hp).2.1, (max_lt_iff.mp (hm hp).2.2.2.1).2])⟩⟩
  have hQ : IsUniformlyComparableOn S
      (fun p ↦ (p.2.1 / (p.2.2 + 1)) * ((p.1 * p.2.2 + 1) / (p.1 * p.2.1 + 1))) (fun _ ↦ 1) :=
    isUniformlyComparableOn_iff_exists_pos.mpr ⟨1 / 4, 1, by norm_num, one_pos, fun p hp ↦ by
      obtain ⟨hs0, _, hY0, hmax, _⟩ := hm hp; obtain ⟨h1X, hYX⟩ := max_lt_iff.mp hmax
      have hX0 := zero_lt_one.trans h1X
      have hden : 0 < (p.2.2 + 1) * (p.1 * p.2.1 + 1) := by positivity
      exact ⟨one_pos,
        by rw [mul_one, div_mul_div_comm, le_div_iff₀ hden]; nlinarith [mul_pos hs0 hX0, hY0],
        by rw [mul_one, div_mul_div_comm, div_le_iff₀ hden]
           linarith [h1s p hp, mul_pos hs0 hY0]⟩⟩
  refine (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) (fun p hp ↦ ?_)).mp
    ((((hsh (fun p ↦ p.2.2) fun _ hp ↦ (hm hp).2.2.1).mul
      (hsh (fun p ↦ p.1 * p.2.1) fun _ hp ↦
        mul_pos (hm hp).1 (zero_lt_one.trans (max_lt_iff.mp (hm hp).2.2.2.1).1))).div
      ((hX.pow 2).mul (hsh (fun p ↦ p.1 * p.2.2) fun _ hp ↦
        mul_pos (hm hp).1 (hm hp).2.2.1))).mul
      (IsUniformlyComparableOn.refl fun p _ ↦ Real.exp_pos p.2.1)) |>.trans
    (mul_one_ucomp hQ hexp)
  obtain ⟨hs0, _, hY0, hmax, _⟩ := hm hp; have hX0 := zero_lt_one.trans (max_lt_iff.mp hmax).1
  rw [show Real.exp (-(1 - p.1) * (p.2.1 - p.2.2)) = Real.exp p.2.2 * Real.exp (p.1 * p.2.1) /
      (Real.exp p.2.1 ^ 2 * Real.exp (p.1 * p.2.2)) * Real.exp p.2.1 by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
    congr 1; ring]; field_simp

/-- Formula for $\partial_X G(s, X, Y)$ (`main.tex:748`). -/
noncomputable def dihedralFourGDerivX (s X Y : ℝ) : ℝ :=
  (1 / 2) * (1 - s) * (Real.sinh Y * Real.sinh (s * X) /
    (Real.sinh X ^ 2 * Real.sinh (s * Y))) * dihedralFourL X s
theorem dihedralFourGDerivX_def (s X Y : ℝ) : dihedralFourGDerivX s X Y =
    (1 / 2) * (1 - s) * (Real.sinh Y * Real.sinh (s * X) /
      (Real.sinh X ^ 2 * Real.sinh (s * Y))) * dihedralFourL X s := by rfl

theorem hasDerivAt_dihedralFourG_X {s X Y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hX : 0 < X)
    (hY : 0 < Y) : HasDerivAt (fun T ↦ dihedralFourG s T Y) (dihedralFourGDerivX s X Y) X := by
  have hden : Real.sinh X * Real.sinh (s * Y) ≠ 0 :=
    (mul_pos (Real.sinh_pos_iff.mpr hX) (Real.sinh_pos_iff.mpr (mul_pos hs0 hY))).ne'
  refine (((hasDerivAt_const X 1).sub (((((hasDerivAt_id X).const_mul s).sinh.mul_const
    (Real.sinh Y)).congr_deriv (by dsimp)).div
    ((Real.hasDerivAt_sinh X).mul_const (Real.sinh (s * Y))) hden)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun T ↦ dihedralFourG_def s T Y)).congr_deriv ?_
  have ha := Real.sinh_add X (s * X); have hb := Real.sinh_sub X (s * X)
  rw [show X + s * X = (1 + s) * X by ring] at ha; rw [show X - s * X = (1 - s) * X by ring] at hb
  have h1s := (sub_pos.mpr hs1).ne'; have hX_s := (Real.sinh_pos_iff.mpr hX).ne'
  have hsx := (Real.sinh_pos_iff.mpr (mul_pos hs0 hX)).ne'
  have hsy := (Real.sinh_pos_iff.mpr (mul_pos hs0 hY)).ne'
  simp only [id_eq]; rw [dihedralFourGDerivX_def, dihedralFourL_def, ha, hb]; field_simp; ring

/-- Uniform comparability `\eqref{new}`: $\partial_X G(s, X, Y) \simeq 1 - s$ on
`dihedralFourMidRegion`. -/
theorem isUniformlyComparableOn_deriv_dihedralFourG_claim2 :
    IsUniformlyComparableOn dihedralFourMidRegion
      (fun p ↦ dihedralFourGDerivX p.1 p.2.1 p.2.2) (fun p ↦ 1 - p.1) := by
  have hL := isUniformlyComparableOn_dihedralFourL.comp_mapsTo
    (f := fun p : ℝ × ℝ × ℝ ↦ (p.2.1, p.1)) (T := dihedralFourMidRegion) fun _ hp ↦
    let ⟨hs0, hs1, _, hmax, _⟩ := mem_dihedralFourMidRegion_iff.mp hp
    ⟨(max_lt_iff.mp hmax).1, hs0, hs1⟩
  have h1s := (IsUniformlyComparableOn.refl (S := dihedralFourMidRegion) fun _ hp ↦
    sub_pos.mpr (mem_dihedralFourMidRegion_iff.mp hp).2.1).const_mul_left (c := 1 / 2) (by norm_num)
  refine (IsUniformlyComparableOn.congr (fun p _ ↦ ?_) (fun _ _ ↦ by simp)).mp
    (h1s.mul (isUniformlyComparableOn_ble_claim2.mul
      (hL.div (IsUniformlyComparableOn.refl fun p _ ↦ Real.exp_pos p.2.1))))
  rw [dihedralFourGDerivX_def]; have he : Real.exp p.2.1 ≠ 0 := (Real.exp_pos _).ne'; field_simp

/-- **Claim 2 (`\eqref{cl2}`)**: $G(s, X, Y) \simeq (1 - s)(X - Y)$ on `dihedralFourMidRegion`. -/
theorem isUniformlyComparableOn_dihedralFourG_claim2 :
    IsUniformlyComparableOn dihedralFourMidRegion
      (fun p ↦ dihedralFourG p.1 p.2.1 p.2.2) (fun p ↦ (1 - p.1) * (p.2.1 - p.2.2)) := by
  obtain ⟨C₁, hC₁, hcl1⟩ := isUniformlyComparableOn_dihedralFourG_claim1
  obtain ⟨C₂, hC₂, hcl2⟩ := isUniformlyComparableOn_deriv_dihedralFourG_claim2
  have hinv1 := inv_anti₀ (zero_lt_one.trans_le hC₁) (le_max_left C₁ C₂)
  have hinv2 := inv_anti₀ (zero_lt_one.trans_le hC₂) (le_max_right C₁ C₂)
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun p hp ↦ ?_⟩
  obtain ⟨hs0, hs1, hY0, hmax, hbd⟩ := mem_dihedralFourMidRegion_iff.mp hp
  obtain ⟨h1X, hYX⟩ := max_lt_iff.mp hmax; have hpos := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hYX)
  have hmvt : ∀ {a : ℝ}, 0 < a → a < p.2.1 → p.2.2 ≤ a → 1 ≤ a →
      C₂⁻¹ * ((1 - p.1) * (p.2.1 - a)) ≤ dihedralFourG p.1 p.2.1 p.2.2 -
        dihedralFourG p.1 a p.2.2 ∧ dihedralFourG p.1 p.2.1 p.2.2 - dihedralFourG p.1 a p.2.2 ≤
          C₂ * ((1 - p.1) * (p.2.1 - a)) := fun {a} ha0 hap hYa ha1 ↦ by
    obtain ⟨T, hT, hslope⟩ := exists_hasDerivAt_eq_slope (fun T ↦ dihedralFourG p.1 T p.2.2)
      (fun T ↦ dihedralFourGDerivX p.1 T p.2.2) hap (fun T hT ↦ (hasDerivAt_dihedralFourG_X
        hs0 hs1 (lt_of_lt_of_le ha0 hT.1) hY0).continuousAt.continuousWithinAt)
      fun T hT ↦ hasDerivAt_dihedralFourG_X hs0 hs1 (ha0.trans hT.1) hY0
    obtain ⟨_, hlo, hhi⟩ := hcl2 (p.1, T, p.2.2) (mem_dihedralFourMidRegion_iff.mpr
      ⟨hs0, hs1, hY0, max_lt_iff.mpr ⟨lt_of_le_of_lt ha1 hT.1, lt_of_le_of_lt hYa hT.1⟩,
        hT.2.le.trans hbd⟩)
    have hpa := sub_pos.mpr hap; dsimp only at hlo hhi
    rw [hslope, le_div_iff₀ hpa] at hlo; rw [hslope, div_le_iff₀ hpa] at hhi
    exact ⟨by linarith, by linarith⟩
  rcases le_or_gt 1 p.2.2 with h1Y | hY1
  · obtain ⟨hlo, hhi⟩ := hmvt hY0 hYX le_rfl h1Y
    rw [dihedralFourG_self hs0.ne' hY0.ne', sub_zero] at hlo hhi
    exact ⟨hpos, (mul_le_mul_of_nonneg_right hinv2 hpos.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)⟩
  · obtain ⟨_, hlo1, hhi1⟩ := hcl1 (p.1, (1 : ℝ), p.2.2)
      (mem_dihedralFourSmallRegion_iff.mpr ⟨hs0, hs1, hY0, hY1, le_rfl⟩)
    dsimp only at hlo1 hhi1; rw [mul_one] at hlo1 hhi1
    obtain ⟨hlo2, hhi2⟩ := hmvt zero_lt_one h1X hY1.le le_rfl
    have hp1 := mul_nonneg (sub_pos.mpr hs1).le (sub_pos.mpr hY1).le
    have hp2 := mul_nonneg (sub_pos.mpr hs1).le (sub_pos.mpr h1X).le
    exact ⟨hpos, by nlinarith [mul_le_mul_of_nonneg_right hinv1 hp1,
        mul_le_mul_of_nonneg_right hinv2 hp2],
      by nlinarith [mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hp1,
        mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hp2]⟩

end Claim2

/-! ### Claim 3 (`\eqref{cl1}`): large-$X$ lower bound $1 - 1 / \sinh 1 < G(s, X, Y) < 1$ -/
section Claim3

/-- Claim 3 parameter region `0 < s < 1`, `0 < Y`, `Y + 1 / (1 - s) < X`. -/
def dihedralFourLargeRegion : Set (ℝ × ℝ × ℝ) :=
  {p ∈ dihedralFourLayer | p.2.2 + 1 / (1 - p.1) < p.2.1}
theorem dihedralFourLargeRegion_def : dihedralFourLargeRegion =
    {p ∈ dihedralFourLayer | p.2.2 + 1 / (1 - p.1) < p.2.1} := by rfl
@[simp, grind =] theorem mem_dihedralFourLargeRegion_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralFourLargeRegion ↔
      0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.2 ∧ p.2.2 + 1 / (1 - p.1) < p.2.1 := by
  rw [dihedralFourLargeRegion_def]; simp only [Set.mem_ofPred_eq, mem_dihedralFourLayer_iff]
  exact ⟨fun ⟨⟨h1, h2, h3, _⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3, by linarith [one_div_pos.mpr (sub_pos.mpr h2)]⟩, h4⟩⟩

/-- Boundary ratio `1 - G(s, y + 1/(1-s), y)` appearing in the Claim 3 lower bound. -/
noncomputable def dihedralFourGs (s y : ℝ) : ℝ :=
  (Real.sinh (s * (y + 1 / (1 - s))) * Real.sinh y) /
    (Real.sinh (y + 1 / (1 - s)) * Real.sinh (s * y))
theorem dihedralFourGs_def (s y : ℝ) : dihedralFourGs s y =
    (Real.sinh (s * (y + 1 / (1 - s))) * Real.sinh y) /
      (Real.sinh (y + 1 / (1 - s)) * Real.sinh (s * y)) := by rfl

private lemma mul_cosh_div_sinh_lt {s A : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A) :
    s * (Real.cosh (s * A) / Real.sinh (s * A)) < Real.cosh A / Real.sinh A := by
  have hsA := mul_pos hs0 hA
  have hlt := strictAntiOn_tanh_div_self hsA hA (by nlinarith : s * A < A)
  simp only [Real.tanh_eq_sinh_div_cosh, div_div] at hlt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
  rw [mul_div_assoc', div_lt_div_iff₀ (Real.sinh_pos_iff.mpr hsA) (Real.sinh_pos_iff.mpr hA)]
  rw [show Real.sinh A * (Real.cosh (s * A) * (s * A)) =
      A * (s * Real.cosh (s * A) * Real.sinh A) by ring,
    show Real.sinh (s * A) * (Real.cosh A * A) =
      A * (Real.cosh A * Real.sinh (s * A)) by ring] at hlt
  exact lt_of_mul_lt_mul_left hlt hA.le

theorem dihedralFourGs_lt_inv_sinh_one {s y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hy : 0 < y) :
    dihedralFourGs s y < (1 / s) * (Real.sinh (s / (1 - s)) / Real.sinh (1 / (1 - s))) ∧
      (1 / s) * (Real.sinh (s / (1 - s)) / Real.sinh (1 / (1 - s))) < (Real.sinh 1)⁻¹ := by
  have h1s := sub_pos.mpr hs1; have hA := one_div_pos.mpr h1s
  have hsA := div_pos hs0 h1s; have hsy := mul_pos hs0 hy
  have hc2 := mul_cosh_div_sinh_lt hs0 hs1 hA; rw [mul_one_div] at hc2
  have hsum : s * (Real.cosh (s * y) / Real.sinh (s * y) + Real.cosh (s / (1 - s)) /
      Real.sinh (s / (1 - s))) < Real.cosh y / Real.sinh y + Real.cosh (1 / (1 - s)) /
      Real.sinh (1 / (1 - s)) := by linarith [mul_cosh_div_sinh_lt hs0 hs1 hy]
  refine ⟨?_, ?_⟩
  · have hsy_s := (Real.sinh_pos_iff.mpr hsy).ne'; have hy_s := (Real.sinh_pos_iff.mpr hy).ne'
    have hA_s := (Real.sinh_pos_iff.mpr hA).ne'; have hsA_s := (Real.sinh_pos_iff.mpr hsA).ne'
    field_simp at hsum
    rw [dihedralFourGs_def, one_div s, inv_mul_eq_div, div_div, div_lt_div_iff₀
      (mul_pos (Real.sinh_pos_iff.mpr (add_pos hy hA)) (Real.sinh_pos_iff.mpr hsy))
      (mul_pos (Real.sinh_pos_iff.mpr hA) hs0),
      show s * (y + 1 / (1 - s)) = s * y + s / (1 - s) by ring, Real.sinh_add,
      Real.sinh_add y (1 / (1 - s))]
    ring_nf at hsum ⊢; linarith
  · have hine := sinh_div_mul_sinh_div_lt one_pos hsA; have hne1 := h1s.ne'
    rw [show (1 : ℝ) + s / (1 - s) = 1 / (1 - s) by field_simp; ring, div_one] at hine
    have hm := mul_lt_mul_of_pos_right hine hsA
    rw [mul_assoc, div_mul_cancel₀ _ hsA.ne', div_div_eq_mul_div, div_one, mul_assoc,
      mul_comm (1 - s), div_mul_cancel₀ _ hne1] at hm
    rw [one_div s, inv_mul_eq_div, div_div, ← one_div (Real.sinh 1), div_lt_div_iff₀
      (mul_pos (Real.sinh_pos_iff.mpr hA) hs0) (Real.sinh_pos_iff.mpr one_pos), one_mul]
    rwa [mul_comm (Real.sinh 1)] at hm

theorem dihedralFourG_bounds_claim3 {s X Y : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hY : 0 < Y) (hX : Y + 1 / (1 - s) < X) :
    1 - (Real.sinh 1)⁻¹ < dihedralFourG s X Y ∧ dihedralFourG s X Y < 1 := by
  have hA := add_pos hY (one_div_pos.mpr (sub_pos.mpr hs1))
  have hm := mul_lt_mul_of_pos_right
    (strictAntiOn_sinh_mul_div_sinh ⟨hs0, hs1⟩ hA (hA.trans hX) hX)
    (div_pos (Real.sinh_pos_iff.mpr hY) (Real.sinh_pos_iff.mpr (mul_pos hs0 hY)))
  dsimp only at hm; simp_rw [div_mul_div_comm] at hm; rw [← dihedralFourGs_def] at hm
  obtain ⟨h1, h2⟩ := dihedralFourGs_lt_inv_sinh_one hs0 hs1 hY
  have hGeq := dihedralFourG_def s X Y
  exact ⟨by linarith, dihedralFourG_lt_one hs0 (hA.trans hX) hY⟩

/-- **Claim 3 (`\eqref{cl1}`)**: $G(s, X, Y) \simeq 1$ on `dihedralFourLargeRegion`. -/
theorem isUniformlyComparableOn_dihedralFourG_claim3 :
    IsUniformlyComparableOn dihedralFourLargeRegion
      (fun p ↦ dihedralFourG p.1 p.2.1 p.2.2) (fun _ ↦ 1) := by
  refine isUniformlyComparableOn_iff_exists_pos.mpr ⟨1 - (Real.sinh 1)⁻¹, 1,
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.self_lt_sinh_iff.mpr one_pos)), one_pos, fun p hp ↦ ?_⟩
  obtain ⟨hs0, hs1, hY, hX⟩ := mem_dihedralFourLargeRegion_iff.mp hp
  have hb := dihedralFourG_bounds_claim3 hs0 hs1 hY hX; exact ⟨one_pos, by linarith, by linarith⟩

end Claim3

/-! ### Global $G$ bound, `\eqref{ort}`, Theorem 1.3 (`\eqref{sgn}`), boundary, Remark 4.4 -/
section GlobalEstimateAndMainTheorem

/-- Unified global comparability of $G(s, X, Y)$ on `dihedralFourLayer` combining Claims 1–3. -/
theorem isUniformlyComparableOn_dihedralFourG :
    IsUniformlyComparableOn dihedralFourLayer (fun p ↦ dihedralFourG p.1 p.2.1 p.2.2)
      (fun p ↦ (((1 - p.1) * (p.2.1 - p.2.2)) / ((1 - p.1) * (p.2.1 - p.2.2) + 1)) *
        (p.2.1 / (p.2.1 + 1))) := by
  have hunion : dihedralFourLayer =
      (dihedralFourSmallRegion ∪ dihedralFourMidRegion) ∪ dihedralFourLargeRegion := by
    ext ⟨s, X, Y⟩; simp only [Set.mem_union, mem_dihedralFourLayer_iff,
      mem_dihedralFourSmallRegion_iff, mem_dihedralFourMidRegion_iff,
      mem_dihedralFourLargeRegion_iff, max_lt_iff]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, by rintro ((⟨h1, h2, h3, h4, _⟩ |
      ⟨h1, h2, h3, ⟨_, h4⟩, _⟩) | ⟨h1, h2, h3, h4⟩) <;>
      exact ⟨h1, h2, h3, by first | exact h4 | linarith [one_div_pos.mpr (sub_pos.mpr h2)]⟩⟩
    rcases le_or_gt X 1 with hX1 | h1X; · exact Or.inl (Or.inl ⟨h1, h2, h3, h4, hX1⟩)
    exact (le_or_gt X (Y + 1 / (1 - s))).elim
      (fun h ↦ Or.inl (Or.inr ⟨h1, h2, h3, ⟨h1X, h4⟩, h⟩)) fun h ↦ Or.inr ⟨h1, h2, h3, h⟩
  let f1 : ℝ × ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) * (p.2.1 - p.2.2)
  let f2 : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.1
  have hS := fun {p} (hp : p ∈ dihedralFourSmallRegion) ↦ mem_dihedralFourSmallRegion_iff.mp hp
  have hM := fun {p} (hp : p ∈ dihedralFourMidRegion) ↦ mem_dihedralFourMidRegion_iff.mp hp
  have hL := fun {p} (hp : p ∈ dihedralFourLargeRegion) ↦ mem_dihedralFourLargeRegion_iff.mp hp
  rw [hunion, IsUniformlyComparableOn.union_iff, IsUniformlyComparableOn.union_iff]
  refine ⟨⟨isUniformlyComparableOn_dihedralFourG_claim1.trans ((div_add_one_le_one f1
    (fun _ hp ↦ mul_pos (sub_pos.mpr (hS hp).2.1) (sub_pos.mpr (hS hp).2.2.2.1))
    fun _ hp ↦ by have := hS hp; nlinarith).mul (div_add_one_le_one f2
      (fun _ hp ↦ (hS hp).2.2.1.trans (hS hp).2.2.2.1) fun _ hp ↦ (hS hp).2.2.2.2)).symm,
    isUniformlyComparableOn_dihedralFourG_claim2.trans (mul_one_ucomp (div_add_one_le_one f1
      (fun _ hp ↦ mul_pos (sub_pos.mpr (hM hp).2.1) (sub_pos.mpr (max_lt_iff.mp (hM hp).2.2.2.1).2))
      fun _ hp ↦ by
        have := hM hp; dsimp only [f1]
        rw [mul_comm, ← le_div_iff₀ (sub_pos.mpr this.2.1)]; linarith)
      (div_add_one_ge_one f2 fun _ hp ↦ (max_lt_iff.mp (hM hp).2.2.2.1).1.le)).symm⟩,
    isUniformlyComparableOn_dihedralFourG_claim3.trans (mul_one_ucomp (div_add_one_ge_one f1
      fun _ hp ↦ by
        have := hL hp; dsimp only [f1]
        rw [mul_comm, ← div_le_iff₀ (sub_pos.mpr this.2.1)]; linarith)
      (div_add_one_ge_one f2 fun _ hp ↦ by
        have := hL hp; linarith [one_le_one_div (sub_pos.mpr this.2.1) (by linarith)])).symm⟩

/-- Reduced $I_2(4)$ variables `(s, X, Y) = (y₁/y₀, x₀ y₀/(2t), x₁ y₀/(2t))` (`main.tex:579`). -/
noncomputable def dihedralFourVars (t : ℝ) (x y : E₂) : ℝ × ℝ × ℝ :=
  (y 1 / y 0, x 0 * y 0 / (2 * t), x 1 * y 0 / (2 * t))
theorem dihedralFourVars_def (t : ℝ) (x y : E₂) : dihedralFourVars t x y =
    (y 1 / y 0, x 0 * y 0 / (2 * t), x 1 * y 0 / (2 * t)) := by rfl

theorem dihedralFourVars_mem_dihedralFourLayer {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    dihedralFourVars t x y ∈ dihedralFourLayer := by
  rw [mem_dihedralChamber_four_iff] at hx hy; have hy0 := hy.1.trans hy.2
  rw [dihedralFourVars_def, mem_dihedralFourLayer_iff]
  exact ⟨div_pos hy.1 hy0, (div_lt_one hy0).mpr hy.2, div_pos (mul_pos hx.1 hy0) (by positivity),
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hx.2 hy0) (by positivity)⟩

/-- Exact link connecting `weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet _)` for $t > 0$
to `dihedralFourG` (`main.tex:564–585`). -/
theorem weylEtaHeatKernel_dihedralFour_det_eq_mul_G {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) t x y =
      4 * TauCeti.heatKernel t (x - y) * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) *
        Real.sinh (x 0 * y 0 / (2 * t)) * Real.sinh (x 1 * y 1 / (2 * t)) *
        dihedralFourG (y 1 / y 0) (x 0 * y 0 / (2 * t)) (x 1 * y 0 / (2 * t)) := by
  rw [mem_dihedralChamber_four_iff] at hx hy; have hy0 := hy.1.trans hy.2
  have hy0' : y 0 ≠ 0 := hy0.ne'; have ht2 := mul_pos two_pos ht
  have h1 := (Real.sinh_pos_iff.mpr (div_pos (mul_pos (hx.1.trans hx.2) hy0) ht2)).ne'
  have h2 := (Real.sinh_pos_iff.mpr (div_pos (mul_pos hx.1 hy.1) ht2)).ne'
  rw [weylEtaHeatKernel_dihedralFour_det_eq ht, dihedralFourPsiDet_def, dihedralFourG_def,
    show (y 1 / y 0) * (x 0 * y 0 / (2 * t)) = x 0 * y 1 / (2 * t) by field_simp,
    show (y 1 / y 0) * (x 1 * y 0 / (2 * t)) = x 1 * y 1 / (2 * t) by field_simp]; field_simp

private lemma one_sub_exp_two_mul (a : ℝ) :
    1 - Real.exp (-(2 * a)) = 2 * (Real.exp (-a) * Real.sinh a) := by
  rw [Real.sinh_eq, mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, show -a + -a = -(2 * a) by ring]; ring

private lemma exp_inner_mul_dihedralFourPsiDet_half {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    Real.exp (-⟪x, y⟫_ℝ) * dihedralFourPsiDet (1 / 2) x y = (1 / 4) *
      ((1 - Real.exp (-(2 * (x 0 * y 0)))) * (1 - Real.exp (-(2 * (x 1 * y 1))))) *
      (1 - Real.sinh (x 0 * y 1) * Real.sinh (x 1 * y 0) /
        (Real.sinh (x 0 * y 0) * Real.sinh (x 1 * y 1))) := by
  rw [mem_dihedralChamber_four_iff] at hx hy
  have h1 := (Real.sinh_pos_iff.mpr (mul_pos (hx.1.trans hx.2) (hy.1.trans hy.2))).ne'
  have h2 := (Real.sinh_pos_iff.mpr (mul_pos hx.1 hy.1)).ne'
  have hinner : -⟪x, y⟫_ℝ = -(x 0 * y 0) + -(x 1 * y 1) := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]; ring
  rw [hinner, Real.exp_add, dihedralFourPsiDet_def, one_sub_exp_two_mul, one_sub_exp_two_mul]
  simp only [show 2 * ((1 : ℝ) / 2) = 1 by norm_num, div_one]; field_simp; ring

/-- Specialization of `weylEtaHeatKernel_dihedralFour_det_eq_mul_G` at $t = 1 / 2$
(`main.tex:567`). -/
theorem weylEtaHeatKernel_dihedralFour_det_half_eq_mul_G {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) (1 / 2) x y =
      TauCeti.heatKernel (1 / 2) (x - y) *
        (1 - Real.exp (-(2 * x 0 * y 0))) * (1 - Real.exp (-(2 * x 1 * y 1))) *
        dihedralFourG (y 1 / y 0) (x 0 * y 0) (x 1 * y 0) := by
  have hinner : -⟪x, y⟫_ℝ = -(x 0 * y 0) + -(x 1 * y 1) := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]; ring
  rw [weylEtaHeatKernel_dihedralFour_det_eq_mul_G (by norm_num) hx hy]
  simp only [show 2 * ((1 : ℝ) / 2) = 1 by norm_num, div_one,
    show 2 * x 0 * y 0 = 2 * (x 0 * y 0) by ring, show 2 * x 1 * y 1 = 2 * (x 1 * y 1) by ring,
    one_sub_exp_two_mul, hinner, Real.exp_add]; ring

/-- Positivity of $\Psi_{t, \det}$ and $p_t^{\det, C_+^{(4)}}$ on $C_+^{(4)}$ (`main.tex:632`). -/
theorem dihedralFourPsiDet_pos {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) : 0 < dihedralFourPsiDet t x y := by
  have hm := dihedralFourVars_mem_dihedralFourLayer ht hx hy
  rw [dihedralFourVars_def, mem_dihedralFourLayer_iff] at hm; dsimp only at hm
  have hG := dihedralFourG_pos hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rw [mem_dihedralChamber_four_iff] at hx hy; have hy0 := hy.1.trans hy.2
  have ht2 := mul_pos two_pos ht
  have hden := mul_pos (Real.sinh_pos_iff.mpr (div_pos (mul_pos (hx.1.trans hx.2) hy0) ht2))
    (Real.sinh_pos_iff.mpr (div_pos (mul_pos hx.1 hy.1) ht2))
  rw [dihedralFourG_def, sub_pos,
    show (y 1 / y 0) * (x 0 * y 0 / (2 * t)) = x 0 * y 1 / (2 * t) by field_simp [hy0.ne'],
    show (y 1 / y 0) * (x 1 * y 0 / (2 * t)) = x 1 * y 1 / (2 * t) by field_simp [hy0.ne'],
    div_lt_one hden] at hG; rw [dihedralFourPsiDet_def]; linarith

theorem weylEtaHeatKernel_dihedralFour_det_pos {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    0 < weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) t x y := by
  rw [weylEtaHeatKernel_dihedralFour_det_eq ht]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (TauCeti.heatKernel_pos ht (x - y)))
    (Real.exp_pos _)) (dihedralFourPsiDet_pos ht hx hy)

/-- Uniform equivalence `\eqref{ort}` (`main.tex:574–576`) on $C_+^{(4)} \times C_+^{(4)}$. -/
theorem isUniformlyComparableOn_dihedralFour_ort :
    IsUniformlyComparableOn {q : E₂ × E₂ | q.1 ∈ dihedralChamber 4 ∧ q.2 ∈ dihedralChamber 4}
      (fun q ↦ 1 - (Real.sinh (q.1 0 * q.2 1) * Real.sinh (q.1 1 * q.2 0)) /
        (Real.sinh (q.1 0 * q.2 0) * Real.sinh (q.1 1 * q.2 1)))
      (fun q ↦ (((q.1 0 - q.1 1) * (q.2 0 - q.2 1)) /
          ((q.1 0 - q.1 1) * (q.2 0 - q.2 1) + 1)) * ((q.1 0 * q.2 0) / (q.1 0 * q.2 0 + 1))) := by
  refine (IsUniformlyComparableOn.congr (fun q hq ↦ by
    have hy0 := let ⟨h1, h2⟩ := mem_dihedralChamber_four_iff.mp hq.2; (h1.trans h2).ne'
    simp only [dihedralFourVars_def, dihedralFourG_def, show 2 * ((1 : ℝ) / 2) = 1 by norm_num,
      div_one, show (q.2 1 / q.2 0) * (q.1 0 * q.2 0) = q.1 0 * q.2 1 by field_simp,
      show (q.2 1 / q.2 0) * (q.1 1 * q.2 0) = q.1 1 * q.2 1 by field_simp]) fun q hq ↦ by
    have hy0 := let ⟨h1, h2⟩ := mem_dihedralChamber_four_iff.mp hq.2; (h1.trans h2).ne'
    simp only [dihedralFourVars_def, show 2 * ((1 : ℝ) / 2) = 1 by norm_num, div_one]
    rw [show (1 - q.2 1 / q.2 0) * (q.1 0 * q.2 0 - q.1 1 * q.2 0) =
      (q.1 0 - q.1 1) * (q.2 0 - q.2 1) by field_simp]).mp
    (isUniformlyComparableOn_dihedralFourG.comp_mapsTo
      (f := fun q : E₂ × E₂ ↦ dihedralFourVars (1 / 2) q.1 q.2)
      fun q hq ↦ dihedralFourVars_mem_dihedralFourLayer (by norm_num) hq.1 hq.2)

private theorem isUniformlyComparableOn_dihedralFourPsiDet_half :
    IsUniformlyComparableOn {q : E₂ × E₂ | q.1 ∈ dihedralChamber 4 ∧ q.2 ∈ dihedralChamber 4}
      (fun q ↦ Real.exp (-⟪q.1, q.2⟫_ℝ) * dihedralFourPsiDet (1 / 2) q.1 q.2)
      (fun q ↦ (q.1 0 * q.2 0 / (q.1 0 * q.2 0 + 1)) * (q.1 1 * q.2 1 / (q.1 1 * q.2 1 + 1)) *
        (((q.1 0 - q.1 1) * (q.2 0 - q.2 1)) / ((q.1 0 - q.1 1) * (q.2 0 - q.2 1) + 1)) *
        (((q.1 0 + q.1 1) * (q.2 0 + q.2 1)) / ((q.1 0 + q.1 1) * (q.2 0 + q.2 1) + 1))) := by
  let S := {q : E₂ × E₂ | q.1 ∈ dihedralChamber 4 ∧ q.2 ∈ dihedralChamber 4}
  have hm := fun {z : E₂} (hz : z ∈ dihedralChamber 4) ↦ mem_dihedralChamber_four_iff.mp hz
  have h1e : IsUniformlyComparableOn (Set.Ioi (0 : ℝ)) (fun u ↦ 1 - Real.exp (-(2 * u)))
      (fun u ↦ u / (u + 1)) :=
    (isUniformlyComparableOn_one_sub_exp_neg.comp_mapsTo (f := fun u : ℝ ↦ 2 * u) (T := Set.Ioi 0)
      fun _ hu ↦ mul_pos two_pos hu).trans ⟨2, by norm_num, fun u (hu : 0 < u) ↦
        ⟨div_pos hu (by linarith),
          by rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith,
          by rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith⟩⟩
  have ha := h1e.comp_mapsTo (f := fun q : E₂ × E₂ ↦ q.1 0 * q.2 0) (T := S) fun _ hq ↦
    mul_pos ((hm hq.1).1.trans (hm hq.1).2) ((hm hq.2).1.trans (hm hq.2).2)
  have hb := h1e.comp_mapsTo (f := fun q : E₂ × E₂ ↦ q.1 1 * q.2 1) (T := S) fun _ hq ↦
    mul_pos (hm hq.1).1 (hm hq.2).1
  refine (IsUniformlyComparableOn.congr (fun q hq ↦ by
    rw [exp_inner_mul_dihedralFourPsiDet_half hq.1 hq.2]) (fun _ _ ↦ by ring)).mp
    ((((ha.mul hb).const_mul_left (c := 1 / 4) (by norm_num)).mul
      isUniformlyComparableOn_dihedralFour_ort).trans ((IsUniformlyComparableOn.congr
        (fun _ _ ↦ by ring) (fun _ _ ↦ rfl)).mp
          ((IsUniformlyComparableOn.refl
            (hb.mul isUniformlyComparableOn_dihedralFour_ort).pos_right).mul
            isUniformlyComparableOn_sum_mul_div_add_one.symm)))

/-- **Theorem 1.3** (`\label{thm:2}`, `\eqref{sgn}`, `main.tex:172–178`): genuinely sharp global
estimate for $p_t^{\det, C_+^{(4)}}(x, y)$ uniformly in $x, y \in C_+^{(4)}$ and $t > 0$. -/
theorem isUniformlyComparableOn_weylEtaHeatKernel_dihedralFour_det :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4))
        p.2.2 p.1 p.2.1)
      (fun p ↦ (p.1 0 * p.2.1 0 / (p.1 0 * p.2.1 0 + p.2.2)) *
        (p.1 1 * p.2.1 1 / (p.1 1 * p.2.1 1 + p.2.2)) *
        (((p.1 0 - p.1 1) * (p.2.1 0 - p.2.1 1)) /
          ((p.1 0 - p.1 1) * (p.2.1 0 - p.2.1 1) + p.2.2)) *
        (((p.1 0 + p.1 1) * (p.2.1 0 + p.2.1 1)) /
          ((p.1 0 + p.1 1) * (p.2.1 0 + p.2.1 1) + p.2.2)) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) := by
  let S := {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
  let sc : E₂ × E₂ × ℝ → E₂ × E₂ :=
    fun p ↦ ((Real.sqrt (2 * p.2.2))⁻¹ • p.1, (Real.sqrt (2 * p.2.2))⁻¹ • p.2.1)
  have hsm : ∀ (c : ℝ) (z : E₂) (i : Fin 2), (c • z) i = c * z i := fun _ _ _ ↦ rfl
  have hm := fun {z : E₂} (hz : z ∈ dihedralChamber 4) ↦ mem_dihedralChamber_four_iff.mp hz
  have hsq : ∀ {t a b : ℝ}, 0 < t → (Real.sqrt (2 * t))⁻¹ * a *
      ((Real.sqrt (2 * t))⁻¹ * b) = a * b / (2 * t) := fun {t a b} ht ↦ by
    rw [mul_mul_mul_comm, ← mul_inv, ← sq, Real.sq_sqrt (mul_pos two_pos ht).le, div_eq_inv_mul]
  have hsc_mem : ∀ p ∈ S, (sc p).1 ∈ dihedralChamber 4 ∧ (sc p).2 ∈ dihedralChamber 4 := fun p hp ↦
    let hs := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos hp.2.2))
    ⟨mem_dihedralChamber_four_iff.mpr
        ⟨mul_pos hs (hm hp.1).1, mul_lt_mul_of_pos_left (hm hp.1).2 hs⟩,
      mem_dihedralChamber_four_iff.mpr
        ⟨mul_pos hs (hm hp.2.1).1, mul_lt_mul_of_pos_left (hm hp.2.1).2 hs⟩⟩
  have hfac (g : E₂ → ℝ) (hg : ∀ {z}, z ∈ dihedralChamber 4 → 0 < g z)
      (hgh : ∀ c z, g (c • z) = c * g z) : IsUniformlyComparableOn S
      (fun p ↦ (g (sc p).1 * g (sc p).2) / (g (sc p).1 * g (sc p).2 + 1))
      (fun p ↦ (g p.1 * g p.2.1) / (g p.1 * g p.2.1 + p.2.2)) := by
    refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).mp
      ((isUniformlyComparableOn_div_add_const_mul (c := 2) two_pos).comp_mapsTo
        (f := fun p : E₂ × E₂ × ℝ ↦ (g p.1 * g p.2.1, p.2.2)) (T := S)
        fun p hp ↦ ⟨mul_pos (hg hp.1) (hg hp.2.1), hp.2.2⟩)
    have ht0 := hp.2.2.ne'; dsimp only [sc]; rw [hgh, hgh, hsq hp.2.2]; field_simp
  have hf1 := hfac (fun z ↦ z 0) (fun hz ↦ (hm hz).1.trans (hm hz).2) fun _ _ ↦ rfl
  have hf2 := hfac (fun z ↦ z 1) (fun hz ↦ (hm hz).1) fun _ _ ↦ rfl
  have hf3 := hfac (fun z ↦ z 0 - z 1) (fun hz ↦ sub_pos.mpr (hm hz).2)
    fun _ _ ↦ by simp only [hsm]; ring
  have hf4 := hfac (fun z ↦ z 0 + z 1) (fun hz ↦ add_pos ((hm hz).1.trans (hm hz).2) (hm hz).1)
    fun _ _ ↦ by simp only [hsm]; ring
  refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).mp
    ((((isUniformlyComparableOn_dihedralFourPsiDet_half.comp_mapsTo hsc_mem).trans
      (((hf1.mul hf2).mul hf3).mul hf4)).mul (IsUniformlyComparableOn.refl (S := S)
        fun p hp ↦ TauCeti.heatKernel_pos hp.2.2 (p.1 - p.2.1))).const_mul_left (c := 4)
      (by norm_num))
  rw [weylEtaHeatKernel_dihedralFour_det_eq hp.2.2, show -⟪(sc p).1, (sc p).2⟫_ℝ =
      -⟪p.1, p.2.1⟫_ℝ / (2 * p.2.2) by
    dsimp only [sc]; rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
      ← sq, Real.sq_sqrt (mul_pos two_pos hp.2.2).le]; ring]
  simp only [dihedralFourPsiDet_def, sc, hsm,
    show 2 * ((1 : ℝ) / 2) = 1 by norm_num, div_one, hsq hp.2.2]; ring

/-- Boundary vanishing (`main.tex:182–184`, `641–642`) for `t > 0`: when $x$ or $y$ lies on
$\partial C_+^{(4)}$, both $p_t^{\det, C_+^{(4)}}(x, y)$ and the `\eqref{sgn}` profile vanish. -/
theorem weylEtaHeatKernel_dihedralFour_det_eq_zero_boundary {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ closure (dihedralChamber 4)) (hy : y ∈ closure (dihedralChamber 4))
    (hbd : x ∉ dihedralChamber 4 ∨ y ∉ dihedralChamber 4) :
    weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) t x y = 0 ∧
      (x 0 * y 0 / (x 0 * y 0 + t)) * (x 1 * y 1 / (x 1 * y 1 + t)) *
        (((x 0 - x 1) * (y 0 - y 1)) / ((x 0 - x 1) * (y 0 - y 1) + t)) *
        (((x 0 + x 1) * (y 0 + y 1)) / ((x 0 + x 1) * (y 0 + y 1) + t)) *
        TauCeti.heatKernel t (x - y) = 0 := by
  have hvan : ∀ {z : E₂}, z ∈ closure (dihedralChamber 4) → z ∉ dihedralChamber 4 →
      z 1 = 0 ∨ z 0 = z 1 := fun hz hnz ↦ by
    rw [mem_closure_dihedralChamber_four_iff] at hz; rw [mem_dihedralChamber_four_iff] at hnz
    by_contra! h; exact hnz ⟨lt_of_le_of_ne hz.1 h.1.symm, lt_of_le_of_ne hz.2 h.2.symm⟩
  have hker_x : ∀ {a b : E₂}, a ∈ closure (dihedralChamber 4) → a ∉ dihedralChamber 4 →
      weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) t a b = 0 := by
    intro a b ha hna
    rw [weylEtaHeatKernel_dihedralFour_det_eq ht a b]
    have hpsi : dihedralFourPsiDet t a b = 0 := (hvan ha hna).elim
      (fun h1 ↦ by simp [dihedralFourPsiDet_def, h1])
      (fun h2 ↦ by simp only [dihedralFourPsiDet_def, h2]; ring)
    rw [hpsi, mul_zero]
  rcases hbd with hnx | hny
  · exact ⟨hker_x hx hnx, (hvan hx hnx).elim (fun h ↦ by simp [h]) fun h ↦ by simp [h]⟩
  · exact ⟨(weylEtaHeatKernel_symm _ t x y).trans (hker_x hy hny),
      (hvan hy hny).elim (fun h ↦ by simp [h]) fun h ↦ by simp [h]⟩

/-- Non-vacuity witness for Theorem 1.3 and boundary vanishing on $I_2(4)$. -/
theorem dihedralFour_dirichlet_witness :
    let x : E₂ := WithLp.toLp 2 ![2, 1]; let y : E₂ := WithLp.toLp 2 ![3, 1]
    let b : E₂ := WithLp.toLp 2 ![2, 0]
    x ∈ dihedralChamber 4 ∧ y ∈ dihedralChamber 4 ∧
      0 < weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) 1 x y ∧
      b ∈ closure (dihedralChamber 4) ∧ b ∉ dihedralChamber 4 ∧
      weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) 1 b y = 0 := by
  intro x y b
  have hx := mem_dihedralChamber_four_iff.mpr (by norm_num [x] : 0 < x 1 ∧ x 1 < x 0)
  have hy := mem_dihedralChamber_four_iff.mpr (by norm_num [y] : 0 < y 1 ∧ y 1 < y 0)
  have hb := mem_closure_dihedralChamber_four_iff.mpr (by norm_num [b] : 0 ≤ b 1 ∧ b 1 ≤ b 0)
  have hnb : b ∉ dihedralChamber 4 := fun h ↦ by norm_num [b, mem_dihedralChamber_four_iff] at h
  exact ⟨hx, hy, weylEtaHeatKernel_dihedralFour_det_pos one_pos hx hy, hb, hnb,
    (weylEtaHeatKernel_dihedralFour_det_eq_zero_boundary one_pos hb (subset_closure hy)
      (Or.inl hnb)).1⟩

private lemma isUniformlyComparableOn_heatKernel_Ici {t₀ : ℝ} (ht₀ : 0 < t₀) (w : E₂) :
    IsUniformlyComparableOn (Set.Ici t₀) (fun t ↦ TauCeti.heatKernel t w) (fun t ↦ t⁻¹) := by
  refine isUniformlyComparableOn_iff_exists_pos.mpr
    ⟨(4 * Real.pi)⁻¹ * Real.exp (-‖w‖ ^ 2 / (4 * t₀)), (4 * Real.pi)⁻¹,
      by positivity, by positivity, fun t (ht : t₀ ≤ t) ↦ ?_⟩
  have ht' := ht₀.trans_le ht
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show (-(2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, mul_inv (4 * Real.pi) t]
  refine ⟨inv_pos.mpr ht', ?_, mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)))⟩
  rw [mul_right_comm ((4 * Real.pi)⁻¹) t⁻¹]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by positivity)) (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

private lemma isUniformlyComparableOn_div_add_Ici {A t₀ : ℝ} (hA : 0 < A) (ht₀ : 0 < t₀) :
    IsUniformlyComparableOn (Set.Ici t₀) (fun t ↦ A / (A + t)) (fun t ↦ t⁻¹) := by
  refine isUniformlyComparableOn_iff_exists_pos.mpr
    ⟨A / (A / t₀ + 1), A, div_pos hA (by positivity), hA, fun t (ht : t₀ ≤ t) ↦ ?_⟩
  have ht' := ht₀.trans_le ht
  have hle := (div_le_iff₀ ht').mp (div_le_div_of_nonneg_left hA.le ht₀ ht)
  exact ⟨inv_pos.mpr ht',
    by rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith,
    by rw [← div_eq_mul_inv]; gcongr; linarith⟩

private lemma longTime_pair_Ici {A B t₀ : ℝ} (hA : 0 < A) (hB : 0 < B) (ht₀ : 0 < t₀) (w : E₂) :
    IsUniformlyComparableOn (Set.Ici t₀)
      (fun t ↦ (A / (A + t)) * (B / (B + t)) * TauCeti.heatKernel t w) (fun t ↦ t ^ (-3 : ℤ)) := by
  refine (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun t ht ↦ ?_).mp
    (((isUniformlyComparableOn_div_add_Ici hA ht₀).mul
      (isUniformlyComparableOn_div_add_Ici hB ht₀)).mul
      (isUniformlyComparableOn_heatKernel_Ici ht₀ w))
  have ht0 := (ht₀.trans_le (Set.mem_Ici.mp ht)).ne'
  rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]; field_simp

/-- **Remark 4.4** (`\label{long2}`, `main.tex:857–862`): long-time decay rates for fixed
$x, y \in C_+^{(4)}$ uniformly on $[t_0, \infty)$ ($t_0 > 0$):
$p_t^{\mathrm{triv}} \simeq t^{-1}$, $p_t^{\eta_{\mathcal{N}_1}} \simeq t^{-3}$,
$p_t^{\eta_{\mathcal{N}_2}} \simeq t^{-3}$, and $p_t^{\det} \simeq t^{-5}$. -/
theorem dihedralFour_longTime_decay_triv {t₀ : ℝ} (ht₀ : 0 < t₀) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    IsUniformlyComparableOn (Set.Ici t₀)
      (fun t ↦ weylEtaHeatKernel (dihedralRootSystem 4) (weylSignTriv (dihedralRootSystem 4)) t x y)
      (fun t ↦ t⁻¹) :=
  ((isUniformlyComparableOn_weylEtaHeatKernel_triv
    (isFiniteEuclideanRootSystem_dihedralRootSystem (by decide : 1 ≤ 4))
    (dihedralAxisVec_notMem_weylWallUnion (by decide : 1 ≤ 4))).comp_mapsTo
      (f := fun t : ℝ ↦ (x, y, t)) (T := Set.Ici t₀) fun _ ht ↦
        ⟨dihedralChamber_def 4 ▸ hx, dihedralChamber_def 4 ▸ hy, ht₀.trans_le ht⟩).trans
    (isUniformlyComparableOn_heatKernel_Ici ht₀ (x - y))

theorem dihedralFour_longTime_decay_N1 {t₀ : ℝ} (ht₀ : 0 < t₀) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    IsUniformlyComparableOn (Set.Ici t₀)
      (fun t ↦ weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 t x y)
      (fun t ↦ t ^ (-3 : ℤ)) := by
  have hN1 := isUniformlyComparableOn_weylEtaHeatKernel_dihedralFourSignN1.comp_mapsTo
    (f := fun t : ℝ ↦ (x, y, t)) (T := Set.Ici t₀) fun _ ht ↦ ⟨hx, hy, ht₀.trans_le ht⟩
  rw [mem_dihedralChamber_four_iff] at hx hy
  exact hN1.trans (longTime_pair_Ici (mul_pos (hx.1.trans hx.2) (hy.1.trans hy.2))
    (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)) ht₀ (x - y))

theorem dihedralFour_longTime_decay_N2 {t₀ : ℝ} (ht₀ : 0 < t₀) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    IsUniformlyComparableOn (Set.Ici t₀)
      (fun t ↦ weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN2 t x y)
      (fun t ↦ t ^ (-3 : ℤ)) := by
  have hN2 := isUniformlyComparableOn_weylEtaHeatKernel_dihedralFourSignN2.comp_mapsTo
    (f := fun t : ℝ ↦ (x, y, t)) (T := Set.Ici t₀) fun _ ht ↦ ⟨hx, hy, ht₀.trans_le ht⟩
  rw [mem_dihedralChamber_four_iff] at hx hy
  exact hN2.trans (longTime_pair_Ici (mul_pos (hx.1.trans hx.2) (hy.1.trans hy.2))
    (mul_pos hx.1 hy.1) ht₀ (x - y))

theorem dihedralFour_longTime_decay_det {t₀ : ℝ} (ht₀ : 0 < t₀) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    IsUniformlyComparableOn (Set.Ici t₀)
      (fun t ↦ weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) t x y)
      (fun t ↦ t ^ (-5 : ℤ)) := by
  have hdet := isUniformlyComparableOn_weylEtaHeatKernel_dihedralFour_det.comp_mapsTo
    (f := fun t : ℝ ↦ (x, y, t)) (T := Set.Ici t₀) fun _ ht ↦ ⟨hx, hy, ht₀.trans_le ht⟩
  rw [mem_dihedralChamber_four_iff] at hx hy
  refine hdet.trans ((IsUniformlyComparableOn.congr (fun _ _ ↦ by dsimp; ring) fun t ht ↦ ?_).mp
    (((isUniformlyComparableOn_div_add_Ici (mul_pos (hx.1.trans hx.2) (hy.1.trans hy.2)) ht₀).mul
      (isUniformlyComparableOn_div_add_Ici (mul_pos hx.1 hy.1) ht₀)).mul
      (longTime_pair_Ici (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2))
        (mul_pos (add_pos (hx.1.trans hx.2) hx.1) (add_pos (hy.1.trans hy.2) hy.1)) ht₀ (x - y))))
  have ht0 := (ht₀.trans_le (Set.mem_Ici.mp ht)).ne'
  rw [show t ^ (-5 : ℤ) = t⁻¹ * t⁻¹ * t ^ (-3 : ℤ) by
    rw [← zpow_neg_one, ← zpow_add₀ ht0, ← zpow_add₀ ht0]; norm_num]

end GlobalEstimateAndMainTheorem
end Papers.arxiv_2401_03957
