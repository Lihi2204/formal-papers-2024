module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlene Kalle, Fanni M. Sélley, Jörg M.
   Thuswaldner, "A finiteness condition for complex continued fraction algorithms",
   arXiv:2406.18689v2, https://arxiv.org/abs/2406.18689, DOI: https://doi.org/10.1090/proc/17380.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18689.BoundaryRecurrence

/-!
# Radius Bounds along Boundary Orbit Chains

Formalization of Lemma 4.4 and the single-step circle radius and coefficient
growth bounds from Section 4 of C. Kalle, F. M. Sélley, and
J. M. Thuswaldner, *A finiteness condition for complex continued fraction algorithms*
(`arXiv:2406.18689v2`):

1. **Minimal distance $\rho_{\min}(\boldsymbol{\alpha})$**:
   `rhoMin`, `rhoMin_nonneg`, `norm_le_one_sub_two_mul_rhoMin`,
   `rhoMin_pos_of_mem_strictAdmissibleSet`.
2. **Lemma 4.4**:
   `rhoMin_lt_orbitRadius_le`, showing that every Euclidean circle $G_n$ ($A_{n-1} \neq 0$)
   appearing in a valid orbit chain $(G_0, \dots, G_N)$ satisfies
   $\rho_{\min}(\boldsymbol{\alpha}) < \rho_n \le |B_0| / 2$.
3. **Transition inequalities for circle coefficients**:
   `abs_orbitCoeffA_lt_of_disjoint_sphere`, `abs_orbitCoeffA_le_six_mul_add`, and
   `abs_orbitCoeffA_le_add_of_inter_sphere`, controlling $|A_n|$ relative to $|A_{n-1}|$ both
   away from and near the unit circle $C_1(0)$.

## Main declarations

- `Papers.arxiv_2406_18689.rhoMin`,
  `Papers.arxiv_2406_18689.rhoMin_pos_of_mem_strictAdmissibleSet`,
  `Papers.arxiv_2406_18689.rhoMin_lt_orbitRadius_le`.
- `Papers.arxiv_2406_18689.abs_orbitCoeffA_lt_of_disjoint_sphere`,
  `Papers.arxiv_2406_18689.abs_orbitCoeffA_le_six_mul_add`,
  `Papers.arxiv_2406_18689.abs_orbitCoeffA_le_add_of_inter_sphere`.

## Source correspondence

- `alphahurwitz_markov_arxiv_20241210.tex` (`arXiv:2406.18689v2`), Section 4:
  - Lemma 4.4: `rhoMin`, `rhoMin_lt_orbitRadius_le`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Lemma 3.1 and Section 4).
-/

public section

namespace Papers.arxiv_2406_18689

open AlphaHurwitzContFract Complex MeasureTheory Set

/-! ### Minimal distance $\rho_{\min}(\boldsymbol{\alpha})$ and Lemma 4.4 -/

/-- Half the minimum Euclidean distance between $\overline{U_{\boldsymbol{\alpha}}}$ and the
unit circle $C_1(0) = S^1(0)$, matching $\rho_{\min}$ in Lemma 4.4. -/
@[expose] noncomputable def rhoMin (α : ℝ × ℝ) : ℝ :=
  sInf ((fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) ''
    (closure (alphaSquare α) ×ˢ Metric.sphere (0 : ℂ) 1)) / 2

theorem rhoMin_nonneg (α : ℝ × ℝ) : 0 ≤ rhoMin α := by
  unfold rhoMin
  have hnonneg : 0 ≤ sInf ((fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) ''
      (closure (alphaSquare α) ×ˢ Metric.sphere (0 : ℂ) 1)) := by
    refine Real.sInf_nonneg ?_
    rintro _ ⟨p, _, rfl⟩
    exact norm_nonneg _
  linarith

theorem two_mul_rhoMin_le_norm_sub {α : ℝ × ℝ} {x y : ℂ}
    (hx : x ∈ closure (alphaSquare α)) (hy : y ∈ Metric.sphere (0 : ℂ) 1) :
    2 * rhoMin α ≤ ‖x - y‖ := by
  unfold rhoMin
  have hle : sInf ((fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) ''
      (closure (alphaSquare α) ×ˢ Metric.sphere (0 : ℂ) 1)) ≤ ‖x - y‖ := by
    refine csInf_le ⟨0, ?_⟩ ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    rintro _ ⟨p, _, rfl⟩
    exact norm_nonneg _
  linarith

/-- Every point $x \in \overline{U_{\boldsymbol{\alpha}}}$ for $\boldsymbol{\alpha} \in \mathcal{D}$
satisfies $\|x\| \le 1 - 2\rho_{\min}(\boldsymbol{\alpha})$. -/
theorem norm_le_one_sub_two_mul_rhoMin {α : ℝ × ℝ} (hα : α ∈ admissibleDomain) {x : ℂ}
    (hx : x ∈ closure (alphaSquare α)) :
    ‖x‖ ≤ 1 - 2 * rhoMin α := by
  have hx1 : ‖x‖ ≤ 1 := norm_le_one_of_mem_closure_square_of_mem_admissibleSet hα hx
  by_cases hx0 : x = 0
  · subst hx0
    have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have hle := two_mul_rhoMin_le_norm_sub hx h1
    simp only [zero_sub, norm_neg, norm_one] at hle
    have h0 : ‖(0 : ℂ)‖ = 0 := norm_zero
    linarith
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : ℂ := ((1 / ‖x‖ : ℝ) : ℂ) * x
    have hy : y ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp [y]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [hnx.ne']
    have hdiff : ‖x - y‖ = 1 - ‖x‖ := by
      have hxy : x - y = ((1 - 1 / ‖x‖ : ℝ) : ℂ) * x := by
        dsimp [y]; push_cast; ring
      rw [hxy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hneg : 1 - 1 / ‖x‖ ≤ 0 := by
        rw [sub_nonpos, one_le_div hnx]
        exact hx1
      rw [abs_of_nonpos hneg]
      field_simp [hnx.ne']
      ring
    have hle := two_mul_rhoMin_le_norm_sub hx hy
    linarith

/-- For strictly admissible parameters $\boldsymbol{\alpha} \in \mathcal{D}^\circ$,
$\rho_{\min}(\boldsymbol{\alpha}) > 0$. -/
theorem rhoMin_pos_of_mem_strictAdmissibleSet {α : ℝ × ℝ}
    (hα : α ∈ AlphaHurwitzContFract.strictAdmissibleSet) :
    0 < rhoMin α := by
  obtain ⟨R, hR, hsub⟩ :=
    AlphaHurwitzContFract.exists_closure_square_subset_closedBall_lt_one_of_mem_strictAdmissibleSet
      hα
  have hcomp : IsCompact ((fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) ''
      (closure (alphaSquare α) ×ˢ Metric.sphere (0 : ℂ) 1)) :=
    ((AlphaHurwitzContFract.isCompact_closure_square α).prod (isCompact_sphere (0 : ℂ) 1)).image
      (continuous_fst.sub continuous_snd).norm
  have hne : ((fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) ''
      (closure (alphaSquare α) ×ˢ Metric.sphere (0 : ℂ) 1)).Nonempty := by
    refine ⟨‖(0 : ℂ) - 1‖, ⟨((0 : ℂ), (1 : ℂ)), ⟨subset_closure ?_, by simp⟩, rfl⟩⟩
    exact AlphaHurwitzContFract.zero_mem_square_of_mem_admissibleSet
      (AlphaHurwitzContFract.strictAdmissibleSet_subset_admissibleSet hα)
  obtain ⟨d, hd_mem, _⟩ := hcomp.sInf_mem hne
  have hx : d.1 ∈ closure (alphaSquare α) := hd_mem.1
  have hy : d.2 ∈ Metric.sphere (0 : ℂ) 1 := hd_mem.2
  have hxR : ‖d.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
  have hy1 : ‖d.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  have hdist : 1 - R ≤ ‖d.1 - d.2‖ := by
    have htri := norm_sub_norm_le d.2 d.1
    rw [norm_sub_rev] at htri
    linarith
  unfold rhoMin
  linarith

theorem rhoMin_lt_one_half {α : ℝ × ℝ} (hα : α ∈ admissibleDomain) : rhoMin α < 1 / 2 := by
  let w : ℂ := ⟨α.1 - 1, α.2⟩
  have hw_cl : w ∈ closure (alphaSquare α) := by
    rw [alphaSquare_def, AlphaHurwitzContFract.closure_square, Complex.mem_reProdIm,
      Set.mem_Icc, Set.mem_Icc]
    exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [w, Complex.zero_re] at hre
    linarith [AlphaHurwitzContFract.fst_lt_one_of_mem_admissibleSet hα]
  have h1 := norm_le_one_sub_two_mul_rhoMin hα hw_cl
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  linarith

theorem sphere_inter_sphere_nonempty_of_mem_and_le {m : ℂ} {r : ℝ} (hr : 0 < r)
    {w₀ : ℂ} (hw₀_sph : w₀ ∈ Metric.sphere m r) (hw₀_norm : ‖w₀‖ ≤ 1)
    (hge : 1 ≤ ‖m‖ + r) :
    (Metric.sphere m r ∩ Metric.sphere (0 : ℂ) 1).Nonempty := by
  by_cases hm0 : m = 0
  · subst hm0
    have hr1 : r = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hw₀_sph
      rw [norm_zero, zero_add] at hge
      linarith
    exact ⟨w₀, hw₀_sph, by simpa [Metric.mem_sphere, dist_zero_right, hr1] using hw₀_sph⟩
  · have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm0
    let u : ℂ := ((1 / ‖m‖ : ℝ) : ℂ) * m
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp [hm_pos.ne']
    let γ : ℝ → ℂ := fun t ↦
      m + ((r : ℝ) : ℂ) * Complex.exp (((t * Real.pi : ℝ) : ℂ) * Complex.I) * u
    have hγ_mem : ∀ t : ℝ, γ t ∈ Metric.sphere m r := by
      intro t
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, hu_norm,
        mul_one, mul_one]
    have hγ0 : 1 ≤ ‖γ 0‖ := by
      have heq : γ 0 = ((‖m‖ + r : ℝ) : ℂ) * u := by
        dsimp [γ, u]
        simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
        push_cast
        field_simp [hm_pos.ne']
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
      exact hge
    have hγ1 : ‖γ 1‖ ≤ 1 := by
      have hexp : Complex.exp (((1 * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
        simp [Complex.exp_pi_mul_I]
      have heq : γ 1 = ((‖m‖ - r : ℝ) : ℂ) * u := by
        dsimp [γ, u]
        rw [hexp]
        push_cast
        field_simp [hm_pos.ne']
        ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
      have hr_eq : ‖w₀ - m‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hw₀_sph
      have htri1 : ‖m‖ ≤ ‖w₀‖ + ‖w₀ - m‖ := by
        simpa [sub_sub_self] using norm_sub_le w₀ (w₀ - m)
      have htri2 : ‖w₀ - m‖ ≤ ‖w₀‖ + ‖m‖ := norm_sub_le w₀ m
      rw [abs_le]
      constructor <;> linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖γ t‖) (Set.Icc 0 1) :=
      (continuous_const.add ((continuous_const.mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
            continuous_const))).mul continuous_const)).norm.continuousOn
    obtain ⟨t, _, ht_eq⟩ :=
      intermediate_value_Icc' (zero_le_one (α := ℝ)) hcont ⟨hγ1, hγ0⟩
    exact ⟨γ t, hγ_mem t, by simpa [Metric.mem_sphere, dist_zero_right] using ht_eq⟩

theorem genCircleM_zero_inter_sphere_nonempty {b : ℂ} {c : ℝ} (hb : b ≠ 0)
    {w₀ : ℂ} (hw₀_G : w₀ ∈ genCircleM 0 b c) (hw₀_norm : ‖w₀‖ ≤ 1) :
    (genCircleM 0 b c ∩ Metric.sphere (0 : ℂ) 1).Nonempty := by
  let d : ℂ := (1 / ‖b‖ : ℝ) • (Complex.I * b)
  have hd_norm : ‖d‖ = 1 := by
    dsimp [d]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
      Complex.norm_I, one_mul]
    field_simp [(norm_pos_iff.mpr hb).ne']
  have horth : (star b * d).re = 0 := by
    dsimp [d]
    rw [← mul_assoc, mul_comm (starRingEnd ℂ b), mul_assoc, Complex.re_ofReal_mul]
    have hre : (star b * (Complex.I * b)).re = 0 := by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_mul_re,
        Complex.I_mul_im]
      ring
    rw [show ((starRingEnd ℂ) b * (Complex.I * b)).re = 0 from hre, mul_zero]
  have hline : ∀ t : ℝ, w₀ + t • d ∈ genCircleM 0 b c := by
    intro t
    rw [genCircleM_def, Complex.mem_genCircle_zero_iff, mul_add, Complex.add_re,
      Complex.mem_genCircle_zero_iff.mp (by simpa [genCircleM_def] using hw₀_G),
      Complex.real_smul, ← mul_assoc, mul_comm (star b), mul_assoc, Complex.re_ofReal_mul, horth,
      mul_zero, add_zero]
  have hbig : 1 ≤ ‖w₀ + (2 : ℝ) • d‖ := by
    have htri := norm_sub_norm_le ((2 : ℝ) • d) (-w₀)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      hd_norm, mul_one] at htri
    linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖w₀ + t • d‖) (Set.Icc 0 2) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousOn
  obtain ⟨t, _, ht_eq⟩ :=
    intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2) hcont ⟨by simpa using hw₀_norm, hbig⟩
  exact ⟨w₀ + t • d, hline t, by simpa [Metric.mem_sphere, dist_zero_right] using ht_eq⟩

theorem initialBoundaryCircles_inter_closure_square_nonempty {p q r s : ℕ}
    (hq : q ≠ 0) (hs : s ≠ 0) {G₀ : Set ℂ} (hG₀ : G₀ ∈ initialBoundaryCircles p q r s) :
    (G₀ ∩ closure (alphaSquare ((p : ℝ) / q, (r : ℝ) / s))).Nonempty := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  let α : ℝ × ℝ := ((p : ℝ) / q, (r : ℝ) / s)
  let c₀ : ℂ := ⟨α.1 - 1, α.2 - 1⟩
  let c₁ : ℂ := ⟨α.1, α.2⟩
  have hc₀ : c₀ ∈ closure (alphaSquare α) := by
    rw [alphaSquare_def, AlphaHurwitzContFract.closure_square, Complex.mem_reProdIm,
      Set.mem_Icc, Set.mem_Icc]
    exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  have hc₁ : c₁ ∈ closure (alphaSquare α) := by
    rw [alphaSquare_def, AlphaHurwitzContFract.closure_square, Complex.mem_reProdIm,
      Set.mem_Icc, Set.mem_Icc]
    exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
  rw [initialBoundaryCircles_def] at hG₀
  simp only [Finset.mem_insert, Finset.mem_singleton] at hG₀
  rcases hG₀ with rfl | rfl | rfl | rfl
  · refine ⟨c₀, ?_, hc₀⟩
    rw [genCircleM_def, Complex.mem_genCircle_zero_iff]
    simp [c₀, α]; field_simp [hsR]
  · refine ⟨c₁, ?_, hc₁⟩
    rw [genCircleM_def, Complex.mem_genCircle_zero_iff]
    simp [c₁, α]; field_simp [hsR]
  · refine ⟨c₀, ?_, hc₀⟩
    rw [genCircleM_def, Complex.mem_genCircle_zero_iff]
    simp [c₀, α]; field_simp [hqR]
  · refine ⟨c₁, ?_, hc₁⟩
    rw [genCircleM_def, Complex.mem_genCircle_zero_iff]
    simp [c₁, α]; field_simp [hqR]

/-- Whenever a circle $G_n$ ($A_{n-1} \neq 0$) in an orbit chain meets $U_{\boldsymbol{\alpha}}$
and is disjoint from the unit circle $C_1(0)$, its leading integer coefficient strictly decreases:
$|A_n| < |A_{n-1}|$. -/
theorem abs_orbitCoeffA_lt_of_disjoint_sphere {α : ℝ × ℝ} (hα : α ∈ admissibleDomain)
    {A₀ : ℤ} {B₀ : GaussianInt} (hB₀ : B₀ ≠ 0) {zs : ℕ → GaussianInt} {n : ℕ}
    (hprev : orbitCoeffPrevA A₀ B₀ zs n ≠ 0)
    (hmeet : (orbitSetSeq (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs n ∩ alphaSquare α).Nonempty)
    (hdisj : genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ))
      ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) ∩ Metric.sphere (0 : ℂ) 1 = ∅) :
    |orbitCoeffA A₀ B₀ zs n| < |orbitCoeffPrevA A₀ B₀ zs n| := by
  let a_c : ℝ := 2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ)
  let b_c : ℂ := ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ)
  let c_c : ℝ := 2 * (orbitCoeffA A₀ B₀ zs n : ℝ)
  have ha_ne : a_c ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hprev)
  have hdisc : a_c * c_c < ‖b_c‖ ^ 2 := by
    have hd := orbitCoeff_real_discriminant A₀ B₀ zs n
    have hB0_pos : 0 < ‖(B₀ : ℂ)‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hB₀)) 2
    dsimp [a_c, b_c, c_c]; linarith
  let m : ℂ := b_c / (a_c : ℂ)
  let r : ℝ := Complex.genCircleRadius a_c b_c c_c
  have hr_pos : 0 < r := Complex.genCircleRadius_pos ha_ne hdisc
  have hsph : genCircleM a_c b_c c_c = Metric.sphere m r := genCircleM_eq_sphere ha_ne hdisc
  obtain ⟨w₀, hw₀_orb, hw₀_sq⟩ := hmeet
  have hw₀_sph : w₀ ∈ Metric.sphere m r := by
    rw [← hsph]; exact orbitSetSeq_subset_genCircleM A₀ B₀ zs n hw₀_orb
  have hw₀_norm : ‖w₀‖ ≤ 1 := norm_le_one_of_mem_square_of_mem_admissibleSet hα hw₀_sq
  have hlt1 : ‖m‖ + r < 1 := by
    by_contra hge
    push Not at hge
    obtain ⟨p, hp1, hp2⟩ := sphere_inter_sphere_nonempty_of_mem_and_le hr_pos hw₀_sph hw₀_norm hge
    rw [← hsph] at hp1
    exact Set.eq_empty_iff_forall_notMem.mp hdisj p ⟨hp1, hp2⟩
  have hratio : ‖m‖ ^ 2 - r ^ 2 =
      (orbitCoeffA A₀ B₀ zs n : ℝ) / (orbitCoeffPrevA A₀ B₀ zs n : ℝ) := by
    have hm_sq : ‖m‖ ^ 2 = ‖b_c‖ ^ 2 / a_c ^ 2 := by
      dsimp [m]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    have hr_sq : r ^ 2 = (‖b_c‖ ^ 2 - a_c * c_c) / a_c ^ 2 := by
      dsimp [r]; rw [Complex.genCircleRadius_def, div_pow, Real.sq_sqrt (by linarith), sq_abs]
    rw [hm_sq, hr_sq]
    dsimp [a_c, c_c]
    field_simp [Int.cast_ne_zero.mpr hprev]
    ring
  have habs_lt : |‖m‖ ^ 2 - r ^ 2| < 1 := by
    have hm0 : 0 ≤ ‖m‖ := norm_nonneg m
    rw [abs_lt]
    constructor <;> nlinarith
  rw [hratio, abs_div, div_lt_one (abs_pos.mpr (Int.cast_ne_zero.mpr hprev))] at habs_lt
  exact_mod_cast habs_lt

theorem mem_next_genCircleM_of_mem_ne_zero {A₀ : ℤ} {B₀ : GaussianInt}
    {zs : ℕ → GaussianInt} (m : ℕ) {w : ℂ}
    (hw : w ∈ genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ))
      ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs m : ℝ))) (hw0 : w ≠ 0) :
    w⁻¹ - ((zs m : GaussianInt) : ℂ) ∈
      genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ))
        ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)
        (2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)) := by
  have hB : ((star (orbitCoeffB A₀ B₀ zs m) -
      (2 * orbitCoeffA A₀ B₀ zs m : GaussianInt) * zs m : GaussianInt) : ℂ) =
      star ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ) -
        ((2 * (orbitCoeffA A₀ B₀ zs m : ℝ) : ℝ) : ℂ) * ((zs m : GaussianInt) : ℂ) := by
    rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_star, GaussianInt.toComplex_mul]
    simp [GaussianInt.toComplex_def]
  have hC : Complex.genCircleQuad (2 * (orbitCoeffA A₀ B₀ zs m : ℝ))
      (star ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ))
      (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ)) ((zs m : GaussianInt) : ℂ) =
      2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ) := by
    rw [orbitCoeffA_succ, Complex.genCircleQuad_apply]
    have hre : (star ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)).re *
        ((zs m : GaussianInt) : ℂ).re +
        (star ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)).im *
        ((zs m : GaussianInt) : ℂ).im =
        ((orbitCoeffB A₀ B₀ zs m * zs m).re : ℝ) := by
      rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def, Complex.star_def]
      simp [Zsqrtd.re_mul]
    rw [hre]; push_cast
    rw [← HurwitzContFract.norm_toComplex_sq_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hmem1 : w⁻¹ ∈ genCircleM (2 * (orbitCoeffA A₀ B₀ zs m : ℝ))
      (star ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ))
      (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ)) := by
    have hmem0 : w⁻¹ ∈ (fun u : ℂ ↦ u⁻¹) ''
        (genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ))
          ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)
          (2 * (orbitCoeffA A₀ B₀ zs m : ℝ)) \ {0}) := ⟨w, ⟨hw, hw0⟩, rfl⟩
    rw [image_inv_sdiff_zero_genCircleM] at hmem0
    exact hmem0.1
  have hmem2 : w⁻¹ - ((zs m : GaussianInt) : ℂ) ∈
      (fun u : ℂ ↦ u - ((zs m : GaussianInt) : ℂ)) ''
        genCircleM (2 * (orbitCoeffA A₀ B₀ zs m : ℝ))
          (star ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ))
          (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ)) := ⟨w⁻¹, hmem1, rfl⟩
  rw [image_sub_genCircleM, hC, ← hB, ← orbitCoeffB_succ, ← orbitCoeffPrevA_succ] at hmem2
  exact hmem2

/-- **Lemma**: for every valid orbit chain $(G_0, \dots, G_N)$ over
$\boldsymbol{\alpha} = (p/q, r/s) \in \mathcal{D} \cap \mathbb{Q}^2$ and every
$n \in \{0, \dots, N\}$ such that $G_n$ is a circle ($A_{n-1} \neq 0$), its radius $\rho_n$
satisfies $\rho_{\min}(\boldsymbol{\alpha}) < \rho_n \le |B_0| / 2$. -/
theorem rhoMin_lt_orbitRadius_le {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain)
    {A₀ : ℤ} {B₀ : GaussianInt} (hB₀ : B₀ ≠ 0) {zs : ℕ → GaussianInt} {N : ℕ}
    (hchain : IsValidOrbitChain ((p : ℝ) / q, (r : ℝ) / s) p q r s
      (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs N)
    {n : ℕ} (hn : n ≤ N) (hprev : orbitCoeffPrevA A₀ B₀ zs n ≠ 0) :
    rhoMin ((p : ℝ) / q, (r : ℝ) / s) <
        Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ))
          ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) ∧
      Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ))
          ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) ≤
        ‖(B₀ : ℂ)‖ / 2 := by
  let α : ℝ × ℝ := ((p : ℝ) / q, (r : ℝ) / s)
  have hB0_pos : 0 < ‖(B₀ : ℂ)‖ :=
    norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hB₀)
  have hr_pos : ∀ {k : ℕ}, orbitCoeffPrevA A₀ B₀ zs k ≠ 0 →
      0 < Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ))
        ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs k : ℝ)) := by
    intro k hk
    refine Complex.genCircleRadius_pos (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk)) ?_
    have hd := orbitCoeff_real_discriminant A₀ B₀ zs k
    have hB0_sq : 0 < ‖(B₀ : ℂ)‖ ^ 2 := pow_pos hB0_pos 2
    linarith
  have hub : Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ))
      ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) ≤
      ‖(B₀ : ℂ)‖ / 2 := by
    have hsq := orbitRadius_sq_eq (A₀ := A₀) (B₀ := B₀) (zs := zs) hprev
    have h1 : (1 : ℝ) ≤ (orbitCoeffPrevA A₀ B₀ zs n : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |orbitCoeffPrevA A₀ B₀ zs n| := Int.one_le_abs hprev
      have habsR : (1 : ℝ) ≤ |(orbitCoeffPrevA A₀ B₀ zs n : ℝ)| := by exact_mod_cast habs
      nlinarith [sq_abs (orbitCoeffPrevA A₀ B₀ zs n : ℝ)]
    have hsq_le : Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs n : ℝ))
        ((orbitCoeffB A₀ B₀ zs n : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs n : ℝ)) ^ 2 ≤
        (‖(B₀ : ℂ)‖ / 2) ^ 2 := by
      rw [hsq, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    nlinarith [(hr_pos hprev).le, hB0_pos]
  refine ⟨?_, hub⟩
  by_cases hrho0 : rhoMin α = 0
  · rw [hrho0]; exact hr_pos hprev
  · have hrho_pos : 0 < rhoMin α := lt_of_le_of_ne (rhoMin_nonneg α) (Ne.symm hrho0)
    have hrho_lt_half : rhoMin α < 1 / 2 := rhoMin_lt_one_half hα
    induction n with
    | zero => exact absurd rfl hprev
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hn
      let Gm_circ := genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ))
        ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs m : ℝ))
      have hm_meet : (Gm_circ ∩ closure (alphaSquare α)).Nonempty := by
        cases m with
        | zero =>
          simpa [Gm_circ] using
            initialBoundaryCircles_inter_closure_square_nonempty hq hs hchain.2.1
        | succ k =>
          obtain ⟨w, hw_orb, hw_sq⟩ := hchain.2.2 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hm_le⟩)
          exact ⟨w, orbitSetSeq_subset_genCircleM A₀ B₀ zs (k + 1) hw_orb, subset_closure hw_sq⟩
      by_cases hsph : (Gm_circ ∩ Metric.sphere (0 : ℂ) 1).Nonempty
      · obtain ⟨a, haG, ha_cl⟩ := hm_meet
        obtain ⟨b, hbG, hb_sph⟩ := hsph
        have ha0 : a ≠ 0 := by
          intro h0
          subst h0
          dsimp [Gm_circ] at haG
          rw [genCircleM_def, mem_genCircle_iff, Complex.genCircleQuad_apply] at haG
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, Complex.zero_re, Complex.zero_im, sub_zero, zero_add, mul_eq_zero,
            Int.cast_eq_zero, false_or] at haG
          exact hprev haG
        have hb0 : b ≠ 0 := by
          intro h0; subst h0; simp at hb_sph
        have ha_img := mem_next_genCircleM_of_mem_ne_zero (A₀ := A₀) (B₀ := B₀) (zs := zs) m haG ha0
        have hb_img := mem_next_genCircleM_of_mem_ne_zero (A₀ := A₀) (B₀ := B₀) (zs := zs) m hbG hb0
        let a_c : ℝ := 2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ)
        let b_c : ℂ := ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)
        let c_c : ℝ := 2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)
        have ha_ne : a_c ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hprev)
        have hdisc : a_c * c_c < ‖b_c‖ ^ 2 := by
          have hd := orbitCoeff_real_discriminant A₀ B₀ zs (m + 1)
          have hB0_sq : 0 < ‖(B₀ : ℂ)‖ ^ 2 := pow_pos hB0_pos 2
          change 2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ) *
              (2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)) <
            ‖((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)‖ ^ 2
          linarith
        rw [genCircleM_eq_sphere ha_ne hdisc] at ha_img hb_img
        have hdist_le : ‖(a⁻¹ - ((zs m : GaussianInt) : ℂ)) -
            (b⁻¹ - ((zs m : GaussianInt) : ℂ))‖ ≤ 2 * Complex.genCircleRadius a_c b_c c_c := by
          have h1 : dist (a⁻¹ - ((zs m : GaussianInt) : ℂ)) (b_c / (a_c : ℂ)) =
              Complex.genCircleRadius a_c b_c c_c := ha_img
          have h2 : dist (b⁻¹ - ((zs m : GaussianInt) : ℂ)) (b_c / (a_c : ℂ)) =
              Complex.genCircleRadius a_c b_c c_c := hb_img
          calc ‖(a⁻¹ - ((zs m : GaussianInt) : ℂ)) - (b⁻¹ - ((zs m : GaussianInt) : ℂ))‖
              = dist (a⁻¹ - ((zs m : GaussianInt) : ℂ)) (b⁻¹ - ((zs m : GaussianInt) : ℂ)) :=
                (dist_eq_norm _ _).symm
            _ ≤ dist (a⁻¹ - ((zs m : GaussianInt) : ℂ)) (b_c / (a_c : ℂ)) +
                  dist (b⁻¹ - ((zs m : GaussianInt) : ℂ)) (b_c / (a_c : ℂ)) :=
                dist_triangle_right _ _ _
            _ = 2 * Complex.genCircleRadius a_c b_c c_c := by linarith
        have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        have ha_norm_le : ‖a‖ ≤ 1 - 2 * rhoMin α := norm_le_one_sub_two_mul_rhoMin hα ha_cl
        have hb_norm : ‖b‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hb_sph
        have hdiff_gt : 2 * rhoMin α < ‖a⁻¹ - b⁻¹‖ := by
          have htri := norm_sub_norm_le a⁻¹ b⁻¹
          rw [norm_inv, norm_inv, hb_norm, inv_one, ← one_div] at htri
          have h1_sub_pos : 0 < 1 - 2 * rhoMin α := by linarith
          have hinv_ge : 1 / (1 - 2 * rhoMin α) ≤ 1 / ‖a‖ :=
            one_div_le_one_div_of_le ha_norm_pos ha_norm_le
          have hstrict : 2 * rhoMin α < 1 / (1 - 2 * rhoMin α) - 1 := by
            rw [lt_sub_iff_add_lt, lt_div_iff₀ h1_sub_pos]
            nlinarith
          linarith
        have hsub_eq : (a⁻¹ - ((zs m : GaussianInt) : ℂ)) -
            (b⁻¹ - ((zs m : GaussianInt) : ℂ)) = a⁻¹ - b⁻¹ := by ring
        rw [hsub_eq] at hdist_le
        linarith
      · have hdisj : Gm_circ ∩ Metric.sphere (0 : ℂ) 1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hsph
        have hm_prev : orbitCoeffPrevA A₀ B₀ zs m ≠ 0 := by
          intro h0
          have hBm_ne : ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ) ≠ 0 := by
            intro hB0_eq
            have hd := orbitCoeff_real_discriminant A₀ B₀ zs m
            rw [h0, hB0_eq] at hd
            simp only [Int.cast_zero, mul_zero, zero_mul, norm_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hd
            linarith [pow_pos hB0_pos 2]
          obtain ⟨w₀, hw₀_G, hw₀_cl⟩ := hm_meet
          have hw₀_G' : w₀ ∈ genCircleM 0 ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)
              (2 * (orbitCoeffA A₀ B₀ zs m : ℝ)) := by
            simpa [Gm_circ, h0] using hw₀_G
          have hw₀_norm := norm_le_one_of_mem_closure_square_of_mem_admissibleSet hα hw₀_cl
          obtain ⟨p, hp1, hp2⟩ := genCircleM_zero_inter_sphere_nonempty hBm_ne hw₀_G' hw₀_norm
          exact hsph ⟨p, by simpa [Gm_circ, h0] using hp1, hp2⟩
        have hm_pos : 1 ≤ m := by
          cases m with
          | zero => exact absurd rfl hm_prev
          | succ k => omega
        have hm_meet_sq := hchain.2.2 m (Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩)
        have hlt_A := abs_orbitCoeffA_lt_of_disjoint_sphere hα hB₀ hm_prev hm_meet_sq hdisj
        have hih := ih hm_le hm_prev
        have hsq_m := orbitRadius_sq_eq (A₀ := A₀) (B₀ := B₀) (zs := zs) hm_prev
        have hsq_m1 := orbitRadius_sq_eq (A₀ := A₀) (B₀ := B₀) (zs := zs) hprev
        rw [orbitCoeffPrevA_succ] at hsq_m1
        have hlt_R : (orbitCoeffA A₀ B₀ zs m : ℝ) ^ 2 < (orbitCoeffPrevA A₀ B₀ zs m : ℝ) ^ 2 := by
          have hlt_R0 : |(orbitCoeffA A₀ B₀ zs m : ℝ)| < |(orbitCoeffPrevA A₀ B₀ zs m : ℝ)| := by
            exact_mod_cast hlt_A
          nlinarith [sq_abs (orbitCoeffA A₀ B₀ zs m : ℝ), sq_abs (orbitCoeffPrevA A₀ B₀ zs m : ℝ),
            abs_nonneg (orbitCoeffA A₀ B₀ zs m : ℝ), abs_nonneg (orbitCoeffPrevA A₀ B₀ zs m : ℝ)]
        have hAm_ne : (orbitCoeffA A₀ B₀ zs m : ℝ) ≠ 0 := by
          rw [← orbitCoeffPrevA_succ]; exact Int.cast_ne_zero.mpr hprev
        have hden_pos : 0 < 4 * (orbitCoeffA A₀ B₀ zs m : ℝ) ^ 2 := by
          have hsq_pos : 0 < (orbitCoeffA A₀ B₀ zs m : ℝ) ^ 2 := sq_pos_of_ne_zero hAm_ne
          positivity
        have hrad_sq : Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ))
            ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs m : ℝ)) ^ 2 <
            Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ))
              ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)
              (2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)) ^ 2 := by
          rw [orbitCoeffPrevA_succ, hsq_m, hsq_m1]
          exact div_lt_div_of_pos_left (pow_pos hB0_pos 2) hden_pos (by linarith)
        have hrad_lt : Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ))
            ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs m : ℝ)) <
            Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ))
              ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)
              (2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)) := by
          nlinarith [hr_pos hm_prev, hr_pos hprev]
        have hih_gt := hih (by linarith)
        linarith

/-! ### Single-step coefficient growth bounds -/

/-- Unconditional single-step growth bound $|A_k| \le 6 |A_{k-1}| + |B_0|$ whenever
$M(2A_{k-1}, B_k, 2A_k)$ contains a point in the closed unit disk. -/
theorem abs_orbitCoeffA_le_six_mul_add {A₀ : ℤ} {B₀ : GaussianInt}
    {zs : ℕ → GaussianInt} (k : ℕ) {w : ℂ}
    (hw : w ∈ genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ))
      ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs k : ℝ))) (hw_norm : ‖w‖ ≤ 1) :
    |(orbitCoeffA A₀ B₀ zs k : ℝ)| ≤
      6 * |(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| + ‖(B₀ : ℂ)‖ := by
  rw [genCircleM_def, mem_genCircle_iff, Complex.genCircleQuad_apply] at hw
  set a : ℝ := |(orbitCoeffPrevA A₀ B₀ zs k : ℝ)|
  set c : ℝ := |(orbitCoeffA A₀ B₀ zs k : ℝ)|
  set b : ℝ := ‖((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ)‖
  set b0 : ℝ := ‖(B₀ : ℂ)‖
  have ha0 : 0 ≤ a := abs_nonneg _
  have hc0 : 0 ≤ c := abs_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hb00 : 0 ≤ b0 := norm_nonneg _
  have hre_le : |((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ).re * w.re +
      ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ).im * w.im| ≤ b := by
    have h1 : ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ).re * w.re +
        ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ).im * w.im =
        (star ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ) * w).re := by
      simp [Complex.mul_re]
    rw [h1]
    calc |(star ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ) * w).re|
        ≤ ‖star ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ) * w‖ := Complex.abs_re_le_norm _
      _ = b * ‖w‖ := by rw [norm_mul, norm_star]
      _ ≤ b * 1 := mul_le_mul_of_nonneg_left hw_norm hb0
      _ = b := mul_one _
  have hquad_le : c ≤ a + b := by
    have hnw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnw_sq] at hw
    have hnw : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    have h2c : 2 * c = |2 * (orbitCoeffA A₀ B₀ zs k : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have h2a : 2 * a * ‖w‖ ^ 2 = |2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ) * ‖w‖ ^ 2| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖w‖)]
    have heq : 2 * (orbitCoeffA A₀ B₀ zs k : ℝ) =
        2 * (((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ).re * w.re +
          ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ).im * w.im) -
          2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ) * ‖w‖ ^ 2 := by linarith
    have h2b : |2 * (((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ).re * w.re +
        ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ).im * w.im)| ≤ 2 * b := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]; linarith
    have habs : 2 * c ≤ 2 * b + 2 * a * ‖w‖ ^ 2 := by
      rw [h2c, heq, h2a]
      linarith [abs_sub (2 * (((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ).re * w.re +
        ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ).im * w.im))
        (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ) * ‖w‖ ^ 2)]
    nlinarith
  have hdisc : b ^ 2 ≤ b0 ^ 2 + 4 * a * c := by
    have hd := orbitCoeff_real_discriminant A₀ B₀ zs k
    have hprod : (orbitCoeffPrevA A₀ B₀ zs k : ℝ) * (orbitCoeffA A₀ B₀ zs k : ℝ) ≤ a * c := by
      rw [← abs_mul]; exact le_abs_self _
    dsimp [b, b0]; linarith
  by_contra hgt
  push Not at hgt
  have hsub : 0 ≤ c - a := by linarith
  have hsq1 : b ^ 2 ≥ (c - a) ^ 2 := by nlinarith
  have hsq2 : c * (c - 6 * a) > b0 ^ 2 := by nlinarith
  nlinarith

/-- Additive growth bound $|A_k| \le |A_{k-1}| + |B_0|$ when the circle $M(2A_{k-1}, B_k, 2A_k)$
intersects the unit circle $C_1(0)$ and has radius $\rho_k \le 1$. -/
theorem abs_orbitCoeffA_le_add_of_inter_sphere {A₀ : ℤ} {B₀ : GaussianInt}
    (hB₀ : B₀ ≠ 0) {zs : ℕ → GaussianInt} (k : ℕ)
    (hprev : orbitCoeffPrevA A₀ B₀ zs k ≠ 0)
    (hsph : (genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ))
      ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs k : ℝ)) ∩ Metric.sphere (0 : ℂ) 1).Nonempty)
    (hrad : Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ))
      ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs k : ℝ)) ≤ 1) :
    |(orbitCoeffA A₀ B₀ zs k : ℝ)| ≤ |(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| + ‖(B₀ : ℂ)‖ := by
  let a_c : ℝ := 2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ)
  let b_c : ℂ := ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ)
  let c_c : ℝ := 2 * (orbitCoeffA A₀ B₀ zs k : ℝ)
  have ha_ne : a_c ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hprev)
  have hB0_pos : 0 < ‖(B₀ : ℂ)‖ :=
    norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hB₀)
  have hdisc : a_c * c_c < ‖b_c‖ ^ 2 := by
    have hd := orbitCoeff_real_discriminant A₀ B₀ zs k
    dsimp [a_c, b_c, c_c]; linarith [pow_pos hB0_pos 2]
  let m : ℂ := b_c / (a_c : ℂ)
  let r : ℝ := Complex.genCircleRadius a_c b_c c_c
  have hr_pos : 0 < r := Complex.genCircleRadius_pos ha_ne hdisc
  obtain ⟨b, hbG, hb_sph⟩ := hsph
  rw [genCircleM_eq_sphere ha_ne hdisc] at hbG
  have hb_dist : ‖b - m‖ = r := by
    rw [Metric.mem_sphere, dist_eq_norm, ← Complex.genCircleRadius_def] at hbG
    exact hbG
  have hb_norm : ‖b‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hb_sph
  have hm_le : ‖m‖ ≤ r + 1 := by
    have htri := norm_add_le (m - b) b
    rw [sub_add_cancel, norm_sub_rev] at htri
    linarith
  have hratio : |(orbitCoeffA A₀ B₀ zs k : ℝ)| / |(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| =
      |‖m‖ ^ 2 - r ^ 2| := by
    have hm_sq : ‖m‖ ^ 2 = ‖b_c‖ ^ 2 / a_c ^ 2 := by
      dsimp [m]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    have hr_sq : r ^ 2 = (‖b_c‖ ^ 2 - a_c * c_c) / a_c ^ 2 := by
      dsimp [r]; rw [Complex.genCircleRadius_def, div_pow, Real.sq_sqrt (by linarith), sq_abs]
    rw [← abs_div]
    congr 1
    rw [hm_sq, hr_sq]
    dsimp [a_c, c_c]
    field_simp [Int.cast_ne_zero.mpr hprev]
    ring
  have habs_le : |‖m‖ ^ 2 - r ^ 2| ≤ 1 + 2 * r := by
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg m]
  have ha_pos : 0 < |(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr hprev)
  rw [← hratio, div_le_iff₀ ha_pos] at habs_le
  have h2ar : |(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| * (2 * r) = ‖(B₀ : ℂ)‖ := by
    have hsq := orbitRadius_sq_eq (A₀ := A₀) (B₀ := B₀) (zs := zs) hprev
    have hsq' : (|(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| * (2 * r)) ^ 2 = ‖(B₀ : ℂ)‖ ^ 2 := by
      calc (|(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| * (2 * r)) ^ 2
          = 4 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ) ^ 2 * r ^ 2 := by
            rw [mul_pow, sq_abs]; ring
        _ = ‖(B₀ : ℂ)‖ ^ 2 := by
            rw [hsq]; field_simp [Int.cast_ne_zero.mpr hprev]
    nlinarith [mul_nonneg ha_pos.le (mul_nonneg zero_le_two hr_pos.le), hB0_pos]
  nlinarith

end Papers.arxiv_2406_18689
