module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.LagrangianDuality
public import Papers.arxiv_2412_19677.RandomDuality3Layer
public import Papers.arxiv_2412_19677.SaddlePointBridge2Layer
import Papers.arxiv_2412_19677.LiftedRandomDuality
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Unconditional 3-Layer Plain RDT Saddle-Point Injectivity Bridge

Proves the `d = 1` specialization `rdtObjectiveMulti_one_eq_rdtObjective3` and establishes the
unconditional 3-layer plain RDT saddle-point injectivity theorem
`isTypicallyInjectiveByMode_three_of_rdtObjective3_pos` (`(eq:3layhrd16)`–`(eq:3layhrd17)`)
without external convergence or inner-supremum boundedness assumptions, using Chebyshev LLN
concentration, continuum Gordon minimax comparison, and `O(1 / √n)` Lipschitz concentration.

## Source Correspondence

- `rdtObjectiveMulti_one_eq_rdtObjective3`: `(eq:3layhrd18)`–`(eq:3layhrd20)` at `d = 1`.
- `tendsto_measureReal_fRp3_pos_of_rdtObjective3_pos`,
  `isTypicallyInjectiveByMode_three_of_rdtObjective3_pos`: Section 3.1.1,
  `(eq:3layhrd5)`–`(eq:3layhrd17)` and Theorem 2 (`thm:3laythm1`, `(eq:3layta17)`).
-/

namespace Papers.arxiv_2412_19677

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Part 1: Depth-3 Specialization and Shared WLLN Preimage Helpers -/

public section

/-- At `d = 1` (depth 3), `rdtObjectiveMulti` reduces identically to `rdtObjective3`. -/
theorem rdtObjectiveMulti_one_eq_rdtObjective3 (mode : InjectivityMode) (α₁ α₂ α₃ : ℝ) :
    rdtObjectiveMulti mode ![α₁, α₂] α₃ = rdtObjective3 mode α₁ α₂ α₃ := by
  have v2 : ∀ f : Fin 2 → ℝ, f = ![f 0, f 1] := fun f ↦ by ext i; fin_cases i <;> rfl
  have hk : ∀ (rH gH : Fin 2 → ℝ) (gL ν : ℝ) (γH : Fin 2 → ℝ),
      rdtKernelMulti mode ![α₁, α₂] α₃ rH gH gL ν γH =
        rdtKernel3 mode α₁ α₂ α₃ (rH 0) (rH 1) (gH 0) (gH 1) gL ν (γH 0) (γH 1) := by
    intro rH gH gL ν γH; conv_lhs => rw [v2 rH, v2 gH, v2 γH, rdtKernelMulti_one_eq_rdtKernel3]
  have hs : ∀ (rH gH : Fin 2 → ℝ) (gL : ℝ),
      {w | ∃ (ν : ℝ) (γH : Fin 2 → ℝ), 0 ≤ ν ∧ (∀ i, 0 < 1 + 4 * γH i * gH i) ∧
        w = rdtKernelMulti mode ![α₁, α₂] α₃ rH gH gL ν γH} =
      {w | ∃ ν γ γ₂, 0 ≤ ν ∧ 0 < 1 + 4 * γ * gH 0 ∧ 0 < 1 + 4 * γ₂ * gH 1 ∧
        w = rdtKernel3 mode α₁ α₂ α₃ (rH 0) (rH 1) (gH 0) (gH 1) gL ν γ γ₂} := fun rH gH gL ↦ by
    ext w; exact ⟨fun ⟨ν, γH, hν, hγ, h⟩ ↦ ⟨ν, γH 0, γH 1, hν, hγ 0, hγ 1,
        h.trans (hk rH gH gL ν γH)⟩,
      fun ⟨ν, γ, γ₂, hν, hγ, hγ₂, h⟩ ↦ ⟨ν, ![γ, γ₂], hν,
        (fun i ↦ by fin_cases i <;> assumption),
        by simpa using h.trans (hk rH gH gL ν ![γ, γ₂]).symm⟩⟩
  rw [rdtObjectiveMulti_def, rdtObjective3_def]; congr 1; ext val; constructor
  · rintro ⟨rH, gH, gL, hr, hg, hgL, rfl⟩
    exact ⟨rH 0, rH 1, gH 0, gH 1, gL, hr 0, hr 1, hg 0, hg 1, hgL, congrArg sSup (hs rH gH gL)⟩
  · rintro ⟨r, r₂, g1, g2, g3, hr, hr₂, hg1, hg2, hg3, rfl⟩
    exact ⟨![r, r₂], ![g1, g2], g3, (fun i ↦ by fin_cases i <;> assumption),
      (fun i ↦ by fin_cases i <;> assumption), hg3,
      congrArg sSup (by simpa using (hs ![r, r₂] ![g1, g2] g3).symm)⟩

end

private lemma wlln_sq_preimage {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {d : ℕ → ℕ} (π : ∀ n, Ω n → (Fin (d n) → ℝ))
    (hmp : ∀ n, MeasurePreserving (π n) (μ n) (Measure.pi fun _ : Fin (d n) ↦ gaussianReal 0 1))
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ)) atTop atTop) {t : ℝ} (ht : 0 < t) :
    let E : ∀ n, Set (Ω n) := fun n ↦ {ω | |(∑ i, π n ω i ^ 2) / (d n : ℝ) - 1| < t}
    (∀ n, MeasurableSet (E n)) ∧ Tendsto (fun n ↦ (μ n).real (E n)) atTop (nhds 1) :=
  let hb (n) : MeasurableSet {x : Fin (d n) → ℝ | |(∑ i, x i ^ 2) / (d n : ℝ) - 1| < t} :=
    measurableSet_lt (by fun_prop) measurable_const
  ⟨fun n ↦ (hb n).preimage (hmp n).measurable,
    (tendsto_measureReal_pi_sq_div_sub_one_lt hd ht).congr fun n ↦
      ((hmp n).measureReal_preimage (hb n).nullMeasurableSet).symm⟩

private lemma wlln_fq1_iInter {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {d : ℕ → ℕ}
    (π : ∀ n, Ω n → (Fin (d n) → ℝ) × (Fin (d n) → ℝ)) (hmp : ∀ n, MeasurePreserving (π n) (μ n)
      ((Measure.pi fun _ : Fin (d n) ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (d n) ↦ gaussianReal 0 1)))
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ)) atTop atTop) {ι : Type*} [Finite ι]
    (gbar γ : ι → ℝ) {tol : ℝ} (hg : ∀ p, 0 < gbar p) (hden : ∀ p, 0 < 1 + 4 * γ p * gbar p)
    (htol : 0 < tol) :
    let E : ∀ n, Set (Ω n) := fun n ↦ ⋂ p : ι, {ω | |(∑ i, fq1Bar ((π n ω).1 i)
      ((π n ω).2 i) (gbar p) (γ p)) / (d n : ℝ) - fq1 (gbar p) (γ p)| < tol}
    (∀ n, MeasurableSet (E n)) ∧ Tendsto (fun n ↦ (μ n).real (E n)) atTop (nhds 1) :=
  let hb (p n) : MeasurableSet {q : (Fin (d n) → ℝ) × (Fin (d n) → ℝ) | |(∑ i,
      fq1Bar (q.1 i) (q.2 i) (gbar p) (γ p)) / (d n : ℝ) - fq1 (gbar p) (γ p)| < tol} :=
    measurableSet_lt (((continuous_finsetSum _ fun i _ ↦ (continuous_fq1Bar (hg p) (hden p)).comp
      (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp
        continuous_snd))).div_const _).sub continuous_const).abs.measurable measurable_const
  ⟨fun n ↦ MeasurableSet.iInter fun p ↦ (hb p n).preimage (hmp n).measurable,
    tendsto_measureReal_iInter_one μ _ (fun p n ↦ (hb p n).preimage (hmp n).measurable) fun p ↦
      (tendsto_measureReal_prod_fq1_lt hd (hg p) (hden p) htol).congr fun n ↦
        ((hmp n).measureReal_preimage (hb p n).nullMeasurableSet).symm⟩

private lemma wlln_fq2_iInter {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {d : ℕ → ℕ}
    (π : ∀ n, Ω n → (Fin (d n) → ℝ)) (hmp : ∀ n, MeasurePreserving (π n) (μ n)
      (Measure.pi fun _ : Fin (d n) ↦ gaussianReal 0 1))
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ)) atTop atTop) {ι : Type*} [Finite ι]
    (ν₁ tol : ι → ℝ) (hν₁ : ∀ p, 0 ≤ ν₁ p) (htol : ∀ p, 0 < tol p) :
    let E : ∀ n, Set (Ω n) := fun n ↦ ⋂ p : ι, {ω |
      |(∑ k, (π n ω k ^ 2 + fq2Bar (π n ω k) (ν₁ p))) / (d n : ℝ) - fq2 (ν₁ p)| < tol p}
    (∀ n, MeasurableSet (E n)) ∧ Tendsto (fun n ↦ (μ n).real (E n)) atTop (nhds 1) :=
  let hb (p n) : MeasurableSet {g : Fin (d n) → ℝ | |(∑ k, (g k ^ 2 +
      fq2Bar (g k) (ν₁ p))) / (d n : ℝ) - fq2 (ν₁ p)| < tol p} :=
    measurableSet_lt (((continuous_finsetSum _ fun k _ ↦ ((continuous_apply k).pow 2).add
      ((continuous_fq2Bar (hν₁ p)).comp (continuous_apply k))).div_const _).sub
      continuous_const).abs.measurable measurable_const
  ⟨fun n ↦ MeasurableSet.iInter fun p ↦ (hb p n).preimage (hmp n).measurable,
    tendsto_measureReal_iInter_one μ _ (fun p n ↦ (hb p n).preimage (hmp n).measurable) fun p ↦
      (tendsto_measureReal_pi_fq2_lt hd (hν₁ p) (htol p)).congr fun n ↦
        ((hmp n).measureReal_preimage (hb p n).nullMeasurableSet).symm⟩

private lemma euclNorm_le_sqrt_two_add_one {m n : ℕ} {α : ℝ} (hn_pos : (0 : ℝ) < n)
    (hm_pos : 0 < (m : ℝ)) (hm_u : (m : ℝ) / (n : ℝ) ≤ α + 1) {v : Fin m → ℝ}
    (hv : |(∑ i : Fin m, v i ^ 2) / (m : ℝ) - 1| < 1) :
    euclNorm v ≤ √(2 * (α + 1)) * √(n : ℝ) := by
  have h1 := (abs_lt.mp hv).2; rw [sub_lt_iff_lt_add, div_lt_iff₀ hm_pos] at h1
  have hα_nn : 0 ≤ α + 1 := (div_nonneg (Nat.cast_nonneg m) hn_pos.le).trans hm_u
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
    rw [euclNorm_sq, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by linarith)]
    linarith [(div_le_iff₀ hn_pos).mp hm_u])

/-! ### Part 2: Perturbation Gap, Cell Lower Bound, and Dual Concentration -/

private lemma euclNorm_add_le3 {d : ℕ} (u v : Fin d → ℝ) :
    euclNorm (u + v) ≤ euclNorm u + euclNorm v := by
  rw [euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp, WithLp.toLp_add]
  exact norm_add_le _ _

private lemma abs_euclNorm_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    |euclNorm u - euclNorm v| ≤ euclNorm (u - v) := by
  have hneg : euclNorm (v - u) = euclNorm (u - v) := by
    rw [show v - u = (-1 : ℝ) • (u - v) from by ext i; simp, euclNorm_smul]; simp
  rw [abs_sub_le_iff]
  constructor <;> linarith only [sub_le_euclNorm_sub u v, sub_le_euclNorm_sub v u, hneg]

private lemma pert_norm_diff {m : ℕ} {a b ub : ℝ} (g t₁ t₂ : Fin m → ℝ)
    (hdiff : |a - b| * euclNorm g + euclNorm (t₂ - t₁) ≤ ub) :
    euclNorm (fun j ↦ a * g j - t₂ j) - euclNorm (fun j ↦ b * g j - t₁ j) ≤ ub := by
  have h1 := (show (fun j ↦ a * g j - t₂ j) = (fun j ↦ b * g j - t₁ j) + ((a - b) • g +
    (-1 : ℝ) • (t₂ - t₁)) from by ext j; simp; ring) ▸ euclNorm_add_le3 _ _
  linarith only [h1, hdiff, (euclNorm_add_le3 ((a - b) • g) ((-1 : ℝ) • (t₂ - t₁))).trans_eq
    (by rw [euclNorm_smul, euclNorm_smul, abs_neg, abs_one, one_mul])]

private lemma inv_mul_sum_relu_sub_le {m : ℕ} (u u' h : Fin m → ℝ) {c a B b : ℝ} (hc : 0 < c)
    (ha : 0 ≤ a) (hd : euclNorm (reluVec u' - reluVec u) ≤ a * c) (hh : euclNorm h ≤ B * b) :
    c⁻¹ * ∑ i : Fin m, relu (u' i) * h i - c⁻¹ * ∑ i : Fin m, relu (u i) * h i ≤ a * B * b := by
  have hrew : (∑ i : Fin m, relu (u' i) * h i) - (∑ i : Fin m, relu (u i) * h i) =
      ∑ i : Fin m, (reluVec u' - reluVec u) i * h i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.sub_apply, TauCeti.Probability.reluVec_apply]; ring
  rw [← mul_sub, hrew]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_sum_mul_le_euclNorm
    (reluVec u' - reluVec u) h).trans (mul_le_mul hd hh (euclNorm_nonneg _)
    (mul_nonneg ha hc.le)))) (inv_nonneg.mpr hc.le)).trans_eq (by field_simp [hc.ne'])

private lemma rdt3_perturbation_gap {m₀ m₁ m₂ m₃ : ℕ} (G : GaussianDual3 m₀ m₁ m₂ m₃)
    (z z' : Fin m₁ → ℝ) (t t' : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ) {r₁ r₂ s δ₁ δ₂ Bh2 Bg2 Bh3 Bg3 : ℝ}
    (hs : 0 < s) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hz'_rv : euclNorm (reluVec z') = r₁ * s)
    (hz'_diff : euclNorm (z' - z) ≤ 4 * δ₁ * s) (hrv_z : euclNorm (reluVec z' - reluVec z) ≤ 2 *
      δ₁ * s) (ht'_rv : euclNorm (reluVec t') = r₂ * s ^ 2) (ht'_diff : euclNorm (t' - t) ≤ 4 *
      δ₂ * s ^ 2) (hrv_t : euclNorm (reluVec t' - reluVec t) ≤ 2 * δ₂ * s ^ 2)
    (h_h2 : euclNorm G.2.2.2.2.1 ≤ Bh2 * s) (h_g2 : euclNorm G.2.1 ≤ Bg2 * s)
    (h_h3 : euclNorm G.2.2.2.2.2 ≤ Bh3 * s) (h_g3 : euclNorm G.2.2.1 ≤ Bg3 * s) :
    (euclNorm (fun i ↦ G.1 i - z' i) - euclNorm G.2.2.2.1 + s⁻¹ * euclNorm (fun j ↦ (r₁ * s) *
      G.2.1 j - t' j) + (s ^ 2)⁻¹ * euclNorm (fun k ↦ (r₂ * s ^ 2) * G.2.2.1 k - t₁ k) + s⁻¹ *
      (∑ i, relu (z' i) * G.2.2.2.2.1 i) + (s ^ 2)⁻¹ * (∑ j, relu (t' j) * G.2.2.2.2.2 j)) -
      (euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.2.1 + s⁻¹ * euclNorm (fun j ↦
      euclNorm (reluVec z) * G.2.1 j - t j) + (s ^ 2)⁻¹ * euclNorm (fun k ↦ euclNorm (reluVec t) *
      G.2.2.1 k - t₁ k) + s⁻¹ * (∑ i, relu (z i) * G.2.2.2.2.1 i) + (s ^ 2)⁻¹ * (∑ j, relu (t j) *
      G.2.2.2.2.2 j)) ≤ ((4 + 2 * Bh2 + 2 * Bg2) * δ₁ + (4 + 2 * Bh3 + 2 * Bg3) * δ₂) * s := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have htri1 := (show (fun i ↦ G.1 i - z' i) = (fun i ↦ G.1 i - z i) + (-1 : ℝ) • (z' - z) from
    by ext i; simp) ▸ euclNorm_add_le3 (fun i ↦ G.1 i - z i) ((-1 : ℝ) • (z' - z))
  rw [euclNorm_smul, abs_neg, abs_one, one_mul] at htri1
  have hdz := mul_le_mul ((abs_euclNorm_sub_le _ _).trans hrv_z) h_g2 (euclNorm_nonneg _)
    (mul_nonneg (by positivity) hs.le); rw [hz'_rv] at hdz
  have htri2 := mul_le_mul_of_nonneg_left (pert_norm_diff G.2.1 t t' (add_le_add hdz ht'_diff))
    (inv_nonneg.mpr hs.le); rw [mul_sub] at htri2
  have hdt := mul_le_mul ((abs_euclNorm_sub_le _ _).trans hrv_t) h_g3 (euclNorm_nonneg _)
    (mul_nonneg (by positivity) hs2.le); rw [ht'_rv] at hdt
  have htri3 := mul_le_mul_of_nonneg_left (pert_norm_diff G.2.2.1 t₁ t₁
    (by simpa [sub_self, euclNorm_zero] using hdt)) (inv_nonneg.mpr hs2.le); rw [mul_sub] at htri3
  linarith only [htri1, hz'_diff, htri2, htri3, inv_mul_sum_relu_sub_le z z' G.2.2.2.2.1 hs
    (by linarith) hrv_z h_h2, inv_mul_sum_relu_sub_le t t' G.2.2.2.2.2 hs2 (by linarith) hrv_t
    h_h3, show ((4 + 2 * Bh2 + 2 * Bg2) * δ₁ + (4 + 2 * Bh3 + 2 * Bg3) * δ₂) * s = 4 * δ₁ * s +
      2 * δ₁ * Bh2 * s + s⁻¹ * (2 * δ₁ * s * (Bg2 * s) + 4 * δ₂ * s ^ 2) + 2 * δ₂ * Bh3 * s +
      (s ^ 2)⁻¹ * (2 * δ₂ * s ^ 2 * (Bg3 * s)) by field_simp [hs.ne']; ring]

private lemma fq1_cell_bound {m : ℕ} (hm_r : 0 < (m : ℝ)) {n : ℕ} (hn_pos : (0 : ℝ) < n)
    (g h w : Fin m → ℝ) {c r_rv gbar γ δg S : ℝ} (hc : 0 < c) (hg : 0 < gbar)
    (hden : 0 < 1 + 4 * γ * gbar) (hrv : euclNorm (reluVec w) = r_rv * (c * √(n : ℝ)))
    (hsec : gbar + (euclNorm (fun i ↦ c * g i - w i) / (c * √(n : ℝ))) ^ 2 / (4 * gbar) - δg / 4
      ≤ euclNorm (fun i ↦ c * g i - w i) / (c * √(n : ℝ)))
    (hS_eq : S = (m : ℝ) / (n : ℝ) * ((∑ i : Fin m, fq1Bar (g i) (h i) gbar γ) / (m : ℝ))) :
    c * (gbar - δg / 4 - γ * r_rv ^ 2 + S) * √(n : ℝ) ≤
      euclNorm (fun i ↦ c * g i - w i) + (√(n : ℝ))⁻¹ * ∑ i : Fin m, relu (w i) * h i := by
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hu_sq : (euclNorm (fun i ↦ c * g i - w i) / (c * √(n : ℝ))) ^ 2 / (4 * gbar) *
      (c * √(n : ℝ)) = (∑ i : Fin m, (c * g i - w i) ^ 2) / (4 * gbar * c * √(n : ℝ)) := by
    rw [div_pow, euclNorm_sq]; field_simp [hc.ne', hsn_pos.ne', hg.ne']
  have hnorm : c * (gbar - δg / 4) * √(n : ℝ) + (∑ i : Fin m, (c * g i - w i) ^ 2) /
      (4 * gbar * c * √(n : ℝ)) ≤ euclNorm (fun i ↦ c * g i - w i) := by
    nlinarith only [mul_le_mul_of_nonneg_right hsec (mul_pos hc hsn_pos).le, hu_sq,
      div_mul_cancel₀ (euclNorm (fun i ↦ c * g i - w i)) (mul_pos hc hsn_pos).ne']
  have hrw_sq : ∑ i : Fin m, relu (w i) ^ 2 = r_rv ^ 2 * c ^ 2 * (n : ℝ) := by
    rw [show ∑ i : Fin m, relu (w i) ^ 2 = euclNorm (reluVec w) ^ 2 from by
      rw [euclNorm_sq]; simp_rw [TauCeti.Probability.reluVec_apply], hrv, mul_pow, mul_pow,
      Real.sq_sqrt hn_pos.le]; ring
  have hterm_id : ∀ i : Fin m, (g i - w i / c) ^ 2 / (4 * gbar) + relu (w i / c) * h i +
      γ * relu (w i / c) ^ 2 = c⁻¹ ^ 2 * (4 * gbar)⁻¹ * (c * g i - w i) ^ 2 +
      c⁻¹ * (relu (w i) * h i) + (γ * c⁻¹ ^ 2) * relu (w i) ^ 2 := fun i ↦ by
    rw [show relu (w i / c) = c⁻¹ * relu (w i) from by rw [div_eq_inv_mul, relu_def, relu_def,
      mul_max_of_nonneg _ _ (inv_nonneg.mpr hc.le), mul_zero]]; field_simp [hc.ne']
  have hsum_eq : c * (√(n : ℝ))⁻¹ * ∑ i : Fin m, fq1InnerObj (g i) (h i) gbar γ (w i / c) =
      (∑ i : Fin m, (c * g i - w i) ^ 2) / (4 * gbar * c * √(n : ℝ)) + (√(n : ℝ))⁻¹ *
      (∑ i : Fin m, relu (w i) * h i) + c * γ * r_rv ^ 2 * √(n : ℝ) := by
    simp_rw [fq1InnerObj_def, hterm_id, Finset.sum_add_distrib, ← Finset.mul_sum, hrw_sq]
    field_simp [hc.ne', hsn_pos.ne', hg.ne']; ring_nf; rw [Real.sq_sqrt hn_pos.le]
  have hS_mul : c * S * √(n : ℝ) = c * (√(n : ℝ))⁻¹ * ∑ i : Fin m, fq1Bar (g i) (h i) gbar γ := by
    rw [hS_eq]; field_simp [hsn_pos.ne', hn_pos.ne', hm_r.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
  have hsum_fq1 : ∑ i : Fin m, fq1Bar (g i) (h i) gbar γ ≤
      ∑ i : Fin m, fq1InnerObj (g i) (h i) gbar γ (w i / c) :=
    Finset.sum_le_sum fun i _ ↦ fq1Bar_le_fq1InnerObj hg hden (w i / c)
  have hsplit : c * (gbar - δg / 4 - γ * r_rv ^ 2 + S) * √(n : ℝ) =
      c * (gbar - δg / 4) * √(n : ℝ) - c * γ * r_rv ^ 2 * √(n : ℝ) + c * S * √(n : ℝ) := by ring
  linarith only [hnorm, hsum_eq, hS_mul, hsplit,
    mul_le_mul_of_nonneg_left hsum_fq1 (mul_nonneg hc.le (inv_nonneg.mpr hsn_pos.le))]

private lemma rdt3_cell_box_lower (mode : InjectivityMode) {m₀ m₁ m₂ m₃ : ℕ} (n : ℕ)
    (hn_pos : (0 : ℝ) < n) (hm0_cast : (m₀ : ℝ) = n)
    (hm1_r : 0 < (m₁ : ℝ)) (hm2_r : 0 < (m₂ : ℝ)) (hm3_r : 0 < (m₃ : ℝ))
    (G : GaussianDual3 m₀ m₁ m₂ m₃) (z' : Fin m₁ → ℝ) (t' : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ)
    {α₁ α₂ α₃ R₁ r₁ r₂ g1 g2 g3 ν γ₁ γ₂ φ δg ε₁ : ℝ} (hr₁ : 0 < r₁) (hr₁_le : r₁ ≤ R₁)
    (hr₂ : 0 < r₂) (hg1 : 0 < g1) (hg2 : 0 < g2) (hg3 : 0 < g3) (hν : 0 ≤ ν)
    (hden1 : 0 < 1 + 4 * γ₁ * g1) (hden2 : 0 < 1 + 4 * γ₂ * g2) (hδg : δg = φ / (8 * (R₁ + 2)))
    (hε₁ : ε₁ = φ / 32) (hδg_nn : 0 ≤ δg) (hrz : euclNorm (reluVec z') = r₁ * √(n : ℝ))
    (hrt : euclNorm (reluVec t') = r₂ * (n : ℝ)) (ht₁_inj : fInj mode m₀ t₁ < 0)
    (hk₁ : g1 + (euclNorm (fun i ↦ G.1 i - z' i) / √(n : ℝ)) ^ 2 / (4 * g1) - δg / 4 ≤
      euclNorm (fun i ↦ G.1 i - z' i) / √(n : ℝ))
    (hk₂ : g2 + (((√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r₁ * √(n : ℝ)) * G.2.1 j - t' j)) /
      (r₁ * √(n : ℝ))) ^ 2 / (4 * g2) - δg / 4 ≤ ((√(n : ℝ))⁻¹ * euclNorm (fun j ↦
      (r₁ * √(n : ℝ)) * G.2.1 j - t' j)) / (r₁ * √(n : ℝ)))
    (hk₃ : g3 + (((n : ℝ)⁻¹ * euclNorm (fun k ↦ (r₂ * (n : ℝ)) * G.2.2.1 k - t₁ k)) /
      √(n : ℝ)) ^ 2 / (4 * g3) - δg / 4 ≤ ((n : ℝ)⁻¹ * euclNorm (fun k ↦ (r₂ * (n : ℝ)) *
      G.2.2.1 k - t₁ k)) / √(n : ℝ)) (h_h1 : euclNorm G.2.2.2.1 ≤ (1 + ε₁) * √(n : ℝ))
    (h_fq1 : α₁ * fq1 g1 γ₁ - 2 * (φ / 96) ≤
      (m₁ : ℝ) / (n : ℝ) * ((∑ i, fq1Bar (G.1 i) (G.2.2.2.2.1 i) g1 γ₁) / (m₁ : ℝ)))
    (h_fq2 : r₁ * (α₂ * fq1 g2 γ₂) - 2 * (φ / 96) ≤ r₁ * ((m₂ : ℝ) / (n : ℝ) *
      ((∑ j, fq1Bar (G.2.1 j) (G.2.2.2.2.2 j) g2 γ₂) / (m₂ : ℝ))))
    (h_fq3 : α₃ * ((r₂ ^ 2 / (4 * g3)) * fq2 (4 * g3 * ν / r₂ ^ 2)) - ν *
      (2 * (mode.threshold 1 : ℝ) - α₃) - 2 * (φ / 96) ≤ (m₃ : ℝ) / (n : ℝ) *
      (r₂ ^ 2 / (4 * g3)) * ((∑ k, (G.2.2.1 k ^ 2 + fq2Bar (G.2.2.1 k)
      (4 * g3 * ν / r₂ ^ 2))) / (m₃ : ℝ)) - ν * (2 * (mode.threshold 1 : ℝ) - (m₃ : ℝ) / (n : ℝ)))
    (hkern : 7 * φ / 8 ≤ rdtKernel3 mode α₁ α₂ α₃ r₁ r₂ g1 g2 g3 ν γ₁ γ₂) :
    (3 * φ / 4) * √(n : ℝ) ≤ euclNorm (fun i ↦ G.1 i - z' i) - euclNorm G.2.2.2.1 + (√(n : ℝ))⁻¹ *
      euclNorm (fun j ↦ (r₁ * √(n : ℝ)) * G.2.1 j - t' j) + (n : ℝ)⁻¹ * euclNorm (fun k ↦
      (r₂ * (n : ℝ)) * G.2.2.1 k - t₁ k) + (√(n : ℝ))⁻¹ * (∑ i : Fin m₁, relu (z' i) *
      G.2.2.2.2.1 i) + (n : ℝ)⁻¹ * (∑ j : Fin m₂, relu (t' j) * G.2.2.2.2.2 j) := by
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let ν₁ := 4 * g3 * ν / r₂ ^ 2; have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  let S₁ := (m₁ : ℝ) / (n : ℝ) * ((∑ i, fq1Bar (G.1 i) (G.2.2.2.2.1 i) g1 γ₁) / (m₁ : ℝ))
  let S₂ := (m₂ : ℝ) / (n : ℝ) * ((∑ j, fq1Bar (G.2.1 j) (G.2.2.2.2.2 j) g2 γ₂) / (m₂ : ℝ))
  let S₃ := (m₃ : ℝ) / (n : ℝ) * (r₂ ^ 2 / (4 * g3)) * ((∑ k, (G.2.2.1 k ^ 2 +
    fq2Bar (G.2.2.1 k) ν₁)) / (m₃ : ℝ)) - ν * (2 * (mode.threshold 1 : ℝ) - (m₃ : ℝ) / (n : ℝ))
  have hB1 : (g1 - δg / 4 - γ₁ * r₁ ^ 2 + S₁) * √(n : ℝ) ≤ euclNorm (fun i ↦ G.1 i - z' i) +
      (√(n : ℝ))⁻¹ * ∑ i, relu (z' i) * G.2.2.2.2.1 i := by
    simpa only [one_mul] using fq1_cell_bound hm1_r hn_pos G.1 G.2.2.2.2.1 z' one_pos hg1 hden1
      (by simpa only [one_mul] using hrz) (by simpa only [one_mul] using hk₁) rfl
  have hB2 : r₁ * (g2 - δg / 4 - γ₂ * r₂ ^ 2 / r₁ ^ 2 + S₂) * √(n : ℝ) ≤ (√(n : ℝ))⁻¹ *
      euclNorm (fun j ↦ (r₁ * √(n : ℝ)) * G.2.1 j - t' j) + (n : ℝ)⁻¹ *
      ∑ j : Fin m₂, relu (t' j) * G.2.2.2.2.2 j := by
    have hrw : ((√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r₁ * √(n : ℝ)) * G.2.1 j - t' j)) /
        (r₁ * √(n : ℝ)) = euclNorm (fun j ↦ (r₁ * √(n : ℝ)) * G.2.1 j - t' j) /
        ((r₁ * √(n : ℝ)) * √(n : ℝ)) := by field_simp [hr₁.ne', hsn_pos.ne']
    have hrv' : euclNorm (reluVec t') = (r₂ / r₁) * (r₁ * √(n : ℝ) * √(n : ℝ)) := by
      rw [hrt]; field_simp [hr₁.ne']; rw [Real.sq_sqrt hn_pos.le]
    have hsc := mul_le_mul_of_nonneg_left (fq1_cell_bound hm2_r hn_pos G.2.1 G.2.2.2.2.2 t'
      (mul_pos hr₁ hsn_pos) hg2 hden2 hrv' (by rwa [← hrw]) rfl) (inv_nonneg.mpr hsn_pos.le)
    have hB2_l : (√(n : ℝ))⁻¹ * ((r₁ * √(n : ℝ)) * (g2 - δg / 4 - γ₂ * (r₂ / r₁) ^ 2 + S₂) *
        √(n : ℝ)) = r₁ * (g2 - δg / 4 - γ₂ * r₂ ^ 2 / r₁ ^ 2 + S₂) * √(n : ℝ) := by
      dsimp [S₂]; field_simp [hsn_pos.ne']
    rw [hB2_l] at hsc
    conv_rhs at hsc => rw [mul_add, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hn_pos.le]
    exact hsc
  have hC : (g3 - δg / 4 + S₃) * √(n : ℝ) ≤
      (n : ℝ)⁻¹ * euclNorm (fun k ↦ (r₂ * (n : ℝ)) * G.2.2.1 k - t₁ k) := by
    let w : Fin m₃ → ℝ := fun k ↦ t₁ k / (r₂ * (n : ℝ))
    let a₃ := (√(n : ℝ))⁻¹ * (r₂ ^ 2 / (4 * g3))
    let A₃ := ∑ k : Fin m₃, (G.2.2.1 k - w k) ^ 2; let P₃ := ∑ k : Fin m₃, posSignInd (w k)
    have hA3 : ∑ k : Fin m₃, ((r₂ * (n : ℝ)) * G.2.2.1 k - t₁ k) ^ 2 = (r₂ * (n : ℝ)) ^ 2 * A₃ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [w]; field_simp [hr₂.ne', hn_pos.ne']
    have hu3_sq : (((n : ℝ)⁻¹ * euclNorm (fun k ↦ (r₂ * (n : ℝ)) * G.2.2.1 k - t₁ k)) /
        √(n : ℝ)) ^ 2 / (4 * g3) * √(n : ℝ) = a₃ * A₃ := by
      rw [div_pow, mul_pow, euclNorm_sq, hA3, Real.sq_sqrt hn_pos.le]
      dsimp [a₃]; field_simp [hsn_pos.ne', hn_pos.ne', hg3.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    have hnorm3 : (g3 - δg / 4) * √(n : ℝ) + a₃ * A₃ ≤ (n : ℝ)⁻¹ * euclNorm (fun k ↦
        (r₂ * (n : ℝ)) * G.2.2.1 k - t₁ k) := by
      nlinarith only [mul_le_mul_of_nonneg_right hk₃ hsn_pos.le, hu3_sq, div_mul_cancel₀
        ((n : ℝ)⁻¹ * euclNorm (fun k ↦ (r₂ * (n : ℝ)) * G.2.2.1 k - t₁ k)) hsn_pos.ne']
    have hcard_le : (1 / 2) * (∑ k : Fin m₃, (1 + posSignInd (w k))) - (mode.threshold 1 : ℝ) *
        (n : ℝ) ≤ 0 := by
      have hfi' : (activeSupportCard t₁ : ℝ) ≤ (mode.threshold m₀ : ℝ) :=
        Nat.cast_le.mpr ((fInj_lt_zero_iff mode m₀ t₁).mp ht₁_inj).le
      rw [mode_threshold_cast_eq_bridge mode m₀, hm0_cast] at hfi'
      linarith only [hfi', activeSupportCard_eq_half_sum_one_add_posSignInd t₁ (mul_pos hr₂ hn_pos)]
    have hP3_sum : ∑ k : Fin m₃, (1 + posSignInd (w k)) = (m₃ : ℝ) + P₃ := by
      simp [P₃, Finset.sum_add_distrib]
    have hν_bnd : (ν / √(n : ℝ)) * ((m₃ : ℝ) + P₃ - 2 * (mode.threshold 1 : ℝ) * (n : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hν hsn_pos.le)
        (by linarith only [hcard_le, hP3_sum])
    have hν_eq : (ν / √(n : ℝ)) * ((m₃ : ℝ) + P₃ - 2 * (mode.threshold 1 : ℝ) * (n : ℝ)) =
        -ν * (2 * (mode.threshold 1 : ℝ) - (m₃ : ℝ) / (n : ℝ)) * √(n : ℝ) +
          (ν / √(n : ℝ)) * P₃ := by
      field_simp [hsn_pos.ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    have hsum_fq2 : ∑ k : Fin m₃, (G.2.2.1 k ^ 2 + fq2Bar (G.2.2.1 k) ν₁) ≤
        ∑ k : Fin m₃, ((G.2.2.1 k - w k) ^ 2 + ν₁ * posSignInd (w k)) :=
      Finset.sum_le_sum fun k _ ↦ add_fq2Bar_le_sq_add_mul_posSignInd (G.2.2.1 k) hν₁ (w k)
    have hsum_eq : a₃ * ∑ k : Fin m₃, ((G.2.2.1 k - w k) ^ 2 + ν₁ * posSignInd (w k)) =
        a₃ * A₃ + (ν / √(n : ℝ)) * P₃ := by
      rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc,
        show a₃ * ν₁ = ν / √(n : ℝ) by dsimp [a₃, ν₁]; field_simp [hsn_pos.ne', hg3.ne', hr₂.ne']]
    have hS3_eq : S₃ * √(n : ℝ) = a₃ * ∑ k, (G.2.2.1 k ^ 2 + fq2Bar (G.2.2.1 k) ν₁) - ν *
        (2 * (mode.threshold 1 : ℝ) - (m₃ : ℝ) / (n : ℝ)) * √(n : ℝ) := by
      dsimp [S₃, a₃]; field_simp [hsn_pos.ne', hn_pos.ne', hm3_r.ne', hg3.ne']
      rw [Real.sq_sqrt hn_pos.le]; ring
    rw [add_mul]; linarith only [hnorm3, hν_bnd, hν_eq,
      mul_le_mul_of_nonneg_left hsum_fq2 (by dsimp [a₃]; positivity : 0 ≤ a₃), hsum_eq, hS3_eq]
  have hker_id : (g1 - δg / 4 - γ₁ * r₁ ^ 2 + S₁) + r₁ * (g2 - δg / 4 - γ₂ * r₂ ^ 2 / r₁ ^ 2 +
      S₂) + (g3 - δg / 4 + S₃) - (1 + ε₁) = rdtKernel3 mode α₁ α₂ α₃ r₁ r₂ g1 g2 g3 ν γ₁ γ₂ -
      α₁ * fq1 g1 γ₁ - r₁ * (α₂ * fq1 g2 γ₂) - (α₃ * ((r₂ ^ 2 / (4 * g3)) * fq2 ν₁) - ν *
      (2 * (mode.threshold 1 : ℝ) - α₃)) + S₁ + r₁ * S₂ + S₃ - (2 + r₁) * (δg / 4) - ε₁ := by
    rw [rdtKernel3_def]; dsimp [ν₁]; ring
  have hδg_bnd : (2 + r₁) * (δg / 4) ≤ φ / 32 := (mul_le_mul_of_nonneg_right
    (by linarith only [hr₁_le] : 2 + r₁ ≤ R₁ + 2) (div_nonneg hδg_nn (by norm_num))).trans_eq
    (by rw [hδg]; field_simp [(by linarith only [hr₁, hr₁_le] : R₁ + 2 ≠ 0)]; ring)
  have hscalar : 3 * φ / 4 ≤ (g1 - δg / 4 - γ₁ * r₁ ^ 2 + S₁) + r₁ * (g2 - δg / 4 - γ₂ * r₂ ^ 2
      / r₁ ^ 2 + S₂) + (g3 - δg / 4 + S₃) - (1 + ε₁) := by
    linarith only [hkern, hker_id, (h_fq1 : α₁ * fq1 g1 γ₁ - 2 * (φ / 96) ≤ S₁), (h_fq2 :
      r₁ * (α₂ * fq1 g2 γ₂) - 2 * (φ / 96) ≤ r₁ * S₂), (h_fq3 : α₃ * ((r₂ ^ 2 / (4 * g3)) *
      fq2 ν₁) - ν * (2 * (mode.threshold 1 : ℝ) - α₃) - 2 * (φ / 96) ≤ S₃), hδg_bnd, hε₁]
  have hsc_mul := mul_le_mul_of_nonneg_right hscalar hsn_pos.le
  simp only [add_mul, sub_mul] at hsc_mul; linarith only [hsc_mul, hB1, hB2, hC, h_h1]

private lemma eventually_abs_div_sub_mul_le {ι : Type*} [Finite ι] {m : ℕ → ℕ} {α tol : ℝ}
    (htol : 0 < tol) (hlim : Tendsto (fun n ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds α)) (c : ι → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ι, |((m n : ℝ) / (n : ℝ) - α) * c p| ≤ tol := by
  rw [Filter.eventually_all]; intro p
  exact ((by simpa only [sub_self, zero_mul, abs_zero] using ((hlim.sub (tendsto_const_nhds
    (x := α))).mul_const (c p)).abs : Tendsto (fun n ↦ |((m n : ℝ) / (n : ℝ) - α) * c p|) atTop
    (nhds 0)).eventually (gt_mem_nhds htol)).mono fun _ h ↦ h.le

private lemma fq1_ratio_err (ratio : ℝ) {α avg val r R B err : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hratio : 0 ≤ ratio) (hrB : r * ratio ≤ B)
    (havg : |avg - val| < err / B) (hdiff : |(ratio - α) * (R * val)| ≤ err) :
    r * (α * val) - 2 * err ≤ r * (ratio * avg) := by
  have hb1 : |r * (ratio * (avg - val))| ≤ err := by
    rw [abs_mul, abs_of_nonneg hr, abs_mul, abs_of_nonneg hratio, ← mul_assoc]
    exact (mul_le_mul hrB havg.le (abs_nonneg _) hB.le).trans_eq (mul_div_cancel₀ err hB.ne')
  have hb2 : |r * ((ratio - α) * val)| ≤ err := by
    rw [abs_mul, abs_of_nonneg hr]
    exact ((mul_le_mul_of_nonneg_right hrR (abs_nonneg _)).trans_eq (by rw [show (ratio - α) *
      (R * val) = R * ((ratio - α) * val) by ring, abs_mul R, abs_of_pos hR])).trans hdiff
  linarith only [(abs_le.mp hb1).1, (abs_le.mp hb2).1, show r * (ratio * avg) - r * (α * val) =
    r * (ratio * (avg - val)) + r * ((ratio - α) * val) by ring]

private lemma affine_ratio_error {ratio α C avg val ν T B err : ℝ} (hB : 0 < B)
    (hrC : 0 ≤ ratio * C) (hCB : ratio * C ≤ B) (havg : |avg - val| < err / B)
    (hdiff : |(ratio - α) * (C * val + ν)| ≤ err) :
    α * (C * val) - ν * (T - α) - 2 * err ≤ ratio * C * avg - ν * (T - ratio) := by
  have hb1 : |ratio * C * (avg - val)| ≤ err := by
    rw [abs_mul, abs_of_nonneg hrC]
    exact (mul_le_mul hCB havg.le (abs_nonneg _) hB.le).trans_eq (mul_div_cancel₀ err hB.ne')
  linarith only [(abs_le.mp hb1).1, (abs_le.mp hdiff).1, show ratio * C * avg - ν * (T - ratio) -
    (α * (C * val) - ν * (T - α)) = ratio * C * (avg - val) + (ratio - α) * (C * val + ν) by ring]

private lemma neg_inv_mul_sum_relu_ge {m : ℕ} (v h : Fin m → ℝ) {r R B sn s : ℝ} (hs : 0 < s)
    (hR : 0 ≤ R) (hrR : r ≤ R) (hrv : euclNorm (reluVec v) = r * s) (hh : euclNorm h ≤ B * sn) :
    -(R * B * sn) ≤ s⁻¹ * ∑ i : Fin m, relu (v i) * h i := by
  have hcs := neg_le_of_abs_le (abs_sum_mul_le_euclNorm (reluVec v) h)
  have hbd := mul_le_mul (mul_le_mul_of_nonneg_right hrR hs.le) hh (euclNorm_nonneg _)
    (mul_nonneg hR hs.le)
  rw [hrv] at hcs; simp_rw [TauCeti.Probability.reluVec_apply] at hcs
  have hmul := mul_le_mul_of_nonneg_left (by linarith only [hcs, hbd] :
    -(R * s * (B * sn)) ≤ ∑ i : Fin m, relu (v i) * h i) (inv_nonneg.mpr hs.le)
  linarith only [hmul, show s⁻¹ * -(R * s * (B * sn)) = -(R * B * sn) by field_simp [hs.ne']]

private lemma eventually_regime3_pos {α₁ α₂ α₃ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    {m : ℕ → Fin 4 → ℕ} (hprop : IsProportionalRegime m ![1, α₁, α₂, α₃]) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < m n 1 ∧ 0 < m n 2 ∧ 0 < m n 3 := by
  obtain ⟨_, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁, α₂, α₃]).mp hprop
  exact (Filter.eventually_ge_atTop 1).and ((eventually_pos_of_div_tendsto_pos hα₁
    (by simpa using hlim 1)).and ((eventually_pos_of_div_tendsto_pos hα₂
    (by simpa using hlim 2)).and (eventually_pos_of_div_tendsto_pos hα₃ (by simpa using hlim 3))))

private lemma tendsto_measureReal_fRd3Ball_ge_half_of_rdtObjective3_pos (mode : InjectivityMode)
    {α₁ α₂ α₃ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) {m : ℕ → Fin 4 → ℕ}
    (hprop : IsProportionalRegime m ![1, α₁, α₂, α₃]) (hpos : 0 < rdtObjective3 mode α₁ α₂ α₃) :
    let φ := rdtObjective3 mode α₁ α₂ α₃; let R₁ := 2 * (√α₁ + 1) + 1
    let R₂ := 2 * R₁ * (√α₂ + √α₁) + 1; let R₃ := 2 * R₂ * (√α₃ + √α₂) + 1
    Tendsto (fun n ↦ (gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)).real
        {G | φ / 2 ≤ fRd3Ball mode R₁ R₂ R₃ G}) atTop (nhds 1) := by
  classical
  intro φ R₁ R₂ R₃
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have hR₂_pos : 0 < R₂ := by dsimp [R₂]; positivity
  obtain ⟨hm0, _, hlim⟩ := (isProportionalRegime_iff m ![1, α₁, α₂, α₃]).mp hprop
  have hm1_div : Tendsto (fun n ↦ (m n 1 : ℝ) / (n : ℝ)) atTop (nhds α₁) := by simpa using hlim 1
  have hm2_div : Tendsto (fun n ↦ (m n 2 : ℝ) / (n : ℝ)) atTop (nhds α₂) := by simpa using hlim 2
  have hm3_div : Tendsto (fun n ↦ (m n 3 : ℝ) / (n : ℝ)) atTop (nhds α₃) := by simpa using hlim 3
  let ε₁ := φ / 32; have hε₁ : 0 < ε₁ := by positivity
  let Bh2 := √(2 * (α₁ + 1)); let Bg2 := √(2 * (α₂ + 1)); let Bg3 := √(2 * (α₃ + 1))
  let Cpert1 := 4 + 2 * Bh2 + 2 * Bg2; have hCpert1 : 0 < Cpert1 := by dsimp [Cpert1]; positivity
  let Cpert2 := 4 + 2 * Bg2 + 2 * Bg3; have hCpert2 : 0 < Cpert2 := by dsimp [Cpert2]; positivity
  let δ₁ := min (R₁ / 4) (φ / (32 * Cpert1)); let δ₂ := min (R₂ / 4) (φ / (32 * Cpert2))
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₂ : 0 < δ₂ := lt_min (by positivity) (by positivity)
  have h2δ₁ : 2 * δ₁ < R₁ := by linarith [min_le_left (R₁ / 4) (φ / (32 * Cpert1))]
  have h2δ₂ : 2 * δ₂ < R₂ := by linarith [min_le_left (R₂ / 4) (φ / (32 * Cpert2))]
  have hδ₁_err : Cpert1 * δ₁ ≤ φ / 32 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hCpert1.le).trans_eq (by field_simp [hCpert1.ne'])
  have hδ₂_err : Cpert2 * δ₂ ≤ φ / 32 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hCpert2.le).trans_eq (by field_simp [hCpert2.ne'])
  let K₁ := ⌊R₁ / δ₁⌋₊; let K₂ := ⌊R₂ / δ₂⌋₊
  have : NeZero K₁ := ⟨(Nat.floor_pos.mpr (by linarith [(lt_div_iff₀ hδ₁).mpr h2δ₁])).ne'⟩
  have : NeZero K₂ := ⟨(Nat.floor_pos.mpr (by linarith [(lt_div_iff₀ hδ₂).mpr h2δ₂])).ne'⟩
  let rGrid₁ : Fin K₁ → ℝ := fun k ↦ ((k.val : ℝ) + 1) * δ₁
  let rGrid₂ : Fin K₂ → ℝ := fun k ↦ ((k.val : ℝ) + 1) * δ₂
  have hr₁_ge : ∀ k : Fin K₁, δ₁ ≤ rGrid₁ k := fun k ↦ by
    dsimp [rGrid₁]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
  have hr₁_pos : ∀ k : Fin K₁, 0 < rGrid₁ k := fun k ↦ hδ₁.trans_le (hr₁_ge k)
  have hr₂_pos : ∀ k : Fin K₂, 0 < rGrid₂ k := fun k ↦ by dsimp [rGrid₂]; positivity
  let δg := φ / (8 * (R₁ + 2)); have hδg : 0 < δg := by positivity
  let M₀ := 1 + ε₁ + R₁ * Bh2 + R₂ * Bg2 + 5 * φ / 8; let M := max M₀ (M₀ / δ₁)
  have hM : 0 < M := lt_of_lt_of_le (by dsimp [M₀]; positivity) (le_max_left _ _)
  let N := max 1 ⌈M / δg⌉₊
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le one_pos (le_max_left _ _))⟩
  have hM_le : M ≤ (N : ℝ) * δg :=
    (div_le_iff₀ hδg).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈M / δg⌉₊))
  have hS_bdd : BddBelow {val : ℝ | ∃ r r₂ g1 g2 g3 : ℝ, 0 < r ∧ 0 < r₂ ∧ 0 < g1 ∧ 0 < g2 ∧
      0 < g3 ∧ val = sSup {w : ℝ | ∃ ν γ γ₂ : ℝ, 0 ≤ ν ∧ 0 < 1 + 4 * γ * g1 ∧ 0 < 1 + 4 * γ₂ *
      g2 ∧ w = rdtKernel3 mode α₁ α₂ α₃ r r₂ g1 g2 g3 ν γ γ₂}} := by_contra fun hnb ↦ by
    have h0 : φ = 0 := by dsimp [φ]; rw [rdtObjective3_def]; exact Real.sInf_of_not_bddBelow hnb
    linarith
  let Idx := Fin K₁ × Fin K₂ × Fin N × Fin N × Fin N
  have hchoice : ∀ p : Idx, ∃ q : ℝ × ℝ × ℝ, 0 ≤ q.1 ∧ 0 < 1 + 4 * q.2.1 * gridGamma δg p.2.2.1 ∧
      0 < 1 + 4 * q.2.2 * gridGamma δg p.2.2.2.1 ∧ 7 * φ / 8 ≤ rdtKernel3 mode α₁ α₂ α₃
        (rGrid₁ p.1) (rGrid₂ p.2.1) (gridGamma δg p.2.2.1) (gridGamma δg p.2.2.2.1)
        (gridGamma δg p.2.2.2.2) q.1 q.2.1 q.2.2 := fun p ↦ by
    let g1 := gridGamma δg p.2.2.1; let g2 := gridGamma δg p.2.2.2.1
    let g3 := gridGamma δg p.2.2.2.2
    let W : Set ℝ := {w : ℝ | ∃ ν γ γ₂ : ℝ, 0 ≤ ν ∧ 0 < 1 + 4 * γ * g1 ∧ 0 < 1 + 4 * γ₂ * g2 ∧
      w = rdtKernel3 mode α₁ α₂ α₃ (rGrid₁ p.1) (rGrid₂ p.2.1) g1 g2 g3 ν γ γ₂}
    obtain ⟨_, ⟨ν, γ, γ₂, hν, hd1, hd2, rfl⟩, hw⟩ : ∃ w ∈ W, 7 * φ / 8 < w := by
      by_cases hW_bdd : BddAbove W
      · have hinf_le : φ ≤ sSup W := by
          dsimp [φ]; rw [rdtObjective3_def]
          exact csInf_le hS_bdd ⟨rGrid₁ p.1, rGrid₂ p.2.1, g1, g2, g3, hr₁_pos p.1, hr₂_pos p.2.1,
            gridGamma_pos hδg _, gridGamma_pos hδg _, gridGamma_pos hδg _, rfl⟩
        exact exists_lt_of_lt_csSup ⟨_, 0, 0, 0, le_rfl, by norm_num, by norm_num, rfl⟩
          (by linarith : 7 * φ / 8 < sSup W)
      · exact (not_bddAbove_iff.mp hW_bdd) (7 * φ / 8)
    exact ⟨(ν, γ, γ₂), hν, hd1, hd2, hw.le⟩
  choose dualTriple hν_nn hden1_pos hden2_pos hkern_ge using hchoice
  let νMap p := (dualTriple p).1; let γ₁Map p := (dualTriple p).2.1
  let γ₂Map p := (dualTriple p).2.2; let tol1 := (φ / 96) / (α₁ + 1)
  let tol2 := (φ / 96) / (R₁ * (α₂ + 1) + 1)
  let ν1Map : Idx → ℝ := fun p ↦ 4 * gridGamma δg p.2.2.2.2 * νMap p / rGrid₂ p.2.1 ^ 2
  have hν1_nn : ∀ p, 0 ≤ ν1Map p := fun p ↦ by
    have := gridGamma_pos hδg p.2.2.2.2; have := hν_nn p; dsimp [ν1Map]; positivity
  let tol3 : Idx → ℝ := fun p ↦
    (φ / 96) / ((α₃ + 1) * (rGrid₂ p.2.1 ^ 2 / (4 * gridGamma δg p.2.2.2.2)) + 1)
  let μ3 := fun n ↦ gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)
  let S_ev : Fin 8 → ∀ n, Set (GaussianDual3 (m n 0) (m n 1) (m n 2) (m n 3))
    | 0, n => {G | |(∑ a, G.2.2.2.1 a ^ 2) / (m n 0 : ℝ) - 1| < ε₁}
    | 1, n => {G | |(∑ i, G.2.2.2.2.1 i ^ 2) / (m n 1 : ℝ) - 1| < 1}
    | 2, n => {G | |(∑ j, G.2.1 j ^ 2) / (m n 2 : ℝ) - 1| < 1}
    | 3, n => {G | |(∑ j, G.2.2.2.2.2 j ^ 2) / (m n 2 : ℝ) - 1| < 1}
    | 4, n => {G | |(∑ k, G.2.2.1 k ^ 2) / (m n 3 : ℝ) - 1| < 1}
    | 5, n => ⋂ p : Idx, {G | |(∑ i, fq1Bar (G.1 i) (G.2.2.2.2.1 i) (gridGamma δg p.2.2.1)
        (γ₁Map p)) / (m n 1 : ℝ) - fq1 (gridGamma δg p.2.2.1) (γ₁Map p)| < tol1}
    | 6, n => ⋂ p : Idx, {G | |(∑ j, fq1Bar (G.2.1 j) (G.2.2.2.2.2 j) (gridGamma δg p.2.2.2.1)
        (γ₂Map p)) / (m n 2 : ℝ) - fq1 (gridGamma δg p.2.2.2.1) (γ₂Map p)| < tol2}
    | 7, n => ⋂ p : Idx, {G | |(∑ k, (G.2.2.1 k ^ 2 + fq2Bar (G.2.2.1 k) (ν1Map p))) /
        (m n 3 : ℝ) - fq2 (ν1Map p)| < tol3 p}
  have hm1_top := tendsto_atTop_of_div_tendsto_pos hα₁ hm1_div
  have hm2_top := tendsto_atTop_of_div_tendsto_pos hα₂ hm2_div
  have hm3_top := tendsto_atTop_of_div_tendsto_pos hα₃ hm3_div
  have hS_ev : ∀ i : Fin 8, (∀ n, MeasurableSet (S_ev i n)) ∧
      Tendsto (fun n ↦ (μ3 n).real (S_ev i n)) atTop (nhds 1) := fun i ↦ by
    have hmp_g3 : ∀ n, MeasurePreserving (fun G : GaussianDual3 (m n 0) (m n 1) (m n 2) (m n 3)
        ↦ G.2.2.1) (μ3 n) (Measure.pi fun _ ↦ gaussianReal 0 1) := fun n ↦ by
      dsimp [μ3]; rw [gaussianDual3Measure_def]
      exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
    fin_cases i
    · exact wlln_sq_preimage (μ := μ3) (fun n G ↦ G.2.2.2.1) (fun n ↦ by
        dsimp [μ3]; rw [gaussianDual3Measure_def]; exact measurePreserving_fst.comp
          (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)))
        (tendsto_natCast_atTop_atTop.congr fun n ↦ (hm0 n).symm ▸ rfl) hε₁
    · exact wlln_sq_preimage (μ := μ3) (fun n G ↦ G.2.2.2.2.1) (fun n ↦ by
        dsimp [μ3]; rw [gaussianDual3Measure_def]
        exact measurePreserving_fst.comp (measurePreserving_snd.comp (measurePreserving_snd.comp
          (measurePreserving_snd.comp measurePreserving_snd)))) hm1_top one_pos
    · exact wlln_sq_preimage (μ := μ3) (fun n G ↦ G.2.1) (fun n ↦ by
        dsimp [μ3]; rw [gaussianDual3Measure_def]
        exact measurePreserving_fst.comp measurePreserving_snd) hm2_top one_pos
    · exact wlln_sq_preimage (μ := μ3) (fun n G ↦ G.2.2.2.2.2) (fun n ↦ by
        dsimp [μ3]; rw [gaussianDual3Measure_def]
        exact measurePreserving_snd.comp (measurePreserving_snd.comp (measurePreserving_snd.comp
          (measurePreserving_snd.comp measurePreserving_snd)))) hm2_top one_pos
    · exact wlln_sq_preimage (μ := μ3) (fun n G ↦ G.2.2.1) hmp_g3 hm3_top one_pos
    · exact wlln_fq1_iInter (μ := μ3) (fun n G ↦ (G.1, G.2.2.2.2.1)) (fun n ↦ by
        dsimp [μ3]; rw [gaussianDual3Measure_def]; exact (MeasurePreserving.id _).prod
          (measurePreserving_fst.comp (measurePreserving_snd.comp (measurePreserving_snd.comp
            measurePreserving_snd)))) hm1_top (fun p : Idx ↦ gridGamma δg p.2.2.1) γ₁Map
        (fun p ↦ gridGamma_pos hδg p.2.2.1) hden1_pos (by positivity : 0 < tol1)
    · exact wlln_fq1_iInter (μ := μ3) (fun n G ↦ (G.2.1, G.2.2.2.2.2)) (fun n ↦ by
        dsimp [μ3]; rw [gaussianDual3Measure_def]; exact ((MeasurePreserving.id _).prod
          (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd))).comp
          measurePreserving_snd) hm2_top (fun p : Idx ↦ gridGamma δg p.2.2.2.1) γ₂Map
        (fun p ↦ gridGamma_pos hδg p.2.2.2.1) hden2_pos (by positivity : 0 < tol2)
    · exact wlln_fq2_iInter (μ := μ3) (fun n G ↦ G.2.2.1) hmp_g3 hm3_top ν1Map tol3 hν1_nn
        fun p ↦ by have := gridGamma_pos hδg p.2.2.2.2; dsimp [tol3]; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_measureReal_iInter_one μ3 S_ev
    (fun i ↦ (hS_ev i).1) (fun i ↦ (hS_ev i).2)) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_regime3_pos hα₁ hα₂ hα₃ hprop,
    hm1_top.eventually_ge_atTop ((R₁ / δ₁) ^ 2), hm2_top.eventually_ge_atTop ((R₂ / δ₂) ^ 2),
    (hm1_div.eventually (gt_mem_nhds (lt_add_one α₁))).mono fun _ h ↦ h.le,
    (hm2_div.eventually (gt_mem_nhds (lt_add_one α₂))).mono fun _ h ↦ h.le,
    (hm3_div.eventually (gt_mem_nhds (lt_add_one α₃))).mono fun _ h ↦ h.le,
    eventually_abs_div_sub_mul_le (by positivity : (0 : ℝ) < φ / 96) hm1_div
      (fun p : Idx ↦ fq1 (gridGamma δg p.2.2.1) (γ₁Map p)),
    eventually_abs_div_sub_mul_le (by positivity : (0 : ℝ) < φ / 96) hm2_div
      (fun p : Idx ↦ R₁ * fq1 (gridGamma δg p.2.2.2.1) (γ₂Map p)),
    eventually_abs_div_sub_mul_le (by positivity : (0 : ℝ) < φ / 96) hm3_div (fun p : Idx ↦
      (rGrid₂ p.2.1 ^ 2 / (4 * gridGamma δg p.2.2.2.2)) * fq2 (ν1Map p) + νMap p)]
    with n ⟨hn1, hm1p, hm2p, hm3p⟩ hm1b hm2b hm1u hm2u hm3u hdiff1 hdiff2 hdiff3
  have : NeZero (m n 0) := ⟨(hm0 n).symm ▸ Nat.pos_iff_ne_zero.mp hn1⟩
  have : NeZero (m n 1) := ⟨hm1p.ne'⟩; have : NeZero (m n 2) := ⟨hm2p.ne'⟩
  have : NeZero (m n 3) := ⟨hm3p.ne'⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hm0_cast : (m n 0 : ℝ) = n := by rw [hm0 n]
  refine measureReal_mono fun G hG ↦ ?_; have hG' := Set.mem_iInter.mp hG
  have hG_h1 := hG' 0; have hG_h2 := hG' 1; have hG_g2 := hG' 2; have hG_h3 := hG' 3
  have hG_g3 := hG' 4; have hG_fq1 := Set.mem_iInter.mp (hG' 5)
  have hG_fq2 := Set.mem_iInter.mp (hG' 6); have hG_fq3 := Set.mem_iInter.mp (hG' 7)
  simp only [S_ev, Set.mem_ofPred_eq] at hG_h1 hG_h2 hG_g2 hG_h3 hG_g3 hG_fq1 hG_fq2 hG_fq3 ⊢
  have h_h1_norm : euclNorm G.2.2.2.1 ≤ (1 + ε₁) * √(n : ℝ) := by
    have h1 := (abs_lt.mp hG_h1).2; rw [hm0_cast, sub_lt_iff_lt_add, div_lt_iff₀ hn_pos] at h1
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by
      rw [euclNorm_sq, mul_pow, Real.sq_sqrt hn_pos.le]
      exact h1.le.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hε₁]) hn_pos.le))
  have h_h2_norm := euclNorm_le_sqrt_two_add_one hn_pos (Nat.cast_pos.mpr hm1p) hm1u hG_h2
  have h_h3_norm := euclNorm_le_sqrt_two_add_one hn_pos (Nat.cast_pos.mpr hm2p) hm2u hG_h3
  rw [fRd3Ball_eq_sInf_norm]
  refine (mul_le_mul_of_nonneg_left (?_ : (φ / 2) * √(n : ℝ) ≤ _)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq' (by rw [hm0_cast]; field_simp [hsn_pos.ne'])
  refine le_csInf ⟨_, 0, 0, 0, by rw [euclNorm_zero]; positivity,
    by rw [euclNorm_zero]; positivity, by rw [euclNorm_zero]; positivity,
    fInj_zero_lt_zero mode (m n 0) (m n 3), rfl⟩ ?_
  rintro v ⟨z, t, t₁, hz, ht, _, hfi, rfl⟩; rw [hm0 n] at hz ht
  obtain ⟨k₁, z', _, hkr₁_le, _, hz'_rv, hz'_diff, hrv_z⟩ := exists_grid_relu_norm_perturbation
    (R := R₁) (δ := δ₁) (s := √(n : ℝ)) hsn_pos hδ₁ h2δ₁ hm1b z hz
  obtain ⟨k₂, t', _, hkr₂_le, _, ht'_rv, ht'_diff, hrv_t⟩ := exists_grid_relu_norm_perturbation
    (R := R₂) (δ := δ₂) (s := (n : ℝ)) hn_pos hδ₂ h2δ₂ hm2b t ht
  let r₁ := rGrid₁ k₁; let r₂ := rGrid₂ k₂
  have hsn_sq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le
  let v' := euclNorm (fun i ↦ G.1 i - z' i) - euclNorm G.2.2.2.1 + (√(n : ℝ))⁻¹ * euclNorm
    (fun j ↦ (r₁ * √(n : ℝ)) * G.2.1 j - t' j) + (n : ℝ)⁻¹ * euclNorm (fun k ↦ (r₂ * (n : ℝ)) *
    G.2.2.1 k - t₁ k) + (√(n : ℝ))⁻¹ * (∑ i, relu (z' i) * G.2.2.2.2.1 i) +
    (n : ℝ)⁻¹ * (∑ j, relu (t' j) * G.2.2.2.2.2 j)
  have hslice_ge : (5 * φ / 8) * √(n : ℝ) ≤ v' := by
    let u₁ := euclNorm (fun i ↦ G.1 i - z' i) / √(n : ℝ)
    let u₂ := ((√(n : ℝ))⁻¹ * euclNorm (fun j ↦ (r₁ * √(n : ℝ)) * G.2.1 j - t' j)) /
      (r₁ * √(n : ℝ))
    let u₃ := ((n : ℝ)⁻¹ * euclNorm (fun k ↦ (r₂ * (n : ℝ)) * G.2.2.1 k - t₁ k)) / √(n : ℝ)
    by_cases hu_box : u₁ ≤ M ∧ u₂ ≤ M ∧ u₃ ≤ M
    · obtain ⟨j₁, hj₁⟩ := exists_gridGamma_secant_le hδg
        (div_nonneg (euclNorm_nonneg _) hsn_pos.le) (hu_box.1.trans hM_le)
      obtain ⟨j₂, hj₂⟩ := exists_gridGamma_secant_le hδg (div_nonneg (mul_nonneg (inv_nonneg.mpr
        hsn_pos.le) (euclNorm_nonneg _)) (mul_pos (hr₁_pos k₁) hsn_pos).le)
        (hu_box.2.1.trans hM_le)
      obtain ⟨j₃, hj₃⟩ := exists_gridGamma_secant_le hδg (div_nonneg (mul_nonneg (inv_nonneg.mpr
        hn_pos.le) (euclNorm_nonneg _)) hsn_pos.le) (hu_box.2.2.trans hM_le)
      let p : Idx := (k₁, k₂, j₁, j₂, j₃)
      have hsum1_err := by
        simpa only [one_mul] using fq1_ratio_err ((m n 1 : ℝ) / (n : ℝ))
          (by positivity : 0 < α₁ + 1) zero_lt_one zero_le_one le_rfl (by positivity)
          (by linarith only [hm1u]) (hG_fq1 p) (by simpa only [one_mul] using hdiff1 p)
      have hsum2_err := fq1_ratio_err ((m n 2 : ℝ) / (n : ℝ))
        (by positivity : 0 < R₁ * (α₂ + 1) + 1) hR₁_pos (hr₁_pos k₁).le hkr₁_le (by positivity)
        (by linarith only [mul_le_mul hkr₁_le hm2u (by positivity) hR₁_pos.le])
        (hG_fq2 p) (hdiff2 p)
      have hg3 := gridGamma_pos hδg j₃
      have hc2_nn : 0 ≤ r₂ ^ 2 / (4 * gridGamma δg j₃) := by positivity
      have hsum3_err := affine_ratio_error (ratio := (m n 3 : ℝ) / (n : ℝ))
        (B := (α₃ + 1) * (r₂ ^ 2 / (4 * gridGamma δg j₃)) + 1)
        (C := r₂ ^ 2 / (4 * gridGamma δg j₃)) (T := 2 * (mode.threshold 1 : ℝ)) (by positivity)
        (by positivity) (by linarith only [mul_le_mul_of_nonneg_right hm3u hc2_nn])
        (hG_fq3 p) (hdiff3 p)
      exact (mul_le_mul_of_nonneg_right (by linarith only [hpos]) hsn_pos.le).trans
        (rdt3_cell_box_lower mode n hn_pos hm0_cast (Nat.cast_pos.mpr hm1p)
          (Nat.cast_pos.mpr hm2p) (Nat.cast_pos.mpr hm3p) G z' t' t₁ (hr₁_pos k₁) hkr₁_le
          (hr₂_pos k₂) (gridGamma_pos hδg j₁) (gridGamma_pos hδg j₂) hg3
          (hν_nn p) (hden1_pos p) (hden2_pos p) rfl rfl hδg.le hz'_rv ht'_rv hfi hj₁ hj₂ hj₃
          h_h1_norm hsum1_err hsum2_err hsum3_err (hkern_ge p))
    · have hu_gt : M₀ * √(n : ℝ) < euclNorm (fun i ↦ G.1 i - z' i) + (√(n : ℝ))⁻¹ *
          euclNorm (fun j ↦ (r₁ * √(n : ℝ)) * G.2.1 j - t' j) + (n : ℝ)⁻¹ * euclNorm (fun k ↦
          (r₂ * (n : ℝ)) * G.2.2.1 k - t₁ k) := by
        have h1_nn := euclNorm_nonneg (fun i ↦ G.1 i - z' i)
        have h2_nn := mul_nonneg (inv_nonneg.mpr hsn_pos.le)
          (euclNorm_nonneg (fun j ↦ (r₁ * √(n : ℝ)) * G.2.1 j - t' j))
        have h3_nn := mul_nonneg (inv_nonneg.mpr hn_pos.le)
          (euclNorm_nonneg (fun k ↦ (r₂ * (n : ℝ)) * G.2.2.1 k - t₁ k))
        by_cases hu1 : u₁ ≤ M
        · by_cases hu2 : u₂ ≤ M
          · linarith only [h1_nn, h2_nn, (lt_div_iff₀ hsn_pos).mp ((le_max_left M₀
              (M₀ / δ₁)).trans_lt (not_le.mp fun h3 ↦ hu_box ⟨hu1, hu2, h3⟩))]
          · have hM0_r : M₀ ≤ r₁ * M := ((mul_div_cancel₀ M₀ hδ₁.ne').symm.le.trans
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ₁.le)).trans
              (mul_le_mul_of_nonneg_right (hr₁_ge k₁) hM.le)
            linarith only [h1_nn, h3_nn, (lt_div_iff₀ (mul_pos (hr₁_pos k₁) hsn_pos)).mp
              (not_le.mp hu2), mul_le_mul_of_nonneg_right hM0_r hsn_pos.le,
              show M * (r₁ * √(n : ℝ)) = r₁ * M * √(n : ℝ) by ring]
        · linarith only [h2_nn, h3_nn, (lt_div_iff₀ hsn_pos).mp
            ((le_max_left M₀ (M₀ / δ₁)).trans_lt (not_le.mp hu1))]
      dsimp [v']; linarith only [hu_gt, h_h1_norm, neg_inv_mul_sum_relu_ge z' G.2.2.2.2.1
        hsn_pos hR₁_pos.le hkr₁_le hz'_rv h_h2_norm, neg_inv_mul_sum_relu_ge t' G.2.2.2.2.2
        hn_pos hR₂_pos.le hkr₂_le ht'_rv h_h3_norm, show M₀ * √(n : ℝ) = (1 + ε₁) * √(n : ℝ) +
        R₁ * Bh2 * √(n : ℝ) + R₂ * Bg2 * √(n : ℝ) + (5 * φ / 8) * √(n : ℝ) by dsimp [M₀]; ring]
  have hpert := rdt3_perturbation_gap G z z' t t' t₁ hsn_pos hδ₁.le hδ₂.le hz'_rv hz'_diff hrv_z
    (by rw [hsn_sq]; exact ht'_rv) (by rw [hsn_sq]; exact ht'_diff) (by rw [hsn_sq]; exact hrv_t)
    h_h2_norm (euclNorm_le_sqrt_two_add_one hn_pos (Nat.cast_pos.mpr hm2p) hm2u hG_g2) h_h3_norm
    (euclNorm_le_sqrt_two_add_one hn_pos (Nat.cast_pos.mpr hm3p) hm3u hG_g3)
  rw [hsn_sq] at hpert; rw [hm0_cast]; dsimp [v'] at hslice_ge hpert
  have herr_pert := mul_le_mul_of_nonneg_right (by linarith only [hδ₁_err, hδ₂_err] :
    Cpert1 * δ₁ + Cpert2 * δ₂ ≤ φ / 16) hsn_pos.le
  have hgap : (φ / 2) * √(n : ℝ) + (φ / 16) * √(n : ℝ) < (5 * φ / 8) * √(n : ℝ) := by
    rw [← add_mul]; exact mul_lt_mul_of_pos_right (by linarith only [hpos]) hsn_pos
  linarith only [hslice_ge, hpert, herr_pert, hgap]

/-! ### Part 3: Unconditional 3-Layer Primal Probability & Injectivity Transfer -/

public section

/-- **3-layer plain RDT primal probability implication (`(eq:3layhrd16)`–`(eq:3layhrd17)`):**
if `0 < rdtObjective3 mode α₁ α₂ α₃` (with zero convergence or inner-supremum boundedness
assumptions), then `ℙ(0 < fRp3 mode A₁ A₂ A₃) → 1` along any proportional regime `m` with
expansion ratios `(1, α₁, α₂, α₃)`. -/
theorem tendsto_measureReal_fRp3_pos_of_rdtObjective3_pos (mode : InjectivityMode)
    {α₁ α₂ α₃ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) {m : ℕ → Fin 4 → ℕ}
    (hprop : IsProportionalRegime m ![1, α₁, α₂, α₃]) (hpos : 0 < rdtObjective3 mode α₁ α₂ α₃) :
    Tendsto (fun n ↦ ((stdGaussianMatrix (m n 1) (m n 0)).prod
        ((stdGaussianMatrix (m n 2) (m n 1)).prod (stdGaussianMatrix (m n 3) (m n 2)))).real
      {A | 0 < fRp3 mode A.1 A.2.1 A.2.2}) atTop (nhds 1) := by
  let φ := rdtObjective3 mode α₁ α₂ α₃; let R₁ := 2 * (√α₁ + 1) + 1
  let R₂ := 2 * R₁ * (√α₂ + √α₁) + 1; let R₃ := 2 * R₂ * (√α₃ + √α₂) + 1
  have hR₁_nn : 0 ≤ R₁ := by dsimp [R₁]; positivity
  have hR₂_nn : 0 ≤ R₂ := by dsimp [R₂]; positivity
  have hR₃_nn : 0 ≤ R₃ := by dsimp [R₃]; positivity
  let V := 2 + 2 * R₁ ^ 2 + 2 * R₂ ^ 2; have hV : 0 < V := by positivity
  obtain ⟨hm0, _, _⟩ := (isProportionalRegime_iff m ![1, α₁, α₂, α₃]).mp hprop
  have hev := eventually_regime3_pos hα₁ hα₂ hα₃ hprop
  let a := (φ / 8) ^ 2 / (2 * V); have ha : 0 < a := by positivity
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_natCast_atTop_atTop)
  have hconc_lim : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-a * (n : ℝ))) atTop (nhds 0) := by
    simpa using hexp_lim.const_mul 2
  have hmean_ev : ∀ᶠ n : ℕ in atTop, φ / 4 + φ / 8 ≤
      ∫ G, fRd3Ball mode R₁ R₂ R₃ G ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3) := by
    filter_upwards [hev, (tendsto_measureReal_fRd3Ball_ge_half_of_rdtObjective3_pos mode hα₁ hα₂
      hα₃ hprop hpos).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hconc_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n ⟨hn1, hm1p, hm2p, hm3p⟩ hP_dual hP_conc
    have : NeZero (m n 0) := ⟨(hm0 n).symm ▸ by omega⟩; have : NeZero (m n 1) := ⟨hm1p.ne'⟩
    have : NeZero (m n 2) := ⟨hm2p.ne'⟩; have : NeZero (m n 3) := ⟨hm3p.ne'⟩
    let μ := gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3)
    have hconc := measureReal_abs_fRd3Ball_sub_integral_ge_le mode hR₁_nn hR₂_nn hR₃_nn
      (m n 0) (m n 1) (m n 2) (m n 3) (ε := φ / 8) (by positivity)
    conv_rhs at hconc => rw [hm0 n]
    obtain ⟨G₀, hG₀_A, hG₀_nB⟩ : ∃ G₀, φ / 2 ≤ fRd3Ball mode R₁ R₂ R₃ G₀ ∧ ¬(φ / 8 ≤
        |fRd3Ball mode R₁ R₂ R₃ G₀ - ∫ G', fRd3Ball mode R₁ R₂ R₃ G' ∂μ|) := by
      by_contra! hsub
      have h1 : μ.real {G | φ / 2 ≤ fRd3Ball mode R₁ R₂ R₃ G} ≤ μ.real {G | φ / 8 ≤
          |fRd3Ball mode R₁ R₂ R₃ G - ∫ G', fRd3Ball mode R₁ R₂ R₃ G' ∂μ|} :=
        measureReal_mono fun G hG ↦ hsub G hG
      rw [show -((n : ℝ) * (φ / 8) ^ 2 / (2 * V)) = -a * (n : ℝ) by dsimp [a]; ring] at hconc
      linarith [h1.trans hconc]
    linarith [(abs_lt.mp (not_le.mp hG₀_nB)).2]
  let νA := fun n ↦ (stdGaussianMatrix (m n 1) (m n 0)).prod
    ((stdGaussianMatrix (m n 2) (m n 1)).prod (stdGaussianMatrix (m n 3) (m n 2)))
  have hball : Tendsto (fun n ↦ (νA n).real
      {A | φ / 8 < fRp3Ball mode R₁ R₂ R₃ A.1 A.2.1 A.2.2}) atTop (nhds 1) := by
    refine tendsto_measureReal_one_of_one_sub_le νA (fun n ↦ {A | φ / 8 < fRp3Ball mode R₁ R₂ R₃
      A.1 A.2.1 A.2.2}) (fun n ↦ (V / (φ / 8) ^ 2) * Real.exp (-a * (n : ℝ)))
      (by simpa using hexp_lim.const_mul (V / (φ / 8) ^ 2)) ?_
    filter_upwards [hev, hmean_ev] with n ⟨hn1, hm1p, hm2p, hm3p⟩ hmean
    have : NeZero (m n 0) := ⟨(hm0 n).symm ▸ by omega⟩; have : NeZero (m n 1) := ⟨hm1p.ne'⟩
    have : NeZero (m n 2) := ⟨hm2p.ne'⟩; have : NeZero (m n 3) := ⟨hm3p.ne'⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have htail := measureReal_fRp3Ball_le_sub_le mode hR₁_nn hR₂_nn hR₃_nn (m n 0) (m n 1) (m n 2)
      (m n 3) (φ / 4) (by positivity : 0 < φ / 8)
    have hint_flat : ∀ f : GaussianDual3 (m n 0) (m n 1) (m n 2) (m n 3) → ℝ,
        ∫ G, f G ∂gaussianDual3Measure (m n 0) (m n 1) (m n 2) (m n 3) = ∫ h, f (dual3OfFlat h)
          ∂Measure.pi fun _ : Dual3Idx (m n 0) (m n 1) (m n 2) (m n 3) ↦ gaussianReal 0 1 := by
      intro f; rw [← (measurePreserving_dual3MeasEquiv _ _ _ _).integral_comp' f]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by dsimp only; rw [dual3MeasEquiv_apply])
    let K : ℝ≥0 := ⟨√V / √(m n 0 : ℝ), by positivity⟩
    have hKpos : (0 : ℝ) < K := by
      change 0 < √V / √(m n 0 : ℝ); rw [hm0 n]
      exact div_pos (Real.sqrt_pos.mpr hV) (Real.sqrt_pos.mpr hn_pos)
    have hKsq : (K : ℝ) ^ 2 = V / (n : ℝ) := by
      change (√V / √(m n 0 : ℝ)) ^ 2 = V / (n : ℝ)
      rw [div_pow, Real.sq_sqrt hV.le, hm0 n, Real.sq_sqrt hn_pos.le]
    have hmgf := integral_max_zero_sub_le_of_lipschitzWith
      (lipschitzWith_fRd3Ball mode hR₁_nn hR₂_nn hR₃_nn (m n 0) (m n 1) (m n 2) (m n 3)) hKpos
      (by positivity : 0 < φ / 8) (by rwa [← hint_flat (fRd3Ball mode R₁ R₂ R₃)])
    rw [← hint_flat (fun G ↦ max 0 (φ / 4 - fRd3Ball mode R₁ R₂ R₃ G))] at hmgf
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (inv_le_one_of_one_le₀ (by exact_mod_cast hn1 : (1 : ℝ) ≤ n))
      (by positivity : 0 ≤ V / (φ / 8) ^ 2)) (Real.exp_nonneg (-a * (n : ℝ)))
    rw [one_mul] at hstep
    have hmgf_eq : (φ / 8)⁻¹ * ((K : ℝ) ^ 2 / (φ / 8) *
        Real.exp (-(φ / 8) ^ 2 / (2 * (K : ℝ) ^ 2))) =
        (n : ℝ)⁻¹ * (V / (φ / 8) ^ 2) * Real.exp (-a * (n : ℝ)) := by
      rw [hKsq, show -(φ / 8) ^ 2 / (2 * (V / (n : ℝ))) = -a * (n : ℝ) by
        dsimp [a]; field_simp [hn_pos.ne', hV.ne']]
      field_simp [hn_pos.ne', (show φ / 8 ≠ 0 by positivity)]
    have hcompl_eq := probReal_compl_eq_one_sub (μ := νA n) (s := {A | fRp3Ball mode R₁ R₂ R₃ A.1
        A.2.1 A.2.2 ≤ φ / 8}) (measurableSet_le (measurable_fRp3Ball mode hR₁_nn hR₂_nn hR₃_nn
      (m n 0) (m n 1) (m n 2) (m n 3)) measurable_const)
    simp only [Set.compl_ofPred, not_le] at hcompl_eq
    linarith [((show φ / 4 - φ / 8 = φ / 8 by ring) ▸ htail).trans
      (((mul_le_mul_of_nonneg_left hmgf (inv_nonneg.mpr (by positivity : 0 ≤ φ / 8))).trans_eq
        hmgf_eq).trans hstep)]
  exact tendsto_measureReal_fRp3_pos_of_ball mode (by positivity : 0 < φ / 8) hα₁ hα₂ hα₃
    (by dsimp [R₁]; linarith) (by dsimp [R₂]; linarith) (by dsimp [R₃]; linarith) hprop hball

/-- **Unconditional 3-layer plain RDT saddle-point injectivity theorem
(`(eq:3layhrd16)`–`(eq:3layhrd17)`):** if `0 < rdtObjective3 mode α₁ α₂ α₃` (with zero external
convergence or inner-supremum boundedness assumptions) and the 2-layer prefix is typically
injective in `mode`, then the 3-layer Gaussian ReLU network is typically injective in `mode`. -/
theorem isTypicallyInjectiveByMode_three_of_rdtObjective3_pos (mode : InjectivityMode)
    {α₁ α₂ α₃ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) {m : ℕ → Fin 4 → ℕ}
    (hprop : IsProportionalRegime m ![1, α₁, α₂, α₃])
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hpos : 0 < rdtObjective3 mode α₁ α₂ α₃) : IsTypicallyInjectiveByMode mode m := by
  obtain ⟨hm0, _, _⟩ := (isProportionalRegime_iff m ![1, α₁, α₂, α₃]).mp hprop
  refine isTypicallyInjectiveByMode_three_of_fRp3_pos mode hm0 hPrev
    ((tendsto_measureReal_fRp3_pos_of_rdtObjective3_pos mode hα₁ hα₂ hα₃ hprop hpos).congr' ?_)
  filter_upwards [eventually_regime3_pos hα₁ hα₂ hα₃ hprop] with n ⟨hn1, hm1p, hm2p, hm3p⟩
  have : NeZero (m n 0) := ⟨(hm0 n).symm ▸ by omega⟩; have : NeZero (m n 1) := ⟨hm1p.ne'⟩
  have : NeZero (m n 2) := ⟨hm2p.ne'⟩; have : NeZero (m n 3) := ⟨hm3p.ne'⟩
  exact (measurePreserving_three_matrixChainMeasure (m n)).measureReal_preimage
    (measurableSet_fRp3_pos mode (m n 0) (m n 1) (m n 2) (m n 3)).nullMeasurableSet |>.symm

end

end Papers.arxiv_2412_19677
