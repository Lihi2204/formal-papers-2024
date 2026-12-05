module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13697.Dichotomies
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Admissibility Banach Spaces, Difference Equation, and Closed Graph Solution Operator

Formalizes the trajectory Banach spaces $\mathcal{Y}(\tilde{\Omega})$,
$\mathcal{Y}^0(\tilde{\Omega})$, and $\mathcal{Y}_C^\Pi(\tilde{\Omega})$, the admissibility
difference equation, `IsAdmissible`, the bounded linear solution operator
$\mathcal{T} : \mathcal{Y}^0(\tilde{\Omega}) \to \mathcal{Y}_C^\Pi(\tilde{\Omega})$ via the Closed
Graph Theorem (Lemma 3.2), and measurable base-set localization in Section 3 of `arXiv:2410.13697`,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_13697.AdmissSpace`, `Papers.arxiv_2410_13697.admissZeroSubspace`,
  `Papers.arxiv_2410_13697.AdmissZeroSpace`, `Papers.arxiv_2410_13697.AdmissWeightedSpace`.
- `Papers.arxiv_2410_13697.SolvesAdmissEq`, `Papers.arxiv_2410_13697.IsAdmissible`,
  `Papers.arxiv_2410_13697.admissSolutionOp`, `Papers.arxiv_2410_13697.indicatorZero`,
  `Papers.arxiv_2410_13697.indicatorWeighted`,
  `Papers.arxiv_2410_13697.admissSolutionOp_indicator`.

## Source correspondence

- `main.tex`, lines 629--641, 649--652, 747--775:
  `AdmissSpace`, `AdmissZeroSpace`, `AdmissWeightedSpace`, `SolvesAdmissEq`, `admissSolutionOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set TopologicalSpace Dynamics
open scoped Topology

/-- On a second-countable Borel normed space `X`, strong measurability of a trajectory on
`(ℕ × ↥s) × ℕ` coincides with Borel measurability. -/
theorem stronglyMeasurable_admiss_iff_measurable {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {s : Set Ω} {f : ℕ → ↥s → ℕ → X} :
    StronglyMeasurable (fun q : (ℕ × ↥s) × ℕ ↦ f q.1.1 q.1.2 q.2) ↔
      Measurable (fun q : (ℕ × ↥s) × ℕ ↦ f q.1.1 q.1.2 q.2) :=
  stronglyMeasurable_iff_measurable

private lemma norm_smul_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] [Norm E]
    (h0 : ∀ v : E, 0 ≤ ‖v‖) (hle : ∀ (a : ℝ) (v : E), ‖a • v‖ ≤ ‖a‖ * ‖v‖) (a : ℝ) (v : E) :
    ‖a • v‖ = ‖a‖ * ‖v‖ := by
  refine le_antisymm (hle a v) ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp [h0]
  · calc ‖a‖ * ‖v‖ = ‖a‖ * ‖a⁻¹ • (a • v)‖ := by rw [inv_smul_smul₀ ha]
      _ ≤ ‖a‖ * (‖a⁻¹‖ * ‖a • v‖) := mul_le_mul_of_nonneg_left (hle _ _) (_root_.norm_nonneg a)
      _ = ‖a • v‖ := by rw [norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr ha)]

section AdmissSpaceSection
variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {θ : ℤ → Ω → Ω} {s : Set Ω}

private abbrev wVal (hs : IsZActionInvariant θ s) (N : RandomNorm ℝ Ω X) (C : ℕ → ↥s → ℝ)
    (ℓ : ℕ) (ω : ↥s) (n : ℕ) (v : X) : ℝ :=
  C ℓ ω * N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 v

private lemma exists_tendsto_weighted_cauchy [CompleteSpace X] (hs : IsZActionInvariant θ s)
    (N : RandomNorm ℝ Ω X) {C : ℕ → ↥s → ℝ} (hC : ∀ ℓ ω, 0 < C ℓ ω) {u : ℕ → ℕ → ↥s → ℕ → X}
    (hu_sm : ∀ k, StronglyMeasurable fun q : (ℕ × ↥s) × ℕ ↦ u k q.1.1 q.1.2 q.2)
    (hu0_bdd : ∃ B : ℝ, ∀ ℓ ω n, wVal hs N C ℓ ω n (u 0 ℓ ω n) ≤ B)
    {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k) (hb_lim : Tendsto b atTop (𝓝 0))
    (hb_cau : ∀ m n k, k ≤ m → k ≤ n → ∀ ℓ ω j, wVal hs N C ℓ ω j (u m ℓ ω j - u n ℓ ω j) ≤ b k) :
    ∃ F : ℕ → ↥s → ℕ → X, (StronglyMeasurable fun q : (ℕ × ↥s) × ℕ ↦ F q.1.1 q.1.2 q.2) ∧
      (∀ ℓ ω n, Tendsto (fun k ↦ u k ℓ ω n) atTop (𝓝 (F ℓ ω n))) ∧
      (∃ B : ℝ, ∀ ℓ ω n, wVal hs N C ℓ ω n (F ℓ ω n) ≤ B) ∧
      ∀ k ℓ ω n, wVal hs N C ℓ ω n (F ℓ ω n - u k ℓ ω n) ≤ b k := by
  have hpt_cau : ∀ q : (ℕ × ↥s) × ℕ, CauchySeq fun k ↦ u k q.1.1 q.1.2 q.2 := fun q ↦ by
    obtain ⟨c, hc, _, _, hbounds⟩ :=
      N.equiv_bounds (q.1.1 + q.2) (zActionRestrict hs (q.2 : ℤ) q.1.2).1
    have hCc : 0 < C q.1.1 q.1.2 * c := mul_pos (hC q.1.1 q.1.2) hc
    refine cauchySeq_iff_le_tendsto_0.mpr ⟨fun k ↦ b k / (C q.1.1 q.1.2 * c),
      fun k ↦ div_nonneg (hb0 k) hCc.le, fun m n k hm hn ↦ ?_,
      by simpa [zero_div] using hb_lim.div_const (C q.1.1 q.1.2 * c)⟩
    rw [dist_eq_norm, le_div_iff₀' hCc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hbounds _).1 (hC q.1.1 q.1.2).le).trans
      (hb_cau m n k hm hn q.1.1 q.1.2 q.2)
  choose G hG using fun q ↦ cauchySeq_tendsto_of_complete (hpt_cau q)
  have hdiff : ∀ k ℓ ω n, wVal hs N C ℓ ω n (G ((ℓ, ω), n) - u k ℓ ω n) ≤ b k := fun k ℓ ω n ↦
    le_of_tendsto ((((N.continuous_apply _ _).tendsto _).comp
      ((hG ((ℓ, ω), n)).sub tendsto_const_nhds)).const_mul (C ℓ ω))
      (eventually_atTop.mpr ⟨k, fun j hj ↦ hb_cau j k k hj le_rfl ℓ ω n⟩)
  obtain ⟨B₀, hB₀⟩ := hu0_bdd
  refine ⟨fun ℓ ω n ↦ G ((ℓ, ω), n),
    stronglyMeasurable_of_tendsto atTop hu_sm (tendsto_pi_nhds.mpr hG),
    fun ℓ ω n ↦ hG ((ℓ, ω), n), ⟨b 0 + B₀, fun ℓ ω n ↦ ?_⟩, hdiff⟩
  have hsplit : G ((ℓ, ω), n) = (G ((ℓ, ω), n) - u 0 ℓ ω n) + u 0 ℓ ω n := by abel
  dsimp only [wVal]; rw [hsplit]
  exact ((mul_le_mul_of_nonneg_left (N.add_le _ _ _ _) (hC ℓ ω).le).trans_eq
    (mul_add _ _ _)).trans (add_le_add (hdiff 0 ℓ ω n) (hB₀ ℓ ω n))

/-! ### Unweighted admissibility Banach space `AdmissSpace` (`main.tex` lines 629--633) -/

/-- Unweighted admissibility Banach space `𝒴(Ω̃)` of strongly measurable bounded trajectories. -/
structure AdmissSpace (hs : IsZActionInvariant θ s) (N : RandomNorm ℝ Ω X) where
  /-- Underlying trajectory map `ℕ → ↥s → ℕ → X`. -/
  toFun : ℕ → ↥s → ℕ → X
  /-- Joint strong measurability of `((ℓ, ω), n) ↦ toFun ℓ ω n`. -/
  stronglyMeasurable_toFun : StronglyMeasurable fun q : (ℕ × ↥s) × ℕ ↦ toFun q.1.1 q.1.2 q.2
  /-- Uniform boundedness in the shifted random norm `N (ℓ + n) (θ^n ω)`. -/
  bdd_toFun : ∃ B : ℝ, ∀ (ℓ : ℕ) (ω : ↥s) (n : ℕ),
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (toFun ℓ ω n) ≤ B

namespace AdmissSpace
variable {hs : IsZActionInvariant θ s} {N : RandomNorm ℝ Ω X}

/-- Function coercion from `AdmissSpace hs N` to trajectories `ℕ → ↥s → ℕ → X`. -/
instance instCoeFun : CoeFun (AdmissSpace hs N) (fun _ ↦ ℕ → ↥s → ℕ → X) := ⟨AdmissSpace.toFun⟩

@[simp] theorem mk_apply (f : ℕ → ↥s → ℕ → X)
    (hm : StronglyMeasurable fun q : (ℕ × ↥s) × ℕ ↦ f q.1.1 q.1.2 q.2)
    (hb : ∃ B : ℝ, ∀ ℓ ω n, N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (f ℓ ω n) ≤ B) (ℓ ω n) :
    (AdmissSpace.mk f hm hb : AdmissSpace hs N) ℓ ω n = f ℓ ω n := by rfl

/-- Pointwise extensionality for `AdmissSpace hs N`. -/
@[ext] theorem ext {y₁ y₂ : AdmissSpace hs N} (h : ∀ ℓ ω n, y₁ ℓ ω n = y₂ ℓ ω n) : y₁ = y₂ := by
  cases y₁; cases y₂; congr; funext ℓ ω n; exact h ℓ ω n

/-- Supremum norm on `AdmissSpace hs N`. -/
noncomputable instance instNorm : Norm (AdmissSpace hs N) where
  norm y := sSup (Set.range fun q : (ℕ × ↥s) × ℕ ↦
    N (q.1.1 + q.2) (zActionRestrict hs (q.2 : ℤ) q.1.2).1 (y q.1.1 q.1.2 q.2))

lemma norm_nonneg (y : AdmissSpace hs N) : 0 ≤ ‖y‖ :=
  Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ N.nonneg _ _ _)

/-- Every pointwise random norm `N (ℓ + n) (θ^n ω) (y ℓ ω n)` is bounded by `‖y‖`. -/
theorem pointwise_norm_le (y : AdmissSpace hs N) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (y ℓ ω n) ≤ ‖y‖ :=
  let ⟨B, hB⟩ := y.bdd_toFun
  le_csSup ⟨B, Set.forall_mem_range.mpr fun q ↦ hB q.1.1 q.1.2 q.2⟩ ⟨((ℓ, ω), n), rfl⟩

/-- Characterization of `‖y‖ ≤ B` for `0 ≤ B` by pointwise random-norm bounds. -/
theorem norm_le_iff {y : AdmissSpace hs N} {B : ℝ} (hB : 0 ≤ B) :
    ‖y‖ ≤ B ↔ ∀ ℓ ω n, N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (y ℓ ω n) ≤ B :=
  ⟨fun h ℓ ω n ↦ (y.pointwise_norm_le ℓ ω n).trans h,
    fun h ↦ Real.sSup_le (Set.forall_mem_range.mpr fun q ↦ h q.1.1 q.1.2 q.2) hB⟩

/-- Zero trajectory in `AdmissSpace hs N`. -/
instance instZero : Zero (AdmissSpace hs N) where
  zero := ⟨fun _ _ _ ↦ 0, stronglyMeasurable_const, ⟨0, fun _ _ _ ↦ by simp⟩⟩

/-- Pointwise negation on `AdmissSpace hs N`. -/
instance instNeg : Neg (AdmissSpace hs N) where
  neg y := ⟨fun ℓ ω n ↦ -y ℓ ω n, y.stronglyMeasurable_toFun.neg,
    ⟨‖y‖, fun ℓ ω n ↦ by rw [N.norm_neg]; exact y.pointwise_norm_le ℓ ω n⟩⟩

/-- Pointwise real scalar multiplication on `AdmissSpace hs N`. -/
instance instSMul : SMul ℝ (AdmissSpace hs N) where
  smul a y := ⟨fun ℓ ω n ↦ a • y ℓ ω n, y.stronglyMeasurable_toFun.const_smul a,
    ⟨‖a‖ * ‖y‖, fun ℓ ω n ↦ by
      rw [N.map_smul]; exact mul_le_mul_of_nonneg_left (y.pointwise_norm_le ℓ ω n) (abs_nonneg a)⟩⟩

/-- Pointwise addition on `AdmissSpace hs N`. -/
instance instAdd : Add (AdmissSpace hs N) where
  add y₁ y₂ := ⟨fun ℓ ω n ↦ y₁ ℓ ω n + y₂ ℓ ω n,
    y₁.stronglyMeasurable_toFun.add y₂.stronglyMeasurable_toFun, ⟨‖y₁‖ + ‖y₂‖, fun ℓ ω n ↦
      (N.add_le _ _ _ _).trans (add_le_add (y₁.pointwise_norm_le ℓ ω n)
        (y₂.pointwise_norm_le ℓ ω n))⟩⟩

/-- Pointwise subtraction on `AdmissSpace hs N`. -/
instance instSub : Sub (AdmissSpace hs N) where
  sub y₁ y₂ := ⟨fun ℓ ω n ↦ y₁ ℓ ω n - y₂ ℓ ω n,
    y₁.stronglyMeasurable_toFun.sub y₂.stronglyMeasurable_toFun, ⟨‖y₁‖ + ‖y₂‖, fun ℓ ω n ↦
      (N.sub_le _ _ _ _).trans (add_le_add (y₁.pointwise_norm_le ℓ ω n)
        (y₂.pointwise_norm_le ℓ ω n))⟩⟩

@[simp, grind =] theorem zero_apply (ℓ ω n) : (0 : AdmissSpace hs N) ℓ ω n = 0 := by rfl
@[simp, grind =] theorem neg_apply (y : AdmissSpace hs N) (ℓ ω n) : (-y) ℓ ω n = -y ℓ ω n := by rfl
@[simp, grind =] theorem smul_apply (a : ℝ) (y : AdmissSpace hs N) (ℓ ω n) :
    (a • y) ℓ ω n = a • y ℓ ω n := by rfl
@[simp, grind =] theorem add_apply (y₁ y₂ : AdmissSpace hs N) (ℓ ω n) :
    (y₁ + y₂) ℓ ω n = y₁ ℓ ω n + y₂ ℓ ω n := by rfl
@[simp, grind =] theorem sub_apply (y₁ y₂ : AdmissSpace hs N) (ℓ ω n) :
    (y₁ - y₂) ℓ ω n = y₁ ℓ ω n - y₂ ℓ ω n := by rfl

/-- Additive commutative group structure on `AdmissSpace hs N`. -/
instance instAddCommGroup : AddCommGroup (AdmissSpace hs N) :=
  { add_assoc := fun _ _ _ ↦ by ext; exact add_assoc _ _ _, zero_add := fun _ ↦ by ext; simp,
    add_zero := fun _ ↦ by ext; simp, neg_add_cancel := fun _ ↦ by ext; simp,
    add_comm := fun _ _ ↦ by ext; exact add_comm _ _, nsmul := nsmulRec, zsmul := zsmulRec,
    sub_eq_add_neg := fun _ _ ↦ by ext; exact sub_eq_add_neg _ _ }

/-- Real vector space structure on `AdmissSpace hs N`. -/
instance instModule : Module ℝ (AdmissSpace hs N) :=
  { one_smul := fun _ ↦ by ext; simp, zero_smul := fun _ ↦ by ext; simp,
    smul_zero := fun _ ↦ by ext; simp, smul_add := fun _ _ _ ↦ by ext; simp,
    add_smul := fun _ _ _ ↦ by ext; apply add_smul, mul_smul := fun _ _ _ ↦ by ext; apply mul_smul }

lemma normedSpaceCore : NormedSpace.Core ℝ (AdmissSpace hs N) where
  norm_nonneg := norm_nonneg
  norm_smul := norm_smul_of_le norm_nonneg fun a y ↦
    (norm_le_iff (mul_nonneg (_root_.norm_nonneg a) (norm_nonneg y))).mpr fun ℓ ω n ↦ by
      rw [smul_apply, N.map_smul]
      exact mul_le_mul_of_nonneg_left (y.pointwise_norm_le ℓ ω n) (_root_.norm_nonneg a)
  norm_triangle y₁ y₂ := (norm_le_iff (add_nonneg (norm_nonneg y₁) (norm_nonneg y₂))).mpr
    fun ℓ ω n ↦ (N.add_le _ _ _ _).trans (add_le_add (y₁.pointwise_norm_le ℓ ω n)
      (y₂.pointwise_norm_le ℓ ω n))
  norm_eq_zero_iff y := ⟨fun h0 ↦ ext fun ℓ ω n ↦ (N.eq_zero_iff _ _ _).mp
      (le_antisymm (h0 ▸ y.pointwise_norm_le ℓ ω n) (N.nonneg _ _ _)),
    fun h0 ↦ h0 ▸ le_antisymm ((norm_le_iff le_rfl).mpr fun _ _ _ ↦ by simp) (norm_nonneg 0)⟩

/-- Normed abelian group structure on `AdmissSpace hs N`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AdmissSpace hs N) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed space structure on `AdmissSpace hs N`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (AdmissSpace hs N) :=
  NormedSpace.ofCore normedSpaceCore

/-- Coordinate evaluation `y ↦ y ℓ ω n` on `AdmissSpace hs N` is continuous. -/
theorem continuous_eval (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    Continuous (fun y : AdmissSpace hs N ↦ y ℓ ω n) := by
  obtain ⟨c, hc, _, _, hbounds⟩ := N.equiv_bounds (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1
  refine Metric.continuous_iff.mpr fun y ε hε ↦ ⟨c * ε, mul_pos hc hε, fun z hz ↦ ?_⟩
  rw [dist_eq_norm] at hz ⊢
  exact lt_of_mul_lt_mul_left
    (((hbounds (z ℓ ω n - y ℓ ω n)).1.trans ((z - y).pointwise_norm_le ℓ ω n)).trans_lt hz) hc.le

/-- Convergence in `AdmissSpace hs N` implies pointwise convergence at every coordinate
`(ℓ, ω, n)`. -/
theorem tendsto_eval {ι : Type*} {l : Filter ι} {u : ι → AdmissSpace hs N} {y : AdmissSpace hs N}
    (hu : Tendsto u l (𝓝 y)) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    Tendsto (fun i ↦ u i ℓ ω n) l (𝓝 (y ℓ ω n)) :=
  ((continuous_eval (hs := hs) (N := N) ℓ ω n).tendsto y).comp hu

/-- Completeness of `AdmissSpace hs N` when the fiber space `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (AdmissSpace hs N) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨b, hb0, hb_bound, hb_lim⟩ := cauchySeq_iff_le_tendsto_0.mp hu
  obtain ⟨F, hF_sm, _, hF_bdd, hF_diff⟩ :=
    exists_tendsto_weighted_cauchy hs N (C := fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)
      (fun k ↦ (u k).stronglyMeasurable_toFun)
      ⟨‖u 0‖, fun ℓ ω n ↦ by simpa [wVal] using (u 0).pointwise_norm_le ℓ ω n⟩ hb0 hb_lim
      (fun m n k hm hn ℓ ω j ↦ by
        simpa [wVal, dist_eq_norm] using ((u m - u n).pointwise_norm_le ℓ ω j).trans
          ((dist_eq_norm (u m) (u n)).symm.trans_le (hb_bound m n k hm hn)))
  refine ⟨⟨F, hF_sm, let ⟨B, hB⟩ := hF_bdd; ⟨B, fun ℓ ω n ↦ by simpa [wVal] using hB ℓ ω n⟩⟩,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(tendsto_order.mp hb_lim).2 ε hε] with k hk
  rw [dist_eq_norm, norm_sub_rev]
  exact ((norm_le_iff (hb0 k)).mpr fun ℓ ω n ↦ by simpa [wVal] using hF_diff k ℓ ω n).trans_lt hk
end AdmissSpace

/-! ### Zero-initial-value admissibility Banach space `AdmissZeroSpace` (`main.tex` line 633) -/

/-- Submodule `𝒴^0(Ω̃) ≤ 𝒴(Ω̃)` of trajectories vanishing at `n = 0`. -/
def admissZeroSubspace (hs : IsZActionInvariant θ s) (N : RandomNorm ℝ Ω X) :
    Submodule ℝ (AdmissSpace hs N) where
  carrier := {y : AdmissSpace hs N | ∀ (ℓ : ℕ) (ω : ↥s), y ℓ ω 0 = 0}
  zero_mem' _ _ := AdmissSpace.zero_apply _ _ 0
  add_mem' {y₁ y₂} hy₁ hy₂ ℓ ω := by rw [AdmissSpace.add_apply, hy₁ ℓ ω, hy₂ ℓ ω, add_zero]
  smul_mem' a {y} hy ℓ ω := by rw [AdmissSpace.smul_apply, hy ℓ ω, smul_zero]

@[simp, grind =] lemma mem_admissZeroSubspace {hs : IsZActionInvariant θ s}
    {N : RandomNorm ℝ Ω X} {y : AdmissSpace hs N} :
    y ∈ admissZeroSubspace hs N ↔ ∀ (ℓ : ℕ) (ω : ↥s), y ℓ ω 0 = 0 := Iff.rfl

/-- `admissZeroSubspace hs N` is closed in `AdmissSpace hs N`. -/
theorem isClosed_admissZeroSubspace (hs : IsZActionInvariant θ s) (N : RandomNorm ℝ Ω X) :
    IsClosed (admissZeroSubspace hs N : Set (AdmissSpace hs N)) := by
  have heq : (admissZeroSubspace hs N : Set (AdmissSpace hs N)) =
      ⋂ (ℓ : ℕ) (ω : ↥s), {y : AdmissSpace hs N | y ℓ ω 0 = 0} := by ext y; simp
  exact heq ▸ isClosed_iInter fun ℓ ↦ isClosed_iInter fun ω ↦
    isClosed_eq (AdmissSpace.continuous_eval ℓ ω 0) continuous_const

/-- Zero-initial-value admissibility Banach space `𝒴^0(Ω̃)` of trajectories vanishing at `n = 0`. -/
structure AdmissZeroSpace (hs : IsZActionInvariant θ s) (N : RandomNorm ℝ Ω X) where
  /-- Underlying trajectory in `AdmissSpace hs N`. -/
  toAdmiss : AdmissSpace hs N
  /-- Vanishing initial condition `toAdmiss ℓ ω 0 = 0`. -/
  zero_init : ∀ (ℓ : ℕ) (ω : ↥s), toAdmiss ℓ ω 0 = 0

namespace AdmissZeroSpace
variable {hs : IsZActionInvariant θ s} {N : RandomNorm ℝ Ω X}

/-- Function coercion from `AdmissZeroSpace hs N` to trajectories `ℕ → ↥s → ℕ → X`. -/
instance instCoeFun : CoeFun (AdmissZeroSpace hs N) (fun _ ↦ ℕ → ↥s → ℕ → X) := ⟨fun y ↦ y.toAdmiss⟩

@[simp] theorem mk_apply (y : AdmissSpace hs N) (h0 : ∀ ℓ ω, y ℓ ω 0 = 0) (ℓ ω n) :
    (AdmissZeroSpace.mk y h0 : AdmissZeroSpace hs N) ℓ ω n = y ℓ ω n := by rfl
@[simp, grind =] lemma apply_zero (y : AdmissZeroSpace hs N) (ℓ : ℕ) (ω : ↥s) : y ℓ ω 0 = 0 :=
  y.zero_init ℓ ω
lemma stronglyMeasurable_toFun (y : AdmissZeroSpace hs N) :
    StronglyMeasurable fun q : (ℕ × ↥s) × ℕ ↦ y q.1.1 q.1.2 q.2 :=
  y.toAdmiss.stronglyMeasurable_toFun

/-- Pointwise extensionality for `AdmissZeroSpace hs N`. -/
@[ext] theorem ext {y₁ y₂ : AdmissZeroSpace hs N} (h : ∀ ℓ ω n, y₁ ℓ ω n = y₂ ℓ ω n) :
    y₁ = y₂ := by cases y₁; cases y₂; congr; exact AdmissSpace.ext h

/-- Norm on `AdmissZeroSpace hs N` inherited from `AdmissSpace hs N`. -/
noncomputable instance instNorm : Norm (AdmissZeroSpace hs N) := ⟨fun y ↦ ‖y.toAdmiss‖⟩

@[simp, grind =] theorem norm_toAdmiss (y : AdmissZeroSpace hs N) : ‖y.toAdmiss‖ = ‖y‖ := by rfl
lemma norm_nonneg (y : AdmissZeroSpace hs N) : 0 ≤ ‖y‖ := y.toAdmiss.norm_nonneg

/-- Every pointwise random norm `N (ℓ + n) (θ^n ω) (y ℓ ω n)` is bounded by `‖y‖`. -/
theorem pointwise_norm_le (y : AdmissZeroSpace hs N) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (y ℓ ω n) ≤ ‖y‖ :=
  y.toAdmiss.pointwise_norm_le ℓ ω n

/-- Characterization of `‖y‖ ≤ B` for `0 ≤ B` by pointwise random-norm bounds. -/
theorem norm_le_iff {y : AdmissZeroSpace hs N} {B : ℝ} (hB : 0 ≤ B) :
    ‖y‖ ≤ B ↔ ∀ ℓ ω n, N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (y ℓ ω n) ≤ B :=
  AdmissSpace.norm_le_iff hB

/-- Zero trajectory in `AdmissZeroSpace hs N`. -/
instance instZero : Zero (AdmissZeroSpace hs N) := ⟨⟨0, fun _ _ ↦ AdmissSpace.zero_apply _ _ 0⟩⟩
/-- Pointwise negation on `AdmissZeroSpace hs N`. -/
instance instNeg : Neg (AdmissZeroSpace hs N) := ⟨fun y ↦ ⟨-y.toAdmiss, fun _ _ ↦ by simp⟩⟩
/-- Pointwise real scalar multiplication on `AdmissZeroSpace hs N`. -/
instance instSMul : SMul ℝ (AdmissZeroSpace hs N) := ⟨fun a y ↦ ⟨a • y.toAdmiss, fun _ _ ↦ by simp⟩⟩
/-- Pointwise addition on `AdmissZeroSpace hs N`. -/
instance instAdd : Add (AdmissZeroSpace hs N) :=
  ⟨fun y₁ y₂ ↦ ⟨y₁.toAdmiss + y₂.toAdmiss, fun _ _ ↦ by simp⟩⟩
/-- Pointwise subtraction on `AdmissZeroSpace hs N`. -/
instance instSub : Sub (AdmissZeroSpace hs N) :=
  ⟨fun y₁ y₂ ↦ ⟨y₁.toAdmiss - y₂.toAdmiss, fun _ _ ↦ by simp⟩⟩

@[grind =] theorem zero_apply (ℓ ω n) : (0 : AdmissZeroSpace hs N) ℓ ω n = 0 := by rfl
@[grind =] theorem neg_apply (y : AdmissZeroSpace hs N) (ℓ ω n) : (-y) ℓ ω n = -y ℓ ω n := by rfl
@[grind =] theorem smul_apply (a : ℝ) (y : AdmissZeroSpace hs N) (ℓ ω n) :
    (a • y) ℓ ω n = a • y ℓ ω n := by rfl
@[grind =] theorem add_apply (y₁ y₂ : AdmissZeroSpace hs N) (ℓ ω n) :
    (y₁ + y₂) ℓ ω n = y₁ ℓ ω n + y₂ ℓ ω n := by rfl
@[grind =] theorem sub_apply (y₁ y₂ : AdmissZeroSpace hs N) (ℓ ω n) :
    (y₁ - y₂) ℓ ω n = y₁ ℓ ω n - y₂ ℓ ω n := by rfl
@[simp, grind =] theorem toAdmiss_zero : (0 : AdmissZeroSpace hs N).toAdmiss = 0 := by rfl
@[simp, grind =] theorem toAdmiss_neg (y : AdmissZeroSpace hs N) :
    (-y).toAdmiss = -y.toAdmiss := by rfl
@[simp, grind =] theorem toAdmiss_smul (a : ℝ) (y : AdmissZeroSpace hs N) :
    (a • y).toAdmiss = a • y.toAdmiss := by rfl
@[simp, grind =] theorem toAdmiss_add (y₁ y₂ : AdmissZeroSpace hs N) :
    (y₁ + y₂).toAdmiss = y₁.toAdmiss + y₂.toAdmiss := by rfl
@[simp, grind =] theorem toAdmiss_sub (y₁ y₂ : AdmissZeroSpace hs N) :
    (y₁ - y₂).toAdmiss = y₁.toAdmiss - y₂.toAdmiss := by rfl

/-- Additive commutative group structure on `AdmissZeroSpace hs N`. -/
instance instAddCommGroup : AddCommGroup (AdmissZeroSpace hs N) :=
  { add_assoc := fun _ _ _ ↦ by ext; exact add_assoc _ _ _, zero_add := fun _ ↦ by ext; simp,
    add_zero := fun _ ↦ by ext; simp, neg_add_cancel := fun _ ↦ by ext; simp,
    add_comm := fun _ _ ↦ by ext; exact add_comm _ _, nsmul := nsmulRec, zsmul := zsmulRec,
    sub_eq_add_neg := fun _ _ ↦ by ext; exact sub_eq_add_neg _ _ }

/-- Real vector space structure on `AdmissZeroSpace hs N`. -/
instance instModule : Module ℝ (AdmissZeroSpace hs N) :=
  { one_smul := fun _ ↦ by ext; simp, zero_smul := fun _ ↦ by ext; simp,
    smul_zero := fun _ ↦ by ext; simp, smul_add := fun _ _ _ ↦ by ext; simp,
    add_smul := fun _ _ _ ↦ by ext; apply add_smul, mul_smul := fun _ _ _ ↦ by ext; apply mul_smul }

lemma normedSpaceCore : NormedSpace.Core ℝ (AdmissZeroSpace hs N) where
  norm_nonneg := norm_nonneg
  norm_smul a y := by rw [← norm_toAdmiss, toAdmiss_smul, _root_.norm_smul, norm_toAdmiss]
  norm_triangle y₁ y₂ := by
    rw [← norm_toAdmiss, toAdmiss_add, ← norm_toAdmiss y₁, ← norm_toAdmiss y₂]
    exact norm_add_le _ _
  norm_eq_zero_iff y := by
    rw [← norm_toAdmiss, norm_eq_zero]
    exact ⟨fun h ↦ ext fun ℓ ω n ↦ congrFun (congrFun (congrFun (congrArg AdmissSpace.toFun h) ℓ)
      ω) n, fun h ↦ by rw [h, toAdmiss_zero]⟩

/-- Normed abelian group structure on `AdmissZeroSpace hs N`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (AdmissZeroSpace hs N) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed space structure on `AdmissZeroSpace hs N`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (AdmissZeroSpace hs N) :=
  NormedSpace.ofCore normedSpaceCore

/-- Embedding `toAdmiss : AdmissZeroSpace hs N → AdmissSpace hs N` is an isometry. -/
theorem isometry_toAdmiss : Isometry (AdmissZeroSpace.toAdmiss (hs := hs) (N := N)) :=
  Isometry.of_dist_eq fun _ _ ↦ by rw [dist_eq_norm, dist_eq_norm, ← toAdmiss_sub, norm_toAdmiss]

/-- Coordinate evaluation `y ↦ y ℓ ω n` on `AdmissZeroSpace hs N` is continuous. -/
theorem continuous_eval (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    Continuous (fun y : AdmissZeroSpace hs N ↦ y ℓ ω n) :=
  (AdmissSpace.continuous_eval (hs := hs) (N := N) ℓ ω n).comp isometry_toAdmiss.continuous

/-- Convergence in `AdmissZeroSpace hs N` implies pointwise convergence at every coordinate. -/
theorem tendsto_eval {ι : Type*} {l : Filter ι} {u : ι → AdmissZeroSpace hs N}
    {y : AdmissZeroSpace hs N} (hu : Tendsto u l (𝓝 y)) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    Tendsto (fun i ↦ u i ℓ ω n) l (𝓝 (y ℓ ω n)) :=
  ((continuous_eval (hs := hs) (N := N) ℓ ω n).tendsto y).comp hu

/-- Completeness of `AdmissZeroSpace hs N` when the fiber space `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (AdmissZeroSpace hs N) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨y, hy⟩ :=
    cauchySeq_tendsto_of_complete (isometry_toAdmiss.uniformContinuous.comp_cauchySeq hu)
  have hzero : ∀ (ℓ : ℕ) (ω : ↥s), y ℓ ω 0 = 0 := fun ℓ ω ↦ by
    have hpt : Tendsto (fun k ↦ (u k).toAdmiss ℓ ω 0) atTop (𝓝 (y ℓ ω 0)) :=
      AdmissSpace.tendsto_eval hy ℓ ω 0
    have hconst : (fun k ↦ (u k).toAdmiss ℓ ω 0) = fun _ ↦ (0 : X) :=
      funext fun k ↦ (u k).zero_init ℓ ω
    rw [hconst] at hpt; exact tendsto_nhds_unique hpt tendsto_const_nhds
  refine ⟨⟨y, hzero⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp hy) ε hε] with k hk
  rwa [dist_eq_norm, ← norm_toAdmiss, toAdmiss_sub, ← dist_eq_norm]
end AdmissZeroSpace

/-! ### Weighted admissibility Banach space `AdmissWeightedSpace` -/

/-- Weighted admissibility Banach space `𝒴_C^Π(Ω̃)` with initial kernel condition `ker P`. -/
structure AdmissWeightedSpace (hs : IsZActionInvariant θ s) (N : RandomNorm ℝ Ω X)
    (P : ℕ → ↥s → (X →L[ℝ] X)) (C : ℕ → ↥s → ℝ) (hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω) where
  /-- Underlying trajectory map `ℕ → ↥s → ℕ → X`. -/
  toFun : ℕ → ↥s → ℕ → X
  /-- Joint strong measurability of `((ℓ, ω), n) ↦ toFun ℓ ω n`. -/
  stronglyMeasurable_toFun : StronglyMeasurable fun q : (ℕ × ↥s) × ℕ ↦ toFun q.1.1 q.1.2 q.2
  /-- Initial-value kernel constraint `P ℓ ω (toFun ℓ ω 0) = 0`. -/
  init_ker : ∀ (ℓ : ℕ) (ω : ↥s), P ℓ ω (toFun ℓ ω 0) = 0
  /-- Uniform weighted boundedness `C ℓ ω * N (ℓ + n) (θ^n ω) (toFun ℓ ω n) ≤ B`. -/
  bdd_toFun : ∃ B : ℝ, ∀ (ℓ : ℕ) (ω : ↥s) (n : ℕ),
    C ℓ ω * N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (toFun ℓ ω n) ≤ B

namespace AdmissWeightedSpace
variable {hs : IsZActionInvariant θ s} {N : RandomNorm ℝ Ω X}
  {P : ℕ → ↥s → (X →L[ℝ] X)} {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω}

/-- Function coercion from `AdmissWeightedSpace hs N P C hC` to `ℕ → ↥s → ℕ → X`. -/
instance instCoeFun : CoeFun (AdmissWeightedSpace hs N P C hC) (fun _ ↦ ℕ → ↥s → ℕ → X) :=
  ⟨AdmissWeightedSpace.toFun⟩

@[simp] theorem mk_apply (f : ℕ → ↥s → ℕ → X)
    (hm : StronglyMeasurable fun q : (ℕ × ↥s) × ℕ ↦ f q.1.1 q.1.2 q.2)
    (hk : ∀ ℓ ω, P ℓ ω (f ℓ ω 0) = 0)
    (hb : ∃ B : ℝ, ∀ ℓ ω n, C ℓ ω * N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (f ℓ ω n) ≤ B)
    (ℓ ω n) : (AdmissWeightedSpace.mk f hm hk hb : AdmissWeightedSpace hs N P C hC) ℓ ω n =
      f ℓ ω n := by rfl

@[simp, grind =] lemma apply_init_ker (x : AdmissWeightedSpace hs N P C hC) (ℓ : ℕ) (ω : ↥s) :
    P ℓ ω (x ℓ ω 0) = 0 := x.init_ker ℓ ω

/-- Pointwise extensionality for `AdmissWeightedSpace hs N P C hC`. -/
@[ext] theorem ext {x₁ x₂ : AdmissWeightedSpace hs N P C hC}
    (h : ∀ ℓ ω n, x₁ ℓ ω n = x₂ ℓ ω n) : x₁ = x₂ := by
  cases x₁; cases x₂; congr; funext ℓ ω n; exact h ℓ ω n

/-- Weighted supremum norm on `AdmissWeightedSpace hs N P C hC`. -/
noncomputable instance instNorm : Norm (AdmissWeightedSpace hs N P C hC) where
  norm x := sSup (Set.range fun q : (ℕ × ↥s) × ℕ ↦
    C q.1.1 q.1.2 * N (q.1.1 + q.2) (zActionRestrict hs (q.2 : ℤ) q.1.2).1 (x q.1.1 q.1.2 q.2))

lemma norm_nonneg (x : AdmissWeightedSpace hs N P C hC) : 0 ≤ ‖x‖ :=
  Real.sSup_nonneg (Set.forall_mem_range.mpr fun q ↦
    mul_nonneg (hC q.1.1 q.1.2).le (N.nonneg _ _ _))

/-- Pointwise weighted random norm is bounded by `‖x‖`. -/
theorem pointwise_norm_le (x : AdmissWeightedSpace hs N P C hC) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    C ℓ ω * N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (x ℓ ω n) ≤ ‖x‖ :=
  let ⟨B, hB⟩ := x.bdd_toFun
  le_csSup ⟨B, Set.forall_mem_range.mpr fun q ↦ hB q.1.1 q.1.2 q.2⟩ ⟨((ℓ, ω), n), rfl⟩

/-- Pointwise shifted random norm is bounded by `‖x‖ / C ℓ ω`. -/
theorem pointwise_randomNorm_le (x : AdmissWeightedSpace hs N P C hC) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (x ℓ ω n) ≤ ‖x‖ / C ℓ ω :=
  (le_div_iff₀' (hC ℓ ω)).mpr (x.pointwise_norm_le ℓ ω n)

/-- Characterization of `‖x‖ ≤ B` for `0 ≤ B` by pointwise weighted random-norm bounds. -/
theorem norm_le_iff {x : AdmissWeightedSpace hs N P C hC} {B : ℝ} (hB : 0 ≤ B) :
    ‖x‖ ≤ B ↔ ∀ ℓ ω n, C ℓ ω * N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (x ℓ ω n) ≤ B :=
  ⟨fun h ↦ fun ℓ ω n ↦ (x.pointwise_norm_le ℓ ω n).trans h,
    fun h ↦ Real.sSup_le (Set.forall_mem_range.mpr fun q ↦ h q.1.1 q.1.2 q.2) hB⟩

/-- Zero trajectory in `AdmissWeightedSpace hs N P C hC`. -/
instance instZero : Zero (AdmissWeightedSpace hs N P C hC) where
  zero := ⟨fun _ _ _ ↦ 0, stronglyMeasurable_const, fun ℓ ω ↦ (P ℓ ω).map_zero,
    ⟨0, fun _ _ _ ↦ by simp⟩⟩

/-- Pointwise negation on `AdmissWeightedSpace hs N P C hC`. -/
instance instNeg : Neg (AdmissWeightedSpace hs N P C hC) where
  neg x := ⟨fun ℓ ω n ↦ -x ℓ ω n, x.stronglyMeasurable_toFun.neg,
    fun ℓ ω ↦ by rw [(P ℓ ω).map_neg, x.init_ker, neg_zero],
    ⟨‖x‖, fun ℓ ω n ↦ by rw [N.norm_neg]; exact x.pointwise_norm_le ℓ ω n⟩⟩

/-- Pointwise real scalar multiplication on `AdmissWeightedSpace hs N P C hC`. -/
instance instSMul : SMul ℝ (AdmissWeightedSpace hs N P C hC) where
  smul a x := ⟨fun ℓ ω n ↦ a • x ℓ ω n, x.stronglyMeasurable_toFun.const_smul a,
    fun ℓ ω ↦ by rw [(P ℓ ω).map_smul, x.init_ker, smul_zero], ⟨‖a‖ * ‖x‖, fun ℓ ω n ↦ by
      rw [N.map_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (x.pointwise_norm_le ℓ ω n) (abs_nonneg a)⟩⟩

/-- Pointwise addition on `AdmissWeightedSpace hs N P C hC`. -/
instance instAdd : Add (AdmissWeightedSpace hs N P C hC) where
  add x₁ x₂ := ⟨fun ℓ ω n ↦ x₁ ℓ ω n + x₂ ℓ ω n,
    x₁.stronglyMeasurable_toFun.add x₂.stronglyMeasurable_toFun,
    fun ℓ ω ↦ by rw [(P ℓ ω).map_add, x₁.init_ker, x₂.init_ker, add_zero], ⟨‖x₁‖ + ‖x₂‖,
      fun ℓ ω n ↦ ((mul_le_mul_of_nonneg_left (N.add_le _ _ _ _) (hC ℓ ω).le).trans_eq
        (mul_add _ _ _)).trans (add_le_add (x₁.pointwise_norm_le ℓ ω n)
          (x₂.pointwise_norm_le ℓ ω n))⟩⟩

/-- Pointwise subtraction on `AdmissWeightedSpace hs N P C hC`. -/
instance instSub : Sub (AdmissWeightedSpace hs N P C hC) where
  sub x₁ x₂ := ⟨fun ℓ ω n ↦ x₁ ℓ ω n - x₂ ℓ ω n,
    x₁.stronglyMeasurable_toFun.sub x₂.stronglyMeasurable_toFun,
    fun ℓ ω ↦ by rw [(P ℓ ω).map_sub, x₁.init_ker, x₂.init_ker, sub_zero], ⟨‖x₁‖ + ‖x₂‖,
      fun ℓ ω n ↦ ((mul_le_mul_of_nonneg_left (N.sub_le _ _ _ _) (hC ℓ ω).le).trans_eq
        (mul_add _ _ _)).trans (add_le_add (x₁.pointwise_norm_le ℓ ω n)
          (x₂.pointwise_norm_le ℓ ω n))⟩⟩

@[simp, grind =] theorem zero_apply (ℓ ω n) :
    (0 : AdmissWeightedSpace hs N P C hC) ℓ ω n = 0 := by rfl
@[simp, grind =] theorem neg_apply (x : AdmissWeightedSpace hs N P C hC) (ℓ ω n) :
    (-x) ℓ ω n = -x ℓ ω n := by rfl
@[simp, grind =] theorem smul_apply (a : ℝ) (x : AdmissWeightedSpace hs N P C hC) (ℓ ω n) :
    (a • x) ℓ ω n = a • x ℓ ω n := by rfl
@[simp, grind =] theorem add_apply (x₁ x₂ : AdmissWeightedSpace hs N P C hC) (ℓ ω n) :
    (x₁ + x₂) ℓ ω n = x₁ ℓ ω n + x₂ ℓ ω n := by rfl
@[simp, grind =] theorem sub_apply (x₁ x₂ : AdmissWeightedSpace hs N P C hC) (ℓ ω n) :
    (x₁ - x₂) ℓ ω n = x₁ ℓ ω n - x₂ ℓ ω n := by rfl

/-- Additive commutative group structure on `AdmissWeightedSpace hs N P C hC`. -/
instance instAddCommGroup : AddCommGroup (AdmissWeightedSpace hs N P C hC) :=
  { add_assoc := fun _ _ _ ↦ by ext; exact add_assoc _ _ _, zero_add := fun _ ↦ by ext; simp,
    add_zero := fun _ ↦ by ext; simp, neg_add_cancel := fun _ ↦ by ext; simp,
    add_comm := fun _ _ ↦ by ext; exact add_comm _ _, nsmul := nsmulRec, zsmul := zsmulRec,
    sub_eq_add_neg := fun _ _ ↦ by ext; exact sub_eq_add_neg _ _ }

/-- Real vector space structure on `AdmissWeightedSpace hs N P C hC`. -/
instance instModule : Module ℝ (AdmissWeightedSpace hs N P C hC) :=
  { one_smul := fun _ ↦ by ext; simp, zero_smul := fun _ ↦ by ext; simp,
    smul_zero := fun _ ↦ by ext; simp, smul_add := fun _ _ _ ↦ by ext; simp,
    add_smul := fun _ _ _ ↦ by ext; apply add_smul, mul_smul := fun _ _ _ ↦ by ext; apply mul_smul }

lemma normedSpaceCore : NormedSpace.Core ℝ (AdmissWeightedSpace hs N P C hC) where
  norm_nonneg := norm_nonneg
  norm_smul := norm_smul_of_le norm_nonneg fun a x ↦
    (norm_le_iff (mul_nonneg (_root_.norm_nonneg a) (norm_nonneg x))).mpr fun ℓ ω n ↦ by
      rw [smul_apply, N.map_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (x.pointwise_norm_le ℓ ω n) (_root_.norm_nonneg a)
  norm_triangle x₁ x₂ :=
    (norm_le_iff (add_nonneg (norm_nonneg x₁) (norm_nonneg x₂))).mpr fun ℓ ω n ↦
      ((mul_le_mul_of_nonneg_left (N.add_le _ _ _ _) (hC ℓ ω).le).trans_eq (mul_add _ _ _)).trans
        (add_le_add (x₁.pointwise_norm_le ℓ ω n) (x₂.pointwise_norm_le ℓ ω n))
  norm_eq_zero_iff x := ⟨fun h0 ↦ ext fun ℓ ω n ↦ (N.eq_zero_iff _ _ _).mp
      (le_antisymm (nonpos_of_mul_nonpos_right (h0 ▸ x.pointwise_norm_le ℓ ω n) (hC ℓ ω))
        (N.nonneg _ _ _)),
    fun h0 ↦ h0 ▸ le_antisymm ((norm_le_iff le_rfl).mpr fun _ _ _ ↦ by simp) (norm_nonneg 0)⟩

/-- Normed abelian group structure on `AdmissWeightedSpace hs N P C hC`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (AdmissWeightedSpace hs N P C hC) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Real normed space structure on `AdmissWeightedSpace hs N P C hC`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (AdmissWeightedSpace hs N P C hC) :=
  NormedSpace.ofCore normedSpaceCore

/-- Coordinate evaluation `x ↦ x ℓ ω n` on `AdmissWeightedSpace hs N P C hC` is continuous. -/
theorem continuous_eval (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    Continuous (fun x : AdmissWeightedSpace hs N P C hC ↦ x ℓ ω n) := by
  obtain ⟨c, hc, _, _, hbounds⟩ := N.equiv_bounds (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1
  have hCc : 0 < C ℓ ω * c := mul_pos (hC ℓ ω) hc
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨C ℓ ω * c * ε, mul_pos hCc hε, fun z hz ↦ ?_⟩
  rw [dist_eq_norm] at hz ⊢
  exact lt_of_mul_lt_mul_left ((mul_assoc (C ℓ ω) c _ ▸ (mul_le_mul_of_nonneg_left
    (hbounds (z ℓ ω n - x ℓ ω n)).1 (hC ℓ ω).le).trans
      ((z - x).pointwise_norm_le ℓ ω n)).trans_lt hz) hCc.le

/-- Convergence in `AdmissWeightedSpace hs N P C hC` implies pointwise convergence at every
coordinate `(ℓ, ω, n)`. -/
theorem tendsto_eval {ι : Type*} {l : Filter ι} {u : ι → AdmissWeightedSpace hs N P C hC}
    {x : AdmissWeightedSpace hs N P C hC} (hu : Tendsto u l (𝓝 x)) (ℓ : ℕ) (ω : ↥s) (n : ℕ) :
    Tendsto (fun i ↦ u i ℓ ω n) l (𝓝 (x ℓ ω n)) :=
  ((continuous_eval (hs := hs) (N := N) (P := P) (C := C) (hC := hC) ℓ ω n).tendsto x).comp hu

/-- Completeness of `AdmissWeightedSpace hs N P C hC` when the fiber space `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] :
    CompleteSpace (AdmissWeightedSpace hs N P C hC) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨b, hb0, hb_bound, hb_lim⟩ := cauchySeq_iff_le_tendsto_0.mp hu
  obtain ⟨F, hF_sm, hF_tend, hF_bdd, hF_diff⟩ :=
    exists_tendsto_weighted_cauchy hs N hC (fun k ↦ (u k).stronglyMeasurable_toFun)
      ⟨‖u 0‖, (u 0).pointwise_norm_le⟩ hb0 hb_lim (fun m n k hm hn ℓ ω j ↦
        ((u m - u n).pointwise_norm_le ℓ ω j).trans
          ((dist_eq_norm (u m) (u n)).symm.trans_le (hb_bound m n k hm hn)))
  have hker_F : ∀ (ℓ : ℕ) (ω : ↥s), P ℓ ω (F ℓ ω 0) = 0 := fun ℓ ω ↦ by
    have hpt : Tendsto (fun k ↦ P ℓ ω (u k ℓ ω 0)) atTop (𝓝 (P ℓ ω (F ℓ ω 0))) :=
      ((P ℓ ω).continuous.tendsto _).comp (hF_tend ℓ ω 0)
    have hconst : (fun k ↦ P ℓ ω (u k ℓ ω 0)) = fun _ ↦ (0 : X) := funext fun k ↦ (u k).init_ker ℓ ω
    rw [hconst] at hpt; exact tendsto_nhds_unique hpt tendsto_const_nhds
  refine ⟨⟨F, hF_sm, hker_F, hF_bdd⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(tendsto_order.mp hb_lim).2 ε hε] with k hk
  rw [dist_eq_norm, norm_sub_rev]
  exact ((norm_le_iff (hb0 k)).mpr (hF_diff k)).trans_lt hk
end AdmissWeightedSpace

/-! ### Admissibility difference equation and cocycle iteration -/

/-- Scaled discrete admissibility difference equation along orbits `(ℓ, ω)` with growth ratio
`growthRatio μ_rate (ℓ + n + 1)`. -/
def SolvesAdmissEq (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate : ℕ → ℝ)
    (x y : ℕ → ↥s → ℕ → X) : Prop :=
  ∀ (ℓ : ℕ) (ω : ↥s) (n : ℕ), x ℓ ω (n + 1) =
    Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (x ℓ ω n) +
      (growthRatio μ_rate (ℓ + n + 1))⁻¹ • y ℓ ω (n + 1)

lemma solvesAdmissEq_def (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X))
    (μ_rate : ℕ → ℝ) (x y : ℕ → ↥s → ℕ → X) :
    SolvesAdmissEq hs Φ μ_rate x y ↔ ∀ (ℓ : ℕ) (ω : ↥s) (n : ℕ), x ℓ ω (n + 1) =
      Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (x ℓ ω n) +
        (growthRatio μ_rate (ℓ + n + 1))⁻¹ • y ℓ ω (n + 1) := Iff.rfl

@[simp, grind =] lemma solvesAdmissEq_iff {hs : IsZActionInvariant θ s}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ} {x y : ℕ → ↥s → ℕ → X} :
    SolvesAdmissEq hs Φ μ_rate x y ↔ ∀ (ℓ : ℕ) (ω : ↥s) (n : ℕ), x ℓ ω (n + 1) =
      Φ 1 (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (x ℓ ω n) +
        (growthRatio μ_rate (ℓ + n + 1))⁻¹ • y ℓ ω (n + 1) := Iff.rfl

namespace SolvesAdmissEq
variable {hs : IsZActionInvariant θ s} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ}
lemma zero : SolvesAdmissEq hs Φ μ_rate (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) := fun _ _ _ ↦ by simp
lemma add {x₁ x₂ y₁ y₂ : ℕ → ↥s → ℕ → X}
    (h₁ : SolvesAdmissEq hs Φ μ_rate x₁ y₁) (h₂ : SolvesAdmissEq hs Φ μ_rate x₂ y₂) :
    SolvesAdmissEq hs Φ μ_rate (fun ℓ ω n ↦ x₁ ℓ ω n + x₂ ℓ ω n)
      (fun ℓ ω n ↦ y₁ ℓ ω n + y₂ ℓ ω n) :=
  fun ℓ ω n ↦ by dsimp only; rw [h₁ ℓ ω n, h₂ ℓ ω n, map_add, smul_add]; abel
lemma sub {x₁ x₂ y₁ y₂ : ℕ → ↥s → ℕ → X}
    (h₁ : SolvesAdmissEq hs Φ μ_rate x₁ y₁) (h₂ : SolvesAdmissEq hs Φ μ_rate x₂ y₂) :
    SolvesAdmissEq hs Φ μ_rate (fun ℓ ω n ↦ x₁ ℓ ω n - x₂ ℓ ω n)
      (fun ℓ ω n ↦ y₁ ℓ ω n - y₂ ℓ ω n) :=
  fun ℓ ω n ↦ by dsimp only; rw [h₁ ℓ ω n, h₂ ℓ ω n, map_sub, smul_sub]; abel
lemma smul (a : ℝ) {x y : ℕ → ↥s → ℕ → X} (h : SolvesAdmissEq hs Φ μ_rate x y) :
    SolvesAdmissEq hs Φ μ_rate (fun ℓ ω n ↦ a • x ℓ ω n) (fun ℓ ω n ↦ a • y ℓ ω n) :=
  fun ℓ ω n ↦ by dsimp only; rw [h ℓ ω n, smul_add, map_smul, smul_comm]
end SolvesAdmissEq

/-- Homogeneous cocycle iteration formula from start step `k₀` to `k₀ + n`. -/
theorem solvesAdmissEq_homog_iterate_from {μ_meas : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ_meas) {hs : IsZActionInvariant θ s}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} (hΦ : IsLinearNRDS θ Φ) {x : ℕ → ↥s → ℕ → X}
    (ℓ : ℕ) (ω : ↥s) (k₀ n : ℕ) (hstep : ∀ k, k₀ ≤ k → k < k₀ + n →
      x ℓ ω (k + 1) = Φ 1 (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (x ℓ ω k)) :
    x ℓ ω (k₀ + n) = Φ n (ℓ + k₀) (zActionRestrict hs (k₀ : ℤ) ω).1 (x ℓ ω k₀) := by
  induction n with
  | zero => simp [hΦ.zero_apply]
  | succ n ih =>
    have hrec := hstep (k₀ + n) (Nat.le_add_right k₀ n) (Nat.lt_succ_self (k₀ + n))
    have hprev := ih (fun k hk₁ hk₂ ↦ hstep k hk₁ (Nat.lt_succ_of_lt hk₂))
    have hshift : θ ((k₀ + n : ℕ) : ℤ) ω.1 = θ (n : ℤ) (θ (k₀ : ℤ) ω.1) := by
      rw [Nat.cast_add, add_comm (k₀ : ℤ) (n : ℤ), hθ.add_apply]
    rw [← Nat.add_assoc, hrec, hprev, coe_zActionRestrict, coe_zActionRestrict, hshift,
      ← Nat.add_assoc, ← hΦ.succ_apply n (ℓ + k₀) (θ (k₀ : ℤ) ω.1) (x ℓ ω k₀)]

/-- Homogeneous cocycle iteration formula from `0` to `n`. -/
theorem solvesAdmissEq_homog_iterate {μ_meas : Measure Ω}
    (hθ : IsMeasurePreservingZAction θ μ_meas) {hs : IsZActionInvariant θ s}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} (hΦ : IsLinearNRDS θ Φ) {x : ℕ → ↥s → ℕ → X}
    (ℓ : ℕ) (ω : ↥s) (n : ℕ) (hstep : ∀ k, k < n →
      x ℓ ω (k + 1) = Φ 1 (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1 (x ℓ ω k)) :
    x ℓ ω n = Φ n ℓ ω.1 (x ℓ ω 0) := by
  simpa [coe_zActionRestrict, hθ.zero_apply] using solvesAdmissEq_homog_iterate_from hθ hΦ ℓ ω 0 n
    (fun k _ hk ↦ hstep k (by simpa using hk))

/-! ### Admissibility predicate, Closed Graph operator, and localization -/

/-- Admissibility of `(𝒴_C^Π(Ω̃), 𝒴^0(Ω̃))` for `(Φ, μ_rate)`: every `y ∈ 𝒴^0(Ω̃)` admits a
unique solution `x ∈ 𝒴_C^Π(Ω̃)` to `SolvesAdmissEq hs Φ μ_rate x y`. -/
def IsAdmissible (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate : ℕ → ℝ)
    (N : RandomNorm ℝ Ω X) (P : ℕ → ↥s → (X →L[ℝ] X)) (C : ℕ → ↥s → ℝ)
    (hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω) : Prop :=
  ∀ y : AdmissZeroSpace hs N, ∃! x : AdmissWeightedSpace hs N P C hC, SolvesAdmissEq hs Φ μ_rate x y

lemma isAdmissible_def (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X))
    (μ_rate : ℕ → ℝ) (N : RandomNorm ℝ Ω X) (P : ℕ → ↥s → (X →L[ℝ] X)) (C : ℕ → ↥s → ℝ)
    (hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω) :
    IsAdmissible hs Φ μ_rate N P C hC ↔ ∀ y : AdmissZeroSpace hs N,
      ∃! x : AdmissWeightedSpace hs N P C hC, SolvesAdmissEq hs Φ μ_rate x y := Iff.rfl

@[simp, grind =] lemma isAdmissible_iff {hs : IsZActionInvariant θ s}
    {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ} {N : RandomNorm ℝ Ω X}
    {P : ℕ → ↥s → (X →L[ℝ] X)} {C : ℕ → ↥s → ℝ} {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω} :
    IsAdmissible hs Φ μ_rate N P C hC ↔ ∀ y : AdmissZeroSpace hs N,
      ∃! x : AdmissWeightedSpace hs N P C hC, SolvesAdmissEq hs Φ μ_rate x y := Iff.rfl

section SolutionAndLocalization
variable {hs : IsZActionInvariant θ s} {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate : ℕ → ℝ}
  {N : RandomNorm ℝ Ω X} {P : ℕ → ↥s → (X →L[ℝ] X)} {C : ℕ → ↥s → ℝ}
  {hC : ∀ (ℓ : ℕ) (ω : ↥s), 0 < C ℓ ω}

/-- Algebraic linear solution map `𝒯 : 𝒴^0(Ω̃) →ₗ[ℝ] 𝒴_C^Π(Ω̃)` assigning to each `y` its unique
solution to `SolvesAdmissEq`. -/
noncomputable def admissSolutionLinearMap (hadm : IsAdmissible hs Φ μ_rate N P C hC) :
    AdmissZeroSpace hs N →ₗ[ℝ] AdmissWeightedSpace hs N P C hC where
  toFun y := (hadm y).choose
  map_add' y₁ y₂ := ((hadm (y₁ + y₂)).choose_spec.2 ((hadm y₁).choose + (hadm y₂).choose)
    ((hadm y₁).choose_spec.1.add (hadm y₂).choose_spec.1)).symm
  map_smul' a y := ((hadm (a • y)).choose_spec.2 (a • (hadm y).choose)
    ((hadm y).choose_spec.1.smul a)).symm
lemma admissSolutionLinearMap_solves (hadm : IsAdmissible hs Φ μ_rate N P C hC)
    (y : AdmissZeroSpace hs N) : SolvesAdmissEq hs Φ μ_rate (admissSolutionLinearMap hadm y) y :=
  (hadm y).choose_spec.1
lemma eq_admissSolutionLinearMap_of_solves (hadm : IsAdmissible hs Φ μ_rate N P C hC)
    {y : AdmissZeroSpace hs N} {x : AdmissWeightedSpace hs N P C hC}
    (hx : SolvesAdmissEq hs Φ μ_rate x y) : x = admissSolutionLinearMap hadm y :=
  (hadm y).choose_spec.2 x hx

/-- Bounded linear solution operator `𝒯 : 𝒴^0(Ω̃) →L[ℝ] 𝒴_C^Π(Ω̃)` obtained via the sequential
Closed Graph Theorem when `X` is complete. -/
noncomputable def admissSolutionOp [CompleteSpace X] (hadm : IsAdmissible hs Φ μ_rate N P C hC) :
    AdmissZeroSpace hs N →L[ℝ] AdmissWeightedSpace hs N P C hC :=
  ContinuousLinearMap.ofSeqClosedGraph (g := admissSolutionLinearMap hadm) fun u y x huy hux ↦ by
    refine eq_admissSolutionLinearMap_of_solves hadm fun ℓ ω k ↦ ?_
    have hx_succ := AdmissWeightedSpace.tendsto_eval hux ℓ ω (k + 1)
    have hx_k := AdmissWeightedSpace.tendsto_eval hux ℓ ω k
    have hy_succ := AdmissZeroSpace.tendsto_eval huy ℓ ω (k + 1)
    have hrhs := (((Φ 1 (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1).continuous.tendsto _).comp
      hx_k).add (hy_succ.const_smul (growthRatio μ_rate (ℓ + k + 1))⁻¹)
    have heq : (fun n ↦ ((⇑(admissSolutionLinearMap hadm) ∘ u) n) ℓ ω (k + 1)) =
        fun n ↦ Φ 1 (ℓ + k) (zActionRestrict hs (k : ℤ) ω).1
            (admissSolutionLinearMap hadm (u n) ℓ ω k) +
          (growthRatio μ_rate (ℓ + k + 1))⁻¹ • u n ℓ ω (k + 1) :=
      funext fun n ↦ admissSolutionLinearMap_solves hadm (u n) ℓ ω k
    exact tendsto_nhds_unique (heq ▸ hx_succ) hrhs

/-- Underlying linear map evaluation for `admissSolutionOp`. -/
theorem admissSolutionOp_coe_apply [CompleteSpace X]
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) (y : AdmissZeroSpace hs N) :
    admissSolutionOp hadm y = admissSolutionLinearMap hadm y := by simp [admissSolutionOp]

/-- `admissSolutionOp hadm y` solves `SolvesAdmissEq hs Φ μ_rate _ y`. -/
theorem admissSolutionOp_solves [CompleteSpace X] (hadm : IsAdmissible hs Φ μ_rate N P C hC)
    (y : AdmissZeroSpace hs N) : SolvesAdmissEq hs Φ μ_rate (admissSolutionOp hadm y) y := by
  rw [admissSolutionOp_coe_apply]; exact admissSolutionLinearMap_solves hadm y

/-- Uniqueness of solutions in `AdmissWeightedSpace` to `SolvesAdmissEq hs Φ μ_rate x y`. -/
theorem eq_admissSolutionOp_of_solves [CompleteSpace X] (hadm : IsAdmissible hs Φ μ_rate N P C hC)
    {y : AdmissZeroSpace hs N} {x : AdmissWeightedSpace hs N P C hC}
    (hx : SolvesAdmissEq hs Φ μ_rate x y) : x = admissSolutionOp hadm y := by
  rw [admissSolutionOp_coe_apply]; exact eq_admissSolutionLinearMap_of_solves hadm hx

/-- Action of `admissSolutionOp` on `0`. -/
@[simp, grind =] theorem admissSolutionOp_zero [CompleteSpace X]
    (hadm : IsAdmissible hs Φ μ_rate N P C hC) : admissSolutionOp hadm 0 = 0 :=
  (admissSolutionOp hadm).map_zero

omit [NormedSpace ℝ X] in
private lemma sm_ite {E : Set (ℕ × ↥s)} (hE : MeasurableSet E) {f : ℕ → ↥s → ℕ → X}
    [DecidablePred (· ∈ E)] (hf : StronglyMeasurable fun q : (ℕ × ↥s) × ℕ ↦ f q.1.1 q.1.2 q.2) :
    StronglyMeasurable
      fun q : (ℕ × ↥s) × ℕ ↦ if (q.1.1, q.1.2) ∈ E then f q.1.1 q.1.2 q.2 else 0 := by
  convert hf.indicator (measurable_fst hE) with q; by_cases hq : q.1 ∈ E <;> simp [hq]

/-- Indicator localization of `y : AdmissZeroSpace hs N` to a measurable set `E : Set (ℕ × ↥s)`. -/
noncomputable def indicatorZero {E : Set (ℕ × ↥s)} (hE : MeasurableSet E)
    (y : AdmissZeroSpace hs N) : AdmissZeroSpace hs N := by
  classical
  refine ⟨⟨fun ℓ ω n ↦ if (ℓ, ω) ∈ E then y ℓ ω n else 0, sm_ite hE y.stronglyMeasurable_toFun,
    ⟨‖y‖, fun ℓ ω n ↦ ?_⟩⟩, fun ℓ ω ↦ by by_cases h : (ℓ, ω) ∈ E <;> simp [h]⟩
  by_cases h : (ℓ, ω) ∈ E
  · simp only [h, ↓reduceIte]; exact y.pointwise_norm_le ℓ ω n
  · simp [h, y.norm_nonneg]

/-- Evaluation of `indicatorZero` at coordinates `(ℓ, ω) ∈ E`. -/
@[simp, grind =] theorem indicatorZero_of_mem {E : Set (ℕ × ↥s)} (hE : MeasurableSet E)
    (y : AdmissZeroSpace hs N) {ℓ : ℕ} {ω : ↥s} (hmem : (ℓ, ω) ∈ E) (n : ℕ) :
    indicatorZero hE y ℓ ω n = y ℓ ω n := by simp [indicatorZero, hmem]

/-- Evaluation of `indicatorZero` at coordinates `(ℓ, ω) ∉ E`. -/
@[simp, grind =] theorem indicatorZero_of_notMem {E : Set (ℕ × ↥s)} (hE : MeasurableSet E)
    (y : AdmissZeroSpace hs N) {ℓ : ℕ} {ω : ↥s} (hmem : (ℓ, ω) ∉ E) (n : ℕ) :
    indicatorZero hE y ℓ ω n = 0 := by simp [indicatorZero, hmem]

/-- Indicator localization in `AdmissZeroSpace` does not increase the supremum norm. -/
theorem norm_indicatorZero_le {E : Set (ℕ × ↥s)} (hE : MeasurableSet E)
    (y : AdmissZeroSpace hs N) : ‖indicatorZero hE y‖ ≤ ‖y‖ :=
  (AdmissZeroSpace.norm_le_iff y.norm_nonneg).mpr fun ℓ ω n ↦ by
    by_cases h : (ℓ, ω) ∈ E
    · rw [indicatorZero_of_mem hE y h n]; exact y.pointwise_norm_le ℓ ω n
    · rw [indicatorZero_of_notMem hE y h n, N.norm_zero]; exact y.norm_nonneg

/-- Indicator localization of `x : AdmissWeightedSpace hs N P C hC` to `E : Set (ℕ × ↥s)`. -/
noncomputable def indicatorWeighted {E : Set (ℕ × ↥s)} (hE : MeasurableSet E)
    (x : AdmissWeightedSpace hs N P C hC) : AdmissWeightedSpace hs N P C hC := by
  classical
  refine ⟨fun ℓ ω n ↦ if (ℓ, ω) ∈ E then x ℓ ω n else 0, sm_ite hE x.stronglyMeasurable_toFun,
    fun ℓ ω ↦ by by_cases h : (ℓ, ω) ∈ E <;> simp [h], ⟨‖x‖, fun ℓ ω n ↦ ?_⟩⟩
  by_cases h : (ℓ, ω) ∈ E
  · simp only [h, ↓reduceIte]; exact x.pointwise_norm_le ℓ ω n
  · simp [h, x.norm_nonneg]

/-- Evaluation of `indicatorWeighted` at coordinates `(ℓ, ω) ∈ E`. -/
@[simp, grind =] theorem indicatorWeighted_of_mem {E : Set (ℕ × ↥s)} (hE : MeasurableSet E)
    (x : AdmissWeightedSpace hs N P C hC) {ℓ : ℕ} {ω : ↥s} (hmem : (ℓ, ω) ∈ E) (n : ℕ) :
    indicatorWeighted hE x ℓ ω n = x ℓ ω n := by simp [indicatorWeighted, hmem]

/-- Evaluation of `indicatorWeighted` at coordinates `(ℓ, ω) ∉ E`. -/
@[simp, grind =] theorem indicatorWeighted_of_notMem {E : Set (ℕ × ↥s)} (hE : MeasurableSet E)
    (x : AdmissWeightedSpace hs N P C hC) {ℓ : ℕ} {ω : ↥s} (hmem : (ℓ, ω) ∉ E) (n : ℕ) :
    indicatorWeighted hE x ℓ ω n = 0 := by simp [indicatorWeighted, hmem]

/-- Indicator localization in `AdmissWeightedSpace` does not increase the weighted norm. -/
theorem norm_indicatorWeighted_le {E : Set (ℕ × ↥s)} (hE : MeasurableSet E)
    (x : AdmissWeightedSpace hs N P C hC) : ‖indicatorWeighted hE x‖ ≤ ‖x‖ :=
  (AdmissWeightedSpace.norm_le_iff x.norm_nonneg).mpr fun ℓ ω n ↦ by
    by_cases h : (ℓ, ω) ∈ E
    · rw [indicatorWeighted_of_mem hE x h n]; exact x.pointwise_norm_le ℓ ω n
    · rw [indicatorWeighted_of_notMem hE x h n, N.norm_zero, mul_zero]; exact x.norm_nonneg

/-- Measurable localization identity `𝒯(1_E y) = 1_E(𝒯 y)` for `E : Set (ℕ × ↥s)`. -/
theorem admissSolutionOp_indicator [CompleteSpace X] (hadm : IsAdmissible hs Φ μ_rate N P C hC)
    {E : Set (ℕ × ↥s)} (hE : MeasurableSet E) (y : AdmissZeroSpace hs N) :
    admissSolutionOp hadm (indicatorZero hE y) =
      indicatorWeighted hE (admissSolutionOp hadm y) :=
  (eq_admissSolutionOp_of_solves hadm fun ℓ ω n ↦ by
    by_cases h : (ℓ, ω) ∈ E <;> simp [h, admissSolutionOp_solves hadm y ℓ ω n]).symm

end SolutionAndLocalization
end AdmissSpaceSection
end Papers.arxiv_2410_13697
