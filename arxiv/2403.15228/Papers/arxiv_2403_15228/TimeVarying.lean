module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Sheng Gao, Hao Zhang,
   Carsten W. Scherer, Christian Ebenbauer, "On moment relaxations for linear state feedback
   controller synthesis with non-convex quadratic costs and constraints", arXiv:2403.15228,
   https://arxiv.org/abs/2403.15228. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15228.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Horizon Time-Varying Moment Parametrization and SDP Reformulation

This module formalizes Sections 2, 3, and the inequality relaxation from Section 5 of
Gramlich–Gao–Zhang–Scherer–Ebenbauer (`arXiv:2403.15228`):

* Rademacher realization of any real positive semidefinite covariance matrix `Sv`.
* One-step moment propagation for affine LTV dynamics and affine randomized policies.
* Theorem 3.1 (`thm:controllerParametrization`): exact characterization of realizable
  finite-horizon state-input moment sequences via `S_t ⪰ 0` and
  `F̃_t(S_t, S_{t+1}, Sw_t) = 0`, together with explicit affine randomized controller
  reconstruction.
* Convex SDP reformulation of the finite-horizon quadratic cost and expectation constraints
  (`eq:timeVaryingSynthesis`).
* Remark 3.2: almost-sure determinism of the reconstructed policy when `Sv = 0`.
* Section 5 inequality relaxations: upper and lower PSD bounds on the true closed-loop
  moment sequence when `F̃_t(S_t, S_{t+1}, Sw_t) ⪰ 0` or `⪯ 0`.
-/

namespace Papers.arxiv_2403_15228

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder

public section

variable {n m : Type*}

/-! ### Private integration, measurability, and product-measure helpers -/

private theorem integrable_finset_sum_aux {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω => ∑ a ∈ s, f a ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω => ∑ b ∈ insert a s, f b ω) = fun ω => f a ω + ∑ b ∈ s, f b ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private theorem integral_finset_sum_aux {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ ω, ∑ a ∈ s, f a ω ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω => ∑ b ∈ insert a s, f b ω) = fun ω => f a ω + ∑ b ∈ s, f b ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s f fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha, ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private theorem integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq])]

private theorem hasFiniteSecondMoment_fst {Ω₀ Ω₁ ι : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω₁] {μ₀ : Measure Ω₀} {ν : Measure Ω₁} [IsProbabilityMeasure ν]
    {z : Ω₀ → ι → ℝ} (hz : HasFiniteSecondMoment μ₀ z) :
    HasFiniteSecondMoment (μ₀.prod ν) (fun ω : Ω₀ × Ω₁ => z ω.1) :=
  (hasFiniteSecondMoment_iff (μ₀.prod ν) _).mpr fun i =>
    ((hasFiniteSecondMoment_iff μ₀ z).mp hz i).comp_measurePreserving measurePreserving_fst

private theorem secondMoment_fst {Ω₀ Ω₁ ι : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {ν : Measure Ω₁} [IsProbabilityMeasure ν]
    {z : Ω₀ → ι → ℝ} (hz : HasFiniteSecondMoment μ₀ z) :
    secondMoment (μ₀.prod ν) (fun ω : Ω₀ × Ω₁ => z ω.1) = secondMoment μ₀ z := by
  ext i j; rw [secondMoment_apply, secondMoment_apply]
  exact integral_comp_mp (measurePreserving_fst (μ := μ₀) (ν := ν))
    (g := fun ω₀ => z ω₀ i * z ω₀ j) (hz.integrable_mul i j).aestronglyMeasurable

private theorem measurable_mulVec_coord [Fintype n] (M : Matrix m n ℝ) (i : m) :
    Measurable (fun v : n → ℝ => (M *ᵥ v) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (measurable_pi_apply j)

private theorem measurable_mulVec [Fintype n] (M : Matrix m n ℝ) :
    Measurable (fun v : n → ℝ => M *ᵥ v) :=
  measurable_pi_iff.mpr fun i => measurable_mulVec_coord M i

private theorem measurable_augState : Measurable (augState (n := n)) := by
  refine measurable_pi_iff.mpr fun a => ?_
  cases a with
  | inl _ => simp
  | inr i => simpa using measurable_pi_apply i

private theorem measurable_augStateInput :
    Measurable (fun p : (n → ℝ) × (m → ℝ) => augStateInput p.1 p.2) := by
  refine measurable_pi_iff.mpr fun a => ?_
  cases a with
  | inl b =>
    have h : (fun p : (n → ℝ) × (m → ℝ) => augStateInput p.1 p.2 (Sum.inl b)) =
        (fun v : Unit ⊕ n → ℝ => v b) ∘ augState ∘ Prod.fst := by ext p; simp
    rw [h]; exact (measurable_pi_apply b).comp (measurable_augState.comp measurable_fst)
  | inr j =>
    have h : (fun p : (n → ℝ) × (m → ℝ) => augStateInput p.1 p.2 (Sum.inr j)) =
        (fun v : m → ℝ => v j) ∘ Prod.snd := by ext p; simp
    rw [h]; exact (measurable_pi_apply j).comp measurable_snd

private theorem indepFun_prod_fst {Ω₀ Ω₁ β γ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    [MeasurableSpace β] [MeasurableSpace γ] {μ₀ : Measure Ω₀} {ν : Measure Ω₁}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] {F : Ω₀ → β} {G : Ω₀ → γ}
    (hF : Measurable F) (hG : Measurable G) (hFG : IndepFun F G μ₀) :
    IndepFun (fun ω : Ω₀ × Ω₁ => (F ω.1, ω.2)) (fun ω : Ω₀ × Ω₁ => G ω.1) (μ₀.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  have h1 : MeasurableSet ((fun ω : Ω₀ × Ω₁ => (F ω.1, ω.2)) ⁻¹' s) :=
    hs.preimage ((hF.comp measurable_fst).prodMk measurable_snd)
  have h2 : MeasurableSet ((fun ω : Ω₀ × Ω₁ => G ω.1) ⁻¹' t) := ht.preimage (hG.comp measurable_fst)
  rw [Measure.prod_apply_symm (h1.inter h2), Measure.prod_apply_symm h1, Measure.prod_apply_symm h2]
  have hsec : ∀ ω₁ : Ω₁,
      μ₀ ((fun ω₀ => (ω₀, ω₁)) ⁻¹' ((fun ω : Ω₀ × Ω₁ => (F ω.1, ω.2)) ⁻¹' s ∩
        (fun ω : Ω₀ × Ω₁ => G ω.1) ⁻¹' t)) =
      μ₀ ((fun ω₀ => (ω₀, ω₁)) ⁻¹' ((fun ω : Ω₀ × Ω₁ => (F ω.1, ω.2)) ⁻¹' s)) *
        μ₀ (G ⁻¹' t) := fun ω₁ =>
    (indepFun_iff_measure_inter_preimage_eq_mul.mp hFG) {y : β | (y, ω₁) ∈ s} t
      (hs.preimage (measurable_id.prodMk measurable_const)) ht
  simp_rw [hsec]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_right h1)]
  change _ * μ₀ (G ⁻¹' t) = _ * ∫⁻ _ : Ω₁, μ₀ (G ⁻¹' t) ∂ν; simp

private theorem indepFun_prod_snd {Ω₀ Ω₁ β γ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    [MeasurableSpace β] [MeasurableSpace γ] {μ₀ : Measure Ω₀} {ν : Measure Ω₁}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] {F : Ω₁ → β} {G : Ω₁ → γ}
    (hF : Measurable F) (hG : Measurable G) (hFG : IndepFun F G ν) :
    IndepFun (fun ω : Ω₀ × Ω₁ => (ω.1, F ω.2)) (fun ω : Ω₀ × Ω₁ => G ω.2) (μ₀.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  have h1 : MeasurableSet ((fun ω : Ω₀ × Ω₁ => (ω.1, F ω.2)) ⁻¹' s) :=
    hs.preimage (measurable_fst.prodMk (hF.comp measurable_snd))
  have h2 : MeasurableSet ((fun ω : Ω₀ × Ω₁ => G ω.2) ⁻¹' t) := ht.preimage (hG.comp measurable_snd)
  rw [Measure.prod_apply (h1.inter h2), Measure.prod_apply h1, Measure.prod_apply h2]
  have hsec : ∀ ω₀ : Ω₀,
      ν ((fun ω₁ => (ω₀, ω₁)) ⁻¹' ((fun ω : Ω₀ × Ω₁ => (ω.1, F ω.2)) ⁻¹' s ∩
        (fun ω : Ω₀ × Ω₁ => G ω.2) ⁻¹' t)) =
      ν ((fun ω₁ => (ω₀, ω₁)) ⁻¹' ((fun ω : Ω₀ × Ω₁ => (ω.1, F ω.2)) ⁻¹' s)) *
        ν (G ⁻¹' t) := fun ω₀ =>
    (indepFun_iff_measure_inter_preimage_eq_mul.mp hFG) {y : β | (ω₀, y) ∈ s} t
      (hs.preimage (measurable_const.prodMk measurable_id)) ht
  simp_rw [hsec]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left h1)]
  change _ * ν (G ⁻¹' t) = _ * ∫⁻ _ : Ω₀, ν (G ⁻¹' t) ∂μ₀; simp

private theorem indepFun_fst_snd_prod {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ₀ : Measure Ω₀} {ν : Measure Ω₁} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : Ω₀ × Ω₁ → Ω₀) (Prod.snd : Ω₀ × Ω₁ → Ω₁) (μ₀.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  change (μ₀.prod ν) (s ×ˢ t) = _
  rw [Measure.prod_prod, ← Measure.map_apply measurable_fst hs, Measure.map_fst_prod,
    ← Measure.map_apply measurable_snd ht, Measure.map_snd_prod]; simp

/-! ### Rademacher realization of positive semidefinite covariance matrices -/

/-- Symmetric Bernoulli (Rademacher) probability measure on `Bool`. -/
noncomputable def rademacherBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem rademacherBoolMeasure_def :
    rademacherBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

instance instIsProbabilityMeasureRademacherBoolMeasure :
    IsProbabilityMeasure rademacherBoolMeasure := by
  constructor; rw [rademacherBoolMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

/-- Independent product Rademacher probability measure on `m → Bool`. -/
noncomputable def rademacherVecMeasure (m : Type*) [Fintype m] : Measure (m → Bool) :=
  Measure.pi (fun _ : m => rademacherBoolMeasure)

theorem rademacherVecMeasure_def (m : Type*) [Fintype m] :
    rademacherVecMeasure m = Measure.pi (fun _ : m => rademacherBoolMeasure) := by rfl

instance instIsProbabilityMeasureRademacherVecMeasure (m : Type*) [Fintype m] :
    IsProbabilityMeasure (rademacherVecMeasure m) := by
  rw [rademacherVecMeasure_def]; infer_instance

/-- Finite-horizon independent sequence of Rademacher vector measures on
`Fin (N + 1) → m → Bool`. -/
noncomputable def rademacherSeqMeasure (N : ℕ) (m : Type*) [Fintype m] :
    Measure (Fin (N + 1) → m → Bool) :=
  Measure.pi (fun _ : Fin (N + 1) => rademacherVecMeasure m)

theorem rademacherSeqMeasure_def (N : ℕ) (m : Type*) [Fintype m] :
    rademacherSeqMeasure N m = Measure.pi (fun _ : Fin (N + 1) => rademacherVecMeasure m) := by
  rfl

instance instIsProbabilityMeasureRademacherSeqMeasure (N : ℕ) (m : Type*) [Fintype m] :
    IsProbabilityMeasure (rademacherSeqMeasure N m) := by
  rw [rademacherSeqMeasure_def]; infer_instance

/-- Rademacher sign map sending `true ↦ 1` and `false ↦ -1`. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

theorem rademacherSign_def (b : Bool) : rademacherSign b = if b then 1 else -1 := by rfl

@[simp] theorem rademacherSign_true : rademacherSign true = 1 := by rfl
@[simp] theorem rademacherSign_false : rademacherSign false = -1 := by rfl
@[simp] theorem rademacherSign_mul_self (b : Bool) : rademacherSign b * rademacherSign b = 1 := by
  cases b <;> norm_num

private theorem integral_rademacherSign_bool :
    ∫ b, rademacherSign b ∂rademacherBoolMeasure = 0 := by
  rw [rademacherBoolMeasure_def, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  · norm_num [ENNReal.toReal_div]
  · exact (integrable_dirac (by norm_num)).smul_measure (by simp)
  · exact (integrable_dirac (by norm_num)).smul_measure (by simp)

private theorem rademacherSignVec_hasFiniteSecondMoment [Fintype m] :
    HasFiniteSecondMoment (rademacherVecMeasure m) (fun b j => rademacherSign (b j)) := by
  rw [hasFiniteSecondMoment_iff]; intro j
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun b => ?_)
  cases b j <;> simp

private theorem integral_rademacherSign_vec [Fintype m] (j : m) :
    ∫ b, rademacherSign (b j) ∂rademacherVecMeasure m = 0 := by
  have hmp : MeasurePreserving (Function.eval j)
      (rademacherVecMeasure m) rademacherBoolMeasure := by
    rw [rademacherVecMeasure_def]; exact measurePreserving_eval _ j
  rw [integral_comp_mp hmp Measurable.of_discrete.aestronglyMeasurable]
  exact integral_rademacherSign_bool

private theorem secondMoment_rademacherSignVec [Fintype m] [DecidableEq m] :
    secondMoment (rademacherVecMeasure m) (fun b j => rademacherSign (b j)) =
      (1 : Matrix m m ℝ) := by
  ext i j; rw [secondMoment_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · have hi : iIndepFun (fun (k : m) (b : m → Bool) => b k) (rademacherVecMeasure m) := by
      rw [rademacherVecMeasure_def]
      exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have hind : IndepFun (fun b : m → Bool => rademacherSign (b i))
        (fun b : m → Bool => rademacherSign (b j)) (rademacherVecMeasure m) :=
      (hi.indepFun h).comp (Measurable.of_discrete : Measurable rademacherSign)
        (Measurable.of_discrete : Measurable rademacherSign)
    rw [hind.integral_fun_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aestronglyMeasurable, integral_rademacherSign_vec i, zero_mul]

/-- Random vector realizing a positive semidefinite covariance matrix `Sv` via the matrix square
root applied to independent Rademacher signs. -/
noncomputable def rademacherVec [Fintype m] [DecidableEq m]
    (Sv : Matrix m m ℝ) (b : m → Bool) : m → ℝ :=
  CFC.sqrt Sv *ᵥ (fun j => rademacherSign (b j))

theorem rademacherVec_def [Fintype m] [DecidableEq m] (Sv : Matrix m m ℝ) :
    rademacherVec Sv = fun b => CFC.sqrt Sv *ᵥ (fun j => rademacherSign (b j)) := by rfl

theorem rademacherVec_measurable [Fintype m] [DecidableEq m] (Sv : Matrix m m ℝ) :
    Measurable (rademacherVec Sv) := Measurable.of_discrete

theorem rademacherVec_hasFiniteSecondMoment [Fintype m] [DecidableEq m] (Sv : Matrix m m ℝ) :
    HasFiniteSecondMoment (rademacherVecMeasure m) (rademacherVec Sv) := by
  rw [rademacherVec_def]; exact rademacherSignVec_hasFiniteSecondMoment.mulVec (CFC.sqrt Sv)

theorem integral_rademacherVec_eq_zero [Fintype m] [DecidableEq m] (Sv : Matrix m m ℝ) (j : m) :
    ∫ b, rademacherVec Sv b j ∂rademacherVecMeasure m = 0 := by
  rw [rademacherVec_def]; simp only [Matrix.mulVec, dotProduct]
  refine (integral_finset_sum_aux Finset.univ
    (fun k (b : m → Bool) => CFC.sqrt Sv j k * rademacherSign (b k))
    (fun k _ => (rademacherSignVec_hasFiniteSecondMoment.integrable_coord k).const_mul _)).trans ?_
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul, integral_rademacherSign_vec k, mul_zero]

theorem secondMoment_rademacherVec [Fintype m] [DecidableEq m]
    {Sv : Matrix m m ℝ} (hSv : Sv.PosSemidef) :
    secondMoment (rademacherVecMeasure m) (rademacherVec Sv) = Sv := by
  rw [rademacherVec_def, secondMoment_mulVec rademacherSignVec_hasFiniteSecondMoment,
    secondMoment_rademacherSignVec, Matrix.mul_one, hSv.sqrt_mul_transpose_sqrt]

private theorem indepFun_rademacherSeq_prefix [Fintype m] (N : ℕ) {t : ℕ} (ht : t ≤ N) :
    IndepFun (fun ξ : Fin (N + 1) → m → Bool =>
        fun s : Fin t => ξ ⟨s.1, Nat.lt_succ_of_lt (lt_of_lt_of_le s.2 ht)⟩)
      (fun ξ : Fin (N + 1) → m → Bool => ξ ⟨t, Nat.lt_succ_of_le ht⟩)
      (rademacherSeqMeasure N m) := by
  have hi : iIndepFun (fun (k : Fin (N + 1)) (ξ : Fin (N + 1) → m → Bool) => ξ k)
      (rademacherSeqMeasure N m) := by
    rw [rademacherSeqMeasure_def]
    exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun k : Fin (N + 1) => k.1 < t
  let T : Finset (Fin (N + 1)) := {⟨t, Nat.lt_succ_of_le ht⟩}
  have hST : Disjoint S T := by rw [Finset.disjoint_singleton_right]; simp [S]
  let φ : (S → m → Bool) → (Fin t → m → Bool) := fun g s =>
    g ⟨⟨s.1, Nat.lt_succ_of_lt (lt_of_lt_of_le s.2 ht)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
  let ψ : (T → m → Bool) → (m → Bool) := fun g =>
    g ⟨⟨t, Nat.lt_succ_of_le ht⟩, Finset.mem_singleton_self _⟩
  exact (hi.indepFun_finset S T hST fun k => measurable_pi_apply k).comp
    (Measurable.of_discrete : Measurable φ) (Measurable.of_discrete : Measurable ψ)

/-! ### One-step moment propagation lemmas -/

/-- One-step propagation of the augmented state second moment under affine LTV dynamics with
independent zero-mean additive disturbance `w`. -/
theorem augStateMoment_step_eq {Ω : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {x : Ω → n → ℝ} {u : Ω → m → ℝ} {w : Ω → n → ℝ}
    (hx : HasFiniteSecondMoment μ x) (hu : HasFiniteSecondMoment μ u)
    (hw : HasFiniteSecondMoment μ w)
    (hindep : IndepFun (fun ω => augStateInput (x ω) (u ω)) w μ)
    (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0) :
    augStateMoment μ (fun ω => f + A *ᵥ x ω + B *ᵥ u ω + w ω) =
      dynamicsMatrix f A B * stateInputMoment μ x u * (dynamicsMatrix f A B)ᵀ +
        noiseBlock (secondMoment μ w) := by
  let y : Ω → Unit ⊕ n → ℝ := fun ω => dynamicsMatrix f A B *ᵥ augStateInput (x ω) (u ω)
  let z : Ω → Unit ⊕ n → ℝ := fun ω => Sum.elim (fun _ => (0 : ℝ)) (w ω)
  have hsplit : (fun ω => augState (f + A *ᵥ x ω + B *ᵥ u ω + w ω)) = fun ω => y ω + z ω := by
    ext ω a; have hdyn := congr_fun (dynamicsMatrix_mulVec f A B (x ω) (u ω)) a
    cases a <;> simp [y, z, hdyn]
  have hy : HasFiniteSecondMoment μ y := (hx.augStateInput hu).mulVec (dynamicsMatrix f A B)
  have hz : HasFiniteSecondMoment μ z := (hasFiniteSecondMoment_iff μ z).mpr fun a => by
    cases a with | inl _ => simp [z] | inr i => exact (hasFiniteSecondMoment_iff μ w).mp hw i
  have hcross : ∀ a b : Unit ⊕ n, ∫ ω, y ω a * z ω b ∂μ = 0 := fun a b => by
    cases b with
    | inl _ => simp [z]
    | inr j =>
      have hind_ab : IndepFun (fun ω => y ω a) (fun ω => w ω j) μ :=
        hindep.comp (measurable_mulVec_coord (dynamicsMatrix f A B) a) (measurable_pi_apply j)
      simpa [z] using (hind_ab.integral_fun_mul_eq_mul_integral
        ((hasFiniteSecondMoment_iff μ y).mp hy a).aestronglyMeasurable
        ((hasFiniteSecondMoment_iff μ w).mp hw j).aestronglyMeasurable).trans
        (by rw [hmean j, mul_zero])
  rw [augStateMoment_def, hsplit, secondMoment_add_of_zero_cross hy hz hcross,
    secondMoment_mulVec (hx.augStateInput hu), ← stateInputMoment_def]
  congr 1; ext a b; cases a <;> cases b <;> simp [z]

/-- State-input moment matrix generated by an affine randomized policy `u = k¹ + K² x + v`
with zero-mean additive randomization `v` independent of `x`. -/
theorem stateInputMoment_affine_policy_eq {Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (k1 : m → ℝ) (K2 : Matrix m n ℝ) {x : Ω → n → ℝ} {v : Ω → m → ℝ}
    (hx : HasFiniteSecondMoment μ x) (hv : HasFiniteSecondMoment μ v)
    (hindep : IndepFun x v μ) (hmean : ∀ j, ∫ ω, v ω j ∂μ = 0) :
    stateInputMoment μ x (fun ω => k1 + K2 *ᵥ x ω + v ω) =
      Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2) *
        augStateMoment μ x *
        (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2))ᵀ +
      Matrix.fromBlocks (0 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) 0 0 (secondMoment μ v) := by
  let L := Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix k1 K2)
  let y : Ω → (Unit ⊕ n) ⊕ m → ℝ := fun ω => L *ᵥ augState (x ω)
  let z : Ω → (Unit ⊕ n) ⊕ m → ℝ := fun ω => Sum.elim (fun _ => (0 : ℝ)) (v ω)
  have hsplit : (fun ω => augStateInput (x ω) (k1 + K2 *ᵥ x ω + v ω)) = fun ω => y ω + z ω := by
    ext ω a; cases a with
    | inl b => simp [y, z, L]
    | inr j =>
      have hg := congr_fun (gainMatrix_mulVec k1 K2 (x ω)) j
      simp [y, z, L, Matrix.mulVec, dotProduct] at hg ⊢
  have hy : HasFiniteSecondMoment μ y := hx.augState.mulVec L
  have hz : HasFiniteSecondMoment μ z := (hasFiniteSecondMoment_iff μ z).mpr fun a => by
    cases a with | inl _ => simp [z] | inr j => exact (hasFiniteSecondMoment_iff μ v).mp hv j
  have hcross : ∀ a b : (Unit ⊕ n) ⊕ m, ∫ ω, y ω a * z ω b ∂μ = 0 := fun a b => by
    cases b with
    | inl _ => simp [z]
    | inr j =>
      have hind_ab : IndepFun (fun ω => y ω a) (fun ω => v ω j) μ :=
        hindep.comp ((measurable_mulVec_coord L a).comp measurable_augState) (measurable_pi_apply j)
      simpa [z] using (hind_ab.integral_fun_mul_eq_mul_integral
        ((hasFiniteSecondMoment_iff μ y).mp hy a).aestronglyMeasurable
        ((hasFiniteSecondMoment_iff μ v).mp hv j).aestronglyMeasurable).trans
        (by rw [hmean j, mul_zero])
  rw [stateInputMoment_def, hsplit, secondMoment_add_of_zero_cross hy hz hcross,
    secondMoment_mulVec hx.augState, ← augStateMoment_def]
  congr 1; ext a b; cases a <;> cases b <;> simp [z]

/-! ### Finite-horizon moment parametrization (Theorem 3.1) -/

/-- Forward direction of the moment parametrization: any causal finite-horizon control policy
generates a sequence of positive semidefinite state-input moment matrices matching the initial
state moment and satisfying the linear moment propagation equations. -/
theorem moment_cond_of_policy {Ω : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype m]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (N : ℕ) (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x0 : Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx0 : HasFiniteSecondMoment μ x0) (hu : ∀ t ≤ N, HasFiniteSecondMoment μ (u t))
    (hw : ∀ t < N, HasFiniteSecondMoment μ (w t)) (hw_mean : ∀ t < N, ∀ i, ∫ ω, w t ω i ∂μ = 0)
    (hindep : ∀ t < N, IndepFun (fun ω => augStateInput
      (stateTrajectory f A B (x0 ω) (fun s => u s ω) (fun s => w s ω) t) (u t ω)) (w t) μ) :
    let x := fun t ω => stateTrajectory f A B (x0 ω) (fun s => u s ω) (fun s => w s ω) t
    let S := fun t => stateInputMoment μ (x t) (u t)
    (S 0).toBlocks₁₁ = augStateMoment μ x0 ∧ (∀ t ≤ N, (S t).PosSemidef) ∧
      (∀ t < N, momentOperator (f t) (A t) (B t) (S t) (S (t + 1)) (secondMoment μ (w t)) = 0) := by
  intro x S
  have hx0_eq : x 0 = x0 := by ext ω i; simp [x]
  have hx_succ : ∀ t, x (t + 1) = fun ω => f t + A t *ᵥ x t ω + B t *ᵥ u t ω + w t ω := fun t => by
    ext ω i; simp [x]
  have hx : ∀ t ≤ N, HasFiniteSecondMoment μ (x t) := by
    intro t; induction t with
    | zero => intro _; rw [hx0_eq]; exact hx0
    | succ t ih =>
      intro ht; have ht' := Nat.lt_of_succ_le ht; rw [hx_succ t]
      exact ((((HasFiniteSecondMoment.const (f t)).add ((ih (le_of_lt ht')).mulVec (A t))).add
        ((hu t (le_of_lt ht')).mulVec (B t))).add (hw t ht'))
  refine ⟨?_, ?_, ?_⟩
  · change (stateInputMoment μ (x 0) (u 0)).toBlocks₁₁ = augStateMoment μ x0
    rw [stateInputMoment_toBlocks₁₁, hx0_eq]
  · intro t ht; change (stateInputMoment μ (x t) (u t)).PosSemidef
    rw [stateInputMoment_def]; exact secondMoment_posSemidef ((hx t ht).augStateInput (hu t ht))
  · intro t ht; rw [momentOperator_def]
    change (stateInputMoment μ (x (t + 1)) (u (t + 1))).toBlocks₁₁ -
      dynamicsMatrix (f t) (A t) (B t) * stateInputMoment μ (x t) (u t) *
        (dynamicsMatrix (f t) (A t) (B t))ᵀ - noiseBlock (secondMoment μ (w t)) = 0
    rw [stateInputMoment_toBlocks₁₁, hx_succ t,
      augStateMoment_step_eq (f t) (A t) (B t) (hx t (le_of_lt ht)) (hu t (le_of_lt ht))
        (hw t ht) (hindep t ht) (hw_mean t ht)]
    abel

/-- Core policy reconstruction from any sequence of PSD matrices `S t` (`t ≤ N`) on a base
stochastic system `(Ω₀, μ₀, x0, w)`, providing the affine randomized closed-loop policy on
`Ω₀ × (Fin (N + 1) → m → Bool)` together with exact moment-difference identities. -/
private theorem exists_reconstructed_policy_core {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [Fintype n] [Fintype m] [DecidableEq n] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (N : ℕ) (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x0 : Ω₀ → n → ℝ) (w : ℕ → Ω₀ → n → ℝ)
    (hx0 : HasFiniteSecondMoment μ₀ x0) (hx0_meas : Measurable x0)
    (hw : ∀ t < N, HasFiniteSecondMoment μ₀ (w t)) (hw_meas : ∀ t < N, Measurable (w t))
    (hw_mean : ∀ t < N, ∀ i, ∫ ω, w t ω i ∂μ₀ = 0)
    (hw_indep : ∀ t < N, IndepFun (fun ω => (x0 ω, fun s : Fin t => w s ω)) (w t) μ₀)
    (S : ℕ → Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ) (hS_psd : ∀ t ≤ N, (S t).PosSemidef) :
    ∃ (k1 : ℕ → m → ℝ) (K2 : ℕ → Matrix m n ℝ) (Sv : ℕ → Matrix m m ℝ)
      (v : ℕ → Ω₀ × (Fin (N + 1) → m → Bool) → m → ℝ),
      let μ := μ₀.prod (rademacherSeqMeasure N m)
      let x := fun t (ω : Ω₀ × (Fin (N + 1) → m → Bool)) =>
        closedLoopState f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
      let u := fun t (ω : Ω₀ × (Fin (N + 1) → m → Bool)) =>
        closedLoopInput f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
      (∀ t ≤ N, IsControllerParams (S t) (k1 t) (K2 t) (Sv t)) ∧
      (∀ t ≤ N, HasFiniteSecondMoment μ (v t) ∧
        (∀ j, ∫ ω, v t ω j ∂μ = 0) ∧ secondMoment μ (v t) = Sv t) ∧
      (∀ t ≤ N, HasFiniteSecondMoment μ (x t) ∧ HasFiniteSecondMoment μ (u t)) ∧
      (∀ t ≤ N, IndepFun (fun ω : Ω₀ × (Fin (N + 1) → m → Bool) =>
        (x0 ω.1, fun s : Fin N => w s ω.1)) (v t) μ) ∧
      (∀ t ≤ N, IndepFun (x t) (v t) μ) ∧
      (∀ t < N, IndepFun (fun ω => augStateInput (x t ω) (u t ω)) (fun ω => w t ω.1) μ) ∧
      augStateMoment μ (x 0) = augStateMoment μ₀ x0 ∧
      (∀ t ≤ N, S t - stateInputMoment μ (x t) (u t) =
        Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix (k1 t) (K2 t)) *
          ((S t).toBlocks₁₁ - augStateMoment μ (x t)) *
          (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix (k1 t) (K2 t)))ᵀ) ∧
      (∀ t < N, (S (t + 1)).toBlocks₁₁ - augStateMoment μ (x (t + 1)) =
        momentOperator (f t) (A t) (B t) (S t) (S (t + 1)) (secondMoment μ₀ (w t)) +
          dynamicsMatrix (f t) (A t) (B t) * (S t - stateInputMoment μ (x t) (u t)) *
            (dynamicsMatrix (f t) (A t) (B t))ᵀ) := by
  classical
  let Ω := Ω₀ × (Fin (N + 1) → m → Bool)
  let μ : Measure Ω := μ₀.prod (rademacherSeqMeasure N m)
  have hex : ∀ t : ℕ, ∃ p : (m → ℝ) × Matrix m n ℝ × Matrix m m ℝ,
      t ≤ N → IsControllerParams (S t) p.1 p.2.1 p.2.2 := fun t =>
    if ht : t ≤ N then
      let ⟨k1, K2, Sv, hK⟩ := exists_controllerParams_of_posSemidef (hS_psd t ht)
      ⟨(k1, K2, Sv), fun _ => hK⟩
    else ⟨(0, 0, 0), fun h => (ht h).elim⟩
  let k1 := fun t => (Classical.choose (hex t)).1
  let K2 := fun t => (Classical.choose (hex t)).2.1
  let Sv := fun t => (Classical.choose (hex t)).2.2
  have hK : ∀ t ≤ N, IsControllerParams (S t) (k1 t) (K2 t) (Sv t) :=
    fun t ht => Classical.choose_spec (hex t) ht
  let v : ℕ → Ω → m → ℝ := fun t ω =>
    if ht : t ≤ N then rademacherVec (Sv t) (ω.2 ⟨t, Nat.lt_succ_of_le ht⟩) else 0
  let x := fun t (ω : Ω) =>
    closedLoopState f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
  let u := fun t (ω : Ω) =>
    closedLoopInput f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
  have hx0_eq : x 0 = fun ω => x0 ω.1 := by ext ω i; simp [x]
  have hu_eq : ∀ t, u t = fun ω => k1 t + K2 t *ᵥ x t ω + v t ω := fun t => by
    ext ω j; simp [u, x, closedLoopInput_def]
  have hx_succ : ∀ t, x (t + 1) = fun ω => f t + A t *ᵥ x t ω + B t *ᵥ u t ω + w t ω.1 :=
    fun t => by ext ω i; simp [x, u, closedLoopInput_def]
  have hmp_eval : ∀ (t : ℕ) (ht : t ≤ N),
      MeasurePreserving (fun ω : Ω => ω.2 ⟨t, Nat.lt_succ_of_le ht⟩) μ
        (rademacherVecMeasure m) := fun t ht => by
    have hev : MeasurePreserving (Function.eval ⟨t, Nat.lt_succ_of_le ht⟩)
        (rademacherSeqMeasure N m) (rademacherVecMeasure m) := by
      rw [rademacherSeqMeasure_def]; exact measurePreserving_eval _ _
    exact hev.comp measurePreserving_snd
  have hv_props : ∀ t ≤ N, HasFiniteSecondMoment μ (v t) ∧
      (∀ j, ∫ ω, v t ω j ∂μ = 0) ∧ secondMoment μ (v t) = Sv t := fun t ht => by
    have hv_eq : v t = fun ω => rademacherVec (Sv t) (ω.2 ⟨t, Nat.lt_succ_of_le ht⟩) := by
      ext ω j; simp [v, ht]
    refine ⟨(hasFiniteSecondMoment_iff μ _).mpr fun j => ?_, fun j => ?_, ?_⟩
    · rw [hv_eq]
      exact ((hasFiniteSecondMoment_iff _ _).mp (rademacherVec_hasFiniteSecondMoment (Sv t)) j)
        |>.comp_measurePreserving (hmp_eval t ht)
    · rw [hv_eq]; change ∫ ω, rademacherVec (Sv t) (ω.2 ⟨t, Nat.lt_succ_of_le ht⟩) j ∂μ = 0
      rw [integral_comp_mp (hmp_eval t ht) (g := fun b => rademacherVec (Sv t) b j)
        Measurable.of_discrete.aestronglyMeasurable]
      exact integral_rademacherVec_eq_zero (Sv t) j
    · ext i j; rw [secondMoment_apply, hv_eq]
      change ∫ ω, rademacherVec (Sv t) (ω.2 ⟨t, Nat.lt_succ_of_le ht⟩) i *
        rademacherVec (Sv t) (ω.2 ⟨t, Nat.lt_succ_of_le ht⟩) j ∂μ = Sv t i j
      rw [integral_comp_mp (hmp_eval t ht)
        (g := fun b => rademacherVec (Sv t) b i * rademacherVec (Sv t) b j)
        Measurable.of_discrete.aestronglyMeasurable]
      simpa only [secondMoment_apply] using congr_fun (congr_fun
        (secondMoment_rademacherVec ((isControllerParams_iff .. |>.mp (hK t ht)).2.2)) i) j
  have hw_mean_prod : ∀ t < N, ∀ i, ∫ ω, w t ω.1 i ∂μ = 0 := fun t ht i => by
    rw [integral_comp_mp (measurePreserving_fst (μ := μ₀) (ν := rademacherSeqMeasure N m))
      (g := fun ω₀ => w t ω₀ i)
      ((hasFiniteSecondMoment_iff μ₀ (w t)).mp (hw t ht) i).aestronglyMeasurable]
    exact hw_mean t ht i
  have hx0_mom_prod : augStateMoment μ (x 0) = augStateMoment μ₀ x0 := by
    rw [hx0_eq, augStateMoment_def, augStateMoment_def]
    exact secondMoment_fst hx0.augState
  have hxu_fin : ∀ t ≤ N, HasFiniteSecondMoment μ (x t) ∧ HasFiniteSecondMoment μ (u t) := by
    intro t; induction t with
    | zero =>
      intro ht; have hx0' : HasFiniteSecondMoment μ (x 0) := by
        rw [hx0_eq]; exact hasFiniteSecondMoment_fst hx0
      refine ⟨hx0', ?_⟩; rw [hu_eq 0]
      exact ((HasFiniteSecondMoment.const (k1 0)).add (hx0'.mulVec (K2 0))).add (hv_props 0 ht).1
    | succ t ih =>
      intro ht; have ht' := Nat.lt_of_succ_le ht; obtain ⟨hxt, hut⟩ := ih (le_of_lt ht')
      have hxs : HasFiniteSecondMoment μ (x (t + 1)) := by
        rw [hx_succ t]
        exact ((((HasFiniteSecondMoment.const (f t)).add (hxt.mulVec (A t))).add
          (hut.mulVec (B t))).add (hasFiniteSecondMoment_fst (hw t ht')))
      refine ⟨hxs, ?_⟩; rw [hu_eq (t + 1)]
      exact ((HasFiniteSecondMoment.const (k1 (t + 1))).add (hxs.mulVec (K2 (t + 1)))).add
        (hv_props (t + 1) ht).1
  have hv_indep_data :
      ∀ t ≤ N, IndepFun (fun ω : Ω => (x0 ω.1, fun s : Fin N => w s ω.1)) (v t) μ := fun t ht => by
    have hm1 : Measurable (fun ω₀ : Ω₀ => (x0 ω₀, fun s : Fin N => w s ω₀)) :=
      hx0_meas.prodMk (measurable_pi_iff.mpr fun s => hw_meas s.1 s.2)
    have hm2 : Measurable (fun ξ : Fin (N + 1) → m → Bool =>
        rademacherVec (Sv t) (ξ ⟨t, Nat.lt_succ_of_le ht⟩)) := Measurable.of_discrete
    have hv_eq : v t = (fun ξ : Fin (N + 1) → m → Bool =>
        rademacherVec (Sv t) (ξ ⟨t, Nat.lt_succ_of_le ht⟩)) ∘ Prod.snd := by ext ω j; simp [v, ht]
    rw [hv_eq]
    exact (indepFun_fst_snd_prod (μ₀ := μ₀) (ν := rademacherSeqMeasure N m)).comp hm1 hm2
  have hx_factor : ∀ (t : ℕ) (ht : t ≤ N),
      ∃ Φ : ((n → ℝ) × (Fin t → n → ℝ)) × (Fin t → m → Bool) → n → ℝ, Measurable Φ ∧
        x t = fun ω : Ω => Φ ((x0 ω.1, fun s : Fin t => w s ω.1),
          fun s : Fin t => ω.2 ⟨s.1, Nat.lt_succ_of_lt (lt_of_lt_of_le s.2 ht)⟩) := by
    intro t; induction t with
    | zero => intro _; exact ⟨fun p => p.1.1, measurable_fst.comp measurable_fst, hx0_eq⟩
    | succ t ih =>
      intro ht; have ht' := Nat.lt_of_succ_le ht; obtain ⟨Φ, hΦ_m, hΦ_eq⟩ := ih (le_of_lt ht')
      let D := ((n → ℝ) × (Fin (t + 1) → n → ℝ)) × (Fin (t + 1) → m → Bool)
      let prev : D → ((n → ℝ) × (Fin t → n → ℝ)) × (Fin t → m → Bool) := fun p =>
        ((p.1.1, fun s : Fin t => p.1.2 ⟨s.1, Nat.lt_succ_of_lt s.2⟩),
          fun s : Fin t => p.2 ⟨s.1, Nat.lt_succ_of_lt s.2⟩)
      have hprev_m : Measurable prev :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun s =>
          (measurable_pi_apply (⟨s.1, Nat.lt_succ_of_lt s.2⟩ : Fin (t + 1))).comp
            (measurable_snd.comp measurable_fst))).prodMk
          ((Measurable.of_discrete : Measurable (fun ξ : Fin (t + 1) → m → Bool =>
            fun s : Fin t => ξ ⟨s.1, Nat.lt_succ_of_lt s.2⟩)).comp measurable_snd)
      let Ψ : D → n → ℝ := fun p =>
        let xt := Φ (prev p)
        f t + A t *ᵥ xt + B t *ᵥ (k1 t + K2 t *ᵥ xt +
          rademacherVec (Sv t) (p.2 ⟨t, Nat.lt_succ_self t⟩)) + p.1.2 ⟨t, Nat.lt_succ_self t⟩
      have hxt_m : Measurable (fun p : D => Φ (prev p)) := hΦ_m.comp hprev_m
      have hvt_m : Measurable (fun p : D => rademacherVec (Sv t) (p.2 ⟨t, Nat.lt_succ_self t⟩)) :=
        (Measurable.of_discrete : Measurable (fun ξ : Fin (t + 1) → m → Bool =>
          rademacherVec (Sv t) (ξ ⟨t, Nat.lt_succ_self t⟩))).comp measurable_snd
      have hwt_m : Measurable (fun p : D => p.1.2 ⟨t, Nat.lt_succ_self t⟩) :=
        (measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))).comp
          (measurable_snd.comp measurable_fst)
      have hΨ_m : Measurable Ψ :=
        (((measurable_const.add ((measurable_mulVec (A t)).comp hxt_m)).add
          ((measurable_mulVec (B t)).comp
            ((measurable_const.add ((measurable_mulVec (K2 t)).comp hxt_m)).add hvt_m))).add hwt_m)
      refine ⟨Ψ, hΨ_m, ?_⟩; ext ω i
      have hvt_eq : v t ω = rademacherVec (Sv t) (ω.2 ⟨t, Nat.lt_succ_of_le (le_of_lt ht')⟩) := by
        simp [v, le_of_lt ht']
      rw [congr_fun (hx_succ t) ω, congr_fun (hu_eq t) ω, hvt_eq, hΦ_eq]
  have hx_indep_v : ∀ t ≤ N, IndepFun (x t) (v t) μ := fun t ht => by
    obtain ⟨Φ, hΦ_m, hΦ_eq⟩ := hx_factor t ht
    have hbase := indepFun_prod_snd (μ₀ := μ₀) (ν := rademacherSeqMeasure N m)
      (F := fun ξ : Fin (N + 1) → m → Bool =>
        fun s : Fin t => ξ ⟨s.1, Nat.lt_succ_of_lt (lt_of_lt_of_le s.2 ht)⟩)
      (G := fun ξ : Fin (N + 1) → m → Bool => ξ ⟨t, Nat.lt_succ_of_le ht⟩)
      Measurable.of_discrete Measurable.of_discrete (indepFun_rademacherSeq_prefix N ht)
    have hΨ_m : Measurable (fun p : Ω₀ × (Fin t → m → Bool) =>
        Φ ((x0 p.1, fun s : Fin t => w s p.1), p.2)) :=
      hΦ_m.comp (((hx0_meas.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun s : Fin t =>
        (hw_meas s.1 (lt_of_lt_of_le s.2 ht)).comp measurable_fst)).prodMk measurable_snd)
    have hv_eq : v t = fun ω => rademacherVec (Sv t) (ω.2 ⟨t, Nat.lt_succ_of_le ht⟩) := by
      ext ω j; simp [v, ht]
    rw [hΦ_eq, hv_eq]; exact hbase.comp hΨ_m (rademacherVec_measurable (Sv t))
  have hxu_indep_w : ∀ t < N,
      IndepFun (fun ω => augStateInput (x t ω) (u t ω)) (fun ω => w t ω.1) μ := fun t ht => by
    obtain ⟨Φ, hΦ_m, hΦ_eq⟩ := hx_factor t (le_of_lt ht)
    have hbase := indepFun_prod_fst (μ₀ := μ₀) (ν := rademacherSeqMeasure N m)
      (hx0_meas.prodMk (measurable_pi_iff.mpr fun s : Fin t => hw_meas s.1 (lt_trans s.2 ht)))
      (hw_meas t ht) (hw_indep t ht)
    let E := ((n → ℝ) × (Fin t → n → ℝ)) × (Fin (N + 1) → m → Bool)
    let xMap : E → n → ℝ := fun p =>
      Φ (p.1, fun s : Fin t => p.2 ⟨s.1, Nat.lt_succ_of_lt (lt_trans s.2 ht)⟩)
    have hxMap_m : Measurable xMap := hΦ_m.comp (measurable_fst.prodMk ((Measurable.of_discrete :
      Measurable (fun ξ : Fin (N + 1) → m → Bool =>
        fun s : Fin t => ξ ⟨s.1, Nat.lt_succ_of_lt (lt_trans s.2 ht)⟩)).comp measurable_snd))
    let Ψ : E → (Unit ⊕ n) ⊕ m → ℝ := fun p => augStateInput (xMap p)
      (k1 t + K2 t *ᵥ xMap p + rademacherVec (Sv t) (p.2 ⟨t, Nat.lt_succ_of_le (le_of_lt ht)⟩))
    have hΨ_m : Measurable Ψ := measurable_augStateInput.comp (hxMap_m.prodMk
      ((measurable_const.add ((measurable_mulVec (K2 t)).comp hxMap_m)).add
        ((Measurable.of_discrete : Measurable (fun ξ : Fin (N + 1) → m → Bool =>
          rademacherVec (Sv t) (ξ ⟨t, Nat.lt_succ_of_le (le_of_lt ht)⟩))).comp measurable_snd)))
    have hEq : (fun ω : Ω => augStateInput (x t ω) (u t ω)) =
        Ψ ∘ (fun ω : Ω => ((x0 ω.1, fun s : Fin t => w s ω.1), ω.2)) := by
      ext ω a
      have hvt_eq : v t ω = rademacherVec (Sv t) (ω.2 ⟨t, Nat.lt_succ_of_le (le_of_lt ht)⟩) := by
        simp [v, le_of_lt ht]
      rw [congr_fun (hu_eq t) ω, hvt_eq, hΦ_eq]; rfl
    rw [hEq]; exact hbase.comp hΨ_m measurable_id
  have hdiff_u : ∀ t ≤ N, S t - stateInputMoment μ (x t) (u t) =
      Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix (k1 t) (K2 t)) *
        ((S t).toBlocks₁₁ - augStateMoment μ (x t)) *
        (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix (k1 t) (K2 t)))ᵀ := by
    intro t ht
    have hS_symm : (S t).IsSymm := by
      simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hS_psd t ht).isHermitian
    have hfac := momentMatrix_factorization_of_isControllerParams hS_symm (hK t ht)
    have hpol : stateInputMoment μ (x t) (u t) =
        Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix (k1 t) (K2 t)) *
          augStateMoment μ (x t) *
          (Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix (k1 t) (K2 t)))ᵀ +
        Matrix.fromBlocks (0 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) 0 0 (Sv t) := by
      rw [hu_eq t, stateInputMoment_affine_policy_eq (k1 t) (K2 t) (hxu_fin t ht).1
        (hv_props t ht).1 (hx_indep_v t ht) (hv_props t ht).2.1, (hv_props t ht).2.2]
    conv_lhs => rw [hfac, hpol]
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hdiff_step : ∀ t < N, (S (t + 1)).toBlocks₁₁ - augStateMoment μ (x (t + 1)) =
      momentOperator (f t) (A t) (B t) (S t) (S (t + 1)) (secondMoment μ₀ (w t)) +
        dynamicsMatrix (f t) (A t) (B t) * (S t - stateInputMoment μ (x t) (u t)) *
          (dynamicsMatrix (f t) (A t) (B t))ᵀ := fun t ht => by
    have hstep_mom : augStateMoment μ (x (t + 1)) =
        dynamicsMatrix (f t) (A t) (B t) * stateInputMoment μ (x t) (u t) *
          (dynamicsMatrix (f t) (A t) (B t))ᵀ + noiseBlock (secondMoment μ₀ (w t)) := by
      rw [hx_succ t, augStateMoment_step_eq (f t) (A t) (B t) (hxu_fin t (le_of_lt ht)).1
        (hxu_fin t (le_of_lt ht)).2 (hasFiniteSecondMoment_fst (hw t ht)) (hxu_indep_w t ht)
        (hw_mean_prod t ht), secondMoment_fst (hw t ht)]
    rw [hstep_mom, momentOperator_def, Matrix.mul_sub, Matrix.sub_mul]; abel
  exact ⟨k1, K2, Sv, v, hK, hv_props, hxu_fin, hv_indep_data, hx_indep_v, hxu_indep_w,
    hx0_mom_prod, hdiff_u, hdiff_step⟩

/-- Backward direction of the moment parametrization: any sequence of PSD matrices `S t`
matching the initial state moment and satisfying `F̃_t(S_t, S_{t+1}, Sw_t) = 0` is realized
by an explicit affine randomized policy `u_t = k¹_t + K²_t x_t + v_t` with Rademacher
randomization `v_t` on `Ω₀ × (Fin (N + 1) → m → Bool)`. -/
theorem exists_affine_policy_of_moment_cond {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [Fintype n] [Fintype m] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (N : ℕ) (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x0 : Ω₀ → n → ℝ) (w : ℕ → Ω₀ → n → ℝ)
    (hx0 : HasFiniteSecondMoment μ₀ x0) (hx0_meas : Measurable x0)
    (hw : ∀ t < N, HasFiniteSecondMoment μ₀ (w t)) (hw_meas : ∀ t < N, Measurable (w t))
    (hw_mean : ∀ t < N, ∀ i, ∫ ω, w t ω i ∂μ₀ = 0)
    (hw_indep : ∀ t < N, IndepFun (fun ω => (x0 ω, fun s : Fin t => w s ω)) (w t) μ₀)
    (S : ℕ → Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (hinit : (S 0).toBlocks₁₁ = augStateMoment μ₀ x0) (hS_psd : ∀ t ≤ N, (S t).PosSemidef)
    (hF : ∀ t < N, momentOperator (f t) (A t) (B t) (S t) (S (t + 1)) (secondMoment μ₀ (w t)) = 0) :
    let Ω := Ω₀ × (Fin (N + 1) → m → Bool)
    let μ : Measure Ω := μ₀.prod (rademacherSeqMeasure N m)
    ∃ (k1 : ℕ → m → ℝ) (K2 : ℕ → Matrix m n ℝ) (Sv : ℕ → Matrix m m ℝ) (v : ℕ → Ω → m → ℝ),
      let x := fun t ω => closedLoopState f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
      let u := fun t ω => closedLoopInput f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
      (∀ t ≤ N, IsControllerParams (S t) (k1 t) (K2 t) (Sv t)) ∧
      (∀ t ≤ N, HasFiniteSecondMoment μ (v t) ∧
        (∀ j, ∫ ω, v t ω j ∂μ = 0) ∧ secondMoment μ (v t) = Sv t) ∧
      (∀ t ≤ N, HasFiniteSecondMoment μ (x t) ∧ HasFiniteSecondMoment μ (u t)) ∧
      (∀ t ≤ N, IndepFun (fun ω : Ω => (x0 ω.1, fun s : Fin N => w s ω.1)) (v t) μ) ∧
      (∀ t ≤ N, IndepFun (x t) (v t) μ) ∧
      (∀ t < N, IndepFun (fun ω => augStateInput (x t ω) (u t ω)) (fun ω => w t ω.1) μ) ∧
      (∀ t ≤ N, stateInputMoment μ (x t) (u t) = S t) := by
  classical
  intro Ω μ
  obtain ⟨k1, K2, Sv, v, hK, hv_props, hxu_fin, hv_indep_data, hx_indep_v, hxu_indep_w,
    hx0_mom, hdiff_u, hdiff_step⟩ :=
    exists_reconstructed_policy_core N f A B x0 w hx0 hx0_meas hw hw_meas hw_mean hw_indep S hS_psd
  refine ⟨k1, K2, Sv, v, hK, hv_props, hxu_fin, hv_indep_data, hx_indep_v, hxu_indep_w, ?_⟩
  let x := fun t ω => closedLoopState f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
  let u := fun t ω => closedLoopInput f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
  have hstate : ∀ t ≤ N,
      (S t).toBlocks₁₁ - augStateMoment μ (x t) = 0 ∧ S t - stateInputMoment μ (x t) (u t) = 0 := by
    intro t; induction t with
    | zero =>
      intro ht; have h0 : (S 0).toBlocks₁₁ - augStateMoment μ (x 0) = 0 := by
        rw [hx0_mom, hinit, sub_self]
      exact ⟨h0, by rw [hdiff_u 0 ht, h0, Matrix.mul_zero, Matrix.zero_mul]⟩
    | succ t ih =>
      intro ht; have ht' := Nat.lt_of_succ_le ht; have ⟨_, hprev⟩ := ih (le_of_lt ht')
      have hs : (S (t + 1)).toBlocks₁₁ - augStateMoment μ (x (t + 1)) = 0 := by
        rw [hdiff_step t ht', hF t ht', hprev, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      exact ⟨hs, by rw [hdiff_u (t + 1) ht, hs, Matrix.mul_zero, Matrix.zero_mul]⟩
  exact fun t ht => (sub_eq_zero.mp (hstate t ht).2).symm

/-- Exact finite-horizon moment parametrization equivalence: a matrix sequence `S` satisfying the
initial state moment condition is realized by some causal randomized control policy on a product
extension `(Ω₀ × Ω_aux, μ₀.prod μ_aux)` if and only if `S t ⪰ 0` for `t ≤ N` and
`F̃_t(S_t, S_{t+1}, Sw_t) = 0` for `t < N`. -/
theorem controllerParametrization_iff.{u} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {n : Type*} {m : Type u} [Fintype n] [Fintype m]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (N : ℕ) (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x0 : Ω₀ → n → ℝ) (w : ℕ → Ω₀ → n → ℝ)
    (hx0 : HasFiniteSecondMoment μ₀ x0) (hx0_meas : Measurable x0)
    (hw : ∀ t < N, HasFiniteSecondMoment μ₀ (w t)) (hw_meas : ∀ t < N, Measurable (w t))
    (hw_mean : ∀ t < N, ∀ i, ∫ ω, w t ω i ∂μ₀ = 0)
    (hw_indep : ∀ t < N, IndepFun (fun ω => (x0 ω, fun s : Fin t => w s ω)) (w t) μ₀)
    (S : ℕ → Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (hinit : (S 0).toBlocks₁₁ = augStateMoment μ₀ x0) :
    (∃ (Ω_aux : Type u) (_ : MeasurableSpace Ω_aux) (μ_aux : Measure Ω_aux)
        (_ : IsProbabilityMeasure μ_aux) (u : ℕ → Ω₀ × Ω_aux → m → ℝ),
        let μ : Measure (Ω₀ × Ω_aux) := μ₀.prod μ_aux
        let x := fun t ω => stateTrajectory f A B (x0 ω.1) (fun s => u s ω) (fun s => w s ω.1) t
        (∀ t ≤ N, HasFiniteSecondMoment μ (u t)) ∧
        (∀ t < N, IndepFun (fun ω => augStateInput (x t ω) (u t ω)) (fun ω => w t ω.1) μ) ∧
        (∀ t ≤ N, stateInputMoment μ (x t) (u t) = S t)) ↔
      (∀ t ≤ N, (S t).PosSemidef) ∧
      (∀ t < N,
        momentOperator (f t) (A t) (B t) (S t) (S (t + 1)) (secondMoment μ₀ (w t)) = 0) := by
  constructor
  · rintro ⟨Ω_aux, _, μ_aux, _, u, hu, hindep, hmom⟩
    have hw_mean' : ∀ t < N, ∀ i, ∫ ω, w t ω.1 i ∂(μ₀.prod μ_aux) = 0 := fun t ht i => by
      rw [integral_comp_mp (measurePreserving_fst (μ := μ₀) (ν := μ_aux)) (g := fun ω₀ => w t ω₀ i)
        ((hasFiniteSecondMoment_iff μ₀ (w t)).mp (hw t ht) i).aestronglyMeasurable]
      exact hw_mean t ht i
    have ⟨_, hpsd, hF⟩ := moment_cond_of_policy N f A B (fun ω => x0 ω.1) u
      (fun t ω => w t ω.1) (hasFiniteSecondMoment_fst hx0) hu
      (fun t ht => hasFiniteSecondMoment_fst (hw t ht)) hw_mean' hindep
    refine ⟨fun t ht => by rw [← hmom t ht]; exact hpsd t ht, fun t ht => by
      rw [← hmom t (le_of_lt ht), ← hmom (t + 1) ht, ← secondMoment_fst (ν := μ_aux) (hw t ht)]
      exact hF t ht⟩
  · rintro ⟨hS_psd, hF⟩
    obtain ⟨k1, K2, Sv, v, _, _, hxu_fin, _, _, hxu_indep_w, hmom⟩ :=
      exists_affine_policy_of_moment_cond N f A B x0 w hx0 hx0_meas hw hw_meas hw_mean hw_indep
        S hinit hS_psd hF
    refine ⟨Fin (N + 1) → m → Bool, inferInstance, rademacherSeqMeasure N m, inferInstance,
      fun t ω => closedLoopInput f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t,
      fun t ht => (hxu_fin t ht).2, ?_, ?_⟩
    · intro t ht; simp_rw [← closedLoopState_eq_stateTrajectory]; exact hxu_indep_w t ht
    · intro t ht; simp_rw [← closedLoopState_eq_stateTrajectory]; exact hmom t ht

/-! ### Convex SDP reformulation of finite-horizon cost and constraints -/

private theorem integrable_dotProduct_mulVec {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {z : Ω → ι → ℝ} (hz : HasFiniteSecondMoment μ z) (R : Matrix ι ι ℝ) :
    Integrable (fun ω => z ω ⬝ᵥ (R *ᵥ z ω)) μ := by
  have hsum : (fun ω => z ω ⬝ᵥ (R *ᵥ z ω)) =
      fun ω => ∑ i : ι, ∑ j : ι, R i j * (z ω i * z ω j) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  exact integrable_finset_sum_aux Finset.univ (fun i ω => ∑ j : ι, R i j * (z ω i * z ω j))
    fun i _ => integrable_finset_sum_aux Finset.univ (fun j ω => R i j * (z ω i * z ω j))
      fun j _ => (hz.integrable_mul i j).const_mul (R i j)

/-- Expected finite-horizon quadratic cost expressed linearly in the state-input moment matrices
as a sum of matrix traces. -/
theorem expected_horizon_cost_eq_sum_trace {Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m] {μ : Measure Ω} [IsFiniteMeasure μ]
    (N : ℕ) (x : ℕ → Ω → n → ℝ) (u : ℕ → Ω → m → ℝ)
    (R : ℕ → Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (hx : ∀ t ≤ N, HasFiniteSecondMoment μ (x t))
    (hu : ∀ t ≤ N, HasFiniteSecondMoment μ (u t)) :
    ∫ ω, (∑ t ∈ Finset.range (N + 1),
        augStateInput (x t ω) (u t ω) ⬝ᵥ (R t *ᵥ augStateInput (x t ω) (u t ω))) ∂μ =
      ∑ t ∈ Finset.range (N + 1), (stateInputMoment μ (x t) (u t) * R t).trace := by
  rw [integral_finset_sum_aux (Finset.range (N + 1))
    (fun t ω => augStateInput (x t ω) (u t ω) ⬝ᵥ (R t *ᵥ augStateInput (x t ω) (u t ω)))
    (fun t ht => integrable_dotProduct_mulVec
      ((hx t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).augStateInput
        (hu t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))) (R t))]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [stateInputMoment_def]
  exact integral_dotProduct_mulVec_eq_trace_mul
    ((hx t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).augStateInput
      (hu t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))) (R t)

/-- Expectation quadratic constraint expressed linearly in the state-input moment matrix. -/
theorem expected_constraint_le_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [Fintype m] {μ : Measure Ω} [IsFiniteMeasure μ]
    (x : Ω → n → ℝ) (u : Ω → m → ℝ) (H : Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (hx : HasFiniteSecondMoment μ x) (hu : HasFiniteSecondMoment μ u) :
    (∫ ω, augStateInput (x ω) (u ω) ⬝ᵥ (H *ᵥ augStateInput (x ω) (u ω)) ∂μ ≤ 0) ↔
      (stateInputMoment μ x u * H).trace ≤ 0 := by
  rw [stateInputMoment_def, integral_dotProduct_mulVec_eq_trace_mul (hx.augStateInput hu) H]

/-! ### Determinism when randomization covariance vanishes (Remark 3.2) -/

/-- A square-integrable random vector with zero second moment vanishes almost everywhere. -/
theorem ae_eq_zero_of_secondMoment_eq_zero {Ω : Type*} [MeasurableSpace Ω] [Countable m]
    {μ : Measure Ω} {v : Ω → m → ℝ}
    (hv : HasFiniteSecondMoment μ v) (hzero : secondMoment μ v = 0) :
    ∀ᵐ ω ∂μ, v ω = 0 := by
  have hcoord : ∀ j : m, ∀ᵐ ω ∂μ, v ω j = 0 := fun j => by
    have hint : ∫ ω, v ω j * v ω j ∂μ = 0 := by
      simpa [secondMoment_apply] using congr_fun (congr_fun hzero j) j
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (v ω j))
      (hv.integrable_mul j j)).mp hint] with ω hω
    exact mul_self_eq_zero.mp hω
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  ext j; exact hω j

/-- When the randomization covariance vanishes (`secondMoment μ v = 0`), the affine randomized
control policy `k¹ + K² x + v` agrees almost everywhere with the deterministic affine state
feedback policy `k¹ + K² x`. -/
theorem ae_eq_deterministic_of_sigmaV_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    [Fintype n] [Countable m] {μ : Measure Ω}
    (k1 : m → ℝ) (K2 : Matrix m n ℝ) (x : Ω → n → ℝ) {v : Ω → m → ℝ}
    (hv : HasFiniteSecondMoment μ v) (hzero : secondMoment μ v = 0) :
    ∀ᵐ ω ∂μ, k1 + K2 *ᵥ x ω + v ω = k1 + K2 *ᵥ x ω := by
  filter_upwards [ae_eq_zero_of_secondMoment_eq_zero hv hzero] with ω hω
  rw [hω, add_zero]

/-! ### Inequality relaxations from Section 5 -/

private theorem psd_induction_of_congruence {α β : Type*} [Fintype α] [Fintype β]
    (N : ℕ) (D : ℕ → Matrix α α ℝ) (E : ℕ → Matrix β β ℝ) (F : ℕ → Matrix α α ℝ)
    (L : ℕ → Matrix β α ℝ) (G : ℕ → Matrix α β ℝ)
    (h0 : (D 0).PosSemidef) (hF : ∀ t < N, (F t).PosSemidef)
    (hE : ∀ t ≤ N, E t = L t * D t * (L t)ᵀ)
    (hD : ∀ t < N, D (t + 1) = F t + G t * E t * (G t)ᵀ) :
    ∀ t ≤ N, (E t).PosSemidef := by
  have hboth : ∀ t ≤ N, (D t).PosSemidef ∧ (E t).PosSemidef := by
    intro t; induction t with
    | zero =>
      intro ht; refine ⟨h0, ?_⟩
      rw [hE 0 ht, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact h0.mul_mul_conjTranspose_same _
    | succ t ih =>
      intro ht; have ht' := Nat.lt_of_succ_le ht; have ⟨_, hprev⟩ := ih (le_of_lt ht')
      have hs : (D (t + 1)).PosSemidef := by
        rw [hD t ht']; refine (hF t ht').add ?_
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hprev.mul_mul_conjTranspose_same _
      refine ⟨hs, ?_⟩
      rw [hE (t + 1) ht, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hs.mul_mul_conjTranspose_same _
  exact fun t ht => (hboth t ht).2

/-- Upper-bound inequality relaxation: if `S t ⪰ 0`, `(S 0)₁₁ ⪰ augStateMoment μ₀ x0`, and
`F̃_t(S_t, S_{t+1}, Sw_t) ⪰ 0`, then the reconstructed affine randomized policy generates true
moments `Ŝ t` dominated by `S t` in the Loewner order (`S t - Ŝ t ⪰ 0`) for all `t ≤ N`. -/
theorem moment_upper_bound_of_momentOperator_posSemidef {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [Fintype n] [Fintype m] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (N : ℕ) (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x0 : Ω₀ → n → ℝ) (w : ℕ → Ω₀ → n → ℝ)
    (hx0 : HasFiniteSecondMoment μ₀ x0) (hx0_meas : Measurable x0)
    (hw : ∀ t < N, HasFiniteSecondMoment μ₀ (w t)) (hw_meas : ∀ t < N, Measurable (w t))
    (hw_mean : ∀ t < N, ∀ i, ∫ ω, w t ω i ∂μ₀ = 0)
    (hw_indep : ∀ t < N, IndepFun (fun ω => (x0 ω, fun s : Fin t => w s ω)) (w t) μ₀)
    (S : ℕ → Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (hinit : ((S 0).toBlocks₁₁ - augStateMoment μ₀ x0).PosSemidef)
    (hS_psd : ∀ t ≤ N, (S t).PosSemidef)
    (hF : ∀ t < N,
      (momentOperator (f t) (A t) (B t) (S t) (S (t + 1)) (secondMoment μ₀ (w t))).PosSemidef) :
    ∃ (k1 : ℕ → m → ℝ) (K2 : ℕ → Matrix m n ℝ) (Sv : ℕ → Matrix m m ℝ)
      (v : ℕ → Ω₀ × (Fin (N + 1) → m → Bool) → m → ℝ),
      let μ := μ₀.prod (rademacherSeqMeasure N m)
      let x := fun t ω => closedLoopState f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
      let u := fun t ω => closedLoopInput f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
      (∀ t ≤ N, IsControllerParams (S t) (k1 t) (K2 t) (Sv t)) ∧
      (∀ t ≤ N, (∀ j, ∫ ω, v t ω j ∂μ = 0) ∧ secondMoment μ (v t) = Sv t) ∧
      (∀ t ≤ N, IndepFun (x t) (v t) μ) ∧
      (∀ t ≤ N, (S t - stateInputMoment μ (x t) (u t)).PosSemidef) := by
  classical
  obtain ⟨k1, K2, Sv, v, hK, hv_props, _, _, hx_indep_v, _, hx0_mom, hdiff_u, hdiff_step⟩ :=
    exists_reconstructed_policy_core N f A B x0 w hx0 hx0_meas hw hw_meas hw_mean hw_indep S hS_psd
  exact ⟨k1, K2, Sv, v, hK, fun t ht => (hv_props t ht).2, hx_indep_v,
    psd_induction_of_congruence N _ _ _
      (fun t => Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix (k1 t) (K2 t)))
      (fun t => dynamicsMatrix (f t) (A t) (B t))
      (by rwa [hx0_mom]) hF hdiff_u hdiff_step⟩

/-- Lower-bound inequality relaxation: if `S t ⪰ 0`, `augStateMoment μ₀ x0 ⪰ (S 0)₁₁`, and
`F̃_t(S_t, S_{t+1}, Sw_t) ⪯ 0`, then the reconstructed affine randomized policy generates true
moments `Ŝ t` dominating `S t` in the Loewner order (`Ŝ t - S t ⪰ 0`) for all `t ≤ N`. -/
theorem moment_lower_bound_of_momentOperator_neg_posSemidef {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [Fintype n] [Fintype m] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (N : ℕ) (f : ℕ → n → ℝ) (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x0 : Ω₀ → n → ℝ) (w : ℕ → Ω₀ → n → ℝ)
    (hx0 : HasFiniteSecondMoment μ₀ x0) (hx0_meas : Measurable x0)
    (hw : ∀ t < N, HasFiniteSecondMoment μ₀ (w t)) (hw_meas : ∀ t < N, Measurable (w t))
    (hw_mean : ∀ t < N, ∀ i, ∫ ω, w t ω i ∂μ₀ = 0)
    (hw_indep : ∀ t < N, IndepFun (fun ω => (x0 ω, fun s : Fin t => w s ω)) (w t) μ₀)
    (S : ℕ → Matrix ((Unit ⊕ n) ⊕ m) ((Unit ⊕ n) ⊕ m) ℝ)
    (hinit : (augStateMoment μ₀ x0 - (S 0).toBlocks₁₁).PosSemidef)
    (hS_psd : ∀ t ≤ N, (S t).PosSemidef)
    (hF : ∀ t < N, (-(momentOperator (f t) (A t) (B t) (S t) (S (t + 1))
      (secondMoment μ₀ (w t)))).PosSemidef) :
    ∃ (k1 : ℕ → m → ℝ) (K2 : ℕ → Matrix m n ℝ) (Sv : ℕ → Matrix m m ℝ)
      (v : ℕ → Ω₀ × (Fin (N + 1) → m → Bool) → m → ℝ),
      let μ := μ₀.prod (rademacherSeqMeasure N m)
      let x := fun t ω => closedLoopState f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
      let u := fun t ω => closedLoopInput f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
      (∀ t ≤ N, IsControllerParams (S t) (k1 t) (K2 t) (Sv t)) ∧
      (∀ t ≤ N, (∀ j, ∫ ω, v t ω j ∂μ = 0) ∧ secondMoment μ (v t) = Sv t) ∧
      (∀ t ≤ N, IndepFun (x t) (v t) μ) ∧
      (∀ t ≤ N, (stateInputMoment μ (x t) (u t) - S t).PosSemidef) := by
  classical
  obtain ⟨k1, K2, Sv, v, hK, hv_props, _, _, hx_indep_v, _, hx0_mom, hdiff_u, hdiff_step⟩ :=
    exists_reconstructed_policy_core N f A B x0 w hx0 hx0_meas hw hw_meas hw_mean hw_indep S hS_psd
  let μ := μ₀.prod (rademacherSeqMeasure N m)
  let x := fun t ω => closedLoopState f A B k1 K2 (x0 ω.1) (fun s => v s ω) (fun s => w s ω.1) t
  refine ⟨k1, K2, Sv, v, hK, fun t ht => (hv_props t ht).2, hx_indep_v,
    psd_induction_of_congruence N (fun t => augStateMoment μ (x t) - (S t).toBlocks₁₁) _ _
      (fun t => Matrix.fromRows (1 : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ) (gainMatrix (k1 t) (K2 t)))
      (fun t => dynamicsMatrix (f t) (A t) (B t)) (by rwa [hx0_mom]) hF ?_ ?_⟩
  · intro t ht
    calc _ = -(S t - _) := (neg_sub _ _).symm
      _ = _ := by rw [hdiff_u t ht, ← neg_sub (S t).toBlocks₁₁, Matrix.mul_neg, Matrix.neg_mul]
  · intro t ht
    calc _ = -((S (t + 1)).toBlocks₁₁ - _) := (neg_sub _ _).symm
      _ = _ := by rw [hdiff_step t ht, neg_add, ← neg_sub (S t), Matrix.mul_neg, Matrix.neg_mul]

end

end Papers.arxiv_2403_15228
