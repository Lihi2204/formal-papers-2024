module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2404_07881.JointMomentBound

import Papers.arxiv_2404_07881.MethodOfMoments

/-!
# Asymptotic Normality and Independence of Tree Diagrams (`lem:Ztau-normal`, `lem:Ztau-indpt`)

Formalizes Appendix B.1 (`app-classification.tex:4-130`) of Jones and Pesenti, *"Fourier Analysis
of Iterative Algorithms"* (`arXiv:2404.07881v2`):

- `oneBranchTree_tendstoInDistribution_gaussian`,
  `unlabeledTree_tendstoInDistribution_gaussian` (Lemma `lem:Ztau-normal`):
  $Z_{\sigma, i} \overset{d}{\longrightarrow} \mathcal{N}(0, |\mathrm{Aut}(\sigma)|)$ and
  $n^{-1/2} Z_{\tau} \overset{d}{\longrightarrow} \mathcal{N}(0, |\mathrm{Aut}(\tau)|)$.
- `oneBranch_unlabeledTree_asymptoticallyIndependent` (Lemma `lem:Ztau-indpt`):
  asymptotic independence of $\{Z_{\sigma, i} : \sigma \in S_0, i \in [n]\} \cup
  \{n^{-1/2} Z_\tau : \tau \in T_0\}$ for any finite sets $S_0 \subseteq \mathcal{S}$,
  $T_0 \subseteq \mathcal{T}_{\mathrm{scalar}}$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 3: Asymptotic Normality and Independence (`lem:Ztau-normal`, `lem:Ztau-indpt`) -/

private lemma measurable_multiset_map_prod {Ω α : Type*} [MeasurableSpace Ω]
    (M : Multiset α) (g : α → Ω → ℝ) (hg : ∀ a ∈ M, Measurable (g a)) :
    Measurable (fun ω ↦ (M.map (fun a ↦ g a ω)).prod) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hg a (Multiset.mem_cons_self a s)).mul
      (ih fun x hx ↦ hg x (Multiset.mem_cons_of_mem hx))

lemma measurable_evalVector {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA_meas : ∀ u v, Measurable (fun ω ↦ A ω u v))
    (α : VectorDiagram) (i : Fin n) :
    Measurable (fun ω ↦ α.evalVector (A ω) i) := by
  simp only [VectorDiagram.evalVector_eq]
  refine Finset.measurable_sum _ fun φ _ ↦ Measurable.mul ?_ ?_
  · refine measurable_multiset_map_prod α.edges1 (fun e ω ↦ sym2Entry (A ω) (e.map φ)) ?_
    intro e _
    induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, sym2Entry_mk]
    exact ((hA_meas _ _).add (hA_meas _ _)).div_const 2
  · refine measurable_multiset_map_prod α.edges2
      (fun e ω ↦ sym2Entry (A ω) (e.map φ) ^ 2 - (n : ℝ)⁻¹) ?_
    intro e _
    induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, sym2Entry_mk]
    exact ((((hA_meas _ _).add (hA_meas _ _)).div_const 2).pow_const 2).sub measurable_const

lemma measurable_evalScalar {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA_meas : ∀ u v, Measurable (fun ω ↦ A ω u v))
    (α : ScalarDiagram) :
    Measurable (fun ω ↦ α.evalScalar (A ω)) := by
  simp only [ScalarDiagram.evalScalar_eq]
  refine Finset.measurable_sum _ fun φ _ ↦ Measurable.mul ?_ ?_
  · refine measurable_multiset_map_prod α.edges1 (fun e ω ↦ sym2Entry (A ω) (e.map φ)) ?_
    intro e _
    induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, sym2Entry_mk]
    exact ((hA_meas _ _).add (hA_meas _ _)).div_const 2
  · refine measurable_multiset_map_prod α.edges2
      (fun e ω ↦ sym2Entry (A ω) (e.map φ) ^ 2 - (n : ℝ)⁻¹) ?_
    intro e _
    induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.map_mk, sym2Entry_mk]
    exact ((((hA_meas _ _).add (hA_meas _ _)).div_const 2).pow_const 2).sub measurable_const

private lemma measurable_evalVector_quot {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA_meas : ∀ u v, Measurable (fun ω ↦ A ω u v))
    (α : FourierDiagram) (i : Fin n) :
    Measurable (fun ω ↦ α.evalVector (A ω) i) :=
  Quotient.inductionOn α fun a ↦ measurable_evalVector hA_meas a i

private lemma measurable_evalScalar_quot {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA_meas : ∀ u v, Measurable (fun ω ↦ A ω u v))
    (α : ScalarFourierDiagram) :
    Measurable (fun ω ↦ α.evalScalar (A ω)) :=
  Quotient.inductionOn α fun a ↦ measurable_evalScalar hA_meas a

lemma integrable_prod_evalVector_evalScalar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {n q r : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A)
    (σ : Fin q → OneBranchTree) (i : Fin q → Fin n) (τ : Fin r → UnlabeledTree) :
    Integrable (fun ω ↦
      (∏ p : Fin q, (σ p).1.evalVector (A ω) (i p)) *
      (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τ p).1.evalScalar (A ω))) P := by
  classical
  choose a ha_rep using fun p : Fin q ↦ Quotient.exists_rep (σ p).1
  choose b hb_rep using fun p : Fin r ↦ Quotient.exists_rep (τ p).1
  have ha_prop : ∀ p, (a p).IsProper := fun p ↦ by
    have h := (σ p).2; rw [← ha_rep p] at h; exact h.1.1
  have hb_prop : ∀ p, (b p).IsProper := fun p ↦ by
    have h := (τ p).2; rw [← hb_rep p] at h; exact h.1
  have hvec : ∀ ω, (∏ p : Fin q, (σ p).1.evalVector (A ω) (i p)) =
      ∏ p : Fin q, ∑ φ : VecEmb a i p,
        ((a p).edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ.1))).prod := fun ω ↦ by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← ha_rep p]
    change (a p).evalVector (A ω) (i p) = _
    simp only [VectorDiagram.evalVector_eq]
    simp only [(ha_prop p).1, Multiset.map_zero, Multiset.prod_zero, mul_one]
    rw [← Finset.sum_subtype (Finset.univ.filter fun φ : Fin ((a p).numNonRoot + 1) ↪ Fin n ↦
      φ 0 = i p) (by intro φ; simp)
      (fun φ ↦ ((a p).edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod)]
  have hsc : ∀ ω, (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τ p).1.evalScalar (A ω)) =
      (n : ℝ) ^ (-(r : ℝ) / 2) * ∏ p : Fin r, ∑ ψ : Fin (b p).numVerts ↪ Fin n,
        ((b p).edges1.map (fun e ↦ sym2Entry (A ω) (e.map ψ))).prod := fun ω ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← hb_rep p]
      change (b p).evalScalar (A ω) = _
      simp only [ScalarDiagram.evalScalar_eq]
      simp only [(hb_prop p).1, Multiset.map_zero, Multiset.prod_zero, mul_one]
  have heq : (fun ω ↦ (∏ p : Fin q, (σ p).1.evalVector (A ω) (i p)) *
        (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τ p).1.evalScalar (A ω))) =
      (fun ω ↦ (n : ℝ) ^ (-(r : ℝ) / 2) *
        ∑ Φ : PhiType a b i, ((eAll Φ).map (sym2Entry (A ω))).prod) := by
    ext ω
    rw [hvec, hsc, mul_left_comm (∏ p : Fin q, _)]
    congr 1
    rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    dsimp only [eAll_eq]
    rw [Multiset.map_add, Multiset.prod_add]
    congr 1
    · have hp : ∀ M : Fin q → Multiset (Sym2 (Fin n)),
          ((∑ p : Fin q, M p).map (sym2Entry (A ω))).prod =
          ∏ p : Fin q, ((M p).map (sym2Entry (A ω))).prod := by
        intro M
        induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
        | empty => simp
        | @insert p₀ s hp₀ ih =>
          rw [Finset.sum_insert hp₀, Multiset.map_add, Multiset.prod_add, Finset.prod_insert hp₀,
            ih]
      rw [hp]; refine Finset.prod_congr rfl fun p _ ↦ ?_; simp [Multiset.map_map]
    · have hp : ∀ M : Fin r → Multiset (Sym2 (Fin n)),
          ((∑ p : Fin r, M p).map (sym2Entry (A ω))).prod =
          ∏ p : Fin r, ((M p).map (sym2Entry (A ω))).prod := by
        intro M
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty => simp
        | @insert p₀ s hp₀ ih =>
          rw [Finset.sum_insert hp₀, Multiset.map_add, Multiset.prod_add, Finset.prod_insert hp₀,
            ih]
      rw [hp]; refine Finset.prod_congr rfl fun p _ ↦ ?_; simp [Multiset.map_map]
  rw [heq]
  refine (integrable_finsetSum Finset.univ fun Φ _ ↦ ?_).const_mul _
  simpa only [Multiset.map_zero, Multiset.prod_zero, mul_one] using
    wigner_integrable_multiset_prod hn hA (eAll Φ) 0

/-- **Asymptotic normality of one-branch rooted tree diagrams** (`app-classification.tex`, Lemma
`lem:Ztau-normal`, part 1): for every $\sigma \in \mathcal{S}$ and every root sequence
$i_n \in [n]$, $Z_{\sigma, i_n} \overset{d}{\longrightarrow} \mathcal{N}(0,
  |\mathrm{Aut}(\sigma)|)$. -/
theorem oneBranchTree_tendstoInDistribution_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ μ₀ : Measure ℝ} {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerSequence P μ μ₀ A)
    (σ : OneBranchTree) (i : ∀ n : ℕ, Fin (n + 1)) :
    TendstoInDistribution (m' := inferInstance)
      (fun (n : ℕ) ω ↦ σ.1.evalVector (A (n + 1) ω) (i n)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 (σ.1.autCard : ℝ≥0)) := by
  classical
  let v : ℝ≥0 := (σ.1.autCard : ℝ≥0)
  let P_g : Measure ℝ := gaussianReal 0 v
  let B : ℕ := Quotient.liftOn σ.1 VectorDiagram.numNonRoot (fun _ _ ⟨f⟩ ↦ f.numNonRoot_eq)
  have hvec : TendstoInDistribution
      (fun (n : ℕ) ω (_ : Fin 1) ↦ σ.1.evalVector (A (n + 1) ω) (i n)) atTop
      (fun (z : ℝ) (_ : Fin 1) ↦ z) (fun _ ↦ P) P_g := by
    refine tendstoInDistribution_of_tendsto_moments_of_deg_le_two_gaussian (d := 1)
      (X := fun (n : ℕ) ω (_ : Fin 1) ↦ σ.1.evalVector (A (n + 1) ω) (i n))
      (Pn := fun _ ↦ P) (Z := fun (z : ℝ) (_ : Fin 1) ↦ z) (P := P_g)
      (fun n ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_evalVector_quot (fun u v ↦ (hA _).2.2.2.2.2.2.1 u v) _ _)
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
      (fun n q ↦ by
        simp only [Fin.prod_univ_one]
        have h := integrable_prod_evalVector_evalScalar (Nat.succ_pos n) (hA (n + 1))
          (fun _ : Fin (q 0) ↦ σ) (fun _ ↦ i n) (Fin.elim0 : Fin 0 → UnlabeledTree)
        simpa using h)
      (fun q ↦ by
        simp only [Fin.prod_univ_one]
        exact integrable_pow_gaussianReal_var (q 0) v)
      (fun q ↦ ?_)
      (fun _ ↦ ⟨0, v, Polynomial.X, by simp [Polynomial.degree_X], by simp [P_g]⟩)
    simp only [Fin.prod_univ_one]
    let k : ℕ := q 0
    have hbound : ∀ n : ℕ,
        |∫ ω, σ.1.evalVector (A (n + 1) ω) (i n) ^ k ∂P - ∫ z : ℝ, z ^ k ∂P_g| ≤
          ((1 + wignerMomentBound μ μ₀ (k * B)) * ((k * B + 1 : ℕ) : ℝ) *
            (((k + k * B : ℕ) : ℝ) ^ (k * B)) +
          (∫ z : ℝ, z ^ k ∂P_g) * (((k * B * (k + k * B) : ℕ) : ℝ))) *
            ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro n
      have h := joint_moment_oneBranch_unlabeledTree_bound (Nat.succ_pos n) (hA (n + 1))
        (fun _ : Fin k ↦ σ) (fun _ ↦ i n) Fin.elim0 (B := B)
        (fun _ ↦ le_rfl) (fun p ↦ Fin.elim0 p)
      simp only [Finset.univ_eq_empty, Finset.image_empty, Finset.prod_empty, mul_one,
        add_zero] at h
      rcases Nat.eq_zero_or_pos k with hk0 | hk
      · have h0 : ∫ ω, σ.1.evalVector (A (n + 1) ω) (i n) ^ k ∂P - ∫ z : ℝ, z ^ k ∂P_g = 0 := by
          simp [hk0]
        rw [h0, abs_zero]
        have hwb := wignerMomentBound_nonneg μ μ₀ (k * B)
        have hint_nn : 0 ≤ ∫ z : ℝ, z ^ k ∂P_g := by simp [hk0]
        positivity
      · have himg : ((Finset.univ : Finset (Fin k)).image (fun _ ↦ (σ, i n))) = {(σ, i n)} := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨_, h'⟩ ↦ h'.symm, fun h' ↦ ⟨⟨0, hk⟩, h'.symm⟩⟩
        rw [himg, Finset.prod_singleton] at h
        have hv_eq : (⟨(σ.1.autCard : ℝ), Nat.cast_nonneg _⟩ : ℝ≥0) = v :=
          NNReal.coe_injective rfl
        simpa [Finset.filter_const, P_g, hv_eq] using h
    have htend0 : Tendsto (fun n : ℕ ↦
        ((1 + wignerMomentBound μ μ₀ (k * B)) * ((k * B + 1 : ℕ) : ℝ) *
          (((k + k * B : ℕ) : ℝ) ^ (k * B)) +
        (∫ z : ℝ, z ^ k ∂P_g) * (((k * B * (k + k * B) : ℕ) : ℝ))) *
          ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using tendsto_const_nhds.mul hr
    have hsub := squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact hbound n) htend0
    simpa using hsub.add_const (∫ z : ℝ, z ^ k ∂P_g)
  exact hvec.continuous_comp (continuous_apply 0)

/-- **Asymptotic normality of rescaled unlabeled scalar trees** (`app-classification.tex`, Lemma
`lem:Ztau-normal`, part 2): for every $\tau \in \mathcal{T}_{\mathrm{scalar}}$,
$n^{-1/2} Z_\tau \overset{d}{\longrightarrow} \mathcal{N}(0, |\mathrm{Aut}(\tau)|)$. -/
theorem unlabeledTree_tendstoInDistribution_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ μ₀ : Measure ℝ} {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerSequence P μ μ₀ A)
    (τ : UnlabeledTree) :
    TendstoInDistribution (m' := inferInstance)
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.evalScalar (A n ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (τ.1.autCard : ℝ≥0)) := by
  classical
  let v : ℝ≥0 := (τ.1.autCard : ℝ≥0)
  let P_g : Measure ℝ := gaussianReal 0 v
  let B : ℕ := Quotient.liftOn τ.1 ScalarDiagram.numVerts (fun _ _ ⟨f⟩ ↦ f.numVerts_eq)
  have hvec : TendstoInDistribution
      (fun (n : ℕ) ω (_ : Fin 1) ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.evalScalar (A n ω)) atTop
      (fun (z : ℝ) (_ : Fin 1) ↦ z) (fun _ ↦ P) P_g := by
    refine tendstoInDistribution_of_tendsto_moments_of_deg_le_two_gaussian (d := 1)
      (X := fun (n : ℕ) ω (_ : Fin 1) ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.evalScalar (A n ω))
      (Pn := fun _ ↦ P) (Z := fun (z : ℝ) (_ : Fin 1) ↦ z) (P := P_g)
      (fun n ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_const.mul (measurable_evalScalar_quot (fun u v ↦ (hA n).2.2.2.2.2.2.1 u v) _))
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
      (fun n q ↦ by
        simp only [Fin.prod_univ_one]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rcases Nat.eq_zero_or_pos (q 0) with hq | hq
          · simp [hq]
          · simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) ≠ 0), zero_mul,
              zero_pow hq.ne']
            exact integrable_zero _ _ _
        · have h := integrable_prod_evalVector_evalScalar hn (hA n)
            (Fin.elim0 : Fin 0 → OneBranchTree) Fin.elim0 (fun _ : Fin (q 0) ↦ τ)
          simpa using h)
      (fun q ↦ by
        simp only [Fin.prod_univ_one]
        exact integrable_pow_gaussianReal_var (q 0) v)
      (fun q ↦ ?_)
      (fun _ ↦ ⟨0, v, Polynomial.X, by simp [Polynomial.degree_X], by simp [P_g]⟩)
    simp only [Fin.prod_univ_one]
    let k : ℕ := q 0
    have hbound : ∀ᶠ n : ℕ in atTop,
        |∫ ω, ((n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.evalScalar (A n ω)) ^ k ∂P - ∫ z : ℝ, z ^ k ∂P_g| ≤
          ((1 + wignerMomentBound μ μ₀ (k * B)) * ((k * B + 1 : ℕ) : ℝ) *
            (((k * B : ℕ) : ℝ) ^ (k * B)) +
          (∫ z : ℝ, z ^ k ∂P_g) * (((k * B * (k * B) : ℕ) : ℝ))) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h := joint_moment_oneBranch_unlabeledTree_bound hn (hA n)
        Fin.elim0 Fin.elim0 (fun _ : Fin k ↦ τ) (B := B)
        (fun p ↦ Fin.elim0 p) (fun _ ↦ le_rfl)
      simp only [Finset.univ_eq_empty, Finset.image_empty, Finset.prod_empty, one_mul,
        zero_add] at h
      rcases Nat.eq_zero_or_pos k with hk0 | hk
      · have h0 : ∫ ω, ((n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.evalScalar (A n ω)) ^ k ∂P -
            ∫ z : ℝ, z ^ k ∂P_g = 0 := by
          simp [hk0]
        rw [h0, abs_zero]
        have hwb := wignerMomentBound_nonneg μ μ₀ (k * B)
        have hint_nn : 0 ≤ ∫ z : ℝ, z ^ k ∂P_g := by simp [hk0]
        positivity
      · have himg : ((Finset.univ : Finset (Fin k)).image (fun _ ↦ τ)) = {τ} := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨_, h'⟩ ↦ h'.symm, fun h' ↦ ⟨⟨0, hk⟩, h'.symm⟩⟩
        rw [himg, Finset.prod_singleton] at h
        have hv_eq : (⟨(τ.1.autCard : ℝ), Nat.cast_nonneg _⟩ : ℝ≥0) = v :=
          NNReal.coe_injective rfl
        simpa [Finset.filter_const, P_g, hv_eq] using h
    have htend0 : Tendsto (fun n : ℕ ↦
        ((1 + wignerMomentBound μ μ₀ (k * B)) * ((k * B + 1 : ℕ) : ℝ) *
          (((k * B : ℕ) : ℝ) ^ (k * B)) +
        (∫ z : ℝ, z ^ k ∂P_g) * (((k * B * (k * B) : ℕ) : ℝ))) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.mul hr
    have hsub := squeeze_zero_norm' (by simpa only [← Real.norm_eq_abs] using hbound) htend0
    simpa using hsub.add_const (∫ z : ℝ, z ^ k ∂P_g)
  exact hvec.continuous_comp (continuous_apply 0)

private lemma prod_sub_prod_abs_le {ι : Type*} {M δ : ℝ} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ x ∈ s, |f x| ≤ M) (hg : ∀ x ∈ s, |g x| ≤ M) (hM : 0 ≤ M)
    (hdiff : ∀ x ∈ s, |f x - g x| ≤ δ) (hδ : 0 ≤ δ) :
    |∏ x ∈ s, f x - ∏ x ∈ s, g x| ≤ (s.card : ℝ) * M ^ (s.card - 1) * δ := by
  classical
  have hprod_le : ∀ (t : Finset ι) (h : ι → ℝ), (∀ x ∈ t, |h x| ≤ M) →
      |∏ x ∈ t, h x| ≤ M ^ t.card := by
    intro t h hh
    rw [Finset.abs_prod]
    calc ∏ x ∈ t, |h x| ≤ ∏ _x ∈ t, M := by gcongr with x hx; exact hh x hx
      _ = M ^ t.card := by simp
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hf' : ∀ x ∈ s, |f x| ≤ M := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hg' : ∀ x ∈ s, |g x| ≤ M := fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    have hdiff' : ∀ x ∈ s, |f x - g x| ≤ δ := fun x hx ↦ hdiff x (Finset.mem_insert_of_mem hx)
    have ih' := ih hf' hg' hdiff'
    have hfa := hf a (Finset.mem_insert_self a s)
    have hda := hdiff a (Finset.mem_insert_self a s)
    have hgs := hprod_le s g hg'
    have h1 : f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
        f a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) + (f a - g a) * ∏ x ∈ s, g x := by ring
    rw [h1]
    have hsub1 : |f a * (∏ x ∈ s, f x - ∏ x ∈ s, g x)| ≤
        M * ((s.card : ℝ) * M ^ (s.card - 1) * δ) := by
      rw [abs_mul]
      exact mul_le_mul hfa ih' (abs_nonneg _) hM
    have hsub2 : |(f a - g a) * ∏ x ∈ s, g x| ≤ δ * M ^ s.card := by
      rw [abs_mul]
      exact mul_le_mul hda hgs (abs_nonneg _) hδ
    have hpow : M * ((s.card : ℝ) * M ^ (s.card - 1) * δ) + δ * M ^ s.card ≤
        (((s.card + 1 : ℕ) : ℝ) * M ^ s.card * δ) := by
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · simp [h0]
      · have hsucc : s.card - 1 + 1 = s.card := Nat.sub_add_cancel hpos
        have hMpow : M * M ^ (s.card - 1) = M ^ s.card := by
          rw [← pow_succ', hsucc]
        refine (calc M * ((s.card : ℝ) * M ^ (s.card - 1) * δ) + δ * M ^ s.card
          _ = (s.card : ℝ) * (M * M ^ (s.card - 1)) * δ + M ^ s.card * δ := by ring
          _ = (s.card : ℝ) * M ^ s.card * δ + M ^ s.card * δ := by rw [hMpow]
          _ = (((s.card + 1 : ℕ) : ℝ) * M ^ s.card * δ) := by push_cast; ring).le
    exact (abs_add_le _ _).trans ((add_le_add hsub1 hsub2).trans hpow)

/-- **Asymptotic independence of one-branch rooted trees and rescaled unlabeled scalar trees**
(`app-classification.tex`, Lemma `lem:Ztau-indpt`): for any finite sets $S_0 \subseteq \mathcal{S}$
and $T_0 \subseteq \mathcal{T}_{\mathrm{scalar}}$, the family
$\{Z_{\sigma, i} : \sigma \in S_0, i \in [n]\} \cup \{n^{-1/2} Z_\tau : \tau \in T_0\}$ is
asymptotically independent. -/
theorem oneBranch_unlabeledTree_asymptoticallyIndependent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerSequence P μ μ₀ A)
    (S₀ : Finset OneBranchTree) (T₀ : Finset UnlabeledTree) :
    AsymptoticallyIndependent P (fun n ↦ (↥S₀ × Fin n) ⊕ ↥T₀)
      (fun n idx ω ↦ match idx with
        | Sum.inl ⟨σ, i⟩ => σ.1.1.evalVector (A n ω) i
        | Sum.inr τ => (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.1.evalScalar (A n ω)) := by
  classical
  let fBσ : OneBranchTree → ℕ := fun σ ↦
    Quotient.liftOn σ.1 VectorDiagram.numNonRoot (fun _ _ ⟨f⟩ ↦ f.numNonRoot_eq)
  let fBτ : UnlabeledTree → ℕ := fun τ ↦
    Quotient.liftOn τ.1 ScalarDiagram.numVerts (fun _ _ ⟨f⟩ ↦ f.numVerts_eq)
  let B : ℕ := max (S₀.sup fBσ) (T₀.sup fBτ)
  let C_aut : ℕ := max
    (S₀.sup fun σ : OneBranchTree ↦ σ.1.autCard)
    (T₀.sup fun τ : UnlabeledTree ↦ τ.1.autCard)
  have hBσ : ∀ σ : S₀, Quotient.liftOn σ.1.1 VectorDiagram.numNonRoot
      (fun _ _ ⟨f⟩ ↦ f.numNonRoot_eq) ≤ B := fun σ ↦
    (Finset.le_sup (f := fBσ) σ.2).trans (le_max_left _ _)
  have hBτ : ∀ τ : T₀, Quotient.liftOn τ.1.1 ScalarDiagram.numVerts
      (fun _ _ ⟨f⟩ ↦ f.numVerts_eq) ≤ B := fun τ ↦
    (Finset.le_sup (f := fBτ) τ.2).trans (le_max_right _ _)
  have hAut_σ : ∀ σ : S₀, σ.1.1.autCard ≤ C_aut := fun σ ↦
    (Finset.le_sup (f := fun σ : OneBranchTree ↦ σ.1.autCard) σ.2).trans (le_max_left _ _)
  have hAut_τ : ∀ τ : T₀, τ.1.1.autCard ≤ C_aut := fun τ ↦
    (Finset.le_sup (f := fun τ : UnlabeledTree ↦ τ.1.autCard) τ.2).trans (le_max_right _ _)
  intro q
  let M_g : ℝ := 1 + (Nat.factorial q : ℝ) * ((C_aut : ℝ) ^ q)
  have hMg_pos : 1 ≤ M_g := le_add_of_nonneg_right (by positivity)
  have hwb_q : 0 ≤ wignerMomentBound μ μ₀ (q * B) := wignerMomentBound_nonneg μ μ₀ (q * B)
  let C_joint : ℝ :=
    (2 + wignerMomentBound μ μ₀ (q * B)) * ((q * B + 1 : ℕ) : ℝ) *
      (((q + q * B : ℕ) : ℝ) ^ (q * B)) +
    M_g ^ q * (((q * B * (q + q * B) : ℕ) : ℝ))
  have hC_nn : 0 ≤ C_joint := by
    have hMg_nn : 0 ≤ M_g := by linarith
    positivity
  let M_tot : ℝ := M_g + C_joint
  have hMtot_nn : 0 ≤ M_tot := by linarith
  let C_tot : ℝ := C_joint + (q : ℝ) * M_tot ^ (q - 1) * C_joint
  refine ⟨fun n ↦ C_tot * (n : ℝ) ^ (-(1 / 2 : ℝ)), ?_, ?_⟩
  · have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul hr
  · intro n k hkq
    dsimp only
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero]
      have hpos : ∀ idx ∈ k.support, 0 < k idx :=
        fun idx h ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
      have : IsProbabilityMeasure P := (hA 0).1
      have hzero : ∀ g : ((↥S₀ × Fin 0) ⊕ ↥T₀) → Ω → ℝ, (∀ idx ω, g idx ω = 0) →
          (∫ ω, (k.prod fun idx m ↦ g idx ω ^ m) ∂P) -
            k.prod (fun idx m ↦ ∫ ω, g idx ω ^ m ∂P) = 0 := by
        intro g hg
        by_cases hne : k.support.Nonempty
        · obtain ⟨idx, hidx⟩ := hne
          have hzero_term : ∀ ω, g idx ω ^ k idx = 0 := fun ω ↦ by
            rw [hg idx ω, zero_pow (hpos _ hidx).ne']
          have hk1 : ∀ ω, (k.prod fun j m ↦ g j ω ^ m) = 0 :=
            fun ω ↦ Finset.prod_eq_zero hidx (hzero_term ω)
          have hk2 : k.prod (fun j m ↦ ∫ ω, g j ω ^ m ∂P) = 0 := by
            refine Finset.prod_eq_zero hidx ?_
            have hz : (fun ω ↦ g idx ω ^ k idx) = fun _ ↦ (0 : ℝ) := funext hzero_term
            dsimp only
            rw [hz, integral_zero]
          simp_rw [hk1]
          rw [hk2, integral_zero, sub_self]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          simp [Finsupp.prod, hne]
      rw [hzero _ (fun idx ω ↦ by
        rcases idx with ⟨σ, i⟩ | τ
        · exact Fin.elim0 i
        · simp), abs_zero]
      positivity
    -- Now 0 < n
    let Xn (idx : (↥S₀ × Fin n) ⊕ ↥T₀) (ω : Ω) : ℝ :=
      match idx with
      | Sum.inl ⟨σ, i⟩ => σ.1.1.evalVector (A n ω) i
      | Sum.inr τ => (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.1.evalScalar (A n ω)
    let kV := k.support.filter fun idx ↦ ∃ x, idx = Sum.inl x
    let kS := k.support.filter fun idx ↦ ∃ x, idx = Sum.inr x
    let listFrom : ∀ (s : Finset ((↥S₀ × Fin n) ⊕ ↥T₀)), List ((↥S₀ × Fin n) ⊕ ↥T₀) := fun s ↦
      s.toList.flatMap fun idx ↦ List.replicate (k idx) idx
    have hlist_prod : ∀ (s : Finset ((↥S₀ × Fin n) ⊕ ↥T₀)) (f : _ → ℝ),
        (s.toList.map fun idx ↦ f idx ^ k idx).prod = ((listFrom s).map f).prod := fun s f ↦ by
      dsimp only [listFrom]
      induction s.toList with
      | nil => simp
      | cons a l ih =>
        simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
          List.prod_replicate, ih]
    let LV : List (↥S₀ × Fin n) := (listFrom kV).filterMap fun
      | Sum.inl x => some x
      | Sum.inr _ => none
    let LS : List ↥T₀ := (listFrom kS).filterMap fun
      | Sum.inl _ => none
      | Sum.inr y => some y
    let σ' : Fin LV.length → OneBranchTree := fun p ↦ (LV.get p).1.1
    let i' : Fin LV.length → Fin n := fun p ↦ (LV.get p).2
    let τ' : Fin LS.length → UnlabeledTree := fun p ↦ (LS.get p).1
    have hsum_toList : ∀ (s : Finset ((↥S₀ × Fin n) ⊕ ↥T₀)) (f : _ → ℕ),
        (s.toList.map f).sum = ∑ x ∈ s, f x := fun s f ↦ by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hprod_toList : ∀ (s : Finset ((↥S₀ × Fin n) ⊕ ↥T₀)) (f : _ → ℝ),
        (s.toList.map f).prod = ∏ x ∈ s, f x := fun s f ↦ by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hq_eq : LV.length + LS.length = q := by
      have hlenV : LV.length = ∑ idx ∈ kV, k idx := by
        have hlen : ∀ l : List ((↥S₀ × Fin n) ⊕ ↥T₀),
            (∀ idx ∈ l, ∃ x, idx = Sum.inl x) →
            (l.filterMap fun | Sum.inl x => some x | Sum.inr _ => none).length = l.length := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a l ih =>
            obtain ⟨x, hx⟩ := hl a (by simp)
            subst hx
            simp [ih fun idx hm ↦ hl idx (by simp [hm])]
        rw [hlen]
        · dsimp only [listFrom]
          rw [List.length_flatMap, ← hsum_toList kV k]
          simp [List.length_replicate]
        · intro idx hm
          rw [List.mem_flatMap] at hm
          obtain ⟨idx', hmem, hrep⟩ := hm
          rw [List.mem_replicate] at hrep
          rw [hrep.2]
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
      have hlenS : LS.length = ∑ idx ∈ kS, k idx := by
        have hlen : ∀ l : List ((↥S₀ × Fin n) ⊕ ↥T₀),
            (∀ idx ∈ l, ∃ x, idx = Sum.inr x) →
            (l.filterMap fun | Sum.inl _ => none | Sum.inr y => some y).length = l.length := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a l ih =>
            obtain ⟨y, hy⟩ := hl a (by simp)
            subst hy
            simp [ih fun idx hm ↦ hl idx (by simp [hm])]
        rw [hlen]
        · dsimp only [listFrom]
          rw [List.length_flatMap, ← hsum_toList kS k]
          simp [List.length_replicate]
        · intro idx hm
          rw [List.mem_flatMap] at hm
          obtain ⟨idx', hmem, hrep⟩ := hm
          rw [List.mem_replicate] at hrep
          rw [hrep.2]
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
      have hpart : kV ∪ kS = k.support := by
        ext idx; simp only [kV, kS, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases idx with x | y <;> [exact Or.inl ⟨h, x, rfl⟩; exact Or.inr ⟨h, y, rfl⟩]
      have hdisj : Disjoint kV kS := Finset.disjoint_filter.mpr fun idx _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
        rw [h1] at h2; cases h2
      rw [hlenV, hlenS, ← Finset.sum_union hdisj, hpart]
      exact hkq
    have hprod_eq : ∀ ω,
        (k.prod fun idx m ↦ Xn idx ω ^ m) =
        (∏ p : Fin LV.length, (σ' p).1.evalVector (A n ω) (i' p)) *
          (∏ p : Fin LS.length, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τ' p).1.evalScalar (A n ω)) := by
      intro ω
      have hpart : kV ∪ kS = k.support := by
        ext idx; simp only [kV, kS, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases idx with x | y <;> [exact Or.inl ⟨h, x, rfl⟩; exact Or.inr ⟨h, y, rfl⟩]
      have hdisj : Disjoint kV kS := Finset.disjoint_filter.mpr fun idx _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
        rw [h1] at h2; cases h2
      dsimp only [Finsupp.prod]
      rw [← hpart, Finset.prod_union hdisj]
      congr 1
      · rw [← hprod_toList kV (fun idx ↦ Xn idx ω ^ k idx), hlist_prod kV (fun idx ↦ Xn idx ω)]
        have hflV : ∀ l : List ((↥S₀ × Fin n) ⊕ ↥T₀), (∀ idx ∈ l, ∃ x, idx = Sum.inl x) →
            (l.map fun idx ↦ Xn idx ω).prod =
            ((l.filterMap fun | Sum.inl x => some x | Sum.inr _ => none).map
              fun x ↦ x.1.1.1.evalVector (A n ω) x.2).prod := by
          intro l hl
          induction l with
          | nil => simp
          | cons a l ih =>
            obtain ⟨x, hx⟩ := hl a (by simp)
            subst hx
            simp only [List.map_cons, List.prod_cons, ih fun idx hm ↦ hl idx (by simp [hm])]
            rfl
        rw [hflV (listFrom kV) (fun idx hm ↦ by
          rw [List.mem_flatMap] at hm; obtain ⟨idx', hmem, hrep⟩ := hm
          rw [List.mem_replicate] at hrep; rw [hrep.2]
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2)]
        change (LV.map fun x ↦ x.1.1.1.evalVector (A n ω) x.2).prod = _
        have hgp : ∀ (L' : List (↥S₀ × Fin n)) (f : ↥S₀ × Fin n → ℝ),
            (L'.map f).prod = ∏ p : Fin L'.length, f (L'.get p) := fun L' f ↦ by
          induction L' with
          | nil => simp
          | cons a l ih =>
            change f a * (l.map f).prod = ∏ p : Fin (l.length + 1), f ((a :: l).get p)
            rw [Fin.prod_univ_succ, ih]; rfl
        exact hgp LV (fun x ↦ x.1.1.1.evalVector (A n ω) x.2)
      · rw [← hprod_toList kS (fun idx ↦ Xn idx ω ^ k idx), hlist_prod kS (fun idx ↦ Xn idx ω)]
        have hflS : ∀ l : List ((↥S₀ × Fin n) ⊕ ↥T₀), (∀ idx ∈ l, ∃ y, idx = Sum.inr y) →
            (l.map fun idx ↦ Xn idx ω).prod =
            ((l.filterMap fun | Sum.inl _ => none | Sum.inr y => some y).map
              fun y ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * y.1.1.evalScalar (A n ω)).prod := by
          intro l hl
          induction l with
          | nil => simp
          | cons a l ih =>
            obtain ⟨y, hy⟩ := hl a (by simp)
            subst hy
            simp only [List.map_cons, List.prod_cons, ih fun idx hm ↦ hl idx (by simp [hm])]
            rfl
        rw [hflS (listFrom kS) (fun idx hm ↦ by
          rw [List.mem_flatMap] at hm; obtain ⟨idx', hmem, hrep⟩ := hm
          rw [List.mem_replicate] at hrep; rw [hrep.2]
          exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2)]
        change (LS.map fun y ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * y.1.1.evalScalar (A n ω)).prod = _
        have hgp : ∀ (L' : List ↥T₀) (f : ↥T₀ → ℝ),
            (L'.map f).prod = ∏ p : Fin L'.length, f (L'.get p) := fun L' f ↦ by
          induction L' with
          | nil => simp
          | cons a l ih =>
            change f a * (l.map f).prod = ∏ p : Fin (l.length + 1), f ((a :: l).get p)
            rw [Fin.prod_univ_succ, ih]; rfl
        exact hgp LS (fun y ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * y.1.1.evalScalar (A n ω))
    have hgauss_mom_le : ∀ (m : ℕ) (v : ℝ≥0), m ≤ q → (v : ℝ) ≤ (C_aut : ℝ) →
        |∫ z : ℝ, z ^ m ∂gaussianReal 0 v| ≤ M_g := by
      intro m v hm hv
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, abs_one]
        exact hMg_pos
      rw [integral_pow_gaussianReal_eq_card_perfectMatching]
      have hcard_le : (Fintype.card (PerfectMatching (Finset.univ : Finset (Fin m))) : ℝ) ≤
          (Nat.factorial q : ℝ) := by
        have h2j_le : ∀ j : ℕ, Nat.doubleFactorial (2 * j - 1) ≤ Nat.factorial (2 * j) := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            rcases Nat.eq_zero_or_pos j with rfl | hj
            · norm_num [Nat.doubleFactorial]
            · have hsub : 2 * (j + 1) - 1 = (2 * j - 1) + 2 := by omega
              have hm1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
              rw [hsub, Nat.doubleFactorial_add_two]
              have hfac : Nat.factorial (2 * (j + 1)) =
                  (2 * (j + 1)) * (2 * j + 1) * Nat.factorial (2 * j) := by
                rw [hm1, Nat.factorial_succ, Nat.factorial_succ]
                ring
              rw [hfac]
              have hsub1 : (2 * j - 1) + 2 = 2 * j + 1 := by omega
              have hle1 : (2 * j - 1) + 2 ≤ 2 * (j + 1) * (2 * j + 1) := by
                rw [hsub1]
                exact Nat.le_mul_of_pos_left _ (by positivity)
              exact Nat.mul_le_mul hle1 ih
        have h1 :
            Fintype.card (PerfectMatching (Finset.univ : Finset (Fin m))) ≤ Nat.factorial m := by
          rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
          · rw [card_perfectMatching_two_mul j]
            exact h2j_le j
          · have hodd : Odd (Finset.univ : Finset (Fin (2 * j + 1))).card := by
              rw [Finset.card_fin]
              exact Nat.odd_iff.mpr (by omega)
            simp [card_perfectMatching_odd hodd]
        exact_mod_cast h1.trans (Nat.factorial_le hm)
      have hpow_le : (Real.sqrt (v : ℝ)) ^ m ≤ (C_aut : ℝ) ^ q := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m]
        rcases eq_or_ne C_aut 0 with hC0 | hC0
        · have hv0 : (v : ℝ) = 0 := by
            rw [hC0, Nat.cast_zero] at hv
            exact le_antisymm hv v.2
          rw [hv0, hC0, Nat.cast_zero, Real.zero_rpow (by norm_num), Real.rpow_natCast,
            zero_pow hm0.ne']
          exact pow_nonneg (le_refl 0) q
        · have hC1 : (1 : ℝ) ≤ (C_aut : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hC0)
          calc (((v : ℝ) ^ (1 / 2 : ℝ)) ^ (m : ℝ))
            _ ≤ ((C_aut : ℝ)) ^ (m : ℝ) := by
                have h1 : (v : ℝ) ^ (1 / 2 : ℝ) ≤ (C_aut : ℝ) := by
                  calc (v : ℝ) ^ (1 / 2 : ℝ)
                    _ ≤ (C_aut : ℝ) ^ (1 / 2 : ℝ) :=
                        Real.rpow_le_rpow v.2 hv (by norm_num)
                    _ ≤ (C_aut : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 (by norm_num)
                    _ = (C_aut : ℝ) := Real.rpow_one _
                exact Real.rpow_le_rpow (by positivity) h1 (Nat.cast_nonneg _)
            _ ≤ (C_aut : ℝ) ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 (by exact_mod_cast hm)
            _ = (C_aut : ℝ) ^ q := Real.rpow_natCast _ _
      rw [abs_of_nonneg (by positivity)]
      calc (Fintype.card (PerfectMatching (Finset.univ : Finset (Fin m))) : ℝ) *
            Real.sqrt (v : ℝ) ^ m
        _ ≤ (Nat.factorial q : ℝ) * (C_aut : ℝ) ^ q :=
            mul_le_mul hcard_le hpow_le (by positivity) (by positivity)
        _ ≤ M_g := by dsimp only [M_g]; linarith
    let gaussMom (idx : (↥S₀ × Fin n) ⊕ ↥T₀) (m : ℕ) : ℝ :=
      match idx with
      | Sum.inl ⟨σ, _⟩ => ∫ z : ℝ, z ^ m ∂gaussianReal 0 ⟨(σ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
      | Sum.inr τ => ∫ z : ℝ, z ^ m ∂gaussianReal 0 ⟨(τ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
    have hGP_eq_k :
        (∏ key ∈ (Finset.univ : Finset (Fin LV.length)).image (fun p ↦ (σ' p, i' p)),
            ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin LV.length)).filter
              fun p ↦ (σ' p, i' p) = key).card
                ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
          (∏ v ∈ (Finset.univ : Finset (Fin LS.length)).image τ',
            ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin LS.length)).filter fun p ↦ τ' p = v).card
              ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩) =
        k.prod gaussMom := by
      have hcount_list_V : ∀ key : OneBranchTree × Fin n,
          ((Finset.univ : Finset (Fin LV.length)).filter fun p ↦ (σ' p, i' p) = key).card =
          LV.countP (fun x ↦ (x.1.1, x.2) = key) := by
        intro key
        rw [← Fintype.card_subtype]
        have hcnt : ∀ (l : List (↥S₀ × Fin n)) (P_pred : ↥S₀ × Fin n → Prop) [DecidablePred P_pred],
            Fintype.card { p : Fin l.length // P_pred (l.get p) } =
              l.countP (fun x ↦ decide (P_pred x)) := by
          intro l P_pred _
          induction l with
          | nil => simp
          | cons a l ih =>
            let eFin : { p : Fin (a :: l).length // P_pred ((a :: l).get p) } ≃
                ({ _x : Unit // P_pred a } ⊕ { p : Fin l.length // P_pred (l.get p) }) :=
              { toFun := fun ⟨p, hp⟩ ↦ Fin.cases (fun h0 ↦ Sum.inl ⟨(), h0⟩)
                  (fun p' h' ↦ Sum.inr ⟨p', h'⟩) p hp
                invFun := fun
                  | Sum.inl ⟨(), h0⟩ => ⟨0, h0⟩
                  | Sum.inr ⟨p', h'⟩ => ⟨p'.succ, h'⟩
                left_inv := fun ⟨p, hp⟩ ↦ by cases p using Fin.cases <;> rfl
                right_inv := fun x ↦ by rcases x with ⟨⟨⟩, _⟩ | ⟨_, _⟩ <;> rfl }
            rw [Fintype.card_congr eFin, Fintype.card_sum, ih, List.countP_cons]
            by_cases h : P_pred a <;> simp [h]; omega
        exact hcnt LV (fun x ↦ (x.1.1, x.2) = key)
      have hcount_list_S : ∀ v : UnlabeledTree,
          ((Finset.univ : Finset (Fin LS.length)).filter fun p ↦ τ' p = v).card =
          LS.countP (fun y ↦ y.1 = v) := by
        intro v
        rw [← Fintype.card_subtype]
        have hcnt : ∀ (l : List ↥T₀) (P_pred : ↥T₀ → Prop) [DecidablePred P_pred],
            Fintype.card { p : Fin l.length // P_pred (l.get p) } =
              l.countP (fun x ↦ decide (P_pred x)) := by
          intro l P_pred _
          induction l with
          | nil => simp
          | cons a l ih =>
            let eFin : { p : Fin (a :: l).length // P_pred ((a :: l).get p) } ≃
                ({ _x : Unit // P_pred a } ⊕ { p : Fin l.length // P_pred (l.get p) }) :=
              { toFun := fun ⟨p, hp⟩ ↦ Fin.cases (fun h0 ↦ Sum.inl ⟨(), h0⟩)
                  (fun p' h' ↦ Sum.inr ⟨p', h'⟩) p hp
                invFun := fun
                  | Sum.inl ⟨(), h0⟩ => ⟨0, h0⟩
                  | Sum.inr ⟨p', h'⟩ => ⟨p'.succ, h'⟩
                left_inv := fun ⟨p, hp⟩ ↦ by cases p using Fin.cases <;> rfl
                right_inv := fun x ↦ by rcases x with ⟨⟨⟩, _⟩ | ⟨_, _⟩ <;> rfl }
            rw [Fintype.card_congr eFin, Fintype.card_sum, ih, List.countP_cons]
            by_cases h : P_pred a <;> simp [h]; omega
        exact hcnt LS (fun y ↦ y.1 = v)
      let fV_key : { idx // idx ∈ kV } → OneBranchTree × Fin n := fun ⟨idx, hidx⟩ ↦
        match idx with
        | Sum.inl ⟨σ, i⟩ => (σ.1, i)
        | Sum.inr _ => False.elim (by
            obtain ⟨_, hy⟩ := (Finset.mem_filter.mp hidx).2
            cases hy)
      let fS_key : { idx // idx ∈ kS } → UnlabeledTree := fun ⟨idx, hidx⟩ ↦
        match idx with
        | Sum.inr y => y.1
        | Sum.inl _ => False.elim (by
            obtain ⟨_, hx⟩ := (Finset.mem_filter.mp hidx).2
            cases hx)
      have hV_supp : (Finset.univ : Finset (Fin LV.length)).image (fun p ↦ (σ' p, i' p)) =
          kV.attach.image fV_key := by
        ext key
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach, Subtype.exists]
        constructor
        · rintro ⟨p, rfl⟩
          have hmem : LV.get p ∈ LV := List.get_mem _ _
          dsimp only [LV, listFrom] at hmem
          rw [List.mem_filterMap] at hmem
          obtain ⟨idx, hidx, hsome⟩ := hmem
          rcases idx with x | y
          · simp only [Option.some.injEq] at hsome
            rw [List.mem_flatMap] at hidx
            obtain ⟨idx', hmem', hrep⟩ := hidx
            rw [List.mem_replicate] at hrep
            have hmem'_kV : idx' ∈ kV := Finset.mem_toList.mp hmem'
            rw [← hrep.2] at hmem'_kV
            refine ⟨Sum.inl x, hmem'_kV, ?_⟩
            dsimp only [fV_key, σ', i']
            rw [hsome]
          · simp at hsome
        · rintro ⟨idx, hidx, rfl⟩
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hidx).2
          subst hx
          have hk0 : k (Sum.inl x) ≠ 0 :=
            Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hidx).1
          have hmem_L : (Sum.inl x : (↥S₀ × Fin n) ⊕ ↥T₀) ∈ listFrom kV := by
            rw [List.mem_flatMap]
            exact ⟨Sum.inl x, Finset.mem_toList.mpr hidx, List.mem_replicate.mpr ⟨hk0, rfl⟩⟩
          have hmem_LV : x ∈ LV := List.mem_filterMap.mpr ⟨Sum.inl x, hmem_L, rfl⟩
          obtain ⟨p, hp⟩ := List.mem_iff_get.mp hmem_LV
          exact ⟨p, by simp only [σ', i', fV_key, hp]⟩
      have hS_supp : (Finset.univ : Finset (Fin LS.length)).image τ' =
          kS.attach.image fS_key := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach, Subtype.exists]
        constructor
        · rintro ⟨p, rfl⟩
          have hmem : LS.get p ∈ LS := List.get_mem _ _
          dsimp only [LS, listFrom] at hmem
          rw [List.mem_filterMap] at hmem
          obtain ⟨idx, hidx, hsome⟩ := hmem
          rcases idx with x | y
          · simp at hsome
          · simp only [Option.some.injEq] at hsome
            rw [List.mem_flatMap] at hidx
            obtain ⟨idx', hmem', hrep⟩ := hidx
            rw [List.mem_replicate] at hrep
            have hmem'_kS : idx' ∈ kS := Finset.mem_toList.mp hmem'
            rw [← hrep.2] at hmem'_kS
            refine ⟨Sum.inr y, hmem'_kS, ?_⟩
            dsimp only [fS_key, τ']
            rw [hsome]
        · rintro ⟨idx, hidx, rfl⟩
          obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hidx).2
          subst hy
          have hk0 : k (Sum.inr y) ≠ 0 :=
            Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hidx).1
          have hmem_L : (Sum.inr y : (↥S₀ × Fin n) ⊕ ↥T₀) ∈ listFrom kS := by
            rw [List.mem_flatMap]
            exact ⟨Sum.inr y, Finset.mem_toList.mpr hidx, List.mem_replicate.mpr ⟨hk0, rfl⟩⟩
          have hmem_LS : y ∈ LS := List.mem_filterMap.mpr ⟨Sum.inr y, hmem_L, rfl⟩
          obtain ⟨p, hp⟩ := List.mem_iff_get.mp hmem_LS
          exact ⟨p, by simp only [τ', fS_key, hp]⟩
      have hc_flat : ∀ (L' : List ((↥S₀ × Fin n) ⊕ ↥T₀)) (a : (↥S₀ × Fin n) ⊕ ↥T₀),
          L'.Nodup →
          (L'.flatMap fun idx ↦ List.replicate (k idx) idx).count a =
            if a ∈ L' then k a else 0 := by
        intro L' a hnod
        induction L' with
        | nil => simp
        | cons b L' ih =>
          rw [List.nodup_cons] at hnod
          rw [List.flatMap_cons, List.count_append, ih hnod.2]
          by_cases hab : b = a
          · subst hab
            simp [hnod.1]
          · simp only [List.count_replicate, beq_iff_eq, hab, ↓reduceIte, zero_add]
            by_cases haL : a ∈ L' <;> simp [haL, Ne.symm hab]
      have hLV_count : ∀ key : ↥S₀ × Fin n, LV.countP (fun x ↦ (x.1.1, x.2) = (key.1.1, key.2)) =
          if Sum.inl key ∈ kV then k (Sum.inl key) else 0 := by
        intro key
        have hid_inj : ∀ x₁ x₂ : ↥S₀ × Fin n, (x₁.1.1, x₁.2) = (x₂.1.1, x₂.2) ↔ x₁ = x₂ := by
          intro ⟨⟨σ₁, _⟩, i₁⟩ ⟨⟨σ₂, _⟩, i₂⟩
          simp [Subtype.ext_iff]
        have heq_cnt : LV.countP (fun x ↦ (x.1.1, x.2) = (key.1.1, key.2)) = LV.count key := by
          have hcnt : ∀ l : List (↥S₀ × Fin n),
              l.countP (fun x ↦ decide ((x.1.1, x.2) = (key.1.1, key.2))) = l.count key := by
            intro l
            induction l with
            | nil => simp
            | cons b l ih =>
              rw [List.countP_cons, List.count_cons, ih]
              by_cases hb : b = key
              · subst hb
                simp
              · have hb' : (b.1.1, b.2) ≠ (key.1.1, key.2) := fun h ↦ hb ((hid_inj b key).mp h)
                simp [hb, hb']
          exact hcnt LV
        rw [heq_cnt]
        dsimp only [LV, listFrom]
        have hc : ∀ l : List ((↥S₀ × Fin n) ⊕ ↥T₀),
            (l.filterMap fun | Sum.inl x => some x | Sum.inr _ => none).count key =
              l.count (Sum.inl key) := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih =>
            rcases a with x | y
            · by_cases h : x = key <;> simp [h, ih]
            · simp [ih]
        rw [hc, hc_flat _ _ (Finset.nodup_toList kV)]
        simp [Finset.mem_toList]
      have hLS_count : ∀ v : ↥T₀, LS.countP (fun y ↦ y.1 = v.1) =
          if Sum.inr v ∈ kS then k (Sum.inr v) else 0 := by
        intro v
        have heq_cnt : LS.countP (fun y ↦ y.1 = v.1) = LS.count v := by
          have hcnt : ∀ l : List ↥T₀, l.countP (fun y ↦ decide (y.1 = v.1)) = l.count v := by
            intro l
            induction l with
            | nil => simp
            | cons b l ih =>
              rw [List.countP_cons, List.count_cons, ih]
              by_cases hb : b = v
              · subst hb
                simp
              · have hb' : b.1 ≠ v.1 := fun h ↦ hb (Subtype.ext h)
                simp only [decide_eq_true_eq, hb', ↓reduceIte, beq_iff_eq, hb]
          exact hcnt LS
        rw [heq_cnt]
        dsimp only [LS, listFrom]
        have hc : ∀ l : List ((↥S₀ × Fin n) ⊕ ↥T₀),
            (l.filterMap fun | Sum.inl _ => none | Sum.inr y => some y).count v =
              l.count (Sum.inr v) := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih =>
            rcases a with x | y
            · simp [ih]
            · by_cases h : y = v <;> simp [h, ih]
        rw [hc, hc_flat _ _ (Finset.nodup_toList kS)]
        simp [Finset.mem_toList]
      have hpart : kV ∪ kS = k.support := by
        ext idx; simp only [kV, kS, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases idx with x | y <;> [exact Or.inl ⟨h, x, rfl⟩; exact Or.inr ⟨h, y, rfl⟩]
      have hdisj : Disjoint kV kS := Finset.disjoint_filter.mpr fun idx _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
        rw [h1] at h2; cases h2
      dsimp only [Finsupp.prod]
      rw [← hpart, Finset.prod_union hdisj]
      congr 1
      · rw [hV_supp, Finset.prod_image (fun a _ b _ hab ↦ by
          rcases a with ⟨idx₁, ha⟩
          rcases b with ⟨idx₂, hb⟩
          obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨x₂, hx₂⟩ := (Finset.mem_filter.mp hb).2
          subst hx₁; subst hx₂
          dsimp only [fV_key] at hab
          have hx : x₁ = x₂ := Prod.ext (Subtype.ext (congrArg Prod.fst hab))
            (congrArg (fun z : OneBranchTree × Fin n ↦ z.2) hab)
          exact Subtype.ext (congrArg Sum.inl hx))]
        rw [← Finset.prod_attach kV (fun idx ↦ gaussMom idx (k idx))]
        refine Finset.prod_congr rfl fun ⟨idx, hidx⟩ _ ↦ ?_
        obtain ⟨⟨σ, i⟩, hx⟩ := (Finset.mem_filter.mp hidx).2
        subst hx
        dsimp only [fV_key]
        rw [hcount_list_V, hLV_count ⟨σ, i⟩]
        simp only [hidx, ↓reduceIte]
        rfl
      · rw [hS_supp, Finset.prod_image (fun a _ b _ hab ↦ by
          rcases a with ⟨idx₁, ha⟩
          rcases b with ⟨idx₂, hb⟩
          obtain ⟨y₁, hy₁⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨y₂, hy₂⟩ := (Finset.mem_filter.mp hb).2
          subst hy₁; subst hy₂
          dsimp only [fS_key] at hab
          exact Subtype.ext (congrArg Sum.inr (Subtype.ext hab)))]
        rw [← Finset.prod_attach kS (fun idx ↦ gaussMom idx (k idx))]
        refine Finset.prod_congr rfl fun ⟨idx, hidx⟩ _ ↦ ?_
        obtain ⟨τ, hy⟩ := (Finset.mem_filter.mp hidx).2
        subst hy
        dsimp only [fS_key]
        rw [hcount_list_S, hLS_count τ]
        simp only [hidx, ↓reduceIte]
        rfl
    have hGP_le_pow : |k.prod gaussMom| ≤ M_g ^ q := by
      have h1 : |k.prod gaussMom| ≤ M_g ^ k.support.card := by
        rw [Finsupp.prod, Finset.abs_prod]
        calc ∏ idx ∈ k.support, |gaussMom idx (k idx)|
          _ ≤ ∏ _ ∈ k.support, M_g := by
              gcongr with idx hidx
              have hm_le : k idx ≤ q := by
                rw [← hkq]
                exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hidx
              rcases idx with ⟨σ, i⟩ | τ
              · exact hgauss_mom_le (k (Sum.inl (σ, i))) ⟨(σ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
                  hm_le (show (σ.1.1.autCard : ℝ) ≤ (C_aut : ℝ) from by exact_mod_cast hAut_σ σ)
              · exact hgauss_mom_le (k (Sum.inr τ)) ⟨(τ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
                  hm_le (show (τ.1.1.autCard : ℝ) ≤ (C_aut : ℝ) from by exact_mod_cast hAut_τ τ)
          _ = M_g ^ k.support.card := by simp
      have hcard_le : k.support.card ≤ q := by
        have hpos : ∀ idx ∈ k.support, 1 ≤ k idx := fun idx h ↦
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
        calc k.support.card = ∑ _ ∈ k.support, 1 := by simp
          _ ≤ ∑ idx ∈ k.support, k idx := Finset.sum_le_sum hpos
          _ = q := hkq
      exact h1.trans (pow_le_pow_right₀ hMg_pos hcard_le)
    have hjoint_err :
        |∫ ω, (k.prod fun idx m ↦ Xn idx ω ^ m) ∂P - k.prod gaussMom| ≤
          C_joint * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simp_rw [hprod_eq]
      rw [← hGP_eq_k]
      have h := joint_moment_oneBranch_unlabeledTree_bound hn (hA n) σ' i' τ' (B := B)
        (fun p ↦ hBσ (LV.get p).1) (fun p ↦ hBτ (LS.get p))
      have hGP_val_le :
          (∏ key ∈ (Finset.univ : Finset (Fin LV.length)).image (fun p ↦ (σ' p, i' p)),
              ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin LV.length)).filter
                fun p ↦ (σ' p, i' p) = key).card
                  ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
            (∏ v ∈ (Finset.univ : Finset (Fin LS.length)).image τ',
              ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin LS.length)).filter fun p ↦ τ' p = v).card
                ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩) ≤ M_g ^ q := by
        rw [hGP_eq_k]
        exact (le_abs_self _).trans hGP_le_pow
      have hC_le :
          (1 + wignerMomentBound μ μ₀ ((LV.length + LS.length) * B)) *
              (((LV.length + LS.length) * B + 1 : ℕ) : ℝ) *
              (((LV.length + (LV.length + LS.length) * B : ℕ) : ℝ) ^
                ((LV.length + LS.length) * B)) +
            (∏ key ∈ (Finset.univ : Finset (Fin LV.length)).image (fun p ↦ (σ' p, i' p)),
                ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin LV.length)).filter
                  fun p ↦ (σ' p, i' p) = key).card
                    ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
              (∏ v ∈ (Finset.univ : Finset (Fin LS.length)).image τ',
                ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin LS.length)).filter fun p ↦ τ' p = v).card
                  ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
              (((LV.length + LS.length) * B *
                (LV.length + (LV.length + LS.length) * B) : ℕ) : ℝ) ≤
            C_joint := by
        have hLV_le : LV.length ≤ q := by omega
        rw [hq_eq]
        have : ∀ a₁ a₂ : ℕ, a₁ ≤ a₂ → ((a₁ : ℕ) : ℝ) ≤ ((a₂ : ℕ) : ℝ) := fun _ _ h ↦ by
          exact_mod_cast h
        have hpow_b : (((LV.length + q * B : ℕ) : ℝ) ^ (q * B)) ≤
          (((q + q * B : ℕ) : ℝ) ^ (q * B)) :=
          pow_le_pow_left₀ (by positivity) (this _ _ (by omega)) _
        dsimp only [C_joint]
        gcongr
        linarith
      exact h.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    have hsingle_err : ∀ idx ∈ k.support,
        |(∫ ω, Xn idx ω ^ k idx ∂P) - gaussMom idx (k idx)| ≤
          C_joint * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro idx hidx
      have hm_le : k idx ≤ q := by
        rw [← hkq]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hidx
      rcases idx with ⟨σ, i⟩ | τ
      · have hmulB : k (Sum.inl (σ, i)) * B ≤ q * B := Nat.mul_le_mul_right B hm_le
        have h := joint_moment_oneBranch_unlabeledTree_bound hn (hA n)
          (fun _ : Fin (k (Sum.inl (σ, i))) ↦ σ.1) (fun _ ↦ i) Fin.elim0
          (B := B) (fun _ ↦ hBσ σ) (fun p ↦ Fin.elim0 p)
        simp only [Finset.univ_eq_empty, Finset.image_empty, Finset.prod_empty, mul_one,
          add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        have hkpos : 0 < k (Sum.inl (σ, i)) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hidx)
        have himg : ((Finset.univ : Finset (Fin (k (Sum.inl (σ, i))))).image
            (fun _ ↦ (σ.1, i))) = {(σ.1, i)} := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨_, h'⟩ ↦ h'.symm, fun h' ↦ ⟨⟨0, hkpos⟩, h'.symm⟩⟩
        rw [himg, Finset.prod_singleton, Finset.filter_const] at h
        simp only [↓reduceIte, Finset.card_univ, Fintype.card_fin] at h
        have hmg := hgauss_mom_le (k (Sum.inl (σ, i))) ⟨(σ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
          hm_le (show (σ.1.1.autCard : ℝ) ≤ (C_aut : ℝ) from by exact_mod_cast hAut_σ σ)
        have hmombd : wignerMomentBound μ μ₀ (k (Sum.inl (σ, i)) * B) ≤
            1 + wignerMomentBound μ μ₀ (q * B) :=
          wignerMomentBound_le_one_add (hA n).2.1 (hA n).2.2.1 hmulB
        have hpow_mono : ((k (Sum.inl (σ, i)) + k (Sum.inl (σ, i)) * B : ℕ) : ℝ) ^
              (k (Sum.inl (σ, i)) * B) ≤
            ((q + q * B : ℕ) : ℝ) ^ (q * B) := by
          have hle1 : ((k (Sum.inl (σ, i)) + k (Sum.inl (σ, i)) * B : ℕ) : ℝ) ≤
              ((q + q * B : ℕ) : ℝ) := by exact_mod_cast (by omega :
                k (Sum.inl (σ, i)) + k (Sum.inl (σ, i)) * B ≤ q + q * B)
          have h1 : ((k (Sum.inl (σ, i)) + k (Sum.inl (σ, i)) * B : ℕ) : ℝ) ^
                (k (Sum.inl (σ, i)) * B) ≤
              ((q + q * B : ℕ) : ℝ) ^ (k (Sum.inl (σ, i)) * B) :=
            pow_le_pow_left₀ (by positivity) hle1 _
          have h2 : ((q + q * B : ℕ) : ℝ) ^ (k (Sum.inl (σ, i)) * B) ≤
              ((q + q * B : ℕ) : ℝ) ^ (q * B) := by
            rcases Nat.eq_zero_or_pos B with hB0 | hBpos
            · simp [hB0]
            · exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q + q * B)) hmulB
          exact h1.trans h2
        have hC_sub :
            (1 + wignerMomentBound μ μ₀ (k (Sum.inl (σ, i)) * B)) *
                ((k (Sum.inl (σ, i)) * B + 1 : ℕ) : ℝ) *
                ((k (Sum.inl (σ, i)) + k (Sum.inl (σ, i)) * B : ℕ) : ℝ) ^
                  (k (Sum.inl (σ, i)) * B) +
              (∫ z : ℝ, z ^ k (Sum.inl (σ, i)) ∂gaussianReal 0
                ⟨(σ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
                (((k (Sum.inl (σ, i)) * B *
                  (k (Sum.inl (σ, i)) + k (Sum.inl (σ, i)) * B) : ℕ) : ℝ)) ≤
              C_joint := by
          have h1w : 1 + wignerMomentBound μ μ₀ (k (Sum.inl (σ, i)) * B) ≤
              2 + wignerMomentBound μ μ₀ (q * B) := by linarith
          have h2n : ((k (Sum.inl (σ, i)) * B + 1 : ℕ) : ℝ) ≤ ((q * B + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ hmulB
          have hgm : ∫ z : ℝ, z ^ k (Sum.inl (σ, i)) ∂gaussianReal 0
                ⟨(σ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩ ≤ M_g ^ q :=
            ((le_abs_self _).trans hmg).trans (le_self_pow₀ hMg_pos (by omega))
          have hmuln : (((k (Sum.inl (σ, i)) * B *
                (k (Sum.inl (σ, i)) + k (Sum.inl (σ, i)) * B) : ℕ) : ℝ)) ≤
              (((q * B * (q + q * B) : ℕ) : ℝ)) := by
            exact_mod_cast Nat.mul_le_mul hmulB
              (by omega : k (Sum.inl (σ, i)) + k (Sum.inl (σ, i)) * B ≤ q + q * B)
          have hwb_nn : 0 ≤ wignerMomentBound μ μ₀ (k (Sum.inl (σ, i)) * B) :=
            wignerMomentBound_nonneg _ _ _
          dsimp only [C_joint]
          gcongr
        exact h.trans (mul_le_mul_of_nonneg_right hC_sub (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · have hmulB : k (Sum.inr τ) * B ≤ q * B := Nat.mul_le_mul_right B hm_le
        have h := joint_moment_oneBranch_unlabeledTree_bound hn (hA n)
          Fin.elim0 Fin.elim0 (fun _ : Fin (k (Sum.inr τ)) ↦ τ.1)
          (B := B) (fun p ↦ Fin.elim0 p) (fun _ ↦ hBτ τ)
        simp only [Finset.univ_eq_empty, Finset.image_empty, Finset.prod_empty, one_mul,
          zero_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        have hkpos : 0 < k (Sum.inr τ) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hidx)
        have himg : ((Finset.univ : Finset (Fin (k (Sum.inr τ)))).image (fun _ ↦ τ.1)) = {τ.1} := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨_, h'⟩ ↦ h'.symm, fun h' ↦ ⟨⟨0, hkpos⟩, h'.symm⟩⟩
        rw [himg, Finset.prod_singleton, Finset.filter_const] at h
        simp only [↓reduceIte, Finset.card_univ, Fintype.card_fin] at h
        have hmg := hgauss_mom_le (k (Sum.inr τ)) ⟨(τ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
          hm_le (show (τ.1.1.autCard : ℝ) ≤ (C_aut : ℝ) from by exact_mod_cast hAut_τ τ)
        have hmombd : wignerMomentBound μ μ₀ (k (Sum.inr τ) * B) ≤
            1 + wignerMomentBound μ μ₀ (q * B) :=
          wignerMomentBound_le_one_add (hA n).2.1 (hA n).2.2.1 hmulB
        have hpow_mono : ((k (Sum.inr τ) * B : ℕ) : ℝ) ^ (k (Sum.inr τ) * B) ≤
            ((q + q * B : ℕ) : ℝ) ^ (q * B) := by
          have hle1 : ((k (Sum.inr τ) * B : ℕ) : ℝ) ≤ ((q + q * B : ℕ) : ℝ) := by
            exact_mod_cast (by omega : k (Sum.inr τ) * B ≤ q + q * B)
          have h1 : ((k (Sum.inr τ) * B : ℕ) : ℝ) ^ (k (Sum.inr τ) * B) ≤
              ((q + q * B : ℕ) : ℝ) ^ (k (Sum.inr τ) * B) :=
            pow_le_pow_left₀ (by positivity) hle1 _
          have h2 : ((q + q * B : ℕ) : ℝ) ^ (k (Sum.inr τ) * B) ≤
              ((q + q * B : ℕ) : ℝ) ^ (q * B) := by
            rcases Nat.eq_zero_or_pos B with hB0 | hBpos
            · simp [hB0]
            · exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q + q * B)) hmulB
          exact h1.trans h2
        have hC_sub :
            (1 + wignerMomentBound μ μ₀ (k (Sum.inr τ) * B)) *
                ((k (Sum.inr τ) * B + 1 : ℕ) : ℝ) *
                ((k (Sum.inr τ) * B : ℕ) : ℝ) ^ (k (Sum.inr τ) * B) +
              (∫ z : ℝ, z ^ k (Sum.inr τ) ∂gaussianReal 0
                ⟨(τ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
                (((k (Sum.inr τ) * B * (k (Sum.inr τ) * B) : ℕ) : ℝ)) ≤
              C_joint := by
          have h1w : 1 + wignerMomentBound μ μ₀ (k (Sum.inr τ) * B) ≤
              2 + wignerMomentBound μ μ₀ (q * B) := by linarith
          have h2n : ((k (Sum.inr τ) * B + 1 : ℕ) : ℝ) ≤ ((q * B + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ hmulB
          have hgm : ∫ z : ℝ, z ^ k (Sum.inr τ) ∂gaussianReal 0
                ⟨(τ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩ ≤ M_g ^ q :=
            ((le_abs_self _).trans hmg).trans (le_self_pow₀ hMg_pos (by omega))
          have hmuln : (((k (Sum.inr τ) * B * (k (Sum.inr τ) * B) : ℕ) : ℝ)) ≤
              (((q * B * (q + q * B) : ℕ) : ℝ)) := by
            exact_mod_cast Nat.mul_le_mul hmulB (by omega : k (Sum.inr τ) * B ≤ q + q * B)
          have hwb_nn : 0 ≤ wignerMomentBound μ μ₀ (k (Sum.inr τ) * B) :=
            wignerMomentBound_nonneg _ _ _
          dsimp only [C_joint]
          gcongr
        exact h.trans (mul_le_mul_of_nonneg_right hC_sub (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    have hcard_le : k.support.card ≤ q := by
      have hpos : ∀ idx ∈ k.support, 1 ≤ k idx := fun idx h ↦
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
      calc k.support.card = ∑ _ ∈ k.support, 1 := by simp
        _ ≤ ∑ idx ∈ k.support, k idx := Finset.sum_le_sum hpos
        _ = q := hkq
    have hrpow_le1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (by norm_num)
    have hgauss_le_M : ∀ idx ∈ k.support, |gaussMom idx (k idx)| ≤ M_tot := fun idx hidx ↦ by
      have hm_le : k idx ≤ q := by
        rw [← hkq]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hidx
      have hmg : |gaussMom idx (k idx)| ≤ M_g := by
        rcases idx with ⟨σ, i⟩ | τ
        · exact hgauss_mom_le (k (Sum.inl (σ, i))) ⟨(σ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
            hm_le (show (σ.1.1.autCard : ℝ) ≤ (C_aut : ℝ) from by exact_mod_cast hAut_σ σ)
        · exact hgauss_mom_le (k (Sum.inr τ)) ⟨(τ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
            hm_le (show (τ.1.1.autCard : ℝ) ≤ (C_aut : ℝ) from by exact_mod_cast hAut_τ τ)
      dsimp only [M_tot]; linarith
    have hXn_le_M : ∀ idx ∈ k.support, |∫ ω, Xn idx ω ^ k idx ∂P| ≤ M_tot := fun idx hidx ↦ by
      have h1 := hsingle_err idx hidx
      have hm_le : k idx ≤ q := by
        rw [← hkq]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hidx
      have hmg : |gaussMom idx (k idx)| ≤ M_g := by
        rcases idx with ⟨σ, i⟩ | τ
        · exact hgauss_mom_le (k (Sum.inl (σ, i))) ⟨(σ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
            hm_le (show (σ.1.1.autCard : ℝ) ≤ (C_aut : ℝ) from by exact_mod_cast hAut_σ σ)
        · exact hgauss_mom_le (k (Sum.inr τ)) ⟨(τ.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
            hm_le (show (τ.1.1.autCard : ℝ) ≤ (C_aut : ℝ) from by exact_mod_cast hAut_τ τ)
      have hsub : C_joint * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ C_joint :=
        mul_le_of_le_one_right hC_nn hrpow_le1
      have htri : |∫ ω, Xn idx ω ^ k idx ∂P| ≤
          |(∫ ω, Xn idx ω ^ k idx ∂P) - gaussMom idx (k idx)| + |gaussMom idx (k idx)| := by
        calc |∫ ω, Xn idx ω ^ k idx ∂P|
          _ = |((∫ ω, Xn idx ω ^ k idx ∂P) - gaussMom idx (k idx)) + gaussMom idx (k idx)| := by
              congr 1; ring
          _ ≤ |(∫ ω, Xn idx ω ^ k idx ∂P) - gaussMom idx (k idx)| + |gaussMom idx (k idx)| :=
              abs_add_le _ _
      dsimp only [M_tot]
      linarith
    have hprod_err :
        |k.prod (fun idx m ↦ ∫ ω, Xn idx ω ^ m ∂P) - k.prod gaussMom| ≤
          ((q : ℝ) * M_tot ^ (q - 1) * C_joint) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hps := prod_sub_prod_abs_le k.support
        (fun idx ↦ ∫ ω, Xn idx ω ^ k idx ∂P) (fun idx ↦ gaussMom idx (k idx))
        hXn_le_M hgauss_le_M hMtot_nn hsingle_err (by positivity)
      change |k.prod (fun idx m ↦ ∫ ω, Xn idx ω ^ m ∂P) - k.prod gaussMom| ≤ _
      have hMtot1 : 1 ≤ M_tot := by dsimp only [M_tot]; linarith
      have hpow_M : M_tot ^ (k.support.card - 1) ≤ M_tot ^ (q - 1) :=
        pow_le_pow_right₀ hMtot1 (Nat.sub_le_sub_right hcard_le 1)
      have hcR : (k.support.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard_le
      calc |k.prod (fun idx m ↦ ∫ ω, Xn idx ω ^ m ∂P) - k.prod gaussMom|
        _ ≤ (k.support.card : ℝ) * M_tot ^ (k.support.card - 1) *
              (C_joint * (n : ℝ) ^ (-(1 / 2 : ℝ))) := hps
        _ ≤ (q : ℝ) * M_tot ^ (q - 1) * (C_joint * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
            gcongr
        _ = ((q : ℝ) * M_tot ^ (q - 1) * C_joint) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    calc |∫ ω, (k.prod fun idx m ↦ Xn idx ω ^ m) ∂P -
            k.prod (fun idx m ↦ ∫ ω, Xn idx ω ^ m ∂P)|
      _ = |(∫ ω, (k.prod fun idx m ↦ Xn idx ω ^ m) ∂P - k.prod gaussMom) -
            (k.prod (fun idx m ↦ ∫ ω, Xn idx ω ^ m ∂P) - k.prod gaussMom)| := by
          congr 1; ring
      _ ≤ |∫ ω, (k.prod fun idx m ↦ Xn idx ω ^ m) ∂P - k.prod gaussMom| +
            |k.prod (fun idx m ↦ ∫ ω, Xn idx ω ^ m ∂P) - k.prod gaussMom| :=
          abs_sub _ _
      _ ≤ C_joint * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
            ((q : ℝ) * M_tot ^ (q - 1) * C_joint) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          add_le_add hjoint_err hprod_err
      _ = C_tot * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by dsimp only [C_tot]; ring

end Papers.arxiv_2404_07881
