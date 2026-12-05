module

public import Papers.arxiv_2408_14327.ModelMoments
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Moments
import Mathlib.MeasureTheory.Integral.Pi

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunrit Chakraborty, Rayleigh Lei, XuanLong
   Nguyen, "Learning Topic Hierarchies by Tree-Directed Latent Variable Models",
   arXiv:2408.14327v1, https://arxiv.org/abs/2408.14327v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-! # Collapsed Gibbs Sampling Equations and Eq. (9) Erratum
Formalizes Section 6 collapsed Gibbs equations: Eq. (8), repaired Eq. (9), Eqs. (10)–(11),
posterior mean estimators, and the counterexample refuting printed Eq. (9). -/

public section

namespace Papers.arxiv_2408_14327

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped ENNReal NNReal Matrix Nat

/-! ### 4. Section 6 Collapsed Gibbs Equations and Eq. (9) Erratum -/

section CollapsedGibbs
/-- Vertex `z(c, ℓ)` at depth `ℓ : Fin J` along path `c` of a uniform-depth DRT `T`. -/
noncomputable def pathVertexAt {K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (c : T.Leaf) (ℓ : Fin J) : Fin K := T.pathVertex c.1 (Fin.cast (hJ.eq c).symm ℓ)
theorem pathVertexAt_def {K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J) (c : T.Leaf)
    (ℓ : Fin J) : pathVertexAt T hJ c ℓ = T.pathVertex c.1 (Fin.cast (hJ.eq c).symm ℓ) := by rfl
theorem pathVertexAt_injective {K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (c : T.Leaf) : Function.Injective (pathVertexAt T hJ c) :=
  fun _ _ h ↦ Fin.cast_injective _ (pathVertex_injective T c.1 h)
theorem image_pathVertexAt_eq_pathVertexFinset {K J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (c : T.Leaf) :
    univ.image (pathVertexAt T hJ c) = T.pathVertexFinset c.1 := by
  ext k; simp only [mem_image, mem_univ, true_and, DRT.mem_pathVertexFinset_iff]
  refine ⟨fun ⟨ℓ, h⟩ ↦ h ▸ T.pathVertex_mem c.1 _, fun hk ↦ ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_range.mp (by rw [T.range_pathVertex]; exact hk)
  exact ⟨Fin.cast (hJ.eq c) j, by simpa [pathVertexAt_def] using hj⟩
/-- Path-assignment count `M_c = #{i : Fin m | C i = c}` (`body.tex:600`, using `i ∈ [m]`). -/
def gibbsPathCount {m K : ℕ} {T : DRT (Fin K)} (C : Fin m → T.Leaf) (c : T.Leaf) : ℕ :=
  (univ.filter fun i : Fin m ↦ C i = c).card
theorem gibbsPathCount_def {m K : ℕ} {T : DRT (Fin K)} (C : Fin m → T.Leaf) (c : T.Leaf) :
    gibbsPathCount C c = (univ.filter fun i : Fin m ↦ C i = c).card := by rfl
/-- Word-topic count `N_{vk}` across corpus `(x, C, L)` (`body.tex:601`). -/
noncomputable def gibbsWordTopicCount {m n K V J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (v : Fin V)
    (k : Fin K) : ℕ := ((univ : Finset (Fin m × Fin n)).filter
  fun p ↦ x p.1 p.2 = v ∧ pathVertexAt T hJ (C p.1) (L p.1 p.2) = k).card
theorem gibbsWordTopicCount_def {m n K V J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (v : Fin V)
    (k : Fin K) : gibbsWordTopicCount T hJ x C L v k = ((univ : Finset (Fin m × Fin n)).filter
      fun p ↦ x p.1 p.2 = v ∧ pathVertexAt T hJ (C p.1) (L p.1 p.2) = k).card := by rfl
/-- Total word-token count `N_{·k}` assigned to topic `k`. -/
noncomputable def gibbsTopicTotalCount {m n K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (k : Fin K) : ℕ :=
  ((univ : Finset (Fin m × Fin n)).filter fun p ↦ pathVertexAt T hJ (C p.1) (L p.1 p.2) = k).card
theorem gibbsTopicTotalCount_def {m n K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (k : Fin K) :
    gibbsTopicTotalCount T hJ C L k = ((univ : Finset (Fin m × Fin n)).filter fun p ↦
      pathVertexAt T hJ (C p.1) (L p.1 p.2) = k).card := by rfl
/-- Document-topic count `Ñ_{ik}` (`body.tex:602-605`). -/
noncomputable def gibbsDocTopicCount {m n K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (i : Fin m) (k : Fin K) : ℕ :=
  (univ.filter fun j : Fin n ↦ pathVertexAt T hJ (C i) (L i j) = k).card
theorem gibbsDocTopicCount_def {m n K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (i : Fin m) (k : Fin K) :
    gibbsDocTopicCount T hJ C L i k =
      (univ.filter fun j : Fin n ↦ pathVertexAt T hJ (C i) (L i j) = k).card := by rfl
/-- Depth count within document `i`: `#{j : Fin n | L i j = ℓ}`. -/
def gibbsDocDepthCount {m n J : ℕ} (L : Fin m → Fin n → Fin J) (i : Fin m) (ℓ : Fin J) : ℕ :=
  (univ.filter fun j : Fin n ↦ L i j = ℓ).card
theorem gibbsDocDepthCount_def {m n J : ℕ} (L : Fin m → Fin n → Fin J) (i : Fin m) (ℓ : Fin J) :
    gibbsDocDepthCount L i ℓ = (univ.filter fun j : Fin n ↦ L i j = ℓ).card := by rfl
theorem gibbsDocTopicCount_pathVertexAt {m n K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (i : Fin m) (ℓ : Fin J) :
    gibbsDocTopicCount T hJ C L i (pathVertexAt T hJ (C i) ℓ) = gibbsDocDepthCount L i ℓ := by
  rw [gibbsDocTopicCount_def, gibbsDocDepthCount_def]; congr 1; ext j
  simp [(pathVertexAt_injective T hJ (C i)).eq_iff]
theorem gibbsDocTopicCount_of_notMem {m n K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (i : Fin m) {k : Fin K}
    (hk : k ∉ T.pathVertexList (C i).1) : gibbsDocTopicCount T hJ C L i k = 0 := by
  rw [gibbsDocTopicCount_def, card_eq_zero, filter_eq_empty_iff]
  exact fun j _ h ↦ hk (h ▸ T.pathVertex_mem (C i).1 _)
theorem sum_gibbsWordTopicCount_eq_gibbsTopicTotalCount {m n K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (k : Fin K) :
    ∑ v : Fin V, gibbsWordTopicCount T hJ x C L v k = gibbsTopicTotalCount T hJ C L k := by
  simp_rw [gibbsWordTopicCount_def, gibbsTopicTotalCount_def]
  rw [card_eq_sum_card_fiberwise (f := fun p : Fin m × Fin n ↦ x p.1 p.2)
    (s := univ.filter fun p ↦ pathVertexAt T hJ (C p.1) (L p.1 p.2) = k)
    (t := (univ : Finset (Fin V))) fun _ _ ↦ mem_univ _]
  exact sum_congr rfl fun v _ ↦ congrArg card (by ext p; simp [and_comm])
theorem sum_gibbsDocTopicCount_path {m n K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (i : Fin m) :
    ∑ k ∈ T.pathVertexFinset (C i).1, gibbsDocTopicCount T hJ C L i k = n := by
  rw [← image_pathVertexAt_eq_pathVertexFinset T hJ (C i),
    sum_image fun _ _ _ _ h ↦ pathVertexAt_injective T hJ (C i) h]
  simp_rw [gibbsDocTopicCount_pathVertexAt, gibbsDocDepthCount_def]
  simpa using (card_eq_sum_card_fiberwise (f := fun j ↦ L i j) (s := univ)
    (t := (univ : Finset (Fin J))) fun _ _ ↦ mem_univ _).symm
theorem sum_gibbsPathCount {m K : ℕ} {T : DRT (Fin K)} (C : Fin m → T.Leaf) :
    ∑ c ∈ T.leafFinset, gibbsPathCount C c = m := by
  simp_rw [gibbsPathCount_def]
  simpa using (card_eq_sum_card_fiberwise (f := C) (s := univ) (t := T.leafFinset)
    fun i _ ↦ T.mem_leafFinset (C i)).symm
private lemma gamma_nat_add_pos (k : ℕ) {r : ℝ} (hr : 0 < r) : 0 < Real.Gamma ((k : ℝ) + r) :=
  Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hr)
private lemma prod_gamma_update_one {α : Type*} [DecidableEq α] (s : Finset α) {a₀ : α}
    (ha₀ : a₀ ∈ s) (c : α → ℕ) {r : ℝ} (hr : 0 < r) :
    (∏ a ∈ s, Real.Gamma (((c a + if a = a₀ then 1 else 0 : ℕ) : ℝ) + r)) =
      ((c a₀ : ℝ) + r) * ∏ a ∈ s, Real.Gamma ((c a : ℝ) + r) := by
  let f (a : α) := Real.Gamma (((c a + if a = a₀ then 1 else 0 : ℕ) : ℝ) + r)
  change ∏ a ∈ s, f a = _
  rw [← mul_prod_erase s f ha₀, ← mul_prod_erase s (fun a ↦ Real.Gamma ((c a : ℝ) + r)) ha₀,
    show ∏ a ∈ s.erase a₀, f a = ∏ a ∈ s.erase a₀, Real.Gamma ((c a : ℝ) + r) from
      prod_congr rfl fun a ha ↦ by simp [f, ne_of_mem_erase ha]]
  simp [f, add_right_comm (c a₀ : ℝ) 1 r,
    Real.Gamma_add_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hr).ne', mul_assoc]
theorem integral_prod_pow_symmDirichlet {ι : Type*} [Fintype ι] [Nonempty ι] {a : ℝ} (ha : 0 < a)
    (c : ι → ℕ) : ∫ p, (∏ i : ι, p i ^ c i) ∂(dirichletMeasure fun _ : ι ↦ a) =
      (Real.Gamma ((Fintype.card ι : ℝ) * a) / (Real.Gamma a) ^ Fintype.card ι) *
        (∏ i : ι, Real.Gamma ((c i : ℝ) + a)) /
        Real.Gamma (∑ i : ι, (c i : ℝ) + (Fintype.card ι : ℝ) * a) := by
  rw [integral_prod_pow_dirichletMeasure (fun _ ↦ ha) c]
  simp only [sum_const, card_univ, nsmul_eq_mul, prod_div_distrib, prod_const]
  rw [show (∏ i : ι, Real.Gamma (a + c i)) = ∏ i : ι, Real.Gamma ((c i : ℝ) + a) from
    prod_congr rfl fun i _ ↦ by rw [add_comm], add_comm ((Fintype.card ι : ℝ) * a)]; ring
theorem integral_eval_mul_prod_pow_symmDirichlet_div {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ℝ} (ha : 0 < a) (c : ι → ℕ) (i₀ : ι) :
    (∫ p, p i₀ * (∏ i : ι, p i ^ c i) ∂(dirichletMeasure fun _ : ι ↦ a)) /
      (∫ p, (∏ i : ι, p i ^ c i) ∂(dirichletMeasure fun _ : ι ↦ a)) =
      ((c i₀ : ℝ) + a) / (∑ i : ι, (c i : ℝ) + (Fintype.card ι : ℝ) * a) := by
  classical
  let c' : ι → ℕ := fun i ↦ c i + if i = i₀ then 1 else 0
  have hnum : (fun p : EuclideanSpace ℝ ι ↦ p i₀ * ∏ i : ι, p i ^ c i) =
      fun p ↦ ∏ i : ι, p i ^ c' i := funext fun p ↦ by
    rw [← mul_prod_erase univ (fun i ↦ p i ^ c' i) (mem_univ i₀),
      ← mul_prod_erase univ (fun i ↦ p i ^ c i) (mem_univ i₀),
      show (∏ i ∈ univ.erase i₀, p i ^ c' i) = ∏ i ∈ univ.erase i₀, p i ^ c i from
        prod_congr rfl fun i hi ↦ by simp [c', ne_of_mem_erase hi]]
    simp [c', pow_succ']; ring
  have hsum' : ∑ i : ι, (c' i : ℝ) = ∑ i : ι, (c i : ℝ) + 1 := by simp [c', sum_add_distrib]
  have hκ : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  have hsp : 0 < ∑ i : ι, (c i : ℝ) + (Fintype.card ι : ℝ) * a :=
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (mul_pos hκ ha)
  have h1 := (Real.Gamma_pos_of_pos hsp).ne'; have h2 := (Real.Gamma_pos_of_pos (mul_pos hκ ha)).ne'
  have h3 := (Real.Gamma_pos_of_pos ha).ne'
  have h4 : (∏ i : ι, Real.Gamma ((c i : ℝ) + a)) ≠ 0 :=
    (prod_pos (s := univ) fun i _ ↦ gamma_nat_add_pos (c i) ha).ne'
  rw [hnum, integral_prod_pow_symmDirichlet ha c', integral_prod_pow_symmDirichlet ha c, hsum',
    prod_gamma_update_one univ (mem_univ i₀) c ha, add_right_comm (∑ i : ι, (c i : ℝ)) 1 _,
    Real.Gamma_add_one hsp.ne']; field_simp
private lemma integral_eval_mul_prod_pi_div {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    {a : ℝ} (ha : 0 < a) (c : ι → κ → ℕ) (i₀ : ι) (k₀ : κ) :
    (∫ θ : ι → EuclideanSpace ℝ κ, θ i₀ k₀ * ∏ i, ∏ k, θ i k ^ c i k
        ∂(Measure.pi fun _ : ι ↦ dirichletMeasure fun _ : κ ↦ a)) /
      (∫ θ : ι → EuclideanSpace ℝ κ, ∏ i, ∏ k, θ i k ^ c i k
        ∂(Measure.pi fun _ : ι ↦ dirichletMeasure fun _ : κ ↦ a)) =
      ((c i₀ k₀ : ℝ) + a) / (∑ k, (c i₀ k : ℝ) + (Fintype.card κ : ℝ) * a) := by
  classical
  have : ∀ _ : ι, IsProbabilityMeasure (dirichletMeasure fun _ : κ ↦ a) :=
    fun _ ↦ isProbabilityMeasure_dirichletMeasure fun _ ↦ ha
  let g (i : ι) (θi : EuclideanSpace ℝ κ) := ∏ k : κ, θi k ^ c i k
  let f (i : ι) (θi : EuclideanSpace ℝ κ) := if i = i₀ then θi k₀ * g i θi else g i θi
  have hnum : (fun θ : ι → EuclideanSpace ℝ κ ↦ θ i₀ k₀ * ∏ i, ∏ k, θ i k ^ c i k) =
      fun θ ↦ ∏ i, f i (θ i) := funext fun θ ↦ by
    rw [← mul_prod_erase univ (fun i ↦ f i (θ i)) (mem_univ i₀),
      ← mul_prod_erase univ (fun i ↦ g i (θ i)) (mem_univ i₀),
      show (∏ i ∈ univ.erase i₀, f i (θ i)) = ∏ i ∈ univ.erase i₀, g i (θ i) from
        prod_congr rfl fun i hi ↦ by simp [f, ne_of_mem_erase hi]]
    simp [f, g, mul_assoc]
  have hκ : 0 < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α := κ))
  have hden : (∏ i ∈ univ.erase i₀, ∫ θi, g i θi ∂(dirichletMeasure fun _ : κ ↦ a)) ≠ 0 :=
    (prod_pos fun i _ ↦ by
      simp only [g, integral_prod_pow_symmDirichlet ha]
      exact div_pos (mul_pos (div_pos (Real.Gamma_pos_of_pos (mul_pos hκ ha))
        (pow_pos (Real.Gamma_pos_of_pos ha) _)) (prod_pos fun _ _ ↦ gamma_nat_add_pos _ ha))
        (Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos
          (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (mul_pos hκ ha)))).ne'
  rw [hnum, integral_fintype_prod_eq_prod f, integral_fintype_prod_eq_prod g,
    ← mul_prod_erase univ (fun i ↦ ∫ θi, f i θi ∂_) (mem_univ i₀),
    ← mul_prod_erase univ (fun i ↦ ∫ θi, g i θi ∂_) (mem_univ i₀),
    show (∏ i ∈ univ.erase i₀, ∫ θi, f i θi ∂(dirichletMeasure fun _ : κ ↦ a)) =
      ∏ i ∈ univ.erase i₀, ∫ θi, g i θi ∂(dirichletMeasure fun _ : κ ↦ a) from
        prod_congr rfl fun i hi ↦ by simp [f, ne_of_mem_erase hi],
    mul_div_mul_right _ _ hden]
  simpa [f, g] using integral_eval_mul_prod_pow_symmDirichlet_div ha (c i₀) k₀
/-- Conditional likelihood of corpus `x` given `(C, L)` and topic distributions `θ`. -/
noncomputable def gibbsCorpusLikelihood {m n K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (θ : Fin K → EuclideanSpace ℝ (Fin V)) : ℝ :=
  ∏ i : Fin m, ∏ j : Fin n, θ (pathVertexAt T hJ (C i) (L i j)) (x i j)
theorem gibbsCorpusLikelihood_def {m n K V J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J)
    (θ : Fin K → EuclideanSpace ℝ (Fin V)) : gibbsCorpusLikelihood T hJ x C L θ =
      ∏ i : Fin m, ∏ j : Fin n, θ (pathVertexAt T hJ (C i) (L i j)) (x i j) := by rfl
theorem gibbsCorpusLikelihood_eq_prod_counts {m n K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (θ : Fin K → EuclideanSpace ℝ (Fin V)) :
    gibbsCorpusLikelihood T hJ x C L θ =
      ∏ k : Fin K, ∏ v : Fin V, (θ k v) ^ gibbsWordTopicCount T hJ x C L v k := by
  rw [gibbsCorpusLikelihood_def, ← Fintype.prod_prod_type', ← prod_fiberwise_of_maps_to
    (s := univ) (t := univ) (g := fun p : Fin m × Fin n ↦
      (pathVertexAt T hJ (C p.1) (L p.1 p.2), x p.1 p.2)) (fun _ _ ↦ mem_univ _) _,
    Fintype.prod_prod_type]
  refine prod_congr rfl fun k _ ↦ prod_congr rfl fun v _ ↦ ?_
  have hc : ∀ p ∈ (univ : Finset (Fin m × Fin n)).filter
      (fun p ↦ (pathVertexAt T hJ (C p.1) (L p.1 p.2), x p.1 p.2) = (k, v)),
      (θ (pathVertexAt T hJ (C p.1) (L p.1 p.2))).ofLp (x p.1 p.2) = (θ k).ofLp v := fun p hp ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (mem_filter.mp hp).2; rfl
  rw [prod_congr rfl hc, prod_const, gibbsWordTopicCount_def]
  congr 2; ext p; simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]; tauto
/-- Equation (8) (`body.tex:595`): marginalized corpus probability `p(X | C, L)`. -/
noncomputable def gibbsCorpusMarginal {m n K V J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (η : ℝ) : ℝ :=
  (Real.Gamma ((V : ℝ) * η) / (Real.Gamma η) ^ V) ^ K *
    ∏ k : Fin K, (∏ v : Fin V, Real.Gamma ((gibbsWordTopicCount T hJ x C L v k : ℝ) + η)) /
      Real.Gamma ((gibbsTopicTotalCount T hJ C L k : ℝ) + (V : ℝ) * η)
theorem gibbsCorpusMarginal_def {m n K V J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (η : ℝ) :
    gibbsCorpusMarginal T hJ x C L η = (Real.Gamma ((V : ℝ) * η) / (Real.Gamma η) ^ V) ^ K *
      ∏ k : Fin K, (∏ v : Fin V, Real.Gamma ((gibbsWordTopicCount T hJ x C L v k : ℝ) + η)) /
        Real.Gamma ((gibbsTopicTotalCount T hJ C L k : ℝ) + (V : ℝ) * η) := by rfl
theorem integral_gibbsCorpusLikelihood_eq_gibbsCorpusMarginal {m n K V J : ℕ} [NeZero V]
    (T : DRT (Fin K)) (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) {η : ℝ} (hη : 0 < η) :
    ∫ θ, gibbsCorpusLikelihood T hJ x C L θ
        ∂(Measure.pi fun _ : Fin K ↦ dirichletMeasure fun _ : Fin V ↦ η) =
      gibbsCorpusMarginal T hJ x C L η := by
  have : ∀ _ : Fin K, IsProbabilityMeasure (dirichletMeasure fun _ : Fin V ↦ η) :=
    fun _ ↦ isProbabilityMeasure_dirichletMeasure fun _ ↦ hη
  simp_rw [gibbsCorpusLikelihood_eq_prod_counts]
  rw [integral_fintype_prod_eq_prod (fun k (θk : EuclideanSpace ℝ (Fin V)) ↦
    ∏ v : Fin V, θk v ^ gibbsWordTopicCount T hJ x C L v k)]
  simp_rw [integral_prod_pow_symmDirichlet hη, Fintype.card_fin, mul_div_assoc,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, gibbsCorpusMarginal_def]
  congr 1; refine prod_congr rfl fun k _ ↦ ?_
  rw [← Nat.cast_sum, sum_gibbsWordTopicCount_eq_gibbsTopicTotalCount]
/-- Conditional likelihood of `(C, L)` given `(π, β)`. -/
noncomputable def gibbsLatentLikelihood {m n K J : ℕ} {T : DRT (Fin K)} (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (π : EuclideanSpace ℝ T.Leaf)
    (β : Fin m → EuclideanSpace ℝ (Fin J)) : ℝ :=
  (∏ i : Fin m, π (C i)) * (∏ i : Fin m, ∏ j : Fin n, β i (L i j))
theorem gibbsLatentLikelihood_def {m n K J : ℕ} {T : DRT (Fin K)} (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (π : EuclideanSpace ℝ T.Leaf)
    (β : Fin m → EuclideanSpace ℝ (Fin J)) : gibbsLatentLikelihood C L π β =
      (∏ i : Fin m, π (C i)) * (∏ i : Fin m, ∏ j : Fin n, β i (L i j)) := by rfl
/-- Repaired Equation (9) (`body.tex:596`): replaces `(Γ(Jα)/Γ(α))^m` with `(Γ(Jα)/Γ(α)^J)^m`. -/
noncomputable def gibbsLatentMarginalRepaired {m n K J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (π₀ α : ℝ) : ℝ :=
  (Real.Gamma ((T.digraph.leafCount : ℝ) * π₀) / (Real.Gamma π₀) ^ T.digraph.leafCount *
    (∏ c ∈ T.leafFinset, Real.Gamma ((gibbsPathCount C c : ℝ) + π₀)) /
    Real.Gamma ((m : ℝ) + (T.digraph.leafCount : ℝ) * π₀)) *
  ((Real.Gamma ((J : ℝ) * α) / (Real.Gamma α) ^ J) ^ m * ∏ i : Fin m,
    (∏ k ∈ T.pathVertexFinset (C i).1, Real.Gamma ((gibbsDocTopicCount T hJ C L i k : ℝ) + α)) /
      Real.Gamma ((∑ k ∈ T.pathVertexFinset (C i).1,
        (gibbsDocTopicCount T hJ C L i k : ℝ)) + (J : ℝ) * α))
theorem gibbsLatentMarginalRepaired_def {m n K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (π₀ α : ℝ) :
    gibbsLatentMarginalRepaired T hJ C L π₀ α =
      (Real.Gamma ((T.digraph.leafCount : ℝ) * π₀) / (Real.Gamma π₀) ^ T.digraph.leafCount *
        (∏ c ∈ T.leafFinset, Real.Gamma ((gibbsPathCount C c : ℝ) + π₀)) /
        Real.Gamma ((m : ℝ) + (T.digraph.leafCount : ℝ) * π₀)) *
      ((Real.Gamma ((J : ℝ) * α) / (Real.Gamma α) ^ J) ^ m * ∏ i : Fin m,
        (∏ k ∈ T.pathVertexFinset (C i).1,
          Real.Gamma ((gibbsDocTopicCount T hJ C L i k : ℝ) + α)) /
          Real.Gamma ((∑ k ∈ T.pathVertexFinset (C i).1,
            (gibbsDocTopicCount T hJ C L i k : ℝ)) + (J : ℝ) * α)) := by rfl
/-- Printed Equation (9) (`body.tex:596`) with the missing `^ J` on `Γ(α)`. -/
noncomputable def gibbsLatentMarginalPrinted {m n K J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (π₀ α : ℝ) : ℝ :=
  (Real.Gamma ((T.digraph.leafCount : ℝ) * π₀) / (Real.Gamma π₀) ^ T.digraph.leafCount *
    (∏ c ∈ T.leafFinset, Real.Gamma ((gibbsPathCount C c : ℝ) + π₀)) /
    Real.Gamma ((m : ℝ) + (T.digraph.leafCount : ℝ) * π₀)) *
  ((Real.Gamma ((J : ℝ) * α) / Real.Gamma α) ^ m * ∏ i : Fin m,
    (∏ k ∈ T.pathVertexFinset (C i).1, Real.Gamma ((gibbsDocTopicCount T hJ C L i k : ℝ) + α)) /
      Real.Gamma ((∑ k ∈ T.pathVertexFinset (C i).1,
        (gibbsDocTopicCount T hJ C L i k : ℝ)) + (J : ℝ) * α))
theorem gibbsLatentMarginalPrinted_def {m n K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (π₀ α : ℝ) :
    gibbsLatentMarginalPrinted T hJ C L π₀ α =
      (Real.Gamma ((T.digraph.leafCount : ℝ) * π₀) / (Real.Gamma π₀) ^ T.digraph.leafCount *
        (∏ c ∈ T.leafFinset, Real.Gamma ((gibbsPathCount C c : ℝ) + π₀)) /
        Real.Gamma ((m : ℝ) + (T.digraph.leafCount : ℝ) * π₀)) *
      ((Real.Gamma ((J : ℝ) * α) / Real.Gamma α) ^ m * ∏ i : Fin m,
        (∏ k ∈ T.pathVertexFinset (C i).1,
          Real.Gamma ((gibbsDocTopicCount T hJ C L i k : ℝ) + α)) /
          Real.Gamma ((∑ k ∈ T.pathVertexFinset (C i).1,
            (gibbsDocTopicCount T hJ C L i k : ℝ)) + (J : ℝ) * α)) := by rfl
private lemma prod_pi_eq_prod_gibbsPathCount {m K : ℕ} {T : DRT (Fin K)} [Fintype T.Leaf]
    (C : Fin m → T.Leaf) (π : EuclideanSpace ℝ T.Leaf) :
    (∏ i : Fin m, π (C i)) = ∏ c : T.Leaf, (π c) ^ gibbsPathCount C c := by
  rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := C) (fun _ _ ↦ mem_univ _)
    (fun i ↦ π (C i))]
  refine prod_congr rfl fun c _ ↦ ?_; rw [gibbsPathCount_def, ← prod_const]
  exact prod_congr rfl fun i hi ↦ congrArg π (mem_filter.mp hi).2
private lemma prod_beta_eq_prod_gibbsDocDepthCount {m n J : ℕ} (L : Fin m → Fin n → Fin J)
    (i : Fin m) (βi : EuclideanSpace ℝ (Fin J)) :
    (∏ j : Fin n, βi (L i j)) = ∏ ℓ : Fin J, (βi ℓ) ^ gibbsDocDepthCount L i ℓ := by
  rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := L i) (fun _ _ ↦ mem_univ _)
    (fun j ↦ βi (L i j))]
  refine prod_congr rfl fun ℓ _ ↦ ?_; rw [gibbsDocDepthCount_def, ← prod_const]
  exact prod_congr rfl fun j hj ↦ congrArg βi (mem_filter.mp hj).2
private lemma card_leaf_eq_leafCount {K : ℕ} (T : DRT (Fin K)) [Fintype T.Leaf] :
    Fintype.card T.Leaf = T.digraph.leafCount := by
  rw [Digraph.leafCount_def, ← Nat.card_eq_fintype_card]
  exact (Nat.card_coe_set_eq T.digraph.leafSet).symm
theorem integral_gibbsLatentLikelihood_eq_repaired {m n K J : ℕ} (T : DRT (Fin K))
    [Fintype T.Leaf] (hJ : T.HasUniformDepth J) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) {π₀ α : ℝ} (hπ₀ : 0 < π₀) (hα : 0 < α) :
    ∫ p : EuclideanSpace ℝ T.Leaf × (Fin m → EuclideanSpace ℝ (Fin J)),
        gibbsLatentLikelihood C L p.1 p.2
        ∂((dirichletMeasure fun _ : T.Leaf ↦ π₀).prod
          (Measure.pi fun _ : Fin m ↦ dirichletMeasure fun _ : Fin J ↦ α)) =
      gibbsLatentMarginalRepaired T hJ C L π₀ α := by
  obtain ⟨l₀⟩ := T.leaf_nonempty
  have : Nonempty T.Leaf := ⟨l₀⟩
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp ((hJ.eq l₀) ▸ T.pathLength_pos l₀.1)
  have : IsProbabilityMeasure (dirichletMeasure fun _ : T.Leaf ↦ π₀) :=
    isProbabilityMeasure_dirichletMeasure fun _ ↦ hπ₀
  have : ∀ _ : Fin m, IsProbabilityMeasure (dirichletMeasure fun _ : Fin J ↦ α) :=
    fun _ ↦ isProbabilityMeasure_dirichletMeasure fun _ ↦ hα
  simp_rw [gibbsLatentLikelihood_def]
  rw [integral_prod_mul (f := fun π : EuclideanSpace ℝ T.Leaf ↦ ∏ i : Fin m, π (C i))
    (g := fun β : Fin m → EuclideanSpace ℝ (Fin J) ↦ ∏ i : Fin m, ∏ j : Fin n, β i (L i j))]
  congr 1
  · simp_rw [prod_pi_eq_prod_gibbsPathCount]
    rw [integral_prod_pow_symmDirichlet hπ₀, card_leaf_eq_leafCount]
    have hfin : T.leafFinset = univ := by ext c; simp
    rw [hfin, show (∑ c : T.Leaf, (gibbsPathCount C c : ℝ)) = m from
      by exact_mod_cast (hfin ▸ sum_gibbsPathCount C)]
  · simp_rw [prod_beta_eq_prod_gibbsDocDepthCount]
    rw [integral_fintype_prod_eq_prod (fun i (βi : EuclideanSpace ℝ (Fin J)) ↦
      ∏ ℓ : Fin J, βi ℓ ^ gibbsDocDepthCount L i ℓ)]
    simp_rw [integral_prod_pow_symmDirichlet hα, Fintype.card_fin, mul_div_assoc,
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    congr 1; refine prod_congr rfl fun i _ ↦ ?_
    rw [← image_pathVertexAt_eq_pathVertexFinset T hJ (C i),
      prod_image (fun _ _ _ _ h ↦ pathVertexAt_injective T hJ (C i) h),
      sum_image (fun _ _ _ _ h ↦ pathVertexAt_injective T hJ (C i) h)]
    simp_rw [gibbsDocTopicCount_pathVertexAt]
/-- Two-vertex digraph `0 → 1` on `Fin 2`. -/
def twoVertexDigraph : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1
@[simp] theorem twoVertexDigraph_adj (u v : Fin 2) :
    twoVertexDigraph.Adj u v ↔ u = 0 ∧ v = 1 := by rfl
/-- Two-vertex DRT `0 → 1` on `Fin 2` (`I = 1, J = 2, K = 2`) witnessing the Eq. (9) erratum. -/
def twoVertexDRT : DRT (Fin 2) where
  digraph := twoVertexDigraph
  isDRT := isDRT_fin_of_lt _ 0 (by simp only [twoVertexDigraph_adj]; decide)
    (by simp only [twoVertexDigraph_adj]; decide) (by simp only [twoVertexDigraph_adj]; decide)
    (by simp only [twoVertexDigraph_adj]; decide)
theorem twoVertexDRT_isSink_iff (v : Fin 2) : twoVertexDRT.digraph.IsSink v ↔ v = 1 := by
  simp only [Digraph.isSink_iff, twoVertexDRT, twoVertexDigraph_adj]; fin_cases v <;> decide
private lemma twoVertexDRT_pathVertexList_one : twoVertexDRT.pathVertexList 1 = [0, 1] := by
  have hr : twoVertexDRT.root = 0 := (twoVertexDRT.eq_root_of_isSource
    (by simp [Digraph.isSource_iff, twoVertexDRT, twoVertexDigraph_adj])).symm
  rw [twoVertexDRT.pathVertexList_of_adj (by simp [twoVertexDRT, twoVertexDigraph_adj] :
    twoVertexDRT.digraph.Adj 0 1), ← hr, twoVertexDRT.pathVertexList_root]; rfl
theorem twoVertexDRT_hasUniformDepth : twoVertexDRT.HasUniformDepth 2 := by
  rw [DRT.hasUniformDepth_iff]; intro l
  rw [DRT.pathLength_def, (twoVertexDRT_isSink_iff l.1).mp l.2, twoVertexDRT_pathVertexList_one]
  rfl
/-- Computable decidability of sinks in `twoVertexDRT`. -/
local instance instDecidablePredTwoVertexSink : DecidablePred twoVertexDRT.digraph.IsSink :=
  fun v ↦ decidable_of_iff (v = 1) (twoVertexDRT_isSink_iff v).symm
theorem exists_gibbsLatentMarginalPrinted_ne_integral :
    (Real.Gamma ((2 : ℕ) * (3 : ℝ)) / Real.Gamma 3 = 60 ∧
      Real.Gamma ((2 : ℕ) * (3 : ℝ)) / (Real.Gamma 3) ^ 2 = 30) ∧
    ∃ (C : Fin 1 → twoVertexDRT.Leaf) (L : Fin 1 → Fin 0 → Fin 2),
      gibbsLatentMarginalPrinted twoVertexDRT twoVertexDRT_hasUniformDepth C L 1 3 ≠
        ∫ p : EuclideanSpace ℝ twoVertexDRT.Leaf × (Fin 1 → EuclideanSpace ℝ (Fin 2)),
          gibbsLatentLikelihood C L p.1 p.2
          ∂((dirichletMeasure fun _ : twoVertexDRT.Leaf ↦ (1 : ℝ)).prod
            (Measure.pi fun _ : Fin 1 ↦ dirichletMeasure fun _ : Fin 2 ↦ (3 : ℝ))) := by
  have hG1 : Real.Gamma (1 : ℝ) = 1 := by simp
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by simp
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by simp
  have hG6 : Real.Gamma (6 : ℝ) = 120 := by
    rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  refine ⟨⟨by norm_num [hG3, hG6], by norm_num [hG3, hG6]⟩, ?_⟩
  let c₀ : twoVertexDRT.Leaf := ⟨1, (twoVertexDRT_isSink_iff 1).mpr rfl⟩
  let C : Fin 1 → twoVertexDRT.Leaf := fun _ ↦ c₀
  refine ⟨C, fun _ j ↦ Fin.elim0 j, ?_⟩
  have hl1 : twoVertexDRT.digraph.leafCount = 1 := by
    rw [Digraph.leafCount_def, show twoVertexDRT.digraph.leafSet = {1} from by
      ext v; simp [Digraph.mem_leafSet_iff, twoVertexDRT_isSink_iff], Set.ncard_singleton]
  have hleaf : twoVertexDRT.leafFinset = {c₀} := by
    ext ⟨v, hv⟩; simp only [DRT.mem_leafFinset, mem_singleton, Subtype.ext_iff, true_iff]
    exact (twoVertexDRT_isSink_iff v).mp hv
  have hpath0 : twoVertexDRT.pathVertexFinset c₀.1 = {0, 1} := by
    ext k; simp [DRT.mem_pathVertexFinset_iff, c₀, twoVertexDRT_pathVertexList_one]
  have hdoc0 : ∀ k, gibbsDocTopicCount twoVertexDRT twoVertexDRT_hasUniformDepth C
      (fun _ j ↦ Fin.elim0 j) 0 k = 0 := fun k ↦ by simp [gibbsDocTopicCount_def]
  rw [integral_gibbsLatentLikelihood_eq_repaired twoVertexDRT twoVertexDRT_hasUniformDepth C
    (fun _ j ↦ Fin.elim0 j) zero_lt_one (by norm_num : (0 : ℝ) < 3),
    gibbsLatentMarginalPrinted_def, gibbsLatentMarginalRepaired_def, hl1, hleaf, prod_singleton,
    show gibbsPathCount C c₀ = 1 from by simp [gibbsPathCount_def, C]]
  simp only [Fin.prod_univ_one]; simp_rw [hdoc0]; dsimp only [C]
  simp only [Nat.cast_one, Nat.cast_ofNat, hpath0]
  rw [prod_pair (by decide : (0 : Fin 2) ≠ 1), sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  norm_num [hG1, hG2, hG3, hG6]
/-- Repaired joint collapsed marginal `p(X, C, L) = p(X | C, L) * p(C, L)`. -/
noncomputable def gibbsJointMarginalRepaired {m n K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (π₀ α η : ℝ) : ℝ :=
  gibbsCorpusMarginal T hJ x C L η * gibbsLatentMarginalRepaired T hJ C L π₀ α
theorem gibbsJointMarginalRepaired_def {m n K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (π₀ α η : ℝ) : gibbsJointMarginalRepaired T hJ x C L π₀ α η =
      gibbsCorpusMarginal T hJ x C L η * gibbsLatentMarginalRepaired T hJ C L π₀ α := by rfl
/-- Word-topic count `N_{vk}^{-(i₀, j₀)}` excluding token `(i₀, j₀)`. -/
noncomputable def gibbsWordTopicCountWithout {m n K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (i₀ : Fin m) (j₀ : Fin n) (v : Fin V) (k : Fin K) : ℕ :=
  (((univ : Finset (Fin m × Fin n)).erase (i₀, j₀)).filter fun p ↦
    x p.1 p.2 = v ∧ pathVertexAt T hJ (C p.1) (L p.1 p.2) = k).card
/-- Topic total count `N_{·k}^{-(i₀, j₀)}` excluding token `(i₀, j₀)`. -/
noncomputable def gibbsTopicTotalCountWithout {m n K J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (i₀ : Fin m)
    (j₀ : Fin n) (k : Fin K) : ℕ := (((univ : Finset (Fin m × Fin n)).erase (i₀, j₀)).filter
  fun p ↦ pathVertexAt T hJ (C p.1) (L p.1 p.2) = k).card
/-- Document-topic count `Ñ_{ik}^{-(i₀, j₀)}` excluding token `(i₀, j₀)`. -/
noncomputable def gibbsDocTopicCountWithout {m n K J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (i₀ : Fin m)
    (j₀ : Fin n) (i : Fin m) (k : Fin K) : ℕ :=
  ((if i = i₀ then univ.erase j₀ else univ).filter fun j : Fin n ↦
    pathVertexAt T hJ (C i) (L i j) = k).card
/-- RHS weight in Equation (10) (`body.tex:610`) for updating `L_{i₀, j₀} = ℓ`. -/
noncomputable def gibbsDepthUpdateWeight {m n K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (i₀ : Fin m) (j₀ : Fin n) (η α : ℝ) (ℓ : Fin J) : ℝ :=
  ((gibbsWordTopicCountWithout T hJ x C L i₀ j₀ (x i₀ j₀) (pathVertexAt T hJ (C i₀) ℓ) : ℝ) +
      η) /
    ((gibbsTopicTotalCountWithout T hJ C L i₀ j₀ (pathVertexAt T hJ (C i₀) ℓ) : ℝ) +
      (V : ℝ) * η) *
    ((gibbsDocTopicCountWithout T hJ C L i₀ j₀ i₀ (pathVertexAt T hJ (C i₀) ℓ) : ℝ) + α)
private lemma gibbsPiMarginal_pos {m K : ℕ} (T : DRT (Fin K)) (c : T.Leaf → ℕ) {π₀ : ℝ}
    (hπ₀ : 0 < π₀) : 0 < Real.Gamma ((T.digraph.leafCount : ℝ) * π₀) /
      (Real.Gamma π₀) ^ T.digraph.leafCount *
      (∏ l ∈ T.leafFinset, Real.Gamma ((c l : ℝ) + π₀)) /
      Real.Gamma ((m : ℝ) + (T.digraph.leafCount : ℝ) * π₀) := by
  obtain ⟨l₀⟩ := T.leaf_nonempty
  have hI : (0 : ℝ) < T.digraph.leafCount := by
    rw [T.digraph.leafCount_def]
    exact Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨l₀.1, l₀.2⟩)
  exact div_pos (mul_pos (div_pos (Real.Gamma_pos_of_pos (mul_pos hI hπ₀))
    (pow_pos (Real.Gamma_pos_of_pos hπ₀) _)) (prod_pos fun _ _ ↦ gamma_nat_add_pos _ hπ₀))
    (gamma_nat_add_pos _ (mul_pos hI hπ₀))
private lemma gibbsThetaMarginal_pos {K V : ℕ} [NeZero V] (w : Fin V → Fin K → ℕ)
    (tot : Fin K → ℕ) {η : ℝ} (hη : 0 < η) :
    0 < (Real.Gamma ((V : ℝ) * η) / (Real.Gamma η) ^ V) ^ K *
      ∏ k : Fin K, (∏ v : Fin V, Real.Gamma ((w v k : ℝ) + η)) /
        Real.Gamma ((tot k : ℝ) + (V : ℝ) * η) :=
  have hV : (0 : ℝ) < V := Nat.cast_pos.mpr (NeZero.pos V)
  mul_pos (pow_pos (div_pos (Real.Gamma_pos_of_pos (mul_pos hV hη))
    (pow_pos (Real.Gamma_pos_of_pos hη) V)) K) (prod_pos fun _ _ ↦ div_pos
    (prod_pos fun _ _ ↦ gamma_nat_add_pos _ hη) (gamma_nat_add_pos _ (mul_pos hV hη)))
private lemma gibbsBetaMarginal_pos {m n J : ℕ} {κ : Type*} (hJ : 0 < J) (s : Fin m → Finset κ)
    (d : Fin m → κ → ℕ) {α : ℝ} (hα : 0 < α) :
    0 < (Real.Gamma ((J : ℝ) * α) / (Real.Gamma α) ^ J) ^ m *
      ∏ i : Fin m, (∏ k ∈ s i, Real.Gamma ((d i k : ℝ) + α)) /
        Real.Gamma ((n : ℝ) + (J : ℝ) * α) :=
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  mul_pos (pow_pos (div_pos (Real.Gamma_pos_of_pos (mul_pos hJ_pos hα))
    (pow_pos (Real.Gamma_pos_of_pos hα) J)) m) (prod_pos fun _ _ ↦ div_pos
    (prod_pos fun _ _ ↦ gamma_nat_add_pos _ hα) (gamma_nat_add_pos _ (mul_pos hJ_pos hα)))
private lemma card_filter_univ_eq_erase_add {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (P : α → Prop) [DecidablePred P] :
    (univ.filter P).card = ((univ.erase a).filter P).card + if P a then 1 else 0 := by
  conv_lhs => rw [← insert_erase (mem_univ a)]
  rw [filter_insert]; split_ifs <;> simp [card_insert_of_notMem]
private lemma card_filter_prod_updateDepth {m n J : ℕ} (P : Fin m → Fin n → Fin J → Prop)
    [∀ i j l, Decidable (P i j l)] (L : Fin m → Fin n → Fin J) (i₀ : Fin m) (j₀ : Fin n)
    (ℓ : Fin J) : ((univ : Finset (Fin m × Fin n)).filter
      fun p ↦ P p.1 p.2 (Function.update L i₀ (Function.update (L i₀) j₀ ℓ) p.1 p.2)).card =
    (((univ : Finset (Fin m × Fin n)).erase (i₀, j₀)).filter fun p ↦ P p.1 p.2 (L p.1 p.2)).card +
      if P i₀ j₀ ℓ then 1 else 0 := by
  classical
  rw [card_filter_univ_eq_erase_add (i₀, j₀), show (univ.erase (i₀, j₀)).filter
    (fun p : Fin m × Fin n ↦
      P p.1 p.2 (Function.update L i₀ (Function.update (L i₀) j₀ ℓ) p.1 p.2)) =
      (univ.erase (i₀, j₀)).filter fun p ↦ P p.1 p.2 (L p.1 p.2) from by
    ext p; simp only [mem_filter, mem_erase]; refine and_congr_right fun hp ↦ ?_
    by_cases hi : p.1 = i₀
    · subst hi; simp [Function.update_of_ne fun h ↦ hp.1 (Prod.ext rfl h)]
    · simp [Function.update_of_ne hi]]
  simp [Function.update_self]
private lemma prod_gamma_div_update {K V : ℕ} [NeZero V] (k₀ : Fin K) (v₀ : Fin V)
    (W W' : Fin V → Fin K → ℕ) (Tot Tot' : Fin K → ℕ) {η : ℝ} (hη : 0 < η)
    (hW0 : ∀ v, W' v k₀ = W v k₀ + if v = v₀ then 1 else 0) (hT0 : Tot' k₀ = Tot k₀ + 1)
    (hne : ∀ k ≠ k₀, (∀ v, W' v k = W v k) ∧ Tot' k = Tot k) :
    (∏ k, (∏ v, Real.Gamma ((W' v k : ℝ) + η)) / Real.Gamma ((Tot' k : ℝ) + V * η)) =
      (∏ k, (∏ v, Real.Gamma ((W v k : ℝ) + η)) / Real.Gamma ((Tot k : ℝ) + V * η)) *
        (((W v₀ k₀ : ℝ) + η) / ((Tot k₀ : ℝ) + V * η)) := by
  have hV : (0 : ℝ) < V := Nat.cast_pos.mpr (NeZero.pos V)
  let F (w : Fin V → Fin K → ℕ) (t : Fin K → ℕ) (k : Fin K) :=
    (∏ v, Real.Gamma ((w v k : ℝ) + η)) / Real.Gamma ((t k : ℝ) + V * η)
  change ∏ k, F W' Tot' k = (∏ k, F W Tot k) * _
  rw [← mul_prod_erase univ (F W' Tot') (mem_univ k₀),
    ← mul_prod_erase univ (F W Tot) (mem_univ k₀),
    show ∏ k ∈ univ.erase k₀, F W' Tot' k = ∏ k ∈ univ.erase k₀, F W Tot k from
      prod_congr rfl fun k hk ↦ by obtain ⟨hw, ht⟩ := hne k (ne_of_mem_erase hk); simp [F, hw, ht]]
  have h1 := (gamma_nat_add_pos (Tot k₀) (mul_pos hV hη)).ne'
  have h2 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (Tot k₀)) (mul_pos hV hη)).ne'
  have hk₀_num : (∏ v, Real.Gamma ((W' v k₀ : ℝ) + η)) =
      ((W v₀ k₀ : ℝ) + η) * ∏ v, Real.Gamma ((W v k₀ : ℝ) + η) := by
    convert prod_gamma_update_one univ (mem_univ v₀) (fun v ↦ W v k₀) hη using 2; simp [hW0]
  have hk₀_den : Real.Gamma ((Tot' k₀ : ℝ) + V * η) =
      ((Tot k₀ : ℝ) + V * η) * Real.Gamma ((Tot k₀ : ℝ) + V * η) := by
    rw [hT0, Nat.cast_add, Nat.cast_one, add_right_comm,
      Real.Gamma_add_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos hV hη)).ne']
  dsimp only [F]; rw [hk₀_num, hk₀_den]; field_simp
theorem gibbsJointMarginalRepaired_updateDepth {m n K V J : ℕ} [NeZero V] (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (i₀ : Fin m) (j₀ : Fin n) {π₀ α η : ℝ} (hπ₀ : 0 < π₀)
    (hα : 0 < α) (hη : 0 < η) : ∃ c₀ > 0, ∀ ℓ : Fin J, gibbsJointMarginalRepaired T hJ x C
      (Function.update L i₀ (Function.update (L i₀) j₀ ℓ)) π₀ α η =
        c₀ * gibbsDepthUpdateWeight T hJ x C L i₀ j₀ η α ℓ := by
  classical
  obtain ⟨l₀⟩ := T.leaf_nonempty
  have hJ_pos : 0 < J := (hJ.eq l₀) ▸ T.pathLength_pos l₀.1
  let W := gibbsWordTopicCountWithout T hJ x C L i₀ j₀
  let Tot := gibbsTopicTotalCountWithout T hJ C L i₀ j₀
  let D := gibbsDocTopicCountWithout T hJ C L i₀ j₀
  let B (d : Fin m → Fin K → ℕ) (i : Fin m) : ℝ :=
    (∏ k ∈ T.pathVertexFinset (C i).1, Real.Gamma ((d i k : ℝ) + α)) / Real.Gamma ((n : ℝ) + J * α)
  let c₁ : ℝ := (Real.Gamma ((V : ℝ) * η) / (Real.Gamma η) ^ V) ^ K *
    ∏ k : Fin K, (∏ v : Fin V, Real.Gamma ((W v k : ℝ) + η)) / Real.Gamma ((Tot k : ℝ) + V * η)
  let c₂ : ℝ := Real.Gamma ((T.digraph.leafCount : ℝ) * π₀) /
    (Real.Gamma π₀) ^ T.digraph.leafCount *
    (∏ c ∈ T.leafFinset, Real.Gamma ((gibbsPathCount C c : ℝ) + π₀)) /
    Real.Gamma ((m : ℝ) + (T.digraph.leafCount : ℝ) * π₀)
  let c₃ : ℝ := (Real.Gamma ((J : ℝ) * α) / (Real.Gamma α) ^ J) ^ m * ∏ i : Fin m, B D i
  refine ⟨c₁ * (c₂ * c₃), mul_pos (gibbsThetaMarginal_pos W Tot hη)
    (mul_pos (gibbsPiMarginal_pos T _ hπ₀) (gibbsBetaMarginal_pos hJ_pos _ D hα)), fun ℓ ↦ ?_⟩
  let L' := Function.update L i₀ (Function.update (L i₀) j₀ ℓ)
  let k₀ := pathVertexAt T hJ (C i₀) ℓ; let v₀ := x i₀ j₀
  have hW (v k) : gibbsWordTopicCount T hJ x C L' v k =
      W v k + if v = v₀ ∧ k = k₀ then 1 else 0 := by
    simpa [gibbsWordTopicCount_def, W, gibbsWordTopicCountWithout, eq_comm, k₀, v₀] using
      card_filter_prod_updateDepth (fun i j l ↦ x i j = v ∧ pathVertexAt T hJ (C i) l = k)
        L i₀ j₀ ℓ
  have hTot (k) : gibbsTopicTotalCount T hJ C L' k = Tot k + if k = k₀ then 1 else 0 := by
    simpa [gibbsTopicTotalCount_def, Tot, gibbsTopicTotalCountWithout, eq_comm, k₀] using
      card_filter_prod_updateDepth (fun i j l ↦ pathVertexAt T hJ (C i) l = k) L i₀ j₀ ℓ
  have hD (i k) : gibbsDocTopicCount T hJ C L' i k = D i k + if i = i₀ ∧ k = k₀ then 1 else 0 := by
    dsimp only [D]; rw [gibbsDocTopicCount_def, gibbsDocTopicCountWithout]
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte, card_filter_univ_eq_erase_add j₀]
      rw [show (univ.erase j₀).filter (fun j ↦ pathVertexAt T hJ (C i) (L' i j) = k) =
          (univ.erase j₀).filter (fun j ↦ pathVertexAt T hJ (C i) (L i j) = k) from by
        ext j; simp only [mem_filter, mem_erase]
        exact and_congr_right fun hj ↦ by
          simp [L', Function.update_self, Function.update_of_ne hj.1]]
      simp [L', k₀, Function.update_self, eq_comm]
    · simp only [hi, ↓reduceIte, false_and, add_zero]; congr 1; ext j
      simp [L', Function.update_of_ne hi]
  have hprod_k := prod_gamma_div_update k₀ v₀ W (gibbsWordTopicCount T hJ x C L') Tot
    (gibbsTopicTotalCount T hJ C L') hη (fun v ↦ by simp [hW]) (by simp [hTot])
    fun k hk ↦ ⟨fun v ↦ by simp [hW, hk], by simp [hTot, hk]⟩
  have hi₀_num : (∏ k ∈ T.pathVertexFinset (C i₀).1,
        Real.Gamma ((gibbsDocTopicCount T hJ C L' i₀ k : ℝ) + α)) =
      ((D i₀ k₀ : ℝ) + α) * ∏ k ∈ T.pathVertexFinset (C i₀).1, Real.Gamma ((D i₀ k : ℝ) + α) := by
    have h := prod_gamma_update_one (T.pathVertexFinset (C i₀).1) ((T.mem_pathVertexFinset_iff).mpr
      (T.pathVertex_mem (C i₀).1 (Fin.cast (hJ.eq (C i₀)).symm ℓ))) (D i₀) hα
    simp_rw [show ∀ k, gibbsDocTopicCount T hJ C L' i₀ k = D i₀ k + if k = k₀ then 1 else 0 from
      fun k ↦ by simpa using hD i₀ k]; exact h
  have hprod_i : (∏ i : Fin m, B (gibbsDocTopicCount T hJ C L') i) =
      (∏ i : Fin m, B D i) * ((D i₀ k₀ : ℝ) + α) := by
    rw [← mul_prod_erase univ _ (mem_univ i₀), ← mul_prod_erase univ (B D) (mem_univ i₀),
      show ∏ i ∈ univ.erase i₀, B (gibbsDocTopicCount T hJ C L') i = ∏ i ∈ univ.erase i₀, B D i
        from prod_congr rfl fun i hi ↦ congrArg (· / _) <| prod_congr rfl fun k _ ↦ by
          simp [hD i k, ne_of_mem_erase hi]]
    dsimp only [B]; rw [hi₀_num]; ring
  change gibbsJointMarginalRepaired T hJ x C L' π₀ α η = _
  rw [gibbsJointMarginalRepaired_def, gibbsCorpusMarginal_def, gibbsLatentMarginalRepaired_def]
  simp_rw [show ∀ i : Fin m, ∑ k ∈ T.pathVertexFinset (C i).1,
    (gibbsDocTopicCount T hJ C L' i k : ℝ) = n from
      fun i ↦ by exact_mod_cast sum_gibbsDocTopicCount_path T hJ C L' i]
  change _ * (_ * (_ * ∏ i : Fin m, B (gibbsDocTopicCount T hJ C L') i)) = _
  rw [hprod_k, hprod_i]; simp only [c₁, c₂, c₃, gibbsDepthUpdateWeight, W, Tot, D, k₀, v₀, B]
  ring
theorem gibbsConditionalL_eq {m n K V J : ℕ} [NeZero V] (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (i₀ : Fin m) (j₀ : Fin n) {π₀ α η : ℝ} (hπ₀ : 0 < π₀)
    (hα : 0 < α) (hη : 0 < η) (ℓ : Fin J) : gibbsJointMarginalRepaired T hJ x C
        (Function.update L i₀ (Function.update (L i₀) j₀ ℓ)) π₀ α η /
      (∑ ℓ' : Fin J, gibbsJointMarginalRepaired T hJ x C
        (Function.update L i₀ (Function.update (L i₀) j₀ ℓ')) π₀ α η) =
      gibbsDepthUpdateWeight T hJ x C L i₀ j₀ η α ℓ /
        (∑ ℓ' : Fin J, gibbsDepthUpdateWeight T hJ x C L i₀ j₀ η α ℓ') := by
  obtain ⟨c₀, hc₀, hfac⟩ := gibbsJointMarginalRepaired_updateDepth T hJ x C L i₀ j₀ hπ₀ hα hη
  simp_rw [hfac, ← mul_sum]; exact mul_div_mul_left _ _ hc₀.ne'
/-- Path count `M_c^{-i₀}` excluding document `i₀`. -/
def gibbsPathCountWithout {m K : ℕ} {T : DRT (Fin K)} (C : Fin m → T.Leaf) (i₀ : Fin m)
    (c : T.Leaf) : ℕ := (((univ : Finset (Fin m)).erase i₀).filter fun i ↦ C i = c).card
/-- Word-topic count `N_{vk}^{-i₀}` excluding document `i₀`. -/
noncomputable def gibbsWordTopicCountWithoutDoc {m n K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (i₀ : Fin m) (v : Fin V) (k : Fin K) : ℕ :=
  (((univ : Finset (Fin m)).erase i₀).biUnion fun i ↦
    (univ : Finset (Fin n)).filter fun j ↦ x i j = v ∧ pathVertexAt T hJ (C i) (L i j) = k).card
/-- Topic total count `N_{·k}^{-i₀}` excluding document `i₀`. -/
noncomputable def gibbsTopicTotalCountWithoutDoc {m n K J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (i₀ : Fin m)
    (k : Fin K) : ℕ := (((univ : Finset (Fin m)).erase i₀).biUnion fun i ↦
  (univ : Finset (Fin n)).filter fun j ↦ pathVertexAt T hJ (C i) (L i j) = k).card
/-- RHS weight in Equation (11) (`body.tex:617`) for updating `C_{i₀} := c`. -/
noncomputable def gibbsPathUpdateWeight {m n K V J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (i₀ : Fin m) (π₀ η : ℝ) (c : T.Leaf) : ℝ :=
  ((gibbsPathCountWithout C i₀ c : ℝ) + π₀) * ∏ k : Fin K,
    (Real.Gamma ((gibbsTopicTotalCountWithoutDoc T hJ C L i₀ k : ℝ) + (V : ℝ) * η) /
      Real.Gamma ((gibbsTopicTotalCount T hJ (Function.update C i₀ c) L k : ℝ) + (V : ℝ) * η) *
      ∏ v : Fin V, Real.Gamma
        ((gibbsWordTopicCount T hJ x (Function.update C i₀ c) L v k : ℝ) + η) /
        Real.Gamma ((gibbsWordTopicCountWithoutDoc T hJ x C L i₀ v k : ℝ) + η))
theorem gibbsDocMarginal_updatePath_invariant {m n K J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (i₀ : Fin m)
    (α : ℝ) (c : T.Leaf) : (∏ i : Fin m, (∏ k ∈ T.pathVertexFinset ((Function.update C i₀ c) i).1,
        Real.Gamma ((gibbsDocTopicCount T hJ (Function.update C i₀ c) L i k : ℝ) + α)) /
        Real.Gamma ((∑ k ∈ T.pathVertexFinset ((Function.update C i₀ c) i).1,
          (gibbsDocTopicCount T hJ (Function.update C i₀ c) L i k : ℝ)) + (J : ℝ) * α)) =
      ∏ i : Fin m, (∏ ℓ : Fin J, Real.Gamma ((gibbsDocDepthCount L i ℓ : ℝ) + α)) /
        Real.Gamma ((n : ℝ) + (J : ℝ) * α) := by
  refine prod_congr rfl fun i _ ↦ ?_
  rw [show (∑ k ∈ T.pathVertexFinset ((Function.update C i₀ c) i).1,
      (gibbsDocTopicCount T hJ (Function.update C i₀ c) L i k : ℝ)) = n from
      by exact_mod_cast sum_gibbsDocTopicCount_path T hJ (Function.update C i₀ c) L i,
    ← image_pathVertexAt_eq_pathVertexFinset T hJ ((Function.update C i₀ c) i),
    prod_image fun _ _ _ _ h ↦ pathVertexAt_injective T hJ _ h]
  simp_rw [gibbsDocTopicCount_pathVertexAt]
theorem gibbsJointMarginalRepaired_updatePath {m n K V J : ℕ} [NeZero V] (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (i₀ : Fin m) {π₀ α η : ℝ} (hπ₀ : 0 < π₀) (hα : 0 < α)
    (hη : 0 < η) : ∃ c₀ > 0, ∀ c : T.Leaf,
      gibbsJointMarginalRepaired T hJ x (Function.update C i₀ c) L π₀ α η =
        c₀ * gibbsPathUpdateWeight T hJ x C L i₀ π₀ η c := by
  classical
  obtain ⟨l₀⟩ := T.leaf_nonempty
  have hJ_pos : 0 < J := (hJ.eq l₀) ▸ T.pathLength_pos l₀.1
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr (NeZero.pos V)
  let W := gibbsWordTopicCountWithoutDoc T hJ x C L i₀
  let Tot := gibbsTopicTotalCountWithoutDoc T hJ C L i₀
  let c₁ : ℝ := (Real.Gamma ((V : ℝ) * η) / (Real.Gamma η) ^ V) ^ K *
    ∏ k : Fin K, (∏ v : Fin V, Real.Gamma ((W v k : ℝ) + η)) / Real.Gamma ((Tot k : ℝ) + V * η)
  let c₂ : ℝ := Real.Gamma ((T.digraph.leafCount : ℝ) * π₀) /
    (Real.Gamma π₀) ^ T.digraph.leafCount *
    (∏ c ∈ T.leafFinset, Real.Gamma ((gibbsPathCountWithout C i₀ c : ℝ) + π₀)) /
    Real.Gamma ((m : ℝ) + (T.digraph.leafCount : ℝ) * π₀)
  let c₃ : ℝ := (Real.Gamma ((J : ℝ) * α) / (Real.Gamma α) ^ J) ^ m * ∏ i : Fin m,
    (∏ ℓ : Fin J, Real.Gamma ((gibbsDocDepthCount L i ℓ : ℝ) + α)) / Real.Gamma ((n : ℝ) + J * α)
  refine ⟨c₁ * (c₂ * c₃), mul_pos (gibbsThetaMarginal_pos W Tot hη)
    (mul_pos (gibbsPiMarginal_pos T _ hπ₀) (gibbsBetaMarginal_pos hJ_pos _ _ hα)), fun c ↦ ?_⟩
  let C' := Function.update C i₀ c
  have hcorp : (∏ k : Fin K, (∏ v : Fin V, Real.Gamma ((W v k : ℝ) + η)) /
        Real.Gamma ((Tot k : ℝ) + V * η)) *
      (∏ k : Fin K, (Real.Gamma ((Tot k : ℝ) + V * η) /
          Real.Gamma ((gibbsTopicTotalCount T hJ C' L k : ℝ) + V * η) *
          ∏ v : Fin V, Real.Gamma ((gibbsWordTopicCount T hJ x C' L v k : ℝ) + η) /
            Real.Gamma ((W v k : ℝ) + η))) =
      ∏ k : Fin K, (∏ v : Fin V, Real.Gamma ((gibbsWordTopicCount T hJ x C' L v k : ℝ) + η)) /
        Real.Gamma ((gibbsTopicTotalCount T hJ C' L k : ℝ) + V * η) := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun k _ ↦ ?_
    have hden := (gamma_nat_add_pos (Tot k) (mul_pos hV_pos hη)).ne'
    have hprod_ne : (∏ v : Fin V, Real.Gamma ((W v k : ℝ) + η)) ≠ 0 :=
      (prod_pos (s := univ) fun v _ ↦ gamma_nat_add_pos (W v k) hη).ne'
    rw [prod_div_distrib]; field_simp
  have hpc (l : T.Leaf) : gibbsPathCount C' l = gibbsPathCountWithout C i₀ l +
      if l = c then 1 else 0 := by
    rw [gibbsPathCount_def, gibbsPathCountWithout, card_filter_univ_eq_erase_add i₀,
      show (univ.erase i₀).filter (fun i ↦ C' i = l) = (univ.erase i₀).filter (fun i ↦ C i = l)
        from by ext i; simp only [mem_filter, mem_erase]
                exact and_congr_right fun hi ↦ by
                  dsimp only [C']; rw [Function.update_of_ne hi.1]]
    simp [C', Function.update_self, eq_comm]
  have hpi_prod : (∏ l ∈ T.leafFinset, Real.Gamma ((gibbsPathCount C' l : ℝ) + π₀)) =
      ((gibbsPathCountWithout C i₀ c : ℝ) + π₀) *
        ∏ l ∈ T.leafFinset, Real.Gamma ((gibbsPathCountWithout C i₀ l : ℝ) + π₀) := by
    convert prod_gamma_update_one T.leafFinset (T.mem_leafFinset c)
      (gibbsPathCountWithout C i₀) hπ₀ using 2; simp [hpc]
  change gibbsJointMarginalRepaired T hJ x C' L π₀ α η = _
  rw [gibbsJointMarginalRepaired_def, gibbsCorpusMarginal_def, gibbsLatentMarginalRepaired_def,
    gibbsDocMarginal_updatePath_invariant T hJ C L i₀ α c, gibbsPathUpdateWeight, ← hcorp,
    hpi_prod]
  simp only [c₁, c₂, c₃, W, Tot, C']; ring
theorem gibbsConditionalC_eq {m n K V J : ℕ} [NeZero V] (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) (i₀ : Fin m) {π₀ α η : ℝ} (hπ₀ : 0 < π₀) (hα : 0 < α)
    (hη : 0 < η) (c : T.Leaf) :
    gibbsJointMarginalRepaired T hJ x (Function.update C i₀ c) L π₀ α η / (∑ c' ∈ T.leafFinset,
        gibbsJointMarginalRepaired T hJ x (Function.update C i₀ c') L π₀ α η) =
      gibbsPathUpdateWeight T hJ x C L i₀ π₀ η c /
        (∑ c' ∈ T.leafFinset, gibbsPathUpdateWeight T hJ x C L i₀ π₀ η c') := by
  obtain ⟨c₀, hc₀, hfac⟩ := gibbsJointMarginalRepaired_updatePath T hJ x C L i₀ hπ₀ hα hη
  simp_rw [hfac, ← mul_sum]; exact mul_div_mul_left _ _ hc₀.ne'
/-- Posterior mean estimator `π̂_c = (M_c + π₀) / (m + I π₀)` (`body.tex:628`). -/
noncomputable def gibbsPiHat {m K : ℕ} (T : DRT (Fin K)) (C : Fin m → T.Leaf) (π₀ : ℝ)
    (c : T.Leaf) : ℝ :=
  ((gibbsPathCount C c : ℝ) + π₀) / ((m : ℝ) + (T.digraph.leafCount : ℝ) * π₀)
/-- Posterior mean `β̂_{ik} = (Ñ_{ik} + α) / (∑_{k' ∈ φ^{C_i}} Ñ_{ik'} + Jα)` (`body.tex:629`). -/
noncomputable def gibbsBetaHat {m n K J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (α : ℝ) (i : Fin m) (k : Fin K) : ℝ :=
  ((gibbsDocTopicCount T hJ C L i k : ℝ) + α) /
    ((∑ k' ∈ T.pathVertexFinset (C i).1, (gibbsDocTopicCount T hJ C L i k' : ℝ)) + (J : ℝ) * α)
/-- Posterior mean estimator `θ̂_{kv} = (N_{vk} + η) / (N_{·k} + Vη)` (`body.tex:630`). -/
noncomputable def gibbsThetaHat {m n K V J : ℕ} (T : DRT (Fin K)) (hJ : T.HasUniformDepth J)
    (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J) (η : ℝ)
    (k : Fin K) (v : Fin V) : ℝ :=
  ((gibbsWordTopicCount T hJ x C L v k : ℝ) + η) /
    ((gibbsTopicTotalCount T hJ C L k : ℝ) + (V : ℝ) * η)
theorem gibbsPiHat_eq_posteriorMean {m K : ℕ} (T : DRT (Fin K)) [Fintype T.Leaf]
    (C : Fin m → T.Leaf) {π₀ : ℝ} (hπ₀ : 0 < π₀) (c : T.Leaf) :
    (∫ π, π c * (∏ i : Fin m, π (C i)) ∂(dirichletMeasure fun _ : T.Leaf ↦ π₀)) /
      (∫ π, (∏ i : Fin m, π (C i)) ∂(dirichletMeasure fun _ : T.Leaf ↦ π₀)) =
      gibbsPiHat T C π₀ c := by
  have : Nonempty T.Leaf := T.leaf_nonempty
  simp_rw [prod_pi_eq_prod_gibbsPathCount C]
  rw [integral_eval_mul_prod_pow_symmDirichlet_div hπ₀ (gibbsPathCount C) c, card_leaf_eq_leafCount]
  have hfin : T.leafFinset = univ := by ext c'; simp
  rw [show (∑ c' : T.Leaf, (gibbsPathCount C c' : ℝ)) = m from
    by exact_mod_cast (hfin ▸ sum_gibbsPathCount C)]; rfl
theorem gibbsBetaHat_eq_posteriorMean {m n K J : ℕ} (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (C : Fin m → T.Leaf) (L : Fin m → Fin n → Fin J)
    {α : ℝ} (hα : 0 < α) (i : Fin m) (ℓ : Fin J) :
    (∫ β : Fin m → EuclideanSpace ℝ (Fin J), β i ℓ * (∏ i' : Fin m, ∏ j : Fin n, β i' (L i' j))
        ∂(Measure.pi fun _ : Fin m ↦ dirichletMeasure fun _ : Fin J ↦ α)) /
      (∫ β : Fin m → EuclideanSpace ℝ (Fin J), (∏ i' : Fin m, ∏ j : Fin n, β i' (L i' j))
        ∂(Measure.pi fun _ : Fin m ↦ dirichletMeasure fun _ : Fin J ↦ α)) =
      gibbsBetaHat T hJ C L α i (pathVertexAt T hJ (C i) ℓ) := by
  obtain ⟨l₀⟩ := T.leaf_nonempty
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp ((hJ.eq l₀) ▸ T.pathLength_pos l₀.1)
  simp_rw [show ∀ β : Fin m → EuclideanSpace ℝ (Fin J),
      (∏ i' : Fin m, ∏ j : Fin n, β i' (L i' j)) =
        ∏ i' : Fin m, ∏ ℓ' : Fin J, β i' ℓ' ^ gibbsDocDepthCount L i' ℓ' from
      fun β ↦ prod_congr rfl fun i' _ ↦ prod_beta_eq_prod_gibbsDocDepthCount L i' (β i'),
    integral_eval_mul_prod_pi_div hα (gibbsDocDepthCount L) i ℓ, Fintype.card_fin]
  have hsum_d : ∑ ℓ' : Fin J, (gibbsDocDepthCount L i ℓ' : ℝ) = n := by
    exact_mod_cast (by simpa [gibbsDocDepthCount_def] using (card_eq_sum_card_fiberwise
      (f := L i) (s := univ) (t := (univ : Finset (Fin J))) fun _ _ ↦ mem_univ _).symm)
  rw [gibbsBetaHat, show (∑ k' ∈ T.pathVertexFinset (C i).1,
        (gibbsDocTopicCount T hJ C L i k' : ℝ)) = n from
      by exact_mod_cast sum_gibbsDocTopicCount_path T hJ C L i,
    hsum_d, gibbsDocTopicCount_pathVertexAt]
theorem gibbsThetaHat_eq_posteriorMean {m n K V J : ℕ} [NeZero V] (T : DRT (Fin K))
    (hJ : T.HasUniformDepth J) (x : Fin m → Fin n → Fin V) (C : Fin m → T.Leaf)
    (L : Fin m → Fin n → Fin J) {η : ℝ} (hη : 0 < η) (k : Fin K) (v : Fin V) :
    (∫ θ, θ k v * gibbsCorpusLikelihood T hJ x C L θ
        ∂(Measure.pi fun _ : Fin K ↦ dirichletMeasure fun _ : Fin V ↦ η)) /
      (∫ θ, gibbsCorpusLikelihood T hJ x C L θ
        ∂(Measure.pi fun _ : Fin K ↦ dirichletMeasure fun _ : Fin V ↦ η)) =
      gibbsThetaHat T hJ x C L η k v := by
  simp_rw [gibbsCorpusLikelihood_eq_prod_counts,
    integral_eval_mul_prod_pi_div hη (fun k' v' ↦ gibbsWordTopicCount T hJ x C L v' k') k v,
    Fintype.card_fin]
  rw [show (∑ v' : Fin V, (gibbsWordTopicCount T hJ x C L v' k : ℝ)) =
      gibbsTopicTotalCount T hJ C L k from
    by exact_mod_cast sum_gibbsWordTopicCount_eq_gibbsTopicTotalCount T hJ x C L k]; rfl
end CollapsedGibbs
end Papers.arxiv_2408_14327
