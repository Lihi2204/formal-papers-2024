module

/- Source paper attribution (adapted work):
   Adapted from: N. M. Markovich and M. Vaičiulis, "Investigation of triangle counts in graphs
   evolved by uniform clustering attachment", arXiv:2401.11548 (arXiv:2401.11548v1),
   https://arxiv.org/abs/2401.11548. Copyright (c) 2024 N. M. Markovich and M. Vaičiulis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   disclaimer of warranties). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2401_11548.BirthCorrelation
public import Papers.arxiv_2401_11548.TrajectoryMeasure

/-!
# Uniform Pair Sampling and Trajectory Invariants for Uniform Clustering Attachment

Formalization of the 1-indexed trajectory observables, Proposition 1, and almost-sure
step/cumulative invariants of uniform clustering attachment from
Sections 2–4.1 of `arXiv:2401.11548v1`:
1. 1-indexed trajectory observables `caGraphAt`, `caActiveVerticesAt`, `caActiveCompleteEdgesAt`,
   `caActiveEdgesAt`, `caTotalTrianglesAt`, and triangle-birth events `caBirthEvent` (`B_n`).
2. Proposition 1: `caPairPMF` is uniform on `Ẽ_n`
   and assigns probability `#(Ẽ_n ∩ E_n) / #Ẽ_n` to `Ẽ_n ∩ E_n`.
3. Almost-sure trajectory invariants `ValidCATraj`, `ae_mem_validCATraj`,
   `validCATraj_cumulative_counts`, and one-step birth probability `caStepPMF_birthSet_real`.

## Main declarations

- `Papers.arxiv_2401_11548.caGraphAt`, `Papers.arxiv_2401_11548.caActiveVerticesAt`,
  `Papers.arxiv_2401_11548.caActiveEdgesAt`, `Papers.arxiv_2401_11548.caTotalTrianglesAt`,
  `Papers.arxiv_2401_11548.caBirthEvent`
- `Papers.arxiv_2401_11548.caPairPMF`, `Papers.arxiv_2401_11548.caPairPMF_apply_mem_active`,
  `Papers.arxiv_2401_11548.caPairPMF_apply_notMem_active`,
  `Papers.arxiv_2401_11548.caPairPMF_sum_active_eq_one`,
  `Papers.arxiv_2401_11548.caPairPMF_sum_active_edges_eq`
- `Papers.arxiv_2401_11548.ValidCATraj`, `Papers.arxiv_2401_11548.ae_mem_validCATraj`,
  `Papers.arxiv_2401_11548.validCATraj_cumulative_counts`,
  `Papers.arxiv_2401_11548.caStepPMF_birthSet_real`

## Source correspondence (`CA-08.tex`, `arXiv:2401.11548v1`)

- Section 4 (Proposition 1): `caPairPMF`,
  `caPairPMF_apply_mem_active`, `caPairPMF_apply_notMem_active`, `caPairPMF_sum_active_eq_one`.
- Section 5.1: `caPairPMF_sum_active_edges_eq`, `caStepPMF_birthSet_real`.
-/

public section

namespace Papers.arxiv_2401_11548

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal ProbabilityTheory

private lemma two_mul_pred_div_two (v : ℕ) : 2 * (v * (v - 1) / 2) = v * (v - 1) := by
  rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring, Nat.mul_div_right _ (by omega)]
  · rw [show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring, Nat.mul_div_right _ (by omega)]

section TrajectoryObservables

/-- `1`-indexed graph `G_n = (ω (n - 1)).1` along a CA trajectory `ω`. -/
@[expose] def caGraphAt {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (ω : Π k : ℕ, CAGraphState V₀ k) (n : ℕ) : SimpleGraph (V₀ ⊕ ℕ) :=
  (ω (n - 1)).1

/-- `1`-indexed active vertex set `Ṽ_n` along a CA trajectory `ω`. -/
@[expose]
noncomputable def caActiveVerticesAt (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (ω : Π k : ℕ, CAGraphState V₀ k) : Finset (V₀ ⊕ ℕ) := by
  classical
  exact caActiveVertices V₀ uniformAttachmentFun n (ω (n - 1)).1

/-- `1`-indexed complete active pair set `Ẽ_n` along a CA trajectory `ω`. -/
@[expose]
noncomputable def caActiveCompleteEdgesAt (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (ω : Π k : ℕ, CAGraphState V₀ k) : Finset (Sym2 (V₀ ⊕ ℕ)) :=
  completeEdgeFinset (caActiveVerticesAt V₀ n ω)

/-- `1`-indexed active edge set `Ẽ_n ∩ E_n` along a CA trajectory `ω`. -/
@[expose]
noncomputable def caActiveEdgesAt (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (ω : Π k : ℕ, CAGraphState V₀ k) : Finset (Sym2 (V₀ ⊕ ℕ)) := by
  classical
  exact caActiveCompleteEdgesAt V₀ n ω ∩ supportedEdgeFinset (caVertexFinset V₀ n) (ω (n - 1)).1

/-- `1`-indexed total triangle count `Δ_n` along a CA trajectory `ω`. -/
@[expose]
noncomputable def caTotalTrianglesAt (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (ω : Π k : ℕ, CAGraphState V₀ k) : ℕ := by
  classical
  exact caTriangleCount V₀ n (ω (n - 1)).1

/-- One-step birth predicate `caStepBirthRel n g g'` asserting that `g'` is obtained from `g` by
connecting `Sum.inr (n - 1)` to an adjacent pair in `Ẽ_n ∩ E_n`. -/
@[expose] def caStepBirthRel {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (g : CAGraphState V₀ (n - 1)) (g' : CAGraphState V₀ n) : Prop := by
  classical
  exact ∃ u v : V₀ ⊕ ℕ,
    s(u, v) ∈ caActiveCompleteEdges V₀ uniformAttachmentFun n g.1 ∩
      supportedEdgeFinset (caVertexFinset V₀ n) g.1 ∧
    g'.1 = caAppendStep n g.1 {u, v}

/-- `1`-indexed triangle-birth event `B_n` (`{W_n ∈ Ẽ_n ∩ E_n}`) along CA trajectories. -/
@[expose] def caBirthEvent (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ) :
    Set (Π k : ℕ, CAGraphState V₀ k) :=
  {ω | caStepBirthRel n (ω (n - 1)) (ω n)}

/-- Membership characterization for `caBirthEvent`. -/
@[simp] lemma mem_caBirthEvent_iff {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (n : ℕ)
    (ω : Π k : ℕ, CAGraphState V₀ k) :
    ω ∈ caBirthEvent V₀ n ↔ caStepBirthRel n (ω (n - 1)) (ω n) :=
  Iff.rfl

/-- Every triangle-birth event `caBirthEvent V₀ n` is measurable. -/
theorem measurableSet_caBirthEvent (V₀ : Type*) [Fintype V₀] [DecidableEq V₀] (n : ℕ) :
    MeasurableSet (caBirthEvent V₀ n) := by
  convert MeasurableSet.preimage (measurableSet_singleton True)
    ((measurable_of_countable (fun p : CAGraphState V₀ (n - 1) × CAGraphState V₀ n ↦
      caStepBirthRel n p.1 p.2)).comp
      ((measurable_pi_apply (X := fun i : ℕ ↦ CAGraphState V₀ i) (n - 1)).prodMk
        (measurable_pi_apply (X := fun i : ℕ ↦ CAGraphState V₀ i) n)))
  ext ω; simp

end TrajectoryObservables

section UniformPairSampling
variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]

private lemma card_activeCompleteEdges_eq_and_pos (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ))
    [DecidableRel G.Adj] (hact : 2 ≤ (caActiveVertices V₀ uniformAttachmentFun n G).card) :
    (caActiveCompleteEdges V₀ uniformAttachmentFun n G).card =
      (caActiveVertices V₀ uniformAttachmentFun n G).card *
        ((caActiveVertices V₀ uniformAttachmentFun n G).card - 1) / 2 ∧
    0 < (caActiveCompleteEdges V₀ uniformAttachmentFun n G).card := by
  set A := caActiveVertices V₀ uniformAttachmentFun n G
  have hE_card : (caActiveCompleteEdges V₀ uniformAttachmentFun n G).card =
      A.card * (A.card - 1) / 2 := by
    rw [caActiveCompleteEdges_def, card_completeEdgeFinset]
  refine ⟨hE_card, ?_⟩
  rw [hE_card]; have := two_mul_pred_div_two A.card
  have hA1 : 1 ≤ A.card - 1 := by omega
  have : 2 ≤ A.card * (A.card - 1) := Nat.mul_le_mul hact hA1; omega

/-- Distribution `PMF (Sym2 (V₀ ⊕ ℕ))` of the successively sampled unordered pair `W_n` under
uniform clustering attachment. -/
noncomputable def caPairPMF (n : ℕ) (G : SimpleGraph (V₀ ⊕ ℕ)) [DecidableRel G.Adj]
    (hact : 2 ≤ (caActiveVertices V₀ uniformAttachmentFun n G).card) :
    PMF (Sym2 (V₀ ⊕ ℕ)) := by
  classical
  have hunif_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ uniformAttachmentFun x := fun x _ ↦ by
    rw [uniformAttachmentFun_def]; split_ifs <;> norm_num
  have hcard : 2 ≤ ((caVertexFinset V₀ n).filter fun i ↦
      0 < caNodeWeight (V₀ := V₀) uniformAttachmentFun 0 n G i).card :=
    hact.trans (card_active_le_card_filter_pos_caNodeWeight hunif_nn le_rfl _ _)
  exact (successiveSamplePMF hunif_nn le_rfl n G (by decide) hcard).map
    fun t : Fin 2 → ↥(caVertexFinset V₀ n) ↦ s((t 0).1, (t 1).1)

/-- Proposition 1: `caPairPMF` is uniform on `Ẽ_n`, assigning
probability `1 / #Ẽ_n` to every pair `e ∈ caActiveCompleteEdges V₀ uniformAttachmentFun n G`. -/
theorem caPairPMF_apply_mem_active {n : ℕ} {G : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel G.Adj]
    (hact : 2 ≤ (caActiveVertices V₀ uniformAttachmentFun n G).card)
    {e : Sym2 (V₀ ⊕ ℕ)} (he : e ∈ caActiveCompleteEdges V₀ uniformAttachmentFun n G) :
    caPairPMF n G hact e =
      ENNReal.ofReal (1 / ((caActiveCompleteEdges V₀ uniformAttachmentFun n G).card : ℝ)) := by
  classical
  obtain ⟨hE_card, hE_pos⟩ := card_activeCompleteEdges_eq_and_pos n G hact
  set A := caActiveVertices V₀ uniformAttachmentFun n G
  set E := caActiveCompleteEdges V₀ uniformAttachmentFun n G
  have hf := isZeroAtZeroPosOnIoc_uniformAttachmentFun
  have hunif_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ uniformAttachmentFun x := fun x _ ↦ by
    rw [uniformAttachmentFun_def]; split_ifs <;> norm_num
  have hA_ge3 : 3 ≤ A.card := by
    have heq := congrArg Finset.card (caActiveVertices_def V₀ uniformAttachmentFun n G)
    rw [Finset.card_map] at heq
    have hact' : 2 ≤ (activeVertexFinset (induceFinset G (caVertexFinset V₀ n))
        uniformAttachmentFun).card := by dsimp only [A] at hact; omega
    have h3 := three_le_card_activeVertexFinset_of_two_le
      (induceFinset G (caVertexFinset V₀ n)) hf hact'
    dsimp only [A]; omega
  set p := successiveSamplePMF hunif_nn le_rfl n G (by decide)
    (hact.trans (card_active_le_card_filter_pos_caNodeWeight hunif_nn le_rfl _ _))
  rw [caPairPMF, PMF.map_apply, tsum_fintype]
  induction e using Sym2.ind with | _ a b =>
    obtain ⟨haA, hbA, hab⟩ := mk_mem_completeEdgeFinset.mp he
    have haV := caActiveVertices_subset_caVertexFinset V₀ uniformAttachmentFun n G haA
    have hbV := caActiveVertices_subset_caVertexFinset V₀ uniformAttachmentFun n G hbA
    let ta : Fin 2 → ↥(caVertexFinset V₀ n) := ![⟨a, haV⟩, ⟨b, hbV⟩]
    let tb : Fin 2 → ↥(caVertexFinset V₀ n) := ![⟨b, hbV⟩, ⟨a, haV⟩]
    have htab : ta ≠ tb := fun h ↦ hab (congrArg Subtype.val (congrFun h 0))
    have hsupp : ∀ t : Fin 2 → ↥(caVertexFinset V₀ n),
        s(a, b) = s((t 0).1, (t 1).1) ↔ t = ta ∨ t = tb := fun t ↦ by
      rw [eq_comm, Sym2.eq_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · left; ext i; fin_cases i <;> simp [ta, h0, h1]
        · right; ext i; fin_cases i <;> simp [tb, h0, h1]
      · rcases h with rfl | rfl <;> simp [ta, tb]
    have hsum : (∑ t : Fin 2 → ↥(caVertexFinset V₀ n),
        if s(a, b) = s((t 0).1, (t 1).1) then p t else 0) = p ta + p tb := by
      have hset : (Finset.univ.filter fun t : Fin 2 → ↥(caVertexFinset V₀ n) ↦
          s(a, b) = s((t 0).1, (t 1).1)) = {ta, tb} := by
        ext t; simp [hsupp]
      rw [← Finset.sum_filter, hset, Finset.sum_pair htab]
    trans (p ta + p tb)
    · convert hsum
    have hwt : ∀ (x y : V₀ ⊕ ℕ) (hxV : x ∈ caVertexFinset V₀ n) (hyV : y ∈ caVertexFinset V₀ n),
        x ≠ y → x ∈ A → y ∈ A →
        p (![⟨x, hxV⟩, ⟨y, hyV⟩]) = ENNReal.ofReal ((1 : ℝ) / (2 * (E.card : ℝ))) :=
      fun x y hxV hyV hxy hxA hyA ↦ by
        dsimp only [p]
        rw [successiveSamplePMF_apply, successiveSampleWeight_def]
        let txy : Fin 2 → ↥(caVertexFinset V₀ n) := ![⟨x, hxV⟩, ⟨y, hyV⟩]
        have hinj : Function.Injective (fun r : Fin 2 ↦ (txy r).1) := by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [txy]
        have hcond : Function.Injective (fun r : Fin 2 ↦ (txy r).1) ∧
            ∀ r : Fin 2, (txy r).1 ∈ caVertexFinset V₀ n :=
          ⟨hinj, fun r ↦ (txy r).2⟩
        split_ifs with h
        · rw [Fin.prod_univ_two]
          have h0_filter : (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by decide
          have h1_filter : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by decide
          simp only [h0_filter, h1_filter, Finset.sum_empty, Finset.sum_singleton, sub_zero,
            div_one, Matrix.cons_val_zero, Matrix.cons_val_one, caNodeWeight_uniform_zero,
            A, hxA, hyA, ↓reduceIte]
          have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
          have hA1_pos : (0 : ℝ) < (A.card : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_ge3
            linarith
          have hE_real : (E.card : ℝ) = (A.card : ℝ) * ((A.card : ℝ) - 1) / 2 := by
            have h2 : (2 : ℝ) * (E.card : ℝ) = ((A.card * (A.card - 1) : ℕ) : ℝ) := by
              exact_mod_cast (by have := two_mul_pred_div_two A.card; omega :
                2 * E.card = A.card * (A.card - 1))
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ A.card), Nat.cast_one] at h2; linarith
          congr 1; rw [hE_real]; dsimp only [A]; field_simp
        · exact absurd hcond h
    rw [hwt a b haV hbV hab haA hbA, hwt b a hbV haV hab.symm hbA haA,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; have : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_pos; field_simp; norm_num

/-- Proposition 1: `caPairPMF` assigns zero probability to any pair outside
`Ẽ_n`. -/
theorem caPairPMF_apply_notMem_active {n : ℕ} {G : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel G.Adj]
    (hact : 2 ≤ (caActiveVertices V₀ uniformAttachmentFun n G).card)
    {e : Sym2 (V₀ ⊕ ℕ)} (he : e ∉ caActiveCompleteEdges V₀ uniformAttachmentFun n G) :
    caPairPMF n G hact e = 0 := by
  classical
  rw [caPairPMF, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  split_ifs with heq
  · rw [successiveSamplePMF_apply, successiveSampleWeight_def]
    by_cases hinj : Function.Injective (fun r : Fin 2 ↦ (t r).1) ∧
        ∀ r : Fin 2, (t r).1 ∈ caVertexFinset V₀ n
    · split_ifs
      · rw [Fin.prod_univ_two]
        have h0_filter : (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by decide
        rw [h0_filter, Finset.sum_empty, sub_zero, div_one]
        have hnot : ¬ ((t 0).1 ∈ caActiveVertices V₀ uniformAttachmentFun n G ∧
            (t 1).1 ∈ caActiveVertices V₀ uniformAttachmentFun n G) := fun ⟨h0, h1⟩ ↦
          he (heq ▸ mk_mem_completeEdgeFinset.mpr ⟨h0, h1, fun h ↦
            by have := hinj.1 (h : (t 0).1 = (t 1).1); exact absurd this (by decide)⟩)
        by_cases h0 : (t 0).1 ∈ caActiveVertices V₀ uniformAttachmentFun n G
        · have h1 : (t 1).1 ∉ caActiveVertices V₀ uniformAttachmentFun n G := fun h1 ↦ hnot ⟨h0, h1⟩
          simp only [caNodeWeight_uniform_zero, h1, ↓reduceIte, zero_div, mul_zero,
            ENNReal.ofReal_zero]
        · simp only [caNodeWeight_uniform_zero, h0, ↓reduceIte, zero_mul, ENNReal.ofReal_zero]
    · simp only [hinj, ↓reduceIte, ENNReal.ofReal_zero]
  · rfl

/-- Proposition 1: `P(W_n ∈ Ẽ_n) = 1`. -/
theorem caPairPMF_sum_active_eq_one {n : ℕ} {G : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel G.Adj]
    (hact : 2 ≤ (caActiveVertices V₀ uniformAttachmentFun n G).card) :
    ∑ e ∈ caActiveCompleteEdges V₀ uniformAttachmentFun n G, caPairPMF n G hact e = 1 := by
  classical
  obtain ⟨_, hE_pos⟩ := card_activeCompleteEdges_eq_and_pos n G hact
  rw [Finset.sum_congr rfl fun e he ↦ caPairPMF_apply_mem_active hact he, Finset.sum_const,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hE_pos)), ENNReal.ofReal_one]

/-- Eq.: `P(W_n ∈ Ẽ_n ∩ E_n) = #(Ẽ_n ∩ E_n) / #Ẽ_n`. -/
theorem caPairPMF_sum_active_edges_eq {n : ℕ} {G : SimpleGraph (V₀ ⊕ ℕ)} [DecidableRel G.Adj]
    (hact : 2 ≤ (caActiveVertices V₀ uniformAttachmentFun n G).card) :
    ∑ e ∈ caActiveCompleteEdges V₀ uniformAttachmentFun n G ∩
        supportedEdgeFinset (caVertexFinset V₀ n) G,
      caPairPMF n G hact e =
      ENNReal.ofReal
        (((caActiveCompleteEdges V₀ uniformAttachmentFun n G ∩
          supportedEdgeFinset (caVertexFinset V₀ n) G).card : ℝ) /
        ((caActiveCompleteEdges V₀ uniformAttachmentFun n G).card : ℝ)) := by
  rw [Finset.sum_congr rfl fun e he ↦
    caPairPMF_apply_mem_active hact (Finset.mem_inter.mp he).1, Finset.sum_const, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]

end UniformPairSampling

section TrajectoryInvariants
variable {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]

private lemma caStepRel_ae (G₁ : SimpleGraph V₀) (f : ℝ → ℝ) (ε : ℝ) (m : ℕ)
    {k : ℕ} (P : CAGraphState V₀ k → Prop)
    (Q : CAGraphState V₀ k → CAGraphState V₀ (k + 1) → Prop)
    (hstep : ∀ g, P g → ∀ g' ∈ (caStepPMF V₀ f ε m k g).support, Q g g')
    (hPk : ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m), P (ω k)) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ f ε m), Q (ω k) (ω (k + 1)) := by
  let μ := caTrajMeasure G₁ f ε m
  let κ := caTransitionKernel V₀ f ε m
  let E : Set ((Π i : Finset.Iic k, CAGraphState V₀ i) × CAGraphState V₀ (k + 1)) :=
    {p | P (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩) ∧ ¬ Q (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩) p.2}
  have hEm : MeasurableSet E := MeasurableSet.of_discrete
  have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := Measure.dirac (caInitState G₁)) (κ := κ) (a := k)
  change (μ.map (Preorder.frestrictLe k)) ⊗ₘ κ k =
    μ.map (fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))) at hcomp
  have hpre : (fun ω : Π i : ℕ, CAGraphState V₀ i ↦ (Preorder.frestrictLe k ω, ω (k + 1))) ⁻¹' E =
      {ω | P (ω k) ∧ ¬ Q (ω k) (ω (k + 1))} := by
    ext ω; simp [E]
  have hzero : (fun hist : Π i : Finset.Iic k, CAGraphState V₀ i ↦
      κ k hist (Prod.mk hist ⁻¹' E)) = 0 := by
    ext hist; dsimp
    by_cases hP : P (hist ⟨k, Finset.mem_Iic.2 le_rfl⟩)
    · have hsub : Prod.mk hist ⁻¹' E =
          {g' | ¬ Q (hist ⟨k, Finset.mem_Iic.2 le_rfl⟩) g'} := by
        ext g'; simp [E, hP]
      rw [hsub, caTransitionKernel_apply,
        PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
      exact fun g' hg' hnot ↦ hnot (hstep _ hP g' hg')
    · have hempty : Prod.mk hist ⁻¹' E = ∅ := by ext g'; simp [E, hP]
      simp [hempty]
  have hbad : μ {ω | P (ω k) ∧ ¬ Q (ω k) (ω (k + 1))} = 0 := by
    rw [← hpre, ← Measure.map_apply
      (Measurable.prodMk (Preorder.measurable_frestrictLe k) (measurable_pi_apply (k + 1))) hEm,
      ← hcomp, Measure.compProd_apply hEm, hzero]
    change ∫⁻ _, (0 : ℝ≥0∞) ∂_ = 0
    exact lintegral_zero
  have hbad_ae : ∀ᵐ ω ∂μ, ¬ (P (ω k) ∧ ¬ Q (ω k) (ω (k + 1))) :=
    ae_iff.mpr (by simpa using hbad)
  filter_upwards [hPk, hbad_ae] with ω hP hnot
  by_contra hQ
  exact hnot ⟨hP, hQ⟩

/-- Feasible uniform CA trajectory starting at `liftInitialGraph G₁` and attaching each new
vertex `Sum.inr k` to a distinct pair of active vertices in `Ẽ_{k+1}`. -/
@[expose] def ValidCATraj (G₁ : SimpleGraph V₀) : Set (Π k : ℕ, CAGraphState V₀ k) :=
  {ω | (ω 0).1 = liftInitialGraph G₁ ∧ ∀ k : ℕ, ∃ u v : V₀ ⊕ ℕ, u ≠ v ∧
    ∃ (inst : DecidableRel (ω k).1.Adj),
      u ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun (k + 1) (ω k).1 inst ∧
      v ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun (k + 1) (ω k).1 inst ∧
    (ω (k + 1)).1 = caAppendStep (k + 1) (ω k).1 {u, v}}

/-- Almost every trajectory under `caTrajMeasure G₁ uniformAttachmentFun 0 2` belongs to
`ValidCATraj G₁` whenever `2 ≤ #(activeVertexFinset G₁ uniformAttachmentFun)`. -/
theorem ae_mem_validCATraj (G₁ : SimpleGraph V₀) [DecidableRel G₁.Adj]
    (hactive : 2 ≤ (activeVertexFinset G₁ uniformAttachmentFun).card) :
    ∀ᵐ ω ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2), ω ∈ ValidCATraj G₁ := by
  have hunif_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ uniformAttachmentFun x := fun x _ ↦ by
    rw [uniformAttachmentFun_def]; split_ifs <;> norm_num
  have hfeas := caTrajMeasure_ae_feasible_of_active (ε := 0) (m := 2) G₁ hunif_nn
    isZeroAtZeroPosOnIoc_uniformAttachmentFun le_rfl (Nat.zero_lt_succ 1) hactive
  have hstep_ae : ∀ k : ℕ, ∀ᵐ ω ∂(caTrajMeasure G₁ uniformAttachmentFun 0 2),
      ∃ u v : V₀ ⊕ ℕ, u ≠ v ∧
        ∃ (inst : DecidableRel (ω k).1.Adj),
          u ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun (k + 1) (ω k).1 inst ∧
          v ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun (k + 1) (ω k).1 inst ∧
        (ω (k + 1)).1 = caAppendStep (k + 1) (ω k).1 {u, v} := fun k ↦ by
    refine caStepRel_ae G₁ uniformAttachmentFun 0 2
      (fun g : CAGraphState V₀ k ↦
        ∃ inst : DecidableRel g.1.Adj,
          2 ≤ (@caActiveVertices V₀ _ _ uniformAttachmentFun (k + 1) g.1 inst).card)
      (fun g g' ↦ ∃ u v : V₀ ⊕ ℕ, u ≠ v ∧
        ∃ (inst : DecidableRel g.1.Adj),
          u ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun (k + 1) g.1 inst ∧
          v ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun (k + 1) g.1 inst ∧
        g'.1 = caAppendStep (k + 1) g.1 {u, v})
      (fun g ⟨inst, hg⟩ g' hg' ↦ ?_) ?_
    · rw [caStepPMF_def] at hg'
      split_ifs at hg' with hok
      · rw [PMF.mem_support_map_iff] at hg'
        rcases hg' with ⟨t, ht_supp, rfl⟩
        have hpos : 0 < successiveSampleWeight V₀ uniformAttachmentFun 0 (k + 1) g.1
            (fun r ↦ (t r).1) := by
          rw [PMF.mem_support_iff, successiveSamplePMF_apply] at ht_supp
          by_contra! hle; exact ht_supp (ENNReal.ofReal_of_nonpos (by convert hle))
        rw [successiveSampleWeight_def] at hpos
        split_ifs at hpos with hinj
        · rw [Fin.prod_univ_two] at hpos
          have h0_filter : (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by decide
          rw [h0_filter, Finset.sum_empty, sub_zero, div_one] at hpos
          have h0A : (t 0).1 ∈ caActiveVertices V₀ uniformAttachmentFun (k + 1) g.1 := by
            by_contra h0
            simp [caNodeWeight_uniform_zero, h0] at hpos
          have h1A : (t 1).1 ∈ caActiveVertices V₀ uniformAttachmentFun (k + 1) g.1 := by
            by_contra h1
            simp [caNodeWeight_uniform_zero, h1] at hpos
          have hne : (t 0).1 ≠ (t 1).1 := fun h ↦ by
            have := hinj.1 (h : (t 0).1 = (t 1).1); exact absurd this (by decide)
          refine ⟨(t 0).1, (t 1).1, hne, inst, h0A, h1A, ?_⟩
          rw [caStepOfSample_coe]; congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]
        · simp at hpos
      · exfalso; apply hok
        refine ⟨hunif_nn, le_rfl, Nat.zero_lt_succ 1, ?_⟩
        convert hg.trans (card_active_le_card_filter_pos_caNodeWeight hunif_nn le_rfl (k + 1) g.1)
          using 2
        ext i; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
        exact iff_of_eq
          (congrArg (fun d ↦ 0 < @caNodeWeight _ _ _ uniformAttachmentFun 0 (k + 1) g.1 d i)
            (Subsingleton.elim _ _))
    · filter_upwards [hfeas] with ω hω
      obtain ⟨inst, hact_k, _⟩ := hω.2.1 k
      exact ⟨inst, hact_k⟩
  rw [← ae_all_iff] at hstep_ae
  filter_upwards [hfeas, hstep_ae] with ω hω hstep
  exact ⟨congrArg Subtype.val hω.1, hstep⟩

/-- One-step updates of `#Ṽ_n`, `#(Ẽ_n ∩ E_n)`, and `Δ_n` along `ValidCATraj G₁`. -/
theorem validCATraj_step_counts {G₁ : SimpleGraph V₀}
    {ω : Π k : ℕ, CAGraphState V₀ k} (hω : ω ∈ ValidCATraj G₁) (k : ℕ) :
    (caActiveVerticesAt V₀ (k + 2) ω).card =
      (caActiveVerticesAt V₀ (k + 1) ω).card +
        (caBirthEvent V₀ (k + 1)).indicator (fun _ ↦ (1 : ℕ)) ω ∧
    (caActiveEdgesAt V₀ (k + 2) ω).card =
      (caActiveEdgesAt V₀ (k + 1) ω).card +
        (caBirthEvent V₀ (k + 1)).indicator (fun _ ↦ (2 : ℕ)) ω ∧
    caTotalTrianglesAt V₀ (k + 2) ω =
      caTotalTrianglesAt V₀ (k + 1) ω +
        (caBirthEvent V₀ (k + 1)).indicator (fun _ ↦ (1 : ℕ)) ω := by
  classical
  have hf := isZeroAtZeroPosOnIoc_uniformAttachmentFun
  obtain ⟨u, v, huv, inst, hu, hv, heq⟩ := hω.2 k
  have hmemV : ∀ (n : ℕ) (A : SimpleGraph (V₀ ⊕ ℕ)) (iA iB : DecidableRel A.Adj) (x : V₀ ⊕ ℕ),
      x ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun n A iA →
      x ∈ @caActiveVertices V₀ _ _ uniformAttachmentFun n A iB := by
    intro n A iA iB x hx; convert hx
  have hnotMem : Sum.inr k ∉ @caActiveVertices V₀ _ _ uniformAttachmentFun (k + 1) (ω k).1 inst :=
    fun hm ↦ inr_pred_notMem_caVertexFinset V₀ (k + 1)
      (caActiveVertices_subset_caVertexFinset V₀ _ (k + 1) _ hm)
  have hcongrV : ∀ (n : ℕ) (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
      (iB : DecidableRel B.Adj),
      (@caActiveVertices V₀ _ _ uniformAttachmentFun n A iA).card =
      (@caActiveVertices V₀ _ _ uniformAttachmentFun n B iB).card := by
    intro n A B h iA iB; subst h
    exact congrArg (fun d ↦ (@caActiveVertices V₀ _ _ uniformAttachmentFun n A d).card)
      (Subsingleton.elim iA iB)
  have hcongrE : ∀ (n : ℕ) (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
      (iB : DecidableRel B.Adj),
      (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun n A iA ∩
        @supportedEdgeFinset _ _ (caVertexFinset V₀ n) A iA).card =
      (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun n B iB ∩
        @supportedEdgeFinset _ _ (caVertexFinset V₀ n) B iB).card := by
    intro n A B h iA iB; subst h
    exact congrArg (fun d ↦ (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun n A d ∩
      @supportedEdgeFinset _ _ (caVertexFinset V₀ n) A d).card) (Subsingleton.elim iA iB)
  have hcongrT : ∀ (n : ℕ) (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
      (iB : DecidableRel B.Adj),
      @caTriangleCount V₀ _ _ n A iA = @caTriangleCount V₀ _ _ n B iB := by
    intro n A B h iA iB; subst h
    exact congrArg (fun d ↦ @caTriangleCount V₀ _ _ n A d) (Subsingleton.elim iA iB)
  have hEAt : ∀ (m : ℕ) (η : Π j : ℕ, CAGraphState V₀ j),
      caActiveCompleteEdgesAt V₀ m η =
      caActiveCompleteEdges V₀ uniformAttachmentFun m (η (m - 1)).1 := fun _ _ ↦ rfl
  by_cases hadj : (ω k).1.Adj u v
  · have hB : ω ∈ caBirthEvent V₀ (k + 1) := by
      refine ⟨u, v, Finset.mem_inter.mpr
        ⟨mk_mem_completeEdgeFinset.mpr ⟨hmemV _ _ inst _ u hu, hmemV _ _ inst _ v hv, huv⟩,
        mk_mem_supportedEdgeFinset.mpr
          ⟨caActiveVertices_subset_caVertexFinset V₀ _ _ _ hu,
           caActiveVertices_subset_caVertexFinset V₀ _ _ _ hv, hadj⟩⟩, heq⟩
    simp only [Set.indicator_of_mem hB, caActiveVerticesAt, caActiveEdgesAt, hEAt,
      caTotalTrianglesAt, Nat.succ_sub_one]
    have hV := caActiveVertices_caAppendStep_pair_of_adj hf (Nat.succ_pos k) (ω k).2 huv hu hv hadj
    have hE := card_inter_caActiveCompleteEdges_caAppendStep_pair_of_adj hf (Nat.succ_pos k)
      (ω k).2 huv hu hv hadj
    have hT := caTriangleCount_caAppendStep_pair_of_adj (Nat.succ_pos k) (ω k).2 huv
      (caActiveVertices_subset_caVertexFinset V₀ _ _ _ hu)
      (caActiveVertices_subset_caVertexFinset V₀ _ _ _ hv) hadj
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hV
    simp only [Nat.succ_eq_add_one] at hE hT
    refine ⟨?_, ?_, ?_⟩
    · rw [hcongrV (k + 2) _ _ heq _ inferInstance, hV, Finset.card_insert_of_notMem hnotMem,
        hcongrV (k + 1) _ _ rfl inst _]
    · rw [hcongrE (k + 2) _ _ heq _ inferInstance, hE, hcongrE (k + 1) _ _ rfl inst _]
    · rw [hcongrT (k + 2) _ _ heq _ inferInstance, hT, hcongrT (k + 1) _ _ rfl inst _]
  · have hnB : ω ∉ caBirthEvent V₀ (k + 1) := by
      rintro ⟨a, b, habE, habEq⟩
      have hadj_ab : (ω k).1.Adj a b :=
        (mk_mem_supportedEdgeFinset.mp (Finset.mem_inter.mp habE).2).2.2
      have hne_ab : a ≠ b := hadj_ab.ne
      have hw : Sum.inr k ∉ caVertexFinset V₀ (k + 1) := inr_pred_notMem_caVertexFinset V₀ (k + 1)
      have haV : a ∈ caVertexFinset V₀ (k + 1) :=
        (mk_mem_supportedEdgeFinset.mp (Finset.mem_inter.mp habE).2).1
      have hbV : b ∈ caVertexFinset V₀ (k + 1) :=
        (mk_mem_supportedEdgeFinset.mp (Finset.mem_inter.mp habE).2).2.1
      have ha_adj := congrArg (fun G : SimpleGraph (V₀ ⊕ ℕ) ↦ G.Adj (Sum.inr k) a)
        (habEq.symm.trans heq)
      simp only [caAppendStep_adj, Nat.add_sub_cancel, Finset.mem_insert, Finset.mem_singleton,
        true_and] at ha_adj
      have ha_in : a = u ∨ a = v := by
        have h1 := ha_adj.mp (Or.inr (Or.inl ⟨Or.inl trivial, fun h ↦ hw (h ▸ haV)⟩))
        rcases h1 with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd ((ω k).2 h).1 hw
        · exact h
        · exact absurd h (fun h ↦ hw (h ▸ haV))
      have hb_adj := congrArg (fun G : SimpleGraph (V₀ ⊕ ℕ) ↦ G.Adj (Sum.inr k) b)
        (habEq.symm.trans heq)
      simp only [caAppendStep_adj, Nat.add_sub_cancel, Finset.mem_insert, Finset.mem_singleton,
        true_and] at hb_adj
      have hb_in : b = u ∨ b = v := by
        have h1 := hb_adj.mp (Or.inr (Or.inl ⟨Or.inr trivial, fun h ↦ hw (h ▸ hbV)⟩))
        rcases h1 with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd ((ω k).2 h).1 hw
        · exact h
        · exact absurd h (fun h ↦ hw (h ▸ hbV))
      rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
      · exact hne_ab rfl
      · exact hadj hadj_ab
      · exact hadj hadj_ab.symm
      · exact hne_ab rfl
    simp only [Set.indicator_of_notMem hnB, add_zero, caActiveVerticesAt, caActiveEdgesAt, hEAt,
      caTotalTrianglesAt, Nat.succ_sub_one]
    have hV := caActiveVertices_caAppendStep_pair_of_not_adj hf (Nat.succ_pos k) (ω k).2 huv
      hu hv hadj
    have hE := inter_caActiveCompleteEdges_caAppendStep_pair_of_not_adj hf (Nat.succ_pos k)
      (ω k).2 huv hu hv hadj
    have hT := caTriangleCount_caAppendStep_pair_of_not_adj (Nat.succ_pos k) (ω k).2 huv
      (caActiveVertices_subset_caVertexFinset V₀ _ _ _ hu)
      (caActiveVertices_subset_caVertexFinset V₀ _ _ _ hv) hadj
    simp only [Nat.succ_eq_add_one] at hV hE hT
    refine ⟨?_, ?_, ?_⟩
    · rw [hcongrV (k + 2) _ _ heq _ inferInstance, hV, hcongrV (k + 1) _ _ rfl inst _]
    · rw [hcongrE (k + 2) _ _ heq _ inferInstance, congrArg Finset.card hE,
        hcongrE (k + 1) _ _ rfl inst _]
    · rw [hcongrT (k + 2) _ _ heq _ inferInstance, hT, hcongrT (k + 1) _ _ rfl inst _]

/-- Cumulative counts of `#Ṽ_{n+1}`, `#(Ẽ_{n+1} ∩ E_{n+1})`, and `Δ_{n+1}` along `ValidCATraj G₁`.
-/
theorem validCATraj_cumulative_counts {G₁ : SimpleGraph V₀} [DecidableRel G₁.Adj]
    {ω : Π k : ℕ, CAGraphState V₀ k} (hω : ω ∈ ValidCATraj G₁) (n : ℕ) :
    (caActiveVerticesAt V₀ (n + 1) ω).card =
      (activeVertexFinset G₁ uniformAttachmentFun).card +
        ∑ j ∈ Finset.Icc 1 n, (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω ∧
    (caActiveEdgesAt V₀ (n + 1) ω).card =
      (completeEdgeFinset (activeVertexFinset G₁ uniformAttachmentFun) ∩ G₁.edgeFinset).card +
        2 * ∑ j ∈ Finset.Icc 1 n, (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω ∧
    caTotalTrianglesAt V₀ (n + 1) ω =
      (G₁.cliqueFinset 3).card +
        ∑ j ∈ Finset.Icc 1 n, (caBirthEvent V₀ j).indicator (fun _ ↦ (1 : ℕ)) ω := by
  classical
  induction n with
  | zero =>
    simp only [zero_add, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty,
      mul_zero, add_zero]
    have h0 : (ω 0).1 = liftInitialGraph G₁ := hω.1
    have hcongrV : ∀ (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
        (iB : DecidableRel B.Adj),
        (@caActiveVertices V₀ _ _ uniformAttachmentFun 1 A iA).card =
        (@caActiveVertices V₀ _ _ uniformAttachmentFun 1 B iB).card := by
      intro A B h iA iB; subst h
      exact congrArg (fun d ↦ (@caActiveVertices V₀ _ _ uniformAttachmentFun 1 A d).card)
        (Subsingleton.elim iA iB)
    have hcongrE : ∀ (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
        (iB : DecidableRel B.Adj),
        (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun 1 A iA ∩
          @supportedEdgeFinset _ _ (caVertexFinset V₀ 1) A iA).card =
        (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun 1 B iB ∩
          @supportedEdgeFinset _ _ (caVertexFinset V₀ 1) B iB).card := by
      intro A B h iA iB; subst h
      exact congrArg (fun d ↦ (@caActiveCompleteEdges V₀ _ _ uniformAttachmentFun 1 A d ∩
        @supportedEdgeFinset _ _ (caVertexFinset V₀ 1) A d).card) (Subsingleton.elim iA iB)
    have hcongrT : ∀ (A B : SimpleGraph (V₀ ⊕ ℕ)) (h : A = B) (iA : DecidableRel A.Adj)
        (iB : DecidableRel B.Adj),
        @caTriangleCount V₀ _ _ 1 A iA = @caTriangleCount V₀ _ _ 1 B iB := by
      intro A B h iA iB; subst h
      exact congrArg (fun d ↦ @caTriangleCount V₀ _ _ 1 A d) (Subsingleton.elim iA iB)
    have hEAt : caActiveCompleteEdgesAt V₀ 1 ω =
        caActiveCompleteEdges V₀ uniformAttachmentFun 1 (ω 0).1 := rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [caActiveVerticesAt, Nat.sub_self]
      rw [hcongrV _ _ h0 _ (instDecidableRelLiftInitialGraphAdj G₁),
        card_caActiveVertices_liftInitialGraph]
    · dsimp only [caActiveEdgesAt, Nat.sub_self]
      rw [hEAt, hcongrE _ _ h0 _ (instDecidableRelLiftInitialGraphAdj G₁),
        card_inter_caActiveCompleteEdges_liftInitialGraph]
    · dsimp only [caTotalTrianglesAt, Nat.sub_self]
      rw [hcongrT _ _ h0 _ (instDecidableRelLiftInitialGraphAdj G₁),
        caTriangleCount_liftInitialGraph]
  | succ n ih =>
    obtain ⟨ihV, ihE, ihT⟩ := ih
    obtain ⟨hsV, hsE, hsT⟩ := validCATraj_step_counts hω n
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotMem]
    refine ⟨?_, ?_, ?_⟩
    · rw [hsV, ihV]; ring
    · rw [hsE, ihE]
      by_cases hB : ω ∈ caBirthEvent V₀ (n + 1)
      · simp [hB]; ring
      · simp [hB]
    · rw [hsT, ihT]; ring

/-- One-step birth probability from state `g : CAGraphState V₀ k` equals `caStepProb (#A) (#W) 0`.
-/
theorem caStepPMF_birthSet_real {k : ℕ} (g : CAGraphState V₀ k)
    (hact : 2 ≤ (by classical exact (caActiveVertices V₀ uniformAttachmentFun (k + 1) g.1).card)) :
    ((caStepPMF V₀ uniformAttachmentFun 0 2 k g).toMeasure).real
      {g' : CAGraphState V₀ (k + 1) | caStepBirthRel (k + 1) g g'} =
      caStepProb
        (by classical exact (caActiveVertices V₀ uniformAttachmentFun (k + 1) g.1).card)
        (by classical exact (caActiveCompleteEdges V₀ uniformAttachmentFun (k + 1) g.1 ∩
          supportedEdgeFinset (caVertexFinset V₀ (k + 1)) g.1).card) 0 := by
  classical
  obtain ⟨hE_card, hE_pos⟩ := card_activeCompleteEdges_eq_and_pos (k + 1) g.1 hact
  set A := caActiveVertices V₀ uniformAttachmentFun (k + 1) g.1
  set E := caActiveCompleteEdges V₀ uniformAttachmentFun (k + 1) g.1
  set W := E ∩ supportedEdgeFinset (caVertexFinset V₀ (k + 1)) g.1
  have hunif_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ uniformAttachmentFun x := fun x _ ↦ by
    rw [uniformAttachmentFun_def]; split_ifs <;> norm_num
  have hfeas : (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ uniformAttachmentFun x) ∧
      (0 : ℝ) ≤ (0 : ℝ) ∧ 0 < (2 : ℕ) ∧ 2 ≤ ((caVertexFinset V₀ (k + 1)).filter fun i ↦
        0 < caNodeWeight (V₀ := V₀) uniformAttachmentFun 0 (k + 1) g.1 i).card :=
    ⟨hunif_nn, le_rfl, by decide,
      hact.trans (card_active_le_card_filter_pos_caNodeWeight hunif_nn le_rfl _ _)⟩
  set p := successiveSamplePMF hfeas.1 hfeas.2.1 (k + 1) g.1 hfeas.2.2.1 hfeas.2.2.2
  have hstep : caStepPMF V₀ uniformAttachmentFun 0 2 k g = p.map (caStepOfSample k g) := by
    rw [caStepPMF_def]; split_ifs; congr 2
  rw [measureReal_def, PMF.toMeasure_apply _ _, hstep]
  swap; · exact MeasurableSet.of_discrete
  have htsum : (∑' g' : CAGraphState V₀ (k + 1),
      ({g' : CAGraphState V₀ (k + 1) | caStepBirthRel (k + 1) g g'}).indicator
        (p.map (caStepOfSample k g)) g') =
      ∑ e ∈ W, caPairPMF (k + 1) g.1 hact e := by
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, PMF.map_apply]
    have h1 : ∀ g' : CAGraphState V₀ (k + 1),
        (if caStepBirthRel (k + 1) g g' then
          (∑' t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
            if g' = caStepOfSample k g t then p t else 0)
        else 0) =
        ∑' t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
          if g' = caStepOfSample k g t then
            (if caStepBirthRel (k + 1) g g' then p t else 0)
          else 0 := fun g' ↦ by
      by_cases hrel : caStepBirthRel (k + 1) g g'
      · simp only [hrel, ↓reduceIte]
      · simp only [hrel, ↓reduceIte, ite_self, tsum_zero]
    have h1' : (∑' g' : CAGraphState V₀ (k + 1),
        if caStepBirthRel (k + 1) g g' then
          (∑' t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
            if g' = caStepOfSample k g t then p t else 0)
        else 0) =
        ∑' (g' : CAGraphState V₀ (k + 1)) (t : Fin 2 → ↥(caVertexFinset V₀ (k + 1))),
          if g' = caStepOfSample k g t then
            (if caStepBirthRel (k + 1) g g' then p t else 0)
          else 0 := by
      convert tsum_congr h1
    trans (∑' (t : Fin 2 → ↥(caVertexFinset V₀ (k + 1))) (g' : CAGraphState V₀ (k + 1)),
        if g' = caStepOfSample k g t then
          (if caStepBirthRel (k + 1) g g' then p t else 0)
        else 0)
    · convert h1'.trans tsum_comm
    have h2 : ∀ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
        (∑' g' : CAGraphState V₀ (k + 1),
          if g' = caStepOfSample k g t then
            (if caStepBirthRel (k + 1) g g' then p t else 0)
          else 0) =
        if caStepBirthRel (k + 1) g (caStepOfSample k g t) then p t else 0 := fun t ↦
      tsum_ite_eq (caStepOfSample k g t) fun g' ↦
        if caStepBirthRel (k + 1) g g' then p t else 0
    simp_rw [h2, tsum_fintype]
    have h_inner : ∀ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
        (if caStepBirthRel (k + 1) g (caStepOfSample k g t) then p t else 0) =
        ∑ e ∈ W, if e = s((t 0).1, (t 1).1) then p t else 0 := fun t ↦ by
      rw [Finset.sum_ite_eq' W (s((t 0).1, (t 1).1)) (fun _ ↦ p t)]
      by_cases hmem : s((t 0).1, (t 1).1) ∈ W
      · have hrel : caStepBirthRel (k + 1) g (caStepOfSample k g t) := by
          refine ⟨(t 0).1, (t 1).1, by simpa [W, E] using hmem, ?_⟩
          rw [caStepOfSample_coe]; congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]
        simp only [hrel, hmem, ↓reduceIte]
      · simp only [hmem, ↓reduceIte]
        by_cases hrel : caStepBirthRel (k + 1) g (caStepOfSample k g t)
        · exfalso
          obtain ⟨u, v, huvW, huvEq⟩ := hrel
          have hw : Sum.inr k ∉ caVertexFinset V₀ (k + 1) :=
            inr_pred_notMem_caVertexFinset V₀ (k + 1)
          have ht_in : ∀ r : Fin 2, (t r).1 = u ∨ (t r).1 = v := fun r ↦ by
            have hadj := congrArg (fun G : SimpleGraph (V₀ ⊕ ℕ) ↦ G.Adj (Sum.inr k) (t r).1)
              (huvEq.symm.trans (caStepOfSample_coe k g t))
            have htr_ne : (t r).1 ≠ Sum.inr k := fun h ↦ hw (h ▸ (t r).2)
            have hnot_g : ¬ g.1.Adj (Sum.inr k) (t r).1 := fun h ↦ hw (g.2 h).1
            simp only [caAppendStep_adj, Nat.add_sub_cancel, hnot_g, false_or, htr_ne,
              false_and, or_false, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton] at hadj
            exact (hadj.mpr ⟨⟨r, rfl⟩, htr_ne⟩).1
          have huv_in : ∀ w : V₀ ⊕ ℕ, w ∈ caVertexFinset V₀ (k + 1) → (w = u ∨ w = v) →
              w = (t 0).1 ∨ w = (t 1).1 := fun w hwV hwuv ↦ by
            have hadj := congrArg (fun G : SimpleGraph (V₀ ⊕ ℕ) ↦ G.Adj (Sum.inr k) w)
              (huvEq.symm.trans (caStepOfSample_coe k g t))
            have hw_ne : w ≠ Sum.inr k := fun h ↦ hw (h ▸ hwV)
            have hnot_g : ¬ g.1.Adj (Sum.inr k) w := fun h ↦ hw (g.2 h).1
            simp only [caAppendStep_adj, Nat.add_sub_cancel, hnot_g, false_or, hw_ne,
              false_and, or_false, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two] at hadj
            exact (hadj.mp ⟨hwuv, hw_ne⟩).1.imp Eq.symm Eq.symm
          have huv_ne := (mk_mem_completeEdgeFinset.mp (Finset.mem_inter.mp huvW).1).2.2
          rcases ht_in 0 with h0 | h0 <;> rcases ht_in 1 with h1 | h1
          · rcases huv_in v (mk_mem_supportedEdgeFinset.mp (Finset.mem_inter.mp huvW).2).2.1
                (Or.inr rfl) with hv0 | hv1
            · exact huv_ne (h0.symm.trans hv0.symm)
            · exact huv_ne (h1.symm.trans hv1.symm)
          · exact hmem (by rw [h0, h1]; simpa [W, E] using huvW)
          · exact hmem (by rw [h0, h1, Sym2.eq_swap]; simpa [W, E] using huvW)
          · rcases huv_in u (mk_mem_supportedEdgeFinset.mp (Finset.mem_inter.mp huvW).2).1
                (Or.inl rfl) with hu0 | hu1
            · exact huv_ne (hu0.trans h0)
            · exact huv_ne (hu1.trans h1)
        · simp only [hrel, ↓reduceIte]
    simp_rw [h_inner]
    have h_pair_sum : ∀ e ∈ W, caPairPMF (k + 1) g.1 hact e =
        ∑ t : Fin 2 → ↥(caVertexFinset V₀ (k + 1)),
          if e = s((t 0).1, (t 1).1) then p t else 0 :=
      fun e _ ↦ by
        rw [caPairPMF, PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> rfl
    rw [Finset.sum_congr rfl h_pair_sum, Finset.sum_comm]
  rw [htsum, caPairPMF_sum_active_edges_eq hact,
    ENNReal.toReal_ofReal (by positivity), caStepProb_def]
  simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero]
  dsimp only [W, E, A]; rw [hE_card]; ring

end TrajectoryInvariants

end Papers.arxiv_2401_11548
