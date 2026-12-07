module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Veličković, Christos
   Perivolaropoulos, Federico Barbero, Razvan Pascanu, "Softmax is not Enough (for Sharp Size
   Generalisation)", arXiv:2410.01104 (v3), https://arxiv.org/abs/2410.01104v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01104.Dispersion
public import PaperLib.NumericalAnalysis.FloatingPoint.Binade

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Head Set Retrieval and Dispersion-Induced Reasoning Failures

Formalization of Appendix A and Corollary B.1 of Veličković, Perivolaropoulos, Barbero, and
Pascanu ("Softmax is not Enough (for Sharp Size Generalisation)", `arXiv:2410.01104v3`) in Lean
with standard Lean axioms:

1. **Single-head attention set retrieval**: `SingleHeadSetModel`, `ofANN`, `pooled_const`,
   `pooled_twoPoint_eq`, and `exists_forall_attnWeights_lt_of_finite_vocab`.
2. **Dispersion-induced reasoning failures**: `singleHead_misclassifies_large_of_correct_const`,
   `singleHead_misclassification_of_finite_vocab`,
   `singleHead_rnBinade_absorption_of_finite_vocab`, and the two-layer `Real.tanh`
   `NeuralNetwork.ANN` witness `exists_singleHead_accurate_small_and_misclassifies_large`.

## Main declarations

- `Papers.arxiv_2410_01104.sum_smul_twoPoint_eq`,
  `Papers.arxiv_2410_01104.headMLP_lt_of_norm_sub_lt`.
- `Papers.arxiv_2410_01104.SingleHeadSetModel`,
  `Papers.arxiv_2410_01104.SingleHeadSetModel.logits`,
  `Papers.arxiv_2410_01104.SingleHeadSetModel.attnWeights`,
  `Papers.arxiv_2410_01104.SingleHeadSetModel.pooled`,
  `Papers.arxiv_2410_01104.SingleHeadSetModel.eval`,
  `Papers.arxiv_2410_01104.SingleHeadSetModel.ofANN`,
  `Papers.arxiv_2410_01104.SingleHeadSetModel.pooled_const`,
  `Papers.arxiv_2410_01104.SingleHeadSetModel.pooled_twoPoint_eq`,
  `Papers.arxiv_2410_01104.SingleHeadSetModel.pooled_eq_sum_vocab`,
  `Papers.arxiv_2410_01104.SingleHeadSetModel.exists_forall_attnWeights_lt_of_finite_vocab`.
- `Papers.arxiv_2410_01104.singleHead_misclassifies_large_of_correct_const`,
  `Papers.arxiv_2410_01104.singleHead_misclassification_of_finite_vocab`,
  `Papers.arxiv_2410_01104.singleHead_maxRank_error_of_linearOrder`,
  `Papers.arxiv_2410_01104.singleHead_rnBinade_absorption_of_finite_vocab`,
  `Papers.arxiv_2410_01104.exists_singleHead_rnBinade_absorption_witness`,
  `Papers.arxiv_2410_01104.exists_singleHead_accurate_small_and_misclassifies_large`.

## Source correspondence

- Appendix A (`\label{app:experiment}`, Equations 9–14): `SingleHeadSetModel`, `ofANN`,
  `pooled_const`, `pooled_twoPoint_eq`, `pooled_eq_sum_vocab`,
  `exists_forall_attnWeights_lt_of_finite_vocab`.
- Appendix B, Corollary B.1:
  `singleHead_misclassifies_large_of_correct_const`,
  `singleHead_misclassification_of_finite_vocab`,
  `singleHead_maxRank_error_of_linearOrder`,
  `singleHead_rnBinade_absorption_of_finite_vocab`,
  `exists_singleHead_rnBinade_absorption_witness`,
  `exists_singleHead_accurate_small_and_misclassifies_large`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_01104

/-- Weighted convex combination of a two-point vector family equal to `u_a` at `i₀` and
`u_b` everywhere else. -/
theorem sum_smul_twoPoint_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (i₀ : Fin n) (w : Fin n → ℝ) (hw : ∑ c : Fin n, w c = 1) (u : Fin n → E) (u_a u_b : E)
    (hu0 : u i₀ = u_a) (hurest : ∀ c : Fin n, c ≠ i₀ → u c = u_b) :
    (∑ c : Fin n, w c • u c) = w i₀ • u_a + (1 - w i₀) • u_b := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hu0]
  have hcongr : (∑ c ∈ Finset.univ.erase i₀, w c • u c) =
      ∑ c ∈ Finset.univ.erase i₀, w c • u_b :=
    Finset.sum_congr rfl fun c hc ↦ by rw [hurest c (Finset.ne_of_mem_erase hc)]
  have hwsum : ∑ c ∈ Finset.univ.erase i₀, w c = 1 - w i₀ := by
    have htot := hw
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)] at htot; linarith
  rw [hcongr, ← Finset.sum_smul, hwsum]

/-! ### 1. Single-Head Attention Retrieval Architecture -/

section AppendixA

/-- Single-head dot-product attention set retrieval model over Euclidean item embeddings. -/
structure SingleHeadSetModel (dIn dEmb dOut : ℕ) where
  /-- Continuous item embedding map `ψ_x : ℝ^{dIn} → ℝ^{dEmb}`. -/
  itemEmb : EuclideanSpace ℝ (Fin dIn) → EuclideanSpace ℝ (Fin dEmb)
  /-- Continuity of `itemEmb`. -/
  continuous_itemEmb : Continuous itemEmb
  /-- Projected query vector `Q q ∈ ℝ^{dEmb}`. -/
  queryVec : EuclideanSpace ℝ (Fin dEmb)
  /-- Key projection matrix `K ∈ ℝ^{dEmb × dEmb}`. -/
  keyProj : Matrix (Fin dEmb) (Fin dEmb) ℝ
  /-- Value projection matrix `V ∈ ℝ^{dEmb × dEmb}`. -/
  valProj : Matrix (Fin dEmb) (Fin dEmb) ℝ
  /-- Continuous output head `φ : ℝ^{dEmb} → ℝ^{dOut}`. -/
  headMLP : EuclideanSpace ℝ (Fin dEmb) → EuclideanSpace ℝ (Fin dOut)
  /-- Continuity of `headMLP`. -/
  continuous_headMLP : Continuous headMLP
  /-- Softmax temperature `θ`. -/
  θ : ℝ
  /-- Strict positivity of `θ`. -/
  θ_pos : 0 < θ

namespace SingleHeadSetModel

/-- Attention logits `e_i = ⟪queryVec, keyProj *ᵥ itemEmb (X i)⟫`. -/
noncomputable def logits {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) : ℝ :=
  @inner ℝ _ _ M.queryVec (WithLp.toLp 2 (M.keyProj.mulVec (M.itemEmb (X i)).ofLp))

/-- Definitional expansion of `SingleHeadSetModel.logits`. -/
lemma logits_def {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) : M.logits X = fun i ↦
      @inner ℝ _ _ M.queryVec (WithLp.toLp 2 (M.keyProj.mulVec (M.itemEmb (X i)).ofLp)) := rfl

/-- Pointwise evaluation formula for `SingleHeadSetModel.logits`. -/
@[simp, grind =] lemma logits_apply {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) : M.logits X i =
      @inner ℝ _ _ M.queryVec (WithLp.toLp 2 (M.keyProj.mulVec (M.itemEmb (X i)).ofLp)) := rfl

/-- Temperature-scaled softmax attention weights `α_i = softmax_θ(logits X)_i`. -/
noncomputable def attnWeights {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) : ℝ := softmaxTemp M.θ (M.logits X) i

/-- Definitional expansion of `SingleHeadSetModel.attnWeights`. -/
lemma attnWeights_def {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) :
    M.attnWeights X = softmaxTemp M.θ (M.logits X) := rfl

/-- Pointwise evaluation formula for `SingleHeadSetModel.attnWeights`. -/
@[simp, grind =] lemma attnWeights_apply {dIn dEmb dOut n : ℕ}
    (M : SingleHeadSetModel dIn dEmb dOut) (X : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) :
    M.attnWeights X i = softmaxTemp M.θ (M.logits X) i := rfl

/-- Attention weights of `SingleHeadSetModel` are nonnegative. -/
theorem attnWeights_nonneg {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) : 0 ≤ M.attnWeights X i :=
  softmaxTemp_nonneg M.θ (M.logits X) i

/-- For `0 < n`, every attention weight of `SingleHeadSetModel` is strictly positive. -/
theorem attnWeights_pos {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) :
    0 < M.attnWeights X i := softmaxTemp_pos hn M.θ (M.logits X) i

/-- Every attention weight of `SingleHeadSetModel` is at most `1`. -/
theorem attnWeights_le_one {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) (i : Fin n) : M.attnWeights X i ≤ 1 :=
  softmaxTemp_le_one M.θ (M.logits X) i

/-- For `0 < n`, attention weights of `SingleHeadSetModel` sum to `1`. -/
theorem sum_attnWeights {dIn dEmb dOut n : ℕ}
    (M : SingleHeadSetModel dIn dEmb dOut) (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) : ∑ i : Fin n, M.attnWeights X i = 1 :=
  sum_softmaxTemp hn M.θ (M.logits X)

/-- Attention-pooled representation `z = ∑ i, α_i • (V *ᵥ itemEmb (X i))`. -/
noncomputable def pooled {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dEmb) :=
  ∑ i : Fin n, M.attnWeights X i • WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb (X i)).ofLp)

/-- Definitional expansion of `SingleHeadSetModel.pooled`. -/
lemma pooled_def {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) : M.pooled X =
      ∑ i : Fin n, M.attnWeights X i • WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb (X i)).ofLp) :=
  rfl

/-- Full output `y = headMLP (pooled X)` of a `SingleHeadSetModel`. -/
noncomputable def eval {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  M.headMLP (M.pooled X)

/-- Definitional expansion of `SingleHeadSetModel.eval`. -/
lemma eval_def {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) : M.eval X = M.headMLP (M.pooled X) := rfl

/-- Coordinate evaluation formula for `SingleHeadSetModel.eval`. -/
@[simp, grind =] lemma eval_apply {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) (c : Fin dOut) :
    M.eval X c = M.headMLP (M.pooled X) c := rfl

/-- Construct a `SingleHeadSetModel d d d` from three `NeuralNetwork.ANN` networks. -/
def ofANN {d : ℕ} (itemNet queryNet headNet : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hact : Continuous act) (hitemIn : itemNet.inDim = d) (hitemOut : itemNet.outDim = d)
    (hqueryIn : queryNet.inDim = d) (hqueryOut : queryNet.outDim = d)
    (hheadIn : headNet.inDim = d) (hheadOut : headNet.outDim = d)
    (qRaw : EuclideanSpace ℝ (Fin d)) (queryProj keyProj valProj : Matrix (Fin d) (Fin d) ℝ)
    (θ : ℝ) (hθ : 0 < θ) : SingleHeadSetModel d d d where
  itemEmb := itemNet.realizeEuclidVec act hitemIn hitemOut
  continuous_itemEmb := itemNet.continuous_realizeEuclidVec hact hitemIn hitemOut
  queryVec := WithLp.toLp 2
    (queryProj.mulVec (queryNet.realizeEuclidVec act hqueryIn hqueryOut qRaw).ofLp)
  keyProj := keyProj; valProj := valProj
  headMLP := headNet.realizeEuclidVec act hheadIn hheadOut
  continuous_headMLP := headNet.continuous_realizeEuclidVec hact hheadIn hheadOut
  θ := θ; θ_pos := hθ

/-- On a nonempty constant sequence `fun _ ↦ v`, `M.pooled` equals the single value vector. -/
theorem pooled_const {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (hn : 0 < n) (v : EuclideanSpace ℝ (Fin dIn)) :
    M.pooled (fun _ : Fin n ↦ v) = WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v).ofLp) := by
  rw [pooled_def, ← Finset.sum_smul, M.sum_attnWeights hn, one_smul]

/-- On a two-point sequence `X` (`v_a` at `0`, `v_b` elsewhere), `M.pooled X` is
`α • u_a + (1 - α) • u_b` where `α = M.attnWeights X 0`. -/
theorem pooled_twoPoint_eq {dIn dEmb dOut n : ℕ} (M : SingleHeadSetModel dIn dEmb dOut)
    (hn : 0 < n) {X : Fin n → EuclideanSpace ℝ (Fin dIn)} {v_a v_b : EuclideanSpace ℝ (Fin dIn)}
    (h0 : X ⟨0, hn⟩ = v_a) (hrest : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → X i = v_b) :
    M.pooled X =
      M.attnWeights X ⟨0, hn⟩ • WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_a).ofLp) +
        (1 - M.attnWeights X ⟨0, hn⟩) •
          WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp) :=
  sum_smul_twoPoint_eq ⟨0, hn⟩ (M.attnWeights X) (M.sum_attnWeights hn X)
    (fun i ↦ WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb (X i)).ofLp)) _ _
    (by rw [h0]) (fun i hi ↦ by rw [hrest i hi])

/-- Vocabulary-simplex decomposition: for `0 < n` and any sequence `X` taking values in a finite
vocabulary `V`, `M.pooled X` is a convex combination `∑ v ∈ V, β v • u v` over `V` whose weights
are nonnegative, sum to `1`, and vanish on vocabulary items absent from `X`. -/
theorem pooled_eq_sum_vocab {dIn dEmb dOut n : ℕ}
    (M : SingleHeadSetModel dIn dEmb dOut) (hn : 0 < n)
    (V : Finset (EuclideanSpace ℝ (Fin dIn)))
    (X : Fin n → EuclideanSpace ℝ (Fin dIn)) (hX : ∀ i : Fin n, X i ∈ V) :
    ∃ β : EuclideanSpace ℝ (Fin dIn) → ℝ,
      (∀ v ∈ V, 0 ≤ β v) ∧
      ∑ v ∈ V, β v = 1 ∧
      (∀ v ∈ V, (∀ i : Fin n, X i ≠ v) → β v = 0) ∧
      M.pooled X =
        ∑ v ∈ V, β v • WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v).ofLp) := by
  classical
  let β : EuclideanSpace ℝ (Fin dIn) → ℝ := fun v ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ X i = v), M.attnWeights X i
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), X i ∈ V := fun i _ ↦ hX i
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro v _
    exact Finset.sum_nonneg fun i _ ↦ M.attnWeights_nonneg X i
  · dsimp only [β]
    rw [Finset.sum_fiberwise_of_maps_to hmaps, M.sum_attnWeights hn X]
  · intro v _ hnot
    exact Finset.sum_eq_zero fun i hi ↦ False.elim (hnot i (Finset.mem_filter.mp hi).2)
  · rw [pooled_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [β]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]

/-- Over any finite vocabulary `V`, attention weights of `M` disperse uniformly below `ε > 0`. -/
theorem exists_forall_attnWeights_lt_of_finite_vocab {dIn dEmb dOut : ℕ}
    (M : SingleHeadSetModel dIn dEmb dOut) (V : Finset (EuclideanSpace ℝ (Fin dIn)))
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ∀ (X : Fin n → EuclideanSpace ℝ (Fin dIn)), (∀ j, X j ∈ V) →
        ∀ j : Fin n, M.attnWeights X j < ε := by
  let φ : EuclideanSpace ℝ (Fin dIn) → ℝ := fun x ↦
    @inner ℝ _ _ M.queryVec (WithLp.toLp 2 (M.keyProj.mulVec (M.itemEmb x).ofLp))
  have hS : IsCompact (φ '' (V : Set (EuclideanSpace ℝ (Fin dIn)))) :=
    (V.finite_toSet.image φ).isCompact
  obtain ⟨M_hi, hM_hi⟩ := hS.bddAbove; obtain ⟨m_lo, hm_lo⟩ := hS.bddBelow
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((M_hi - m_lo) / M.θ) / ε)
  have hN_pos : 0 < N := Nat.cast_pos.mp ((div_pos (Real.exp_pos _) hε).trans hN)
  refine ⟨N, hN_pos, fun n hn X hX j ↦ ?_⟩
  have hn_pos : 0 < n := hN_pos.trans_le hn
  have hle := softmaxTemp_le_inv_mul_exp hn_pos M.θ_pos
    (fun r ↦ ⟨hm_lo ⟨X r, hX r, rfl⟩, hM_hi ⟨X r, hX r, rfl⟩⟩) j
  have hn_real : Real.exp ((M_hi - m_lo) / M.θ) < ε * (n : ℝ) := by
    have h1 := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn))
    linarith
  rw [one_div_mul_eq_div] at hle
  rw [M.attnWeights_apply]
  exact hle.trans_lt ((div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr hn_real)

end SingleHeadSetModel

end AppendixA

/-! ### 2. Dispersion-Induced Reasoning Failures -/

section AppendixBCorollary

/-- By continuity of `headMLP`, a strict margin `headMLP u_b c_a < headMLP u_b c_b` at `u_b`
extends to an open Euclidean ball around `u_b`. -/
theorem headMLP_lt_of_norm_sub_lt {dEmb K : ℕ}
    {headMLP : EuclideanSpace ℝ (Fin dEmb) → EuclideanSpace ℝ (Fin K)}
    (hhead : Continuous headMLP) {u_b : EuclideanSpace ℝ (Fin dEmb)}
    {c_a c_b : Fin K} (hlt : headMLP u_b c_a < headMLP u_b c_b) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : EuclideanSpace ℝ (Fin dEmb),
      ‖z - u_b‖ < η → headMLP z c_a < headMLP z c_b := by
  set Δ : ℝ := (headMLP u_b c_b - headMLP u_b c_a) / 2
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp hhead.continuousAt Δ hΔ
  refine ⟨η, hη, fun z hz ↦ ?_⟩
  have hdist : ‖headMLP z - headMLP u_b‖ < Δ := by
    simpa [dist_eq_norm] using hcont (by simpa [dist_eq_norm] using hz)
  have ha : headMLP z c_a - headMLP u_b c_a < Δ := by
    have hc := (PiLp.norm_apply_le (headMLP z - headMLP u_b) c_a).trans_lt hdist
    rw [PiLp.sub_apply] at hc; exact (abs_lt.mp hc).2
  have hb : headMLP u_b c_b - headMLP z c_b < Δ := by
    have hc := (PiLp.norm_apply_le (headMLP z - headMLP u_b) c_b).trans_lt hdist
    rw [PiLp.sub_apply] at hc; linarith [(abs_lt.mp hc).1]
  dsimp [Δ] at ha hb; linarith

/-- **Direct misclassification corollary**: if `M.headMLP` classifies
`u_b` into `rank v_b` rather than `rank v_a`, then `M.eval` misclassifies `(v_a, v_b, ..., v_b)`
into `rank v_b` for all `n ≥ N`. -/
theorem singleHead_misclassifies_large_of_correct_const {dIn dEmb K : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin dIn)))
    {v_a v_b : EuclideanSpace ℝ (Fin dIn)} (hva : v_a ∈ V) (hvb : v_b ∈ V)
    (rank : EuclideanSpace ℝ (Fin dIn) → Fin K) (M : SingleHeadSetModel dIn dEmb K)
    (hcorrect :
      M.headMLP (WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp)) (rank v_a) <
        M.headMLP (WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp)) (rank v_b)) :
    ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
      ∀ (X_a : Fin n → EuclideanSpace ℝ (Fin dIn)), X_a ⟨0, hn⟩ = v_a →
        (∀ i : Fin n, i ≠ ⟨0, hn⟩ → X_a i = v_b) →
        M.eval X_a (rank v_a) < M.eval X_a (rank v_b) := by
  set u_a := WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_a).ofLp)
  set u_b := WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp)
  obtain ⟨η, hη, hball⟩ := headMLP_lt_of_norm_sub_lt M.continuous_headMLP hcorrect
  obtain ⟨N, hN_pos, hdisp⟩ := M.exists_forall_attnWeights_lt_of_finite_vocab V
    (div_pos hη (by positivity : 0 < ‖u_a - u_b‖ + 1))
  refine ⟨N, hN_pos, fun n hn hNn X_a ha0 harest ↦ ?_⟩
  have hmem : ∀ j : Fin n, X_a j ∈ V := fun j ↦ by
    by_cases hj : j = ⟨0, hn⟩
    · rw [hj, ha0]; exact hva
    · rw [harest j hj]; exact hvb
  have hpool : M.pooled X_a - u_b = M.attnWeights X_a ⟨0, hn⟩ • (u_a - u_b) := by
    rw [M.pooled_twoPoint_eq hn ha0 harest]; module
  have hnorm : ‖M.pooled X_a - u_b‖ < η := by
    rw [hpool, norm_smul, Real.norm_of_nonneg (M.attnWeights_nonneg X_a ⟨0, hn⟩)]
    exact (mul_le_mul_of_nonneg_left (by linarith : ‖u_a - u_b‖ ≤ ‖u_a - u_b‖ + 1)
      (M.attnWeights_nonneg X_a ⟨0, hn⟩)).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < ‖u_a - u_b‖ + 1)).mp (hdisp n hNn X_a hmem ⟨0, hn⟩))
  exact hball (M.pooled X_a) hnorm

/-- **Continuous misclassification theorem**: over a finite vocabulary
`V` with `v_a, v_b ∈ V` and no tie at `u_b`, either `M` misclassifies the constant `v_b` sequence
for all `n > 0`, or there exists `N > 0` such that `M` misclassifies `(v_a, v_b, ..., v_b)` into
`rank v_b` for all `n ≥ N`. -/
theorem singleHead_misclassification_of_finite_vocab {dIn dEmb K : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin dIn)))
    {v_a v_b : EuclideanSpace ℝ (Fin dIn)} (hva : v_a ∈ V) (hvb : v_b ∈ V)
    (rank : EuclideanSpace ℝ (Fin dIn) → Fin K) (M : SingleHeadSetModel dIn dEmb K)
    (htie :
      M.headMLP (WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp)) (rank v_a) ≠
        M.headMLP (WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp)) (rank v_b)) :
    ∃ N : ℕ, 0 < N ∧
      ((∀ n : ℕ, 0 < n →
          let X_b : Fin n → EuclideanSpace ℝ (Fin dIn) := fun _ ↦ v_b
          M.eval X_b (rank v_b) < M.eval X_b (rank v_a)) ∨
       (∀ (n : ℕ) (hn : 0 < n), N ≤ n →
          ∀ (X_a : Fin n → EuclideanSpace ℝ (Fin dIn)), X_a ⟨0, hn⟩ = v_a →
            (∀ i : Fin n, i ≠ ⟨0, hn⟩ → X_a i = v_b) →
            M.eval X_a (rank v_a) < M.eval X_a (rank v_b))) := by
  rcases lt_or_gt_of_ne htie with hlt | hgt
  · obtain ⟨N, hN_pos, hN⟩ := singleHead_misclassifies_large_of_correct_const V hva hvb rank M hlt
    exact ⟨N, hN_pos, Or.inr hN⟩
  · refine ⟨1, zero_lt_one, Or.inl fun n hn ↦ ?_⟩
    intro X_b
    change M.headMLP (M.pooled (fun _ : Fin n ↦ v_b)) (rank v_b) <
      M.headMLP (M.pooled (fun _ : Fin n ↦ v_b)) (rank v_a)
    rw [M.pooled_const hn v_b]
    exact hgt

/-- **Maximum-rank classification failure over a strictly ordered finite vocabulary**: for any
finite vocabulary `V`, strict total order `lt` on `↥V` order-isomorphic to `Fin K` (`2 ≤ K`) via
`rank : ↥V ≃ Fin K` (`lt x y ↔ rank x < rank y`), and tie-free `SingleHeadSetModel` on singleton
sequences from `V`, there exists `N > 0` such that for every `n ≥ N` (`0 < n`), some sequence
`X : Fin n → ↥V` has its `lt`-maximal rank `maxRank = sup' (rank ∘ X)` strictly outscored by
another class `c ≠ maxRank`. -/
theorem singleHead_maxRank_error_of_linearOrder {dIn dEmb K : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin dIn)))
    (lt : ↥V → ↥V → Prop) (rank : ↥V ≃ Fin K)
    (hlt_iff : ∀ x y : ↥V, lt x y ↔ rank x < rank y) (hK : 2 ≤ K)
    (M : SingleHeadSetModel dIn dEmb K)
    (hnotie : ∀ (v : ↥V) (c₁ c₂ : Fin K), c₁ ≠ c₂ →
      M.eval (fun _ : Fin 1 ↦ v.1) c₁ ≠ M.eval (fun _ : Fin 1 ↦ v.1) c₂) :
    ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ), 0 < n → N ≤ n →
      ∃ (X : Fin n → ↥V) (iMax : Fin n),
        (∀ j : Fin n, X j = X iMax ∨ lt (X j) (X iMax)) ∧
        ∃ c : Fin K, c ≠ rank (X iMax) ∧
          M.eval (fun i ↦ (X i).1) (rank (X iMax)) < M.eval (fun i ↦ (X i).1) c := by
  let c₀ : Fin K := ⟨0, by omega⟩
  let c₁ : Fin K := ⟨1, by omega⟩
  have hc_lt : c₀ < c₁ := by
    change (0 : ℕ) < 1
    omega
  let x_b : ↥V := rank.symm c₀
  let x_a : ↥V := rank.symm c₁
  have hrank_b : rank x_b = c₀ := rank.apply_symm_apply c₀
  have hrank_a : rank x_a = c₁ := rank.apply_symm_apply c₁
  have hxb_lt_xa : lt x_b x_a := by
    rw [hlt_iff, hrank_b, hrank_a]
    exact hc_lt
  have hxa_ne_xb : x_a ≠ x_b := fun heq ↦ by
    rw [heq, hlt_iff] at hxb_lt_xa
    exact lt_irrefl _ hxb_lt_xa
  have hrank_ne : c₁ ≠ c₀ := hc_lt.ne'
  have htie_ub :
      M.headMLP (WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb x_b.1).ofLp)) c₁ ≠
        M.headMLP (WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb x_b.1).ofLp)) c₀ := by
    have h1 := hnotie x_b c₁ c₀ hrank_ne
    rw [SingleHeadSetModel.eval_def, M.pooled_const zero_lt_one x_b.1] at h1
    exact h1
  let rankFn : EuclideanSpace ℝ (Fin dIn) → Fin K := fun v ↦
    if v = x_a.1 then c₁ else c₀
  have hra : rankFn x_a.1 = c₁ := by
    simp [rankFn]
  have hrb : rankFn x_b.1 = c₀ := by
    have hval_ne : x_b.1 ≠ x_a.1 := fun heq ↦ hxa_ne_xb (Subtype.ext heq.symm)
    simp [rankFn, hval_ne]
  have htie_fn :
      M.headMLP (WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb x_b.1).ofLp)) (rankFn x_a.1) ≠
        M.headMLP (WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb x_b.1).ofLp)) (rankFn x_b.1) := by
    rwa [hra, hrb]
  obtain ⟨N, hN_pos, hcases⟩ :=
    singleHead_misclassification_of_finite_vocab V x_a.2 x_b.2 rankFn M htie_fn
  refine ⟨N, hN_pos, fun n hn hNn ↦ ?_⟩
  rcases hcases with herr_b | herr_a
  · refine ⟨fun _ ↦ x_b, ⟨0, hn⟩, fun _ ↦ Or.inl rfl, c₁, ?_, ?_⟩
    · rw [hrank_b]
      exact hrank_ne
    · rw [hrank_b]
      have hb := herr_b n hn
      dsimp only at hb
      rwa [hrb, hra] at hb
  · let X : Fin n → ↥V := fun i ↦ if i = ⟨0, hn⟩ then x_a else x_b
    have hX0 : X ⟨0, hn⟩ = x_a := by simp [X]
    refine ⟨X, ⟨0, hn⟩, fun j ↦ ?_, c₀, ?_, ?_⟩
    · rw [hX0]
      dsimp only [X]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr hxb_lt_xa
    · rw [hX0, hrank_a]
      exact hrank_ne.symm
    · rw [hX0, hrank_a]
      have ha := herr_a n hn hNn (fun i ↦ (X i).1) (by simp [X]) (fun i hi ↦ by simp [X, hi])
      rwa [hra, hrb] at ha

/-- **Binary floating-point absorption**: under precision-`p`
round-to-nearest ties-to-even (`FloatingPoint.rnBinade p`, `2 ≤ p`), whenever `u_b c` is a
precision-`p` binary float in the binade `[2^k, 2^(k+1))`, for all sufficiently large `n ≥ N` on
`(v_a, v_b, ..., v_b)` the weight `α` satisfies `rnBinade p (1 - α) = 1` and
`rnBinade p (1 + α) = 1`, and both `(1 - α) * u_b c` and `M.pooled X_a c` round to `u_b c`. -/
theorem singleHead_rnBinade_absorption_of_finite_vocab {dIn dEmb dOut : ℕ}
    (V : Finset (EuclideanSpace ℝ (Fin dIn)))
    {v_a v_b : EuclideanSpace ℝ (Fin dIn)} (hva : v_a ∈ V) (hvb : v_b ∈ V)
    (M : SingleHeadSetModel dIn dEmb dOut) {p : ℕ} (hp : 2 ≤ p) (c : Fin dEmb) (k : ℤ)
    (hbin : FloatingPoint.IsBinaryFloat p
      (WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp) c))
    (hlo : (2 : ℝ) ^ k ≤ WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp) c)
    (hhi : WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp) c < (2 : ℝ) ^ (k + 1)) :
    let u_a := WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_a).ofLp)
    let u_b := WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp)
    ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
      ∀ (X_a : Fin n → EuclideanSpace ℝ (Fin dIn)), X_a ⟨0, hn⟩ = v_a →
        (∀ i : Fin n, i ≠ ⟨0, hn⟩ → X_a i = v_b) →
        let α := M.attnWeights X_a ⟨0, hn⟩
        FloatingPoint.rnBinade p (1 - α) = 1 ∧
        FloatingPoint.rnBinade p (1 + α) = 1 ∧
        |α * (u_a c - u_b c)| < (2 : ℝ) ^ (k - 1 - (p : ℤ)) ∧
        FloatingPoint.rnBinade p ((1 - α) * u_b c) = u_b c ∧
        FloatingPoint.rnBinade p (M.pooled X_a c) = u_b c := by
  intro u_a u_b
  set ε : ℝ := min (FloatingPoint.unitRoundoff p / 2)
    (min ((2 : ℝ) ^ (k - 1 - (p : ℤ)) / (|u_a c - u_b c| + 1))
      ((2 : ℝ) ^ (k - 1 - (p : ℤ)) / (|u_b c| + 1)))
  have hε : 0 < ε := by
    refine lt_min (half_pos (FloatingPoint.unitRoundoff_pos p))
      (lt_min (div_pos (by positivity) (by positivity))
        (div_pos (by positivity) (by positivity)))
  obtain ⟨N, hN_pos, hdisp⟩ := M.exists_forall_attnWeights_lt_of_finite_vocab V hε
  have h1m_eq : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ FloatingPoint.unitRoundoff p / 2 →
      FloatingPoint.rnBinade p (1 - δ) = 1 := by
    intro δ hδ0 hδ
    have hlt1 : δ ≤ 1 / 2 := by
      linarith [FloatingPoint.unitRoundoff_le_half (by omega : 1 ≤ p)]
    rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
    · rw [sub_zero]; exact FloatingPoint.rnBinade_one (by omega)
    · have hpos : 0 < 1 - δ := by
        linarith [FloatingPoint.unitRoundoff_le_half (by omega : 1 ≤ p)]
      have hexp : FloatingPoint.binadeExponent (1 - δ) = -1 := by
        rw [FloatingPoint.binadeExponent_eq_iff hpos.ne', abs_of_pos hpos, zpow_neg_one,
          neg_add_cancel, zpow_zero]
        exact ⟨by linarith [FloatingPoint.unitRoundoff_le_half (by omega : 1 ≤ p)],
          by linarith⟩
      have hU_eq : (2 : ℝ) ^ (-1 + 1 - (p : ℤ)) = FloatingPoint.unitRoundoff p := by
        rw [FloatingPoint.unitRoundoff_def]; congr 1; ring
      have hpow_eq : ((2 ^ p : ℤ) : ℝ) * FloatingPoint.unitRoundoff p = 1 := by
        push_cast
        rw [FloatingPoint.unitRoundoff_def, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        simp
      have heven : Even ((2 ^ p : ℤ)) := by
        rw [show p = (p - 1) + 1 by omega, pow_succ']
        exact ⟨(2 ^ (p - 1) : ℤ), by ring⟩
      have hdiff : |(1 - δ) / (2 : ℝ) ^ (-1 + 1 - (p : ℤ)) - ((2 ^ p : ℤ) : ℝ)| ≤ 1 / 2 := by
        rw [hU_eq, div_sub' (FloatingPoint.unitRoundoff_pos p).ne', abs_div,
          abs_of_pos (FloatingPoint.unitRoundoff_pos p)]
        have hnum : 1 - δ - FloatingPoint.unitRoundoff p * ((2 ^ p : ℤ) : ℝ) = -δ := by
          rw [mul_comm, hpow_eq]; ring
        rw [hnum, abs_neg, abs_of_pos hδ_pos, div_le_iff₀ (FloatingPoint.unitRoundoff_pos p)]
        linarith
      rw [FloatingPoint.rnBinade_of_ne_zero p hpos.ne',
        FloatingPoint.binadeUlp_of_ne_zero p hpos.ne', hexp,
        FloatingPoint.roundEven_eq_of_even_of_abs_sub_le_half heven hdiff, hU_eq, hpow_eq]
  have hrn_symm : ∀ {x : ℝ}, |x - u_b c| < (2 : ℝ) ^ (k - 1 - (p : ℤ)) →
      FloatingPoint.rnBinade p x = u_b c := by
    intro x hdist
    rcases le_or_gt (u_b c) x with hle | hlt
    · have hadd : FloatingPoint.rnBinade p (u_b c + (x - u_b c)) = u_b c := by
        refine FloatingPoint.rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp
          (by omega : 1 ≤ p) k hbin hlo hhi (sub_nonneg.mpr hle) ?_
        calc x - u_b c ≤ |x - u_b c| := le_abs_self _
          _ < (2 : ℝ) ^ (k - 1 - (p : ℤ)) := hdist
          _ ≤ (2 : ℝ) ^ (k - (p : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      rwa [add_sub_cancel] at hadd
    · rcases eq_or_lt_of_le hlo with hub_eq | hk_lt_ub
      · have hhalf_lt : (2 : ℝ) ^ (k - 1 - (p : ℤ)) ≤ (2 : ℝ) ^ (k - 1) / 2 := by
          have hk1 : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 1 - (p : ℤ)) * (2 : ℝ) ^ (p : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
          have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ (p : ℤ) := by
            rw [zpow_natCast]
            have h21 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            simpa using h21
          rw [hk1]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (k - 1 - (p : ℤ)) by positivity]
        have h2k_sub : (2 : ℝ) ^ k - (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 1) := by
          conv_lhs =>
            lhs
            rw [show k = (k - 1) + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          ring
        have hx_lo : (2 : ℝ) ^ (k - 1) ≤ x := by
          have := (abs_lt.mp hdist).1; linarith
        have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
        have hx_lt : x < (2 : ℝ) ^ (k - 1 + 1) := by
          rw [sub_add_cancel, hub_eq]; exact hlt
        have hx_exp : FloatingPoint.binadeExponent x = k - 1 := by
          rw [FloatingPoint.binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]
          exact ⟨hx_lo, hx_lt⟩
        have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (k - (p : ℤ)) := by positivity
        have hpow_eq : ((2 ^ p : ℤ) : ℝ) * (2 : ℝ) ^ (k - (p : ℤ)) = (2 : ℝ) ^ k := by
          push_cast; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        have hdiv : x / (2 : ℝ) ^ (k - (p : ℤ)) - ((2 ^ p : ℤ) : ℝ) =
            (x - u_b c) / (2 : ℝ) ^ (k - (p : ℤ)) := by
          rw [div_sub' hu_pos.ne', mul_comm ((2 : ℝ) ^ (k - (p : ℤ))), hpow_eq, hub_eq]
        have hhalf_eq : (2 : ℝ) ^ (k - 1 - (p : ℤ)) = (2 : ℝ) ^ (k - (p : ℤ)) / 2 := by
          rw [show k - (p : ℤ) = (k - 1 - (p : ℤ)) + 1 by ring,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
        have hdiv_abs : |x / (2 : ℝ) ^ (k - (p : ℤ)) - ((2 ^ p : ℤ) : ℝ)| < 1 / 2 := by
          rw [hdiv, abs_div, abs_of_pos hu_pos, div_lt_iff₀ hu_pos]
          linarith
        have hk_exp : k - 1 + 1 - (p : ℤ) = k - (p : ℤ) := by ring
        rw [FloatingPoint.rnBinade_of_ne_zero p hx_pos.ne',
          FloatingPoint.binadeUlp_of_ne_zero p hx_pos.ne', hx_exp, hk_exp,
          FloatingPoint.roundEven_eq_of_abs_sub_lt_half hdiv_abs, hpow_eq, hub_eq]
      · have hub_pos : 0 < u_b c := lt_of_lt_of_le (by positivity) hlo
        have hub_exp : FloatingPoint.binadeExponent (u_b c) = k := by
          rw [FloatingPoint.binadeExponent_eq_iff hub_pos.ne', abs_of_pos hub_pos]; exact ⟨hlo, hhi⟩
        have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by positivity
        have hfix : FloatingPoint.rnBinade p (u_b c) = u_b c :=
          FloatingPoint.rnBinade_eq_self_of_isBinaryFloat (by omega) hbin
        rw [FloatingPoint.rnBinade_of_ne_zero p hub_pos.ne',
          FloatingPoint.binadeUlp_of_ne_zero p hub_pos.ne', hub_exp] at hfix
        set m : ℤ := FloatingPoint.roundEven (u_b c / (2 : ℝ) ^ (k + 1 - (p : ℤ)))
        have hm_gt : ((2 ^ (p - 1) : ℤ) : ℝ) < (m : ℝ) := by
          have hmul : ((2 ^ (p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) <
              (m : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
            have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
            push_cast
            rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              show ((p : ℤ) - 1 + (k + 1 - (p : ℤ))) = k by ring, hfix]
            exact hk_lt_ub
          exact lt_of_mul_lt_mul_right hmul hu_pos.le
        have hm_ge : (2 : ℝ) ^ (p - 1) + 1 ≤ (m : ℝ) := by
          have : (2 ^ (p - 1) : ℤ) < m := by exact_mod_cast hm_gt
          exact_mod_cast (show (2 ^ (p - 1) : ℤ) + 1 ≤ m by omega)
        have hhalf_u : (2 : ℝ) ^ (k - 1 - (p : ℤ)) = (2 : ℝ) ^ (k + 1 - (p : ℤ)) / 4 := by
          rw [show k + 1 - (p : ℤ) = (k - 1 - (p : ℤ)) + 2 by ring,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
          ring
        have hk_le_x : (2 : ℝ) ^ k ≤ x := by
          have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
            have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
            rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; ring
          have hx_lo : u_b c - (2 : ℝ) ^ (k - 1 - (p : ℤ)) < x := by
            have := (abs_lt.mp hdist).1; linarith
          have hub_ge : (2 : ℝ) ^ k + (2 : ℝ) ^ (k + 1 - (p : ℤ)) ≤ u_b c := by
            rw [← hfix, h2k]
            calc (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) + (2 : ℝ) ^ (k + 1 - (p : ℤ))
                = ((2 : ℝ) ^ (p - 1) + 1) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by ring
              _ ≤ (m : ℝ) * (2 : ℝ) ^ (k + 1 - (p : ℤ)) :=
                  mul_le_mul_of_nonneg_right hm_ge hu_pos.le
          linarith
        have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hk_le_x
        have hx_exp : FloatingPoint.binadeExponent x = k := by
          rw [FloatingPoint.binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]
          exact ⟨hk_le_x, hlt.trans hhi⟩
        have hdiv : x / (2 : ℝ) ^ (k + 1 - (p : ℤ)) - (m : ℝ) =
            (x - u_b c) / (2 : ℝ) ^ (k + 1 - (p : ℤ)) := by
          rw [sub_div, ← hfix, mul_div_cancel_right₀ _ hu_pos.ne']
        have hdiv_abs : |x / (2 : ℝ) ^ (k + 1 - (p : ℤ)) - (m : ℝ)| < 1 / 2 := by
          rw [hdiv, abs_div, abs_of_pos hu_pos, div_lt_iff₀ hu_pos]
          linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1 - (p : ℤ)))]
        rw [FloatingPoint.rnBinade_of_ne_zero p hx_pos.ne',
          FloatingPoint.binadeUlp_of_ne_zero p hx_pos.ne', hx_exp,
          FloatingPoint.roundEven_eq_of_abs_sub_lt_half hdiv_abs, hfix]
  refine ⟨N, hN_pos, fun n hn hNn X_a ha0 harest ↦ ?_⟩
  intro α
  have hmem : ∀ j : Fin n, X_a j ∈ V := fun j ↦ by
    by_cases hj : j = ⟨0, hn⟩
    · rw [hj, ha0]; exact hva
    · rw [harest j hj]; exact hvb
  have hα_nn : 0 ≤ α := M.attnWeights_nonneg X_a ⟨0, hn⟩
  have hα_lt := hdisp n hNn X_a hmem ⟨0, hn⟩
  have hα_half : α ≤ FloatingPoint.unitRoundoff p / 2 :=
    (hα_lt.trans_le (min_le_left _ _)).le
  have h1m := h1m_eq hα_nn hα_half
  have h1p := FloatingPoint.rnBinade_one_add_eq_one_of_le hp hα_nn
    (hα_half.trans (half_le_self (FloatingPoint.unitRoundoff_pos p).le))
  have hdist : |α * (u_a c - u_b c)| < (2 : ℝ) ^ (k - 1 - (p : ℤ)) := by
    rw [abs_mul, abs_of_nonneg hα_nn]
    exact (mul_le_mul_of_nonneg_left (by linarith : |u_a c - u_b c| ≤ |u_a c - u_b c| + 1)
      hα_nn).trans_lt
      ((lt_div_iff₀ (by positivity)).mp
        (hα_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hdist_b : |(1 - α) * u_b c - u_b c| < (2 : ℝ) ^ (k - 1 - (p : ℤ)) := by
    rw [show (1 - α) * u_b c - u_b c = -(α * u_b c) by ring, abs_neg, abs_mul,
      abs_of_nonneg hα_nn]
    exact (mul_le_mul_of_nonneg_left (by linarith : |u_b c| ≤ |u_b c| + 1) hα_nn).trans_lt
      ((lt_div_iff₀ (by positivity)).mp
        (hα_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hpool_c : M.pooled X_a c = u_b c + α * (u_a c - u_b c) := by
    rw [M.pooled_twoPoint_eq hn ha0 harest]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u_a, u_b, α]; ring
  have hdist_x : |(u_b c + α * (u_a c - u_b c)) - u_b c| < (2 : ℝ) ^ (k - 1 - (p : ℤ)) := by
    simpa [add_sub_cancel_left] using hdist
  refine ⟨h1m, h1p, hdist, hrn_symm hdist_b, ?_⟩
  rw [hpool_c]
  exact hrn_symm hdist_x

private def twoLayerANN (w₁ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ : Fin 2 → ℝ)
    (w₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₂ : Fin 2 → ℝ) : NeuralNetwork.ANN :=
  ⟨2, 2, NeuralNetwork.ANNChain.cons ⟨w₁, b₁⟩ (NeuralNetwork.ANNChain.single ⟨w₂, b₂⟩)⟩

private lemma mulVec_two_by_two (a b c d : ℝ) (v : Fin 2 → ℝ) :
    Matrix.mulVec (Matrix.of ![![a, b], ![c, d]]) v =
      ![a * v 0 + b * v 1, c * v 0 + d * v 1] := by
  ext i; dsimp only [Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_two]; fin_cases i <;> rfl

private lemma twoLayerANN_realize (a₁ b₁ c₁ d₁ : ℝ) (bias₁ : Fin 2 → ℝ)
    (a₂ b₂ c₂ d₂ : ℝ) (bias₂ : Fin 2 → ℝ) (act : ℝ → ℝ) (x : Fin 2 → ℝ) :
    (NeuralNetwork.ANNChain.cons ⟨Matrix.of ![![a₁, b₁], ![c₁, d₁]], bias₁⟩
      (NeuralNetwork.ANNChain.single ⟨Matrix.of ![![a₂, b₂], ![c₂, d₂]], bias₂⟩)).realize
      act x =
      let h := NeuralNetwork.multidimAct act
        (![a₁ * x 0 + b₁ * x 1, c₁ * x 0 + d₁ * x 1] + bias₁)
      ![a₂ * h 0 + b₂ * h 1, c₂ * h 0 + d₂ * h 1] + bias₂ := by
  rw [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.AffineLayer.eval_def,
    mulVec_two_by_two, mulVec_two_by_two]

private noncomputable def witnessSetModel : SingleHeadSetModel 2 2 2 :=
  SingleHeadSetModel.ofANN
    (twoLayerANN (Matrix.of ![![2, 0], ![0, 0]]) ![0, 0]
      (Matrix.of ![![1, 0], ![0, 0]]) ![0, 0])
    (twoLayerANN (Matrix.of ![![0, 0], ![0, 0]]) ![0, 0]
      (Matrix.of ![![0, 0], ![0, 0]]) ![1, 0])
    (twoLayerANN (Matrix.of ![![1, 0], ![0, 0]]) ![-1 / 2, 0]
      (Matrix.of ![![-1, 0], ![1, 0]]) ![0, 0])
    Real.tanh (NeuralNetwork.contDiff_tanh (k := 0)).continuous rfl rfl rfl rfl rfl rfl
    (WithLp.toLp 2 ![1, 0]) (Matrix.of ![![1, 0], ![0, 0]])
    (Matrix.of ![![3 / 2, 0], ![0, 0]]) (Matrix.of ![![1, 0], ![0, 0]])
    1 zero_lt_one

private lemma witnessSetModel_itemEmb (x : EuclideanSpace ℝ (Fin 2)) :
    witnessSetModel.itemEmb x = WithLp.toLp 2 ![Real.tanh (2 * x 0), 0] := by
  ext i
  change ((NeuralNetwork.ANNChain.cons
      ⟨Matrix.of ![![2, 0], ![0, 0]], ![0, 0]⟩
      (NeuralNetwork.ANNChain.single ⟨Matrix.of ![![1, 0], ![0, 0]], ![0, 0]⟩)).realize
    Real.tanh x.ofLp) i = _
  rw [twoLayerANN_realize]
  fin_cases i <;> simp [NeuralNetwork.multidimAct_apply]

private lemma witnessSetModel_queryVec : witnessSetModel.queryVec = WithLp.toLp 2 ![1, 0] := by
  ext i
  change (Matrix.mulVec (Matrix.of ![![1, 0], ![0, 0]])
    ((NeuralNetwork.ANNChain.cons
        ⟨Matrix.of ![![0, 0], ![0, 0]], ![0, 0]⟩
        (NeuralNetwork.ANNChain.single ⟨Matrix.of ![![0, 0], ![0, 0]], ![1, 0]⟩)).realize
      Real.tanh ![1, 0])) i = _
  rw [twoLayerANN_realize, mulVec_two_by_two]
  fin_cases i <;> simp [NeuralNetwork.multidimAct_apply]

private lemma witnessSetModel_headMLP (z : EuclideanSpace ℝ (Fin 2)) :
    witnessSetModel.headMLP z =
      WithLp.toLp 2 ![-Real.tanh (z 0 - 1 / 2), Real.tanh (z 0 - 1 / 2)] := by
  ext i
  change ((NeuralNetwork.ANNChain.cons
      ⟨Matrix.of ![![1, 0], ![0, 0]], ![-1 / 2, 0]⟩
      (NeuralNetwork.ANNChain.single ⟨Matrix.of ![![-1, 0], ![1, 0]], ![0, 0]⟩)).realize
    Real.tanh z.ofLp) i = _
  rw [twoLayerANN_realize]
  fin_cases i <;> simp [NeuralNetwork.multidimAct_apply, sub_eq_add_neg] <;> norm_num

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  exact div_pos (by linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]) (by positivity)

private lemma tanh_neg_of_neg {x : ℝ} (hx : x < 0) : Real.tanh x < 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  exact div_neg_of_neg_of_pos
    (by linarith [Real.exp_lt_exp.mpr (by linarith : x < -x)]) (by positivity)

private lemma seven_div_eight_lt_tanh_two : (7 / 8 : ℝ) < Real.tanh 2 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
      Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have hsq := pow_lt_pow_left₀ h2e (by norm_num) (by norm_num : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq ⊢; exact hsq
  have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg]; simpa only [one_div] using inv_strictAnti₀ (by norm_num) hexp2
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    lt_div_iff₀ (by positivity : 0 < (Real.exp 2 + Real.exp (-2)) / 2)]
  linarith

private lemma exp_three_div_two_lt_eight : Real.exp (3 / 2) < 8 := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
      Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hexp_half : Real.exp (1 / 2) < 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at hhalf
    simpa only [one_div, inv_inv] using inv_strictAnti₀ (by norm_num) hhalf
  have hcube := pow_lt_pow_left₀ hexp_half (Real.exp_pos _).le (by norm_num : 3 ≠ 0)
  rw [← Real.exp_nat_mul] at hcube; norm_num at hcube ⊢; exact hcube

private lemma witnessSetModel_eval_lt_iff {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 < (witnessSetModel.pooled X) 0 →
      witnessSetModel.eval X 0 < witnessSetModel.eval X 1) ∧
    ((witnessSetModel.pooled X) 0 < 1 / 2 →
      witnessSetModel.eval X 1 < witnessSetModel.eval X 0) := by
  rw [SingleHeadSetModel.eval_def, witnessSetModel_headMLP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨fun h ↦ by
      linarith [tanh_pos_of_pos (by linarith : 0 < (witnessSetModel.pooled X) 0 - 1 / 2)],
    fun h ↦ by
      linarith [tanh_neg_of_neg (by linarith : (witnessSetModel.pooled X) 0 - 1 / 2 < 0)]⟩

/-- **Intended-domain in-distribution accurate / OOD failing witness**:
an explicit two-layer `Real.tanh` `SingleHeadSetModel 2 2 2` over `{v_a, v_b}` (`v_a = ![1, 0]`,
`v_b = ![0, 0]`, `rank v_a = 1`, `rank v_b = 0`) that achieves 100% classification accuracy on all
nonempty sequences of length `n ≤ 2`, yet strictly misclassifies `X_a = (v_a, v_b, ..., v_b)` into
`rank v_b = 0` for every `n ≥ 10`. -/
theorem exists_singleHead_accurate_small_and_misclassifies_large :
    let v_a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let rank : EuclideanSpace ℝ (Fin 2) → Fin 2 := fun x ↦ if x 0 = 1 then 1 else 0
    ∃ M : SingleHeadSetModel 2 2 2,
      M.eval ![v_b, v_b] (rank v_a) < M.eval ![v_b, v_b] (rank v_b) ∧
      M.eval ![v_a, v_b] (rank v_b) < M.eval ![v_a, v_b] (rank v_a) ∧
      M.eval ![v_b, v_a] (rank v_b) < M.eval ![v_b, v_a] (rank v_a) ∧
      (∀ (n : ℕ), 0 < n → n ≤ 2 →
        ∀ (X : Fin n → EuclideanSpace ℝ (Fin 2)),
          (∀ i, X i ∈ ({v_a, v_b} : Finset (EuclideanSpace ℝ (Fin 2)))) →
          ((∀ i, X i = v_b) → M.eval X (rank v_a) < M.eval X (rank v_b)) ∧
          ((∃ i, X i = v_a) → M.eval X (rank v_b) < M.eval X (rank v_a))) ∧
      (∀ (n : ℕ) (hn : 10 ≤ n),
        ∀ (X_a : Fin n → EuclideanSpace ℝ (Fin 2)),
          X_a ⟨0, by omega⟩ = v_a →
          (∀ i : Fin n, i ≠ ⟨0, by omega⟩ → X_a i = v_b) →
          M.eval X_a (rank v_a) < M.eval X_a (rank v_b)) := by
  intro v_a v_b rank
  rw [show rank v_a = 1 by simp [rank, v_a], show rank v_b = 0 by simp [rank, v_b]]
  refine ⟨witnessSetModel, ?_⟩
  have hval_b : WithLp.toLp 2 (witnessSetModel.valProj.mulVec (witnessSetModel.itemEmb v_b).ofLp) =
      WithLp.toLp 2 ![0, 0] := by
    change WithLp.toLp 2
      (Matrix.mulVec (Matrix.of ![![1, 0], ![0, 0]]) (witnessSetModel.itemEmb v_b).ofLp) = _
    rw [witnessSetModel_itemEmb, mulVec_two_by_two]; simp [v_b]
  have hval_a : WithLp.toLp 2 (witnessSetModel.valProj.mulVec (witnessSetModel.itemEmb v_a).ofLp) =
      WithLp.toLp 2 ![Real.tanh 2, 0] := by
    change WithLp.toLp 2
      (Matrix.mulVec (Matrix.of ![![1, 0], ![0, 0]]) (witnessSetModel.itemEmb v_a).ofLp) = _
    rw [witnessSetModel_itemEmb, mulVec_two_by_two]; simp [v_a]
  have hlog_b : ∀ {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n),
      X i = v_b → witnessSetModel.logits X i = 0 := fun X i hXi ↦ by
    rw [SingleHeadSetModel.logits_apply, hXi, witnessSetModel_queryVec]
    change @inner ℝ _ _ (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2
      (Matrix.mulVec (Matrix.of ![![3 / 2, 0], ![0, 0]]) (witnessSetModel.itemEmb v_b).ofLp)) = 0
    rw [witnessSetModel_itemEmb, mulVec_two_by_two, PiLp.inner_apply, Fin.sum_univ_two]; simp [v_b]
  have hlog_a : ∀ {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n),
      X i = v_a → witnessSetModel.logits X i = (3 / 2 : ℝ) * Real.tanh 2 := fun X i hXi ↦ by
    rw [SingleHeadSetModel.logits_apply, hXi, witnessSetModel_queryVec]
    change @inner ℝ _ _ (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2
      (Matrix.mulVec (Matrix.of ![![3 / 2, 0], ![0, 0]]) (witnessSetModel.itemEmb v_a).ofLp)) = _
    rw [witnessSetModel_itemEmb, mulVec_two_by_two, PiLp.inner_apply, Fin.sum_univ_two]; simp [v_a]
  have hs_lo := seven_div_eight_lt_tanh_two
  have hs_hi : Real.tanh 2 < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_lt_one (by positivity : 0 < (Real.exp 2 + Real.exp (-2)) / 2)]
    linarith [Real.exp_pos (-2)]
  have h2_lt_exp : (2 : ℝ) < Real.exp ((3 / 2 : ℝ) * Real.tanh 2) := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
        Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    exact h2e.trans (Real.exp_lt_exp.mpr (by linarith))
  have hexp_lt_8 : Real.exp ((3 / 2 : ℝ) * Real.tanh 2) < 8 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans exp_three_div_two_lt_eight
  have hconst_b : ∀ {n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin 2)),
      (∀ i, X i = v_b) → witnessSetModel.eval X 1 < witnessSetModel.eval X 0 := fun hn X hXb ↦ by
    have hpool0 : (witnessSetModel.pooled X) 0 = 0 := by
      rw [show X = fun _ ↦ v_b from funext hXb, witnessSetModel.pooled_const hn v_b, hval_b]; simp
    exact (witnessSetModel_eval_lt_iff X).2 (by linarith)
  have hconst_a : ∀ {n : ℕ} (hn : 0 < n) (X : Fin n → EuclideanSpace ℝ (Fin 2)),
      (∀ i, X i = v_a) → witnessSetModel.eval X 0 < witnessSetModel.eval X 1 := fun hn X hXa ↦ by
    have hpool0 : (witnessSetModel.pooled X) 0 = Real.tanh 2 := by
      rw [show X = fun _ ↦ v_a from funext hXa, witnessSetModel.pooled_const hn v_a, hval_a]; simp
    exact (witnessSetModel_eval_lt_iff X).1 (by linarith)
  have htwo_pair : ∀ (X : Fin 2 → EuclideanSpace ℝ (Fin 2)) (i₀ : Fin 2),
      X i₀ = v_a → (∀ i : Fin 2, i ≠ i₀ → X i = v_b) →
      witnessSetModel.eval X 0 < witnessSetModel.eval X 1 := by
    intro X i₀ hi₀ hother
    have hsum : (∑ j : Fin 2, Real.exp (witnessSetModel.logits X j / 1)) =
        Real.exp ((3 / 2 : ℝ) * Real.tanh 2) + 1 := by
      rcases (by omega : i₀.val = 0 ∨ i₀.val = 1) with h0v | h1v
      · obtain rfl : i₀ = 0 := Fin.ext h0v
        rw [Fin.sum_univ_two, hlog_a X 0 hi₀, hlog_b X 1 (hother 1 (by decide))]; simp
      · obtain rfl : i₀ = 1 := Fin.ext h1v
        rw [Fin.sum_univ_two, hlog_b X 0 (hother 0 (by decide)), hlog_a X 1 hi₀]; simp [add_comm]
    have hα_gt : (2 / 3 : ℝ) < witnessSetModel.attnWeights X i₀ := by
      rw [SingleHeadSetModel.attnWeights_apply, softmaxTemp_apply, Finset.softmax_apply]
      change 2 / 3 < Real.exp (witnessSetModel.logits X i₀ / 1) /
        (∑ j : Fin 2, Real.exp (witnessSetModel.logits X j / 1))
      rw [hsum, hlog_a X i₀ hi₀, div_one, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hpool0 : (witnessSetModel.pooled X) 0 =
        witnessSetModel.attnWeights X i₀ * Real.tanh 2 := by
      rcases (by omega : i₀.val = 0 ∨ i₀.val = 1) with h0v | h1v
      · obtain rfl : i₀ = 0 := Fin.ext h0v
        rw [SingleHeadSetModel.pooled_def, Fin.sum_univ_two, hi₀, hother 1 (by decide),
          hval_a, hval_b]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · obtain rfl : i₀ = 1 := Fin.ext h1v
        rw [SingleHeadSetModel.pooled_def, Fin.sum_univ_two, hother 0 (by decide), hi₀,
          hval_a, hval_b]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := mul_lt_mul_of_pos_right hα_gt (by norm_num : (0 : ℝ) < 7 / 8)
    have h2 := mul_le_mul_of_nonneg_left hs_lo.le (witnessSetModel.attnWeights_nonneg X i₀)
    exact (witnessSetModel_eval_lt_iff X).1 (by linarith)
  refine ⟨hconst_b (by omega) ![v_b, v_b] fun i ↦ by fin_cases i <;> rfl,
    htwo_pair ![v_a, v_b] 0 rfl fun i hi ↦ by fin_cases i <;> simp_all,
    htwo_pair ![v_b, v_a] 1 rfl fun i hi ↦ by fin_cases i <;> simp_all, ?_, ?_⟩
  · intro n hn0 hn2 X hmem
    refine ⟨fun hXb ↦ hconst_b hn0 X hXb, ?_⟩
    rintro ⟨i₀, hi₀⟩
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact hconst_a hn0 X fun i ↦ (Subsingleton.elim i i₀).symm ▸ hi₀
    · rcases Finset.mem_insert.mp (hmem 0) with h0 | h0 <;>
        rcases Finset.mem_insert.mp (hmem 1) with h1 | h1
      · exact hconst_a hn0 X fun i ↦ by fin_cases i <;> assumption
      · exact htwo_pair X 0 h0 fun i hi ↦ by fin_cases i <;> simp_all [Finset.mem_singleton.mp h1]
      · exact htwo_pair X 1 h1 fun i hi ↦ by fin_cases i <;> simp_all [Finset.mem_singleton.mp h0]
      · exfalso
        fin_cases i₀ <;> simp_all [Finset.mem_singleton.mp h0, Finset.mem_singleton.mp h1]
  · intro n hn10 X_a ha0 harest
    have hn : 0 < n := by omega
    set i₀ : Fin n := ⟨0, hn⟩
    have hsum_exp : (∑ j : Fin n, Real.exp (witnessSetModel.logits X_a j / 1)) =
        Real.exp ((3 / 2 : ℝ) * Real.tanh 2) + ((n : ℝ) - 1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hlog_a X_a i₀ ha0]
      have hrest : (∑ j ∈ Finset.univ.erase i₀, Real.exp (witnessSetModel.logits X_a j / 1)) =
          (n : ℝ) - 1 := by
        rw [Finset.sum_congr rfl fun j hj ↦
            by rw [hlog_b X_a j (harest j (Finset.ne_of_mem_erase hj)), zero_div, Real.exp_zero],
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hrest, div_one]
    have hα_lt : witnessSetModel.attnWeights X_a i₀ < 8 / 17 := by
      rw [SingleHeadSetModel.attnWeights_apply, softmaxTemp_apply, Finset.softmax_apply]
      change Real.exp (witnessSetModel.logits X_a i₀ / 1) /
          (∑ j : Fin n, Real.exp (witnessSetModel.logits X_a j / 1)) < 8 / 17
      rw [hsum_exp, hlog_a X_a i₀ ha0, div_one]
      set E : ℝ := Real.exp ((3 / 2 : ℝ) * Real.tanh 2)
      have hE_pos : 0 < E := Real.exp_pos _
      have hn_real : (10 : ℝ) ≤ n := by exact_mod_cast hn10
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hpool0 : (witnessSetModel.pooled X_a) 0 < 1 / 2 := by
      rw [witnessSetModel.pooled_twoPoint_eq hn ha0 harest, hval_a, hval_b]
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
        add_zero]
      linarith [mul_le_mul_of_nonneg_left hs_hi.le (witnessSetModel.attnWeights_nonneg X_a i₀)]
    exact (witnessSetModel_eval_lt_iff X_a).2 hpool0

/-- **Joint-hypothesis non-vacuity witness for binary floating-point absorption**: an explicit
two-layer `Real.tanh` `SingleHeadSetModel 2 2 2` over `{v_a, v_b}` at bfloat16 precision `p = 8`
and binade `k = 0` (`u_b 0 = 1 ∈ [2^0, 2^1)`, `u_a 0 = Real.tanh 2 + 1 > 1`), simultaneously
satisfying all hypotheses of `singleHead_rnBinade_absorption_of_finite_vocab` and rounding
`M.pooled X_a 0` to `1` for all `n ≥ N`. -/
theorem exists_singleHead_rnBinade_absorption_witness :
    let v_a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v_b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    ∃ M : SingleHeadSetModel 2 2 2,
      let u_a := WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_a).ofLp)
      let u_b := WithLp.toLp 2 (M.valProj.mulVec (M.itemEmb v_b).ofLp)
      u_b 0 = 1 ∧
      1 < u_a 0 ∧
      FloatingPoint.IsBinaryFloat 8 (u_b 0) ∧
      (2 : ℝ) ^ (0 : ℤ) ≤ u_b 0 ∧
      u_b 0 < (2 : ℝ) ^ ((0 : ℤ) + 1) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
        ∀ (X_a : Fin n → EuclideanSpace ℝ (Fin 2)), X_a ⟨0, hn⟩ = v_a →
          (∀ i : Fin n, i ≠ ⟨0, hn⟩ → X_a i = v_b) →
          let α := M.attnWeights X_a ⟨0, hn⟩
          FloatingPoint.rnBinade 8 (1 - α) = 1 ∧
          FloatingPoint.rnBinade 8 (1 + α) = 1 ∧
          FloatingPoint.rnBinade 8 ((1 - α) * u_b 0) = 1 ∧
          FloatingPoint.rnBinade 8 (M.pooled X_a 0) = 1 := by
  intro v_a v_b
  let V : Finset (EuclideanSpace ℝ (Fin 2)) := {v_a, v_b}
  let M : SingleHeadSetModel 2 2 2 :=
    SingleHeadSetModel.ofANN
      (twoLayerANN (Matrix.of ![![2, 0], ![0, 0]]) ![0, 0]
        (Matrix.of ![![1, 0], ![0, 0]]) ![1, 0])
      (twoLayerANN (Matrix.of ![![0, 0], ![0, 0]]) ![0, 0]
        (Matrix.of ![![0, 0], ![0, 0]]) ![1, 0])
      (twoLayerANN (Matrix.of ![![1, 0], ![0, 0]]) ![0, 0]
        (Matrix.of ![![1, 0], ![0, 0]]) ![0, 0])
      Real.tanh (NeuralNetwork.contDiff_tanh (k := 0)).continuous rfl rfl rfl rfl rfl rfl
      (WithLp.toLp 2 ![1, 0]) (Matrix.of ![![1, 0], ![0, 0]])
      (Matrix.of ![![1, 0], ![0, 0]]) (Matrix.of ![![1, 0], ![0, 0]])
      1 zero_lt_one
  refine ⟨M, ?_⟩
  intro u_a u_b
  have hitem : ∀ x : EuclideanSpace ℝ (Fin 2),
      M.itemEmb x = WithLp.toLp 2 ![Real.tanh (2 * x 0) + 1, 0] := fun x ↦ by
    ext i
    change ((NeuralNetwork.ANNChain.cons
        ⟨Matrix.of ![![2, 0], ![0, 0]], ![0, 0]⟩
        (NeuralNetwork.ANNChain.single ⟨Matrix.of ![![1, 0], ![0, 0]], ![1, 0]⟩)).realize
      Real.tanh x.ofLp) i = _
    rw [twoLayerANN_realize]
    fin_cases i <;> simp [NeuralNetwork.multidimAct_apply]
  have hub0 : u_b 0 = 1 := by
    change (Matrix.mulVec (Matrix.of ![![1, 0], ![0, 0]]) (M.itemEmb v_b).ofLp) 0 = 1
    rw [hitem, mulVec_two_by_two]
    simp [v_b]
  have hua0 : 1 < u_a 0 := by
    have hua_eq : u_a 0 = Real.tanh 2 + 1 := by
      change (Matrix.mulVec (Matrix.of ![![1, 0], ![0, 0]]) (M.itemEmb v_a).ofLp) 0 = _
      rw [hitem, mulVec_two_by_two]
      simp [v_a]
    linarith [seven_div_eight_lt_tanh_two]
  have hbin : FloatingPoint.IsBinaryFloat 8 (u_b 0) := by
    rw [hub0]
    exact FloatingPoint.isBinaryFloat_one (by omega : 1 ≤ 8)
  have hlo : (2 : ℝ) ^ (0 : ℤ) ≤ u_b 0 := by
    rw [hub0]
    norm_num
  have hhi : u_b 0 < (2 : ℝ) ^ ((0 : ℤ) + 1) := by
    rw [hub0]
    norm_num
  have hva : v_a ∈ V := Finset.mem_insert_self v_a {v_b}
  have hvb : v_b ∈ V := Finset.mem_insert_of_mem (Finset.mem_singleton_self v_b)
  obtain ⟨N, hN_pos, habs⟩ :=
    singleHead_rnBinade_absorption_of_finite_vocab V hva hvb M (by omega : 2 ≤ 8) 0 0
      hbin hlo hhi
  refine ⟨hub0, hua0, hbin, hlo, hhi, N, hN_pos, fun n hn hNn X_a ha0 harest ↦ ?_⟩
  obtain ⟨h1m, h1p, _, hprod, hpool⟩ := habs n hn hNn X_a ha0 harest
  exact ⟨h1m, h1p, hprod.trans hub0, hpool.trans hub0⟩

end AppendixBCorollary

end Papers.arxiv_2410_01104
