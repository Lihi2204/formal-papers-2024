module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "On Generalization Error
   Bounds for Transformers" ("On Generalisation Error Bounds for Transformers"),
   arXiv:2410.11500 (IT2026_Transformerv6.tex; metadata v1),
   https://arxiv.org/abs/2410.11500. Original paper copyright (c) 2026 Lan V. Truong,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11500.GeneralizationBounds
public import Papers.arxiv_2410_11500.TransformerRademacher

/-!
# End-to-End Attention Generalization Bounds and Non-Vacuity Witnesses

Formalization of the end-to-end high-probability PAC generalization bounds for single-layer
single-head `[CLS]` Transformers and explicit intended-domain non-vacuity witnesses for
Lan V. Truong, *"On Generalization Error Bounds for Transformers"* (`arXiv:2410.11500v1`,
`IT2026_Transformerv6.tex`), under standard Lean axioms:

1. **Uncomposed `[CLS]` Transformer PAC generalization bound
   (`transformer_pac_generalization_bound`, `cor_18_pac_generalization_bound`,
   `cor_18b_pac_generalization_bound`)**: combines
   `rademacher_generalization_bound_of_separable` (via the separable first-countable
   parameter subtype) with `thm_main`, `cor_18_covering_hyp`, and `cor_18b_covering_hyp` to
   bound the uniform empirical-to-population deviation with probability at least $1 - \delta$
   without external measurability callbacks.
2. **Supervised loss-composed `[CLS]` Transformer PAC generalization bound
   (`transformer_loss_pac_generalization_bound`, `cor_18_loss_pac_generalization_bound`,
   `cor_18b_loss_pac_generalization_bound`)**: combines
   `rademacher_loss_generalization_bound_of_separable`, `talagrand_rademacher_contraction`, and
   `thm_main` (specialized via `cor_18_covering_hyp` and `cor_18b_covering_hyp`) for bounded
   $L_\ell$-Lipschitz losses $\ell : \mathbb{R} \to Y \to \mathbb{R}$ over a joint data
   distribution $\mathcal{D}$ on $\mathbb{R}^{T \times d} \times Y$.
3. **Intended-domain ReLU non-vacuity witnesses (`cor_18_nonvacuous_witness`,
   `cor_18b_nonvacuous_witness`)**: constructs concrete non-degenerate single-head ReLU `[CLS]`
   Transformer classes on $T = 2, d = 3, k = 2, r_w = 1, n = 4$ with pairwise distinct sample
   sequences and non-constant outputs, certifying joint satisfiability of all hypotheses of
   `cor_18`, `cor_18b`, and `thm_main`.

## Main declarations

- `Papers.«arxiv-2410.11500».transformer_pac_generalization_bound`
- `Papers.«arxiv-2410.11500».transformer_loss_pac_generalization_bound`
- `Papers.«arxiv-2410.11500».cor_18_pac_generalization_bound`
- `Papers.«arxiv-2410.11500».cor_18b_pac_generalization_bound`
- `Papers.«arxiv-2410.11500».cor_18_loss_pac_generalization_bound`
- `Papers.«arxiv-2410.11500».cor_18b_loss_pac_generalization_bound`
- `Papers.«arxiv-2410.11500».cor_18_nonvacuous_witness`
- `Papers.«arxiv-2410.11500».cor_18b_nonvacuous_witness`

## Source correspondence

- `IT2026_Transformerv6.tex`:
  - Section II-B (Eq. 3, lines 184–197) combined with Section V-A (`thm:main`, `cor:18`,
    `cor:18b`, lines 1434–1579): `transformer_pac_generalization_bound`,
    `transformer_loss_pac_generalization_bound`, `cor_18_pac_generalization_bound`,
    `cor_18b_pac_generalization_bound`, `cor_18_loss_pac_generalization_bound`,
    `cor_18b_loss_pac_generalization_bound`, `cor_18_nonvacuous_witness`,
    `cor_18b_nonvacuous_witness`.

## Formalization Notes

See `Papers/arxiv-2410.11500/README.md` (`## Formalization Notes`) for compiled-source
discrepancies documented with counterexamples and sharp repaired statements (`thm:main1`,
`lem:aux2`, `lem:aux2b`, `lem:small-epsilon-rank-entropyb`, and `thm:main` / `cor:18` /
`cor:18b`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_11500

/-! ### 1. Continuity, Measurability, and Rademacher Contraction Helpers -/

section Helpers

private def matHomeo (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ ≃ₜ (Fin m → Fin n → ℝ) where
  toFun M i j := M i j
  invFun := Matrix.of
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j
  continuous_invFun := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)

private lemma secondCountableMatrix {m n : ℕ} :
    SecondCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  (matHomeo m n).secondCountableTopology

private lemma firstCountableMatrix {m n : ℕ} :
    FirstCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  (matHomeo m n).isInducing.firstCountableTopology

private lemma continuous_finset_sum_local {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma expect_fin_units_classical {n : ℕ} (f : (Fin n → ℤˣ) → ℝ) :
    (let _ := Classical.decEq (Fin n); 𝔼 ε : Fin n → ℤˣ, f ε) = 𝔼 ε : Fin n → ℤˣ, f ε :=
  congrArg (fun s : Finset (Fin n → ℤˣ) ↦ s.expect f) (by ext; simp)

private lemma sSup_range_eq_sSup_image_dense_local {P : Type*} [TopologicalSpace P]
    {D : Set P} (hD_ne : D.Nonempty) (hD_dense : Dense D)
    {g : P → ℝ} (hg_cont : Continuous g) (hg_bdd : BddAbove (Set.range g)) :
    sSup (Set.range g) = sSup (g '' D) := by
  have hbD : BddAbove (g '' D) := hg_bdd.mono (Set.image_subset_range g D)
  obtain ⟨d₀, hd₀⟩ := hD_ne
  refine le_antisymm ?_
    (csSup_le_csSup hg_bdd ⟨g d₀, d₀, hd₀, rfl⟩ (Set.image_subset_range g D))
  refine csSup_le ⟨g d₀, d₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  have hmem : g p ∈ closure (g '' D) :=
    image_closure_subset_closure_image hg_cont
      ⟨p, by rw [hD_dense.closure_eq]; exact Set.mem_univ p, rfl⟩
  have hsub : closure (g '' D) ⊆ Set.Iic (sSup (g '' D)) :=
    isClosed_Iic.closure_subset_iff.mpr fun _ ⟨d, hd, h⟩ ↦
      h ▸ le_csSup hbD (mem_image_of_mem g hd)
  exact hsub hmem

private lemma measurable_sSup_range_of_dense_local {Ω P : Type*} [MeasurableSpace Ω]
    [TopologicalSpace P] {D : Set P} (hD_ne : D.Nonempty) (hD_cnt : D.Countable)
    (hD_dense : Dense D) (g : P → Ω → ℝ) (hg_cont : ∀ ω : Ω, Continuous (fun p : P ↦ g p ω))
    (hg_meas : ∀ p : P, Measurable (g p)) (hg_bdd : ∀ ω : Ω, ∃ M : ℝ, ∀ p : P, g p ω ≤ M) :
    Measurable (fun ω : Ω ↦ sSup (Set.range fun p : P ↦ g p ω)) := by
  have heq : (fun ω : Ω ↦ sSup (Set.range fun p : P ↦ g p ω)) =
      fun ω : Ω ↦ sSup ((fun p : P ↦ g p ω) '' D) := by
    ext ω
    obtain ⟨M, hM⟩ := hg_bdd ω
    exact sSup_range_eq_sSup_image_dense_local hD_ne hD_dense (hg_cont ω)
      ⟨M, by rintro _ ⟨p, rfl⟩; exact hM p⟩
  rw [heq]
  exact Measurable.sSup hD_cnt fun p _ ↦ hg_meas p

private lemma continuous_of_abs_sub_le_mul {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x y : ℝ, |g x - g y| ≤ L * |x - y|) : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL]
    exact hg x y).continuous

private lemma measurableSet_rowL1LInfNorm_le {T d : ℕ}
    [MeasurableSpace (Matrix (Fin T) (Fin d) ℝ)] [BorelSpace (Matrix (Fin T) (Fin d) ℝ)]
    {Bx : ℝ} (hBx : 0 ≤ Bx) :
    MeasurableSet {X : Matrix (Fin T) (Fin d) ℝ | rowL1LInfNorm X ≤ Bx} := by
  have heq : {X : Matrix (Fin T) (Fin d) ℝ | rowL1LInfNorm X ≤ Bx} =
      ⋂ t : Fin T, {X : Matrix (Fin T) (Fin d) ℝ | ∑ j : Fin d, |X t j| ≤ Bx} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact rowL1LInfNorm_le_iff X hBx
  rw [heq]
  refine MeasurableSet.iInter fun t ↦ ?_
  have hcont : Continuous (fun X : Matrix (Fin T) (Fin d) ℝ ↦ ∑ j : Fin d, |X t j|) :=
    continuous_finset_sum_local Finset.univ fun j _ ↦
      continuous_abs.comp (continuous_id.matrix_elem t j)
  exact (isClosed_le hcont continuous_const).measurableSet

private lemma continuous_clsScalarOutput_param {T d k : ℕ} (hT : 0 < T)
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ)
    (x_cls : Fin d → ℝ) (X : Matrix (Fin T) (Fin d) ℝ) :
    Continuous (fun θ : (Fin d → ℝ) × Matrix (Fin k) (Fin d) ℝ ×
      Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
      clsScalarOutput σ θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 x_cls X) := by
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  have hlin_qk : ∀ t : Fin T,
      Continuous (fun W_qk : Matrix (Fin d) (Fin d) ℝ ↦
        (X *ᵥ (W_qkᵀ *ᵥ x_cls)) t) := fun t ↦ by
    have heq : (fun W_qk : Matrix (Fin d) (Fin d) ℝ ↦ (X *ᵥ (W_qkᵀ *ᵥ x_cls)) t) =
        fun W_qk ↦ ∑ j : Fin d, X t j * ∑ l : Fin d, W_qk l j * x_cls l := by
      ext W_qk; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    refine continuous_finset_sum_local Finset.univ fun j _ ↦ continuous_const.mul ?_
    exact continuous_finset_sum_local Finset.univ fun l _ ↦
      (continuous_id.matrix_elem l j).mul continuous_const
  have hsoft : ∀ t : Fin T,
      Continuous (fun W_qk : Matrix (Fin d) (Fin d) ℝ ↦
        Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)) t) := fun t ↦ by
    have heq : (fun W_qk : Matrix (Fin d) (Fin d) ℝ ↦
        Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)) t) =
        fun W_qk ↦ Real.exp ((X *ᵥ (W_qkᵀ *ᵥ x_cls)) t) /
          ∑ s : Fin T, Real.exp ((X *ᵥ (W_qkᵀ *ᵥ x_cls)) s) := by
      ext W_qk; exact Finset.softmax_apply _ _ _
    rw [heq]
    exact Continuous.div (Real.continuous_exp.comp (hlin_qk t))
      (continuous_finset_sum_local Finset.univ fun s _ ↦ Real.continuous_exp.comp (hlin_qk s))
      (fun _ ↦ ne_of_gt (Finset.sum_pos (fun s _ ↦ Real.exp_pos _) hne))
  have hu : ∀ j : Fin d,
      Continuous (fun W_qk : Matrix (Fin d) (Fin d) ℝ ↦
        (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls))) j) := fun j ↦ by
    have heq : (fun W_qk : Matrix (Fin d) (Fin d) ℝ ↦
        (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls))) j) =
        fun W_qk ↦ ∑ t : Fin T, X t j * Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)) t := by
      ext W_qk; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact continuous_finset_sum_local Finset.univ fun t _ ↦ continuous_const.mul (hsoft t)
  have hq : ∀ r : Fin k,
      Continuous (fun p : Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
        σ ((p.1ᵀ *ᵥ (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (p.2ᵀ *ᵥ x_cls)))) r)) := fun r ↦ by
    refine hσ_cont.comp ?_
    have heq : (fun p : Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
        (p.1ᵀ *ᵥ (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (p.2ᵀ *ᵥ x_cls)))) r) =
        fun p ↦ ∑ j : Fin d,
          p.1 j r * (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (p.2ᵀ *ᵥ x_cls))) j := by
      ext p; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact continuous_finset_sum_local Finset.univ fun j _ ↦
      (continuous_fst.matrix_elem j r).mul ((hu j).comp continuous_snd)
  have hy : ∀ j : Fin d,
      Continuous (fun q : Matrix (Fin k) (Fin d) ℝ ×
        Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
        clsRepresentation σ q.1 q.2.1 q.2.2 x_cls X j) := fun j ↦ by
    have heq : (fun q : Matrix (Fin k) (Fin d) ℝ ×
        Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
        clsRepresentation σ q.1 q.2.1 q.2.2 x_cls X j) =
        fun q ↦ ∑ r : Fin k, q.1 r j *
          σ ((q.2.1ᵀ *ᵥ (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (q.2.2ᵀ *ᵥ x_cls)))) r) := by
      ext q; simp [clsRepresentation_def, Matrix.mulVec, dotProduct]
    rw [heq]
    exact continuous_finset_sum_local Finset.univ fun r _ ↦
      (continuous_fst.matrix_elem r j).mul ((hq r).comp continuous_snd)
  have heq : (fun θ : (Fin d → ℝ) × Matrix (Fin k) (Fin d) ℝ ×
      Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin d) ℝ ↦
      clsScalarOutput σ θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 x_cls X) =
      fun θ ↦ ∑ j : Fin d, θ.1 j * clsRepresentation σ θ.2.1 θ.2.2.1 θ.2.2.2 x_cls X j := by
    ext θ; simp [clsScalarOutput_def, dotProduct]
  rw [heq]
  exact continuous_finset_sum_local Finset.univ fun j _ ↦
    ((continuous_apply j).comp continuous_fst).mul ((hy j).comp continuous_snd)

private lemma continuous_clsScalarOutput_X {T d k : ℕ} (hT : 0 < T)
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ)
    (w : Fin d → ℝ) (W_c : Matrix (Fin k) (Fin d) ℝ)
    (W_v : Matrix (Fin d) (Fin k) ℝ) (W_qk : Matrix (Fin d) (Fin d) ℝ)
    (x_cls : Fin d → ℝ) :
    Continuous (fun X : Matrix (Fin T) (Fin d) ℝ ↦
      clsScalarOutput σ w W_c W_v W_qk x_cls X) := by
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  have hlin : ∀ t : Fin T, Continuous (fun X : Matrix (Fin T) (Fin d) ℝ ↦
      (X *ᵥ (W_qkᵀ *ᵥ x_cls)) t) := fun t ↦ by
    have heq : (fun X : Matrix (Fin T) (Fin d) ℝ ↦ (X *ᵥ (W_qkᵀ *ᵥ x_cls)) t) =
        fun X ↦ ∑ j : Fin d, X t j * (W_qkᵀ *ᵥ x_cls) j := by
      ext X; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact continuous_finset_sum_local Finset.univ fun j _ ↦
      (continuous_id.matrix_elem t j).mul continuous_const
  have hsoft : ∀ t : Fin T, Continuous (fun X : Matrix (Fin T) (Fin d) ℝ ↦
      Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)) t) := fun t ↦ by
    have heq : (fun X : Matrix (Fin T) (Fin d) ℝ ↦
        Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)) t) =
        fun X ↦ Real.exp ((X *ᵥ (W_qkᵀ *ᵥ x_cls)) t) /
          ∑ s : Fin T, Real.exp ((X *ᵥ (W_qkᵀ *ᵥ x_cls)) s) := by
      ext X; exact Finset.softmax_apply _ _ _
    rw [heq]
    exact Continuous.div (Real.continuous_exp.comp (hlin t))
      (continuous_finset_sum_local Finset.univ fun s _ ↦ Real.continuous_exp.comp (hlin s))
      (fun _ ↦ ne_of_gt (Finset.sum_pos (fun s _ ↦ Real.exp_pos _) hne))
  have hu : ∀ j : Fin d, Continuous (fun X : Matrix (Fin T) (Fin d) ℝ ↦
      (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls))) j) := fun j ↦ by
    have heq : (fun X : Matrix (Fin T) (Fin d) ℝ ↦
        (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls))) j) =
        fun X ↦ ∑ t : Fin T, X t j * Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)) t := by
      ext X; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact continuous_finset_sum_local Finset.univ fun t _ ↦
      (continuous_id.matrix_elem t j).mul (hsoft t)
  have hq : ∀ r : Fin k, Continuous (fun X : Matrix (Fin T) (Fin d) ℝ ↦
      σ ((W_vᵀ *ᵥ (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)))) r)) := fun r ↦ by
    refine hσ_cont.comp ?_
    have heq : (fun X : Matrix (Fin T) (Fin d) ℝ ↦
        (W_vᵀ *ᵥ (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)))) r) =
        fun X ↦ ∑ j : Fin d, W_v j r *
          (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls))) j := by
      ext X; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact continuous_finset_sum_local Finset.univ fun j _ ↦ continuous_const.mul (hu j)
  have hy : ∀ j : Fin d, Continuous (fun X : Matrix (Fin T) (Fin d) ℝ ↦
      clsRepresentation σ W_c W_v W_qk x_cls X j) := fun j ↦ by
    have heq : (fun X : Matrix (Fin T) (Fin d) ℝ ↦
        clsRepresentation σ W_c W_v W_qk x_cls X j) =
        fun X ↦ ∑ r : Fin k, W_c r j *
          σ ((W_vᵀ *ᵥ (Xᵀ *ᵥ Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls)))) r) := by
      ext X; simp [clsRepresentation_def, Matrix.mulVec, dotProduct]
    rw [heq]
    exact continuous_finset_sum_local Finset.univ fun r _ ↦ continuous_const.mul (hq r)
  have heq : (fun X : Matrix (Fin T) (Fin d) ℝ ↦ clsScalarOutput σ w W_c W_v W_qk x_cls X) =
      fun X ↦ ∑ j : Fin d, w j * clsRepresentation σ W_c W_v W_qk x_cls X j := by
    ext X; simp [clsScalarOutput_def, dotProduct]
  rw [heq]
  exact continuous_finset_sum_local Finset.univ fun j _ ↦ continuous_const.mul (hy j)

private lemma mul_iSup_rad_sum_eq_sSup_range {ι : Type*} [Nonempty ι] {n : ℕ} (hn : 0 < n)
    (u : Fin n → ι → ℝ) {M : ℝ} (hu : ∀ i : Fin n, ∀ θ : ι, |u i θ| ≤ M)
    (ε : Fin n → ℤˣ) :
    (n : ℝ)⁻¹ * (⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u i θ) =
      sSup (Set.range fun θ : ι ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u i θ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hb : BddAbove (Set.range fun θ : ι ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u i θ) :=
    ⟨(n : ℝ) * M, by
      rintro _ ⟨θ, rfl⟩
      calc ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u i θ
          ≤ ∑ i : Fin n, |((ε i : ℤ) : ℝ) * u i θ| :=
            (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦ by
            rcases Int.units_eq_one_or (ε i) with hs | hs <;> simp [hs, hu i θ]
        _ = (n : ℝ) * M := by simp⟩
  have hb_inv : BddAbove (Set.range fun θ : ι ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u i θ) :=
    ⟨(n : ℝ)⁻¹ * (⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u i θ), by
      rintro _ ⟨θ, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_ciSup hb θ) hinv_pos.le⟩
  rw [← iSup]
  refine le_antisymm ?_
    (ciSup_le fun θ ↦ mul_le_mul_of_nonneg_left (le_ciSup hb θ) hinv_pos.le)
  rw [← le_div_iff₀' hinv_pos]
  refine ciSup_le fun θ ↦ ?_
  rw [le_div_iff₀' hinv_pos]
  exact le_ciSup hb_inv θ

private lemma loss_rademacher_le_mul_rademacher {X Y P : Type*} [Nonempty P]
    {n : ℕ} (hn : 0 < n) (φ : P → X → ℝ) (ℓ : ℝ → Y → ℝ)
    {c_φ c_ℓ L_ℓ : ℝ} (hL_ℓ : 0 ≤ L_ℓ)
    (hℓ_bdd : ∀ (u : ℝ) (y : Y), |ℓ u y| ≤ c_ℓ)
    (hℓ_lip : ∀ (u₁ u₂ : ℝ) (y : Y), |ℓ u₁ y - ℓ u₂ y| ≤ L_ℓ * |u₁ - u₂|)
    (S : Fin n → X × Y)
    (hφ_bdd : ∀ (i : Fin n) (θ : P), |φ θ (S i).1| ≤ c_φ) :
    paperEmpiricalRademacher
      {g : X × Y → ℝ | ∃ f ∈ Set.range φ, g = fun z ↦ ℓ (f z.1) z.2} S ≤
      L_ℓ * paperEmpiricalRademacher (Set.range φ) (fun i ↦ (S i).1) := by
  let a : Fin n → P → ℝ := fun i θ ↦ φ θ (S i).1
  let b : Fin n → P → ℝ := fun i θ ↦ ℓ (a i θ) (S i).2
  let M : ℝ := max c_φ c_ℓ
  have ha_bdd : ∀ (i : Fin n) (θ : P), |a i θ| ≤ M := fun i θ ↦
    (hφ_bdd i θ).trans (le_max_left _ _)
  have hb_bdd : ∀ (i : Fin n) (θ : P), |b i θ| ≤ M := fun i θ ↦
    (hℓ_bdd (a i θ) (S i).2).trans (le_max_right _ _)
  have htal := talagrand_rademacher_contraction hL_ℓ a b
    ⟨M, fun i θ ↦ ⟨ha_bdd i θ, hb_bdd i θ⟩⟩
    (fun i θ₁ θ₂ ↦ hℓ_lip (a i θ₁) (a i θ₂) (S i).2)
  have hLHS : paperEmpiricalRademacher
      {g : X × Y → ℝ | ∃ f ∈ Set.range φ, g = fun z ↦ ℓ (f z.1) z.2} S =
      𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ θ : P, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i θ := by
    rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def,
      expect_fin_units_classical]
    simp_rw [Fintype.card_fin]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    rw [mul_iSup_rad_sum_eq_sSup_range hn b hb_bdd ε]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, b, a]
    exact ⟨by rintro ⟨_, ⟨_, ⟨θ, rfl⟩, rfl⟩, rfl⟩; exact ⟨θ, rfl⟩,
      by rintro ⟨θ, rfl⟩; exact ⟨fun z ↦ ℓ (φ θ z.1) z.2, ⟨φ θ, ⟨θ, rfl⟩, rfl⟩, rfl⟩⟩
  have hRHS : paperEmpiricalRademacher (Set.range φ) (fun i ↦ (S i).1) =
      𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ θ : P, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i θ := by
    rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def,
      expect_fin_units_classical]
    simp_rw [Fintype.card_fin]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    rw [mul_iSup_rad_sum_eq_sSup_range hn a ha_bdd ε]
    congr 1
    rw [← Set.range_comp]
    rfl
  rw [hLHS, hRHS]
  exact htal

end Helpers

/-! ### 2. End-to-End PAC Generalization Bounds for `[CLS]` Transformers -/

section EndToEndPACBounds

/-- **End-to-end PAC generalization gap bound for single-layer single-head `[CLS]`
Transformers**: combines `rademacher_generalization_bound_of_separable` (via the separable
parameter subtype) with `thm_main` to bound the uniform generalization gap
with probability at least $1 - \delta$ without any external measurability callbacks. -/
theorem transformer_pac_generalization_bound {T d k n : ℕ}
    (hT : 0 < T) (hd : 0 < d) (hn : 0 < n)
    [MeasurableSpace (Matrix (Fin T) (Fin d) ℝ)] [BorelSpace (Matrix (Fin T) (Fin d) ℝ)]
    (μ : Measure (Matrix (Fin T) (Fin d) ℝ)) [IsProbabilityMeasure μ]
    {Bw BWc BWv L_σ Bx a b q ε₀ δ : ℝ}
    (hBw : 0 < Bw) (hBWc : 0 < BWc) (hBWv : 0 < BWv) (hL : 0 < L_σ) (hBx : 0 < Bx)
    (ha : 0 ≤ a) (hb : a = 0 ∨ Bx ^ 2 ≤ b) (hq : 0 ≤ q) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ Bx / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (σ : ℝ → ℝ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0)
    (𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ)) (h𝒲_ne : 𝒲_qk.Nonempty)
    (x_cls : Fin d → ℝ)
    (hμ : ∀ᵐ X ∂μ, rowL1LInfNorm X ≤ Bx)
    (hfin : ∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
          ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) < ⊤)
    (hcov : ∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      Real.log (empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
          ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
        min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2))
    (hcut : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) :
    let ℱ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
    let c : ℝ := Bw * BWc * L_σ * BWv * Bx
    let radBound : ℝ :=
      (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
        (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
          Real.sqrt (a * Real.log 4) *
            ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
        q * Real.log (Bx / ε₀)) +
      12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) / Real.sqrt (n : ℝ)
    (Measure.pi (fun _ : Fin n ↦ μ)).real
      {S : Fin n → Matrix (Fin T) (Fin d) ℝ |
        2 * radBound + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
          sSup ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
            |(∫ X, f X ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)} ≤ δ := by
  have : SecondCountableTopology (Matrix (Fin k) (Fin d) ℝ) := secondCountableMatrix
  have : SecondCountableTopology (Matrix (Fin d) (Fin k) ℝ) := secondCountableMatrix
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) := secondCountableMatrix
  have : FirstCountableTopology (Matrix (Fin k) (Fin d) ℝ) := firstCountableMatrix
  have : FirstCountableTopology (Matrix (Fin d) (Fin k) ℝ) := firstCountableMatrix
  have : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) := firstCountableMatrix
  dsimp only
  let ℱ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
  let c : ℝ := Bw * BWc * L_σ * BWv * Bx
  let radBound : ℝ :=
    (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
      (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
        Real.sqrt (a * Real.log 4) *
          ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
      q * Real.log (Bx / ε₀)) +
    12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) / Real.sqrt (n : ℝ)
  let S₀ : Set (Matrix (Fin T) (Fin d) ℝ) := {X | rowL1LInfNorm X ≤ Bx}
  have hS₀_meas : MeasurableSet S₀ := measurableSet_rowL1LInfNorm_le hBx.le
  let μ₀ : Measure S₀ := μ.comap Subtype.val
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    rw [comap_subtype_coe_apply hS₀_meas μ Set.univ, Set.image_univ, Subtype.range_coe]
    exact (prob_compl_eq_zero_iff hS₀_meas).mp (ae_iff.mp hμ)⟩
  have hmap₀ : μ₀.map Subtype.val = μ :=
    (map_comap_subtype_coe hS₀_meas μ).trans (Measure.restrict_eq_self_of_ae_mem hμ)
  have hemb : MeasurableEmbedding (Subtype.val : S₀ → Matrix (Fin T) (Fin d) ℝ) :=
    MeasurableEmbedding.subtype_coe hS₀_meas
  let Param := {θ : (Fin d → ℝ) × Matrix (Fin k) (Fin d) ℝ ×
    Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin d) ℝ //
    vecL1Norm θ.1 ≤ Bw ∧ rowL1LInfNorm θ.2.1ᵀ ≤ BWc ∧
      rowL1LInfNorm θ.2.2.1ᵀ ≤ BWv ∧ θ.2.2.2 ∈ 𝒲_qk}
  have : SecondCountableTopology Param :=
    (Topology.IsInducing.subtypeVal (t := {θ : (Fin d → ℝ) × Matrix (Fin k) (Fin d) ℝ ×
      Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin d) ℝ |
      vecL1Norm θ.1 ≤ Bw ∧ rowL1LInfNorm θ.2.1ᵀ ≤ BWc ∧
        rowL1LInfNorm θ.2.2.1ᵀ ≤ BWv ∧ θ.2.2.2 ∈ 𝒲_qk})).secondCountableTopology
  have : TopologicalSpace.SeparableSpace Param :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  have : FirstCountableTopology Param :=
    TopologicalSpace.SecondCountableTopology.to_firstCountableTopology Param
  let φ_full : Param → Matrix (Fin T) (Fin d) ℝ → ℝ := fun θ X ↦
    clsScalarOutput σ θ.1.1 θ.1.2.1 θ.1.2.2.1 θ.1.2.2.2 x_cls X
  let φ : Param → S₀ → ℝ := fun θ X ↦ φ_full θ X.1
  have hσ_cont : Continuous σ := continuous_of_abs_sub_le_mul hL.le hσ
  have hφ_full_cont_X : ∀ θ : Param, Continuous (φ_full θ) := fun θ ↦
    continuous_clsScalarOutput_X hT hσ_cont θ.1.1 θ.1.2.1 θ.1.2.2.1 θ.1.2.2.2 x_cls
  have hφ_meas : ∀ θ : Param, Measurable (φ θ) := fun θ ↦
    (hφ_full_cont_X θ).measurable.comp measurable_subtype_coe
  have hφ_cont : ∀ X : S₀, Continuous (fun θ : Param ↦ φ θ X) := fun X ↦
    (continuous_clsScalarOutput_param hT hσ_cont x_cls X.1).comp continuous_subtype_val
  have hφ_bdd : ∀ θ : Param, ∀ X : S₀, |φ θ X| ≤ c := fun θ X ↦
    abs_clsScalarOutput_le hT θ.2.1 θ.2.2.1 θ.2.2.2.1 X.2 hL.le hσ hσ0
  have hrange_full : Set.range φ_full = ℱ := by
    ext f
    simp only [Set.mem_range, ℱ, singleHeadTransformerClass_def, φ_full]
    exact ⟨by
      rintro ⟨⟨⟨w, W_c, W_v, W_qk⟩, hw, hWc, hWv, hWqk⟩, rfl⟩
      exact ⟨w, W_c, W_v, W_qk, hw, hWc, hWv, hWqk, rfl⟩,
      by
      rintro ⟨w, W_c, W_v, W_qk, hw, hWc, hWv, hWqk, rfl⟩
      exact ⟨⟨(w, W_c, W_v, W_qk), hw, hWc, hWv, hWqk⟩, rfl⟩⟩
  have hsep_bound := rademacher_generalization_bound_of_separable μ₀ hn
    (by positivity : 0 ≤ c) hδ0 hδ1 φ hφ_meas hφ_cont hφ_bdd
  let lift : (Fin n → S₀) → (Fin n → Matrix (Fin T) (Fin d) ℝ) := fun S i ↦ (S i).1
  have hpi_map : (Measure.pi fun _ : Fin n ↦ μ₀).map lift = Measure.pi fun _ : Fin n ↦ μ := by
    dsimp only [lift]
    rw [Measure.pi_map_pi (fun _ ↦ measurable_subtype_coe.aemeasurable)]
    simp_rw [hmap₀]
  have hint_eq : ∀ θ : Param, ∫ X : S₀, φ θ X ∂μ₀ = ∫ X, φ_full θ X ∂μ := fun θ ↦ by
    rw [← hmap₀, hemb.integral_map]
  have hrad_lift : ∀ S : Fin n → S₀,
      paperEmpiricalRademacher ℱ (lift S) = paperEmpiricalRademacher (Set.range φ) S := fun S ↦ by
    rw [paperEmpiricalRademacher_def, paperEmpiricalRademacher_def,
      ProbabilityTheory.empiricalRademacherComplexity_def,
      ProbabilityTheory.empiricalRademacherComplexity_def]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    congr 1
    rw [← hrange_full, ← Set.range_comp, ← Set.range_comp]
    rfl
  have hsup_lift : ∀ S : Fin n → S₀,
      sSup ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
        |(∫ X, f X ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (lift S i)|) '' ℱ) =
      sSup ((fun g : S₀ → ℝ ↦
        |(∫ X : S₀, g X ∂μ₀) - (n : ℝ)⁻¹ * ∑ i : Fin n, g (S i)|) '' Set.range φ) := fun S ↦ by
    congr 1
    rw [← hrange_full, ← Set.range_comp, ← Set.range_comp]
    ext y
    simp only [Set.mem_range, Function.comp_apply, hint_eq]
    rfl
  have hmeas_evt : MeasurableSet
      {S : Fin n → Matrix (Fin T) (Fin d) ℝ |
        2 * radBound + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
          sSup ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
            |(∫ X, f X ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)} := by
    obtain ⟨W_qk0, hW_qk0⟩ := h𝒲_ne
    have hparam_ne : Nonempty Param := ⟨⟨(0, 0, 0, W_qk0),
      by rw [vecL1Norm_def]; simp [hBw.le],
      by rw [Matrix.transpose_zero, rowL1LInfNorm_zero]; exact hBWc.le,
      by rw [Matrix.transpose_zero, rowL1LInfNorm_zero]; exact hBWv.le,
      hW_qk0⟩⟩
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense Param
    have h_int_cont : Continuous (fun θ : Param ↦ ∫ X : S₀, φ θ X ∂μ₀) :=
      MeasureTheory.continuous_of_dominated
        (fun θ ↦ (hφ_meas θ).aestronglyMeasurable)
        (fun θ ↦ ae_of_all μ₀ fun X ↦ (Real.norm_eq_abs _).trans_le (hφ_bdd θ X))
        (integrable_const c) (ae_of_all μ₀ hφ_cont)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmeas_sup := measurable_sSup_range_of_dense_local hD_dense.nonempty hD_cnt hD_dense
      (fun (θ : Param) (S : Fin n → Matrix (Fin T) (Fin d) ℝ) ↦
        |(∫ X : S₀, φ θ X ∂μ₀) - (n : ℝ)⁻¹ * ∑ i : Fin n, φ_full θ (S i)|)
      (fun S ↦ (h_int_cont.sub ((continuous_finset_sum_local Finset.univ fun i _ ↦
        (continuous_clsScalarOutput_param hT hσ_cont x_cls (S i)).comp
          continuous_subtype_val).const_mul _)).abs)
      (fun θ ↦ continuous_abs.measurable.comp (measurable_const.sub
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          (hφ_full_cont_X θ).measurable.comp (measurable_pi_apply i)).const_mul _)))
      (fun S ↦ by
        let M_S : ℝ := ∑ i : Fin n, rowL1LInfNorm (S i)
        have hMS : ∀ i : Fin n, rowL1LInfNorm (S i) ≤ M_S := fun i ↦
          Finset.single_le_sum (fun j _ ↦ rowL1LInfNorm_nonneg (S j)) (Finset.mem_univ i)
        refine ⟨c + Bw * BWc * L_σ * BWv * M_S, fun θ ↦ ?_⟩
        have hint_bd : |∫ X : S₀, φ θ X ∂μ₀| ≤ c := by
          have hint_θ := Integrable.of_bound (hφ_meas θ).aestronglyMeasurable c
            (ae_of_all μ₀ fun X ↦ (Real.norm_eq_abs _).trans_le (hφ_bdd θ X))
          calc |∫ X : S₀, φ θ X ∂μ₀| ≤ ∫ X : S₀, |φ θ X| ∂μ₀ := by
                simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (φ θ)
            _ ≤ ∫ _X : S₀, c ∂μ₀ := integral_mono hint_θ.abs (integrable_const c) (hφ_bdd θ)
            _ = c := by simp
        have hmean_bd :
            |(n : ℝ)⁻¹ * ∑ i : Fin n, φ_full θ (S i)| ≤ Bw * BWc * L_σ * BWv * M_S := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          calc (n : ℝ)⁻¹ * |∑ i : Fin n, φ_full θ (S i)|
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |φ_full θ (S i)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                  (inv_nonneg.mpr hn_pos.le)
            _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (Bw * BWc * L_σ * BWv * M_S) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                  abs_clsScalarOutput_le hT θ.2.1 θ.2.2.1 θ.2.2.2.1 (hMS i) hL.le hσ hσ0)
                  (inv_nonneg.mpr hn_pos.le)
            _ = Bw * BWc * L_σ * BWv * M_S := by simp [hn_pos.ne']
        linarith [abs_sub (∫ X : S₀, φ θ X ∂μ₀) ((n : ℝ)⁻¹ * ∑ i, φ_full θ (S i))])
    have heq_sup : (fun S : Fin n → Matrix (Fin T) (Fin d) ℝ ↦
        sSup ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
          |(∫ X, f X ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)) =
        fun S : Fin n → Matrix (Fin T) (Fin d) ℝ ↦
          sSup (Set.range fun θ : Param ↦
            |(∫ X : S₀, φ θ X ∂μ₀) - (n : ℝ)⁻¹ * ∑ i : Fin n, φ_full θ (S i)|) := by
      ext S
      rw [← hrange_full, ← Set.range_comp]
      congr 1
      ext y
      simp [hint_eq]
    have hset_eq :
        {S : Fin n → Matrix (Fin T) (Fin d) ℝ |
          2 * radBound + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
            sSup ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
              |(∫ X, f X ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)} =
        {S : Fin n → Matrix (Fin T) (Fin d) ℝ |
          2 * radBound + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
            sSup (Set.range fun θ : Param ↦
              |(∫ X : S₀, φ θ X ∂μ₀) - (n : ℝ)⁻¹ * ∑ i : Fin n, φ_full θ (S i)|)} := by
      ext S
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, congrFun heq_sup S]
    rw [hset_eq]
    exact measurableSet_lt measurable_const hmeas_sup
  have hlift_meas : Measurable lift :=
    Measurable.of_eval fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)
  have hpre_sub : lift ⁻¹'
      {S : Fin n → Matrix (Fin T) (Fin d) ℝ |
        2 * radBound + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
          sSup ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
            |(∫ X, f X ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)} ⊆
      {S : Fin n → S₀ |
        2 * paperEmpiricalRademacher (Set.range φ) S +
          4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
        sSup ((fun g : S₀ → ℝ ↦
          |(∫ X : S₀, g X ∂μ₀) - (n : ℝ)⁻¹ * ∑ i : Fin n, g (S i)|) '' Set.range φ)} := by
    intro S hS
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hS ⊢
    rw [← hsup_lift S, ← hrad_lift S]
    have hrad_le : paperEmpiricalRademacher ℱ (lift S) ≤ radBound :=
      thm_main (k := k) hT hd hn hBw hBWc hBWv hL hBx ha hb hq hε₀_pos hε₀_le
        σ hσ hσ0 𝒲_qk h𝒲_ne x_cls (lift S) (fun i ↦ (S i).2) hfin hcov hcut
    linarith
  rw [← hpi_map, measureReal_def, Measure.map_apply hlift_meas hmeas_evt]
  exact (measureReal_mono hpre_sub).trans hsep_bound

/-- **End-to-end supervised loss-composed PAC generalization bound for single-layer single-head
`[CLS]` Transformers**: combines `rademacher_loss_generalization_bound_of_separable`,
`talagrand_rademacher_contraction`, and `thm_main` to bound the uniform supervised risk-to-empirical
risk deviation under any bounded $L_\ell$-Lipschitz loss $\ell : \mathbb{R} \to Y \to \mathbb{R}$
with probability at least $1 - \delta$ over $S \sim \mathcal{D}^n$. -/
theorem transformer_loss_pac_generalization_bound {T d k n : ℕ}
    (hT : 0 < T) (hd : 0 < d) (hn : 0 < n)
    [MeasurableSpace (Matrix (Fin T) (Fin d) ℝ)] [BorelSpace (Matrix (Fin T) (Fin d) ℝ)]
    {Y : Type*} [MeasurableSpace Y]
    (𝒟 : Measure (Matrix (Fin T) (Fin d) ℝ × Y)) [IsProbabilityMeasure 𝒟]
    {Bw BWc BWv L_σ Bx a b q ε₀ c L_ℓ δ : ℝ}
    (hBw : 0 < Bw) (hBWc : 0 < BWc) (hBWv : 0 < BWv) (hL : 0 < L_σ) (hBx : 0 < Bx)
    (ha : 0 ≤ a) (hb : a = 0 ∨ Bx ^ 2 ≤ b) (hq : 0 ≤ q) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ Bx / 2)
    (hc : 0 ≤ c) (hL_ℓ : 0 ≤ L_ℓ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (σ : ℝ → ℝ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0)
    (𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ)) (h𝒲_ne : 𝒲_qk.Nonempty)
    (x_cls : Fin d → ℝ)
    (h𝒟 : ∀ᵐ z ∂𝒟, rowL1LInfNorm z.1 ≤ Bx)
    (ℓ : ℝ → Y → ℝ) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hℓ_bdd : ∀ (u : ℝ) (y : Y), |ℓ u y| ≤ c)
    (hℓ_lip : ∀ (u₁ u₂ : ℝ) (y : Y), |ℓ u₁ y - ℓ u₂ y| ≤ L_ℓ * |u₁ - u₂|)
    (hfin : ∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
          ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) < ⊤)
    (hcov : ∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
      Real.log (empSupCoveringNumber
        {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
          ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
        (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
        min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2))
    (hcut : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) :
    let ℱ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
    let radBound : ℝ :=
      (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
        (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
          Real.sqrt (a * Real.log 4) *
            ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
        q * Real.log (Bx / ε₀)) +
      12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) / Real.sqrt (n : ℝ)
    (Measure.pi (fun _ : Fin n ↦ 𝒟)).real
      {S : Fin n → Matrix (Fin T) (Fin d) ℝ × Y |
        2 * (L_ℓ * radBound) + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
          sSup ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
            |(∫ z, ℓ (f z.1) z.2 ∂𝒟) -
              (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f (S i).1) (S i).2|) '' ℱ)} ≤ δ := by
  have : SecondCountableTopology (Matrix (Fin k) (Fin d) ℝ) := secondCountableMatrix
  have : SecondCountableTopology (Matrix (Fin d) (Fin k) ℝ) := secondCountableMatrix
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) := secondCountableMatrix
  have : FirstCountableTopology (Matrix (Fin k) (Fin d) ℝ) := firstCountableMatrix
  have : FirstCountableTopology (Matrix (Fin d) (Fin k) ℝ) := firstCountableMatrix
  have : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) := firstCountableMatrix
  dsimp only
  let ℱ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
  let radBound : ℝ :=
    (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
      (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
        Real.sqrt (a * Real.log 4) *
          ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
      q * Real.log (Bx / ε₀)) +
    12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) / Real.sqrt (n : ℝ)
  let π𝒟 : Measure (Fin n → Matrix (Fin T) (Fin d) ℝ × Y) := Measure.pi fun _ : Fin n ↦ 𝒟
  let Param := {θ : (Fin d → ℝ) × Matrix (Fin k) (Fin d) ℝ ×
    Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin d) ℝ //
    vecL1Norm θ.1 ≤ Bw ∧ rowL1LInfNorm θ.2.1ᵀ ≤ BWc ∧
      rowL1LInfNorm θ.2.2.1ᵀ ≤ BWv ∧ θ.2.2.2 ∈ 𝒲_qk}
  have : SecondCountableTopology Param :=
    (Topology.IsInducing.subtypeVal (t := {θ : (Fin d → ℝ) × Matrix (Fin k) (Fin d) ℝ ×
      Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin d) ℝ |
      vecL1Norm θ.1 ≤ Bw ∧ rowL1LInfNorm θ.2.1ᵀ ≤ BWc ∧
        rowL1LInfNorm θ.2.2.1ᵀ ≤ BWv ∧ θ.2.2.2 ∈ 𝒲_qk})).secondCountableTopology
  have : TopologicalSpace.SeparableSpace Param :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  have : FirstCountableTopology Param :=
    TopologicalSpace.SecondCountableTopology.to_firstCountableTopology Param
  obtain ⟨W_qk0, hW_qk0⟩ := h𝒲_ne
  have hparam_ne : Nonempty Param := ⟨⟨(0, 0, 0, W_qk0),
    by rw [vecL1Norm_def]; simp [hBw.le],
    by rw [Matrix.transpose_zero, rowL1LInfNorm_zero]; exact hBWc.le,
    by rw [Matrix.transpose_zero, rowL1LInfNorm_zero]; exact hBWv.le,
    hW_qk0⟩⟩
  let φ_full : Param → Matrix (Fin T) (Fin d) ℝ → ℝ := fun θ X ↦
    clsScalarOutput σ θ.1.1 θ.1.2.1 θ.1.2.2.1 θ.1.2.2.2 x_cls X
  have hrange_full : Set.range φ_full = ℱ := by
    ext f
    simp only [Set.mem_range, ℱ, singleHeadTransformerClass_def, φ_full]
    exact ⟨by
      rintro ⟨⟨⟨w, W_c, W_v, W_qk⟩, hw, hWc, hWv, hWqk⟩, rfl⟩
      exact ⟨w, W_c, W_v, W_qk, hw, hWc, hWv, hWqk, rfl⟩,
      by
      rintro ⟨w, W_c, W_v, W_qk, hw, hWc, hWv, hWqk, rfl⟩
      exact ⟨⟨(w, W_c, W_v, W_qk), hw, hWc, hWv, hWqk⟩, rfl⟩⟩
  have hσ_cont : Continuous σ := continuous_of_abs_sub_le_mul hL.le hσ
  have hℓφ_meas : ∀ θ : Param,
      Measurable (fun z : Matrix (Fin T) (Fin d) ℝ × Y ↦ ℓ (φ_full θ z.1) z.2) := fun θ ↦ by
    have hφ_X : Measurable (φ_full θ) :=
      (continuous_clsScalarOutput_X hT hσ_cont
        θ.1.1 θ.1.2.1 θ.1.2.2.1 θ.1.2.2.2 x_cls).measurable
    exact hℓ_meas.comp ((hφ_X.comp measurable_fst).prodMk measurable_snd)
  have hℓφ_cont : ∀ z : Matrix (Fin T) (Fin d) ℝ × Y,
      Continuous (fun θ : Param ↦ ℓ (φ_full θ z.1) z.2) := fun z ↦ by
    have hℓ_u : Continuous (fun u : ℝ ↦ ℓ u z.2) :=
      continuous_of_abs_sub_le_mul hL_ℓ fun u₁ u₂ ↦ hℓ_lip u₁ u₂ z.2
    exact hℓ_u.comp ((continuous_clsScalarOutput_param hT hσ_cont x_cls z.1).comp
      continuous_subtype_val)
  have hsep_loss := rademacher_loss_generalization_bound_of_separable 𝒟 hn hc hδ0 hδ1
    φ_full ℓ hℓφ_meas hℓφ_cont hℓ_bdd
  let BadRad : Set (Fin n → Matrix (Fin T) (Fin d) ℝ × Y) :=
    {S | 2 * paperEmpiricalRademacher
        {g : Matrix (Fin T) (Fin d) ℝ × Y → ℝ | ∃ h ∈ Set.range φ_full,
          g = fun z ↦ ℓ (h z.1) z.2} S +
      4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
    sSup ((fun h : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
      |(∫ z, ℓ (h z.1) z.2 ∂𝒟) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (h (S i).1) (S i).2|) '' Set.range φ_full)}
  let Z₀ : Set (Matrix (Fin T) (Fin d) ℝ × Y) := {z | rowL1LInfNorm z.1 ≤ Bx}
  have hZ₀_meas : MeasurableSet Z₀ :=
    (measurableSet_rowL1LInfNorm_le hBx.le).preimage measurable_fst
  have hZ₀_compl_null : 𝒟 Z₀ᶜ = 0 := ae_iff.mp h𝒟
  let Good : Set (Fin n → Matrix (Fin T) (Fin d) ℝ × Y) :=
    {S | ∀ i : Fin n, rowL1LInfNorm (S i).1 ≤ Bx}
  have hGood_compl_null : π𝒟 Goodᶜ = 0 := by
    have heq_compl : Goodᶜ =
        ⋃ i : Fin n, (fun S : Fin n → Matrix (Fin T) (Fin d) ℝ × Y ↦ S i) ⁻¹' Z₀ᶜ := by
      ext S
      simp [Good, Z₀]
    rw [heq_compl]
    refine measure_iUnion_null fun i ↦ ?_
    rw [(measurePreserving_eval (fun _ : Fin n ↦ 𝒟) i).measure_preimage
      hZ₀_meas.compl.nullMeasurableSet]
    exact hZ₀_compl_null
  have hGood_compl_real : π𝒟.real Goodᶜ = 0 := by
    rw [measureReal_def, hGood_compl_null, ENNReal.toReal_zero]
  have hsub : {S : Fin n → Matrix (Fin T) (Fin d) ℝ × Y |
      2 * (L_ℓ * radBound) + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
        sSup ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
          |(∫ z, ℓ (f z.1) z.2 ∂𝒟) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f (S i).1) (S i).2|) '' ℱ)} ⊆
      BadRad ∪ Goodᶜ := by
    intro S hS
    by_cases hS_good : S ∈ Good
    · refine Or.inl ?_
      simp only [Set.mem_ofPred_eq] at hS
      simp only [BadRad, Set.mem_ofPred_eq]
      rw [hrange_full]
      have hcontr : paperEmpiricalRademacher
          {g : Matrix (Fin T) (Fin d) ℝ × Y → ℝ | ∃ f ∈ ℱ, g = fun z ↦ ℓ (f z.1) z.2} S ≤
          L_ℓ * paperEmpiricalRademacher ℱ (fun i ↦ (S i).1) := by
        rw [← hrange_full]
        exact loss_rademacher_le_mul_rademacher hn φ_full ℓ hL_ℓ hℓ_bdd hℓ_lip S
          fun i θ ↦ abs_clsScalarOutput_le hT θ.2.1 θ.2.2.1 θ.2.2.2.1
            (hS_good i) hL.le hσ hσ0
      have hrad_le : paperEmpiricalRademacher ℱ (fun i ↦ (S i).1) ≤ radBound :=
        thm_main (k := k) hT hd hn hBw hBWc hBWv hL hBx ha hb hq hε₀_pos hε₀_le
          σ hσ hσ0 𝒲_qk ⟨W_qk0, hW_qk0⟩ x_cls (fun i ↦ (S i).1) hS_good hfin hcov hcut
      have hmul_le : L_ℓ * paperEmpiricalRademacher ℱ (fun i ↦ (S i).1) ≤ L_ℓ * radBound :=
        mul_le_mul_of_nonneg_left hrad_le hL_ℓ
      linarith
    · exact Or.inr hS_good
  calc π𝒟.real {S : Fin n → Matrix (Fin T) (Fin d) ℝ × Y |
          2 * (L_ℓ * radBound) + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) <
            sSup ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
              |(∫ z, ℓ (f z.1) z.2 ∂𝒟) -
                (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f (S i).1) (S i).2|) '' ℱ)}
      ≤ π𝒟.real (BadRad ∪ Goodᶜ) := measureReal_mono hsub
    _ ≤ π𝒟.real BadRad + π𝒟.real Goodᶜ := measureReal_union_le BadRad Goodᶜ
    _ = π𝒟.real BadRad := by rw [hGood_compl_real, add_zero]
    _ ≤ δ := hsep_loss

private lemma cor_18_pac_setup {d r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d)
    {Bw Bx : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) :
    let a : ℝ := (r_w * d : ℝ) / 2
    let b : ℝ := max (64 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
    let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ Bx / 2 ∧
      0 < d ∧ 0 ≤ a ∧ (a = 0 ∨ Bx ^ 2 ≤ b) ∧ 0 ≤ q ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
      ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))), Module.finrank ℝ V = r_w →
      ∀ (x_cls : Fin d → ℝ), vecL1Norm x_cls ≤ Bx →
        let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := subspaceL21MatrixClass d d V Bw
        𝒲_qk.Nonempty ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
          empSupCoveringNumber
            {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
              ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
            (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
          Real.log (empSupCoveringNumber
            {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
              ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
            (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
            min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2)) := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (hrw.trans hrd)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let a : ℝ := (r_w * d : ℝ) / 2
  let b : ℝ := max (64 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
  let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
  have ha_pos : 0 < a := by
    dsimp only [a]
    have : (0 : ℝ) < r_w := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hrw)
    positivity
  have hb_pos : 0 < b := lt_of_lt_of_le (sq_pos_of_pos hBx) (le_max_right _ _)
  have hlog_pos : 0 < Real.log (2 * (d : ℝ) + 1) := Real.log_pos (by linarith)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hcut⟩ :=
    lem_small_epsilon_cutoff ha_pos hb_pos hq_pos (half_pos hBx)
  refine ⟨ε₀, hε₀_pos, hε₀_le, hd, ha_pos.le, Or.inr (le_max_right _ _), hq_pos.le,
    fun ε hε0 hε ↦ (hcut ε hε0 hε).le, fun V hr x_cls hx_cls ↦ ?_⟩
  let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := subspaceL21MatrixClass d d V Bw
  obtain ⟨hfin, hcov⟩ := cor_18_covering_hyp hrw hrd hBw hBx V hr x_cls hx_cls
  have h𝒲_ne : 𝒲_qk.Nonempty := ⟨0, by
    dsimp only [𝒲_qk]
    rw [subspaceL21MatrixClass_def]
    exact ⟨fun _ ↦ by
      have h0 : WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin d)) := rfl
      simp [h0], by rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]; exact hBw.le⟩⟩
  exact ⟨h𝒲_ne, hfin, hcov⟩

private lemma cor_18b_pac_setup {d r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d)
    {Bw Bx : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) :
    let a : ℝ := (r_w * (2 * d - r_w) : ℝ) / 2
    let b : ℝ := max (4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
    let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ Bx / 2 ∧
      0 < d ∧ 0 ≤ a ∧ (a = 0 ∨ Bx ^ 2 ≤ b) ∧ 0 ≤ q ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
      ∀ (x_cls : Fin d → ℝ), vecL1Norm x_cls ≤ Bx →
        let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := rankL21MatrixClass d d r_w Bw
        𝒲_qk.Nonempty ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
          empSupCoveringNumber
            {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
              ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
            (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ Bx / 2 →
          Real.log (empSupCoveringNumber
            {f : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) |
              ∃ W_qk ∈ 𝒲_qk, f = linearMapOfMatrix W_qkᵀ}
            (ε / (2 * Bx ^ 2)) (fun _ : Fin 1 ↦ x_cls) : ℝ≥0∞).toReal ≤
            min (a * Real.log (b / ε ^ 2)) (q ^ 2 / ε ^ 2)) := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (hrw.trans hrd)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let a : ℝ := (r_w * (2 * d - r_w) : ℝ) / 2
  let b : ℝ := max (4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
  let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
  have hdim_pos : (0 : ℝ) < 2 * (d : ℝ) - (r_w : ℝ) := by
    have : (r_w : ℝ) ≤ d := Nat.cast_le.mpr hrd
    linarith
  have ha_pos : 0 < a := by
    dsimp only [a]
    have : (0 : ℝ) < r_w := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hrw)
    positivity
  have hb_pos : 0 < b := lt_of_lt_of_le (sq_pos_of_pos hBx) (le_max_right _ _)
  have hlog_pos : 0 < Real.log (2 * (d : ℝ) + 1) := Real.log_pos (by linarith)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hcut⟩ :=
    lem_small_epsilon_cutoff ha_pos hb_pos hq_pos (half_pos hBx)
  refine ⟨ε₀, hε₀_pos, hε₀_le, hd, ha_pos.le, Or.inr (le_max_right _ _), hq_pos.le,
    fun ε hε0 hε ↦ (hcut ε hε0 hε).le, fun x_cls hx_cls ↦ ?_⟩
  let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := rankL21MatrixClass d d r_w Bw
  obtain ⟨hfin, hcov⟩ := cor_18b_covering_hyp hrw hrd hBw hBx x_cls hx_cls
  have h𝒲_ne : 𝒲_qk.Nonempty := ⟨0, by
    dsimp only [𝒲_qk]
    rw [rankL21MatrixClass_def]
    exact ⟨by simp, by rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]; exact hBw.le⟩⟩
  exact ⟨h𝒲_ne, hfin, hcov⟩

/-- **End-to-end PAC generalization bound for `cor_18` (subspace-constrained $(2,1)$
query-key weights)**: specializes `transformer_pac_generalization_bound` to
$\mathcal{W}_{QK} = \mathcal{W}^{(2,1)}(V_W, B_w)$ with $\dim V_W = r_w$, discharging all
covering-number and cutoff hypotheses via `cor_18_covering_hyp` and `lem_small_epsilon_cutoff`.
The threshold $\varepsilon_0 \in (0, B_x/2]$ depends solely on $(d, r_w, B_w, B_x)$ independently
of $T, k, n$, and the data distribution $\mu$. -/
theorem cor_18_pac_generalization_bound {d r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d)
    {Bw Bx : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ Bx / 2 ∧
      let a : ℝ := (r_w * d : ℝ) / 2
      let b : ℝ := max (64 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
      let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
      ∀ {T k n : ℕ}, 0 < T → 0 < n →
        ∀ [MeasurableSpace (Matrix (Fin T) (Fin d) ℝ)], [BorelSpace (Matrix (Fin T) (Fin d) ℝ)] →
        ∀ (μ : Measure (Matrix (Fin T) (Fin d) ℝ)), [IsProbabilityMeasure μ] →
        ∀ {BWc BWv L_σ δ : ℝ}, 0 < BWc → 0 < BWv → 0 < L_σ → 0 < δ → δ ≤ 1 →
        ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))), Module.finrank ℝ V = r_w →
        ∀ (σ : ℝ → ℝ), (∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) → σ 0 = 0 →
        ∀ (x_cls : Fin d → ℝ), vecL1Norm x_cls ≤ Bx →
        (∀ᵐ X ∂μ, rowL1LInfNorm X ≤ Bx) →
        let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := subspaceL21MatrixClass d d V Bw
        let ℱ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
        let c : ℝ := Bw * BWc * L_σ * BWv * Bx
        let radBound : ℝ := (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
          (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) + Real.sqrt (a * Real.log 4) *
            ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) + q * Real.log (Bx / ε₀)) +
          12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) / Real.sqrt (n : ℝ)
        (Measure.pi (fun _ : Fin n ↦ μ)).real {S : Fin n → Matrix (Fin T) (Fin d) ℝ |
          2 * radBound + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) < sSup
            ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
              |(∫ X, f X ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)} ≤ δ := by
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hd, ha, hb, hq, hcut, hsetup⟩ :=
    cor_18_pac_setup hrw hrd hBw hBx
  refine ⟨ε₀, hε₀_pos, hε₀_le, hcut,
    fun {T k n} hT hn _ _ μ _ {BWc BWv L_σ δ} hBWc hBWv hL hδ0 hδ1 V hr σ hσ hσ0
      x_cls hx_cls hμ ↦ ?_⟩
  obtain ⟨h𝒲_ne, hfin, hcov⟩ := hsetup V hr x_cls hx_cls
  exact transformer_pac_generalization_bound (k := k) hT hd hn μ hBw hBWc hBWv hL hBx
    ha hb hq hε₀_pos hε₀_le hδ0 hδ1 σ hσ hσ0 _ h𝒲_ne x_cls hμ hfin hcov hcut

/-- **End-to-end PAC generalization bound for `cor_18b` (matrix-rank $(2,1)$ query-key
weights)**: specializes `transformer_pac_generalization_bound` to
$\mathcal{W}_{QK} = \mathcal{W}_*^{(2,1)}(r_w, B_w)$ with $\mathrm{rank}(W) \le r_w$,
discharging all covering-number and cutoff hypotheses via `cor_18b_covering_hyp` and
`lem_small_epsilon_cutoff`. The threshold $\varepsilon_0 \in (0, B_x/2]$ depends solely on
$(d, r_w, B_w, B_x)$ independently of $T, k, n$, and the data distribution $\mu$. -/
theorem cor_18b_pac_generalization_bound {d r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d)
    {Bw Bx : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ Bx / 2 ∧
      let a : ℝ := (r_w * (2 * d - r_w) : ℝ) / 2
      let b : ℝ := max (4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
      let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
      ∀ {T k n : ℕ}, 0 < T → 0 < n →
        ∀ [MeasurableSpace (Matrix (Fin T) (Fin d) ℝ)], [BorelSpace (Matrix (Fin T) (Fin d) ℝ)] →
        ∀ (μ : Measure (Matrix (Fin T) (Fin d) ℝ)), [IsProbabilityMeasure μ] →
        ∀ {BWc BWv L_σ δ : ℝ}, 0 < BWc → 0 < BWv → 0 < L_σ → 0 < δ → δ ≤ 1 →
        ∀ (σ : ℝ → ℝ), (∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) → σ 0 = 0 →
        ∀ (x_cls : Fin d → ℝ), vecL1Norm x_cls ≤ Bx →
        (∀ᵐ X ∂μ, rowL1LInfNorm X ≤ Bx) →
        let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := rankL21MatrixClass d d r_w Bw
        let ℱ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
        let c : ℝ := Bw * BWc * L_σ * BWv * Bx
        let radBound : ℝ := (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
          (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) + Real.sqrt (a * Real.log 4) *
            ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) + q * Real.log (Bx / ε₀)) +
          12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) / Real.sqrt (n : ℝ)
        (Measure.pi (fun _ : Fin n ↦ μ)).real {S : Fin n → Matrix (Fin T) (Fin d) ℝ |
          2 * radBound + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) < sSup
            ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
              |(∫ X, f X ∂μ) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i)|) '' ℱ)} ≤ δ := by
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hd, ha, hb, hq, hcut, hsetup⟩ :=
    cor_18b_pac_setup hrw hrd hBw hBx
  refine ⟨ε₀, hε₀_pos, hε₀_le, hcut,
    fun {T k n} hT hn _ _ μ _ {BWc BWv L_σ δ} hBWc hBWv hL hδ0 hδ1 σ hσ hσ0
      x_cls hx_cls hμ ↦ ?_⟩
  obtain ⟨h𝒲_ne, hfin, hcov⟩ := hsetup x_cls hx_cls
  exact transformer_pac_generalization_bound (k := k) hT hd hn μ hBw hBWc hBWv hL hBx
    ha hb hq hε₀_pos hε₀_le hδ0 hδ1 σ hσ hσ0 _ h𝒲_ne x_cls hμ hfin hcov hcut

/-- **End-to-end supervised loss-composed PAC generalization bound for `cor_18`
(subspace-constrained $(2,1)$ query-key weights)**: specializes
`transformer_loss_pac_generalization_bound` to $\mathcal{W}_{QK} = \mathcal{W}^{(2,1)}(V_W, B_w)$
with $\dim V_W = r_w$, discharging all covering-number and cutoff hypotheses via
`cor_18_covering_hyp` and `lem_small_epsilon_cutoff`. The threshold $\varepsilon_0 \in (0, B_x/2]$
depends solely on $(d, r_w, B_w, B_x)$ independently of $T, k, n$, and the joint distribution
$\mathcal{D}$. -/
theorem cor_18_loss_pac_generalization_bound {d r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d)
    {Bw Bx : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ Bx / 2 ∧
      let a : ℝ := (r_w * d : ℝ) / 2
      let b : ℝ := max (64 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
      let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
      ∀ {T k n : ℕ}, 0 < T → 0 < n →
        ∀ [MeasurableSpace (Matrix (Fin T) (Fin d) ℝ)], [BorelSpace (Matrix (Fin T) (Fin d) ℝ)] →
        ∀ {Y : Type*} [MeasurableSpace Y]
          (𝒟 : Measure (Matrix (Fin T) (Fin d) ℝ × Y)), [IsProbabilityMeasure 𝒟] →
        ∀ {BWc BWv L_σ c L_ℓ δ : ℝ},
          0 < BWc → 0 < BWv → 0 < L_σ → 0 ≤ c → 0 ≤ L_ℓ → 0 < δ → δ ≤ 1 →
        ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))), Module.finrank ℝ V = r_w →
        ∀ (σ : ℝ → ℝ), (∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) → σ 0 = 0 →
        ∀ (x_cls : Fin d → ℝ), vecL1Norm x_cls ≤ Bx →
        (∀ᵐ z ∂𝒟, rowL1LInfNorm z.1 ≤ Bx) →
        ∀ (ℓ : ℝ → Y → ℝ), Measurable (Function.uncurry ℓ) →
          (∀ (u : ℝ) (y : Y), |ℓ u y| ≤ c) →
          (∀ (u₁ u₂ : ℝ) (y : Y), |ℓ u₁ y - ℓ u₂ y| ≤ L_ℓ * |u₁ - u₂|) →
        let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := subspaceL21MatrixClass d d V Bw
        let ℱ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
        let radBound : ℝ := (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
          (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) + Real.sqrt (a * Real.log 4) *
            ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) + q * Real.log (Bx / ε₀)) +
          12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) / Real.sqrt (n : ℝ)
        (Measure.pi (fun _ : Fin n ↦ 𝒟)).real {S : Fin n → Matrix (Fin T) (Fin d) ℝ × Y |
          2 * (L_ℓ * radBound) + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) < sSup
            ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦ |(∫ z, ℓ (f z.1) z.2 ∂𝒟) -
              (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f (S i).1) (S i).2|) '' ℱ)} ≤ δ := by
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hd, ha, hb, hq, hcut, hsetup⟩ :=
    cor_18_pac_setup hrw hrd hBw hBx
  refine ⟨ε₀, hε₀_pos, hε₀_le, hcut,
    fun {T k n} hT hn _ _ {Y} _ 𝒟 _ {BWc BWv L_σ c L_ℓ δ} hBWc hBWv hL hc hL_ℓ hδ0 hδ1
      V hr σ hσ hσ0 x_cls hx_cls h𝒟 ℓ hℓ_meas hℓ_bdd hℓ_lip ↦ ?_⟩
  obtain ⟨h𝒲_ne, hfin, hcov⟩ := hsetup V hr x_cls hx_cls
  exact transformer_loss_pac_generalization_bound (k := k) hT hd hn 𝒟 hBw hBWc hBWv hL hBx
    ha hb hq hε₀_pos hε₀_le hc hL_ℓ hδ0 hδ1 σ hσ hσ0 _ h𝒲_ne x_cls h𝒟
    ℓ hℓ_meas hℓ_bdd hℓ_lip hfin hcov hcut

/-- **End-to-end supervised loss-composed PAC generalization bound for `cor_18b`
(matrix-rank $(2,1)$ query-key weights)**: specializes `transformer_loss_pac_generalization_bound`
to $\mathcal{W}_{QK} = \mathcal{W}_*^{(2,1)}(r_w, B_w)$ with $\mathrm{rank}(W) \le r_w$,
discharging all covering-number and cutoff hypotheses via `cor_18b_covering_hyp` and
`lem_small_epsilon_cutoff`. The threshold $\varepsilon_0 \in (0, B_x/2]$ depends solely on
$(d, r_w, B_w, B_x)$ independently of $T, k, n$, and the joint distribution $\mathcal{D}$. -/
theorem cor_18b_loss_pac_generalization_bound {d r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d)
    {Bw Bx : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ Bx / 2 ∧
      let a : ℝ := (r_w * (2 * d - r_w) : ℝ) / 2
      let b : ℝ := max (4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
      let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
      ∀ {T k n : ℕ}, 0 < T → 0 < n →
        ∀ [MeasurableSpace (Matrix (Fin T) (Fin d) ℝ)], [BorelSpace (Matrix (Fin T) (Fin d) ℝ)] →
        ∀ {Y : Type*} [MeasurableSpace Y]
          (𝒟 : Measure (Matrix (Fin T) (Fin d) ℝ × Y)), [IsProbabilityMeasure 𝒟] →
        ∀ {BWc BWv L_σ c L_ℓ δ : ℝ},
          0 < BWc → 0 < BWv → 0 < L_σ → 0 ≤ c → 0 ≤ L_ℓ → 0 < δ → δ ≤ 1 →
        ∀ (σ : ℝ → ℝ), (∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) → σ 0 = 0 →
        ∀ (x_cls : Fin d → ℝ), vecL1Norm x_cls ≤ Bx →
        (∀ᵐ z ∂𝒟, rowL1LInfNorm z.1 ≤ Bx) →
        ∀ (ℓ : ℝ → Y → ℝ), Measurable (Function.uncurry ℓ) →
          (∀ (u : ℝ) (y : Y), |ℓ u y| ≤ c) →
          (∀ (u₁ u₂ : ℝ) (y : Y), |ℓ u₁ y - ℓ u₂ y| ≤ L_ℓ * |u₁ - u₂|) →
        let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := rankL21MatrixClass d d r_w Bw
        let ℱ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
        let radBound : ℝ := (24 * Bw * BWc * L_σ * BWv / Real.sqrt (n : ℝ)) *
          (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) + Real.sqrt (a * Real.log 4) *
            ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) + q * Real.log (Bx / ε₀)) +
          12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ))) / Real.sqrt (n : ℝ)
        (Measure.pi (fun _ : Fin n ↦ 𝒟)).real {S : Fin n → Matrix (Fin T) (Fin d) ℝ × Y |
          2 * (L_ℓ * radBound) + 4 * c * Real.sqrt (2 * Real.log (4 / δ) / (n : ℝ)) < sSup
            ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦ |(∫ z, ℓ (f z.1) z.2 ∂𝒟) -
              (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f (S i).1) (S i).2|) '' ℱ)} ≤ δ := by
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hd, ha, hb, hq, hcut, hsetup⟩ :=
    cor_18b_pac_setup hrw hrd hBw hBx
  refine ⟨ε₀, hε₀_pos, hε₀_le, hcut,
    fun {T k n} hT hn _ _ {Y} _ 𝒟 _ {BWc BWv L_σ c L_ℓ δ} hBWc hBWv hL hc hL_ℓ hδ0 hδ1
      σ hσ hσ0 x_cls hx_cls h𝒟 ℓ hℓ_meas hℓ_bdd hℓ_lip ↦ ?_⟩
  obtain ⟨h𝒲_ne, hfin, hcov⟩ := hsetup x_cls hx_cls
  exact transformer_loss_pac_generalization_bound (k := k) hT hd hn 𝒟 hBw hBWc hBWv hL hBx
    ha hb hq hε₀_pos hε₀_le hc hL_ℓ hδ0 hδ1 σ hσ hσ0 _ h𝒲_ne x_cls h𝒟
    ℓ hℓ_meas hℓ_bdd hℓ_lip hfin hcov hcut

end EndToEndPACBounds

/-! ### 3. Concrete Intended-Domain ReLU Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma relu_lipschitz_one : ∀ x y : ℝ, |max x 0 - max y 0| ≤ 1 * |x - y| := by
  intro x y
  rw [one_mul]
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · simp only [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
    exact (by linarith : y ≤ y - x).trans
      ((le_abs_self (y - x)).trans_eq (abs_sub_comm y x))
  · simp only [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
    exact (by linarith : x ≤ x - y).trans (le_abs_self (x - y))
  · simp [max_eq_left hx, max_eq_left hy]

private lemma witness_X_props :
    let X : Fin 4 → Matrix (Fin 2) (Fin 3) ℝ :=
      ![Matrix.of ![![1, 0, 0], ![1, 0, 0]], Matrix.of ![![1, 0, 0], ![0, 0, 0]],
        Matrix.of ![![0, 0, 0], ![0, 1, 0]], Matrix.of ![![0, 0, 1], ![0, 0, 0]]]
    Function.Injective X ∧ (∀ i : Fin 4, rowL1LInfNorm (X i) ≤ 1) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | exfalso
    · have h := congrFun (congrFun hij 1) 0; simp at h
    · have h := congrFun (congrFun hij 0) 0; simp at h
    · have h := congrFun (congrFun hij 0) 0; simp at h
    · have h := congrFun (congrFun hij 1) 0; simp at h
    · have h := congrFun (congrFun hij 0) 0; simp at h
    · have h := congrFun (congrFun hij 0) 0; simp at h
    · have h := congrFun (congrFun hij 0) 0; simp at h
    · have h := congrFun (congrFun hij 0) 0; simp at h
    · have h := congrFun (congrFun hij 0) 2; simp at h
    · have h := congrFun (congrFun hij 0) 0; simp at h
    · have h := congrFun (congrFun hij 0) 0; simp at h
    · have h := congrFun (congrFun hij 0) 2; simp at h
  · refine (rowL1LInfNorm_le_iff _ zero_le_one).mpr fun t ↦ ?_
    fin_cases i <;> fin_cases t <;> simp [Fin.sum_univ_three]

private lemma witness_f0_exists {𝒲_qk : Set (Matrix (Fin 3) (Fin 3) ℝ)}
    (hWqk : Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ) ∈ 𝒲_qk) :
    ∃ f ∈ singleHeadTransformerClass 2 3 2 (fun t ↦ max t 0) 1 1 1 𝒲_qk ![1, 0, 0],
      f (Matrix.of ![![1, 0, 0], ![1, 0, 0]]) = 1 ∧
      f (Matrix.of ![![0, 0, 0], ![0, 1, 0]]) = 0 ∧
      f (Matrix.of ![![1, 0, 0], ![1, 0, 0]]) ≠
        f (Matrix.of ![![0, 0, 0], ![0, 1, 0]]) := by
  let w₀ : Fin 3 → ℝ := ![1, 0, 0]
  let W_c₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
  let W_v₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let W_qk₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 0 1
  let X₀ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![1, 0, 0]]
  let X₂ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![0, 1, 0]]
  let f₀ : Matrix (Fin 2) (Fin 3) ℝ → ℝ :=
    clsScalarOutput (fun t ↦ max t 0) w₀ W_c₀ W_v₀ W_qk₀ ![1, 0, 0]
  have hw₀ : vecL1Norm w₀ ≤ 1 := by
    rw [vecL1Norm_def, Fin.sum_univ_three]
    simp [w₀]
  have hWc₀ : rowL1LInfNorm W_c₀ᵀ ≤ 1 := by
    refine (rowL1LInfNorm_le_iff W_c₀ᵀ zero_le_one).mpr fun j ↦ ?_
    fin_cases j <;> simp [W_c₀, Fin.sum_univ_two]
  have hWv₀ : rowL1LInfNorm W_v₀ᵀ ≤ 1 := by
    refine (rowL1LInfNorm_le_iff W_v₀ᵀ zero_le_one).mpr fun r ↦ ?_
    fin_cases r <;> simp [W_v₀, Fin.sum_univ_three]
  have hf₀_mem :
      f₀ ∈ singleHeadTransformerClass 2 3 2 (fun t ↦ max t 0) 1 1 1 𝒲_qk ![1, 0, 0] := by
    rw [singleHeadTransformerClass_def]
    exact ⟨w₀, W_c₀, W_v₀, W_qk₀, hw₀, hWc₀, hWv₀, hWqk, rfl⟩
  let p₀ : Fin 2 → ℝ := Finset.univ.softmax (X₀ *ᵥ (W_qk₀ᵀ *ᵥ (![1, 0, 0] : Fin 3 → ℝ)))
  have hp₀_sum : p₀ 0 + p₀ 1 = 1 := by
    have h := Finset.sum_softmax (s := (Finset.univ : Finset (Fin 2)))
      Finset.univ_nonempty (X₀ *ᵥ (W_qk₀ᵀ *ᵥ (![1, 0, 0] : Fin 3 → ℝ)))
    rwa [Fin.sum_univ_two] at h
  have hu₀ : X₀ᵀ *ᵥ p₀ = ![1, 0, 0] := by
    ext j
    fin_cases j <;> simp [X₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp₀_sum]
  have hf₀_0 : f₀ X₀ = 1 := by
    dsimp only [f₀]
    rw [clsScalarOutput_def, clsRepresentation_def]
    change w₀ ⬝ᵥ (W_c₀ᵀ *ᵥ fun r ↦ max ((W_v₀ᵀ *ᵥ (X₀ᵀ *ᵥ p₀)) r) 0) = 1
    rw [hu₀]
    simp [w₀, W_c₀, W_v₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  have hf₀_2 : f₀ X₂ = 0 := by
    dsimp only [f₀]
    rw [clsScalarOutput_def, clsRepresentation_def, dotProduct, Fin.sum_univ_three]
    simp [w₀, W_c₀, W_v₀, X₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  exact ⟨f₀, hf₀_mem, hf₀_0, hf₀_2, by rw [hf₀_0, hf₀_2]; norm_num⟩

/-- **Intended-domain non-vacuity witness for `cor_18` and `thm_main`**: constructs an explicit,
non-degenerate ReLU single-head `[CLS]` Transformer class with `T = 2, d = 3, k = 2, r_w = 1,
n = 4`, unit norm bounds, non-zero rank-1 `W_qk`, non-zero `x_cls`, and pairwise distinct sample
sequences `X`, proving that all hypotheses of `cor_18` and `thm_main` are jointly inhabited and
that the class contains functions taking distinct non-zero values on distinct inputs. -/
theorem cor_18_nonvacuous_witness :
    let σ : ℝ → ℝ := fun t ↦ max t 0
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) (1 : ℝ)}
    let x_cls : Fin 3 → ℝ := ![1, 0, 0]
    let 𝒲_qk : Set (Matrix (Fin 3) (Fin 3) ℝ) := subspaceL21MatrixClass 3 3 V 1
    let W_qk₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 0 1
    let X : Fin 4 → Matrix (Fin 2) (Fin 3) ℝ :=
      ![Matrix.of ![![1, 0, 0], ![1, 0, 0]], Matrix.of ![![1, 0, 0], ![0, 0, 0]],
        Matrix.of ![![0, 0, 0], ![0, 1, 0]], Matrix.of ![![0, 0, 1], ![0, 0, 0]]]
    Module.finrank ℝ V = 1 ∧
      W_qk₀ ≠ 0 ∧ W_qk₀ ∈ 𝒲_qk ∧
      x_cls ≠ 0 ∧ vecL1Norm x_cls ≤ 1 ∧
      Function.Injective X ∧ (∀ i : Fin 4, rowL1LInfNorm (X i) ≤ 1) ∧
      (∃ f ∈ singleHeadTransformerClass 2 3 2 σ 1 1 1 𝒲_qk x_cls,
        f (X 0) = 1 ∧ f (X 2) = 0 ∧ f (X 0) ≠ f (X 2)) ∧
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ (1 : ℝ) / 2 ∧
        let a : ℝ := ((1 : ℕ) * (3 : ℕ) : ℝ) / 2
        let b : ℝ := max (64 * (1 : ℝ) ^ 6 * (1 : ℝ) ^ 2) ((1 : ℝ) ^ 2)
        let q : ℝ := 2 * (1 : ℝ) * (1 : ℝ) ^ 3 * Real.sqrt (2 * Real.log (2 * ((3 : ℕ) : ℝ) + 1))
        (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
        paperEmpiricalRademacher (singleHeadTransformerClass 2 3 2 σ 1 1 1 𝒲_qk x_cls) X ≤
          (24 * 1 * 1 * 1 * 1 / Real.sqrt (4 : ℝ)) *
            (ε₀ * (Real.sqrt (a * Real.log (b / (1 : ℝ) ^ 2)) +
              Real.sqrt (a * Real.log 4) *
                ((Nat.ceil (Real.log ((1 : ℝ) / ε₀) / Real.log 2) : ℝ) + 1)) +
            q * Real.log ((1 : ℝ) / ε₀)) +
          12 * 1 * 1 * 1 * 1 * 1 * Real.sqrt (Real.log (2 * (3 : ℝ))) / Real.sqrt (4 : ℝ)) := by
  dsimp only
  let σ : ℝ → ℝ := fun t ↦ max t 0
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e₀}
  let x_cls : Fin 3 → ℝ := ![1, 0, 0]
  let 𝒲_qk : Set (Matrix (Fin 3) (Fin 3) ℝ) := subspaceL21MatrixClass 3 3 V 1
  let W_qk₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 0 1
  let X : Fin 4 → Matrix (Fin 2) (Fin 3) ℝ :=
    ![Matrix.of ![![1, 0, 0], ![1, 0, 0]], Matrix.of ![![1, 0, 0], ![0, 0, 0]],
      Matrix.of ![![0, 0, 0], ![0, 1, 0]], Matrix.of ![![0, 0, 1], ![0, 0, 0]]]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [e₀] at h0
  have hfinrank : Module.finrank ℝ V = 1 := finrank_span_singleton he₀_ne
  have hWqk_ne : W_qk₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [W_qk₀] at h0
  have hWqk_mem : W_qk₀ ∈ 𝒲_qk := by
    dsimp only [𝒲_qk]
    rw [subspaceL21MatrixClass_def]
    refine ⟨fun j ↦ ?_, by
      rw [colL2L1Norm_def, Matrix.colL2L1Norm_eq_sum_sqrt, Fin.sum_univ_three]
      simp [W_qk₀, Fin.sum_univ_three]⟩
    fin_cases j
    · change WithLp.toLp 2 (fun i : Fin 3 ↦ W_qk₀ i 0) ∈ V
      rw [show WithLp.toLp 2 (fun i : Fin 3 ↦ W_qk₀ i 0) = e₀ by
        ext i; fin_cases i <;> simp [W_qk₀, e₀]]
      exact Submodule.subset_span (Set.mem_singleton e₀)
    · change WithLp.toLp 2 (fun i : Fin 3 ↦ W_qk₀ i 1) ∈ V
      rw [show WithLp.toLp 2 (fun i : Fin 3 ↦ W_qk₀ i 1) = 0 by
        ext i; fin_cases i <;> simp [W_qk₀]]
      exact Submodule.zero_mem V
    · change WithLp.toLp 2 (fun i : Fin 3 ↦ W_qk₀ i 2) ∈ V
      rw [show WithLp.toLp 2 (fun i : Fin 3 ↦ W_qk₀ i 2) = 0 by
        ext i; fin_cases i <;> simp [W_qk₀]]
      exact Submodule.zero_mem V
  have hxcls_ne : x_cls ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [x_cls] at h0
  have hxcls_norm : vecL1Norm x_cls ≤ 1 := by
    rw [vecL1Norm_def, Fin.sum_univ_three]
    simp [x_cls]
  obtain ⟨hX_inj, hX_norm⟩ := witness_X_props
  obtain ⟨f₀, hf₀_mem, hf₀_0, hf₀_2, hf₀_ne⟩ := witness_f0_exists hWqk_mem
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hε₀_cut, hcor⟩ :=
    cor_18 (d := 3) (r_w := 1) le_rfl (by omega) zero_lt_one zero_lt_one
  exact ⟨hfinrank, hWqk_ne, hWqk_mem, hxcls_ne, hxcls_norm, hX_inj, hX_norm,
    ⟨f₀, hf₀_mem, hf₀_0, hf₀_2, hf₀_ne⟩,
    ⟨ε₀, hε₀_pos, hε₀_le, hε₀_cut, hcor (T := 2) (k := 2) (n := 4)
      (by omega) (by omega) zero_lt_one zero_lt_one zero_lt_one
      V hfinrank σ relu_lipschitz_one (max_self 0) x_cls hxcls_norm X hX_norm⟩⟩

/-- **Intended-domain non-vacuity witness for `cor_18b` and `thm_main`**: constructs an explicit,
non-degenerate ReLU single-head `[CLS]` Transformer class with matrix-rank constraint
$\mathrm{rank}(W_{QK}) \le 1$ on `T = 2, d = 3, k = 2, r_w = 1, n = 4`, proving joint
inhabitation of all hypotheses of `cor_18b` and `thm_main` together with non-constant outputs. -/
theorem cor_18b_nonvacuous_witness :
    let σ : ℝ → ℝ := fun t ↦ max t 0
    let x_cls : Fin 3 → ℝ := ![1, 0, 0]
    let 𝒲_qk : Set (Matrix (Fin 3) (Fin 3) ℝ) := rankL21MatrixClass 3 3 1 1
    let W_qk₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 0 1
    let X : Fin 4 → Matrix (Fin 2) (Fin 3) ℝ :=
      ![Matrix.of ![![1, 0, 0], ![1, 0, 0]], Matrix.of ![![1, 0, 0], ![0, 0, 0]],
        Matrix.of ![![0, 0, 0], ![0, 1, 0]], Matrix.of ![![0, 0, 1], ![0, 0, 0]]]
    W_qk₀ ≠ 0 ∧ W_qk₀ ∈ 𝒲_qk ∧
      x_cls ≠ 0 ∧ vecL1Norm x_cls ≤ 1 ∧
      Function.Injective X ∧ (∀ i : Fin 4, rowL1LInfNorm (X i) ≤ 1) ∧
      (∃ f ∈ singleHeadTransformerClass 2 3 2 σ 1 1 1 𝒲_qk x_cls,
        f (X 0) = 1 ∧ f (X 2) = 0 ∧ f (X 0) ≠ f (X 2)) ∧
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ (1 : ℝ) / 2 ∧
        let a : ℝ := ((1 : ℕ) * (2 * (3 : ℕ) - (1 : ℕ)) : ℝ) / 2
        let b : ℝ := max (4 * 1331 ^ 2 * (1 : ℝ) ^ 6 * (1 : ℝ) ^ 2) ((1 : ℝ) ^ 2)
        let q : ℝ := 2 * (1 : ℝ) * (1 : ℝ) ^ 3 * Real.sqrt (2 * Real.log (2 * ((3 : ℕ) : ℝ) + 1))
        (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → a * Real.log (b / ε ^ 2) ≤ q ^ 2 / ε ^ 2) ∧
        paperEmpiricalRademacher (singleHeadTransformerClass 2 3 2 σ 1 1 1 𝒲_qk x_cls) X ≤
          (24 * 1 * 1 * 1 * 1 / Real.sqrt (4 : ℝ)) *
            (ε₀ * (Real.sqrt (a * Real.log (b / (1 : ℝ) ^ 2)) +
              Real.sqrt (a * Real.log 4) *
                ((Nat.ceil (Real.log ((1 : ℝ) / ε₀) / Real.log 2) : ℝ) + 1)) +
            q * Real.log ((1 : ℝ) / ε₀)) +
          12 * 1 * 1 * 1 * 1 * 1 * Real.sqrt (Real.log (2 * (3 : ℝ))) / Real.sqrt (4 : ℝ)) := by
  dsimp only
  let σ : ℝ → ℝ := fun t ↦ max t 0
  let x_cls : Fin 3 → ℝ := ![1, 0, 0]
  let 𝒲_qk : Set (Matrix (Fin 3) (Fin 3) ℝ) := rankL21MatrixClass 3 3 1 1
  let W_qk₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 0 1
  let X : Fin 4 → Matrix (Fin 2) (Fin 3) ℝ :=
    ![Matrix.of ![![1, 0, 0], ![1, 0, 0]], Matrix.of ![![1, 0, 0], ![0, 0, 0]],
      Matrix.of ![![0, 0, 0], ![0, 1, 0]], Matrix.of ![![0, 0, 1], ![0, 0, 0]]]
  have hWqk_ne : W_qk₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [W_qk₀] at h0
  have hWqk_mem : W_qk₀ ∈ 𝒲_qk := by
    dsimp only [𝒲_qk]
    rw [rankL21MatrixClass_def]
    refine ⟨W_qk₀.rank_le_card_nonzeroRowFinset.trans
      ((Finset.card_le_card (t := {0}) fun r hr ↦ ?_).trans (by simp)),
      by
        rw [colL2L1Norm_def, Matrix.colL2L1Norm_eq_sum_sqrt, Fin.sum_univ_three]
        simp [W_qk₀, Fin.sum_univ_three]⟩
    rw [Matrix.mem_nonzeroRowFinset_iff] at hr
    rcases hr with ⟨j, hj⟩
    fin_cases r <;> fin_cases j <;> simp [W_qk₀] at hj ⊢
  have hxcls_ne : x_cls ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [x_cls] at h0
  have hxcls_norm : vecL1Norm x_cls ≤ 1 := by
    rw [vecL1Norm_def, Fin.sum_univ_three]
    simp [x_cls]
  obtain ⟨hX_inj, hX_norm⟩ := witness_X_props
  obtain ⟨f₀, hf₀_mem, hf₀_0, hf₀_2, hf₀_ne⟩ := witness_f0_exists hWqk_mem
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hε₀_cut, hcor⟩ :=
    cor_18b (d := 3) (r_w := 1) le_rfl (by omega) zero_lt_one zero_lt_one
  exact ⟨hWqk_ne, hWqk_mem, hxcls_ne, hxcls_norm, hX_inj, hX_norm,
    ⟨f₀, hf₀_mem, hf₀_0, hf₀_2, hf₀_ne⟩,
    ⟨ε₀, hε₀_pos, hε₀_le, hε₀_cut, hcor (T := 2) (k := 2) (n := 4)
      (by omega) (by omega) zero_lt_one zero_lt_one zero_lt_one
      σ relu_lipschitz_one (max_self 0) x_cls hxcls_norm X hX_norm⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2410_11500
