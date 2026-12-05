module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oisín M. Morrison, Federico Pichi, Jan S.
   Hesthaven, "GFN: A graph feedforward network for resolution-invariant reduced operator
   learning in multifidelity applications", arXiv:2406.03569, https://arxiv.org/abs/2406.03569.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2406_03569.Autoencoder
public import Papers.arxiv_2406_03569.Transforms

/-!
# Neural Operator Interpretation of GFN-ROM in the Expansive Case

This module formalizes the continuous integral-kernel neural operator (NO) interpretation of the
Graph Feedforward Network Reduced Order Model (GFN-ROM) encoder and decoder in the expansive
setting, together with a concrete Euclidean intended-domain non-vacuity witness on `(ℝ, volume)`,
following Morrison, Pichi, and Hesthaven (`arXiv:2406.03569`, Section 5.2.2).

## Main declarations

- `Papers.arxiv_2406_03569.voronoiCell`, `pairwiseDisjoint_voronoiCell`,
  `biUnion_voronoiCell_eq`: Voronoi partition of a domain `Ω` induced by a nearest-neighbour map.
- `Papers.arxiv_2406_03569.singleLayerNO`, `noEncKernel`, `noEncoder`,
  `noEncoder_eq_sum_voronoi_avg`: continuous single-layer neural operator encoder and its exact
  decomposition as a weighted sum of Voronoi-cell averages.
- `Papers.arxiv_2406_03569.noEncoderDiscrete`, `noEncoderDiscrete_eq_expansive_sum`,
  `noEncoder_discrete_eq_gfnEncode0`: discrete Voronoi-mean approximation recovering the expansive
  GFN encoder `gfnEncode0`.
- `Papers.arxiv_2406_03569.noDecKernel`, `noDecoder`, `noDecoder_eq_affine`,
  `noDecoder_eval_eq_gfnDecodeLast`, `noDecoder_inference_eq_gfnDecodeLast`,
  `noDecoder_inference_eq_gfnDecode`: continuous neural operator decoder and its exact agreement
  with the expansive GFN decoder `gfnDecodeLast` and GFN-ROM inference.
- `Papers.arxiv_2406_03569.noWitnessDomain`, `noWitnessCoarse`, `noWitnessFine`,
  `noWitnessNN`, `noWitnessEnc`, `noWitnessDec`, `noWitness_joint_nonvacuity`: concrete
  non-degenerate Euclidean witness on `([0, 2] ⊆ ℝ, volume)` simultaneously satisfying every
  hypothesis of the encoder and decoder theorems.

## Source correspondence

From `main.tex` (`arXiv:2406.03569`):

- Section 5.2.2 (`NOs and GFN-ROM`, lines 559–594): `singleLayerNO`, `voronoiCell`, `noEncKernel`,
  `noEncoder`, `noEncoder_eq_sum_voronoi_avg`, `noEncoderDiscrete`,
  `noEncoderDiscrete_eq_expansive_sum`, `noEncoder_discrete_eq_gfnEncode0`.
- Section 5.2.2 (lines 595–611): `noDecKernel`, `noDecoder`, `noDecoder_eq_affine`,
  `noDecoder_eval_eq_gfnDecodeLast`, `noDecoder_inference_eq_gfnDecodeLast`,
  `noDecoder_inference_eq_gfnDecode`.

## Formalization Notes

None in this module. See `README.md#formalization-notes` for paper-wide statement
discrepancies.
-/

public section

namespace Papers.arxiv_2406_03569

open MeasureTheory NeuralNetwork

/-! ### Voronoi Partition and Continuous Neural Operator Encoder -/

section VoronoiAndEncoder

/-- Voronoi cell `B_k = {x ∈ Ω | nn x = k}` induced by a domain `Ω` and assignment map `nn`. -/
def voronoiCell {X : Type*} {N_o : ℕ} (Ω : Set X) (nn : X → Fin N_o) (k : Fin N_o) : Set X :=
  {x ∈ Ω | nn x = k}

lemma voronoiCell_def {X : Type*} {N_o : ℕ} (Ω : Set X) (nn : X → Fin N_o) (k : Fin N_o) :
    voronoiCell Ω nn k = {x ∈ Ω | nn x = k} := by rfl

@[simp]
lemma mem_voronoiCell {X : Type*} {N_o : ℕ} (Ω : Set X) (nn : X → Fin N_o) (k : Fin N_o) {x : X} :
    x ∈ voronoiCell Ω nn k ↔ x ∈ Ω ∧ nn x = k := by rfl

lemma voronoiCell_subset {X : Type*} {N_o : ℕ} (Ω : Set X) (nn : X → Fin N_o) (k : Fin N_o) :
    voronoiCell Ω nn k ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- Distinct Voronoi cells induced by `nn` on `Ω` are pairwise disjoint. -/
theorem pairwiseDisjoint_voronoiCell {X : Type*} {N_o : ℕ} (Ω : Set X) (nn : X → Fin N_o) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin N_o)) (voronoiCell Ω nn) := by
  intro k₁ _ k₂ _ hne
  exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.2.symm.trans hx₂.2)

/-- The finite union of all Voronoi cells partitions the domain `Ω`. -/
theorem biUnion_voronoiCell_eq {X : Type*} {N_o : ℕ} (Ω : Set X) (nn : X → Fin N_o) :
    (⋃ k ∈ (Finset.univ : Finset (Fin N_o)), voronoiCell Ω nn k) = Ω := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, mem_voronoiCell]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨nn x, hx, rfl⟩⟩

/-- Simplified single-layer neural operator without local linear term, lifting, or projection:
`G_θ[v](y) = σ (∫_D κ(x, y) v(x) dμ(x) + b(y))`. -/
noncomputable def singleLayerNO {X Y : Type*} [MeasurableSpace X]
    (D : Set X) (μ : Measure X) (κ : X → Y → ℝ) (b : Y → ℝ)
    (σ : ℝ → ℝ) (v : X → ℝ) (y : Y) : ℝ :=
  σ ((∫ x in D, κ x y * v x ∂μ) + b y)

lemma singleLayerNO_apply {X Y : Type*} [MeasurableSpace X]
    (D : Set X) (μ : Measure X) (κ : X → Y → ℝ) (b : Y → ℝ)
    (σ : ℝ → ℝ) (v : X → ℝ) (y : Y) :
    singleLayerNO D μ κ b σ v y = σ ((∫ x in D, κ x y * v x ∂μ) + b y) := by rfl

/-- Piecewise-constant Voronoi kernel `κ(x) = W^e_{i, nn(x)} / μ(B_{nn(x)})` for the continuous
neural operator encoder. -/
noncomputable def noEncKernel {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (i : Fin L) (x : X) : ℝ :=
  W_e i (nn x) / (μ (voronoiCell Ω nn (nn x))).toReal

lemma noEncKernel_apply {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (W_e : Matrix (Fin L) (Fin N_o) ℝ) (i : Fin L) (x : X) :
    noEncKernel Ω μ nn W_e i x = W_e i (nn x) / (μ (voronoiCell Ω nn (nn x))).toReal := by rfl

/-- Continuous single-layer neural operator encoder with Voronoi kernel `noEncKernel`. -/
noncomputable def noEncoder {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (enc : AffineLayer N_o L) (σ : ℝ → ℝ) (u : X → ℝ) (i : Fin L) : ℝ :=
  σ ((∫ x in Ω, noEncKernel Ω μ nn enc.weight i x * u x ∂μ) + enc.bias i)

lemma noEncoder_apply {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (enc : AffineLayer N_o L) (σ : ℝ → ℝ) (u : X → ℝ) (i : Fin L) :
    noEncoder Ω μ nn enc σ u i =
      σ ((∫ x in Ω, noEncKernel Ω μ nn enc.weight i x * u x ∂μ) + enc.bias i) := by rfl

/-- The continuous neural operator encoder is an instance of `singleLayerNO` with
`κ(x, i) = noEncKernel Ω μ nn enc.weight i x` and bias `enc.bias`. -/
theorem noEncoder_eq_singleLayerNO {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (enc : AffineLayer N_o L) (σ : ℝ → ℝ) (u : X → ℝ) (i : Fin L) :
    noEncoder Ω μ nn enc σ u i =
      singleLayerNO Ω μ (fun x r ↦ noEncKernel Ω μ nn enc.weight r x) enc.bias σ u i := by rfl

/-- Decomposition of the continuous neural operator encoder as an activated weighted sum of
Voronoi-cell averages of `u` plus bias. -/
theorem noEncoder_eq_sum_voronoi_avg {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (enc : AffineLayer N_o L) (σ : ℝ → ℝ) (u : X → ℝ) (i : Fin L)
    (hmeas : ∀ k : Fin N_o, MeasurableSet (voronoiCell Ω nn k))
    (hint : ∀ k : Fin N_o, IntegrableOn u (voronoiCell Ω nn k) μ) :
    noEncoder Ω μ nn enc σ u i =
      σ ((∑ k : Fin N_o,
        enc.weight i k * ((μ (voronoiCell Ω nn k)).toReal)⁻¹ *
          ∫ x in voronoiCell Ω nn k, u x ∂μ) + enc.bias i) := by
  rw [noEncoder_apply]
  congr 2
  have hcell_eq : ∀ k : Fin N_o, Set.EqOn
      (fun x ↦ noEncKernel Ω μ nn enc.weight i x * u x)
      (fun x ↦ (enc.weight i k * ((μ (voronoiCell Ω nn k)).toReal)⁻¹) * u x)
      (voronoiCell Ω nn k) := by
    intro k x hx
    dsimp only
    rw [noEncKernel_apply, hx.2, div_eq_mul_inv]
  have hint_prod : ∀ k ∈ (Finset.univ : Finset (Fin N_o)),
      IntegrableOn (fun x ↦ noEncKernel Ω μ nn enc.weight i x * u x)
        (voronoiCell Ω nn k) μ := by
    intro k _
    have hcmul : IntegrableOn
        (fun x ↦ (enc.weight i k * ((μ (voronoiCell Ω nn k)).toReal)⁻¹) * u x)
        (voronoiCell Ω nn k) μ :=
      (hint k).const_mul _
    exact hcmul.congr_fun (fun x hx ↦ (hcell_eq k hx).symm) (hmeas k)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N_o)) : Set (Fin N_o))
      (voronoiCell Ω nn) := by
    simpa only [Finset.coe_univ] using pairwiseDisjoint_voronoiCell Ω nn
  calc
    ∫ x in Ω, noEncKernel Ω μ nn enc.weight i x * u x ∂μ
      = ∫ x in ⋃ k ∈ (Finset.univ : Finset (Fin N_o)), voronoiCell Ω nn k,
          noEncKernel Ω μ nn enc.weight i x * u x ∂μ := by
        rw [biUnion_voronoiCell_eq Ω nn]
    _ = ∑ k : Fin N_o,
          ∫ x in voronoiCell Ω nn k, noEncKernel Ω μ nn enc.weight i x * u x ∂μ :=
        integral_biUnion_finset Finset.univ (fun k _ ↦ hmeas k) hdisj hint_prod
    _ = ∑ k : Fin N_o,
          enc.weight i k * ((μ (voronoiCell Ω nn k)).toReal)⁻¹ *
            ∫ x in voronoiCell Ω nn k, u x ∂μ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [setIntegral_congr_fun (hmeas k) (hcell_eq k), integral_const_mul]

/-- Discrete Voronoi-cell mean approximation of the neural operator encoder on mesh `M_n`. -/
noncomputable def noEncoderDiscrete {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}
    (M_o : Mesh X N_o) (M_n : Mesh X N_n) (enc : AffineLayer N_o L)
    (σ : ℝ → ℝ) (u_n : Fin N_n → ℝ) (i : Fin L) : ℝ :=
  σ ((∑ k : Fin N_o,
    enc.weight i k *
      ((∑ j ∈ leftOutFinset M_o M_n k, u_n j) / ((leftOutFinset M_o M_n k).card : ℝ))) +
    enc.bias i)

lemma noEncoderDiscrete_apply {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}
    (M_o : Mesh X N_o) (M_n : Mesh X N_n) (enc : AffineLayer N_o L)
    (σ : ℝ → ℝ) (u_n : Fin N_n → ℝ) (i : Fin L) :
    noEncoderDiscrete M_o M_n enc σ u_n i =
      σ ((∑ k : Fin N_o,
        enc.weight i k *
          ((∑ j ∈ leftOutFinset M_o M_n k, u_n j) / ((leftOutFinset M_o M_n k).card : ℝ))) +
        enc.bias i) := by rfl

/-- Reindexing the discrete Voronoi-mean encoder sum from coarse cells `k` to fine mesh nodes `j`
under unique left nearest neighbours. -/
theorem noEncoderDiscrete_eq_expansive_sum {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}
    {M_o : Mesh X N_o} {M_n : Mesh X N_n} (hL : HasUniqueLeftNN M_o M_n)
    (enc : AffineLayer N_o L) (σ : ℝ → ℝ) (u_n : Fin N_n → ℝ) (i : Fin L) :
    noEncoderDiscrete M_o M_n enc σ u_n i =
      σ ((∑ j : Fin N_n,
        expansiveEncWeight M_o M_n hL enc.weight i j * u_n j) + enc.bias i) := by
  classical
  rw [noEncoderDiscrete_apply]
  congr 2
  have hfiber : ∀ k : Fin N_o,
      leftOutFinset M_o M_n k =
        Finset.univ.filter (fun j : Fin N_n ↦ nnLeft M_o M_n hL j = k) := by
    intro k
    ext j
    rw [mem_leftOutFinset, Finset.mem_filter, leftArrow_iff_eq_nnLeft M_o M_n hL k j]
    simp [eq_comm]
  calc
    ∑ k : Fin N_o, enc.weight i k *
        ((∑ j ∈ leftOutFinset M_o M_n k, u_n j) / ((leftOutFinset M_o M_n k).card : ℝ))
      = ∑ k : Fin N_o, ∑ j ∈ leftOutFinset M_o M_n k,
          (enc.weight i k / ((leftOutFinset M_o M_n k).card : ℝ)) * u_n j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_div_assoc, mul_div_right_comm, Finset.mul_sum]
    _ = ∑ k : Fin N_o,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N_n ↦ nnLeft M_o M_n hL j = k),
            expansiveEncWeight M_o M_n hL enc.weight i j * u_n j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine Finset.sum_congr (hfiber k) fun j hj ↦ ?_
        have hjk : nnLeft M_o M_n hL j = k := (Finset.mem_filter.mp hj).2
        rw [expansiveEncWeight_apply, hjk]
    _ = ∑ j : Fin N_n, expansiveEncWeight M_o M_n hL enc.weight i j * u_n j :=
        Finset.sum_fiberwise Finset.univ (nnLeft M_o M_n hL)
          (fun j ↦ expansiveEncWeight M_o M_n hL enc.weight i j * u_n j)

/-- In the expansive setting with unique left nearest neighbours, the discrete Voronoi-mean neural
operator encoder coincides with the GFN first encoder layer `gfnEncode0`. -/
theorem noEncoder_discrete_eq_gfnEncode0 {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}
    {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hL : HasUniqueLeftNN M_o M_n)
    (enc : AffineLayer N_o L) (σ : ℝ → ℝ) (u_n : Fin N_n → ℝ) (i : Fin L) :
    noEncoderDiscrete M_o M_n enc σ u_n i = gfnEncode0 M_o M_n enc σ u_n i := by
  rw [noEncoderDiscrete_eq_expansive_sum hL, gfnEncode0_apply,
    gfnEncWeight_eq_expansive hexp hL]

/-- For a single-layer GFN autoencoder in the expansive case, the discrete Voronoi-mean neural
operator encoder equals `gfnEncode`. -/
theorem noEncoder_discrete_eq_gfnEncode_single {X : Type*} [MetricSpace X] {N_o N_n L : ℕ}
    {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hexp : IsExpansive M_o M_n) (hL : HasUniqueLeftNN M_o M_n)
    (enc : AffineLayer N_o L) (dec : AffineLayer L N_o)
    (σ : ℝ → ℝ) (u_n : Fin N_n → ℝ) (i : Fin L) :
    noEncoderDiscrete M_o M_n enc σ u_n i =
      gfnEncode M_o M_n (GFNAutoencoder.single enc dec) σ u_n i := by
  rw [gfnEncode_single]
  exact noEncoder_discrete_eq_gfnEncode0 hexp hL enc σ u_n i

end VoronoiAndEncoder

/-! ### Continuous Neural Operator Decoder -/

section Decoder

/-- Piecewise-constant `x`-independent Voronoi kernel `κ_d(y)_j = W^d_{nn(y), j} / μ(Ω)` for the
continuous neural operator decoder. -/
noncomputable def noDecKernel {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (W_d : Matrix (Fin N_o) (Fin L) ℝ) (y : X) (j : Fin L) : ℝ :=
  W_d (nn y) j / (μ Ω).toReal

lemma noDecKernel_apply {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (W_d : Matrix (Fin N_o) (Fin L) ℝ) (y : X) (j : Fin L) :
    noDecKernel Ω μ nn W_d y j = W_d (nn y) j / (μ Ω).toReal := by rfl

/-- Continuous neural operator decoder with `x`-independent Voronoi kernel `noDecKernel`,
identity activation, and piecewise-constant bias `dec.bias (nn y)`. -/
noncomputable def noDecoder {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (dec : AffineLayer L N_o) (z : Fin L → ℝ) (y : X) : ℝ :=
  (∫ _ in Ω, (∑ j : Fin L, noDecKernel Ω μ nn dec.weight y j * z j) ∂μ) + dec.bias (nn y)

lemma noDecoder_apply {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (dec : AffineLayer L N_o) (z : Fin L → ℝ) (y : X) :
    noDecoder Ω μ nn dec z y =
      (∫ _ in Ω, (∑ j : Fin L, noDecKernel Ω μ nn dec.weight y j * z j) ∂μ) +
        dec.bias (nn y) := by rfl

/-- On a domain `Ω` of positive finite measure, the integral in the continuous neural operator
decoder cancels `μ(Ω)` and reduces to the affine decoder evaluation at `nn y`. -/
theorem noDecoder_eq_affine {X : Type*} [MeasurableSpace X] {N_o L : ℕ}
    (Ω : Set X) (μ : Measure X) (nn : X → Fin N_o)
    (dec : AffineLayer L N_o) (z : Fin L → ℝ) (y : X)
    (hμ0 : μ Ω ≠ 0) (hμtop : μ Ω ≠ ⊤) :
    noDecoder Ω μ nn dec z y = (∑ j : Fin L, dec.weight (nn y) j * z j) + dec.bias (nn y) := by
  rw [noDecoder_apply, setIntegral_const, smul_eq_mul, measureReal_def, Finset.mul_sum]
  have hμreal : (μ Ω).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ0, hμtop⟩
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [noDecKernel_apply, ← mul_assoc, mul_div_cancel₀ _ hμreal]

/-- Any nearest-neighbour assignment `nn` on `Ω` agrees with `nnLeft` at every node `M_n.pos i_n`
lying in `Ω` when `M_o` has unique left nearest neighbours for `M_n`. -/
theorem nn_pos_eq_nnLeft {X : Type*} [MetricSpace X] {N_o N_n : ℕ}
    {Ω : Set X} {nn : X → Fin N_o} {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hnn : ∀ x ∈ Ω, IsNearestIn M_o x (nn x)) (hL : HasUniqueLeftNN M_o M_n)
    (i_n : Fin N_n) (hy : M_n.pos i_n ∈ Ω) :
    nn (M_n.pos i_n) = nnLeft M_o M_n hL i_n := by
  have hl : LeftArrow M_o M_n (nn (M_n.pos i_n)) i_n :=
    (leftArrow_iff M_o M_n (nn (M_n.pos i_n)) i_n).mpr (hnn (M_n.pos i_n) hy)
  exact (leftArrow_iff_eq_nnLeft M_o M_n hL (nn (M_n.pos i_n)) i_n).mp hl

/-- Evaluating the continuous neural operator decoder at a fine-mesh node `M_n.pos i_n ∈ Ω`
recovers the expansive GFN final decoder layer `gfnDecodeLast`. -/
theorem noDecoder_eval_eq_gfnDecodeLast {X : Type*} [MeasurableSpace X] [MetricSpace X]
    {N_o N_n L : ℕ} {Ω : Set X} {μ : Measure X} {nn : X → Fin N_o}
    {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hμ0 : μ Ω ≠ 0) (hμtop : μ Ω ≠ ⊤)
    (hnn : ∀ x ∈ Ω, IsNearestIn M_o x (nn x))
    (hexp : IsExpansive M_o M_n) (hL : HasUniqueLeftNN M_o M_n)
    (dec : AffineLayer L N_o) (z : Fin L → ℝ) (i_n : Fin N_n) (hy : M_n.pos i_n ∈ Ω) :
    noDecoder Ω μ nn dec z (M_n.pos i_n) = gfnDecodeLast M_o M_n dec z i_n := by
  rw [noDecoder_eq_affine Ω μ nn dec z (M_n.pos i_n) hμ0 hμtop,
    nn_pos_eq_nnLeft hnn hL i_n hy, gfnDecodeLast_apply,
    gfnDecWeight_eq_expansive hexp hL, gfnDecBias_eq_expansive hexp hL,
    expansiveDecBias_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expansiveDecWeight_apply]

/-- Corollary for single-layer GFN-ROM at inference: with the parameter-to-latent map `mapper`
acting as lifting, evaluating `noDecoder` at `M_n.pos i_n` equals `gfnDecodeLast`. -/
theorem noDecoder_inference_eq_gfnDecodeLast {X P : Type*} [MeasurableSpace X] [MetricSpace X]
    {N_o N_n L : ℕ} {Ω : Set X} {μ : Measure X} {nn : X → Fin N_o}
    {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hμ0 : μ Ω ≠ 0) (hμtop : μ Ω ≠ ⊤)
    (hnn : ∀ x ∈ Ω, IsNearestIn M_o x (nn x))
    (hexp : IsExpansive M_o M_n) (hL : HasUniqueLeftNN M_o M_n)
    (dec : AffineLayer L N_o) (mapper : P → Fin L → ℝ) (p : P)
    (i_n : Fin N_n) (hy : M_n.pos i_n ∈ Ω) :
    noDecoder Ω μ nn dec (mapper p) (M_n.pos i_n) =
      gfnDecodeLast M_o M_n dec (mapper p) i_n :=
  noDecoder_eval_eq_gfnDecodeLast hμ0 hμtop hnn hexp hL dec (mapper p) i_n hy

/-- Corollary for multi-layer GFN-ROM at inference: evaluating `noDecoder` on the hidden-decoder
output `ae.decHidden.eval σ (mapper p)` at `M_n.pos i_n` equals `gfnDecode`. -/
theorem noDecoder_inference_eq_gfnDecode {X P : Type*} [MeasurableSpace X] [MetricSpace X]
    {N_o N_n L₁ L L_d : ℕ} {Ω : Set X} {μ : Measure X} {nn : X → Fin N_o}
    {M_o : Mesh X N_o} {M_n : Mesh X N_n}
    (hμ0 : μ Ω ≠ 0) (hμtop : μ Ω ≠ ⊤)
    (hnn : ∀ x ∈ Ω, IsNearestIn M_o x (nn x))
    (hexp : IsExpansive M_o M_n) (hL : HasUniqueLeftNN M_o M_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (mapper : P → Fin L → ℝ) (σ : ℝ → ℝ) (p : P)
    (i_n : Fin N_n) (hy : M_n.pos i_n ∈ Ω) :
    noDecoder Ω μ nn ae.decLast (ae.decHidden.eval σ (mapper p)) (M_n.pos i_n) =
      gfnDecode M_o M_n ae σ (mapper p) i_n := by
  rw [gfnDecode_def]
  exact noDecoder_eval_eq_gfnDecodeLast hμ0 hμtop hnn hexp hL ae.decLast _ i_n hy

end Decoder

/-! ### Concrete Intended-Domain Joint Non-Vacuity Witness on `(ℝ, volume)` -/

section EuclideanWitness

/-- Concrete Euclidean domain `Ω = [0, 2] ⊆ ℝ`. -/
def noWitnessDomain : Set ℝ :=
  Set.Icc (0 : ℝ) 2

lemma noWitnessDomain_def : noWitnessDomain = Set.Icc (0 : ℝ) 2 := by rfl

/-- Concrete coarse mesh `M_o` on `[0, 2]` with nodes `1/2` and `3/2`. -/
noncomputable def noWitnessCoarse : Mesh ℝ 2 where
  pos := ![(1 / 2 : ℝ), 3 / 2]
  injective := by
    intro i j h
    match i, j with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 0, 1 => norm_num at h
    | 1, 0 => norm_num at h

lemma noWitnessCoarse_pos_zero : noWitnessCoarse.pos 0 = (1 / 2 : ℝ) := by rfl

lemma noWitnessCoarse_pos_one : noWitnessCoarse.pos 1 = (3 / 2 : ℝ) := by rfl

/-- Concrete fine mesh `M_n` on `[0, 2]` with nodes `1/4, 1/2, 5/4, 3/2`, properly refining
`noWitnessCoarse`. -/
noncomputable def noWitnessFine : Mesh ℝ 4 where
  pos := ![(1 / 4 : ℝ), 1 / 2, 5 / 4, 3 / 2]
  injective := by
    intro i j h
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      norm_num at h

lemma noWitnessFine_pos_zero : noWitnessFine.pos 0 = (1 / 4 : ℝ) := by rfl

lemma noWitnessFine_pos_one : noWitnessFine.pos 1 = (1 / 2 : ℝ) := by rfl

lemma noWitnessFine_pos_two : noWitnessFine.pos 2 = (5 / 4 : ℝ) := by rfl

lemma noWitnessFine_pos_three : noWitnessFine.pos 3 = (3 / 2 : ℝ) := by rfl

/-- Concrete metric nearest-neighbour assignment onto `noWitnessCoarse` breaking the midpoint
tie at `x = 1` in favour of node `0`. -/
noncomputable def noWitnessNN : ℝ → Fin 2 :=
  fun x ↦ if x ≤ 1 then 0 else 1

lemma noWitnessNN_apply (x : ℝ) : noWitnessNN x = if x ≤ 1 then 0 else 1 := by rfl

/-- Every point of `ℝ` is assigned a genuine metric nearest neighbour in `noWitnessCoarse`. -/
theorem noWitnessNN_isNearestIn (x : ℝ) : IsNearestIn noWitnessCoarse x (noWitnessNN x) := by
  rw [isNearestIn_iff, noWitnessNN_apply]
  intro k'
  by_cases hx : x ≤ 1
  · simp only [hx, ↓reduceIte]
    match k' with
    | 0 => exact le_rfl
    | 1 =>
      rw [noWitnessCoarse_pos_zero, noWitnessCoarse_pos_one, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (by linarith : x - 3 / 2 ≤ 0)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [hx, ↓reduceIte]
    match k' with
    | 0 =>
      rw [noWitnessCoarse_pos_zero, noWitnessCoarse_pos_one, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (by linarith : 0 ≤ x - 1 / 2)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | 1 => exact le_rfl

/-- Voronoi cell `0` of `[0, 2]` under `noWitnessNN` is the closed interval `[0, 1]`. -/
theorem noWitness_voronoiCell_zero :
    voronoiCell noWitnessDomain noWitnessNN 0 = Set.Icc (0 : ℝ) 1 := by
  ext x
  simp only [mem_voronoiCell, noWitnessDomain_def, Set.mem_Icc, noWitnessNN_apply]
  split_ifs with hx
  · simp only [Fin.isValue, and_true, and_congr_right_iff]
    intro _
    exact ⟨fun _ ↦ hx, fun _ ↦ by linarith⟩
  · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_false, false_iff, not_and]
    intro _ hle
    exact hx hle

/-- Voronoi cell `1` of `[0, 2]` under `noWitnessNN` is the half-open interval `(1, 2]`. -/
theorem noWitness_voronoiCell_one :
    voronoiCell noWitnessDomain noWitnessNN 1 = Set.Ioc (1 : ℝ) 2 := by
  ext x
  simp only [mem_voronoiCell, noWitnessDomain_def, Set.mem_Icc, Set.mem_Ioc, noWitnessNN_apply]
  split_ifs with hx
  · simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, and_false, false_iff, not_and]
    intro hlt _
    linarith
  · push Not at hx
    simp only [and_true]
    exact ⟨fun ⟨_, h2⟩ ↦ ⟨hx, h2⟩, fun ⟨_, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Both Voronoi cells of `noWitnessDomain` are Lebesgue measurable. -/
theorem noWitness_measurableSet_voronoiCell (k : Fin 2) :
    MeasurableSet (voronoiCell noWitnessDomain noWitnessNN k) := by
  match k with
  | 0 =>
    rw [noWitness_voronoiCell_zero]
    exact measurableSet_Icc
  | 1 =>
    rw [noWitness_voronoiCell_one]
    exact measurableSet_Ioc

/-- Each Voronoi cell of `noWitnessDomain` has unit Lebesgue measure. -/
theorem noWitness_volume_voronoiCell (k : Fin 2) :
    volume (voronoiCell noWitnessDomain noWitnessNN k) = 1 := by
  match k with
  | 0 =>
    rw [noWitness_voronoiCell_zero, Real.volume_Icc]
    norm_num
  | 1 =>
    rw [noWitness_voronoiCell_one, Real.volume_Ioc]
    norm_num

/-- The domain `[0, 2]` has Lebesgue measure `2` (nonzero and finite). -/
theorem noWitness_volume_domain : volume noWitnessDomain = 2 := by
  rw [noWitnessDomain_def, Real.volume_Icc]
  norm_num

theorem noWitness_volume_domain_ne_zero : volume noWitnessDomain ≠ 0 := by
  rw [noWitness_volume_domain]
  norm_num

theorem noWitness_volume_domain_ne_top : volume noWitnessDomain ≠ ⊤ := by
  rw [noWitness_volume_domain]
  exact ENNReal.ofNat_ne_top

/-- `noWitnessCoarse` is a submesh of `noWitnessFine`. -/
theorem noWitness_nodes_subset : noWitnessCoarse.nodes ⊆ noWitnessFine.nodes := by
  intro x hx
  obtain ⟨k, rfl⟩ := (Mesh.mem_nodes noWitnessCoarse).mp hx
  rw [Mesh.mem_nodes]
  match k with
  | 0 => exact ⟨1, by rw [noWitnessFine_pos_one, noWitnessCoarse_pos_zero]⟩
  | 1 => exact ⟨3, by rw [noWitnessFine_pos_three, noWitnessCoarse_pos_one]⟩

/-- The refinement `noWitnessCoarse → noWitnessFine` is expansive. -/
theorem noWitness_isExpansive : IsExpansive noWitnessCoarse noWitnessFine :=
  isExpansive_of_nodes_subset noWitness_nodes_subset

/-- Every fine node in `noWitnessFine` has a unique nearest neighbour in `noWitnessCoarse`. -/
theorem noWitness_hasUniqueLeftNN : HasUniqueLeftNN noWitnessCoarse noWitnessFine := by
  rw [hasUniqueLeftNN_iff]
  intro j
  match j with
  | 0 =>
    refine ⟨0, ?_, fun k hk ↦ ?_⟩
    · dsimp only
      rw [leftArrow_iff, isNearestIn_iff]
      intro k'
      match k' with
      | 0 => exact le_rfl
      | 1 =>
        rw [noWitnessFine_pos_zero, noWitnessCoarse_pos_zero, noWitnessCoarse_pos_one,
          Real.dist_eq, Real.dist_eq]
        norm_num
    · match k with
      | 0 => rfl
      | 1 =>
        have hle := (isNearestIn_iff noWitnessCoarse _ _).mp
          ((leftArrow_iff noWitnessCoarse noWitnessFine 1 0).mp hk) 0
        rw [noWitnessFine_pos_zero, noWitnessCoarse_pos_zero, noWitnessCoarse_pos_one,
          Real.dist_eq, Real.dist_eq] at hle
        norm_num at hle
  | 1 =>
    refine ⟨0, ?_, fun k hk ↦ ?_⟩
    · dsimp only
      rw [leftArrow_iff, noWitnessFine_pos_one, ← noWitnessCoarse_pos_zero, isNearestIn_pos_iff]
    · dsimp only at hk
      rw [leftArrow_iff, noWitnessFine_pos_one, ← noWitnessCoarse_pos_zero,
        isNearestIn_pos_iff] at hk
      exact hk
  | 2 =>
    refine ⟨1, ?_, fun k hk ↦ ?_⟩
    · dsimp only
      rw [leftArrow_iff, isNearestIn_iff]
      intro k'
      match k' with
      | 0 =>
        rw [noWitnessFine_pos_two, noWitnessCoarse_pos_zero, noWitnessCoarse_pos_one,
          Real.dist_eq, Real.dist_eq]
        norm_num
      | 1 => exact le_rfl
    · match k with
      | 0 =>
        have hle := (isNearestIn_iff noWitnessCoarse _ _).mp
          ((leftArrow_iff noWitnessCoarse noWitnessFine 0 2).mp hk) 1
        rw [noWitnessFine_pos_two, noWitnessCoarse_pos_zero, noWitnessCoarse_pos_one,
          Real.dist_eq, Real.dist_eq] at hle
        norm_num at hle
      | 1 => rfl
  | 3 =>
    refine ⟨1, ?_, fun k hk ↦ ?_⟩
    · dsimp only
      rw [leftArrow_iff, noWitnessFine_pos_three, ← noWitnessCoarse_pos_one, isNearestIn_pos_iff]
    · dsimp only at hk
      rw [leftArrow_iff, noWitnessFine_pos_three, ← noWitnessCoarse_pos_one,
        isNearestIn_pos_iff] at hk
      exact hk

/-- Both directions between `noWitnessCoarse` and `noWitnessFine` have unique nearest
neighbours. -/
theorem noWitness_hasUniqueNN : HasUniqueNN noWitnessCoarse noWitnessFine :=
  (hasUniqueNN_iff noWitnessCoarse noWitnessFine).mpr
    ⟨noWitness_hasUniqueLeftNN, hasUniqueRightNN_of_nodes_subset noWitness_nodes_subset⟩

/-- Every node of `noWitnessFine` lies inside the domain `noWitnessDomain = [0, 2]`. -/
theorem noWitness_fine_pos_mem_domain (i_n : Fin 4) :
    noWitnessFine.pos i_n ∈ noWitnessDomain := by
  rw [noWitnessDomain_def, Set.mem_Icc]
  match i_n with
  | 0 => rw [noWitnessFine_pos_zero]; norm_num
  | 1 => rw [noWitnessFine_pos_one]; norm_num
  | 2 => rw [noWitnessFine_pos_two]; norm_num
  | 3 => rw [noWitnessFine_pos_three]; norm_num

/-- Non-degenerate concrete encoder affine layer for the Euclidean witness. -/
noncomputable def noWitnessEnc : AffineLayer 2 2 where
  weight := Matrix.of ![![(2 : ℝ), -1], ![1, 3]]
  bias := ![(1 / 2 : ℝ), -1 / 2]

/-- Non-degenerate concrete decoder affine layer for the Euclidean witness. -/
def noWitnessDec : AffineLayer 2 2 where
  weight := Matrix.of ![![(1 : ℝ), 2], ![-1, 4]]
  bias := ![(1 : ℝ), -2]

/-- The linear field `u(x) = x` is integrable on every Voronoi cell of `noWitnessDomain`. -/
theorem noWitness_integrableOn_voronoiCell (k : Fin 2) :
    IntegrableOn (fun x : ℝ ↦ x) (voronoiCell noWitnessDomain noWitnessNN k) volume := by
  match k with
  | 0 =>
    rw [noWitness_voronoiCell_zero]
    exact continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  | 1 =>
    rw [noWitness_voronoiCell_one]
    exact (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self

/-- Concrete verification of `noEncoder_eq_sum_voronoi_avg` on `(ℝ, volume)` for the non-constant
field `u(x) = x` and ReLU activation `max 0`. -/
theorem noWitness_noEncoder_eq_sum_voronoi_avg (i : Fin 2) :
    noEncoder noWitnessDomain volume noWitnessNN noWitnessEnc (fun t ↦ max 0 t)
      (fun x ↦ x) i =
      max 0 ((∑ k : Fin 2,
        noWitnessEnc.weight i k *
          ((volume (voronoiCell noWitnessDomain noWitnessNN k)).toReal)⁻¹ *
          ∫ x in voronoiCell noWitnessDomain noWitnessNN k, x ∂volume) +
        noWitnessEnc.bias i) :=
  noEncoder_eq_sum_voronoi_avg noWitnessDomain volume noWitnessNN noWitnessEnc
    (fun t ↦ max 0 t) (fun x ↦ x) i
    noWitness_measurableSet_voronoiCell noWitness_integrableOn_voronoiCell

/-- Concrete verification of `noEncoder_discrete_eq_gfnEncode0` on the Euclidean witness with a
non-constant discrete field `![1, 3, 2, 6]` and ReLU activation `max 0`. -/
theorem noWitness_noEncoder_discrete_eq_gfnEncode0 (i : Fin 2) :
    noEncoderDiscrete noWitnessCoarse noWitnessFine noWitnessEnc (fun t ↦ max 0 t)
      ![(1 : ℝ), 3, 2, 6] i =
      gfnEncode0 noWitnessCoarse noWitnessFine noWitnessEnc (fun t ↦ max 0 t)
        ![(1 : ℝ), 3, 2, 6] i :=
  noEncoder_discrete_eq_gfnEncode0 noWitness_isExpansive noWitness_hasUniqueLeftNN
    noWitnessEnc (fun t ↦ max 0 t) ![(1 : ℝ), 3, 2, 6] i

/-- Concrete verification of `noDecoder_eval_eq_gfnDecodeLast` at every node of `noWitnessFine`
for latent vector `![2, -1]`. -/
theorem noWitness_noDecoder_eval_eq_gfnDecodeLast (i_n : Fin 4) :
    noDecoder noWitnessDomain volume noWitnessNN noWitnessDec ![(2 : ℝ), -1]
      (noWitnessFine.pos i_n) =
      gfnDecodeLast noWitnessCoarse noWitnessFine noWitnessDec ![(2 : ℝ), -1] i_n :=
  noDecoder_eval_eq_gfnDecodeLast noWitness_volume_domain_ne_zero noWitness_volume_domain_ne_top
    (fun x _ ↦ noWitnessNN_isNearestIn x) noWitness_isExpansive noWitness_hasUniqueLeftNN
    noWitnessDec ![(2 : ℝ), -1] i_n (noWitness_fine_pos_mem_domain i_n)

/-- Joint intended-domain non-vacuity summary: all metric, measure-theoretic, expansive, and
unique-nearest-neighbour hypotheses of the neural operator encoder and decoder theorems hold
simultaneously on `([0, 2] ⊆ ℝ, volume)` with `noWitnessCoarse ⊂ noWitnessFine`. -/
theorem noWitness_joint_nonvacuity :
    (∀ x ∈ noWitnessDomain, IsNearestIn noWitnessCoarse x (noWitnessNN x)) ∧
    (∀ k : Fin 2, MeasurableSet (voronoiCell noWitnessDomain noWitnessNN k)) ∧
    (∀ k : Fin 2, volume (voronoiCell noWitnessDomain noWitnessNN k) = 1) ∧
    volume noWitnessDomain ≠ 0 ∧ volume noWitnessDomain ≠ ⊤ ∧
    IsExpansive noWitnessCoarse noWitnessFine ∧
    HasUniqueNN noWitnessCoarse noWitnessFine ∧
    (∀ i_n : Fin 4, noWitnessFine.pos i_n ∈ noWitnessDomain) :=
  ⟨fun x _ ↦ noWitnessNN_isNearestIn x,
   noWitness_measurableSet_voronoiCell,
   noWitness_volume_voronoiCell,
   noWitness_volume_domain_ne_zero,
   noWitness_volume_domain_ne_top,
   noWitness_isExpansive,
   noWitness_hasUniqueNN,
   noWitness_fine_pos_mem_domain⟩

end EuclideanWitness

end Papers.arxiv_2406_03569
