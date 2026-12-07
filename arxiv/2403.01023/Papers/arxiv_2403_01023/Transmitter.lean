module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Lav R.
   Varshney, "Federated Learning via Lattice Joint Source-Channel Coding", arXiv:2403.01023
   (v1), https://arxiv.org/abs/2403.01023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_01023.Defs

/-!
# FedCPU Transmitter Scheme, Lattice Properties, and Subtractive Dithering

Formalizes Sections II-B, II-C, and III-A of Seyed Mohammad Azimi-Abarghouyi and Lav R. Varshney,
*Federated Learning via Lattice Joint Source-Channel Coding*, `arXiv:2403.01023v1`:

1. Local SGD telescoping and `FedAvg` global update aggregation.
2. Lattice subgroup closure, nearest-point optimality and lattice-shift equivariance of `Q_Λ`,
   fundamental Voronoi region properties, and per-dimension second moment `σ_q^2` including
   dilation scaling `σ_q^2(ρ G) = ρ^2 σ_q^2(G)` (Definitions 1–4 and Section IV).
3. Empirical update normalization (`Δw_k = σ_k Δŵ_k + ϑ_k 1`, zero mean, unit per-dimension
   variance).
4. Subtractive lattice dithering (Crypto Lemma on `Ω(Q_Λ)`): exact uniform-distribution
   invariance of `(v + d) - Q_Λ(v + d)`, zero mean `𝔼[ε_k] = 0`, per-dimension second moment
   `𝔼[‖ε_k‖^2] / s = σ_q^2`, exact per-dimension transmit power decomposition, unconditional
   repaired bound `≤ 1 + 4 σ_q^2`, conditional bound under `𝔼[⟨d_k, ε_k⟩] ≤ 0`, and a
   concrete `s = 2` counterexample showing `𝔼[‖x_k‖^2] / s ≤ P` fails in general under the
   unadjusted scaling `√(P / (1 + 2 σ_q^2))`.

## Main declarations

- `Papers.arxiv_2403_01023.fedAvgLocalUpdate_eq_neg_smul_sum`,
  `Papers.arxiv_2403_01023.fedAvgGlobalModel_sub`
- `Papers.arxiv_2403_01023.generatorLattice_add_mem`,
  `Papers.arxiv_2403_01023.generatorLattice_zsmul_mem`,
  `Papers.arxiv_2403_01023.latticeQuantizer_isMinDist`,
  `Papers.arxiv_2403_01023.latticeQuantizer_map_add_mem`,
  `Papers.arxiv_2403_01023.latticeQuantizer_map_sub_mem`,
  `Papers.arxiv_2403_01023.latticeQuantizer_zero`,
  `Papers.arxiv_2403_01023.voronoiRegion_symm`,
  `Papers.arxiv_2403_01023.generatorPerDimSecondMoment_nonneg`,
  `Papers.arxiv_2403_01023.generatorPerDimSecondMoment_pos`,
  `Papers.arxiv_2403_01023.generatorPerDimSecondMoment_smul`
- `Papers.arxiv_2403_01023.empiricalVar_nonneg`,
  `Papers.arxiv_2403_01023.empiricalStd_nonneg`,
  `Papers.arxiv_2403_01023.empiricalStd_sq`,
  `Papers.arxiv_2403_01023.eq_empiricalStd_smul_normalizeUpdate_add_mean`,
  `Papers.arxiv_2403_01023.sum_normalizeUpdate_eq_zero`,
  `Papers.arxiv_2403_01023.norm_sq_normalizeUpdate_eq_dim`
- `Papers.arxiv_2403_01023.quantizedUpdate_sub_dither`,
  `Papers.arxiv_2403_01023.neg_quantizationError_mem_voronoiRegion`,
  `Papers.arxiv_2403_01023.setIntegral_subtractiveError_eq`,
  `Papers.arxiv_2403_01023.integral_quantizationError_eq_zero`,
  `Papers.arxiv_2403_01023.perDimMeanSq_quantizationError_eq`,
  `Papers.arxiv_2403_01023.transmitSignal_norm_sq_eq`,
  `Papers.arxiv_2403_01023.transmitSignal_perDimPower_le`,
  `Papers.arxiv_2403_01023.perDimMeanSq_quantizedUpdate_eq`,
  `Papers.arxiv_2403_01023.perDimMeanSq_transmitSignal_eq`,
  `Papers.arxiv_2403_01023.perDimMeanSq_quantizedUpdate_le`,
  `Papers.arxiv_2403_01023.perDimMeanSq_transmitSignal_le`,
  `Papers.arxiv_2403_01023.perDimMeanSq_transmitSignal_repaired_le`,
  `Papers.arxiv_2403_01023.perDimMeanSq_transmitSignal_le_of_inner_nonpos`,
  `Papers.arxiv_2403_01023.exists_counterexample_perDimMeanSq_transmitSignal_gt`

## Source correspondence

Corresponds to `isit_arXiv2.tex` (`arXiv:2403.01023v1`):
- `isit_arXiv2.tex:206-214`: `fedAvgLocalUpdate_eq_neg_smul_sum`,
  `fedAvgGlobalModel_sub`.
- `isit_arXiv2.tex:218-241` (Definitions 1–4): `generatorLattice_add_mem`,
  `generatorLattice_zsmul_mem`, `latticeQuantizer_isMinDist`, `latticeQuantizer_map_add_mem`,
  `voronoiRegion_symm`, `generatorPerDimSecondMoment_nonneg`, `generatorPerDimSecondMoment_pos`,
  `generatorPerDimSecondMoment_smul`.
- `isit_arXiv2.tex:251-274`: `eq_empiricalStd_smul_normalizeUpdate_add_mean`,
  `sum_normalizeUpdate_eq_zero`, `norm_sq_normalizeUpdate_eq_dim`,
  `quantizedUpdate_sub_dither`, `setIntegral_subtractiveError_eq`,
  `integral_quantizationError_eq_zero`, `perDimMeanSq_quantizationError_eq`,
  `transmitSignal_perDimPower_le`, `perDimMeanSq_quantizedUpdate_eq`,
  `perDimMeanSq_transmitSignal_eq`, `perDimMeanSq_quantizedUpdate_le`,
  `perDimMeanSq_transmitSignal_le`, `perDimMeanSq_transmitSignal_repaired_le`,
  `perDimMeanSq_transmitSignal_le_of_inner_nonpos`,
  `exists_counterexample_perDimMeanSq_transmitSignal_gt`.

## Formalization Notes

- In Section III-A Step 3–4 (`isit_arXiv2.tex:265, 271-273`), the manuscript writes
  `𝔼{‖ε_k‖^2} = σ_q^2` and `𝔼{‖x_k‖^2} ≤ ... = P` without dividing by the dimension `s`,
  whereas Definition 4 (`isit_arXiv2.tex:239`) defines `σ_q^2` as the per-dimension second
  moment `(∫_V ‖x‖^2) / (s ∫_V 1)`. Normalized per dimension, `perDimMeanSq_quantizationError_eq`
  proves `(1 / s) 𝔼[‖ε_k‖^2] = σ_q^2`.
- In Section III-A Step 4 (`isit_arXiv2.tex:271-273`), the claimed inequality
  `𝔼{‖Δw̄_k‖^2} / s ≤ 1 + 2 σ_q^2` (and hence `(1 / s) 𝔼[‖x_k‖^2] ≤ P` under the scaling
  `√(P / (1 + 2 σ_q^2))`) omits the dither–error cross-term `2 𝔼[⟨d_k, ε_k⟩] / s`
  (`perDimMeanSq_quantizedUpdate_eq`). In general `𝔼[⟨d_k, ε_k⟩]` can be strictly positive:
  `exists_counterexample_perDimMeanSq_transmitSignal_gt` exhibits `G = 2 I_2` (`σ_q^2 = 1 / 3`)
  and `Δw = (1, -1)` where `(1 / 2) 𝔼[‖Δw̄‖^2] = 2 > 5 / 3 = 1 + 2 σ_q^2` and
  `(1 / 2) 𝔼[‖x‖^2] = (6 / 5) P > P`. Unconditionally, `‖d_k + ε_k‖^2 ≤ 2 ‖d_k‖^2 + 2 ‖ε_k‖^2`
  yields `(1 / s) 𝔼[‖Δw̄_k‖^2] ≤ 1 + 4 σ_q^2` (`perDimMeanSq_quantizedUpdate_le`), so the
  repaired scaling `√(P / (1 + 4 σ_q^2))` satisfies `(1 / s) 𝔼[‖x_k‖^2] ≤ P` unconditionally
  (`perDimMeanSq_transmitSignal_repaired_le`), while the original scaling satisfies `≤ P`
  whenever `𝔼[⟨d_k, ε_k⟩] ≤ 0` (`perDimMeanSq_transmitSignal_le_of_inner_nonpos`) or
  pathwise when `‖Δw̄_k‖^2 / s ≤ 1 + 2 σ_q^2` (`transmitSignal_perDimPower_le`).
-/

public section

open Filter Function MeasureTheory Module PaperLib Set Submodule
open scoped ENNReal Matrix NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2403_01023

section LearningAlgorithmProps

/-- Telescoping identity for local SGD updates (`isit_arXiv2.tex:208-209`):
`Δw_{k,t} = - μ_t ∑_{i=0}^{τ-1} ∇F_k(w_{k,t,i}, ξ_k^i)`. -/
theorem fedAvgLocalUpdate_eq_neg_smul_sum {s : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (μ : ℝ) (w0 : EuclideanSpace ℝ (Fin s)) (τ : ℕ) :
    fedAvgLocalUpdate grad μ w0 τ =
      -μ • ∑ i ∈ Finset.range τ, grad i (fedAvgLocalIterate grad μ w0 i) := by
  rw [fedAvgLocalUpdate_def, fedAvgLocalIterate_zero]
  induction τ with
  | zero => simp
  | succ n ih =>
    rw [fedAvgLocalIterate_succ, Finset.sum_range_succ, smul_add, sub_sub,
      add_comm (μ • grad n (fedAvgLocalIterate grad μ w0 n)), ← sub_sub, ih, neg_smul]
    abel_nf
    rw [smul_assoc]

/-- One-round global model increment `w_{G,t+1} - w_{G,t} = (1 / K) ∑_{k=1}^K Δw_{k,t}`
(Eq. (2), `isit_arXiv2.tex:212`). -/
theorem fedAvgGlobalModel_sub {K s : ℕ}
    (grad : ℕ → Fin K → ℕ → EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (μ : ℕ → ℝ) (τ : ℕ) (wG0 : EuclideanSpace ℝ (Fin s)) (t : ℕ) :
    fedAvgGlobalModel grad μ τ wG0 (t + 1) - fedAvgGlobalModel grad μ τ wG0 t =
      fedAvgIdealGlobalUpdate fun k ↦
        fedAvgLocalUpdate (grad t k) (μ t) (fedAvgGlobalModel grad μ τ wG0 t) τ := by
  rw [fedAvgGlobalModel_succ, add_sub_cancel_left]

end LearningAlgorithmProps

section LatticeProperties

/-- Closure of `generatorLattice G` under addition (Definition 1, `isit_arXiv2.tex:221`). -/
theorem generatorLattice_add_mem {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    {x y : EuclideanSpace ℝ (Fin s)}
    (hx : x ∈ generatorLattice G) (hy : y ∈ generatorLattice G) :
    x + y ∈ generatorLattice G :=
  (generatorLattice G).add_mem hx hy

/-- Closure of `generatorLattice G` under integer scalar multiplication (Definition 1,
`isit_arXiv2.tex:221`). -/
theorem generatorLattice_zsmul_mem {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    (a : ℤ) {x : EuclideanSpace ℝ (Fin s)} (hx : x ∈ generatorLattice G) :
    a • x ∈ generatorLattice G :=
  (generatorLattice G).smul_mem a hx

/-- `latticeQuantizer G hG` is a Borel-measurable minimum-distance lattice quantizer for
`generatorLattice G` (Definition 2, `isit_arXiv2.tex:225-229`). -/
theorem latticeQuantizer_isMinDist {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) :
    @InformationTheory.IsMinDistQuantizer (EuclideanSpace ℝ (Fin s)) _ _
      (generatorLattice G) (latticeQuantizer G hG) := by
  rw [generatorLattice_def,
    show latticeQuantizer G hG =
      @InformationTheory.lexVoronoiQuantizer s G.euclideanColLattice
        (Matrix.discreteTopology_euclideanColLattice hG) from funext (latticeQuantizer_def G hG)]
  exact @InformationTheory.isMinDistQuantizer_lexVoronoiQuantizer s G.euclideanColLattice
    (Matrix.discreteTopology_euclideanColLattice hG)

private lemma latticeQuantizer_isMinDist_colLattice {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) :
    @InformationTheory.IsMinDistQuantizer (EuclideanSpace ℝ (Fin s)) _ _
      G.euclideanColLattice (latticeQuantizer G hG) := by
  simpa only [generatorLattice_def] using latticeQuantizer_isMinDist G hG

/-- Every quantized point `Q_Λ(x)` belongs to `generatorLattice G`. -/
theorem latticeQuantizer_mem {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin s)) :
    latticeQuantizer G hG x ∈ generatorLattice G :=
  (latticeQuantizer_isMinDist G hG).map_mem x

/-- Nearest-point Euclidean distance optimality `‖x - Q_Λ(x)‖ ≤ ‖x - λ‖` for all `λ ∈ Λ`
(Definition 2, `isit_arXiv2.tex:228`). -/
theorem norm_sub_latticeQuantizer_le {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin s)) {y : EuclideanSpace ℝ (Fin s)} (hy : y ∈ generatorLattice G) :
    ‖x - latticeQuantizer G hG x‖ ≤ ‖x - y‖ :=
  (latticeQuantizer_isMinDist G hG).norm_sub_le x hy

/-- Squared-distance optimality `‖x - Q_Λ(x)‖^2 ≤ ‖x - λ‖^2` for all `λ ∈ Λ` (Definition 2,
`isit_arXiv2.tex:228`). -/
theorem norm_sq_sub_latticeQuantizer_le {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin s)) {y : EuclideanSpace ℝ (Fin s)} (hy : y ∈ generatorLattice G) :
    ‖x - latticeQuantizer G hG x‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
  sq_le_sq' (by linarith [norm_nonneg (x - latticeQuantizer G hG x), norm_nonneg (x - y)])
    (norm_sub_latticeQuantizer_le G hG x hy)

/-- Lattice-translation equivariance `Q_Λ(x + λ) = Q_Λ(x) + λ` for `λ ∈ Λ`. -/
theorem latticeQuantizer_map_add_mem {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin s)) {y : EuclideanSpace ℝ (Fin s)} (hy : y ∈ generatorLattice G) :
    latticeQuantizer G hG (x + y) = latticeQuantizer G hG x + y :=
  (latticeQuantizer_isMinDist G hG).map_add_mem x hy

/-- Lattice-translation subtraction equivariance `Q_Λ(x - λ) = Q_Λ(x) - λ` for `λ ∈ Λ`. -/
theorem latticeQuantizer_map_sub_mem {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin s)) {y : EuclideanSpace ℝ (Fin s)} (hy : y ∈ generatorLattice G) :
    latticeQuantizer G hG (x - y) = latticeQuantizer G hG x - y :=
  (latticeQuantizer_isMinDist G hG).map_sub_mem x hy

/-- `Q_Λ(0) = 0`. -/
@[simp]
theorem latticeQuantizer_zero {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) :
    latticeQuantizer G hG 0 = 0 := by
  have h := (latticeQuantizer_isMinDist G hG).norm_sub_le 0 (generatorLattice G).zero_mem
  simp only [zero_sub, norm_neg, sub_zero, norm_zero] at h
  exact norm_le_zero_iff.mp h

/-- `0 ∈ voronoiRegion G` (Definition 3, `isit_arXiv2.tex:233-236`). -/
theorem zero_mem_voronoiRegion {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) :
    (0 : EuclideanSpace ℝ (Fin s)) ∈ voronoiRegion G := by
  rw [voronoiRegion_def]
  exact ZLattice.zero_mem_voronoiCell (generatorLattice G)

/-- Central symmetry `x ∈ V → -x ∈ V` of `voronoiRegion G`. -/
theorem voronoiRegion_symm {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∈ voronoiRegion G) :
    -x ∈ voronoiRegion G := by
  rw [voronoiRegion_def] at hx ⊢
  exact ZLattice.neg_mem_voronoiCell hx

/-- Tie-broken Voronoi region `quantizerVoronoiRegion G hG` is a subset of `voronoiRegion G` and
agrees with it almost everywhere (`isit_arXiv2.tex:233-236`). -/
theorem quantizerVoronoiRegion_ae_eq_voronoiRegion {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) :
    quantizerVoronoiRegion G hG =ᵐ[volume] voronoiRegion G := by
  have hdisc := Matrix.discreteTopology_euclideanColLattice hG
  have hlat := @Matrix.isZLattice_euclideanColLattice s G hG hdisc
  rw [quantizerVoronoiRegion_def, voronoiRegion_def, generatorLattice_def]
  exact @InformationTheory.IsMinDistQuantizer.quantizerRegion_ae_eq_voronoiCell _ _ _ _ _ _
    G.euclideanColLattice hdisc hlat _ (latticeQuantizer_isMinDist_colLattice G hG)

/-- Nonnegativity of `generatorPerDimSecondMoment G` (Definition 4, `isit_arXiv2.tex:238-241`). -/
theorem generatorPerDimSecondMoment_nonneg {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) :
    0 ≤ generatorPerDimSecondMoment G := by
  rw [generatorPerDimSecondMoment_def, latticePerDimSecondMoment_def]
  exact div_nonneg (InformationTheory.voronoiSecondMoment_nonneg _) (Nat.cast_nonneg s)

/-- Strict positivity of `generatorPerDimSecondMoment G` in positive dimension `0 < s` for
nonsingular `G` (`G.det ≠ 0`). -/
theorem generatorPerDimSecondMoment_pos {s : ℕ} (hs : 0 < s) (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) :
    0 < generatorPerDimSecondMoment G := by
  have hdisc := Matrix.discreteTopology_euclideanColLattice hG
  have hlat := @Matrix.isZLattice_euclideanColLattice s G hG hdisc
  have hQ := latticeQuantizer_isMinDist_colLattice G hG
  rw [generatorPerDimSecondMoment_def, latticePerDimSecondMoment_def, generatorLattice_def,
    ← @InformationTheory.IsMinDistQuantizer.quantizerSecondMoment_eq_voronoiSecondMoment _ _ _ _ _ _
      G.euclideanColLattice hdisc hlat _ hQ]
  refine div_pos (@InformationTheory.quantizerSecondMoment_pos _ _ _ _ _ _ (by simpa using hs)
    G.euclideanColLattice hdisc hlat _ hQ.toIsLatticeQuantizer ?_) (Nat.cast_pos.mpr hs)
  exact (@InformationTheory.integrableOn_norm_sq_voronoiCell _ _ _ _ _ _
    G.euclideanColLattice hdisc hlat).congr_set_ae
    (@InformationTheory.IsMinDistQuantizer.quantizerRegion_ae_eq_voronoiCell _ _ _ _ _ _
      G.euclideanColLattice hdisc hlat _ hQ)

/-- Scaling of `generatorLattice` under scalar dilation `ρ • G` (Section IV,
`isit_arXiv2.tex:494-497`). -/
theorem generatorLattice_smul {s : ℕ} (ρ : ℝ) (G : Matrix (Fin s) (Fin s) ℝ) :
    generatorLattice (ρ • G) = ρ • generatorLattice G := by
  ext x
  rw [mem_generatorLattice_iff, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨WithLp.toLp 2 (G *ᵥ fun j ↦ (z j : ℝ)),
      (mem_generatorLattice_iff G _).mpr ⟨z, rfl⟩, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := (mem_generatorLattice_iff G y).mp hy
    refine ⟨z, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Quadratic scaling of the per-dimension second moment under lattice dilation `ρ • G` (`0 < ρ`,
Section IV, `isit_arXiv2.tex:494-497`): `σ_q^2(ρ G) = ρ^2 σ_q^2(G)`. -/
theorem generatorPerDimSecondMoment_smul {s : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) :
    generatorPerDimSecondMoment (ρ • G) = ρ ^ 2 * generatorPerDimSecondMoment G := by
  have hdisc : DiscreteTopology G.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hG
  have hlat : IsZLattice ℝ G.euclideanColLattice :=
    @Matrix.isZLattice_euclideanColLattice s G hG hdisc
  rw [generatorPerDimSecondMoment_def, generatorPerDimSecondMoment_def,
    latticePerDimSecondMoment_def, latticePerDimSecondMoment_def,
    generatorLattice_smul ρ G, generatorLattice_def,
    @InformationTheory.voronoiSecondMoment_smul _ _ _ _ _ _ G.euclideanColLattice hdisc hlat ρ hρ,
    mul_div_assoc]

end LatticeProperties

section NormalizationProperties

/-- Nonnegativity of empirical variance `σ_k^2` (`isit_arXiv2.tex:255`). -/
theorem empiricalVar_nonneg {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) :
    0 ≤ empiricalVar Δw := by
  rw [empiricalVar_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg s)

/-- Nonnegativity of empirical standard deviation `σ_k`. -/
theorem empiricalStd_nonneg {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) :
    0 ≤ empiricalStd Δw := by
  rw [empiricalStd_def]
  exact Real.sqrt_nonneg _

/-- `σ_k^2 = σ_k ^ 2` (`isit_arXiv2.tex:255`). -/
theorem empiricalStd_sq {s : ℕ} (Δw : EuclideanSpace ℝ (Fin s)) :
    empiricalStd Δw ^ 2 = empiricalVar Δw := by
  rw [empiricalStd_def]
  exact Real.sq_sqrt (empiricalVar_nonneg Δw)

/-- Exact reconstruction `Δw_k = σ_k Δŵ_k + ϑ_k 1` whenever `σ_k ≠ 0` (`isit_arXiv2.tex:253`). -/
theorem eq_empiricalStd_smul_normalizeUpdate_add_mean {s : ℕ}
    (Δw : EuclideanSpace ℝ (Fin s)) (hσ : empiricalStd Δw ≠ 0) :
    Δw = empiricalStd Δw • normalizeUpdate Δw +
      empiricalMean Δw • WithLp.toLp 2 (fun _ : Fin s ↦ (1 : ℝ)) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, normalizeUpdate_apply, mul_one]
  rw [mul_div_cancel₀ _ hσ, sub_add_cancel]

/-- Zero-mean property `(1 / s) ∑_{i=1}^s (Δŵ_k)_i = 0` for `0 < s` (`isit_arXiv2.tex:253`). -/
theorem sum_normalizeUpdate_eq_zero {s : ℕ} (hs : 0 < s) (Δw : EuclideanSpace ℝ (Fin s)) :
    ∑ i : Fin s, normalizeUpdate Δw i = 0 := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  simp only [normalizeUpdate_apply, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [empiricalMean_def, mul_div_cancel₀ _ hs0, sub_self, zero_div]

/-- Unit per-dimension variance `(1 / s) ‖Δŵ_k‖^2 = 1` whenever `0 < s` and `σ_k ≠ 0`
(`isit_arXiv2.tex:253-255`). -/
theorem perDimNormSq_normalizeUpdate_eq_one {s : ℕ} (hs : 0 < s)
    (Δw : EuclideanSpace ℝ (Fin s)) (hσ : empiricalStd Δw ≠ 0) :
    ‖normalizeUpdate Δw‖ ^ 2 / (s : ℝ) = 1 := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hvar0 : empiricalVar Δw ≠ 0 := by
    rw [← empiricalStd_sq]; exact pow_ne_zero 2 hσ
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, normalizeUpdate_apply, div_pow, ← Finset.sum_div]
  rw [div_div, mul_comm (empiricalStd Δw ^ 2), ← div_div, ← empiricalVar_def, empiricalStd_sq,
    div_self hvar0]

/-- Total squared Euclidean norm `‖Δŵ_k‖^2 = s` whenever `0 < s` and `σ_k ≠ 0`. -/
theorem norm_sq_normalizeUpdate_eq_dim {s : ℕ} (hs : 0 < s)
    (Δw : EuclideanSpace ℝ (Fin s)) (hσ : empiricalStd Δw ≠ 0) :
    ‖normalizeUpdate Δw‖ ^ 2 = (s : ℝ) := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  exact (div_eq_one_iff_eq hs0).mp (perDimNormSq_normalizeUpdate_eq_one hs Δw hσ)

end NormalizationProperties

section DitherAndCryptoLemma

/-- Subtractive dither decomposition `Q_Λ(Δŵ_k + d_k) - d_k = Δŵ_k + ε_k`
(`isit_arXiv2.tex:265`). -/
theorem quantizedUpdate_sub_dither {s : ℕ}
    (Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (ΔwHat d : EuclideanSpace ℝ (Fin s)) :
    quantizedUpdate Q ΔwHat d - d = ΔwHat + quantizationError Q ΔwHat d := by
  rw [quantizationError_def]
  abel

/-- Negated quantization error `-ε_k = (Δŵ_k + d_k) - Q_Λ(Δŵ_k + d_k)` always lies in the
fundamental Voronoi region `voronoiRegion G` (`isit_arXiv2.tex:265`). -/
theorem neg_quantizationError_mem_voronoiRegion {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) (ΔwHat d : EuclideanSpace ℝ (Fin s)) :
    -quantizationError (latticeQuantizer G hG) ΔwHat d ∈ voronoiRegion G := by
  have heq : -quantizationError (latticeQuantizer G hG) ΔwHat d =
      (ΔwHat + d) - latticeQuantizer G hG (ΔwHat + d) := by
    rw [quantizationError_def, quantizedUpdate_def]
    abel
  rw [heq, voronoiRegion_def]
  exact (latticeQuantizer_isMinDist G hG).sub_map_mem_voronoiCell (ΔwHat + d)

/-- **Zamir–Feder Crypto Lemma (general lattice quantizer)**: for any lattice quantizer `Q`
of a countable lattice `L ⊆ ℝ^s`, any fixed `v ∈ ℝ^s`, and any Borel-measurable function
`f : ℝ^s → F` integrable on `Ω(Q)`, integrating `f ((v + d) - Q (v + d))` over `Ω(Q)` equals
`∫ u in Ω(Q), f u`. -/
theorem setIntegral_subtractiveError_of_isLatticeQuantizer {s : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin s))} [Countable L]
    {Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)}
    (hQ : InformationTheory.IsLatticeQuantizer L Q)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [SecondCountableTopology F] [BorelSpace F]
    (v : EuclideanSpace ℝ (Fin s)) {f : EuclideanSpace ℝ (Fin s) → F}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn f (InformationTheory.quantizerRegion Q) volume) :
    ∫ d in InformationTheory.quantizerRegion Q, f ((v + d) - Q (v + d)) =
      ∫ u in InformationTheory.quantizerRegion Q, f u := by
  let A : L → Set (EuclideanSpace ℝ (Fin s)) :=
    fun y ↦ InformationTheory.quantizerRegion Q ∩
      (fun d ↦ Q (v + d)) ⁻¹' {(y : EuclideanSpace ℝ (Fin s))}
  let B : L → Set (EuclideanSpace ℝ (Fin s)) :=
    fun y ↦ InformationTheory.quantizerRegion Q ∩
      (fun u ↦ Q (u - v)) ⁻¹' {-(y : EuclideanSpace ℝ (Fin s))}
  have hA_meas : ∀ y, MeasurableSet (A y) := fun _ ↦
    hQ.measurableSet_quantizerRegion.inter
      ((hQ.measurable.comp (measurable_const.add measurable_id)) (measurableSet_singleton _))
  have hB_meas : ∀ y, MeasurableSet (B y) := fun _ ↦
    hQ.measurableSet_quantizerRegion.inter
      ((hQ.measurable.comp (measurable_id.sub measurable_const)) (measurableSet_singleton _))
  have hA_disj : Pairwise (Disjoint on A) := fun _ _ hne ↦ Set.disjoint_left.mpr
    fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
  have hB_disj : Pairwise (Disjoint on B) := fun _ _ hne ↦ Set.disjoint_left.mpr
    fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ hne (Subtype.ext (neg_injective (h₁.symm.trans h₂)))
  have hA_union : (⋃ y, A y) = InformationTheory.quantizerRegion Q := Set.ext fun d ↦
    ⟨fun h ↦ by obtain ⟨_, hx, _⟩ := Set.mem_iUnion.mp h; exact hx,
      fun hd ↦ Set.mem_iUnion.mpr ⟨⟨Q (v + d), hQ.map_mem _⟩, hd, rfl⟩⟩
  have hB_union : (⋃ y, B y) = InformationTheory.quantizerRegion Q := Set.ext fun u ↦
    ⟨fun h ↦ by obtain ⟨_, hx, _⟩ := Set.mem_iUnion.mp h; exact hx,
      fun hu ↦ Set.mem_iUnion.mpr ⟨⟨-Q (u - v), L.neg_mem (hQ.map_mem _)⟩, hu, by simp⟩⟩
  have himg_eq : ∀ y : L, ((fun d ↦ d + (v - (y : EuclideanSpace ℝ (Fin s)))) '' A y) = B y :=
    fun y ↦ Set.ext fun u ↦ by
      simp only [A, B, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        InformationTheory.mem_quantizerRegion_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨d, ⟨hd0, hdy⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have h1 : d + (v - (y : EuclideanSpace ℝ (Fin s))) = (v + d) - (y : _) := by abel
          rw [h1, hQ.map_sub_mem _ y.2, hdy, sub_self]
        · have h2 : d + (v - (y : EuclideanSpace ℝ (Fin s))) - v = d - (y : _) := by abel
          rw [h2, hQ.map_sub_mem d y.2, hd0, zero_sub]
      · rintro ⟨hu0, huv⟩
        refine ⟨u - (v - (y : EuclideanSpace ℝ (Fin s))), ⟨?_, ?_⟩, sub_add_cancel u _⟩
        · have h1 : u - (v - (y : EuclideanSpace ℝ (Fin s))) = (u - v) + (y : _) := by abel
          rw [h1, hQ.map_add_mem _ y.2, huv, neg_add_cancel]
        · have h2 : v + (u - (v - (y : EuclideanSpace ℝ (Fin s)))) = u + (y : _) := by abel
          rw [h2, hQ.map_add_mem u y.2, hu0, zero_add]
  have hpiece : ∀ y : L,
      ∫ d in A y, f ((v + d) - Q (v + d)) = ∫ u in B y, f u := fun y ↦ by
    have hcongr : ∫ d in A y, f ((v + d) - Q (v + d)) =
        ∫ d in A y, f (d + (v - (y : EuclideanSpace ℝ (Fin s)))) := by
      refine setIntegral_congr_fun (hA_meas y) fun d hd ↦ ?_
      have hdy : Q (v + d) = (y : EuclideanSpace ℝ (Fin s)) := hd.2
      rw [hdy, show (v + d) - (y : EuclideanSpace ℝ (Fin s)) =
        d + (v - (y : EuclideanSpace ℝ (Fin s))) by abel]
    rw [hcongr, ← himg_eq y]
    exact ((MeasureTheory.measurePreserving_add_right (volume : Measure _)
        (v - (y : EuclideanSpace ℝ (Fin s))))
      |>.setIntegral_image_emb
        (measurableEmbedding_addRight (v - (y : EuclideanSpace ℝ (Fin s)))) f (A y)).symm
  have hIntA : IntegrableOn (fun d ↦ f ((v + d) - Q (v + d)))
      (InformationTheory.quantizerRegion Q) volume := by
    have hmeasA : Measurable (fun d ↦ f ((v + d) - Q (v + d))) :=
      hf_meas.comp ((measurable_const.add measurable_id).sub
        (hQ.measurable.comp (measurable_const.add measurable_id)))
    refine ⟨hmeasA.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hlin : ∫⁻ d in InformationTheory.quantizerRegion Q, ‖f ((v + d) - Q (v + d))‖ₑ =
        ∫⁻ u in InformationTheory.quantizerRegion Q, ‖f u‖ₑ := by
      calc ∫⁻ d in InformationTheory.quantizerRegion Q, ‖f ((v + d) - Q (v + d))‖ₑ
          = ∑' y : L, ∫⁻ d in A y, ‖f ((v + d) - Q (v + d))‖ₑ := by
              rw [← hA_union, lintegral_iUnion hA_meas hA_disj]
        _ = ∑' y : L, ∫⁻ d in A y, ‖f (d + (v - (y : EuclideanSpace ℝ (Fin s))))‖ₑ :=
              tsum_congr fun y ↦ setLIntegral_congr_fun (hA_meas y) fun d hd ↦ by
                have hdy : Q (v + d) = (y : EuclideanSpace ℝ (Fin s)) := hd.2
                rw [hdy, show (v + d) - (y : EuclideanSpace ℝ (Fin s)) =
                  d + (v - (y : EuclideanSpace ℝ (Fin s))) by abel]
        _ = ∑' y : L, ∫⁻ u in B y, ‖f u‖ₑ := tsum_congr fun y ↦ by
              rw [← himg_eq y]
              exact (MeasureTheory.measurePreserving_add_right (volume : Measure _)
                  (v - (y : EuclideanSpace ℝ (Fin s))))
                |>.setLIntegral_comp_emb
                  (measurableEmbedding_addRight (v - (y : EuclideanSpace ℝ (Fin s))))
                  (fun u ↦ ‖f u‖ₑ) (A y)
        _ = ∫⁻ u in InformationTheory.quantizerRegion Q, ‖f u‖ₑ := by
              rw [← hB_union, lintegral_iUnion hB_meas hB_disj]
    rw [hlin]
    exact hasFiniteIntegral_iff_eNorm.mp hf_int.hasFiniteIntegral
  have hA_eq : ∫ d in InformationTheory.quantizerRegion Q, f ((v + d) - Q (v + d)) =
      ∑' y : L, ∫ d in A y, f ((v + d) - Q (v + d)) := by
    rw [← hA_union]
    exact integral_iUnion hA_meas hA_disj (hA_union ▸ hIntA)
  have hB_eq : ∫ u in InformationTheory.quantizerRegion Q, f u =
      ∑' y : L, ∫ u in B y, f u := by
    rw [← hB_union]
    exact integral_iUnion hB_meas hB_disj (hB_union ▸ hf_int)
  rw [hA_eq, hB_eq]
  exact tsum_congr hpiece

/-- **Zamir–Feder Crypto Lemma (integral invariance)**: for any fixed `v ∈ ℝ^s` and any
Borel-measurable function `f : ℝ^s → F` into a Banach space `F` that is Bochner-integrable on
`Ω(Q_Λ)`, integrating `f ((v + d) - Q_Λ(v + d))` over `Ω(Q_Λ)` equals `∫ u in Ω(Q_Λ), f u`. -/
theorem setIntegral_subtractiveError_eq {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [SecondCountableTopology F] [BorelSpace F]
    (v : EuclideanSpace ℝ (Fin s)) {f : EuclideanSpace ℝ (Fin s) → F}
    (hf_meas : Measurable f)
    (hf_int : IntegrableOn f (quantizerVoronoiRegion G hG) volume) :
    ∫ d in quantizerVoronoiRegion G hG,
      f ((v + d) - latticeQuantizer G hG (v + d)) =
      ∫ u in quantizerVoronoiRegion G hG, f u := by
  have _ : Countable (generatorLattice G) := by
    have hdisc : DiscreteTopology (generatorLattice G) := by
      rw [generatorLattice_def]
      exact Matrix.discreteTopology_euclideanColLattice hG
    exact countable_of_Lindelof_of_discrete
  rw [quantizerVoronoiRegion_def] at hf_int ⊢
  exact setIntegral_subtractiveError_of_isLatticeQuantizer
    (latticeQuantizer_isMinDist G hG).toIsLatticeQuantizer v hf_meas hf_int

/-- Unbiasedness of subtractive lattice quantization error `𝔼[ε_k] = 0` over uniform dither
`d_k ∈ Ω(Q_Λ)` (`isit_arXiv2.tex:265, 388`). -/
theorem integral_quantizationError_eq_zero {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    (ΔwHat : EuclideanSpace ℝ (Fin s)) :
    ∫ d in quantizerVoronoiRegion G hG, quantizationError (latticeQuantizer G hG) ΔwHat d = 0 := by
  have hdisc : DiscreteTopology G.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hG
  have hlat : IsZLattice ℝ G.euclideanColLattice :=
    @Matrix.isZLattice_euclideanColLattice s G hG hdisc
  have hInt : IntegrableOn (fun u : EuclideanSpace ℝ (Fin s) ↦ -u)
      (quantizerVoronoiRegion G hG) volume :=
    ((@InformationTheory.integrableOn_id_voronoiCell _ _ _ _ _ _
      G.euclideanColLattice hdisc hlat).congr_set_ae
      (by
        simpa only [voronoiRegion_def, generatorLattice_def] using
          quantizerVoronoiRegion_ae_eq_voronoiRegion G hG)).neg
  have heq : (fun d ↦ quantizationError (latticeQuantizer G hG) ΔwHat d) =
      fun d ↦ -((ΔwHat + d) - latticeQuantizer G hG (ΔwHat + d)) := by
    ext d; rw [quantizationError_def, quantizedUpdate_def]; abel_nf
  rw [heq, setIntegral_subtractiveError_eq G hG ΔwHat (f := fun u ↦ -u) measurable_neg hInt,
    integral_neg, setIntegral_congr_set (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG),
    voronoiRegion_def, generatorLattice_def, InformationTheory.integral_voronoiCell_eq_zero,
    neg_zero]

/-- Exact per-dimension second moment `(1 / s) 𝔼[‖ε_k‖^2] = σ_q^2` of the subtractive
quantization error over uniform dither `d_k ∈ Ω(Q_Λ)` (`isit_arXiv2.tex:265`). -/
theorem perDimMeanSq_quantizationError_eq {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0)
    (ΔwHat : EuclideanSpace ℝ (Fin s)) :
    (∫ d in quantizerVoronoiRegion G hG,
      ‖quantizationError (latticeQuantizer G hG) ΔwHat d‖ ^ 2) /
      ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)) =
      generatorPerDimSecondMoment G := by
  have hdisc : DiscreteTopology G.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hG
  have hlat : IsZLattice ℝ G.euclideanColLattice :=
    @Matrix.isZLattice_euclideanColLattice s G hG hdisc
  have hInt : IntegrableOn (fun u : EuclideanSpace ℝ (Fin s) ↦ ‖u‖ ^ 2)
      (quantizerVoronoiRegion G hG) volume :=
    (@InformationTheory.integrableOn_norm_sq_voronoiCell _ _ _ _ _ _
      G.euclideanColLattice hdisc hlat).congr_set_ae
      (by
        simpa only [voronoiRegion_def, generatorLattice_def] using
          quantizerVoronoiRegion_ae_eq_voronoiRegion G hG)
  have heq : (fun d ↦ ‖quantizationError (latticeQuantizer G hG) ΔwHat d‖ ^ 2) =
      fun d ↦ ‖(ΔwHat + d) - latticeQuantizer G hG (ΔwHat + d)‖ ^ 2 := by
    ext d
    rw [show quantizationError (latticeQuantizer G hG) ΔwHat d =
        -((ΔwHat + d) - latticeQuantizer G hG (ΔwHat + d)) by
      rw [quantizationError_def, quantizedUpdate_def]; abel_nf, norm_neg]
  rw [heq, setIntegral_subtractiveError_eq G hG ΔwHat (f := fun u ↦ ‖u‖ ^ 2)
      (continuous_norm.pow 2).measurable hInt,
    setIntegral_congr_set (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG),
    measureReal_congr (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG),
    ← div_div, div_right_comm, voronoiRegion_def,
    ← InformationTheory.voronoiSecondMoment_def, ← latticePerDimSecondMoment_def,
    ← generatorPerDimSecondMoment_def]

end DitherAndCryptoLemma

section PowerConstraint

/-- Exact norm identity for the scaled transmit vector `x_k = √(P / (1 + 2 σ_q^2)) Δw̄_k`
(`isit_arXiv2.tex:269-273`). -/
theorem transmitSignal_norm_sq_eq {s : ℕ} {P sq : ℝ} (hP : 0 ≤ P) (hsq : 0 ≤ sq)
    (wBar : EuclideanSpace ℝ (Fin s)) :
    ‖transmitSignal P sq wBar‖ ^ 2 = (P / (1 + 2 * sq)) * ‖wBar‖ ^ 2 := by
  have hden : 0 < 1 + 2 * sq := by linarith
  rw [transmitSignal_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (div_nonneg hP hden.le)]

/-- Expansion of `‖Δw̄_k‖^2 = ‖(Δŵ_k + d_k) + ε_k‖^2` (`isit_arXiv2.tex:272`). -/
theorem quantizedUpdate_norm_sq_eq {s : ℕ}
    (Q : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s))
    (ΔwHat d : EuclideanSpace ℝ (Fin s)) :
    ‖quantizedUpdate Q ΔwHat d‖ ^ 2 =
      ‖ΔwHat + d‖ ^ 2 + 2 * ⟪ΔwHat + d, quantizationError Q ΔwHat d⟫ +
        ‖quantizationError Q ΔwHat d‖ ^ 2 := by
  have hdecomp : quantizedUpdate Q ΔwHat d = (ΔwHat + d) + quantizationError Q ΔwHat d := by
    rw [quantizationError_def]; abel
  rw [hdecomp, norm_add_sq_real]

/-- Per-dimension transmit power bound `‖x_k‖^2 / s ≤ P` (`isit_arXiv2.tex:272-273`) whenever
the quantized codeword per-dimension power satisfies `‖Δw̄_k‖^2 / s ≤ 1 + 2 σ_q^2`. -/
theorem transmitSignal_perDimPower_le {s : ℕ} {P sq : ℝ} (hP : 0 ≤ P) (hsq : 0 ≤ sq)
    {wBar : EuclideanSpace ℝ (Fin s)} (hwBar : ‖wBar‖ ^ 2 / (s : ℝ) ≤ 1 + 2 * sq) :
    ‖transmitSignal P sq wBar‖ ^ 2 / (s : ℝ) ≤ P := by
  have hden : 0 < 1 + 2 * sq := by linarith
  rw [transmitSignal_norm_sq_eq hP hsq, mul_div_assoc]
  calc (P / (1 + 2 * sq)) * (‖wBar‖ ^ 2 / (s : ℝ))
      ≤ (P / (1 + 2 * sq)) * (1 + 2 * sq) :=
        mul_le_mul_of_nonneg_left hwBar (div_nonneg hP hden.le)
    _ = P := div_mul_cancel₀ P hden.ne'

private lemma voronoiRegion_norm_bound {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ voronoiRegion G, ‖y‖ ≤ R := by
  have hdisc : DiscreteTopology G.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hG
  have _ : IsZLattice ℝ G.euclideanColLattice :=
    @Matrix.isZLattice_euclideanColLattice s G hG hdisc
  have hcmp : IsCompact (voronoiRegion G) := by
    rw [voronoiRegion_def, generatorLattice_def]
    exact ZLattice.isCompact_voronoiCell G.euclideanColLattice
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
    (0 : EuclideanSpace ℝ (Fin s))).mp hcmp.isBounded
  refine ⟨R, ?_, fun y hy ↦ mem_closedBall_zero_iff.mp (hR hy)⟩
  exact (norm_nonneg (0 : EuclideanSpace ℝ (Fin s))).trans
    (mem_closedBall_zero_iff.mp (hR (zero_mem_voronoiRegion G)))

private lemma volume_quantizerVoronoiRegion_lt_top {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) :
    volume (quantizerVoronoiRegion G hG) < ⊤ := by
  have hdisc := Matrix.discreteTopology_euclideanColLattice hG
  have hlat := @Matrix.isZLattice_euclideanColLattice s G hG hdisc
  rw [quantizerVoronoiRegion_def]
  exact (@InformationTheory.IsLatticeQuantizer.volume_quantizerRegion_ne_top _ _ _ _ _ _
    G.euclideanColLattice hdisc hlat _
    (latticeQuantizer_isMinDist_colLattice G hG).toIsLatticeQuantizer).lt_top

private lemma volume_real_quantizerVoronoiRegion_pos {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) :
    0 < volume.real (quantizerVoronoiRegion G hG) := by
  have hdisc := Matrix.discreteTopology_euclideanColLattice hG
  have hlat := @Matrix.isZLattice_euclideanColLattice s G hG hdisc
  rw [quantizerVoronoiRegion_def]
  exact @InformationTheory.IsLatticeQuantizer.volume_real_quantizerRegion_pos _ _ _ _ _ _
    G.euclideanColLattice hdisc hlat _
    (latticeQuantizer_isMinDist_colLattice G hG).toIsLatticeQuantizer

private lemma integrableOn_quantizerRegion_of_bound {s : ℕ} (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [SecondCountableTopology F] [BorelSpace F]
    {f : EuclideanSpace ℝ (Fin s) → F} (hf : Measurable f) (C : ℝ)
    (hC : ∀ d ∈ quantizerVoronoiRegion G hG, ‖f d‖ ≤ C) :
    IntegrableOn f (quantizerVoronoiRegion G hG) volume := by
  have hmeas : MeasurableSet (quantizerVoronoiRegion G hG) := by
    rw [quantizerVoronoiRegion_def]
    exact (latticeQuantizer_isMinDist G hG).measurableSet_quantizerRegion
  have : IsFiniteMeasure (volume.restrict (quantizerVoronoiRegion G hG)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using volume_quantizerVoronoiRegion_lt_top G hG⟩
  exact MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hmeas hC)

private lemma integral_norm_sq_quantizerVoronoiRegion {s : ℕ} (hs : 0 < s)
    (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) :
    ∫ d in quantizerVoronoiRegion G hG, ‖d‖ ^ 2 =
      (s : ℝ) * generatorPerDimSecondMoment G * volume.real (quantizerVoronoiRegion G hG) := by
  have hden0 : (s : ℝ) * volume.real (quantizerVoronoiRegion G hG) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hs.ne') (volume_real_quantizerVoronoiRegion_pos G hG).ne'
  have hmom : (∫ d in quantizerVoronoiRegion G hG, ‖d‖ ^ 2) /
      ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)) = generatorPerDimSecondMoment G := by
    rw [setIntegral_congr_set (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG),
      measureReal_congr (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG),
      ← div_div, div_right_comm, voronoiRegion_def,
      ← InformationTheory.voronoiSecondMoment_def, ← latticePerDimSecondMoment_def,
      ← generatorPerDimSecondMoment_def]
  exact ((div_eq_iff hden0).mp hmom).trans (by ring)

private lemma integral_norm_sq_quantizationError {s : ℕ} (hs : 0 < s)
    (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) (ΔwHat : EuclideanSpace ℝ (Fin s)) :
    ∫ d in quantizerVoronoiRegion G hG,
        ‖quantizationError (latticeQuantizer G hG) ΔwHat d‖ ^ 2 =
      (s : ℝ) * generatorPerDimSecondMoment G * volume.real (quantizerVoronoiRegion G hG) := by
  have hden0 : (s : ℝ) * volume.real (quantizerVoronoiRegion G hG) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hs.ne') (volume_real_quantizerVoronoiRegion_pos G hG).ne'
  exact ((div_eq_iff hden0).mp (perDimMeanSq_quantizationError_eq G hG ΔwHat)).trans (by ring)

/-- **Exact expected per-dimension codeword power decomposition** over uniform dither
`d_k ∈ Ω(Q_Λ)` (`isit_arXiv2.tex:271-273`):
`(1 / s) 𝔼[‖Δw̄_k‖^2] = 1 + 2 σ_q^2 + (2 / s) 𝔼[⟨d_k, ε_k⟩]`. -/
theorem perDimMeanSq_quantizedUpdate_eq {s : ℕ} (hs : 0 < s) (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) (Δw : EuclideanSpace ℝ (Fin s)) (hσ : empiricalStd Δw ≠ 0) :
    (∫ d in quantizerVoronoiRegion G hG,
        ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2) /
      ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)) =
      1 + 2 * generatorPerDimSecondMoment G +
        (2 * ∫ d in quantizerVoronoiRegion G hG,
          ⟪d, quantizationError (latticeQuantizer G hG) (normalizeUpdate Δw) d⟫) /
        ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)) := by
  set Q := latticeQuantizer G hG
  set Ω := quantizerVoronoiRegion G hG
  set ΔwHat := normalizeUpdate Δw
  set sq := generatorPerDimSecondMoment G
  have hQ := latticeQuantizer_isMinDist_colLattice G hG
  have hvol_pos : 0 < volume.real Ω := volume_real_quantizerVoronoiRegion_pos G hG
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hden0 : (s : ℝ) * volume.real Ω ≠ 0 := mul_ne_zero hs0 hvol_pos.ne'
  obtain ⟨R, hR0, hR⟩ := voronoiRegion_norm_bound G hG
  have hd_bd : ∀ d ∈ Ω, ‖d‖ ≤ R := fun d hd ↦ by
    apply hR
    rw [voronoiRegion_def, generatorLattice_def]
    exact hQ.quantizerRegion_subset_voronoiCell ((quantizerVoronoiRegion_def G hG).symm ▸ hd)
  have hε_bd : ∀ d : EuclideanSpace ℝ (Fin s), ‖quantizationError Q ΔwHat d‖ ≤ R := fun d ↦ by
    rw [← norm_neg]
    exact hR _ (neg_quantizationError_mem_voronoiRegion G hG ΔwHat d)
  have hQ_meas : Measurable Q := hQ.measurable
  have hwBar_meas : Measurable (fun d ↦ quantizedUpdate Q ΔwHat d) := by
    simp_rw [quantizedUpdate_def]
    exact hQ_meas.comp (measurable_const.add measurable_id)
  have hε_meas : Measurable (fun d ↦ quantizationError Q ΔwHat d) := by
    simp_rw [quantizationError_def]
    exact (hwBar_meas.sub measurable_id).sub measurable_const
  have hInt_id : IntegrableOn (fun d : EuclideanSpace ℝ (Fin s) ↦ d) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG measurable_id R hd_bd
  have hInt_ε : IntegrableOn (fun d ↦ quantizationError Q ΔwHat d) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG hε_meas R fun d _ ↦ hε_bd d
  have hInt_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin s) ↦ ‖ΔwHat‖ ^ 2) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG measurable_const (‖ΔwHat‖ ^ 2) fun _ _ ↦ by
      simp [Real.norm_of_nonneg (sq_nonneg _)]
  have hInt_wd : IntegrableOn (fun d ↦ 2 * ⟪ΔwHat, d⟫) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG
      (measurable_const.mul
        (continuous_inner.measurable.comp (measurable_const.prodMk measurable_id)))
      (2 * (‖ΔwHat‖ * R)) fun d hd ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm ΔwHat d).trans
            (mul_le_mul_of_nonneg_left (hd_bd d hd) (norm_nonneg _)))
          (by norm_num)
  have hInt_wε : IntegrableOn (fun d ↦ 2 * ⟪ΔwHat, quantizationError Q ΔwHat d⟫) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG
      (measurable_const.mul (continuous_inner.measurable.comp (measurable_const.prodMk hε_meas)))
      (2 * (‖ΔwHat‖ * R)) fun d _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm ΔwHat _).trans
            (mul_le_mul_of_nonneg_left (hε_bd d) (norm_nonneg _)))
          (by norm_num)
  have hInt_d2 : IntegrableOn (fun d : EuclideanSpace ℝ (Fin s) ↦ ‖d‖ ^ 2) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG (continuous_norm.pow 2).measurable (R ^ 2)
      fun d hd ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg d]) (hd_bd d hd)
  have hInt_dε : IntegrableOn (fun d ↦ 2 * ⟪d, quantizationError Q ΔwHat d⟫) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG
      (measurable_const.mul (continuous_inner.measurable.comp (measurable_id.prodMk hε_meas)))
      (2 * (R * R)) fun d hd ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm d _).trans
            (mul_le_mul (hd_bd d hd) (hε_bd d) (norm_nonneg _) hR0))
          (by norm_num)
  have hInt_ε2 : IntegrableOn (fun d ↦ ‖quantizationError Q ΔwHat d‖ ^ 2) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG ((continuous_norm.pow 2).measurable.comp hε_meas)
      (R ^ 2) fun d _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg (quantizationError Q ΔwHat d)]) (hε_bd d)
  have hpw : (fun d ↦ ‖quantizedUpdate Q ΔwHat d‖ ^ 2) =
      fun d ↦ ‖ΔwHat‖ ^ 2 + 2 * ⟪ΔwHat, d⟫ + 2 * ⟪ΔwHat, quantizationError Q ΔwHat d⟫ +
        ‖d‖ ^ 2 + 2 * ⟪d, quantizationError Q ΔwHat d⟫ +
        ‖quantizationError Q ΔwHat d‖ ^ 2 := by
    ext d
    rw [quantizedUpdate_norm_sq_eq, norm_add_sq_real, inner_add_left]
    ring
  have h1 : ∫ _ in Ω, ‖ΔwHat‖ ^ 2 = (s : ℝ) * volume.real Ω := by
    rw [setIntegral_const, smul_eq_mul, norm_sq_normalizeUpdate_eq_dim hs Δw hσ, mul_comm]
  have h2 : ∫ d in Ω, 2 * ⟪ΔwHat, d⟫ = 0 := by
    have hinner : ∫ d in Ω, ⟪ΔwHat, d⟫ = 0 := by
      change ∫ d in Ω, (innerSL ℝ ΔwHat) d = 0
      rw [(innerSL ℝ ΔwHat).integral_comp_comm hInt_id,
        setIntegral_congr_set (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG),
        voronoiRegion_def, InformationTheory.integral_voronoiCell_eq_zero, map_zero]
    rw [integral_const_mul, hinner, mul_zero]
  have h3 : ∫ d in Ω, 2 * ⟪ΔwHat, quantizationError Q ΔwHat d⟫ = 0 := by
    have hinner : ∫ d in Ω, ⟪ΔwHat, quantizationError Q ΔwHat d⟫ = 0 := by
      change ∫ d in Ω, (innerSL ℝ ΔwHat) (quantizationError Q ΔwHat d) = 0
      rw [(innerSL ℝ ΔwHat).integral_comp_comm hInt_ε,
        integral_quantizationError_eq_zero G hG ΔwHat, map_zero]
    rw [integral_const_mul, hinner, mul_zero]
  have h4 : ∫ d in Ω, ‖d‖ ^ 2 = (s : ℝ) * sq * volume.real Ω :=
    integral_norm_sq_quantizerVoronoiRegion hs G hG
  have h5 : ∫ d in Ω, ‖quantizationError Q ΔwHat d‖ ^ 2 = (s : ℝ) * sq * volume.real Ω :=
    integral_norm_sq_quantizationError hs G hG ΔwHat
  have hsplit : ∫ d in Ω, ‖quantizedUpdate Q ΔwHat d‖ ^ 2 =
      (∫ _ in Ω, ‖ΔwHat‖ ^ 2) + (∫ d in Ω, 2 * ⟪ΔwHat, d⟫) +
        (∫ d in Ω, 2 * ⟪ΔwHat, quantizationError Q ΔwHat d⟫) +
        (∫ d in Ω, ‖d‖ ^ 2) + (∫ d in Ω, 2 * ⟪d, quantizationError Q ΔwHat d⟫) +
        (∫ d in Ω, ‖quantizationError Q ΔwHat d‖ ^ 2) := by
    have he1 := integral_add
      (hInt_c.add hInt_wd |>.add hInt_wε |>.add hInt_d2 |>.add hInt_dε) hInt_ε2
    have he2 := integral_add (hInt_c.add hInt_wd |>.add hInt_wε |>.add hInt_d2) hInt_dε
    have he3 := integral_add (hInt_c.add hInt_wd |>.add hInt_wε) hInt_d2
    have he4 := integral_add (hInt_c.add hInt_wd) hInt_wε
    have he5 := integral_add hInt_c hInt_wd
    dsimp only [Pi.add_apply] at he1 he2 he3 he4
    rw [hpw, he1, he2, he3, he4, he5]
  rw [hsplit, h1, h2, h3, h4, h5, integral_const_mul]
  field_simp [hden0]
  ring

/-- **Exact expected per-dimension transmit power identity** over uniform dither
`d_k ∈ Ω(Q_Λ)` (`isit_arXiv2.tex:271-273`). -/
theorem perDimMeanSq_transmitSignal_eq {s : ℕ} (hs : 0 < s) (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) (Δw : EuclideanSpace ℝ (Fin s)) (hσ : empiricalStd Δw ≠ 0)
    {P : ℝ} (hP : 0 ≤ P) :
    (∫ d in quantizerVoronoiRegion G hG,
        ‖transmitSignal P (generatorPerDimSecondMoment G)
          (quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d)‖ ^ 2) /
      ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)) =
      (P / (1 + 2 * generatorPerDimSecondMoment G)) *
        (1 + 2 * generatorPerDimSecondMoment G +
          (2 * ∫ d in quantizerVoronoiRegion G hG,
            ⟪d, quantizationError (latticeQuantizer G hG) (normalizeUpdate Δw) d⟫) /
          ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG))) := by
  have hsq : 0 ≤ generatorPerDimSecondMoment G := generatorPerDimSecondMoment_nonneg G
  have hpw : (fun d ↦ ‖transmitSignal P (generatorPerDimSecondMoment G)
      (quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d)‖ ^ 2) =
      fun d ↦ (P / (1 + 2 * generatorPerDimSecondMoment G)) *
        ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2 := by
    ext d
    exact transmitSignal_norm_sq_eq hP hsq _
  rw [hpw, integral_const_mul, mul_div_assoc, perDimMeanSq_quantizedUpdate_eq hs G hG Δw hσ]

/-- **Unconditional upper bound on expected codeword power** over uniform dither `d_k ∈ Ω(Q_Λ)`:
`(1 / s) 𝔼[‖Δw̄_k‖^2] ≤ 1 + 4 σ_q^2` (unconditional repair of `isit_arXiv2.tex:272`). -/
theorem perDimMeanSq_quantizedUpdate_le {s : ℕ} (hs : 0 < s) (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) (Δw : EuclideanSpace ℝ (Fin s)) (hσ : empiricalStd Δw ≠ 0) :
    (∫ d in quantizerVoronoiRegion G hG,
        ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2) /
      ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)) ≤
      1 + 4 * generatorPerDimSecondMoment G := by
  set Q := latticeQuantizer G hG
  set Ω := quantizerVoronoiRegion G hG
  set ΔwHat := normalizeUpdate Δw
  set sq := generatorPerDimSecondMoment G
  have hQ := latticeQuantizer_isMinDist_colLattice G hG
  have hvol_pos : 0 < volume.real Ω := volume_real_quantizerVoronoiRegion_pos G hG
  have hden_pos : 0 < (s : ℝ) * volume.real Ω := mul_pos (Nat.cast_pos.mpr hs) hvol_pos
  obtain ⟨R, hR0, hR⟩ := voronoiRegion_norm_bound G hG
  have hd_bd : ∀ d ∈ Ω, ‖d‖ ≤ R := fun d hd ↦ by
    apply hR
    rw [voronoiRegion_def, generatorLattice_def]
    exact hQ.quantizerRegion_subset_voronoiCell ((quantizerVoronoiRegion_def G hG).symm ▸ hd)
  have hε_bd : ∀ d : EuclideanSpace ℝ (Fin s), ‖quantizationError Q ΔwHat d‖ ≤ R := fun d ↦ by
    rw [← norm_neg]
    exact hR _ (neg_quantizationError_mem_voronoiRegion G hG ΔwHat d)
  have hε_meas : Measurable (fun d ↦ quantizationError Q ΔwHat d) := by
    simp_rw [quantizationError_def, quantizedUpdate_def]
    exact ((hQ.measurable.comp (measurable_const.add measurable_id)).sub measurable_id).sub
      measurable_const
  have hInt_d2 : IntegrableOn (fun d : EuclideanSpace ℝ (Fin s) ↦ ‖d‖ ^ 2) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG (continuous_norm.pow 2).measurable (R ^ 2)
      fun d hd ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg d]) (hd_bd d hd)
  have hInt_dε : IntegrableOn (fun d ↦ 2 * ⟪d, quantizationError Q ΔwHat d⟫) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG
      (measurable_const.mul (continuous_inner.measurable.comp (measurable_id.prodMk hε_meas)))
      (2 * (R * R)) fun d hd ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm d _).trans
            (mul_le_mul (hd_bd d hd) (hε_bd d) (norm_nonneg _) hR0))
          (by norm_num)
  have hInt_ε2 : IntegrableOn (fun d ↦ ‖quantizationError Q ΔwHat d‖ ^ 2) Ω volume :=
    integrableOn_quantizerRegion_of_bound G hG ((continuous_norm.pow 2).measurable.comp hε_meas)
      (R ^ 2) fun d _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg (quantizationError Q ΔwHat d)]) (hε_bd d)
  have hpw_le : ∀ d : EuclideanSpace ℝ (Fin s),
      2 * ⟪d, quantizationError Q ΔwHat d⟫ ≤
        ‖d‖ ^ 2 + ‖quantizationError Q ΔwHat d‖ ^ 2 := fun d ↦ by
    have h0 : 0 ≤ ‖d - quantizationError Q ΔwHat d‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at h0
    linarith
  have hΩ_meas : MeasurableSet Ω := by
    dsimp only [Ω]
    rw [quantizerVoronoiRegion_def]
    exact hQ.measurableSet_quantizerRegion
  have hmono : ∫ d in Ω, 2 * ⟪d, quantizationError Q ΔwHat d⟫ ≤
      ∫ d in Ω, (‖d‖ ^ 2 + ‖quantizationError Q ΔwHat d‖ ^ 2) :=
    setIntegral_mono_on hInt_dε (hInt_d2.add hInt_ε2) hΩ_meas fun d _ ↦ hpw_le d
  have h4 : ∫ d in Ω, ‖d‖ ^ 2 = (s : ℝ) * sq * volume.real Ω :=
    integral_norm_sq_quantizerVoronoiRegion hs G hG
  have h5 : ∫ d in Ω, ‖quantizationError Q ΔwHat d‖ ^ 2 = (s : ℝ) * sq * volume.real Ω :=
    integral_norm_sq_quantizationError hs G hG ΔwHat
  have hadd : ∫ d in Ω, (‖d‖ ^ 2 + ‖quantizationError Q ΔwHat d‖ ^ 2) =
      (∫ d in Ω, ‖d‖ ^ 2) + ∫ d in Ω, ‖quantizationError Q ΔwHat d‖ ^ 2 :=
    integral_add hInt_d2 hInt_ε2
  have hcross_le : (2 * ∫ d in Ω, ⟪d, quantizationError Q ΔwHat d⟫) /
      ((s : ℝ) * volume.real Ω) ≤ 2 * sq := by
    rw [integral_const_mul] at hmono
    rw [hadd, h4, h5] at hmono
    rw [div_le_iff₀ hden_pos]
    linarith
  rw [perDimMeanSq_quantizedUpdate_eq hs G hG Δw hσ]
  linarith

/-- **Unconditional average transmit power bound** under the manuscript's scaling
`√(P / (1 + 2 σ_q^2))`: `(1 / s) 𝔼[‖x_k‖^2] ≤ ((1 + 4 σ_q^2) / (1 + 2 σ_q^2)) P`. -/
theorem perDimMeanSq_transmitSignal_le {s : ℕ} (hs : 0 < s) (G : Matrix (Fin s) (Fin s) ℝ)
    (hG : G.det ≠ 0) (Δw : EuclideanSpace ℝ (Fin s)) (hσ : empiricalStd Δw ≠ 0)
    {P : ℝ} (hP : 0 ≤ P) :
    (∫ d in quantizerVoronoiRegion G hG,
        ‖transmitSignal P (generatorPerDimSecondMoment G)
          (quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d)‖ ^ 2) /
      ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)) ≤
      ((1 + 4 * generatorPerDimSecondMoment G) /
        (1 + 2 * generatorPerDimSecondMoment G)) * P := by
  have hsq : 0 ≤ generatorPerDimSecondMoment G := generatorPerDimSecondMoment_nonneg G
  have hden : 0 < 1 + 2 * generatorPerDimSecondMoment G := by linarith
  have hpw : (fun d ↦ ‖transmitSignal P (generatorPerDimSecondMoment G)
      (quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d)‖ ^ 2) =
      fun d ↦ (P / (1 + 2 * generatorPerDimSecondMoment G)) *
        ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2 := by
    ext d
    exact transmitSignal_norm_sq_eq hP hsq _
  rw [hpw, integral_const_mul, mul_div_assoc]
  calc (P / (1 + 2 * generatorPerDimSecondMoment G)) *
        ((∫ d in quantizerVoronoiRegion G hG,
          ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2) /
          ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)))
      ≤ (P / (1 + 2 * generatorPerDimSecondMoment G)) *
          (1 + 4 * generatorPerDimSecondMoment G) :=
        mul_le_mul_of_nonneg_left (perDimMeanSq_quantizedUpdate_le hs G hG Δw hσ)
          (div_nonneg hP hden.le)
    _ = ((1 + 4 * generatorPerDimSecondMoment G) /
          (1 + 2 * generatorPerDimSecondMoment G)) * P := by ring

/-- **Repaired average transmit power bound**: using the scaling factor `√(P / (1 + 4 σ_q^2))`
instead of `√(P / (1 + 2 σ_q^2))`, the per-dimension average transmit power satisfies
`(1 / s) 𝔼[‖x_k‖^2] ≤ P` unconditionally for every nonsingular lattice and every non-constant
update vector. -/
theorem perDimMeanSq_transmitSignal_repaired_le {s : ℕ} (hs : 0 < s)
    (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) (Δw : EuclideanSpace ℝ (Fin s))
    (hσ : empiricalStd Δw ≠ 0) {P : ℝ} (hP : 0 ≤ P) :
    let sq := generatorPerDimSecondMoment G
    let xRep : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) := fun d ↦
      Real.sqrt (P / (1 + 4 * sq)) •
        quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d
    (∫ d in quantizerVoronoiRegion G hG, ‖xRep d‖ ^ 2) /
      ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)) ≤ P := by
  dsimp only
  have hsq : 0 ≤ generatorPerDimSecondMoment G := generatorPerDimSecondMoment_nonneg G
  have hden : 0 < 1 + 4 * generatorPerDimSecondMoment G := by linarith
  have hpw : (fun d ↦ ‖Real.sqrt (P / (1 + 4 * generatorPerDimSecondMoment G)) •
      quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2) =
      fun d ↦ (P / (1 + 4 * generatorPerDimSecondMoment G)) *
        ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2 := by
    ext d
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg hP hden.le)]
  rw [hpw, integral_const_mul, mul_div_assoc]
  calc (P / (1 + 4 * generatorPerDimSecondMoment G)) *
        ((∫ d in quantizerVoronoiRegion G hG,
          ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2) /
          ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)))
      ≤ (P / (1 + 4 * generatorPerDimSecondMoment G)) *
          (1 + 4 * generatorPerDimSecondMoment G) :=
        mul_le_mul_of_nonneg_left (perDimMeanSq_quantizedUpdate_le hs G hG Δw hσ)
          (div_nonneg hP hden.le)
    _ = P := div_mul_cancel₀ P hden.ne'

/-- **Conditional average transmit power bound** (`isit_arXiv2.tex:271-273`): whenever the
dither–error cross-correlation satisfies `∫_{Ω(Q_Λ)} ⟨d_k, ε_k(d_k)⟩ ≤ 0`, the original scaling
`√(P / (1 + 2 σ_q^2)) Δw̄_k` achieves `(1 / s) 𝔼[‖x_k‖^2] ≤ P`. -/
theorem perDimMeanSq_transmitSignal_le_of_inner_nonpos {s : ℕ} (hs : 0 < s)
    (G : Matrix (Fin s) (Fin s) ℝ) (hG : G.det ≠ 0) (Δw : EuclideanSpace ℝ (Fin s))
    (hσ : empiricalStd Δw ≠ 0) {P : ℝ} (hP : 0 ≤ P)
    (hcross : ∫ d in quantizerVoronoiRegion G hG,
      ⟪d, quantizationError (latticeQuantizer G hG) (normalizeUpdate Δw) d⟫ ≤ 0) :
    (∫ d in quantizerVoronoiRegion G hG,
        ‖transmitSignal P (generatorPerDimSecondMoment G)
          (quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d)‖ ^ 2) /
      ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)) ≤ P := by
  have hsq : 0 ≤ generatorPerDimSecondMoment G := generatorPerDimSecondMoment_nonneg G
  have hden : 0 < 1 + 2 * generatorPerDimSecondMoment G := by linarith
  have hden_pos : 0 < (s : ℝ) * volume.real (quantizerVoronoiRegion G hG) :=
    mul_pos (Nat.cast_pos.mpr hs) (volume_real_quantizerVoronoiRegion_pos G hG)
  have hterm_nonpos : (2 * ∫ d in quantizerVoronoiRegion G hG,
      ⟪d, quantizationError (latticeQuantizer G hG) (normalizeUpdate Δw) d⟫) /
      ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hcross)
      hden_pos.le
  rw [perDimMeanSq_transmitSignal_eq hs G hG Δw hσ hP]
  calc (P / (1 + 2 * generatorPerDimSecondMoment G)) *
        (1 + 2 * generatorPerDimSecondMoment G +
          (2 * ∫ d in quantizerVoronoiRegion G hG,
            ⟪d, quantizationError (latticeQuantizer G hG) (normalizeUpdate Δw) d⟫) /
          ((s : ℝ) * volume.real (quantizerVoronoiRegion G hG)))
      ≤ (P / (1 + 2 * generatorPerDimSecondMoment G)) *
          (1 + 2 * generatorPerDimSecondMoment G) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hP hden.le)
    _ = P := div_mul_cancel₀ P hden.ne'

private lemma box_two_eq_preimage (S₀ S₁ : Set ℝ) :
    {d : EuclideanSpace ℝ (Fin 2) | d 0 ∈ S₀ ∧ d 1 ∈ S₁} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        Set.univ.pi (Fin.cases S₀ (fun _ ↦ S₁)) := by
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.toLp_symm_apply,
    Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two]
  rfl

private lemma measurableSet_box_two {S₀ S₁ : Set ℝ} (hS₀ : MeasurableSet S₀)
    (hS₁ : MeasurableSet S₁) :
    MeasurableSet {d : EuclideanSpace ℝ (Fin 2) | d 0 ∈ S₀ ∧ d 1 ∈ S₁} := by
  rw [box_two_eq_preimage]
  exact (MeasurableSet.univ_pi (Fin.cases hS₀ (fun _ ↦ hS₁))).preimage
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurable

private lemma volume_box_two {S₀ S₁ : Set ℝ} (hS₀ : MeasurableSet S₀)
    (hS₁ : MeasurableSet S₁) :
    volume {d : EuclideanSpace ℝ (Fin 2) | d 0 ∈ S₀ ∧ d 1 ∈ S₁} =
      volume S₀ * volume S₁ := by
  rw [box_two_eq_preimage,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi (Fin.cases hS₀ (fun _ ↦ hS₁))).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]
  rfl

private lemma setIntegral_box_two {S₀ S₁ : Set ℝ} (hS₀ : MeasurableSet S₀)
    (hS₁ : MeasurableSet S₁) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (c : ℝ) (hf : ∀ d, d 0 ∈ S₀ ∧ d 1 ∈ S₁ → f d = c) :
    ∫ d : EuclideanSpace ℝ (Fin 2) in {d | d 0 ∈ S₀ ∧ d 1 ∈ S₁}, f d =
      c * (volume.real S₀ * volume.real S₁) := by
  have hcongr : ∫ d : EuclideanSpace ℝ (Fin 2) in {d | d 0 ∈ S₀ ∧ d 1 ∈ S₁}, f d =
      ∫ _ in {d : EuclideanSpace ℝ (Fin 2) | d 0 ∈ S₀ ∧ d 1 ∈ S₁}, c :=
    setIntegral_congr_fun (measurableSet_box_two hS₀ hS₁) hf
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
    volume_box_two hS₀ hS₁, ENNReal.toReal_mul]
  rfl

private lemma volume_box_two_eq_zero_left {S₀ S₁ : Set ℝ} (hS₀ : MeasurableSet S₀)
    (hS₁ : MeasurableSet S₁) (h0 : volume S₀ = 0) :
    volume {d : EuclideanSpace ℝ (Fin 2) | d 0 ∈ S₀ ∧ d 1 ∈ S₁} = 0 := by
  rw [volume_box_two hS₀ hS₁, h0, zero_mul]

private lemma volume_box_two_eq_zero_right {S₀ S₁ : Set ℝ} (hS₀ : MeasurableSet S₀)
    (hS₁ : MeasurableSet S₁) (h0 : volume S₁ = 0) :
    volume {d : EuclideanSpace ℝ (Fin 2) | d 0 ∈ S₀ ∧ d 1 ∈ S₁} = 0 := by
  rw [volume_box_two hS₀ hS₁, h0, mul_zero]

private lemma latticeQuantizer_two_smul_one_eq {u y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ generatorLattice ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (hcoord0 : ∀ z₀ : ℤ, 2 * (z₀ : ℝ) ≠ y₀ 0 → |u 0 - y₀ 0| < |u 0 - 2 * (z₀ : ℝ)|)
    (hcoord1 : ∀ z₁ : ℤ, 2 * (z₁ : ℝ) ≠ y₀ 1 → |u 1 - y₀ 1| < |u 1 - 2 * (z₁ : ℝ)|) :
    latticeQuantizer ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num) u = y₀ := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hG : G.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  by_contra hne
  have hmem := latticeQuantizer_mem G hG u
  obtain ⟨z, hz⟩ := (mem_generatorLattice_iff G _).mp hmem
  have hz0 : latticeQuantizer G hG u 0 = 2 * (z 0 : ℝ) := by
    rw [← hz]
    simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz1 : latticeQuantizer G hG u 1 = 2 * (z 1 : ℝ) := by
    rw [← hz]
    simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsq_lt : ‖u - y₀‖ ^ 2 < ‖u - latticeQuantizer G hG u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, PiLp.sub_apply, hz0, hz1]
    have hc0 : |u 0 - y₀ 0| ^ 2 ≤ |u 0 - 2 * (z 0 : ℝ)| ^ 2 := by
      by_cases h0 : 2 * (z 0 : ℝ) = y₀ 0
      · rw [h0]
      · exact sq_le_sq' (by linarith [abs_nonneg (u 0 - y₀ 0), abs_nonneg (u 0 - 2 * (z 0 : ℝ))])
          (hcoord0 (z 0) h0).le
    have hc1 : |u 1 - y₀ 1| ^ 2 ≤ |u 1 - 2 * (z 1 : ℝ)| ^ 2 := by
      by_cases h1 : 2 * (z 1 : ℝ) = y₀ 1
      · rw [h1]
      · exact sq_le_sq' (by linarith [abs_nonneg (u 1 - y₀ 1), abs_nonneg (u 1 - 2 * (z 1 : ℝ))])
          (hcoord1 (z 1) h1).le
    have hdiff : 2 * (z 0 : ℝ) ≠ y₀ 0 ∨ 2 * (z 1 : ℝ) ≠ y₀ 1 := by
      by_contra hboth
      push Not at hboth
      apply hne
      ext i
      fin_cases i
      · exact hz0.trans hboth.1
      · exact hz1.trans hboth.2
    rcases hdiff with h0 | h1
    · have hs0 : |u 0 - y₀ 0| ^ 2 < |u 0 - 2 * (z 0 : ℝ)| ^ 2 :=
        sq_lt_sq'
          (by linarith [abs_nonneg (u 0 - y₀ 0), abs_nonneg (u 0 - 2 * (z 0 : ℝ)),
            hcoord0 (z 0) h0])
          (hcoord0 (z 0) h0)
      linarith
    · have hs1 : |u 1 - y₀ 1| ^ 2 < |u 1 - 2 * (z 1 : ℝ)| ^ 2 :=
        sq_lt_sq'
          (by linarith [abs_nonneg (u 1 - y₀ 1), abs_nonneg (u 1 - 2 * (z 1 : ℝ)),
            hcoord1 (z 1) h1])
          (hcoord1 (z 1) h1)
      linarith
  have hle := norm_sq_sub_latticeQuantizer_le G hG u hy₀
  linarith

/-- **Counterexample to the unconditioned expectation bound in Section III-A Step 4**
(`isit_arXiv2.tex:271-273`): for `s = 2`, `G = 2 I_2` (`σ_q^2 = 1 / 3`), and `Δw = (1, -1)`
(`σ = 1`), the expected per-dimension codeword power over uniform dither `d ∈ Ω(Q_Λ)` is
`2 > 5 / 3 = 1 + 2 σ_q^2`, so for every `P > 0` the unadjusted scaling
`x = √(P / (1 + 2 σ_q^2)) Δw̄` yields `(1 / 2) 𝔼[‖x‖^2] = (6 / 5) P > P`. -/
theorem exists_counterexample_perDimMeanSq_transmitSignal_gt :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.det ≠ 0)
      (Δw : EuclideanSpace ℝ (Fin 2)),
      empiricalStd Δw ≠ 0 ∧
      generatorPerDimSecondMoment G = (1 : ℝ) / 3 ∧
      (∫ d in quantizerVoronoiRegion G hG,
          ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2) /
        ((2 : ℝ) * volume.real (quantizerVoronoiRegion G hG)) = 2 ∧
      1 + 2 * generatorPerDimSecondMoment G <
        (∫ d in quantizerVoronoiRegion G hG,
            ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2) /
          ((2 : ℝ) * volume.real (quantizerVoronoiRegion G hG)) ∧
      ∀ {P : ℝ}, 0 < P →
        P < (∫ d in quantizerVoronoiRegion G hG,
            ‖transmitSignal P (generatorPerDimSecondMoment G)
              (quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d)‖ ^ 2) /
          ((2 : ℝ) * volume.real (quantizerVoronoiRegion G hG)) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hG : G.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  let Δw : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  have hmean : empiricalMean Δw = 0 := by
    simp [empiricalMean_def, Δw, Fin.sum_univ_two]
  have hvar : empiricalVar Δw = 1 := by
    simp [empiricalVar_def, hmean, Δw, Fin.sum_univ_two]
  have hstd : empiricalStd Δw = 1 := by
    simp [empiricalStd_def, hvar]
  have hstd0 : empiricalStd Δw ≠ 0 := by rw [hstd]; norm_num
  have hnorm_eq : normalizeUpdate Δw = Δw := by
    ext i
    rw [normalizeUpdate_apply, hmean, hstd, sub_zero, div_one]
  have hgen1 : generatorLattice (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ZLattice.stdEuclideanLattice 2 := by
    ext x
    rw [mem_generatorLattice_iff, ZLattice.mem_stdEuclideanLattice_iff]
    constructor
    · rintro ⟨z, rfl⟩ i
      exact ⟨z i, by simp [Matrix.one_mulVec]⟩
    · intro hx
      refine ⟨fun i ↦ (hx i).choose, ?_⟩
      ext i
      simpa [Matrix.one_mulVec] using (hx i).choose_spec.symm
  have hsq : generatorPerDimSecondMoment G = (1 : ℝ) / 3 := by
    rw [show G = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      generatorPerDimSecondMoment_smul (by norm_num) 1 (by simp),
      generatorPerDimSecondMoment_def, latticePerDimSecondMoment_def, hgen1,
      InformationTheory.voronoiSecondMoment_stdEuclideanLattice 2]
    norm_num
  have hvor : voronoiRegion G =
      {d : EuclideanSpace ℝ (Fin 2) | d 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ d 1 ∈ Set.Icc (-1 : ℝ) 1} := by
    rw [voronoiRegion_def, show G = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      generatorLattice_smul, hgen1, InformationTheory.voronoiCell_smul _ (by norm_num),
      InformationTheory.voronoiCell_stdEuclideanLattice_eq 2]
    ext d
    simp only [Set.mem_smul_set, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy0 := abs_le.mp (hy 0)
      have hy1 := abs_le.mp (hy 1)
      constructor <;> constructor <;>
        simp only [PiLp.smul_apply, smul_eq_mul] <;> linarith
    · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
      refine ⟨(2 : ℝ)⁻¹ • d, fun i ↦ ?_, by simp⟩
      fin_cases i
      · exact abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩
      · exact abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩
  have hvol_real : volume.real (quantizerVoronoiRegion G hG) = 4 := by
    rw [measureReal_congr (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG), hvor,
      measureReal_def, volume_box_two measurableSet_Icc measurableSet_Icc, ENNReal.toReal_mul,
      ← measureReal_def, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  let Q00 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {d | d 0 ∈ Set.Ioo (-1 : ℝ) 0 ∧ d 1 ∈ Set.Ioo (-1 : ℝ) 0}
  let Q01 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {d | d 0 ∈ Set.Ioo (-1 : ℝ) 0 ∧ d 1 ∈ Set.Ioo (0 : ℝ) 1}
  let Q10 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {d | d 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ d 1 ∈ Set.Ioo (-1 : ℝ) 0}
  let Q11 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {d | d 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ d 1 ∈ Set.Ioo (0 : ℝ) 1}
  have hm00 : MeasurableSet Q00 := measurableSet_box_two measurableSet_Ioo measurableSet_Ioo
  have hm01 : MeasurableSet Q01 := measurableSet_box_two measurableSet_Ioo measurableSet_Ioo
  have hm10 : MeasurableSet Q10 := measurableSet_box_two measurableSet_Ioo measurableSet_Ioo
  have hm11 : MeasurableSet Q11 := measurableSet_box_two measurableSet_Ioo measurableSet_Ioo
  have hΩ_ae : quantizerVoronoiRegion G hG =ᵐ[volume] (Q00 ∪ Q01 ∪ Q10 ∪ Q11) := by
    refine (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG).trans ?_
    rw [hvor]
    let Z : Set ℝ := {-1, 0, 1}
    let E0 : Set (EuclideanSpace ℝ (Fin 2)) := {d | d 0 ∈ Z ∧ d 1 ∈ Set.Icc (-1 : ℝ) 1}
    let E1 : Set (EuclideanSpace ℝ (Fin 2)) := {d | d 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ d 1 ∈ Z}
    have hZ_meas : MeasurableSet Z :=
      (measurableSet_singleton _).insert _ |>.insert _
    have hZ_zero : volume Z = 0 :=
      Set.Countable.measure_zero (Set.to_countable Z) volume
    have hE0_zero : volume E0 = 0 :=
      volume_box_two_eq_zero_left hZ_meas measurableSet_Icc hZ_zero
    have hE1_zero : volume E1 = 0 :=
      volume_box_two_eq_zero_right measurableSet_Icc hZ_meas hZ_zero
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun d hd ↦ ?_) (measure_union_null hE0_zero hE1_zero)
    simp only [Set.mem_ofPred_eq] at hd ⊢
    by_contra hnot
    simp only [E0, E1, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hnot
    apply hd
    have hcases : ∀ {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 → x ∉ Z →
        x ∈ Set.Ioo (-1 : ℝ) 0 ∨ x ∈ Set.Ioo (0 : ℝ) 1 := by
      intro x ⟨hlo, hhi⟩ hxZ
      have h1 : x ≠ -1 := fun h ↦ hxZ (by simp [Z, h])
      have h2 : x ≠ 0 := fun h ↦ hxZ (by simp [Z, h])
      have h3 : x ≠ 1 := fun h ↦ hxZ (by simp [Z, h])
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · exact Or.inl ⟨lt_of_le_of_ne hlo h1.symm, hlt⟩
      · exact Or.inr ⟨hgt, lt_of_le_of_ne hhi h3⟩
    constructor
    · rintro ⟨hd0, hd1⟩
      rcases hcases hd0 fun h ↦ hnot.1 h hd1 with h0l | h0r <;>
        rcases hcases hd1 fun h ↦ hnot.2 hd0 h with h1l | h1r
      · exact Or.inl (Or.inl (Or.inl ⟨h0l, h1l⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h0l, h1r⟩))
      · exact Or.inl (Or.inr ⟨h0r, h1l⟩)
      · exact Or.inr ⟨h0r, h1r⟩
    · intro hmem
      rcases hmem with ((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩ <;>
        exact ⟨⟨by linarith [h0.1, h0.2], by linarith [h0.1, h0.2]⟩,
          ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩⟩
  have hlat_mem : ∀ z₀ z₁ : ℤ,
      WithLp.toLp 2 ![(2 * (z₀ : ℝ)), (2 * (z₁ : ℝ))] ∈ generatorLattice G := by
    intro z₀ z₁
    rw [mem_generatorLattice_iff]
    refine ⟨![z₀, z₁], ?_⟩
    ext i
    fin_cases i <;> simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hQ00_val : ∀ d ∈ Q00,
      quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d =
        WithLp.toLp 2 ![(0 : ℝ), -2] := by
    intro d ⟨hd0, hd1⟩
    rw [quantizedUpdate_def, hnorm_eq]
    refine latticeQuantizer_two_smul_one_eq (by simpa using hlat_mem 0 (-1)) ?_ ?_
    · intro z₀ hz₀
      have hz0_ne : z₀ ≠ 0 := fun h ↦ hz₀ (by simp [h])
      have h0 : 2 * (z₀ : ℝ) ≤ -2 ∨ 2 ≤ 2 * (z₀ : ℝ) := by
        rcases lt_or_gt_of_ne hz0_ne with hlt | hgt
        · left
          have : (z₀ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · right
          have : (1 : ℝ) ≤ z₀ := by exact_mod_cast hgt
          linarith
      simp only [PiLp.add_apply, Δw, Matrix.cons_val_zero, sub_zero]
      rcases h0 with hle | hge <;>
        [rw [abs_of_pos (by linarith [hd0.1, hd0.2]), abs_of_pos (by linarith [hd0.1, hd0.2])];
         rw [abs_of_pos (by linarith [hd0.1, hd0.2]), abs_of_neg (by linarith [hd0.1, hd0.2])]] <;>
        linarith [hd0.1, hd0.2]
    · intro z₁ hz₁
      have hz1_ne : z₁ ≠ -1 := fun h ↦ hz₁ (by simp [h])
      have h1 : 2 * (z₁ : ℝ) ≤ -4 ∨ 0 ≤ 2 * (z₁ : ℝ) := by
        rcases lt_or_gt_of_ne hz1_ne with hlt | hgt
        · left
          have : (z₁ : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · right
          have : (0 : ℝ) ≤ z₁ := by exact_mod_cast Int.add_one_le_of_lt hgt
          linarith
      simp only [PiLp.add_apply, Δw, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_neg_eq_add]
      rcases h1 with hle | hge <;>
        [rw [abs_of_pos (by linarith [hd1.1, hd1.2]), abs_of_pos (by linarith [hd1.1, hd1.2])];
         rw [abs_of_pos (by linarith [hd1.1, hd1.2]), abs_of_neg (by linarith [hd1.1, hd1.2])]] <;>
        linarith [hd1.1, hd1.2]
  have hQ01_val : ∀ d ∈ Q01,
      quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d =
        WithLp.toLp 2 ![(0 : ℝ), 0] := by
    intro d ⟨hd0, hd1⟩
    rw [quantizedUpdate_def, hnorm_eq]
    refine latticeQuantizer_two_smul_one_eq (by simpa using hlat_mem 0 0) ?_ ?_
    · intro z₀ hz₀
      have hz0_ne : z₀ ≠ 0 := fun h ↦ hz₀ (by simp [h])
      have h0 : 2 * (z₀ : ℝ) ≤ -2 ∨ 2 ≤ 2 * (z₀ : ℝ) := by
        rcases lt_or_gt_of_ne hz0_ne with hlt | hgt
        · left
          have : (z₀ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · right
          have : (1 : ℝ) ≤ z₀ := by exact_mod_cast hgt
          linarith
      simp only [PiLp.add_apply, Δw, Matrix.cons_val_zero, sub_zero]
      rcases h0 with hle | hge <;>
        [rw [abs_of_pos (by linarith [hd0.1, hd0.2]), abs_of_pos (by linarith [hd0.1, hd0.2])];
         rw [abs_of_pos (by linarith [hd0.1, hd0.2]), abs_of_neg (by linarith [hd0.1, hd0.2])]] <;>
        linarith [hd0.1, hd0.2]
    · intro z₁ hz₁
      have hz1_ne : z₁ ≠ 0 := fun h ↦ hz₁ (by simp [h])
      have h1 : 2 * (z₁ : ℝ) ≤ -2 ∨ 2 ≤ 2 * (z₁ : ℝ) := by
        rcases lt_or_gt_of_ne hz1_ne with hlt | hgt
        · left
          have : (z₁ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · right
          have : (1 : ℝ) ≤ z₁ := by exact_mod_cast hgt
          linarith
      simp only [PiLp.add_apply, Δw, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
      rcases h1 with hle | hge <;>
        [rw [abs_of_neg (by linarith [hd1.1, hd1.2]), abs_of_pos (by linarith [hd1.1, hd1.2])];
         rw [abs_of_neg (by linarith [hd1.1, hd1.2]), abs_of_neg (by linarith [hd1.1, hd1.2])]] <;>
        linarith [hd1.1, hd1.2]
  have hQ10_val : ∀ d ∈ Q10,
      quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d =
        WithLp.toLp 2 ![(2 : ℝ), -2] := by
    intro d ⟨hd0, hd1⟩
    rw [quantizedUpdate_def, hnorm_eq]
    refine latticeQuantizer_two_smul_one_eq (by simpa using hlat_mem 1 (-1)) ?_ ?_
    · intro z₀ hz₀
      have hz0_ne : z₀ ≠ 1 := fun h ↦ hz₀ (by simp [h])
      have h0 : 2 * (z₀ : ℝ) ≤ 0 ∨ 4 ≤ 2 * (z₀ : ℝ) := by
        rcases lt_or_gt_of_ne hz0_ne with hlt | hgt
        · left
          have : (z₀ : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · right
          have : (2 : ℝ) ≤ z₀ := by exact_mod_cast hgt
          linarith
      simp only [PiLp.add_apply, Δw, Matrix.cons_val_zero]
      rcases h0 with hle | hge <;>
        [rw [abs_of_neg (by linarith [hd0.1, hd0.2]), abs_of_pos (by linarith [hd0.1, hd0.2])];
         rw [abs_of_neg (by linarith [hd0.1, hd0.2]), abs_of_neg (by linarith [hd0.1, hd0.2])]] <;>
        linarith [hd0.1, hd0.2]
    · intro z₁ hz₁
      have hz1_ne : z₁ ≠ -1 := fun h ↦ hz₁ (by simp [h])
      have h1 : 2 * (z₁ : ℝ) ≤ -4 ∨ 0 ≤ 2 * (z₁ : ℝ) := by
        rcases lt_or_gt_of_ne hz1_ne with hlt | hgt
        · left
          have : (z₁ : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · right
          have : (0 : ℝ) ≤ z₁ := by exact_mod_cast Int.add_one_le_of_lt hgt
          linarith
      simp only [PiLp.add_apply, Δw, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_neg_eq_add]
      rcases h1 with hle | hge <;>
        [rw [abs_of_pos (by linarith [hd1.1, hd1.2]), abs_of_pos (by linarith [hd1.1, hd1.2])];
         rw [abs_of_pos (by linarith [hd1.1, hd1.2]), abs_of_neg (by linarith [hd1.1, hd1.2])]] <;>
        linarith [hd1.1, hd1.2]
  have hQ11_val : ∀ d ∈ Q11,
      quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d =
        WithLp.toLp 2 ![(2 : ℝ), 0] := by
    intro d ⟨hd0, hd1⟩
    rw [quantizedUpdate_def, hnorm_eq]
    refine latticeQuantizer_two_smul_one_eq (by simpa using hlat_mem 1 0) ?_ ?_
    · intro z₀ hz₀
      have hz0_ne : z₀ ≠ 1 := fun h ↦ hz₀ (by simp [h])
      have h0 : 2 * (z₀ : ℝ) ≤ 0 ∨ 4 ≤ 2 * (z₀ : ℝ) := by
        rcases lt_or_gt_of_ne hz0_ne with hlt | hgt
        · left
          have : (z₀ : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · right
          have : (2 : ℝ) ≤ z₀ := by exact_mod_cast hgt
          linarith
      simp only [PiLp.add_apply, Δw, Matrix.cons_val_zero]
      rcases h0 with hle | hge <;>
        [rw [abs_of_neg (by linarith [hd0.1, hd0.2]), abs_of_pos (by linarith [hd0.1, hd0.2])];
         rw [abs_of_neg (by linarith [hd0.1, hd0.2]), abs_of_neg (by linarith [hd0.1, hd0.2])]] <;>
        linarith [hd0.1, hd0.2]
    · intro z₁ hz₁
      have hz1_ne : z₁ ≠ 0 := fun h ↦ hz₁ (by simp [h])
      have h1 : 2 * (z₁ : ℝ) ≤ -2 ∨ 2 ≤ 2 * (z₁ : ℝ) := by
        rcases lt_or_gt_of_ne hz1_ne with hlt | hgt
        · left
          have : (z₁ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith
        · right
          have : (1 : ℝ) ≤ z₁ := by exact_mod_cast hgt
          linarith
      simp only [PiLp.add_apply, Δw, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
      rcases h1 with hle | hge <;>
        [rw [abs_of_neg (by linarith [hd1.1, hd1.2]), abs_of_pos (by linarith [hd1.1, hd1.2])];
         rw [abs_of_neg (by linarith [hd1.1, hd1.2]), abs_of_neg (by linarith [hd1.1, hd1.2])]] <;>
        linarith [hd1.1, hd1.2]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun d ↦ ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2
  have hf_meas : Measurable f := by
    simp_rw [f, quantizedUpdate_def]
    exact (continuous_norm.pow 2).measurable.comp
      ((latticeQuantizer_isMinDist G hG).measurable.comp (measurable_const.add measurable_id))
  have hf_int_box : ∀ {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) (c : ℝ),
      (∀ d ∈ S, f d = c) → volume S < ⊤ → IntegrableOn f S volume := by
    intro S hS c hfc hfin
    have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
    exact MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable |c|
      (ae_restrict_of_forall_mem hS fun d hd ↦ by simp [hfc d hd])
  have hIoo_fin : ∀ {a b : ℝ}, volume (Set.Ioo a b) < ⊤ := fun {a b} ↦ by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hQ_fin : ∀ {S₀ S₁ : Set ℝ}, MeasurableSet S₀ → MeasurableSet S₁ →
      volume S₀ < ⊤ → volume S₁ < ⊤ →
      volume {d : EuclideanSpace ℝ (Fin 2) | d 0 ∈ S₀ ∧ d 1 ∈ S₁} < ⊤ := by
    intro S₀ S₁ h0 h1 hf0 hf1
    rw [volume_box_two h0 h1]
    exact ENNReal.mul_lt_top hf0 hf1
  have hI00 : ∫ d in Q00, f d = 4 := by
    have h := setIntegral_box_two (S₀ := Set.Ioo (-1 : ℝ) 0) (S₁ := Set.Ioo (-1 : ℝ) 0)
      measurableSet_Ioo measurableSet_Ioo f 4 fun d hd ↦ by
        simp only [f, hQ00_val d hd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
          sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
    rw [h, Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  have hI01 : ∫ d in Q01, f d = 0 := by
    have h := setIntegral_box_two (S₀ := Set.Ioo (-1 : ℝ) 0) (S₁ := Set.Ioo (0 : ℝ) 1)
      measurableSet_Ioo measurableSet_Ioo f 0 fun d hd ↦ by
        simp only [f, hQ01_val d hd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
          sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
    rw [h, zero_mul]
  have hI10 : ∫ d in Q10, f d = 8 := by
    have h := setIntegral_box_two (S₀ := Set.Ioo (0 : ℝ) 1) (S₁ := Set.Ioo (-1 : ℝ) 0)
      measurableSet_Ioo measurableSet_Ioo f 8 fun d hd ↦ by
        simp only [f, hQ10_val d hd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
          sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
    rw [h, Real.volume_real_Ioo_of_le (by norm_num), Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  have hI11 : ∫ d in Q11, f d = 4 := by
    have h := setIntegral_box_two (S₀ := Set.Ioo (0 : ℝ) 1) (S₁ := Set.Ioo (0 : ℝ) 1)
      measurableSet_Ioo measurableSet_Ioo f 4 fun d hd ↦ by
        simp only [f, hQ11_val d hd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
          sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
    rw [h, Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  have hInt00 : IntegrableOn f Q00 volume := hf_int_box hm00 4 (fun d hd ↦ by
    simp only [f, hQ00_val d hd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num) (hQ_fin measurableSet_Ioo measurableSet_Ioo hIoo_fin hIoo_fin)
  have hInt01 : IntegrableOn f Q01 volume := hf_int_box hm01 0 (fun d hd ↦ by
    simp only [f, hQ01_val d hd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num) (hQ_fin measurableSet_Ioo measurableSet_Ioo hIoo_fin hIoo_fin)
  have hInt10 : IntegrableOn f Q10 volume := hf_int_box hm10 8 (fun d hd ↦ by
    simp only [f, hQ10_val d hd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num) (hQ_fin measurableSet_Ioo measurableSet_Ioo hIoo_fin hIoo_fin)
  have hInt11 : IntegrableOn f Q11 volume := hf_int_box hm11 4 (fun d hd ↦ by
    simp only [f, hQ11_val d hd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num) (hQ_fin measurableSet_Ioo measurableSet_Ioo hIoo_fin hIoo_fin)
  have hd01 : Disjoint Q00 Q01 :=
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by linarith [h1.2, h2.1]
  have hd01_10 : Disjoint (Q00 ∪ Q01) Q10 := Set.disjoint_left.mpr fun d h1 h2 ↦ by
    rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [h.2, h2.1.1]
  have hd012_11 : Disjoint (Q00 ∪ Q01 ∪ Q10) Q11 := Set.disjoint_left.mpr fun d h1 h2 ↦ by
    rcases h1 with (⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩ <;> linarith [h.2, h2.1.1, h2.2.1]
  have hInt_sum : ∫ d in quantizerVoronoiRegion G hG, f d = 16 := by
    rw [setIntegral_congr_set hΩ_ae,
      setIntegral_union hd012_11 hm11 (hInt00.union hInt01 |>.union hInt10) hInt11,
      setIntegral_union hd01_10 hm10 (hInt00.union hInt01) hInt10,
      setIntegral_union hd01 hm01 hInt00 hInt01,
      hI00, hI01, hI10, hI11]
    norm_num
  have hmean_eq : (∫ d in quantizerVoronoiRegion G hG,
      ‖quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d‖ ^ 2) /
      ((2 : ℝ) * volume.real (quantizerVoronoiRegion G hG)) = 2 := by
    change (∫ d in quantizerVoronoiRegion G hG, f d) /
      ((2 : ℝ) * volume.real (quantizerVoronoiRegion G hG)) = 2
    rw [hInt_sum, hvol_real]
    norm_num
  refine ⟨G, hG, Δw, hstd0, hsq, hmean_eq, ?_, ?_⟩
  · rw [hsq, hmean_eq]; norm_num
  · intro P hP
    have hpw : (fun d ↦ ‖transmitSignal P (generatorPerDimSecondMoment G)
        (quantizedUpdate (latticeQuantizer G hG) (normalizeUpdate Δw) d)‖ ^ 2) =
        fun d ↦ (P / (1 + 2 * generatorPerDimSecondMoment G)) * f d := by
      ext d
      exact transmitSignal_norm_sq_eq hP.le (generatorPerDimSecondMoment_nonneg G) _
    rw [hpw, integral_const_mul, mul_div_assoc, hInt_sum, hvol_real, hsq]
    norm_num
    linarith

end PowerConstraint

end Papers.arxiv_2403_01023

end
