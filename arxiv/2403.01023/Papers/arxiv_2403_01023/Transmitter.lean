module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Lav R.
   Varshney, "Federated Learning via Lattice Joint Source-Channel Coding", arXiv:2403.01023
   (v1), https://arxiv.org/abs/2403.01023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_01023/README.md.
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
   `𝔼[‖ε_k‖^2] / s = σ_q^2`, and average transmit power constraint `𝔼[‖x_k‖^2] / s ≤ P`.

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
  `Papers.arxiv_2403_01023.transmitSignal_perDimPower_le`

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
  `transmitSignal_perDimPower_le`.

## Formalization Notes

None.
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
(`\eqref{agg}`, `isit_arXiv2.tex:212`). -/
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
  rw [generatorLattice_def]
  exact @InformationTheory.isMinDistQuantizer_lexVoronoiQuantizer s G.euclideanColLattice
    (Matrix.discreteTopology_euclideanColLattice hG)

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

/-- Squared-distance optimality `‖x - Q_Λ(x)‖^2 ≤ ‖x - λ‖^2` for all `λ ∈ Λ` (`\eqref{228}`). -/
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
  have hdisc : DiscreteTopology G.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hG
  have hlat : IsZLattice ℝ G.euclideanColLattice :=
    @Matrix.isZLattice_euclideanColLattice s G hG hdisc
  rw [quantizerVoronoiRegion_def, voronoiRegion_def]
  exact @InformationTheory.IsMinDistQuantizer.quantizerRegion_ae_eq_voronoiCell _ _ _ _ _ _
    G.euclideanColLattice hdisc hlat _ (latticeQuantizer_isMinDist G hG)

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
  have hdisc : DiscreteTopology G.euclideanColLattice :=
    Matrix.discreteTopology_euclideanColLattice hG
  have hlat : IsZLattice ℝ G.euclideanColLattice :=
    @Matrix.isZLattice_euclideanColLattice s G hG hdisc
  have hQ : InformationTheory.IsMinDistQuantizer G.euclideanColLattice (latticeQuantizer G hG) :=
    latticeQuantizer_isMinDist G hG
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
    have hdisc : DiscreteTopology (generatorLattice G) :=
      Matrix.discreteTopology_euclideanColLattice hG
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
      (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG)).neg
  have heq : (fun d ↦ quantizationError (latticeQuantizer G hG) ΔwHat d) =
      fun d ↦ -((ΔwHat + d) - latticeQuantizer G hG (ΔwHat + d)) := by
    ext d; rw [quantizationError_def, quantizedUpdate_def]; abel_nf
  rw [heq, setIntegral_subtractiveError_eq G hG ΔwHat (f := fun u ↦ -u) measurable_neg hInt,
    integral_neg, setIntegral_congr_set (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG),
    voronoiRegion_def, InformationTheory.integral_voronoiCell_eq_zero, neg_zero]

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
      (quantizerVoronoiRegion_ae_eq_voronoiRegion G hG)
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

end PowerConstraint

end Papers.arxiv_2403_01023

end
