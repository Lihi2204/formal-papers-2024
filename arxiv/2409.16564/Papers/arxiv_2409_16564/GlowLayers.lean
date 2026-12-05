module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.InvertibleMap.AffineCoupling
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

/-!
# Glow Channel Splitting, ActNorm, Invertible `1 × 1` Convolution, and Three-Layer Coupling Nets

Core building-block layers for the Glow normalizing flow architecture from Chao Wang and
Alexandre H. Thiery's *Normalizing flow regularization for photoacoustic tomography*
(`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`, Section `sec:glow`, `eq:step-flow`).

## Main declarations

* `Papers.arxiv_2409_16564.glowDim`,
  `Papers.arxiv_2409_16564.glowChanSpatialEquiv`,
  `Papers.arxiv_2409_16564.splitFirst`,
  `Papers.arxiv_2409_16564.splitSecond`,
  `Papers.arxiv_2409_16564.joinHalves`.
* `Papers.arxiv_2409_16564.ActNormLayer`,
  `Papers.arxiv_2409_16564.InvConvLayer`,
  `Papers.arxiv_2409_16564.ThreeLayerNet`.

## Source correspondence

* `sec:glow`, `eq:step-flow`: activation normalization layer `f¹`, invertible `1 × 1`
  convolution layer `f²`, channel splitting, and three-layer coupling network `NN`.

## Formalization notes

None in these layer definitions; see `Papers/arxiv_2409_16564/README.md` (`## Formalization Notes`)
for global Glow regularizer coercivity notes.
-/

public section

namespace Papers.arxiv_2409_16564

section GlowLayerDefs

/-- Dimension `2 * halfC * spatial` written explicitly as `halfC * spatial + halfC * spatial` for
channel-split affine coupling layers. -/
abbrev glowDim (halfC spatial : ℕ) : ℕ :=
  halfC * spatial + halfC * spatial

/-- Equivalence identifying `Fin (2 * halfC) × Fin spatial` with `Fin (glowDim halfC spatial)`. -/
@[expose] def glowChanSpatialEquiv (halfC spatial : ℕ) :
    Fin (2 * halfC) × Fin spatial ≃ Fin (glowDim halfC spatial) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- Extract the first half-channel block `x_a ∈ ℝ^{halfC * spatial}` of `x : Fin (glowDim ...) → ℝ`.
-/
def splitFirst {halfC spatial : ℕ} (x : Fin (glowDim halfC spatial) → ℝ) :
    Fin (halfC * spatial) → ℝ :=
  fun i ↦ x (Fin.castAdd (halfC * spatial) i)

@[simp, grind =]
theorem splitFirst_apply {halfC spatial : ℕ} (x : Fin (glowDim halfC spatial) → ℝ)
    (i : Fin (halfC * spatial)) :
    splitFirst x i = x (Fin.castAdd (halfC * spatial) i) := by rfl

/-- Extract the second half-channel block `x_b ∈ ℝ^{halfC * spatial}` of
`x : Fin (glowDim ...) → ℝ`. -/
def splitSecond {halfC spatial : ℕ} (x : Fin (glowDim halfC spatial) → ℝ) :
    Fin (halfC * spatial) → ℝ :=
  fun j ↦ x (Fin.natAdd (halfC * spatial) j)

@[simp, grind =]
theorem splitSecond_apply {halfC spatial : ℕ} (x : Fin (glowDim halfC spatial) → ℝ)
    (j : Fin (halfC * spatial)) :
    splitSecond x j = x (Fin.natAdd (halfC * spatial) j) := by rfl

/-- Concatenate two half-channel blocks `(a, b)` into `Fin (glowDim halfC spatial) → ℝ`. -/
def joinHalves {halfC spatial : ℕ} (a b : Fin (halfC * spatial) → ℝ)
    (k : Fin (glowDim halfC spatial)) : ℝ :=
  if h : k.val < halfC * spatial then a ⟨k.val, h⟩
  else b ⟨k.val - halfC * spatial, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.isLt⟩

/-- Left-block evaluation of `joinHalves a b` at indices `k < halfC * spatial`. -/
theorem joinHalves_of_lt {halfC spatial : ℕ} (a b : Fin (halfC * spatial) → ℝ)
    {k : Fin (glowDim halfC spatial)} (hk : k.val < halfC * spatial) :
    joinHalves a b k = a ⟨k.val, hk⟩ := by
  simp [joinHalves, hk]

/-- Right-block evaluation of `joinHalves a b` at indices `halfC * spatial ≤ k`. -/
theorem joinHalves_of_le {halfC spatial : ℕ} (a b : Fin (halfC * spatial) → ℝ)
    {k : Fin (glowDim halfC spatial)} (hk : halfC * spatial ≤ k.val) :
    joinHalves a b k =
      b ⟨k.val - halfC * spatial, Nat.sub_lt_left_of_lt_add hk k.isLt⟩ := by
  simp [joinHalves, Nat.not_lt.mpr hk]

@[simp, grind =]
theorem splitFirst_joinHalves {halfC spatial : ℕ} (a b : Fin (halfC * spatial) → ℝ) :
    splitFirst (joinHalves a b) = a := by
  ext i
  exact joinHalves_of_lt a b i.isLt

@[simp, grind =]
theorem splitSecond_joinHalves {halfC spatial : ℕ} (a b : Fin (halfC * spatial) → ℝ) :
    splitSecond (joinHalves a b) = b := by
  ext j
  have hle : halfC * spatial ≤ (Fin.natAdd (halfC * spatial) j).val := by
    simp only [Fin.val_natAdd]
    exact Nat.le_add_right _ _
  rw [splitSecond, joinHalves_of_le a b hle]
  congr 1
  ext
  simp

@[simp, grind =]
theorem joinHalves_split {halfC spatial : ℕ} (x : Fin (glowDim halfC spatial) → ℝ) :
    joinHalves (splitFirst x) (splitSecond x) = x := by
  ext k
  by_cases hk : k.val < halfC * spatial
  · rw [joinHalves_of_lt _ _ hk, splitFirst]
    rfl
  · have hle : halfC * spatial ≤ k.val := Nat.le_of_not_lt hk
    rw [joinHalves_of_le _ _ hle, splitSecond]
    congr 1
    ext
    simp [Nat.sub_add_cancel hle]

/-- Activation normalization layer `f¹(x) = s ⊙ x + b` with nonzero coordinatewise scales. -/
@[ext]
structure ActNormLayer (d : ℕ) where
  /-- Coordinatewise nonzero scale vector `s`. -/
  scale : Fin d → ℝ
  /-- Strict nonvanishing of every scale coordinate so `f¹` is invertible. -/
  scale_ne_zero : ∀ i, scale i ≠ 0
  /-- Coordinatewise bias shift `b`. -/
  bias : Fin d → ℝ

namespace ActNormLayer

/-- Forward map `x ↦ s ⊙ x + b` of an activation normalization layer. -/
noncomputable def forward {d : ℕ} (L : ActNormLayer d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ L.scale i * x i + L.bias i

/-- Exact inverse map `y ↦ (y - b) / s` of an activation normalization layer. -/
noncomputable def inverse {d : ℕ} (L : ActNormLayer d) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (y i - L.bias i) / L.scale i

theorem forward_def {d : ℕ} (L : ActNormLayer d) (x : Fin d → ℝ) :
    L.forward x = fun i ↦ L.scale i * x i + L.bias i := by rfl

theorem inverse_def {d : ℕ} (L : ActNormLayer d) (y : Fin d → ℝ) :
    L.inverse y = fun i ↦ (y i - L.bias i) / L.scale i := by rfl

@[simp, grind =]
theorem forward_apply {d : ℕ} (L : ActNormLayer d) (x : Fin d → ℝ) (i : Fin d) :
    L.forward x i = L.scale i * x i + L.bias i := by rfl

@[simp, grind =]
theorem inverse_apply {d : ℕ} (L : ActNormLayer d) (y : Fin d → ℝ) (i : Fin d) :
    L.inverse y i = (y i - L.bias i) / L.scale i := by rfl

/-- Homeomorphism `(Fin d → ℝ) ≃ₜ (Fin d → ℝ)` induced by an activation normalization layer. -/
noncomputable def toHomeomorph {d : ℕ} (L : ActNormLayer d) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := L.forward
  invFun := L.inverse
  left_inv x := funext fun i ↦ by simp [L.scale_ne_zero i]
  right_inv y := funext fun i ↦ by simp [mul_div_cancel₀ _ (L.scale_ne_zero i)]
  continuous_toFun := continuous_pi fun i ↦
    (continuous_const.mul (continuous_apply i)).add continuous_const
  continuous_invFun := continuous_pi fun i ↦
    ((continuous_apply i).sub continuous_const).div_const _

@[simp, grind =]
theorem toHomeomorph_apply {d : ℕ} (L : ActNormLayer d) (x : Fin d → ℝ) :
    L.toHomeomorph x = L.forward x := by rfl

@[simp, grind =]
theorem toHomeomorph_symm_apply {d : ℕ} (L : ActNormLayer d) (y : Fin d → ℝ) :
    L.toHomeomorph.symm y = L.inverse y := by rfl

/-- Constant log-absolute Jacobian determinant `∑ i, log |s i|` of `ActNormLayer`. -/
noncomputable def logDet {d : ℕ} (L : ActNormLayer d) : ℝ :=
  ∑ i : Fin d, Real.log |L.scale i|

theorem logDet_def {d : ℕ} (L : ActNormLayer d) :
    L.logDet = ∑ i : Fin d, Real.log |L.scale i| := by rfl

/-- Identity activation normalization layer (`scale = 1`, `bias = 0`). -/
def idLayer (d : ℕ) : ActNormLayer d where
  scale := fun _ ↦ 1
  scale_ne_zero := fun _ ↦ one_ne_zero
  bias := fun _ ↦ 0

@[simp, grind =]
theorem idLayer_forward {d : ℕ} (x : Fin d → ℝ) : (idLayer d).forward x = x := by
  ext i; simp [idLayer]

@[simp, grind =]
theorem idLayer_logDet {d : ℕ} : (idLayer d).logDet = 0 := by
  simp [logDet, idLayer]

end ActNormLayer

/-- Invertible `1 × 1` convolution layer `f²(x) = W x` acting channelwise across `spatial` voxels,
with invertible channel mixing matrix `W ∈ GL_{2 * halfC}(ℝ)`. -/
@[ext]
structure InvConvLayer (halfC spatial : ℕ) where
  /-- Invertible channel mixing matrix `W`. -/
  weight : Matrix (Fin (2 * halfC)) (Fin (2 * halfC)) ℝ
  /-- Nonzero determinant condition ensuring invertibility. -/
  det_ne_zero : weight.det ≠ 0

namespace InvConvLayer

/-- Forward channelwise linear map `W x` on `Fin (glowDim halfC spatial) → ℝ`. -/
noncomputable def forward {halfC spatial : ℕ} (L : InvConvLayer halfC spatial)
    (x : Fin (glowDim halfC spatial) → ℝ) : Fin (glowDim halfC spatial) → ℝ :=
  fun k ↦
    let cp := (glowChanSpatialEquiv halfC spatial).symm k
    ∑ c' : Fin (2 * halfC), L.weight cp.1 c' * x (glowChanSpatialEquiv halfC spatial (c', cp.2))

/-- Inverse channelwise linear map `W⁻¹ y` on `Fin (glowDim halfC spatial) → ℝ`. -/
noncomputable def inverse {halfC spatial : ℕ} (L : InvConvLayer halfC spatial)
    (y : Fin (glowDim halfC spatial) → ℝ) : Fin (glowDim halfC spatial) → ℝ :=
  fun k ↦
    let cp := (glowChanSpatialEquiv halfC spatial).symm k
    ∑ c' : Fin (2 * halfC), L.weight⁻¹ cp.1 c' * y (glowChanSpatialEquiv halfC spatial (c', cp.2))

theorem forward_def {halfC spatial : ℕ} (L : InvConvLayer halfC spatial)
    (x : Fin (glowDim halfC spatial) → ℝ) :
    L.forward x = fun k ↦
      let cp := (glowChanSpatialEquiv halfC spatial).symm k
      ∑ c' : Fin (2 * halfC), L.weight cp.1 c' *
        x (glowChanSpatialEquiv halfC spatial (c', cp.2)) := by rfl

theorem inverse_def {halfC spatial : ℕ} (L : InvConvLayer halfC spatial)
    (y : Fin (glowDim halfC spatial) → ℝ) :
    L.inverse y = fun k ↦
      let cp := (glowChanSpatialEquiv halfC spatial).symm k
      ∑ c' : Fin (2 * halfC), L.weight⁻¹ cp.1 c' *
        y (glowChanSpatialEquiv halfC spatial (c', cp.2)) := by rfl

@[simp, grind =]
theorem forward_apply {halfC spatial : ℕ} (L : InvConvLayer halfC spatial)
    (x : Fin (glowDim halfC spatial) → ℝ) (k : Fin (glowDim halfC spatial)) :
    L.forward x k =
      let cp := (glowChanSpatialEquiv halfC spatial).symm k
      ∑ c' : Fin (2 * halfC), L.weight cp.1 c' *
        x (glowChanSpatialEquiv halfC spatial (c', cp.2)) := by rfl

@[simp, grind =]
theorem inverse_apply {halfC spatial : ℕ} (L : InvConvLayer halfC spatial)
    (y : Fin (glowDim halfC spatial) → ℝ) (k : Fin (glowDim halfC spatial)) :
    L.inverse y k =
      let cp := (glowChanSpatialEquiv halfC spatial).symm k
      ∑ c' : Fin (2 * halfC), L.weight⁻¹ cp.1 c' *
        y (glowChanSpatialEquiv halfC spatial (c', cp.2)) := by rfl

/-- Homeomorphism induced by an invertible `1 × 1` convolution layer. -/
noncomputable def toHomeomorph {halfC spatial : ℕ} (L : InvConvLayer halfC spatial) :
    (Fin (glowDim halfC spatial) → ℝ) ≃ₜ (Fin (glowDim halfC spatial) → ℝ) where
  toFun := L.forward
  invFun := L.inverse
  left_inv x := funext fun k ↦ by
    have hinv : L.weight⁻¹ * L.weight = 1 :=
      Matrix.nonsing_inv_mul L.weight (isUnit_iff_ne_zero.mpr L.det_ne_zero)
    simp only [inverse_def, forward_def, Equiv.symm_apply_apply]
    have hsum : (∑ c', L.weight⁻¹ ((glowChanSpatialEquiv halfC spatial).symm k).1 c' *
        ∑ c'', L.weight c' c'' * x (glowChanSpatialEquiv halfC spatial
          (c'', ((glowChanSpatialEquiv halfC spatial).symm k).2))) =
        ∑ c'', (∑ c', L.weight⁻¹ ((glowChanSpatialEquiv halfC spatial).symm k).1 c' *
          L.weight c' c'') * x (glowChanSpatialEquiv halfC spatial
          (c'', ((glowChanSpatialEquiv halfC spatial).symm k).2)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c'' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      ring
    rw [hsum]
    have hrow : ∀ c'', (∑ c', L.weight⁻¹ ((glowChanSpatialEquiv halfC spatial).symm k).1 c' *
        L.weight c' c'') = (1 : Matrix _ _ ℝ)
          ((glowChanSpatialEquiv halfC spatial).symm k).1 c'' := fun c'' ↦ by
      rw [← Matrix.mul_apply, hinv]
    simp_rw [hrow, Matrix.one_apply]
    simp
  right_inv y := funext fun k ↦ by
    have hinv : L.weight * L.weight⁻¹ = 1 :=
      Matrix.mul_nonsing_inv L.weight (isUnit_iff_ne_zero.mpr L.det_ne_zero)
    simp only [forward_def, inverse_def, Equiv.symm_apply_apply]
    have hsum : (∑ c', L.weight ((glowChanSpatialEquiv halfC spatial).symm k).1 c' *
        ∑ c'', L.weight⁻¹ c' c'' * y (glowChanSpatialEquiv halfC spatial
          (c'', ((glowChanSpatialEquiv halfC spatial).symm k).2))) =
        ∑ c'', (∑ c', L.weight ((glowChanSpatialEquiv halfC spatial).symm k).1 c' *
          L.weight⁻¹ c' c'') * y (glowChanSpatialEquiv halfC spatial
          (c'', ((glowChanSpatialEquiv halfC spatial).symm k).2)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c'' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      ring
    rw [hsum]
    have hrow : ∀ c'', (∑ c', L.weight ((glowChanSpatialEquiv halfC spatial).symm k).1 c' *
        L.weight⁻¹ c' c'') = (1 : Matrix _ _ ℝ)
          ((glowChanSpatialEquiv halfC spatial).symm k).1 c'' := fun c'' ↦ by
      rw [← Matrix.mul_apply, hinv]
    simp_rw [hrow, Matrix.one_apply]
    simp
  continuous_toFun := continuous_pi fun _ ↦ continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (continuous_apply _)
  continuous_invFun := continuous_pi fun _ ↦ continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (continuous_apply _)

@[simp, grind =]
theorem toHomeomorph_apply {halfC spatial : ℕ} (L : InvConvLayer halfC spatial)
    (x : Fin (glowDim halfC spatial) → ℝ) : L.toHomeomorph x = L.forward x := by rfl

@[simp, grind =]
theorem toHomeomorph_symm_apply {halfC spatial : ℕ} (L : InvConvLayer halfC spatial)
    (y : Fin (glowDim halfC spatial) → ℝ) : L.toHomeomorph.symm y = L.inverse y := by rfl

/-- Log-absolute Jacobian determinant `spatial * log |det W|` of `InvConvLayer`. -/
noncomputable def logDet {halfC spatial : ℕ} (L : InvConvLayer halfC spatial) : ℝ :=
  (spatial : ℝ) * Real.log |L.weight.det|

theorem logDet_def {halfC spatial : ℕ} (L : InvConvLayer halfC spatial) :
    L.logDet = (spatial : ℝ) * Real.log |L.weight.det| := by rfl

/-- Identity `1 × 1` convolution layer (`W = I`). -/
def idLayer (halfC spatial : ℕ) : InvConvLayer halfC spatial where
  weight := 1
  det_ne_zero := by simp

@[simp, grind =]
theorem idLayer_forward {halfC spatial : ℕ} (x : Fin (glowDim halfC spatial) → ℝ) :
    (idLayer halfC spatial).forward x = x := by
  ext k
  simp [idLayer, Matrix.one_apply]

@[simp, grind =]
theorem idLayer_logDet {halfC spatial : ℕ} : (idLayer halfC spatial).logDet = 0 := by
  simp [logDet_def, idLayer]

end InvConvLayer

/-- Three-layer feedforward neural network `(layer1, layer2, layer3)` from `ℝ^n` to `ℝ^(2n)`
producing `[log g¹, g²] = NN(x_b)` in the Glow affine coupling layer. -/
@[ext]
structure ThreeLayerNet (n h1 h2 : ℕ) where
  /-- First affine layer `ℝ^n → ℝ^{h1}`. -/
  layer1 : NeuralNetwork.AffineLayer n h1
  /-- Second affine layer `ℝ^{h1} → ℝ^{h2}`. -/
  layer2 : NeuralNetwork.AffineLayer h1 h2
  /-- Third affine layer `ℝ^{h2} → ℝ^{2n}`. -/
  layer3 : NeuralNetwork.AffineLayer h2 (n + n)

namespace ThreeLayerNet

/-- Bundled three-layer `NeuralNetwork.ANNChain` representing the network. -/
def toANNChain {n h1 h2 : ℕ} (net : ThreeLayerNet n h1 h2) :
    NeuralNetwork.ANNChain n (n + n) :=
  NeuralNetwork.ANNChain.cons net.layer1
    (NeuralNetwork.ANNChain.cons net.layer2 (NeuralNetwork.ANNChain.single net.layer3))

theorem toANNChain_def {n h1 h2 : ℕ} (net : ThreeLayerNet n h1 h2) :
    net.toANNChain = NeuralNetwork.ANNChain.cons net.layer1
      (NeuralNetwork.ANNChain.cons net.layer2 (NeuralNetwork.ANNChain.single net.layer3)) := by rfl

/-- Evaluate the network with scalar activation `act : ℝ → ℝ` (typically `NeuralNetwork.relu`),
returning `(logG1, g2)` split evenly across the `2n` outputs. -/
def eval {n h1 h2 : ℕ} (net : ThreeLayerNet n h1 h2) (act : ℝ → ℝ)
    (x : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  let out := net.toANNChain.realize act x
  (fun i ↦ out (Fin.castAdd n i), fun j ↦ out (Fin.natAdd n j))

theorem eval_def {n h1 h2 : ℕ} (net : ThreeLayerNet n h1 h2) (act : ℝ → ℝ)
    (x : Fin n → ℝ) :
    net.eval act x =
      (fun i ↦ net.toANNChain.realize act x (Fin.castAdd n i),
       fun j ↦ net.toANNChain.realize act x (Fin.natAdd n j)) := by rfl

/-- Evaluation with `NeuralNetwork.relu` is continuous. -/
theorem continuous_eval_relu {n h1 h2 : ℕ} (net : ThreeLayerNet n h1 h2) :
    Continuous (net.eval NeuralNetwork.relu) := by
  have hreal : Continuous (net.toANNChain.realize NeuralNetwork.relu) :=
    net.toANNChain.continuous_realize NeuralNetwork.continuous_relu
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun i ↦ (continuous_apply (Fin.castAdd n i)).comp hreal
  · exact continuous_pi fun j ↦ (continuous_apply (Fin.natAdd n j)).comp hreal

/-- Evaluation with any continuous scalar activation `act` is continuous. -/
theorem continuous_eval {n h1 h2 : ℕ} (net : ThreeLayerNet n h1 h2) {act : ℝ → ℝ}
    (hact : Continuous act) : Continuous (net.eval act) := by
  have hreal : Continuous (net.toANNChain.realize act) :=
    net.toANNChain.continuous_realize hact
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun i ↦ (continuous_apply (Fin.castAdd n i)).comp hreal
  · exact continuous_pi fun j ↦ (continuous_apply (Fin.natAdd n j)).comp hreal

end ThreeLayerNet

end GlowLayerDefs

end Papers.arxiv_2409_16564
