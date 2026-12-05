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

public import Papers.arxiv_2409_16564.WaveAndMapDefs
public import Papers.arxiv_2409_16564.GlowModel

/-!
# Glow Normalizing Flow Architecture: Exact Inverses and Smoothness

Establishes closed-form step and multi-step inverse formulas and `ContDiff ℝ n` smoothness for
the Glow normalizing flow architecture (`sec:glow`, `eq:NF-consist-of`, `eq:step-flow`) from Chao
Wang and Alexandre H. Thiery's *Normalizing flow regularization for photoacoustic tomography*
(`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`), promoting any `C¹` `GlowStep` or
`GlowFlow` to a canonical `NormalizingFlow`.

## Main declarations

* `Papers.arxiv_2409_16564.GlowStep.toHomeomorph_symm_eq_expanded`,
  `Papers.arxiv_2409_16564.GlowFlow.toHomeomorph_symm_eq`,
  `Papers.arxiv_2409_16564.GlowFlow.toHomeomorph_symm_nil`,
  `Papers.arxiv_2409_16564.GlowFlow.toHomeomorph_symm_cons`,
  `Papers.arxiv_2409_16564.GlowFlow.toHomeomorph_symm_apply_apply`,
  `Papers.arxiv_2409_16564.GlowFlow.toHomeomorph_apply_symm_apply`.
* `Papers.arxiv_2409_16564.contDiff_permLayerFun`,
  `Papers.arxiv_2409_16564.ActNormLayer.contDiff_forward`,
  `Papers.arxiv_2409_16564.ActNormLayer.contDiff_inverse`,
  `Papers.arxiv_2409_16564.InvConvLayer.contDiff_forward`,
  `Papers.arxiv_2409_16564.InvConvLayer.contDiff_inverse`,
  `Papers.arxiv_2409_16564.ThreeLayerNet.contDiff_eval`,
  `Papers.arxiv_2409_16564.GlowCoupling.contDiff_forward`,
  `Papers.arxiv_2409_16564.GlowCoupling.contDiff_inverse`,
  `Papers.arxiv_2409_16564.GlowStep.contDiff_toCoordHomeomorph`,
  `Papers.arxiv_2409_16564.GlowStep.contDiff_toCoordHomeomorph_symm`,
  `Papers.arxiv_2409_16564.GlowStep.contDiff_toHomeomorph`,
  `Papers.arxiv_2409_16564.GlowStep.contDiff_toHomeomorph_symm`,
  `Papers.arxiv_2409_16564.GlowStep.toNormalizingFlow`,
  `Papers.arxiv_2409_16564.GlowFlow.contDiff_toHomeomorph`,
  `Papers.arxiv_2409_16564.GlowFlow.contDiff_toHomeomorph_symm`,
  `Papers.arxiv_2409_16564.GlowFlow.toNormalizingFlow`,
  `Papers.arxiv_2409_16564.GlowFlow.toNormalizingFlow_eq_composeList`.

## Source correspondence

* `sec:glow`, `eq:NF-consist-of`, `eq:step-flow`: exact invertibility and `C^n` diffeomorphism
  regularity of Glow steps and multi-step flows under smooth activations.

## Formalization notes

ReLU activations used in `eq:step-flow` are globally continuous (giving homeomorphisms via
`GlowModel`) while `C¹` activations promote `GlowFlow` to a global `C¹` `NormalizingFlow`; see
`Papers/arxiv_2409_16564/README.md` (`## Formalization Notes`) for coercivity analysis.
-/

public section

namespace Papers.arxiv_2409_16564

open Filter Metric PaperLib Set
open scoped ContDiff Real Topology

/-! ### Glow Architecture: Exact Inverses and Smoothness -/

section GlowRegularity

namespace GlowStep

/-- Explicit expanded formula for the inverse homeomorphism `(S.toHomeomorph hact).symm` on
`EuclideanSpace ℝ (Fin (glowDim halfC spatial))`. -/
theorem toHomeomorph_symm_eq_expanded {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act)
    (y : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (S.toHomeomorph hact).symm y =
      WithLp.toLp 2 (Analysis.permLayerFun S.squeeze⁻¹
        (S.actNorm.inverse (S.invConv.inverse (S.coupling.inverse act
          (Analysis.permLayerFun S.splitPerm⁻¹ y.ofLp))))) := by
  rw [toHomeomorph_symm_apply, toCoordHomeomorph_symm_apply]

end GlowStep

namespace GlowFlow

/-- Reversal formula for the inverse homeomorphism of a multi-step `GlowFlow`. -/
theorem toHomeomorph_symm_eq {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act) :
    (G.toHomeomorph hact).symm = Analysis.composeHomeomorphList
      (G.steps.reverse.map fun s ↦ (s.toHomeomorph hact).symm) := by
  simp only [toHomeomorph_def, Analysis.composeHomeomorphList_symm_eq, List.map_reverse,
    List.map_map, Function.comp_def]

/-- Inverse of an empty `GlowFlow` acts as the identity. -/
@[grind =]
theorem toHomeomorph_symm_nil {halfC spatial : ℕ} {act : ℝ → ℝ} (hact : Continuous act)
    (y : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    ((⟨[]⟩ : GlowFlow halfC spatial).toHomeomorph hact).symm y = y := by
  rw [toHomeomorph_nil]
  rfl

/-- Stepwise inverse evaluation for a cons `GlowFlow`. -/
@[grind =]
theorem toHomeomorph_symm_cons {halfC spatial : ℕ} (s : GlowStep halfC spatial)
    (ss : List (GlowStep halfC spatial)) {act : ℝ → ℝ} (hact : Continuous act)
    (y : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    ((⟨s :: ss⟩ : GlowFlow halfC spatial).toHomeomorph hact).symm y =
      (s.toHomeomorph hact).symm
        (((⟨ss⟩ : GlowFlow halfC spatial).toHomeomorph hact).symm y) := by
  rw [toHomeomorph_cons]
  rfl

/-- Left-inverse identity `(G.toHomeomorph hact).symm (G.toHomeomorph hact x) = x`. -/
theorem toHomeomorph_symm_apply_apply {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (G.toHomeomorph hact).symm (G.toHomeomorph hact x) = x :=
  (G.toHomeomorph hact).symm_apply_apply x

/-- Right-inverse identity `G.toHomeomorph hact ((G.toHomeomorph hact).symm y) = y`. -/
theorem toHomeomorph_apply_symm_apply {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act)
    (y : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    G.toHomeomorph hact ((G.toHomeomorph hact).symm y) = y :=
  (G.toHomeomorph hact).apply_symm_apply y

end GlowFlow

/-- Smoothness (`ContDiff ℝ n`) of a coordinate permutation layer `Analysis.permLayerFun σ`. -/
theorem contDiff_permLayerFun {n : ℕ∞ω} {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    ContDiff ℝ n (Analysis.permLayerFun σ) := by
  have hfun : (Analysis.permLayerFun σ : (Fin d → ℝ) → Fin d → ℝ) =
      fun x i ↦ x (σ i) := funext fun x ↦ funext fun i ↦ Analysis.permLayerFun_def σ x i
  rw [hfun]
  exact contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) (σ i)

namespace ActNormLayer

/-- Smoothness (`ContDiff ℝ n`) of `ActNormLayer.forward`. -/
theorem contDiff_forward {n : ℕ∞ω} {d : ℕ} (L : ActNormLayer d) :
    ContDiff ℝ n L.forward := by
  have hfun : L.forward = fun x i ↦ L.scale i * x i + L.bias i :=
    funext fun x ↦ forward_def L x
  rw [hfun]
  exact contDiff_pi.mpr fun i ↦
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)).add contDiff_const

/-- Smoothness (`ContDiff ℝ n`) of `ActNormLayer.inverse`. -/
theorem contDiff_inverse {n : ℕ∞ω} {d : ℕ} (L : ActNormLayer d) :
    ContDiff ℝ n L.inverse := by
  have hfun : L.inverse = fun y i ↦ (y i - L.bias i) / L.scale i :=
    funext fun y ↦ inverse_def L y
  rw [hfun]
  exact contDiff_pi.mpr fun i ↦
    ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).sub contDiff_const).div_const (L.scale i)

end ActNormLayer

namespace InvConvLayer

/-- Smoothness (`ContDiff ℝ n`) of `InvConvLayer.forward`. -/
theorem contDiff_forward {n : ℕ∞ω} {halfC spatial : ℕ} (L : InvConvLayer halfC spatial) :
    ContDiff ℝ n L.forward := by
  have hfun : L.forward = fun x k ↦
      let cp := (glowChanSpatialEquiv halfC spatial).symm k
      ∑ c' : Fin (2 * halfC), L.weight cp.1 c' *
        x (glowChanSpatialEquiv halfC spatial (c', cp.2)) :=
    funext fun x ↦ forward_def L x
  rw [hfun]
  refine contDiff_pi.mpr fun k ↦ ?_
  exact ContDiff.sum fun c' _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin (glowDim halfC spatial) ↦ ℝ)
      (glowChanSpatialEquiv halfC spatial (c', ((glowChanSpatialEquiv halfC spatial).symm k).2)))

/-- Smoothness (`ContDiff ℝ n`) of `InvConvLayer.inverse`. -/
theorem contDiff_inverse {n : ℕ∞ω} {halfC spatial : ℕ} (L : InvConvLayer halfC spatial) :
    ContDiff ℝ n L.inverse := by
  have hfun : L.inverse = fun y k ↦
      let cp := (glowChanSpatialEquiv halfC spatial).symm k
      ∑ c' : Fin (2 * halfC), L.weight⁻¹ cp.1 c' *
        y (glowChanSpatialEquiv halfC spatial (c', cp.2)) :=
    funext fun y ↦ inverse_def L y
  rw [hfun]
  refine contDiff_pi.mpr fun k ↦ ?_
  exact ContDiff.sum fun c' _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin (glowDim halfC spatial) ↦ ℝ)
      (glowChanSpatialEquiv halfC spatial (c', ((glowChanSpatialEquiv halfC spatial).symm k).2)))

end InvConvLayer

private lemma contDiff_affineLayer_eval {n : ℕ∞ω} {d₁ d₂ : ℕ}
    (L : NeuralNetwork.AffineLayer d₁ d₂) :
    ContDiff ℝ n L.eval := by
  have hfun : L.eval = fun x i ↦ (∑ j : Fin d₁, L.weight i j * x j) + L.bias i :=
    funext fun x ↦ funext fun i ↦ by
      rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine contDiff_pi.mpr fun i ↦ ?_
  exact (ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d₁ ↦ ℝ) j)).add contDiff_const

private lemma contDiff_annChain_realize {n : ℕ∞ω} {m k : ℕ} (c : NeuralNetwork.ANNChain m k)
    {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n (c.realize act) := by
  induction c with
  | single L =>
    have hfun : (NeuralNetwork.ANNChain.single L).realize act = L.eval :=
      funext fun x ↦ NeuralNetwork.ANNChain.realize_single L act x
    rw [hfun]
    exact contDiff_affineLayer_eval L
  | @cons m' r k' head tail ih =>
    have hact_pi : ContDiff ℝ n (NeuralNetwork.multidimAct act (d := r)) := by
      have hfun : (NeuralNetwork.multidimAct act (d := r)) = fun x i ↦ act (x i) :=
        funext fun x ↦ NeuralNetwork.multidimAct_def act x
      rw [hfun]
      exact contDiff_pi.mpr fun i ↦ hact.comp (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) i)
    have hfun : (NeuralNetwork.ANNChain.cons head tail).realize act =
        fun x ↦ tail.realize act (NeuralNetwork.multidimAct act (head.eval x)) :=
      funext fun x ↦ NeuralNetwork.ANNChain.realize_cons head tail act x
    rw [hfun]
    exact ih.comp (hact_pi.comp (contDiff_affineLayer_eval head))

namespace ThreeLayerNet

/-- Smoothness (`ContDiff ℝ n`) of `net.eval act` when `act` is `ContDiff ℝ n`. -/
theorem contDiff_eval {n : ℕ∞ω} {d h1 h2 : ℕ} (net : ThreeLayerNet d h1 h2)
    {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n (net.eval act) := by
  have hreal : ContDiff ℝ n (net.toANNChain.realize act) :=
    contDiff_annChain_realize net.toANNChain hact
  have hfun : net.eval act =
      fun x ↦ (fun i ↦ net.toANNChain.realize act x (Fin.castAdd d i),
        fun j ↦ net.toANNChain.realize act x (Fin.natAdd d j)) :=
    funext fun x ↦ eval_def net act x
  rw [hfun]
  refine ContDiff.prodMk ?_ ?_
  · exact contDiff_pi.mpr fun i ↦
      (contDiff_apply ℝ (fun _ : Fin (d + d) ↦ ℝ) (Fin.castAdd d i)).comp hreal
  · exact contDiff_pi.mpr fun j ↦
      (contDiff_apply ℝ (fun _ : Fin (d + d) ↦ ℝ) (Fin.natAdd d j)).comp hreal

end ThreeLayerNet

private lemma contDiff_splitFirst {n : ℕ∞ω} {halfC spatial : ℕ} :
    ContDiff ℝ n (splitFirst (halfC := halfC) (spatial := spatial)) := by
  have hfun : (splitFirst (halfC := halfC) (spatial := spatial)) =
      fun x i ↦ x (Fin.castAdd (halfC * spatial) i) :=
    funext fun x ↦ funext fun i ↦ splitFirst_apply x i
  rw [hfun]
  exact contDiff_pi.mpr fun i ↦
    contDiff_apply ℝ (fun _ : Fin (glowDim halfC spatial) ↦ ℝ) (Fin.castAdd (halfC * spatial) i)

private lemma contDiff_splitSecond {n : ℕ∞ω} {halfC spatial : ℕ} :
    ContDiff ℝ n (splitSecond (halfC := halfC) (spatial := spatial)) := by
  have hfun : (splitSecond (halfC := halfC) (spatial := spatial)) =
      fun x j ↦ x (Fin.natAdd (halfC * spatial) j) :=
    funext fun x ↦ funext fun j ↦ splitSecond_apply x j
  rw [hfun]
  exact contDiff_pi.mpr fun j ↦
    contDiff_apply ℝ (fun _ : Fin (glowDim halfC spatial) ↦ ℝ) (Fin.natAdd (halfC * spatial) j)

namespace GlowCoupling

/-- Smoothness (`ContDiff ℝ n`) of `GlowCoupling.forward` when `act` is `ContDiff ℝ n`. -/
theorem contDiff_forward {n : ℕ∞ω} {halfC spatial h1 h2 : ℕ}
    (C : GlowCoupling halfC spatial h1 h2) {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n (C.forward act) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  have hnet : ContDiff ℝ n (fun x ↦ C.net.eval act (splitSecond x)) :=
    (C.net.contDiff_eval hact).comp contDiff_splitSecond
  by_cases hk : k.val < halfC * spatial
  · let idx : Fin (halfC * spatial) := ⟨k.val, hk⟩
    have hfun : (fun x ↦ C.forward act x k) = fun x ↦
        Real.exp ((C.net.eval act (splitSecond x)).1 idx) *
          splitFirst x idx + (C.net.eval act (splitSecond x)).2 idx :=
      funext fun x ↦ by rw [forward_def]; exact joinHalves_of_lt _ _ hk
    rw [hfun]
    have h1 : ContDiff ℝ n (fun x ↦ (C.net.eval act (splitSecond x)).1 idx) :=
      (contDiff_apply ℝ (fun _ : Fin (halfC * spatial) ↦ ℝ) idx).comp (contDiff_fst.comp hnet)
    have h2 : ContDiff ℝ n (fun x ↦ (C.net.eval act (splitSecond x)).2 idx) :=
      (contDiff_apply ℝ (fun _ : Fin (halfC * spatial) ↦ ℝ) idx).comp (contDiff_snd.comp hnet)
    have hxa : ContDiff ℝ n (fun x ↦ splitFirst x idx) :=
      (contDiff_apply ℝ (fun _ : Fin (halfC * spatial) ↦ ℝ) idx).comp contDiff_splitFirst
    exact ((Real.contDiff_exp.of_le le_top).comp h1 |>.mul hxa).add h2
  · have hle : halfC * spatial ≤ k.val := Nat.le_of_not_lt hk
    let idx : Fin (halfC * spatial) :=
      ⟨k.val - halfC * spatial, Nat.sub_lt_left_of_lt_add hle k.isLt⟩
    have hfun : (fun x ↦ C.forward act x k) = fun x ↦ splitSecond x idx :=
      funext fun x ↦ by rw [forward_def]; exact joinHalves_of_le _ _ hle
    rw [hfun]
    exact (contDiff_apply ℝ (fun _ : Fin (halfC * spatial) ↦ ℝ) idx).comp contDiff_splitSecond

/-- Smoothness (`ContDiff ℝ n`) of `GlowCoupling.inverse` when `act` is `ContDiff ℝ n`. -/
theorem contDiff_inverse {n : ℕ∞ω} {halfC spatial h1 h2 : ℕ}
    (C : GlowCoupling halfC spatial h1 h2) {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n (C.inverse act) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  have hnet : ContDiff ℝ n (fun y ↦ C.net.eval act (splitSecond y)) :=
    (C.net.contDiff_eval hact).comp contDiff_splitSecond
  by_cases hk : k.val < halfC * spatial
  · let idx : Fin (halfC * spatial) := ⟨k.val, hk⟩
    have hfun : (fun y ↦ C.inverse act y k) = fun y ↦
        Real.exp (-(C.net.eval act (splitSecond y)).1 idx) *
          (splitFirst y idx - (C.net.eval act (splitSecond y)).2 idx) :=
      funext fun y ↦ by rw [inverse_def]; exact joinHalves_of_lt _ _ hk
    rw [hfun]
    have h1 : ContDiff ℝ n (fun y ↦ (C.net.eval act (splitSecond y)).1 idx) :=
      (contDiff_apply ℝ (fun _ : Fin (halfC * spatial) ↦ ℝ) idx).comp (contDiff_fst.comp hnet)
    have h2 : ContDiff ℝ n (fun y ↦ (C.net.eval act (splitSecond y)).2 idx) :=
      (contDiff_apply ℝ (fun _ : Fin (halfC * spatial) ↦ ℝ) idx).comp (contDiff_snd.comp hnet)
    have hya : ContDiff ℝ n (fun y ↦ splitFirst y idx) :=
      (contDiff_apply ℝ (fun _ : Fin (halfC * spatial) ↦ ℝ) idx).comp contDiff_splitFirst
    exact ((Real.contDiff_exp.of_le le_top).comp h1.neg).mul (hya.sub h2)
  · have hle : halfC * spatial ≤ k.val := Nat.le_of_not_lt hk
    let idx : Fin (halfC * spatial) :=
      ⟨k.val - halfC * spatial, Nat.sub_lt_left_of_lt_add hle k.isLt⟩
    have hfun : (fun y ↦ C.inverse act y k) = fun y ↦ splitSecond y idx :=
      funext fun y ↦ by rw [inverse_def]; exact joinHalves_of_le _ _ hle
    rw [hfun]
    exact (contDiff_apply ℝ (fun _ : Fin (halfC * spatial) ↦ ℝ) idx).comp contDiff_splitSecond

end GlowCoupling

namespace GlowStep

/-- Smoothness (`ContDiff ℝ n`) of `S.toCoordHomeomorph` when `act` is `ContDiff ℝ n`. -/
theorem contDiff_toCoordHomeomorph {n : ℕ∞ω} {halfC spatial : ℕ}
    (S : GlowStep halfC spatial) {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n (S.toCoordHomeomorph hact.continuous) := by
  have hfun : (⇑(S.toCoordHomeomorph hact.continuous) :
      (Fin (glowDim halfC spatial) → ℝ) → _) =
      fun x ↦ Analysis.permLayerFun S.splitPerm (S.coupling.forward act
        (S.invConv.forward (S.actNorm.forward (Analysis.permLayerFun S.squeeze x)))) :=
    funext (toCoordHomeomorph_apply S hact.continuous)
  rw [hfun]
  exact (contDiff_permLayerFun S.splitPerm).comp ((S.coupling.contDiff_forward hact).comp
    (S.invConv.contDiff_forward.comp (S.actNorm.contDiff_forward.comp
      (contDiff_permLayerFun S.squeeze))))

/-- Smoothness (`ContDiff ℝ n`) of `(S.toCoordHomeomorph _).symm` when `act` is `ContDiff ℝ n`.
-/
theorem contDiff_toCoordHomeomorph_symm {n : ℕ∞ω} {halfC spatial : ℕ}
    (S : GlowStep halfC spatial) {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n ((S.toCoordHomeomorph hact.continuous).symm) := by
  have hfun : (⇑(S.toCoordHomeomorph hact.continuous).symm :
      (Fin (glowDim halfC spatial) → ℝ) → _) =
      fun y ↦ Analysis.permLayerFun S.squeeze⁻¹ (S.actNorm.inverse
        (S.invConv.inverse (S.coupling.inverse act (Analysis.permLayerFun S.splitPerm⁻¹ y)))) :=
    funext (toCoordHomeomorph_symm_apply S hact.continuous)
  rw [hfun]
  exact (contDiff_permLayerFun S.squeeze⁻¹).comp (S.actNorm.contDiff_inverse.comp
    (S.invConv.contDiff_inverse.comp ((S.coupling.contDiff_inverse hact).comp
      (contDiff_permLayerFun S.splitPerm⁻¹))))

/-- Smoothness (`ContDiff ℝ n`) of `S.toHomeomorph` on Euclidean space when `act` is
`ContDiff ℝ n`. -/
theorem contDiff_toHomeomorph {n : ℕ∞ω} {halfC spatial : ℕ}
    (S : GlowStep halfC spatial) {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n (S.toHomeomorph hact.continuous) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (glowDim halfC spatial) ↦ ℝ)
  have hfun : (⇑(S.toHomeomorph hact.continuous) :
      EuclideanSpace ℝ (Fin (glowDim halfC spatial)) → _) =
      fun x ↦ e.symm (S.toCoordHomeomorph hact.continuous (e x)) :=
    funext (toHomeomorph_apply S hact.continuous)
  rw [hfun]
  exact e.symm.contDiff.comp ((S.contDiff_toCoordHomeomorph hact).comp e.contDiff)

/-- Smoothness (`ContDiff ℝ n`) of `(S.toHomeomorph _).symm` on Euclidean space when `act` is
`ContDiff ℝ n`. -/
theorem contDiff_toHomeomorph_symm {n : ℕ∞ω} {halfC spatial : ℕ}
    (S : GlowStep halfC spatial) {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n ((S.toHomeomorph hact.continuous).symm) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (glowDim halfC spatial) ↦ ℝ)
  have hfun : (⇑(S.toHomeomorph hact.continuous).symm :
      EuclideanSpace ℝ (Fin (glowDim halfC spatial)) → _) =
      fun y ↦ e.symm ((S.toCoordHomeomorph hact.continuous).symm (e y)) :=
    funext (toHomeomorph_symm_apply S hact.continuous)
  rw [hfun]
  exact e.symm.contDiff.comp ((S.contDiff_toCoordHomeomorph_symm hact).comp e.contDiff)

/-- Promote a single `GlowStep` with `C^1` activation to a `NormalizingFlow`. -/
noncomputable def toNormalizingFlow {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act) :
    NormalizingFlow (glowDim halfC spatial) where
  normMap :=
    { toHomeomorph := S.toHomeomorph hact1.continuous
      contDiff_toFun := S.contDiff_toHomeomorph hact1
      contDiff_invFun := S.contDiff_toHomeomorph_symm hact1 }

@[simp, grind =]
theorem toNormalizingFlow_apply {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (S.toNormalizingFlow hact1).normMap x = S.toHomeomorph hact1.continuous x := by rfl

@[grind =]
theorem toNormalizingFlow_symm_apply {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act)
    (y : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (S.toNormalizingFlow hact1).genMap y = (S.toHomeomorph hact1.continuous).symm y := by
  rw [NormalizingFlow.genMap_apply]
  rfl

end GlowStep

namespace GlowFlow

private theorem contDiff_toHomeomorph_list {n : ℕ∞ω} {halfC spatial : ℕ}
    (ss : List (GlowStep halfC spatial)) {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n ((⟨ss⟩ : GlowFlow halfC spatial).toHomeomorph hact.continuous) := by
  induction ss with
  | nil =>
    have hfun : (⇑((⟨[]⟩ : GlowFlow halfC spatial).toHomeomorph hact.continuous) :
        EuclideanSpace ℝ (Fin (glowDim halfC spatial)) → _) = id :=
      funext fun x ↦ by rw [toHomeomorph_nil]; rfl
    rw [hfun]
    exact contDiff_id
  | cons s ss ih =>
    have hfun : (⇑((⟨s :: ss⟩ : GlowFlow halfC spatial).toHomeomorph hact.continuous) :
        EuclideanSpace ℝ (Fin (glowDim halfC spatial)) → _) =
        (⇑((⟨ss⟩ : GlowFlow halfC spatial).toHomeomorph hact.continuous)) ∘
          (⇑(s.toHomeomorph hact.continuous)) :=
      funext fun x ↦ by rw [toHomeomorph_cons]; rfl
    rw [hfun]
    exact ih.comp (s.contDiff_toHomeomorph hact)

private theorem contDiff_toHomeomorph_symm_list {n : ℕ∞ω} {halfC spatial : ℕ}
    (ss : List (GlowStep halfC spatial)) {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n (((⟨ss⟩ : GlowFlow halfC spatial).toHomeomorph hact.continuous).symm) := by
  induction ss with
  | nil =>
    have hfun : (⇑(((⟨[]⟩ : GlowFlow halfC spatial).toHomeomorph hact.continuous).symm) :
        EuclideanSpace ℝ (Fin (glowDim halfC spatial)) → _) = id :=
      funext fun y ↦ by rw [toHomeomorph_symm_nil]; rfl
    rw [hfun]
    exact contDiff_id
  | cons s ss ih =>
    have hfun : (⇑(((⟨s :: ss⟩ : GlowFlow halfC spatial).toHomeomorph hact.continuous).symm) :
        EuclideanSpace ℝ (Fin (glowDim halfC spatial)) → _) =
        (⇑(s.toHomeomorph hact.continuous).symm) ∘
          (⇑(((⟨ss⟩ : GlowFlow halfC spatial).toHomeomorph hact.continuous).symm)) :=
      funext fun y ↦ by rw [toHomeomorph_symm_cons]; rfl
    rw [hfun]
    exact (s.contDiff_toHomeomorph_symm hact).comp ih

/-- Smoothness (`ContDiff ℝ n`) of `G.toHomeomorph` when `act` is `ContDiff ℝ n`. -/
theorem contDiff_toHomeomorph {n : ℕ∞ω} {halfC spatial : ℕ}
    (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n (G.toHomeomorph hact.continuous) := by
  rcases G with ⟨ss⟩
  exact contDiff_toHomeomorph_list ss hact

/-- Smoothness (`ContDiff ℝ n`) of `(G.toHomeomorph _).symm` when `act` is `ContDiff ℝ n`. -/
theorem contDiff_toHomeomorph_symm {n : ℕ∞ω} {halfC spatial : ℕ}
    (G : GlowFlow halfC spatial) {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n ((G.toHomeomorph hact.continuous).symm) := by
  rcases G with ⟨ss⟩
  exact contDiff_toHomeomorph_symm_list ss hact

/-- Promote a multi-step `GlowFlow` with `C^1` activation to a `NormalizingFlow`. -/
noncomputable def toNormalizingFlow {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act) :
    NormalizingFlow (glowDim halfC spatial) where
  normMap :=
    { toHomeomorph := G.toHomeomorph hact1.continuous
      contDiff_toFun := G.contDiff_toHomeomorph hact1
      contDiff_invFun := G.contDiff_toHomeomorph_symm hact1 }

@[simp, grind =]
theorem toNormalizingFlow_apply {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (G.toNormalizingFlow hact1).normMap x = G.toHomeomorph hact1.continuous x := by rfl

@[grind =]
theorem toNormalizingFlow_symm_apply {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act)
    (y : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (G.toNormalizingFlow hact1).genMap y = (G.toHomeomorph hact1.continuous).symm y := by
  rw [NormalizingFlow.genMap_apply]
  rfl

/-- `G.toNormalizingFlow hact1` equals `NormalizingFlow.composeList` applied to its step flows. -/
theorem toNormalizingFlow_eq_composeList {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act) :
    G.toNormalizingFlow hact1 =
      NormalizingFlow.composeList (G.steps.map fun s ↦ s.toNormalizingFlow hact1) := by
  rcases G with ⟨ss⟩
  induction ss with
  | nil =>
    ext x i
    simp [toHomeomorph_nil]
  | cons s ss ih =>
    ext x i
    simp only [toNormalizingFlow_apply, toHomeomorph_cons, Homeomorph.trans_apply,
      List.map_cons, NormalizingFlow.composeList_cons, NormalizingFlow.comp_apply,
      GlowStep.toNormalizingFlow_apply, ← ih]

end GlowFlow

end GlowRegularity

end Papers.arxiv_2409_16564
