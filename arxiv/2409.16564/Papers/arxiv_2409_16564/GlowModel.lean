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

public import Papers.arxiv_2409_16564.GlowLayers

/-!
# Glow Coupling, Composite Flow Architecture, and Coercive / Non-Coercive ReLU Examples

Defines Glow affine coupling layers, single Glow flow steps, multi-step composite Glow normalizing
flows, and concrete coercive and non-coercive ReLU Glow models for Chao Wang and
Alexandre H. Thiery's *Normalizing flow regularization for photoacoustic tomography*
(`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`, Section `sec:glow`,
`eq:NF-consist-of`, `eq:step-flow`).

## Main declarations

* `Papers.arxiv_2409_16564.GlowCoupling`,
  `Papers.arxiv_2409_16564.GlowCoupling.continuous_logDet`,
  `Papers.arxiv_2409_16564.GlowStep`,
  `Papers.arxiv_2409_16564.GlowStep.continuous_stepLogDet`,
  `Papers.arxiv_2409_16564.GlowFlow`.
* `Papers.arxiv_2409_16564.GlowFlow.toHomeomorph`,
  `Papers.arxiv_2409_16564.GlowFlow.logDet`,
  `Papers.arxiv_2409_16564.GlowFlow.continuous_logDet`,
  `Papers.arxiv_2409_16564.GlowFlow.regularizer`,
  `Papers.arxiv_2409_16564.GlowFlow.continuous_regularizer`,
  `Papers.arxiv_2409_16564.GlowFlow.continuous_regularizer_relu`.
* `Papers.arxiv_2409_16564.GlowFlow.shiftAddNet`,
  `Papers.arxiv_2409_16564.GlowFlow.coerciveExample`,
  `Papers.arxiv_2409_16564.GlowFlow.posAbsScaleNet`,
  `Papers.arxiv_2409_16564.GlowFlow.negAbsScaleNet`,
  `Papers.arxiv_2409_16564.GlowFlow.nonCoerciveStep1`,
  `Papers.arxiv_2409_16564.GlowFlow.nonCoerciveStep2`,
  `Papers.arxiv_2409_16564.GlowFlow.nonCoerciveExample`.

## Source correspondence

* `sec:glow`, `eq:NF-consist-of`, `eq:step-flow`: Glow affine coupling layer `f³`, step
  composition `h ∘ f³ ∘ f² ∘ f¹ ∘ q`, and multi-step flow `N_θ`.

## Formalization notes

`GlowFlow.nonCoerciveExample` supplies a concrete two-step ReLU Glow normalizing flow whose
regularizer is later shown not to be coercive or bounded below, illustrating why well-posedness
theorems require explicit regularizer coercivity (`Papers/arxiv_2409_16564/README.md`).
-/

public section

namespace Papers.arxiv_2409_16564

open PaperLib

section GlowArchitectureDefs

/-- Glow affine coupling layer `f³(x_a, x_b) = (exp(log g¹(x_b)) ⊙ x_a + g²(x_b), x_b)` where
`[log g¹, g²] = NN(x_b)` is evaluated by a three-layer ReLU neural network. -/
@[ext]
structure GlowCoupling (halfC spatial h1 h2 : ℕ) where
  /-- Three-layer network computing `(log g¹, g²)` from the second channel half `x_b`. -/
  net : ThreeLayerNet (halfC * spatial) h1 h2

namespace GlowCoupling

/-- Forward map `(x_a, x_b) ↦ (exp((NN x_b).1) ⊙ x_a + (NN x_b).2, x_b)`. -/
noncomputable def forward {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    (act : ℝ → ℝ) (x : Fin (glowDim halfC spatial) → ℝ) : Fin (glowDim halfC spatial) → ℝ :=
  let xb := splitSecond x
  let params := C.net.eval act xb
  joinHalves (fun i ↦ Real.exp (params.1 i) * splitFirst x i + params.2 i) xb

/-- Exact closed-form inverse `(y_a, y_b) ↦ (exp(-(NN y_b).1) ⊙ (y_a - (NN y_b).2), y_b)`. -/
noncomputable def inverse {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    (act : ℝ → ℝ) (y : Fin (glowDim halfC spatial) → ℝ) : Fin (glowDim halfC spatial) → ℝ :=
  let yb := splitSecond y
  let params := C.net.eval act yb
  joinHalves (fun i ↦ Real.exp (-params.1 i) * (splitFirst y i - params.2 i)) yb

theorem forward_def {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    (act : ℝ → ℝ) (x : Fin (glowDim halfC spatial) → ℝ) :
    C.forward act x =
      let xb := splitSecond x
      let params := C.net.eval act xb
      joinHalves (fun i ↦ Real.exp (params.1 i) * splitFirst x i + params.2 i) xb := by rfl

theorem inverse_def {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    (act : ℝ → ℝ) (y : Fin (glowDim halfC spatial) → ℝ) :
    C.inverse act y =
      let yb := splitSecond y
      let params := C.net.eval act yb
      joinHalves (fun i ↦ Real.exp (-params.1 i) * (splitFirst y i - params.2 i)) yb := by rfl

/-- Homeomorphism induced by a Glow affine coupling layer for any continuous activation `act`. -/
noncomputable def toHomeomorph {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    {act : ℝ → ℝ} (hact : Continuous act) :
    (Fin (glowDim halfC spatial) → ℝ) ≃ₜ (Fin (glowDim halfC spatial) → ℝ) where
  toFun := C.forward act
  invFun := C.inverse act
  left_inv x := by
    simp only [forward_def, inverse_def, splitSecond_joinHalves, splitFirst_joinHalves]
    have h1 : (fun i ↦ Real.exp (-(C.net.eval act (splitSecond x)).1 i) *
        (Real.exp ((C.net.eval act (splitSecond x)).1 i) * splitFirst x i +
          (C.net.eval act (splitSecond x)).2 i - (C.net.eval act (splitSecond x)).2 i)) =
        splitFirst x := funext fun i ↦ by
      rw [add_sub_cancel_right, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [h1, joinHalves_split]
  right_inv y := by
    simp only [forward_def, inverse_def, splitSecond_joinHalves, splitFirst_joinHalves]
    have h1 : (fun i ↦ Real.exp ((C.net.eval act (splitSecond y)).1 i) *
        (Real.exp (-(C.net.eval act (splitSecond y)).1 i) *
          (splitFirst y i - (C.net.eval act (splitSecond y)).2 i)) +
        (C.net.eval act (splitSecond y)).2 i) = splitFirst y := funext fun i ↦ by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, sub_add_cancel]
    rw [h1, joinHalves_split]
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    have hc_xb : Continuous (splitSecond (halfC := halfC) (spatial := spatial)) := by
      have heq : splitSecond (halfC := halfC) (spatial := spatial) =
          fun x j ↦ x (Fin.natAdd (halfC * spatial) j) :=
        funext fun x ↦ funext fun j ↦ splitSecond_apply x j
      rw [heq]
      exact continuous_pi fun j ↦ continuous_apply _
    have hc_xa : Continuous (splitFirst (halfC := halfC) (spatial := spatial)) := by
      have heq : splitFirst (halfC := halfC) (spatial := spatial) =
          fun x i ↦ x (Fin.castAdd (halfC * spatial) i) :=
        funext fun x ↦ funext fun i ↦ splitFirst_apply x i
      rw [heq]
      exact continuous_pi fun i ↦ continuous_apply _
    have hc_net := (C.net.continuous_eval hact).comp hc_xb
    by_cases hk : k.val < halfC * spatial
    · have heq : (fun x ↦ C.forward act x k) = fun x ↦
          Real.exp ((C.net.eval act (splitSecond x)).1 ⟨k.val, hk⟩) *
            splitFirst x ⟨k.val, hk⟩ + (C.net.eval act (splitSecond x)).2 ⟨k.val, hk⟩ :=
        funext fun x ↦ by rw [forward_def]; exact joinHalves_of_lt _ _ hk
      rw [heq]
      exact ((Real.continuous_exp.comp
        ((continuous_apply _).comp (continuous_fst.comp hc_net))).mul
        ((continuous_apply (⟨k.val, hk⟩ : Fin (halfC * spatial))).comp hc_xa)).add
        ((continuous_apply _).comp (continuous_snd.comp hc_net))
    · have hle : halfC * spatial ≤ k.val := Nat.le_of_not_lt hk
      have heq : (fun x ↦ C.forward act x k) = fun x ↦
          splitSecond x ⟨k.val - halfC * spatial, Nat.sub_lt_left_of_lt_add hle k.isLt⟩ :=
        funext fun x ↦ by rw [forward_def]; exact joinHalves_of_le _ _ hle
      rw [heq]
      exact (continuous_apply
        (⟨k.val - halfC * spatial, Nat.sub_lt_left_of_lt_add hle k.isLt⟩ :
          Fin (halfC * spatial))).comp hc_xb
  continuous_invFun := by
    refine continuous_pi fun k ↦ ?_
    have hc_yb : Continuous (splitSecond (halfC := halfC) (spatial := spatial)) := by
      have heq : splitSecond (halfC := halfC) (spatial := spatial) =
          fun y j ↦ y (Fin.natAdd (halfC * spatial) j) :=
        funext fun y ↦ funext fun j ↦ splitSecond_apply y j
      rw [heq]
      exact continuous_pi fun j ↦ continuous_apply _
    have hc_ya : Continuous (splitFirst (halfC := halfC) (spatial := spatial)) := by
      have heq : splitFirst (halfC := halfC) (spatial := spatial) =
          fun y i ↦ y (Fin.castAdd (halfC * spatial) i) :=
        funext fun y ↦ funext fun i ↦ splitFirst_apply y i
      rw [heq]
      exact continuous_pi fun i ↦ continuous_apply _
    have hc_net := (C.net.continuous_eval hact).comp hc_yb
    by_cases hk : k.val < halfC * spatial
    · have heq : (fun y ↦ C.inverse act y k) = fun y ↦
          Real.exp (-(C.net.eval act (splitSecond y)).1 ⟨k.val, hk⟩) *
            (splitFirst y ⟨k.val, hk⟩ - (C.net.eval act (splitSecond y)).2 ⟨k.val, hk⟩) :=
        funext fun y ↦ by rw [inverse_def]; exact joinHalves_of_lt _ _ hk
      rw [heq]
      exact (Real.continuous_exp.comp
        ((continuous_apply _).comp (continuous_fst.comp hc_net)).neg).mul
        (((continuous_apply (⟨k.val, hk⟩ : Fin (halfC * spatial))).comp hc_ya).sub
          ((continuous_apply _).comp (continuous_snd.comp hc_net)))
    · have hle : halfC * spatial ≤ k.val := Nat.le_of_not_lt hk
      have heq : (fun y ↦ C.inverse act y k) = fun y ↦
          splitSecond y ⟨k.val - halfC * spatial, Nat.sub_lt_left_of_lt_add hle k.isLt⟩ :=
        funext fun y ↦ by rw [inverse_def]; exact joinHalves_of_le _ _ hle
      rw [heq]
      exact (continuous_apply
        (⟨k.val - halfC * spatial, Nat.sub_lt_left_of_lt_add hle k.isLt⟩ :
          Fin (halfC * spatial))).comp hc_yb

@[simp, grind =]
theorem toHomeomorph_apply {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    {act : ℝ → ℝ} (hact : Continuous act) (x : Fin (glowDim halfC spatial) → ℝ) :
    C.toHomeomorph hact x = C.forward act x := by rfl

@[simp, grind =]
theorem toHomeomorph_symm_apply {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    {act : ℝ → ℝ} (hact : Continuous act) (y : Fin (glowDim halfC spatial) → ℝ) :
    (C.toHomeomorph hact).symm y = C.inverse act y := by rfl

/-- Triangular Jacobian log-determinant `∑ i, (NN(x_b))_1 i` of a Glow coupling layer. -/
def logDet {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    (act : ℝ → ℝ) (x : Fin (glowDim halfC spatial) → ℝ) : ℝ :=
  ∑ i : Fin (halfC * spatial), (C.net.eval act (splitSecond x)).1 i

theorem logDet_def {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    (act : ℝ → ℝ) (x : Fin (glowDim halfC spatial) → ℝ) :
    C.logDet act x = ∑ i : Fin (halfC * spatial), (C.net.eval act (splitSecond x)).1 i := by rfl

/-- Continuity of the coupling log-determinant `C.logDet act` for any continuous scalar activation
`act`. -/
theorem continuous_logDet {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    {act : ℝ → ℝ} (hact : Continuous act) : Continuous (C.logDet act) := by
  have hfun : C.logDet act = fun x ↦
      ∑ i : Fin (halfC * spatial), (C.net.eval act (splitSecond x)).1 i :=
    funext (C.logDet_def act)
  have hc_xb : Continuous (splitSecond (halfC := halfC) (spatial := spatial)) := by
    have heq : splitSecond (halfC := halfC) (spatial := spatial) =
        fun x j ↦ x (Fin.natAdd (halfC * spatial) j) :=
      funext fun x ↦ funext fun j ↦ splitSecond_apply x j
    rw [heq]
    exact continuous_pi fun j ↦ continuous_apply _
  have hc_net := (C.net.continuous_eval hact).comp hc_xb
  rw [hfun]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_fst.comp hc_net)

end GlowCoupling

/-- Single Glow flow step `N_{θ, k} = h_k ∘ f³_k ∘ f²_k ∘ f¹_k ∘ q_k` on dimension
`glowDim halfC spatial`. -/
structure GlowStep (halfC spatial : ℕ) where
  /-- First hidden width of the three-layer coupling network. -/
  h1 : ℕ
  /-- Second hidden width of the three-layer coupling network. -/
  h2 : ℕ
  /-- Squeeze permutation `q_{θ,k}`. -/
  squeeze : Equiv.Perm (Fin (glowDim halfC spatial))
  /-- Activation normalization layer `f¹_{θ,k}`. -/
  actNorm : ActNormLayer (glowDim halfC spatial)
  /-- Invertible `1 × 1` convolution layer `f²_{θ,k}`. -/
  invConv : InvConvLayer halfC spatial
  /-- Affine coupling layer `f³_{θ,k}`. -/
  coupling : GlowCoupling halfC spatial h1 h2
  /-- Split/channel permutation `h_{θ,k}`. -/
  splitPerm : Equiv.Perm (Fin (glowDim halfC spatial))

namespace GlowStep

/-- Coordinate-space homeomorphism realized by one Glow step `h ∘ f³ ∘ f² ∘ f¹ ∘ q`. -/
noncomputable def toCoordHomeomorph {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act) :
    (Fin (glowDim halfC spatial) → ℝ) ≃ₜ (Fin (glowDim halfC spatial) → ℝ) :=
  Analysis.composeHomeomorphList
    [Analysis.permLayerHomeomorph S.squeeze,
     S.actNorm.toHomeomorph,
     S.invConv.toHomeomorph,
     S.coupling.toHomeomorph hact,
     Analysis.permLayerHomeomorph S.splitPerm]

theorem toCoordHomeomorph_apply {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act) (x : Fin (glowDim halfC spatial) → ℝ) :
    S.toCoordHomeomorph hact x =
      Analysis.permLayerFun S.splitPerm
        (S.coupling.forward act (S.invConv.forward (S.actNorm.forward
          (Analysis.permLayerFun S.squeeze x)))) := by
  simp [toCoordHomeomorph]

theorem toCoordHomeomorph_symm_apply {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act) (y : Fin (glowDim halfC spatial) → ℝ) :
    (S.toCoordHomeomorph hact).symm y =
      Analysis.permLayerFun S.squeeze⁻¹
        (S.actNorm.inverse (S.invConv.inverse (S.coupling.inverse act
          (Analysis.permLayerFun S.splitPerm⁻¹ y)))) := by
  simp [toCoordHomeomorph]

/-- Euclidean-space homeomorphism realized by one Glow step. -/
noncomputable def toHomeomorph {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act) :
    EuclideanSpace ℝ (Fin (glowDim halfC spatial)) ≃ₜ
      EuclideanSpace ℝ (Fin (glowDim halfC spatial)) :=
  (PiLp.homeomorph 2 fun _ : Fin (glowDim halfC spatial) ↦ ℝ).trans
    ((S.toCoordHomeomorph hact).trans
      (PiLp.homeomorph 2 fun _ : Fin (glowDim halfC spatial) ↦ ℝ).symm)

theorem toHomeomorph_apply {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    S.toHomeomorph hact x = WithLp.toLp 2 (S.toCoordHomeomorph hact x.ofLp) := by rfl

theorem toHomeomorph_symm_apply {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act)
    (y : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (S.toHomeomorph hact).symm y = WithLp.toLp 2 ((S.toCoordHomeomorph hact).symm y.ofLp) := by rfl

/-- Step log-determinant `log |det J_{N_{θ,k}}(x)|` summing actnorm, `1 × 1` conv, and coupling
contributions (squeeze and split permutations are orthogonal with unit determinant magnitude). -/
noncomputable def stepLogDet {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    (act : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) : ℝ :=
  let xq := Analysis.permLayerFun S.squeeze x.ofLp
  let x1 := S.actNorm.forward xq
  let x2 := S.invConv.forward x1
  S.actNorm.logDet + S.invConv.logDet + S.coupling.logDet act x2

theorem stepLogDet_def {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    (act : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    S.stepLogDet act x =
      S.actNorm.logDet + S.invConv.logDet +
        S.coupling.logDet act (S.invConv.forward (S.actNorm.forward
          (Analysis.permLayerFun S.squeeze x.ofLp))) := by rfl

/-- Continuity of the single-step log-determinant `S.stepLogDet act` for any continuous scalar
activation `act`. -/
theorem continuous_stepLogDet {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act) : Continuous (S.stepLogDet act) := by
  have hfun : S.stepLogDet act = fun x ↦
      S.actNorm.logDet + S.invConv.logDet +
        S.coupling.logDet act
          (S.invConv.toHomeomorph (S.actNorm.toHomeomorph
            (Analysis.permLayerHomeomorph S.squeeze x.ofLp))) :=
    funext fun x ↦ by
      rw [S.stepLogDet_def, Analysis.permLayerHomeomorph_apply, ActNormLayer.toHomeomorph_apply,
        InvConvLayer.toHomeomorph_apply]
  rw [hfun]
  have hc_q : Continuous fun x : EuclideanSpace ℝ (Fin (glowDim halfC spatial)) ↦
      Analysis.permLayerHomeomorph S.squeeze x.ofLp :=
    (Analysis.permLayerHomeomorph S.squeeze).continuous.comp
      (PiLp.continuous_ofLp 2 fun _ : Fin (glowDim halfC spatial) ↦ ℝ)
  have hc_inner :=
    S.invConv.toHomeomorph.continuous.comp (S.actNorm.toHomeomorph.continuous.comp hc_q)
  exact continuous_const.add ((S.coupling.continuous_logDet hact).comp hc_inner)

end GlowStep

/-- Multi-step Glow normalizing flow `N_θ = N_{θ, K} ∘ ... ∘ N_{θ, 1}` on
`EuclideanSpace ℝ (Fin (glowDim halfC spatial))`. -/
@[ext]
structure GlowFlow (halfC spatial : ℕ) where
  /-- Ordered list of Glow steps `[N_{θ, 1}, ..., N_{θ, K}]`. -/
  steps : List (GlowStep halfC spatial)

namespace GlowFlow

/-- Composed homeomorphism `N_θ` on `EuclideanSpace ℝ (Fin (glowDim halfC spatial))`. -/
noncomputable def toHomeomorph {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act) :
    EuclideanSpace ℝ (Fin (glowDim halfC spatial)) ≃ₜ
      EuclideanSpace ℝ (Fin (glowDim halfC spatial)) :=
  Analysis.composeHomeomorphList (G.steps.map fun s ↦ s.toHomeomorph hact)

theorem toHomeomorph_def {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act) :
    G.toHomeomorph hact =
      Analysis.composeHomeomorphList (G.steps.map fun s ↦ s.toHomeomorph hact) := by rfl

@[simp, grind =]
theorem toHomeomorph_nil {halfC spatial : ℕ} {act : ℝ → ℝ} (hact : Continuous act) :
    (⟨[]⟩ : GlowFlow halfC spatial).toHomeomorph hact =
      Homeomorph.refl (EuclideanSpace ℝ (Fin (glowDim halfC spatial))) := by rfl

@[simp, grind =]
theorem toHomeomorph_cons {halfC spatial : ℕ} (s : GlowStep halfC spatial)
    (ss : List (GlowStep halfC spatial)) {act : ℝ → ℝ} (hact : Continuous act) :
    (⟨s :: ss⟩ : GlowFlow halfC spatial).toHomeomorph hact =
      (s.toHomeomorph hact).trans ((⟨ss⟩ : GlowFlow halfC spatial).toHomeomorph hact) := by rfl

/-- Total log-absolute Jacobian determinant summed across all Glow steps by the chain rule. -/
noncomputable def logDet {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) : ℝ :=
  go G.steps x
where
  /-- Accumulate `stepLogDet` along the remaining steps starting from current latent state. -/
  go : List (GlowStep halfC spatial) → EuclideanSpace ℝ (Fin (glowDim halfC spatial)) → ℝ
    | [], _ => 0
    | s :: ss, cur => s.stepLogDet act cur + go ss (s.toHomeomorph hact cur)

theorem logDet_nil {halfC spatial : ℕ} {act : ℝ → ℝ} (hact : Continuous act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (⟨[]⟩ : GlowFlow halfC spatial).logDet hact x = 0 := by rfl

theorem logDet_cons {halfC spatial : ℕ} (s : GlowStep halfC spatial)
    (ss : List (GlowStep halfC spatial)) {act : ℝ → ℝ} (hact : Continuous act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (⟨s :: ss⟩ : GlowFlow halfC spatial).logDet hact x =
      s.stepLogDet act x + (⟨ss⟩ : GlowFlow halfC spatial).logDet hact (s.toHomeomorph hact x) := by
  rfl

/-- Glow regularization functional `R_Glow(x) = 1/2 * ‖N_θ(x)‖^2 - log |det J_{N_θ}(x)|`. -/
noncomputable def regularizer {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) : ℝ :=
  (1 / 2 : ℝ) * ‖G.toHomeomorph hact x‖ ^ 2 - G.logDet hact x

theorem regularizer_def {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    G.regularizer hact x = (1 / 2 : ℝ) * ‖G.toHomeomorph hact x‖ ^ 2 - G.logDet hact x := by rfl

/-- Continuity of the composite Glow log-determinant `G.logDet hact` for any continuous scalar
activation `act`. -/
theorem continuous_logDet {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act) : Continuous (G.logDet hact) := by
  cases G with
  | mk steps =>
    induction steps with
    | nil =>
      have hfun : (⟨[]⟩ : GlowFlow halfC spatial).logDet hact = fun _ ↦ 0 :=
        funext (logDet_nil hact)
      rw [hfun]
      exact continuous_const
    | cons s ss ih =>
      have hfun : (⟨s :: ss⟩ : GlowFlow halfC spatial).logDet hact =
          fun x ↦ s.stepLogDet act x +
            (⟨ss⟩ : GlowFlow halfC spatial).logDet hact (s.toHomeomorph hact x) :=
        funext (logDet_cons s ss hact)
      rw [hfun]
      exact (s.continuous_stepLogDet hact).add (ih.comp (s.toHomeomorph hact).continuous)

/-- Continuity of the Glow regularization functional `G.regularizer hact` for any continuous scalar
activation `act`. -/
theorem continuous_regularizer {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact : Continuous act) : Continuous (G.regularizer hact) := by
  have hfun : G.regularizer hact =
      fun x ↦ (1 / 2 : ℝ) * ‖G.toHomeomorph hact x‖ ^ 2 - G.logDet hact x :=
    funext (G.regularizer_def hact)
  rw [hfun]
  exact (continuous_const.mul (((G.toHomeomorph hact).continuous.norm).pow 2)).sub
    (G.continuous_logDet hact)

/-- Continuity of the ReLU Glow regularization functional
`G.regularizer NeuralNetwork.continuous_relu`. -/
theorem continuous_regularizer_relu {halfC spatial : ℕ} (G : GlowFlow halfC spatial) :
    Continuous (G.regularizer NeuralNetwork.continuous_relu) :=
  G.continuous_regularizer NeuralNetwork.continuous_relu

/-- Three-layer constant-shift coupling network realizing `(0, 1)` on `Fin 1 → ℝ`. -/
def shiftAddNet : ThreeLayerNet 1 1 1 where
  layer1 := ⟨0, 0⟩
  layer2 := ⟨0, 0⟩
  layer3 := ⟨0, fun i ↦ if i = 0 then 0 else 1⟩

/-- Concrete 1-step ReLU `GlowFlow` on `EuclideanSpace ℝ (Fin 2)` with constant zero log-scale
and unit translation, whose regularizer is globally continuous and coercive. -/
def coerciveExample : GlowFlow 1 1 where
  steps :=
    [{ h1 := 1
       h2 := 1
       squeeze := 1
       actNorm := ActNormLayer.idLayer 2
       invConv := InvConvLayer.idLayer 1 1
       coupling := ⟨shiftAddNet⟩
       splitPerm := 1 }]

private lemma permLayerFun_one {n : ℕ} (v : Fin n → ℝ) :
    Analysis.permLayerFun (1 : Equiv.Perm (Fin n)) v = v :=
  funext fun i ↦ Analysis.permLayerFun_def 1 v i

private lemma splitSecond_fin2_eq (v : Fin 2 → ℝ) :
    splitSecond (halfC := 1) (spatial := 1) v = fun _ ↦ v 1 := by
  ext j; fin_cases j; exact splitSecond_apply (halfC := 1) (spatial := 1) v 0

private lemma shiftAddNet_eval (u : Fin 1 → ℝ) :
    (shiftAddNet.eval NeuralNetwork.relu u).1 0 = 0 ∧
      (shiftAddNet.eval NeuralNetwork.relu u).2 0 = 1 := by
  have h1 : shiftAddNet.layer1.eval u = 0 := by
    ext i; rw [NeuralNetwork.AffineLayer.eval_def]; simp [shiftAddNet]
  have h2 : NeuralNetwork.multidimAct NeuralNetwork.relu (0 : Fin 1 → ℝ) = 0 := by
    ext i; rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def]; simp
  have h3 : shiftAddNet.layer2.eval (0 : Fin 1 → ℝ) = 0 := by
    ext i; rw [NeuralNetwork.AffineLayer.eval_def]; simp [shiftAddNet]
  have h4 : shiftAddNet.layer3.eval (0 : Fin 1 → ℝ) = fun i ↦ if i = 0 then 0 else 1 := by
    ext i; rw [NeuralNetwork.AffineLayer.eval_def]; simp [shiftAddNet]
  have hreal : shiftAddNet.toANNChain.realize NeuralNetwork.relu u =
      fun i ↦ if i = 0 then 0 else 1 := by
    rw [ThreeLayerNet.toANNChain_def, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      h1, h2, h3, h2, h4]
  constructor
  · rw [ThreeLayerNet.eval_def]
    dsimp only
    rw [hreal]
    simp
  · rw [ThreeLayerNet.eval_def]
    dsimp only
    rw [hreal]
    simp

/-- Closed-form evaluation of `GlowFlow.coerciveExample` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem coerciveExample_toHomeomorph (x : EuclideanSpace ℝ (Fin 2)) :
    coerciveExample.toHomeomorph NeuralNetwork.continuous_relu x =
      WithLp.toLp 2 ![x 0 + 1, x 1] := by
  let s0 : GlowStep 1 1 :=
    { h1 := 1
      h2 := 1
      squeeze := 1
      actNorm := ActNormLayer.idLayer 2
      invConv := InvConvLayer.idLayer 1 1
      coupling := ⟨shiftAddNet⟩
      splitPerm := 1 }
  rw [show coerciveExample = ⟨[s0]⟩ from rfl,
    toHomeomorph_cons, Homeomorph.trans_apply, toHomeomorph_nil, Homeomorph.refl_apply,
    GlowStep.toHomeomorph_apply, GlowStep.toCoordHomeomorph_apply]
  change WithLp.toLp 2 (Analysis.permLayerFun (1 : Equiv.Perm (Fin 2))
    (({ net := shiftAddNet } : GlowCoupling 1 1 1 1).forward NeuralNetwork.relu
      ((InvConvLayer.idLayer 1 1).forward ((ActNormLayer.idLayer 2).forward
        (Analysis.permLayerFun (1 : Equiv.Perm (Fin 2)) x.ofLp))))) =
    WithLp.toLp 2 ![x 0 + 1, x 1]
  rw [permLayerFun_one, ActNormLayer.idLayer_forward, InvConvLayer.idLayer_forward,
    permLayerFun_one]
  have hsh := shiftAddNet_eval (splitSecond (halfC := 1) (spatial := 1) x.ofLp)
  ext i
  fin_cases i
  · change ({ net := shiftAddNet } : GlowCoupling 1 1 1 1).forward
        NeuralNetwork.relu x.ofLp 0 = (WithLp.toLp 2 ![x 0 + 1, x 1]) 0
    rw [GlowCoupling.forward_def, joinHalves_of_lt _ _ (by decide : (0 : Fin 2).val < 1 * 1),
      splitFirst_apply (halfC := 1) (spatial := 1)]
    change Real.exp ((shiftAddNet.eval NeuralNetwork.relu
        (splitSecond (halfC := 1) (spatial := 1) x.ofLp)).1 0) *
        x.ofLp (Fin.castAdd (1 * 1) 0) +
      (shiftAddNet.eval NeuralNetwork.relu
        (splitSecond (halfC := 1) (spatial := 1) x.ofLp)).2 0 = x 0 + 1
    rw [hsh.1, hsh.2, Real.exp_zero, one_mul]; rfl
  · change ({ net := shiftAddNet } : GlowCoupling 1 1 1 1).forward
        NeuralNetwork.relu x.ofLp 1 = (WithLp.toLp 2 ![x 0 + 1, x 1]) 1
    rw [GlowCoupling.forward_def, joinHalves_of_le _ _ (by decide : 1 * 1 ≤ (1 : Fin 2).val),
      splitSecond_fin2_eq]
    rfl

/-- Vanishing log-determinant of `GlowFlow.coerciveExample`. -/
theorem coerciveExample_logDet (x : EuclideanSpace ℝ (Fin 2)) :
    coerciveExample.logDet NeuralNetwork.continuous_relu x = 0 := by
  let s0 : GlowStep 1 1 :=
    { h1 := 1
      h2 := 1
      squeeze := 1
      actNorm := ActNormLayer.idLayer 2
      invConv := InvConvLayer.idLayer 1 1
      coupling := ⟨shiftAddNet⟩
      splitPerm := 1 }
  rw [show coerciveExample = ⟨[s0]⟩ from rfl,
    logDet_cons, logDet_nil, add_zero, GlowStep.stepLogDet_def]
  change (ActNormLayer.idLayer 2).logDet + (InvConvLayer.idLayer 1 1).logDet +
      ({ net := shiftAddNet } : GlowCoupling 1 1 1 1).logDet NeuralNetwork.relu
        ((InvConvLayer.idLayer 1 1).forward ((ActNormLayer.idLayer 2).forward
          (Analysis.permLayerFun (1 : Equiv.Perm (Fin 2)) x.ofLp))) = 0
  rw [ActNormLayer.idLayer_logDet, InvConvLayer.idLayer_logDet, zero_add, zero_add,
    GlowCoupling.logDet_def, Fin.sum_univ_one]
  exact (shiftAddNet_eval _).1

/-- Three-layer ReLU coupling network realizing `x ↦ (|x 0|, 0)` on `Fin 1 → ℝ`. -/
def posAbsScaleNet : ThreeLayerNet 1 2 2 where
  layer1 := ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else -1, 0⟩
  layer2 := ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, 0⟩
  layer3 := ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0, 0⟩

/-- Three-layer ReLU coupling network realizing `u ↦ (-|u 0|, 0)` on `Fin 1 → ℝ`. -/
def negAbsScaleNet : ThreeLayerNet 1 2 2 where
  layer1 := ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else -1, 0⟩
  layer2 := ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, 0⟩
  layer3 := ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0, 0⟩

/-- First Glow step of `GlowFlow.nonCoerciveExample`: `(x₀, x₁) ↦ (exp |x₁| * x₀, x₁)`. -/
def nonCoerciveStep1 : GlowStep 1 1 where
  h1 := 2
  h2 := 2
  squeeze := 1
  actNorm := ActNormLayer.idLayer 2
  invConv := InvConvLayer.idLayer 1 1
  coupling := ⟨posAbsScaleNet⟩
  splitPerm := 1

/-- Second Glow step of `GlowFlow.nonCoerciveExample`: coordinate swap followed by
`(u₀, u₁) ↦ (exp (-|u₁|) * u₀, u₁)`. -/
def nonCoerciveStep2 : GlowStep 1 1 where
  h1 := 2
  h2 := 2
  squeeze := 1
  actNorm := ActNormLayer.idLayer 2
  invConv :=
    { weight := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
      det_ne_zero := by simp [Matrix.det_fin_two] }
  coupling := ⟨negAbsScaleNet⟩
  splitPerm := 1

/-- Concrete 2-step ReLU `GlowFlow` on `EuclideanSpace ℝ (Fin 2)` using `3`-layer ReLU networks
realizing `x₂ ↦ (|x₂|, 0)` and `u₂ ↦ (-|u₂|, 0)` separated by the coordinate-swap `1 × 1`
convolution `[[0, 1], [1, 0]]`, whose regularizer diverges to `-∞` along `(log t * e^(-t), t)`. -/
def nonCoerciveExample : GlowFlow 1 1 where
  steps := [nonCoerciveStep1, nonCoerciveStep2]

private lemma posAbsScaleNet_eval (u : Fin 1 → ℝ) :
    (posAbsScaleNet.eval NeuralNetwork.relu u).1 0 = |u 0| ∧
      (posAbsScaleNet.eval NeuralNetwork.relu u).2 0 = 0 := by
  have hmax : max (u 0) 0 + max (-u 0) 0 = |u 0| := by
    rcases le_total (u 0) 0 with hu | hu
    · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu), zero_add, abs_of_nonpos hu]
    · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu), add_zero, abs_of_nonneg hu]
  constructor
  · simp [ThreeLayerNet.eval_def, ThreeLayerNet.toANNChain_def, posAbsScaleNet,
      NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmax]
  · simp [ThreeLayerNet.eval_def, ThreeLayerNet.toANNChain_def, posAbsScaleNet,
      NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma negAbsScaleNet_eval (u : Fin 1 → ℝ) :
    (negAbsScaleNet.eval NeuralNetwork.relu u).1 0 = -|u 0| ∧
      (negAbsScaleNet.eval NeuralNetwork.relu u).2 0 = 0 := by
  have hmax : max (u 0) 0 + max (-u 0) 0 = |u 0| := by
    rcases le_total (u 0) 0 with hu | hu
    · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu), zero_add, abs_of_nonpos hu]
    · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu), add_zero, abs_of_nonneg hu]
  constructor
  · simp [ThreeLayerNet.eval_def, ThreeLayerNet.toANNChain_def, negAbsScaleNet,
      NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, hmax]
  · simp [ThreeLayerNet.eval_def, ThreeLayerNet.toANNChain_def, negAbsScaleNet,
      NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma nonCoerciveStep1_eval (x : EuclideanSpace ℝ (Fin 2)) :
    nonCoerciveStep1.toHomeomorph NeuralNetwork.continuous_relu x =
      WithLp.toLp 2 ![Real.exp |x 1| * x 0, x 1] := by
  have hpos := posAbsScaleNet_eval (fun _ : Fin 1 ↦ x 1)
  have hxb := splitSecond_fin2_eq x.ofLp
  have hsq : nonCoerciveStep1.squeeze = 1 := rfl
  have han : nonCoerciveStep1.actNorm = ActNormLayer.idLayer 2 := rfl
  have hic : nonCoerciveStep1.invConv = InvConvLayer.idLayer 1 1 := rfl
  have hsp : nonCoerciveStep1.splitPerm = 1 := rfl
  rw [GlowStep.toHomeomorph_apply, GlowStep.toCoordHomeomorph_apply, hsq, hsp, han, hic,
    permLayerFun_one, permLayerFun_one, ActNormLayer.idLayer_forward, InvConvLayer.idLayer_forward]
  ext i; fin_cases i
  · change ({ net := posAbsScaleNet } : GlowCoupling 1 1 2 2).forward
        NeuralNetwork.relu x.ofLp 0 = Real.exp |x 1| * x 0
    rw [GlowCoupling.forward_def, joinHalves_of_lt _ _ (by decide : (0 : Fin 2).val < 1 * 1),
      splitFirst_apply (halfC := 1) (spatial := 1), hxb]
    change Real.exp ((posAbsScaleNet.eval NeuralNetwork.relu (fun _ : Fin 1 ↦ x 1)).1 0) * x 0 +
      (posAbsScaleNet.eval NeuralNetwork.relu (fun _ : Fin 1 ↦ x 1)).2 0 =
      Real.exp |x 1| * x 0
    rw [hpos.1, hpos.2, add_zero]
  · change ({ net := posAbsScaleNet } : GlowCoupling 1 1 2 2).forward
        NeuralNetwork.relu x.ofLp 1 = x 1
    rw [GlowCoupling.forward_def, joinHalves_of_le _ _ (by decide : 1 * 1 ≤ (1 : Fin 2).val),
      hxb]

private lemma glowChanSpatialEquiv_1_1_symm_zero :
    (glowChanSpatialEquiv 1 1).symm 0 = (0, 0) := by decide

private lemma glowChanSpatialEquiv_1_1_symm_one :
    (glowChanSpatialEquiv 1 1).symm 1 = (1, 0) := by decide

private lemma glowChanSpatialEquiv_1_1_zero :
    glowChanSpatialEquiv 1 1 (0, 0) = 0 := by decide

private lemma glowChanSpatialEquiv_1_1_one :
    glowChanSpatialEquiv 1 1 (1, 0) = 1 := by decide

private lemma nonCoerciveStep2_invConv_eval (y : Fin 2 → ℝ) :
    nonCoerciveStep2.invConv.forward y = ![y 1, y 0] := by
  ext k
  fin_cases k
  · change nonCoerciveStep2.invConv.forward y 0 = y 1
    rw [InvConvLayer.forward_apply (halfC := 1) (spatial := 1) nonCoerciveStep2.invConv y 0]
    dsimp only
    rw [glowChanSpatialEquiv_1_1_symm_zero, Fin.sum_univ_two,
      glowChanSpatialEquiv_1_1_zero, glowChanSpatialEquiv_1_1_one]
    simp [nonCoerciveStep2]
  · change nonCoerciveStep2.invConv.forward y 1 = y 0
    rw [InvConvLayer.forward_apply (halfC := 1) (spatial := 1) nonCoerciveStep2.invConv y 1]
    dsimp only
    rw [glowChanSpatialEquiv_1_1_symm_one, Fin.sum_univ_two,
      glowChanSpatialEquiv_1_1_zero, glowChanSpatialEquiv_1_1_one]
    simp [nonCoerciveStep2]

private lemma nonCoerciveStep2_eval (y : EuclideanSpace ℝ (Fin 2)) :
    nonCoerciveStep2.toHomeomorph NeuralNetwork.continuous_relu y =
      WithLp.toLp 2 ![Real.exp (-|y 0|) * y 1, y 0] := by
  have hneg := negAbsScaleNet_eval (fun _ : Fin 1 ↦ y 0)
  have hsq : nonCoerciveStep2.squeeze = 1 := rfl
  have han : nonCoerciveStep2.actNorm = ActNormLayer.idLayer 2 := rfl
  have hsp : nonCoerciveStep2.splitPerm = 1 := rfl
  rw [GlowStep.toHomeomorph_apply, GlowStep.toCoordHomeomorph_apply, hsq, hsp, han,
    permLayerFun_one, permLayerFun_one, ActNormLayer.idLayer_forward,
    nonCoerciveStep2_invConv_eval]
  have hxb : splitSecond (halfC := 1) (spatial := 1) ![y.ofLp 1, y.ofLp 0] = fun _ ↦ y 0 :=
    splitSecond_fin2_eq ![y.ofLp 1, y.ofLp 0]
  ext i; fin_cases i
  · change ({ net := negAbsScaleNet } : GlowCoupling 1 1 2 2).forward
        NeuralNetwork.relu ![y.ofLp 1, y.ofLp 0] 0 = Real.exp (-|y 0|) * y 1
    rw [GlowCoupling.forward_def, joinHalves_of_lt _ _ (by decide : (0 : Fin 2).val < 1 * 1),
      splitFirst_apply (halfC := 1) (spatial := 1), hxb]
    change Real.exp ((negAbsScaleNet.eval NeuralNetwork.relu (fun _ : Fin 1 ↦ y 0)).1 0) * y 1 +
      (negAbsScaleNet.eval NeuralNetwork.relu (fun _ : Fin 1 ↦ y 0)).2 0 =
      Real.exp (-|y 0|) * y 1
    rw [hneg.1, hneg.2, add_zero]
  · change ({ net := negAbsScaleNet } : GlowCoupling 1 1 2 2).forward
        NeuralNetwork.relu ![y.ofLp 1, y.ofLp 0] 1 = y 0
    rw [GlowCoupling.forward_def, joinHalves_of_le _ _ (by decide : 1 * 1 ≤ (1 : Fin 2).val),
      hxb]

/-- Closed-form forward evaluation of `GlowFlow.nonCoerciveExample` on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem nonCoerciveExample_toHomeomorph (x : EuclideanSpace ℝ (Fin 2)) :
    nonCoerciveExample.toHomeomorph NeuralNetwork.continuous_relu x =
      WithLp.toLp 2
        ![Real.exp (-|Real.exp |x 1| * x 0|) * x 1, Real.exp |x 1| * x 0] := by
  have hfun : nonCoerciveExample.toHomeomorph NeuralNetwork.continuous_relu x =
      nonCoerciveStep2.toHomeomorph NeuralNetwork.continuous_relu
        (nonCoerciveStep1.toHomeomorph NeuralNetwork.continuous_relu x) := by
    simp [nonCoerciveExample, toHomeomorph_def]
  rw [hfun, nonCoerciveStep1_eval, nonCoerciveStep2_eval]
  simp

/-- Closed-form log-determinant of `GlowFlow.nonCoerciveExample` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem nonCoerciveExample_logDet (x : EuclideanSpace ℝ (Fin 2)) :
    nonCoerciveExample.logDet NeuralNetwork.continuous_relu x =
      |x 1| - |Real.exp |x 1| * x 0| := by
  have hstep1 := nonCoerciveStep1_eval x
  have hpos := posAbsScaleNet_eval (fun _ : Fin 1 ↦ x 1)
  have hneg := negAbsScaleNet_eval (fun _ : Fin 1 ↦ Real.exp |x 1| * x 0)
  have hs1 : nonCoerciveStep1.stepLogDet NeuralNetwork.relu x = |x 1| := by
    have hsq : nonCoerciveStep1.squeeze = 1 := rfl
    have han : nonCoerciveStep1.actNorm = ActNormLayer.idLayer 2 := rfl
    have hic : nonCoerciveStep1.invConv = InvConvLayer.idLayer 1 1 := rfl
    have hnet : (nonCoerciveStep1.coupling.net.eval NeuralNetwork.relu
        (fun _ : Fin (1 * 1) ↦ x 1)) =
        posAbsScaleNet.eval NeuralNetwork.relu (fun _ : Fin 1 ↦ x 1) := rfl
    rw [GlowStep.stepLogDet_def, hsq, han, hic, permLayerFun_one,
      ActNormLayer.idLayer_forward, ActNormLayer.idLayer_logDet, InvConvLayer.idLayer_forward,
      InvConvLayer.idLayer_logDet, zero_add, zero_add, GlowCoupling.logDet_def,
      Fin.sum_univ_one, splitSecond_fin2_eq, hnet, hpos.1]
  have hs2 : nonCoerciveStep2.stepLogDet NeuralNetwork.relu
      (nonCoerciveStep1.toHomeomorph NeuralNetwork.continuous_relu x) =
      -|Real.exp |x 1| * x 0| := by
    have hsq : nonCoerciveStep2.squeeze = 1 := rfl
    have han : nonCoerciveStep2.actNorm = ActNormLayer.idLayer 2 := rfl
    have hlog2 : nonCoerciveStep2.invConv.logDet = 0 := by
      simp [nonCoerciveStep2, InvConvLayer.logDet_def, Matrix.det_fin_two]
    have hy0 : (nonCoerciveStep1.toHomeomorph NeuralNetwork.continuous_relu x).ofLp 0 =
        Real.exp |x 1| * x 0 := by
      rw [hstep1]; rfl
    rw [GlowStep.stepLogDet_def, hsq, han, permLayerFun_one,
      ActNormLayer.idLayer_forward, ActNormLayer.idLayer_logDet, hlog2, zero_add, zero_add,
      nonCoerciveStep2_invConv_eval, GlowCoupling.logDet_def, Fin.sum_univ_one,
      splitSecond_fin2_eq]
    simp only [hy0]
    exact hneg.1
  rw [show nonCoerciveExample = ⟨[nonCoerciveStep1, nonCoerciveStep2]⟩ from rfl,
    logDet_cons, logDet_cons, logDet_nil, add_zero, hs1, hs2, sub_eq_add_neg]

end GlowFlow

end GlowArchitectureDefs

end Papers.arxiv_2409_16564
