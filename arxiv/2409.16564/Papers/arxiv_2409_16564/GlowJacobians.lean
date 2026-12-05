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

public import Papers.arxiv_2409_16564.WaveAndFlow
public import Papers.arxiv_2409_16564.GlowRegularity

import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Glow Normalizing Flow Architecture: Analytic Jacobian Determinants

Computes exact Fréchet Jacobian determinants for coordinate permutations, activation
normalization, invertible `1 × 1` convolutions, and triangular Glow affine coupling layers from
Chao Wang and Alexandre H. Thiery's *Normalizing flow regularization for photoacoustic tomography*
(`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`, Section `sec:glow`, `eq:NF-consist-of`,
`eq:step-flow`), proving that the analytic `NormalizingFlow` log-determinant and regularizer of a
smooth `GlowFlow` agree everywhere with `GlowFlow.logDet` and `GlowFlow.regularizer`.

## Main declarations

* `Papers.arxiv_2409_16564.abs_det_fderiv_permLayerFun`,
  `Papers.arxiv_2409_16564.ActNormLayer.det_fderiv_forward`,
  `Papers.arxiv_2409_16564.ActNormLayer.log_abs_det_fderiv_forward`,
  `Papers.arxiv_2409_16564.InvConvLayer.det_fderiv_forward`,
  `Papers.arxiv_2409_16564.InvConvLayer.log_abs_det_fderiv_forward`,
  `Papers.arxiv_2409_16564.GlowCoupling.det_fderiv_forward`,
  `Papers.arxiv_2409_16564.GlowCoupling.log_abs_det_fderiv_forward`.
* `Papers.arxiv_2409_16564.GlowStep.logDet_toNormalizingFlow`,
  `Papers.arxiv_2409_16564.GlowFlow.logDet_toNormalizingFlow`,
  `Papers.arxiv_2409_16564.GlowFlow.regularizer_toNormalizingFlow`.

## Source correspondence

* `sec:glow`, `eq:NF-consist-of`, `eq:step-flow`, `eq:obj-glow`: step log-determinant formulas for
  actnorm, `1 × 1` convolution, and affine coupling layers, and chain-rule regularizer identity.

## Formalization notes

The analytic Fréchet Jacobian determinant identities hold globally whenever the scalar activation
`act` is `C¹`, matching the formal layerwise sum `GlowFlow.logDet`; see
`Papers/arxiv_2409_16564/README.md` (`## Formalization Notes`) for ReLU coercivity analysis.
-/

public section

namespace Papers.arxiv_2409_16564

open Filter Metric PaperLib Set
open scoped ContDiff Real Topology

/-! ### Glow Architecture: Analytic Jacobian Determinant Computations -/

section GlowJacobians

private noncomputable def permLayerLM {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := Analysis.permLayerFun σ
  map_add' x y := funext fun i ↦ by simp [Analysis.permLayerFun_def]
  map_smul' c x := funext fun i ↦ by simp [Analysis.permLayerFun_def]

private lemma permLayerLM_pow {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    ∀ k : ℕ, (permLayerLM σ) ^ k = permLayerLM (σ ^ k)
  | 0 => LinearMap.ext fun _ ↦ funext fun _ ↦ by rfl
  | k + 1 => by
    rw [pow_succ, pow_succ', permLayerLM_pow σ k]
    exact LinearMap.ext fun _ ↦ funext fun _ ↦ by rfl

/-- Absolute Jacobian determinant of any coordinate permutation layer equals `1`. -/
theorem abs_det_fderiv_permLayerFun {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    |(fderiv ℝ (Analysis.permLayerFun σ) x).det| = 1 := by
  let L := LinearMap.toContinuousLinearMap (permLayerLM σ)
  have hfun : (Analysis.permLayerFun σ : (Fin d → ℝ) → Fin d → ℝ) = L := by rfl
  have hfd : fderiv ℝ (Analysis.permLayerFun σ) x = L := by
    rw [hfun]
    exact L.fderiv
  have hpow : (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ^ (orderOf σ) = 1 := by
    change (permLayerLM σ) ^ (orderOf σ) = 1
    rw [permLayerLM_pow, pow_orderOf_eq_one]
    exact LinearMap.ext fun _ ↦ funext fun _ ↦ by rfl
  have hdet_pow : (L.det) ^ (orderOf σ) = 1 := by
    rw [ContinuousLinearMap.det, ← map_pow, hpow, map_one]
  have habs_pow : |L.det| ^ (orderOf σ) = 1 := by
    rw [← abs_pow, hdet_pow, abs_one]
  rw [hfd]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (orderOf_pos σ).ne').mp habs_pow

namespace ActNormLayer

/-- Exact Jacobian determinant `∏ i, L.scale i` of `ActNormLayer.forward`. -/
theorem det_fderiv_forward {d : ℕ} (L : ActNormLayer d) (x : Fin d → ℝ) :
    (fderiv ℝ L.forward x).det = ∏ i : Fin d, L.scale i := by
  let D : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v i ↦ L.scale i * v i
      map_add' := fun u v ↦ funext fun i ↦ mul_add _ _ _
      map_smul' := fun c v ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let Dc := LinearMap.toContinuousLinearMap D
  have hfun : L.forward = fun y ↦ Dc y + L.bias := funext fun y ↦ funext fun i ↦ by
    rw [forward_def]
    rfl
  have hfd : fderiv ℝ L.forward x = Dc := by
    rw [hfun, (Dc.hasFDerivAt.add_const L.bias).fderiv]
  have hmat : LinearMap.toMatrix' D = Matrix.diagonal L.scale := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    change L.scale i * (Pi.single j (1 : ℝ) : Fin d → ℝ) i = if i = j then L.scale i else 0
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hfd, ContinuousLinearMap.det]
  change LinearMap.det D = ∏ i : Fin d, L.scale i
  rw [← LinearMap.det_toMatrix' D, hmat, Matrix.det_diagonal]

/-- Log-absolute Jacobian determinant of `ActNormLayer.forward` agrees with `L.logDet`. -/
theorem log_abs_det_fderiv_forward {d : ℕ} (L : ActNormLayer d) (x : Fin d → ℝ) :
    Real.log |(fderiv ℝ L.forward x).det| = L.logDet := by
  rw [det_fderiv_forward, Finset.abs_prod,
    Real.log_prod (fun i _ ↦ abs_ne_zero.mpr (L.scale_ne_zero i)), logDet_def]

end ActNormLayer

namespace InvConvLayer

/-- Exact Jacobian determinant `(L.weight.det) ^ spatial` of `InvConvLayer.forward`. -/
theorem det_fderiv_forward {halfC spatial : ℕ} (L : InvConvLayer halfC spatial)
    (x : Fin (glowDim halfC spatial) → ℝ) :
    (fderiv ℝ L.forward x).det = L.weight.det ^ spatial := by
  let e := glowChanSpatialEquiv halfC spatial
  let Lm : (Fin (glowDim halfC spatial) → ℝ) →ₗ[ℝ] (Fin (glowDim halfC spatial) → ℝ) :=
    { toFun := L.forward
      map_add' := fun u v ↦ funext fun k ↦ by
        rw [forward_def, forward_def, forward_def]
        dsimp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        ring
      map_smul' := fun c u ↦ funext fun k ↦ by
        rw [forward_def, forward_def]
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        ring }
  let Lc := LinearMap.toContinuousLinearMap Lm
  have hfd : fderiv ℝ L.forward x = Lc := Lc.fderiv
  let T : (Fin (2 * halfC) × Fin spatial → ℝ) →ₗ[ℝ]
      (Fin (2 * halfC) × Fin spatial → ℝ) :=
    { toFun := fun u cp ↦ ∑ c' : Fin (2 * halfC), L.weight cp.1 c' * u (c', cp.2)
      map_add' := fun u v ↦ funext fun cp ↦ by
        dsimp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        ring
      map_smul' := fun c u ↦ funext fun cp ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        ring }
  let Φ : (Fin (glowDim halfC spatial) → ℝ) ≃ₗ[ℝ] (Fin (2 * halfC) × Fin spatial → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ e
  have hconj : (Φ.symm : (Fin (2 * halfC) × Fin spatial → ℝ) →ₗ[ℝ] _) ∘ₗ T ∘ₗ
      (Φ : (Fin (glowDim halfC spatial) → ℝ) →ₗ[ℝ] _) = Lm := by
    refine LinearMap.ext fun u ↦ funext fun k ↦ ?_
    change ∑ c' : Fin (2 * halfC),
        L.weight (e.symm k).1 c' * u (e (c', (e.symm k).2)) = L.forward u k
    rw [forward_def]
  have hmat : LinearMap.toMatrix' T = Matrix.blockDiagonal (fun _ : Fin spatial ↦ L.weight) := by
    ext ⟨c₁, p₁⟩ ⟨c₂, p₂⟩
    rw [LinearMap.toMatrix'_apply, Matrix.blockDiagonal_apply]
    change (∑ c' : Fin (2 * halfC), L.weight c₁ c' *
        (Pi.single (c₂, p₂) (1 : ℝ) : Fin (2 * halfC) × Fin spatial → ℝ) (c', p₁)) =
      if p₁ = p₂ then L.weight c₁ c₂ else 0
    by_cases hp : p₁ = p₂
    · subst hp
      simp only [↓reduceIte]
      refine (Finset.sum_eq_single c₂ ?_ ?_).trans ?_
      · intro c' _ hc'
        have hne : (c', p₁) ≠ (c₂, p₁) := fun h ↦ hc' (congrArg Prod.fst h)
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ c₂) hmem
      · rw [Pi.single_eq_same, mul_one]
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun c' _ ↦ ?_
      have hne : (c', p₁) ≠ (c₂, p₂) := fun h ↦ hp (congrArg Prod.snd h)
      rw [Pi.single_eq_of_ne hne, mul_zero]
  rw [hfd, ContinuousLinearMap.det]
  change LinearMap.det Lm = L.weight.det ^ spatial
  have hdet_conj := LinearMap.det_conj T Φ.symm
  rw [LinearEquiv.symm_symm] at hdet_conj
  rw [← hconj, hdet_conj, ← LinearMap.det_toMatrix' T, hmat,
    Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_fin]

/-- Log-absolute Jacobian determinant of `InvConvLayer.forward` agrees with `L.logDet`. -/
theorem log_abs_det_fderiv_forward {halfC spatial : ℕ} (L : InvConvLayer halfC spatial)
    (x : Fin (glowDim halfC spatial) → ℝ) :
    Real.log |(fderiv ℝ L.forward x).det| = L.logDet := by
  rw [det_fderiv_forward, abs_pow, Real.log_pow, logDet_def]

end InvConvLayer

namespace GlowCoupling

/-- Exact Jacobian determinant `exp (C.logDet act x)` of `GlowCoupling.forward` when
`ContDiff ℝ 1 act`. -/
theorem det_fderiv_forward {halfC spatial h1 h2 : ℕ} (C : GlowCoupling halfC spatial h1 h2)
    {act : ℝ → ℝ} (hact : ContDiff ℝ 1 act) (x : Fin (glowDim halfC spatial) → ℝ) :
    (fderiv ℝ (C.forward act) x).det = Real.exp (C.logDet act x) := by
  let m : ℕ := halfC * spatial
  let A : (Fin (glowDim halfC spatial) → ℝ) →L[ℝ] (Fin (glowDim halfC spatial) → ℝ) :=
    fderiv ℝ (C.forward act) x
  let M : Matrix (Fin (glowDim halfC spatial)) (Fin (glowDim halfC spatial)) ℝ :=
    LinearMap.toMatrix' (A : (Fin (glowDim halfC spatial) → ℝ) →ₗ[ℝ] _)
  have hdiff : DifferentiableAt ℝ (C.forward act) x :=
    (C.contDiff_forward hact).differentiable one_ne_zero x
  have hM_entry : ∀ k ℓ : Fin (glowDim halfC spatial),
      HasDerivAt (fun u : ℝ ↦ C.forward act (x + u • Pi.single ℓ 1) k) (M k ℓ) 0 := by
    intro k ℓ
    have hline : HasDerivAt (fun u : ℝ ↦ x + u • Pi.single ℓ (1 : ℝ))
        (Pi.single ℓ (1 : ℝ)) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single ℓ (1 : ℝ))).const_add x
    have hcomp : HasDerivAt (fun u : ℝ ↦ C.forward act (x + u • Pi.single ℓ 1))
        (A (Pi.single ℓ 1)) 0 := by
      have hdf : HasFDerivAt (C.forward act) A (x + (0 : ℝ) • Pi.single ℓ (1 : ℝ)) := by
        simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
      simpa only [Function.comp_def] using hdf.comp_hasDerivAt 0 hline
    have hproj : HasDerivAt (fun u : ℝ ↦ C.forward act (x + u • Pi.single ℓ 1) k)
        ((A (Pi.single ℓ 1)) k) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hcomp
    simpa only [M, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe] using hproj
  have hM_le : ∀ k ℓ : Fin (glowDim halfC spatial), ℓ ≤ k →
      M k ℓ = if hk : k.val < m then
          Real.exp ((C.net.eval act (splitSecond x)).1 ⟨k.val, hk⟩) *
            (Pi.single ℓ (1 : ℝ) : Fin (glowDim halfC spatial) → ℝ) k
        else
          (Pi.single ℓ (1 : ℝ) : Fin (glowDim halfC spatial) → ℝ) k := by
    intro k ℓ hℓk
    by_cases hk : k.val < m
    · have hℓm : ℓ.val < m := Nat.lt_of_le_of_lt hℓk hk
      have hxb : ∀ u : ℝ, splitSecond (halfC := halfC) (spatial := spatial)
          (x + u • Pi.single ℓ 1) = splitSecond x := fun u ↦ by
        ext j
        rw [splitSecond_apply, splitSecond_apply, Pi.add_apply, Pi.smul_apply]
        have hne : Fin.natAdd m j ≠ ℓ := by
          intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_natAdd] at hv
          omega
        rw [Pi.single_eq_of_ne hne, smul_zero, add_zero]
      let eℓ : ℝ := (Pi.single ℓ (1 : ℝ) : Fin (glowDim halfC spatial) → ℝ) k
      have hfun : (fun u : ℝ ↦ C.forward act (x + u • Pi.single ℓ 1) k) =
          fun u : ℝ ↦
            Real.exp ((C.net.eval act (splitSecond x)).1 ⟨k.val, hk⟩) * (x k + u * eℓ) +
              (C.net.eval act (splitSecond x)).2 ⟨k.val, hk⟩ := funext fun u ↦ by
        rw [forward_def, joinHalves_of_lt _ _ hk, hxb u, splitFirst_apply]
        rfl
      have haff : HasDerivAt (fun u : ℝ ↦
          Real.exp ((C.net.eval act (splitSecond x)).1 ⟨k.val, hk⟩) * (x k + u * eℓ) +
            (C.net.eval act (splitSecond x)).2 ⟨k.val, hk⟩)
          (Real.exp ((C.net.eval act (splitSecond x)).1 ⟨k.val, hk⟩) * eℓ) 0 := by
        have hid : HasDerivAt (fun u : ℝ ↦ x k + u * eℓ) eℓ 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const eℓ).const_add (x k)
        exact (hid.const_mul _).add_const _
      simp only [hk, ↓reduceDIte]
      exact (hM_entry k ℓ).unique (hfun ▸ haff)
    · have hle : m ≤ k.val := Nat.le_of_not_lt hk
      let eℓ : ℝ := (Pi.single ℓ (1 : ℝ) : Fin (glowDim halfC spatial) → ℝ) k
      have hfun : (fun u : ℝ ↦ C.forward act (x + u • Pi.single ℓ 1) k) =
          fun u : ℝ ↦ x k + u * eℓ := funext fun u ↦ by
        rw [forward_def, joinHalves_of_le _ _ hle, splitSecond_apply]
        have hidx : Fin.natAdd m ⟨k.val - m, Nat.sub_lt_left_of_lt_add hle k.isLt⟩ = k := by
          ext
          simp only [Fin.val_natAdd]
          exact Nat.add_sub_of_le hle
        rw [hidx]
        rfl
      have haff : HasDerivAt (fun u : ℝ ↦ x k + u * eℓ) eℓ 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const eℓ).const_add (x k)
      simp only [hk, ↓reduceDIte]
      exact (hM_entry k ℓ).unique (hfun ▸ haff)
  have htri : M.IsUpperTriangular := by
    intro k ℓ hℓk
    have hne : k ≠ ℓ := ne_of_gt hℓk
    rw [hM_le k ℓ hℓk.le, Pi.single_eq_of_ne hne]
    split_ifs <;> simp
  rw [ContinuousLinearMap.det]
  change LinearMap.det (A : (Fin (glowDim halfC spatial) → ℝ) →ₗ[ℝ] _) = Real.exp (C.logDet act x)
  rw [← LinearMap.det_toMatrix' (A : (Fin (glowDim halfC spatial) → ℝ) →ₗ[ℝ] _)]
  change M.det = Real.exp (C.logDet act x)
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ k : Fin (glowDim halfC spatial),
      M k k = if hk : k.val < m then
        Real.exp ((C.net.eval act (splitSecond x)).1 ⟨k.val, hk⟩) else 1 := fun k ↦ by
    rw [hM_le k k le_rfl, Pi.single_eq_same]
    split_ifs <;> simp
  simp_rw [hdiag]
  change (∏ k : Fin (m + m),
      if hk : k.val < m then Real.exp ((C.net.eval act (splitSecond x)).1 ⟨k.val, hk⟩) else 1) =
    Real.exp (C.logDet act x)
  rw [Fin.prod_univ_add]
  have hleft : (∏ i : Fin m, if hk : (Fin.castAdd m i).val < m then
      Real.exp ((C.net.eval act (splitSecond x)).1 ⟨(Fin.castAdd m i).val, hk⟩) else 1) =
      ∏ i : Fin m, Real.exp ((C.net.eval act (splitSecond x)).1 i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]
    rfl
  have hright : (∏ j : Fin m, if hk : (Fin.natAdd m j).val < m then
      Real.exp ((C.net.eval act (splitSecond x)).1 ⟨(Fin.natAdd m j).val, hk⟩) else 1) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hnot : ¬ (Fin.natAdd m j).val < m := by
      simp only [Fin.val_natAdd]
      omega
    simp only [hnot, ↓reduceDIte]
  rw [hleft, hright, mul_one, ← Real.exp_sum, logDet_def]

/-- Log-absolute Jacobian determinant of `GlowCoupling.forward` agrees with `C.logDet`. -/
theorem log_abs_det_fderiv_forward {halfC spatial h1 h2 : ℕ}
    (C : GlowCoupling halfC spatial h1 h2) {act : ℝ → ℝ} (hact : ContDiff ℝ 1 act)
    (x : Fin (glowDim halfC spatial) → ℝ) :
    Real.log |(fderiv ℝ (C.forward act) x).det| = C.logDet act x := by
  rw [det_fderiv_forward C hact x, abs_of_pos (Real.exp_pos _), Real.log_exp]

end GlowCoupling

private lemma abs_det_fderiv_comp {d : ℕ} {f g : (Fin d → ℝ) → (Fin d → ℝ)}
    {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    |(fderiv ℝ (f ∘ g) x).det| = |(fderiv ℝ f (g x)).det| * |(fderiv ℝ g x).det| := by
  rw [fderiv_comp x hf hg, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, abs_mul]

private lemma det_fderiv_conj_toLp {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (f z.ofLp)) x).det =
      (fderiv ℝ f x.ofLp).det := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (f z.ofLp)) =
      (⇑e.symm) ∘ f ∘ (⇑e) := rfl
  have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (f z.ofLp)) x =
      (e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).comp
        ((fderiv ℝ f (e x)).comp (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) := by
    rw [hfun, e.symm.comp_fderiv, e.comp_right_fderiv]
  rw [hfd, ContinuousLinearMap.det]
  change LinearMap.det
      ((e.symm.toLinearEquiv : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∘ₗ
        (fderiv ℝ f x.ofLp : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ
        (e.symm.toLinearEquiv.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ))) =
    LinearMap.det (fderiv ℝ f x.ofLp : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
  exact LinearMap.det_conj _ e.symm.toLinearEquiv

namespace GlowStep

/-- The normalizing-flow `logDet` of a smooth `GlowStep` agrees with `S.stepLogDet`. -/
theorem logDet_toNormalizingFlow {halfC spatial : ℕ} (S : GlowStep halfC spatial)
    {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (S.toNormalizingFlow hact1).logDet x = S.stepLogDet act x := by
  have h5 : ContDiff ℝ 1 (Analysis.permLayerFun S.splitPerm) := contDiff_permLayerFun S.splitPerm
  have h4 : ContDiff ℝ 1 (S.coupling.forward act) := S.coupling.contDiff_forward hact1
  have h3 : ContDiff ℝ 1 S.invConv.forward := S.invConv.contDiff_forward
  have h2 : ContDiff ℝ 1 S.actNorm.forward := S.actNorm.contDiff_forward
  have h1 : ContDiff ℝ 1 (Analysis.permLayerFun S.squeeze) := contDiff_permLayerFun S.squeeze
  have hd5 : Differentiable ℝ (Analysis.permLayerFun S.splitPerm) := h5.differentiable one_ne_zero
  have hd4 : Differentiable ℝ (S.coupling.forward act) := h4.differentiable one_ne_zero
  have hd3 : Differentiable ℝ S.invConv.forward := h3.differentiable one_ne_zero
  have hd2 : Differentiable ℝ S.actNorm.forward := h2.differentiable one_ne_zero
  have hd1 : Differentiable ℝ (Analysis.permLayerFun S.squeeze) := h1.differentiable one_ne_zero
  have hcoord : (⇑(S.toCoordHomeomorph hact1.continuous) :
      (Fin (glowDim halfC spatial) → ℝ) → _) =
      (Analysis.permLayerFun S.splitPerm) ∘ (S.coupling.forward act) ∘
        S.invConv.forward ∘ S.actNorm.forward ∘ (Analysis.permLayerFun S.squeeze) :=
    funext (toCoordHomeomorph_apply S hact1.continuous)
  have heuclid : (⇑(S.toNormalizingFlow hact1).normMap :
      EuclideanSpace ℝ (Fin (glowDim halfC spatial)) → _) =
      fun z ↦ WithLp.toLp 2 (S.toCoordHomeomorph hact1.continuous z.ofLp) :=
    funext fun z ↦ by rw [toNormalizingFlow_apply, toHomeomorph_apply]
  have hdet_eq : |(fderiv ℝ (S.toNormalizingFlow hact1).normMap x).det| =
      |(fderiv ℝ (S.toCoordHomeomorph hact1.continuous) x.ofLp).det| := by
    rw [heuclid, det_fderiv_conj_toLp]
  let xq := Analysis.permLayerFun S.squeeze x.ofLp
  let x1 := S.actNorm.forward xq
  let x2 := S.invConv.forward x1
  have hdet_coord : |(fderiv ℝ (S.toCoordHomeomorph hact1.continuous) x.ofLp).det| =
      |(fderiv ℝ S.actNorm.forward xq).det| *
        |(fderiv ℝ S.invConv.forward x1).det| *
        |(fderiv ℝ (S.coupling.forward act) x2).det| := by
    rw [hcoord, abs_det_fderiv_comp (hd5 _) ((hd4.comp (hd3.comp (hd2.comp hd1))) x.ofLp),
      abs_det_fderiv_comp (hd4 _) ((hd3.comp (hd2.comp hd1)) x.ofLp),
      abs_det_fderiv_comp (hd3 _) ((hd2.comp hd1) x.ofLp),
      abs_det_fderiv_comp (hd2 _) (hd1 x.ofLp),
      abs_det_fderiv_permLayerFun S.splitPerm _,
      abs_det_fderiv_permLayerFun S.squeeze _, one_mul, mul_one]
    change |(fderiv ℝ (S.coupling.forward act) x2).det| *
        (|(fderiv ℝ S.invConv.forward x1).det| * |(fderiv ℝ S.actNorm.forward xq).det|) =
      |(fderiv ℝ S.actNorm.forward xq).det| * |(fderiv ℝ S.invConv.forward x1).det| *
        |(fderiv ℝ (S.coupling.forward act) x2).det|
    ring
  have hpos2 : |(fderiv ℝ S.actNorm.forward xq).det| ≠ 0 := by
    rw [S.actNorm.det_fderiv_forward xq, abs_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ S.actNorm.scale_ne_zero i
  have hpos3 : |(fderiv ℝ S.invConv.forward x1).det| ≠ 0 := by
    rw [S.invConv.det_fderiv_forward x1, abs_ne_zero]
    exact pow_ne_zero _ S.invConv.det_ne_zero
  have hpos4 : |(fderiv ℝ (S.coupling.forward act) x2).det| ≠ 0 := by
    rw [S.coupling.det_fderiv_forward hact1 x2, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_pos _).ne'
  rw [NormalizingFlow.logDet_def, hdet_eq, hdet_coord,
    Real.log_mul (mul_ne_zero hpos2 hpos3) hpos4, Real.log_mul hpos2 hpos3,
    S.actNorm.log_abs_det_fderiv_forward xq, S.invConv.log_abs_det_fderiv_forward x1,
    S.coupling.log_abs_det_fderiv_forward hact1 x2, stepLogDet_def]

end GlowStep

namespace GlowFlow

private theorem composeLogDetSum_map_toNormalizingFlow {halfC spatial : ℕ}
    (ss : List (GlowStep halfC spatial)) {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    composeLogDetSum (ss.map fun s ↦ s.toNormalizingFlow hact1) x =
      (⟨ss⟩ : GlowFlow halfC spatial).logDet hact1.continuous x := by
  induction ss generalizing x with
  | nil => simp [logDet_nil]
  | cons s ss ih =>
    rw [List.map_cons, composeLogDetSum_cons, logDet_cons, s.logDet_toNormalizingFlow hact1 x,
      s.toNormalizingFlow_apply hact1 x, ih]

/-- Analytic `NormalizingFlow.logDet` of `G.toNormalizingFlow hact1` agrees with the Glow layer
formula `G.logDet hact1.continuous x`. -/
theorem logDet_toNormalizingFlow {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (G.toNormalizingFlow hact1).logDet x = G.logDet hact1.continuous x := by
  rw [G.toNormalizingFlow_eq_composeList hact1, NormalizingFlow.logDet_composeList]
  rcases G with ⟨ss⟩
  exact composeLogDetSum_map_toNormalizingFlow ss hact1 x

/-- Regularizer of `G.toNormalizingFlow hact1` agrees with `G.regularizer hact1.continuous`
everywhere. -/
theorem regularizer_toNormalizingFlow {halfC spatial : ℕ} (G : GlowFlow halfC spatial)
    {act : ℝ → ℝ} (hact1 : ContDiff ℝ 1 act)
    (x : EuclideanSpace ℝ (Fin (glowDim halfC spatial))) :
    (G.toNormalizingFlow hact1).regularizer x = G.regularizer hact1.continuous x := by
  rw [NormalizingFlow.regularizer_def, regularizer_def, toNormalizingFlow_apply,
    G.logDet_toNormalizingFlow hact1 x]

end GlowFlow

end GlowJacobians

end Papers.arxiv_2409_16564
