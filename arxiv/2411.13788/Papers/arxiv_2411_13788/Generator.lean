module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Qian, Beibei Zhang, "Gradient bounds
   and Liouville property for a class of hypoelliptic diffusion via coupling", arXiv:2411.13788,
   https://arxiv.org/abs/2411.13788, DOI: https://doi.org/10.1515/forum-2023-0413. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13788.Semigroup
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.MarkovProcess.CarreDuChamp

/-!
# Hypoelliptic Kolmogorov Generator and Carré du Champ

This module defines the hypoelliptic Kolmogorov differential operator
$\mathcal{L} = \frac{1}{2} \mathrm{div}(A D) + \langle x, B D \rangle$ (`\eqref{op1}`,
line 73) via `ProbabilityTheory.multivariateDiffusionGenerator` and its carré du champ
$\Gamma(f)(x) = \frac{1}{2} \|\nabla^{(1)} f(x)\|_{A_0}^2$ (line 143) for Bin Qian and
Beibei Zhang, *Gradient bounds and Liouville property for a class of hypoelliptic diffusion via
coupling* (`arXiv:2411.13788`, `main.tex`).

## Main declarations

- `kolmogorovOp`, `kolmogorovOp_eq_fderiv`: hypoelliptic differential operator `\eqref{op1}` and
  its Fréchet-derivative / gradient expansion on $C^2$ observables.
- `kolmogorovOp_nonpos_of_isLocalMax`: degenerate-elliptic interior local maximum principle
  $(\mathcal{L} f)(x_0) \le 0$ for positive-semidefinite $A_0$.
- `kolmogorovGamma`, `bilinearCarreDuChamp_kolmogorovOp`,
  `bilinearCarreDuChamp_kolmogorovOp_self`: carré du champ $\Gamma$ and exact identification with
  `ProbabilityTheory.bilinearCarreDuChamp (kolmogorovOp A₀ B)` on $C^2$ observables.
- `kolmogorovOp_comp`: second-order diffusion chain rule
  $\mathcal{L}(\Phi \circ f) = (\Phi' \circ f) \mathcal{L} f + (\Phi'' \circ f) \Gamma(f)$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset Topology Matrix
open scoped NNReal ENNReal ContDiff BigOperators InnerProductSpace

namespace Papers.arxiv_2411_13788

section GeneratorAndCarreDuChamp

variable {r : ℕ} {m : Fin (r + 1) → ℕ}
  (A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
  (B : ∀ k : Fin r, Matrix (Fin (m k.castSucc)) (Fin (m k.succ)) ℝ)

private lemma inner_toEuclideanLin_transpose_right_gen {ι₁ ι₂ : Type*} [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ)
    (x : EuclideanSpace ℝ ι₂) (y : EuclideanSpace ℝ ι₁) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply]
  change dotProduct y.ofLp (M.mulVec x.ofLp) = dotProduct (Mᵀ.mulVec y.ofLp) x.ofLp
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Hypoelliptic Kolmogorov differential operator
$(\mathcal{L} f)(x) = \frac{1}{2} \mathrm{div}(A D f)(x) + \langle x, B D f(x) \rangle$
(`\eqref{op1}`, line 73), defined via `ProbabilityTheory.multivariateDiffusionGenerator`. -/
noncomputable def kolmogorovOp (f : KolmogorovSpace m → ℝ) (x : KolmogorovSpace m) : ℝ :=
  multivariateDiffusionGenerator
    (fun u ↦ (kolmogorovDriftMatrix B)ᵀ.mulVec u)
    (fun _ ↦ kolmogorovDiffMatrix A₀)
    (fun u ↦ f (WithLp.toLp 2 u)) x.ofLp

lemma kolmogorovOp_def (f : KolmogorovSpace m → ℝ) :
    kolmogorovOp A₀ B f = fun x ↦
      multivariateDiffusionGenerator
        (fun u ↦ (kolmogorovDriftMatrix B)ᵀ.mulVec u)
        (fun _ ↦ kolmogorovDiffMatrix A₀)
        (fun u ↦ f (WithLp.toLp 2 u)) x.ofLp := by rfl

@[grind =] lemma kolmogorovOp_apply (f : KolmogorovSpace m → ℝ) (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B f x =
      multivariateDiffusionGenerator
        (fun u ↦ (kolmogorovDriftMatrix B)ᵀ.mulVec u)
        (fun _ ↦ kolmogorovDiffMatrix A₀)
        (fun u ↦ f (WithLp.toLp 2 u)) x.ofLp := by rfl

@[simp] lemma kolmogorovOp_const (c : ℝ) (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B (fun _ ↦ c) x = 0 := by
  rw [kolmogorovOp_apply]
  exact congrFun (multivariateDiffusionGenerator_const _ _ c) x.ofLp

lemma kolmogorovOp_const_mul (c : ℝ) (f : KolmogorovSpace m → ℝ) (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B (fun y ↦ c * f y) x = c * kolmogorovOp A₀ B f x :=
  multivariateDiffusionGenerator_const_mul _ _ c (fun u ↦ f (WithLp.toLp 2 u)) x.ofLp

lemma kolmogorovOp_neg (f : KolmogorovSpace m → ℝ) (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B (fun y ↦ -f y) x = -kolmogorovOp A₀ B f x :=
  multivariateDiffusionGenerator_neg _ _ (fun u ↦ f (WithLp.toLp 2 u)) x.ofLp

private lemma contDiff_comp_toLp_gen {n : WithTop ℕ∞} {f : KolmogorovSpace m → ℝ}
    (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun u : KolmogorovIndex m → ℝ ↦ f (WithLp.toLp 2 u)) :=
  hf.comp (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).symm.toContinuousLinearEquiv.contDiff

lemma kolmogorovOp_add {f g : KolmogorovSpace m → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B (fun y ↦ f y + g y) x =
      kolmogorovOp A₀ B f x + kolmogorovOp A₀ B g x :=
  multivariateDiffusionGenerator_add _ _ (contDiff_comp_toLp_gen hf)
    (contDiff_comp_toLp_gen hg) x.ofLp

lemma kolmogorovOp_sub {f g : KolmogorovSpace m → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B (fun y ↦ f y - g y) x =
      kolmogorovOp A₀ B f x - kolmogorovOp A₀ B g x :=
  multivariateDiffusionGenerator_sub _ _ (contDiff_comp_toLp_gen hf)
    (contDiff_comp_toLp_gen hg) x.ofLp

/-- Coordinate partial derivative of $f \circ \mathrm{toLp}_2$ equals the Fréchet derivative along
the standard basis vector `EuclideanSpace.single i 1`. -/
lemma coordPartial_comp_toLp_eq_fderiv (i : KolmogorovIndex m) {f : KolmogorovSpace m → ℝ}
    {x : KolmogorovSpace m} (hf : DifferentiableAt ℝ f x) :
    coordPartial i (fun u ↦ f (WithLp.toLp 2 u)) x.ofLp =
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
  let e := (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).symm.toContinuousLinearEquiv
  let L : (KolmogorovIndex m → ℝ) →L[ℝ] KolmogorovSpace m := e.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun u ↦ f (WithLp.toLp 2 u)) ((fderiv ℝ f x).comp L) x.ofLp := by
    have hL : HasFDerivAt (fun u : KolmogorovIndex m → ℝ ↦ WithLp.toLp 2 u) L x.ofLp :=
      L.hasFDerivAt
    exact hf.hasFDerivAt.comp x.ofLp hL
  rw [coordPartial_apply, (hcomp.hasLineDerivAt (Pi.single i (1 : ℝ))).lineDeriv]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1

lemma coordPartial_comp_toLp_eq_gradient (i : KolmogorovIndex m) {f : KolmogorovSpace m → ℝ}
    {x : KolmogorovSpace m} (hf : DifferentiableAt ℝ f x) :
    coordPartial i (fun u ↦ f (WithLp.toLp 2 u)) x.ofLp = (gradient f x).ofLp i := by
  rw [coordPartial_comp_toLp_eq_fderiv i hf, ← inner_gradient_left,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]

/-- Second coordinate partial derivative of $f \circ \mathrm{toLp}_2$ equals the bilinear second
Fréchet derivative on standard basis vectors. -/
lemma coordPartial_coordPartial_comp_toLp_eq_fderiv (i j : KolmogorovIndex m)
    {f : KolmogorovSpace m → ℝ} (hf : ContDiff ℝ 2 f) (x : KolmogorovSpace m) :
    coordPartial i (coordPartial j (fun u ↦ f (WithLp.toLp 2 u))) x.ofLp =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have h1 : coordPartial j (fun u ↦ f (WithLp.toLp 2 u)) =
      fun u ↦ fderiv ℝ f (WithLp.toLp 2 u) (EuclideanSpace.single j (1 : ℝ)) :=
    funext fun u ↦ coordPartial_comp_toLp_eq_fderiv j (hdf (WithLp.toLp 2 u))
  rw [h1]
  let ej : KolmogorovSpace m := EuclideanSpace.single j (1 : ℝ)
  let ev : (KolmogorovSpace m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ej
  let e := (WithLp.linearEquiv 2 ℝ (KolmogorovIndex m → ℝ)).symm.toContinuousLinearEquiv
  let L : (KolmogorovIndex m → ℝ) →L[ℝ] KolmogorovSpace m := e.toContinuousLinearMap
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x
  have hcomp : HasFDerivAt (fun u ↦ ev (fderiv ℝ f (WithLp.toLp 2 u)))
      ((ev.comp (fderiv ℝ (fderiv ℝ f) x)).comp L) x.ofLp := by
    have hL : HasFDerivAt (fun u : KolmogorovIndex m → ℝ ↦ WithLp.toLp 2 u) L x.ofLp :=
      L.hasFDerivAt
    exact (ev.hasFDerivAt.comp x hdf2.hasFDerivAt).comp x.ofLp hL
  rw [coordPartial_apply]
  change lineDeriv ℝ (fun u ↦ ev (fderiv ℝ f (WithLp.toLp 2 u))) x.ofLp (Pi.single i (1 : ℝ)) = _
  rw [(hcomp.hasLineDerivAt (Pi.single i (1 : ℝ))).lineDeriv]
  simp only [ContinuousLinearMap.comp_apply, ev, ContinuousLinearMap.apply_apply, ej]
  congr 2

/-- Explicit Fréchet-derivative expansion of the Kolmogorov operator `\eqref{op1}` on $C^2$
observables:
$(\mathcal{L} f)(x) = \langle x, B \nabla f(x) \rangle +
\frac{1}{2} \sum_{i, j} (A_0)_{ij} D^2 f(x)(e_{(0, i)}, e_{(0, j)})$. -/
theorem kolmogorovOp_eq_fderiv {f : KolmogorovSpace m → ℝ} (hf : ContDiff ℝ 2 f)
    (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B f x =
      ⟪x, (kolmogorovDriftMatrix B).toEuclideanLin (gradient f x)⟫_ℝ +
        (1 / 2 : ℝ) * ∑ i : Fin (m 0), ∑ j : Fin (m 0),
          A₀ i j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single ⟨0, i⟩ (1 : ℝ))
            (EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)) := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  rw [kolmogorovOp_apply, multivariateDiffusionGenerator_apply]
  congr 1
  · have hdrift : ∑ i : KolmogorovIndex m,
        (kolmogorovDriftMatrix B)ᵀ.mulVec x.ofLp i *
          coordPartial i (fun u ↦ f (WithLp.toLp 2 u)) x.ofLp =
        ⟪(kolmogorovDriftMatrix B)ᵀ.toEuclideanLin x, gradient f x⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coordPartial_comp_toLp_eq_gradient i (hdf x)]
      simp [Matrix.toLpLin_apply, mul_comm]
    rw [hdrift, inner_toEuclideanLin_transpose_right_gen, Matrix.transpose_transpose]
  · congr 1
    rw [Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (r + 1))]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (r + 1))]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coordPartial_coordPartial_comp_toLp_eq_fderiv _ _ hf x]
        simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [kolmogorovDiffMatrix_def, hk]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · intro k _ hk
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      simp [kolmogorovDiffMatrix_def, hk]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Degenerate-elliptic interior local maximum principle: if $A_0$ is positive semidefinite and
$f \in C^2$ has a local maximum at $x_0$, then $(\mathcal{L} f)(x_0) \le 0$. -/
theorem kolmogorovOp_nonpos_of_isLocalMax {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.PosSemidef) {f : KolmogorovSpace m → ℝ} (hf : ContDiff ℝ 2 f)
    {x₀ : KolmogorovSpace m} (hmax : IsLocalMax f x₀) :
    kolmogorovOp A₀ B f x₀ ≤ 0 := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hfderiv0 : fderiv ℝ f x₀ = 0 := hmax.fderiv_eq_zero
  have hgrad0 : gradient f x₀ = 0 := by
    rw [gradient, hfderiv0, map_zero]
  rw [kolmogorovOp_eq_fderiv A₀ B hf x₀, hgrad0, map_zero, inner_zero_right, zero_add]
  have hhess_nonpos (v : KolmogorovSpace m) : fderiv ℝ (fderiv ℝ f) x₀ v v ≤ 0 := by
    let g : ℝ → ℝ := fun t ↦ f (x₀ + t • v)
    have hline : ContDiff ℝ 2 (fun t : ℝ ↦ x₀ + t • v) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hg_cd : ContDiff ℝ 2 g := hf.comp hline
    have hg_max : IsLocalMax g 0 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t • v) 0 := hline.continuous.continuousAt
      have hmax0 : ∀ᶠ y in 𝓝 x₀, f y ≤ f x₀ := hmax
      have hmax' : ∀ᶠ y in 𝓝 (x₀ + (0 : ℝ) • v), f y ≤ f x₀ := by
        simpa [zero_smul, add_zero] using hmax0
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), f (x₀ + t • v) ≤ f x₀ := hcont.eventually hmax'
      change ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0
      simpa [g] using hmem
    have hg_d1 (t : ℝ) : deriv g t = fderiv ℝ f (x₀ + t • v) v := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
        simpa using (hasDerivAt_id t |>.smul_const v).const_add x₀
      exact ((hdf (x₀ + t • v)).hasFDerivAt.comp_hasDerivAt t h1).deriv
    have hg_d2 : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ f) x₀ v v := by
      have h1 : deriv g =
          ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f) ∘ (fun t : ℝ ↦ x₀ + t • v) :=
        funext hg_d1
      have hline0 : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ) |>.smul_const v).const_add x₀
      have hdf2 : DifferentiableAt ℝ (fderiv ℝ f) (x₀ + (0 : ℝ) • v) :=
        ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) _
      have h2 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _
        hdf2.hasFDerivAt).comp_hasDerivAt 0 hline0
      rw [h1, h2.deriv]
      simp
    have hle_zero : deriv (deriv g) 0 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hd10 : deriv g 0 = 0 := hg_max.deriv_eq_zero
      have hderiv_at : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
        hg_cd.differentiable_deriv_two 0 |>.hasDerivAt
      have hslope := hderiv_at.tendsto_slope_zero_right
      have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (deriv g t - deriv g 0) := by
        simpa [smul_eq_mul, zero_add] using hslope.eventually (Ioi_mem_nhds hpos)
      have hpos_d : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv g t := by
        filter_upwards [hpos_ev, self_mem_nhdsWithin] with t ht ht0
        rw [hd10, sub_zero] at ht
        have hpos_inv : 0 < t⁻¹ := inv_pos.mpr ht0
        nlinarith
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_d
      obtain ⟨δ, hδ_pos, hδ⟩ := hpos_d
      have hmax_ev : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0 := hg_max
      rw [Metric.eventually_nhds_iff] at hmax_ev
      obtain ⟨δ', hδ'_pos, hδ'⟩ := hmax_ev
      set ε : ℝ := min δ δ' / 2
      have hε_pos : 0 < ε := by positivity
      have hε_lt_δ : ε < δ := by dsimp only [ε]; linarith [min_le_left δ δ']
      have hε_lt_δ' : ε < δ' := by dsimp only [ε]; linarith [min_le_right δ δ']
      have hgt : g 0 < g ε := by
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hε_pos
          (hg_cd.continuous.continuousOn)
          (fun t _ ↦ (hg_cd.differentiable two_ne_zero t).differentiableWithinAt)
        have hc_pos : 0 < deriv g c := hδ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
          exact hc_mem.2.trans hε_lt_δ) hc_mem.1
        rw [hc_eq, div_pos_iff_of_pos_right (by linarith : 0 < ε - 0)] at hc_pos
        linarith
      have hle : g ε ≤ g 0 := hδ' (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact hε_lt_δ')
      linarith
    rwa [← hg_d2]
  have hspec := hA₀.1.spectral_theorem
  set U : Matrix (Fin (m 0)) (Fin (m 0)) ℝ := hA₀.1.eigenvectorUnitary.1
  have hA₀_eq : ∀ i j : Fin (m 0),
      A₀ i j = ∑ k : Fin (m 0), hA₀.1.eigenvalues k * U i k * U j k := fun i j ↦ by
    have h := congrFun (congrFun hspec i) j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, star_trivial, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [U]; ring
  let H : Fin (m 0) → Fin (m 0) → ℝ := fun i j ↦
    fderiv ℝ (fderiv ℝ f) x₀ (EuclideanSpace.single ⟨0, i⟩ (1 : ℝ))
      (EuclideanSpace.single ⟨0, j⟩ (1 : ℝ))
  have hsum_eq : ∑ i : Fin (m 0), ∑ j : Fin (m 0), A₀ i j * H i j =
      ∑ k : Fin (m 0), hA₀.1.eigenvalues k *
        fderiv ℝ (fderiv ℝ f) x₀
          (∑ i : Fin (m 0), U i k • EuclideanSpace.single ⟨0, i⟩ (1 : ℝ))
          (∑ j : Fin (m 0), U j k • EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)) := by
    calc ∑ i : Fin (m 0), ∑ j : Fin (m 0), A₀ i j * H i j
        = ∑ i : Fin (m 0), ∑ j : Fin (m 0),
            ∑ k : Fin (m 0), hA₀.1.eigenvalues k * (U i k * (U j k * H i j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hA₀_eq i j, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin (m 0), ∑ i : Fin (m 0), ∑ j : Fin (m 0),
            hA₀.1.eigenvalues k * (U i k * (U j k * H i j)) := by
          trans (∑ i : Fin (m 0), ∑ k : Fin (m 0), ∑ j : Fin (m 0),
            hA₀.1.eigenvalues k * (U i k * (U j k * H i j)))
          · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ k : Fin (m 0), hA₀.1.eigenvalues k *
            fderiv ℝ (fderiv ℝ f) x₀
              (∑ i : Fin (m 0), U i k • EuclideanSpace.single ⟨0, i⟩ (1 : ℝ))
              (∑ j : Fin (m 0), U j k • EuclideanSpace.single ⟨0, j⟩ (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, H]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change (1 / 2 : ℝ) * ∑ i : Fin (m 0), ∑ j : Fin (m 0), A₀ i j * H i j ≤ 0
  rw [hsum_eq]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Finset.sum_nonpos fun k _ ↦ ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (hA₀.eigenvalues_nonneg k) (hhess_nonpos _)

/-- Carré du champ $\Gamma(f)(x) = \frac{1}{2} \|\nabla^{(1)} f(x)\|_{A_0}^2$ (line 143 and
line 236/340). -/
noncomputable def kolmogorovGamma (f : KolmogorovSpace m → ℝ) (x : KolmogorovSpace m) : ℝ :=
  (1 / 2 : ℝ) * kolmogorovNormA0Sq A₀ (kolmogorovBlockGrad 0 f x)

lemma kolmogorovGamma_def (f : KolmogorovSpace m → ℝ) :
    kolmogorovGamma A₀ f = fun x ↦
      (1 / 2 : ℝ) * kolmogorovNormA0Sq A₀ (kolmogorovBlockGrad 0 f x) := by rfl

@[grind =] lemma kolmogorovGamma_apply (f : KolmogorovSpace m → ℝ) (x : KolmogorovSpace m) :
    kolmogorovGamma A₀ f x =
      (1 / 2 : ℝ) * kolmogorovNormA0Sq A₀ (kolmogorovBlockGrad 0 f x) := by rfl

lemma kolmogorovGamma_nonneg {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ} (hA₀ : A₀.PosSemidef)
    (f : KolmogorovSpace m → ℝ) (x : KolmogorovSpace m) :
    0 ≤ kolmogorovGamma A₀ f x :=
  mul_nonneg (by norm_num) (kolmogorovNormA0Sq_nonneg hA₀ _)

/-- Exact bilinear carré du champ of `kolmogorovOp` on $C^2$ observables for symmetric $A_0$:
$\Gamma_{\mathcal{L}}(f, g)(x) =
\frac{1}{2} \langle A_0 \nabla^{(1)} f(x), \nabla^{(1)} g(x) \rangle$. -/
theorem bilinearCarreDuChamp_kolmogorovOp {A₀ : Matrix (Fin (m 0)) (Fin (m 0)) ℝ}
    (hA₀ : A₀.IsSymm) {f g : KolmogorovSpace m → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : KolmogorovSpace m) :
    bilinearCarreDuChamp (kolmogorovOp A₀ B) f g x =
      (1 / 2 : ℝ) * ⟪A₀.toEuclideanLin (kolmogorovBlockGrad 0 f x),
        kolmogorovBlockGrad 0 g x⟫_ℝ := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdg : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hdiff_symm : (kolmogorovDiffMatrix (m := m) A₀).IsSymm := by
    ext p q
    rcases p with ⟨k₁, i₁⟩; rcases q with ⟨k₂, i₂⟩
    simp only [Matrix.transpose_apply, kolmogorovDiffMatrix_def]
    by_cases h1 : k₁ = 0 <;> by_cases h2 : k₂ = 0
    · subst h1; subst h2; simpa using hA₀.apply i₁ i₂
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hbd := bilinearCarreDuChamp_multivariateDiffusionGenerator_of_isSymm
    (fun u ↦ (kolmogorovDriftMatrix B)ᵀ.mulVec u)
    (A := fun _ ↦ kolmogorovDiffMatrix A₀) (x := x.ofLp) (contDiff_comp_toLp_gen hf)
    (contDiff_comp_toLp_gen hg) hdiff_symm
  change bilinearCarreDuChamp (multivariateDiffusionGenerator
    (fun u ↦ (kolmogorovDriftMatrix B)ᵀ.mulVec u) (fun _ ↦ kolmogorovDiffMatrix A₀))
    (fun u ↦ f (WithLp.toLp 2 u)) (fun u ↦ g (WithLp.toLp 2 u)) x.ofLp = _
  rw [hbd]
  congr 1
  rw [Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (r + 1))]
  · have hq (i : Fin (m 0)) :
        ∑ q : KolmogorovIndex m,
          kolmogorovDiffMatrix A₀ ⟨0, i⟩ q *
            coordPartial ⟨0, i⟩ (fun u ↦ f (WithLp.toLp 2 u)) x.ofLp *
            coordPartial q (fun u ↦ g (WithLp.toLp 2 u)) x.ofLp =
        ∑ j : Fin (m 0),
          A₀ i j * (gradient f x).ofLp ⟨0, i⟩ * (gradient g x).ofLp ⟨0, j⟩ := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (r + 1))]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coordPartial_comp_toLp_eq_gradient _ (hdf x),
          coordPartial_comp_toLp_eq_gradient _ (hdg x)]
        simp
      · intro k _ hk; refine Finset.sum_eq_zero fun j _ ↦ by simp [kolmogorovDiffMatrix_def, hk]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    simp_rw [hq]
    rw [Finset.sum_comm, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      kolmogorovBlockGrad_apply, kolmogorovBlock_ofLp_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA₀.apply j i]; ring
  · intro k _ hk
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp [kolmogorovDiffMatrix_def, hk]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Exact diagonal identification of `ProbabilityTheory.bilinearCarreDuChamp (kolmogorovOp A₀ B)`
with `kolmogorovGamma A₀` on $C^2$ observables (line 143 / line 236 / line 340). -/
theorem bilinearCarreDuChamp_kolmogorovOp_self {f : KolmogorovSpace m → ℝ}
    (hf : ContDiff ℝ 2 f) (x : KolmogorovSpace m) :
    bilinearCarreDuChamp (kolmogorovOp A₀ B) f f x = kolmogorovGamma A₀ f x := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hbd := bilinearCarreDuChamp_multivariateDiffusionGenerator_self
    (fun u ↦ (kolmogorovDriftMatrix B)ᵀ.mulVec u)
    (fun _ ↦ kolmogorovDiffMatrix A₀) (contDiff_comp_toLp_gen hf) x.ofLp
  change bilinearCarreDuChamp (multivariateDiffusionGenerator
    (fun u ↦ (kolmogorovDriftMatrix B)ᵀ.mulVec u) (fun _ ↦ kolmogorovDiffMatrix A₀))
    (fun u ↦ f (WithLp.toLp 2 u)) (fun u ↦ f (WithLp.toLp 2 u)) x.ofLp = _
  rw [hbd, kolmogorovGamma_apply, kolmogorovNormA0Sq_apply]
  congr 1
  rw [Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (r + 1))]
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp_rw [coordPartial_comp_toLp_eq_gradient _ (hdf x)]
      simp only [kolmogorovDiffMatrix_def, Matrix.of_apply, ↓reduceDIte, Fin.cast_refl, id_eq,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
        kolmogorovBlockGrad_apply, kolmogorovBlock_ofLp_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · intro k _ hk; refine Finset.sum_eq_zero fun j _ ↦ by simp [kolmogorovDiffMatrix_def, hk]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · intro k _ hk
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp [kolmogorovDiffMatrix_def, hk]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Second-order diffusion chain rule for `kolmogorovOp`:
$\mathcal{L}(\Phi \circ f)(x) = \Phi'(f(x)) \mathcal{L} f(x) + \Phi''(f(x)) \Gamma(f)(x)$. -/
theorem kolmogorovOp_comp {f : KolmogorovSpace m → ℝ} {Φ : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hΦ : ContDiff ℝ 2 Φ) (x : KolmogorovSpace m) :
    kolmogorovOp A₀ B (Φ ∘ f) x =
      deriv Φ (f x) * kolmogorovOp A₀ B f x +
        deriv (deriv Φ) (f x) * kolmogorovGamma A₀ f x := by
  have hchain := isDiffusionOperatorOn_multivariateDiffusionGenerator
    (fun u ↦ (kolmogorovDriftMatrix B)ᵀ.mulVec u)
    (fun _ ↦ kolmogorovDiffMatrix A₀) (contDiff_comp_toLp_gen hf) hΦ x.ofLp
  rw [← bilinearCarreDuChamp_kolmogorovOp_self A₀ B hf x]
  exact hchain

end GeneratorAndCarreDuChamp

end Papers.arxiv_2411_13788
