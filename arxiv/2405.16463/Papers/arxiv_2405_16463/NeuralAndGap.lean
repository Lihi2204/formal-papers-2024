module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Haim Permuter, "InfoMat: A Tool
   for the Analysis and Visualization Sequential Information Transfer", arXiv:2405.16463 (v1),
   https://arxiv.org/abs/2405.16463. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16463.Defs
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.MonteCarlo.Ergodicity
public import TauCeti.Probability.Distributions.Gaussian.Affine

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Conditional Mutual Information Invariance, Nonlinear InfoMat, and Gaussian MI Gap

Formalization of Section 4 (`Proposition 5`), the structural and
nonlinear invariance results of Sections 5.1--5.2, and Appendix E (`Analysis of the Gap Between MI
and Gaussian MI`) of Dor Tsur and Haim Permuter, *"InfoMat: A Tool for the Analysis and
Visualization Sequential Information Transfer"*, `arXiv:2405.16463v1`.

## Main declarations

* `Papers.arxiv_2405_16463.condMutualInfoRV_pair_cond_eq`: redundancy identity
  $I_P((X, Z); (Y, Z) \mid Z) = I_P(X; Y \mid Z)$.
* `Papers.arxiv_2405_16463.condMutualInfoRV_comp_fiberwiseEquiv`,
  `Papers.arxiv_2405_16463.condMutualInfoRV_comp_fiberwiseHomeomorph`,
  `condMutualInfoRV_comp_homeomorph`: Proposition 5, invariance of conditional mutual
  information under fiberwise
  measurable equivalences and conditional homeomorphisms.
* `Papers.arxiv_2405_16463.infoMat_comp_coordEquiv`,
  `Papers.arxiv_2405_16463.infoMatReal_comp_coordEquiv`,
  `Papers.arxiv_2405_16463.cubicHomeomorph`,
  `Papers.arxiv_2405_16463.posLogHomeomorph`,
  `Papers.arxiv_2405_16463.infoMat_comp_cubic`,
  `Papers.arxiv_2405_16463.infoMatReal_comp_cubic`,
  `Papers.arxiv_2405_16463.infoMat_comp_logPos_cubic`,
  `Papers.arxiv_2405_16463.infoMat_offDiag_eq_zero_of_iIndepFun`,
  `Papers.arxiv_2405_16463.infoMat_eq_diagonal_of_iIndepFun`: Sections 5.1--5.2 diagonal
  structure under cross-time independence and invariance of `infoMat` under coordinatewise
  measurable equivalences and nonlinear homeomorphisms ($x \mapsto \log x$ on $(0, \infty)$ and
  $y \mapsto y^3$ on $\mathbb{R}$).
* `Papers.arxiv_2405_16463.jointVec`, `Papers.arxiv_2405_16463.gaussianJointLaw`,
  `Papers.arxiv_2405_16463.ennreal_mutualInfo_add_klDiv_prod_eq`,
  `Papers.arxiv_2405_16463.mutualInfo_sub_gaussian_eq_klDiv_sub`,
  `Papers.arxiv_2405_16463.mutualInfo_sub_gaussian_eq_klDiv_sub_of_marginal_integrals`:
  Appendix E Goldfeld--Greenewald--Nuradha--Reeves (2022) identity expressing the gap between
  mutual information and moment-matched Gaussian mutual information as a difference of relative
  entropies.
* `Papers.arxiv_2405_16463.condMutualInfo_gaussian_gap_integral_decomposition`,
  `Papers.arxiv_2405_16463.condMutualInfo_sub_kernel_eq_condKL_sub`,
  `Papers.arxiv_2405_16463.condMutualInfo_gaussian_gap_three_term_decomposition`,
  `Papers.arxiv_2405_16463.condMutualInfo_gaussian_gap_tv_bound`,
  `Papers.arxiv_2405_16463.condMutualInfo_gaussian_gap_half_tv_bound`,
  `Papers.arxiv_2405_16463.condMutualInfo_gaussian_gap_density_tv_bound`,
  `Papers.arxiv_2405_16463.condMutualInfo_gaussian_gap_density_half_tv_bound`,
  `Papers.arxiv_2405_16463.abs_toReal_condMutualInfoRV_sub_le_tvDist`,
  `Papers.arxiv_2405_16463.abs_toReal_condMutualInfoRV_sub_le_half_tvDist`,
  `Papers.arxiv_2405_16463.abs_toReal_condMutualInfoRV_sub_le_condKL_add_half_tvDist`,
  `Papers.arxiv_2405_16463.counterexample_klDiv_sub_ne_klDiv_add`: Appendix E conditional KL
  decomposition, sharp half-TV bounds ($d_{\mathrm{TV}} = \frac{1}{2}\mathrm{tvDist}$), three-term
  conditional gap bound, and counterexample to the intermediate KL subtraction step.

## Source correspondence

* Proposition 5 (`ISIT.tex:406-411` in `arXiv:2405.16463v1`):
  `condMutualInfoRV_pair_cond_eq`, `condMutualInfoRV_comp_fiberwiseEquiv`,
  `condMutualInfoRV_comp_fiberwiseHomeomorph`, `condMutualInfoRV_comp_homeomorph`.
* Section 5.1 (`ISIT.tex:460-481` in `arXiv:2405.16463v1`):
  `infoMat_offDiag_eq_zero_of_iIndepFun`, `infoMat_eq_diagonal_of_iIndepFun`.
* Section 5.2 (`ISIT.tex:485-490` in `arXiv:2405.16463v1`):
  `infoMat_comp_coordEquiv`, `infoMatReal_comp_coordEquiv`, `cubicHomeomorph`,
  `posLogHomeomorph`, `infoMat_comp_cubic`, `infoMatReal_comp_cubic`,
  `infoMat_comp_logPos_cubic`.
* Appendix E (`ISIT.tex:757-809` in `arXiv:2405.16463v1`):
  `jointVec`, `gaussianJointLaw`, `ennreal_mutualInfo_add_klDiv_prod_eq`,
  `mutualInfo_sub_gaussian_eq_klDiv_sub`,
  `mutualInfo_sub_gaussian_eq_klDiv_sub_of_marginal_integrals`,
  `condMutualInfo_gaussian_gap_integral_decomposition`,
  `condMutualInfo_sub_kernel_eq_condKL_sub`,
  `condMutualInfo_gaussian_gap_three_term_decomposition`,
  `condMutualInfo_gaussian_gap_tv_bound`, `condMutualInfo_gaussian_gap_half_tv_bound`,
  `condMutualInfo_gaussian_gap_density_tv_bound`,
  `condMutualInfo_gaussian_gap_density_half_tv_bound`,
  `abs_toReal_condMutualInfoRV_sub_le_tvDist`,
  `abs_toReal_condMutualInfoRV_sub_le_half_tvDist`,
  `abs_toReal_condMutualInfoRV_sub_le_condKL_add_half_tvDist`,
  `counterexample_klDiv_sub_ne_klDiv_add`.

## Formalization Notes

Minor typographical slips in `ISIT.tex:463` ($Y_{i-k}$ for $Y_{t-k}$), `ISIT.tex:466` ($N^Y_t$
repeated for $N^X_t$), `ISIT.tex:785` ($P_{Z_G|Z_G}$ for $P_{X_G|Z_G}$), and
`ISIT.tex:790, 797, 802` ($Z_g$ for $Z_G$) are corrected silently in the formalized statements.
In Appendix E (`ISIT.tex:770-806`), the source derivation also conflates the fiberwise
moment-matched Gaussian law with the global joint Gaussian conditional law and relies on an invalid
KL-difference identity (`ISIT.tex:795-796`, refuted in `counterexample_klDiv_sub_ne_klDiv_add`);
see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_16463

/-! ### 1. Conditional Mutual Information Invariance (Section 4, Proposition 5) -/

section ConditionalInvariance

variable {Ω α β γ α' β' γ' : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [StandardBorelSpace γ]
  [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
  [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
  [MeasurableSpace γ'] [StandardBorelSpace γ']

/-- Adjoining the conditioning variable `Z` to both arguments leaves conditional mutual
information unchanged: $I_P((X, Z); (Y, Z) \mid Z) = I_P(X; Y \mid Z)$. -/
theorem condMutualInfoRV_pair_cond_eq [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV (fun ω ↦ (X ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) Z P =
      condMutualInfoRV X Y Z P := by
  refine le_antisymm ?_ ?_
  · calc condMutualInfoRV (fun ω ↦ (X ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) Z P
        ≤ condMutualInfoRV X (fun ω ↦ (Y ω, Z ω)) Z P :=
          condMutualInfoRV_comp_left_le hX (hY.prodMk hZ) hZ (f := fun p ↦ p) measurable_id
      _ ≤ condMutualInfoRV X Y Z P :=
          condMutualInfoRV_comp_right_le hX hY hZ (g := fun q ↦ q) measurable_id
  · calc condMutualInfoRV X Y Z P
        ≤ condMutualInfoRV (fun ω ↦ (X ω, Z ω)) Y Z P :=
          condMutualInfoRV_comp_left_le (hX.prodMk hZ) hY hZ
            (f := fun p : (α × γ) × γ ↦ p.1.1) measurable_fst.fst
      _ ≤ condMutualInfoRV (fun ω ↦ (X ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) Z P :=
          condMutualInfoRV_comp_right_le (hX.prodMk hZ) (hY.prodMk hZ) hZ
            (g := fun q : (β × γ) × γ ↦ q.1.1) measurable_fst.fst

/-- **Proposition 5 (Section 4, Conditional mutual information invariance)**:
if $f : \alpha \times \gamma \to \alpha'$ and $g : \beta \times \gamma \to \beta'$ are realized as
the first coordinates of fiber-preserving measurable equivalences $e_1 : \alpha \times \gamma
\simeq^m \alpha' \times \gamma$ and $e_2 : \beta \times \gamma \simeq^m \beta' \times \gamma$,
then $I_P(f(X, Z); g(Y, Z) \mid Z) = I_P(X; Y \mid Z)$. -/
theorem condMutualInfoRV_comp_fiberwiseEquiv [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {f : α × γ → α'} {g : β × γ → β'}
    (e₁ : α × γ ≃ᵐ α' × γ) (he₁_fst : ∀ p, f p = (e₁ p).1) (he₁_snd : ∀ p, (e₁ p).2 = p.2)
    (e₂ : β × γ ≃ᵐ β' × γ) (he₂_fst : ∀ q, g q = (e₂ q).1) (he₂_snd : ∀ q, (e₂ q).2 = q.2) :
    condMutualInfoRV (fun ω ↦ f (X ω, Z ω)) (fun ω ↦ g (Y ω, Z ω)) Z P =
      condMutualInfoRV X Y Z P := by
  have hf_meas : Measurable f := by
    have : f = Prod.fst ∘ e₁ := funext he₁_fst
    rw [this]
    exact measurable_fst.comp e₁.measurable
  have hg_meas : Measurable g := by
    have : g = Prod.fst ∘ e₂ := funext he₂_fst
    rw [this]
    exact measurable_fst.comp e₂.measurable
  have he₁_eq : (fun ω ↦ (f (X ω, Z ω), Z ω)) = e₁ ∘ (fun ω ↦ (X ω, Z ω)) := by
    funext ω
    ext
    · exact he₁_fst (X ω, Z ω)
    · exact (he₁_snd (X ω, Z ω)).symm
  have he₂_eq : (fun ω ↦ (g (Y ω, Z ω), Z ω)) = e₂ ∘ (fun ω ↦ (Y ω, Z ω)) := by
    funext ω
    ext
    · exact he₂_fst (Y ω, Z ω)
    · exact (he₂_snd (Y ω, Z ω)).symm
  calc condMutualInfoRV (fun ω ↦ f (X ω, Z ω)) (fun ω ↦ g (Y ω, Z ω)) Z P
      = condMutualInfoRV (fun ω ↦ (f (X ω, Z ω), Z ω))
          (fun ω ↦ (g (Y ω, Z ω), Z ω)) Z P :=
        (condMutualInfoRV_pair_cond_eq
          (hf_meas.comp_aemeasurable (hX.prodMk hZ))
          (hg_meas.comp_aemeasurable (hY.prodMk hZ)) hZ).symm
    _ = condMutualInfoRV (e₁ ∘ fun ω ↦ (X ω, Z ω)) (e₂ ∘ fun ω ↦ (Y ω, Z ω)) Z P := by
        rw [he₁_eq, he₂_eq]
    _ = condMutualInfoRV (fun ω ↦ (X ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) Z P :=
        condMutualInfoRV_comp_equiv e₁ e₂ (hX.prodMk hZ) (hY.prodMk hZ) hZ
    _ = condMutualInfoRV X Y Z P :=
        condMutualInfoRV_pair_cond_eq hX hY hZ

/-- **Proposition 5 (Conditional homeomorphism specialization)**: conditional mutual information
is invariant under fiber-preserving conditional homeomorphisms (in particular, conditional
diffeomorphisms) $h_1 : \alpha \times \gamma \simeq_t \alpha' \times \gamma$ and
$h_2 : \beta \times \gamma \simeq_t \beta' \times \gamma$. -/
theorem condMutualInfoRV_comp_fiberwiseHomeomorph [Nonempty γ]
    [TopologicalSpace α] [BorelSpace α]
    [TopologicalSpace β] [BorelSpace β]
    [TopologicalSpace γ] [BorelSpace γ] [SecondCountableTopology γ]
    [TopologicalSpace α'] [BorelSpace α']
    [TopologicalSpace β'] [BorelSpace β']
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {f : α × γ → α'} {g : β × γ → β'}
    (h₁ : α × γ ≃ₜ α' × γ) (hh₁_fst : ∀ p, f p = (h₁ p).1) (hh₁_snd : ∀ p, (h₁ p).2 = p.2)
    (h₂ : β × γ ≃ₜ β' × γ) (hh₂_fst : ∀ q, g q = (h₂ q).1) (hh₂_snd : ∀ q, (h₂ q).2 = q.2) :
    condMutualInfoRV (fun ω ↦ f (X ω, Z ω)) (fun ω ↦ g (Y ω, Z ω)) Z P =
      condMutualInfoRV X Y Z P :=
  condMutualInfoRV_comp_fiberwiseEquiv hX hY hZ
    h₁.toMeasurableEquiv hh₁_fst hh₁_snd
    h₂.toMeasurableEquiv hh₂_fst hh₂_snd

omit [StandardBorelSpace γ] [StandardBorelSpace γ'] in
/-- Conditional mutual information is invariant under simultaneous homeomorphisms on the input,
output, and conditioning spaces. -/
theorem condMutualInfoRV_comp_homeomorph
    [TopologicalSpace α] [BorelSpace α] [TopologicalSpace β] [BorelSpace β]
    [TopologicalSpace γ] [BorelSpace γ]
    [TopologicalSpace α'] [BorelSpace α'] [TopologicalSpace β'] [BorelSpace β']
    [TopologicalSpace γ'] [BorelSpace γ']
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (h₁ : α ≃ₜ α') (h₂ : β ≃ₜ β') (h₃ : γ ≃ₜ γ') :
    condMutualInfoRV (h₁ ∘ X) (h₂ ∘ Y) (h₃ ∘ Z) P = condMutualInfoRV X Y Z P := by
  change condMutualInfoRV (h₁.toMeasurableEquiv ∘ X) (h₂.toMeasurableEquiv ∘ Y)
      (h₃.toMeasurableEquiv ∘ Z) P = condMutualInfoRV X Y Z P
  rw [condMutualInfoRV_comp_equiv h₁.toMeasurableEquiv h₂.toMeasurableEquiv hX hY
        (h₃.toMeasurableEquiv.measurable.comp_aemeasurable hZ),
      condMutualInfoRV_comp_cond_equiv h₃.toMeasurableEquiv hX hY hZ]

end ConditionalInvariance

/-! ### 2. InfoMat Coordinate Equivalence Invariance and Section 5 Examples -/

section InfoMatInvarianceAndStructure

variable {Ω α β α' β' : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
  [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
  {m : ℕ}

/-- **Invariance of `infoMat` under coordinatewise measurable equivalences** (Section 4 &
Section 5.2): transforming each sample $X_i \mapsto e_X(X_i)$ and $Y_j \mapsto e_Y(Y_j)$ via
measurable equivalences $e_X : \alpha \simeq^m \alpha'$ and $e_Y : \beta \simeq^m \beta'$ leaves
every entry of `infoMat` unchanged. -/
theorem infoMat_comp_coordEquiv (eX : α ≃ᵐ α') (eY : β ≃ᵐ β')
    {X : Fin m → Ω → α} {Y : Fin m → Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    infoMat (fun i ω ↦ eX (X i ω)) (fun j ω ↦ eY (Y j ω)) P = infoMat X Y P := by
  ext i j
  simp only [infoMat_apply]
  let eZ : (Fin (min i.1 m) → α) × (Fin (min j.1 m) → β) ≃ᵐ
      (Fin (min i.1 m) → α') × (Fin (min j.1 m) → β') :=
    (MeasurableEquiv.piCongrRight fun _ ↦ eX).prodCongr
      (MeasurableEquiv.piCongrRight fun _ ↦ eY)
  have hcond :
      (fun ω ↦ (seqPrefix (fun k ω' ↦ eX (X k ω')) i.1 ω,
        seqPrefix (fun k ω' ↦ eY (Y k ω')) j.1 ω)) =
      eZ ∘ (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) := by
    funext ω
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
    · exact (seqPrefix_apply (fun k ω' ↦ eX (X k ω')) i.1 ω r).trans
        (congrArg eX (seqPrefix_apply X i.1 ω r).symm)
    · exact (seqPrefix_apply (fun k ω' ↦ eY (Y k ω')) j.1 ω r).trans
        (congrArg eY (seqPrefix_apply Y j.1 ω r).symm)
  rw [hcond]
  change condMutualInfoRV (eX ∘ X i) (eY ∘ Y j)
      (eZ ∘ fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) P =
    condMutualInfoRV (X i) (Y j) (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) P
  rw [condMutualInfoRV_comp_equiv eX eY (hX i) (hY j)
        (eZ.measurable.comp_aemeasurable
          ((aemeasurable_seqPrefix hX i.1).prodMk (aemeasurable_seqPrefix hY j.1))),
      condMutualInfoRV_comp_cond_equiv eZ (hX i) (hY j)
        ((aemeasurable_seqPrefix hX i.1).prodMk (aemeasurable_seqPrefix hY j.1))]

/-- **Invariance of `infoMatReal` under coordinatewise measurable equivalences**. -/
theorem infoMatReal_comp_coordEquiv (eX : α ≃ᵐ α') (eY : β ≃ᵐ β')
    {X : Fin m → Ω → α} {Y : Fin m → Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    infoMatReal (fun i ω ↦ eX (X i ω)) (fun j ω ↦ eY (Y j ω)) P = infoMatReal X Y P := by
  ext i j
  simp only [infoMatReal_apply]
  rw [infoMat_comp_coordEquiv eX eY hX hY]

private lemma surjective_cube_real : Function.Surjective (fun y : ℝ ↦ y ^ 3) := by
  intro y
  have hab : -(|y| + 1) ≤ |y| + 1 := by linarith [abs_nonneg y]
  have ha : (- (|y| + 1)) ^ 3 ≤ y := by
    nlinarith [abs_nonneg y, neg_abs_le y, sq_nonneg (|y| + 1)]
  have hb : y ≤ (|y| + 1) ^ 3 := by
    nlinarith [abs_nonneg y, le_abs_self y, sq_nonneg (|y| + 1)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab (continuous_pow 3).continuousOn ⟨ha, hb⟩
  exact ⟨x, hx⟩

/-- The cubic map $y \mapsto y^3$ as a homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$
(Section 5.2, `ISIT.tex:487`). -/
noncomputable def cubicHomeomorph : ℝ ≃ₜ ℝ :=
  ((Odd.strictMono_pow (by decide : Odd 3)).orderIsoOfSurjective
    (fun y : ℝ ↦ y ^ 3) surjective_cube_real).toHomeomorph

/-- Pointwise evaluation of `cubicHomeomorph`. -/
@[simp]
theorem cubicHomeomorph_apply (y : ℝ) : cubicHomeomorph y = y ^ 3 := by
  rfl

/-- The natural logarithm $x \mapsto \log x$ as a homeomorphism $(0, \infty) \simeq_t \mathbb{R}$
(Section 5.2, `ISIT.tex:487`). -/
noncomputable def posLogHomeomorph : Set.Ioi (0 : ℝ) ≃ₜ ℝ where
  toFun x := Real.log (x : ℝ)
  invFun y := ⟨Real.exp y, Real.exp_pos y⟩
  left_inv x := Subtype.ext (Real.exp_log x.2)
  right_inv y := Real.log_exp y
  continuous_toFun := (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx).domRestrict
  continuous_invFun := Real.continuous_exp.subtype_mk _

/-- Pointwise evaluation of `posLogHomeomorph`. -/
@[simp]
theorem posLogHomeomorph_apply (x : Set.Ioi (0 : ℝ)) : posLogHomeomorph x = Real.log (x : ℝ) := by
  rfl

/-- **Section 5.2 nonlinear cubic invariance**: applying $Y_j \mapsto Y_j^3$ coordinatewise
leaves `infoMat` invariant. -/
theorem infoMat_comp_cubic {X : Fin m → Ω → α} {Y : Fin m → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    infoMat X (fun j ω ↦ (Y j ω) ^ 3) P = infoMat X Y P :=
  infoMat_comp_coordEquiv (MeasurableEquiv.refl α) cubicHomeomorph.toMeasurableEquiv hX hY

/-- **Section 5.2 nonlinear cubic invariance** for `infoMatReal`. -/
theorem infoMatReal_comp_cubic {X : Fin m → Ω → α} {Y : Fin m → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    infoMatReal X (fun j ω ↦ (Y j ω) ^ 3) P = infoMatReal X Y P :=
  infoMatReal_comp_coordEquiv (MeasurableEquiv.refl α) cubicHomeomorph.toMeasurableEquiv hX hY

/-- **Section 5.2 joint logarithmic and cubic invariance** (`ISIT.tex:487-489`): for positive-valued
$X_i : \Omega \to (0, \infty)$ and real-valued $Y_j : \Omega \to \mathbb{R}$, applying
$X_i \mapsto \log(X_i)$ and $Y_j \mapsto Y_j^3$ leaves `infoMat` invariant. -/
theorem infoMat_comp_logPos_cubic
    {X : Fin m → Ω → Set.Ioi (0 : ℝ)} {Y : Fin m → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    let _ : StandardBorelSpace (Set.Ioi (0 : ℝ)) := measurableSet_Ioi.standardBorel
    infoMat (fun i ω ↦ Real.log (X i ω : ℝ)) (fun j ω ↦ (Y j ω) ^ 3) P = infoMat X Y P := by
  intro _
  exact infoMat_comp_coordEquiv
    posLogHomeomorph.toMeasurableEquiv cubicHomeomorph.toMeasurableEquiv hX hY

/-- **Section 5.1 off-diagonal vanishing for independent time steps** (`ISIT.tex:471-472`):
when the pairs $(X_k, Y_k)$ are mutually independent across time indices $k \in \mathrm{Fin}\,m$,
every off-diagonal entry ($i \neq j$) of `infoMat X Y P` vanishes. -/
theorem infoMat_offDiag_eq_zero_of_iIndepFun {X : Fin m → Ω → α} {Y : Fin m → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P) {i j : Fin m} (hij : i ≠ j) :
    infoMat X Y P i j = 0 := by
  simp only [infoMat_apply]
  have hpair : ∀ k, Measurable (fun ω ↦ (X k ω, Y k ω)) := fun k ↦ (hX k).prodMk (hY k)
  let S : Finset (Fin m) :=
    (Finset.univ.filter fun k : Fin m ↦ k.1 < i.1) ∪
      (Finset.univ.filter fun k : Fin m ↦ k.1 < j.1)
  let φ : (Π k : (insert j S : Finset (Fin m)), α × β) →
      β × ((Fin (min i.1 m) → α) × (Fin (min j.1 m) → β)) :=
    fun w ↦
      ((w ⟨j, Finset.mem_insert_self j S⟩).2,
        (fun r ↦ (w ⟨⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right i.1 m)⟩,
            Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le r.2 (Nat.min_le_left i.1 m)⟩))⟩).1,
         fun r ↦ (w ⟨⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right j.1 m)⟩,
            Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le r.2 (Nat.min_le_left j.1 m)⟩))⟩).2))
  let ψ : (Π k : (insert i S : Finset (Fin m)), α × β) →
      α × ((Fin (min i.1 m) → α) × (Fin (min j.1 m) → β)) :=
    fun w ↦
      ((w ⟨i, Finset.mem_insert_self i S⟩).1,
        (fun r ↦ (w ⟨⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right i.1 m)⟩,
            Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le r.2 (Nat.min_le_left i.1 m)⟩))⟩).1,
         fun r ↦ (w ⟨⟨r.1, lt_of_lt_of_le r.2 (Nat.min_le_right j.1 m)⟩,
            Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le r.2 (Nat.min_le_left j.1 m)⟩))⟩).2))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with _ | _
  · have hj_not_mem : j ∉ insert i S := by
      simp only [S, Finset.mem_insert, hij.symm, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, false_or]
      omega
    have hind_j :=
      (hind.indepFun_finset (insert i S) {j}
        (Finset.disjoint_singleton_right.mpr hj_not_mem) hpair).symm
    have hψ_eq :
        (fun ω ↦ (X i ω, (seqPrefix X i.1 ω, seqPrefix Y j.1 ω))) =
          ψ ∘ fun ω (k : (insert i S : Finset (Fin m))) ↦ (X k.1 ω, Y k.1 ω) := by
      funext ω
      dsimp only [ψ, Function.comp_apply]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext r; simp [seqPrefix_apply])
    have hind_comp : Y j ⟂ᵢ[P] fun ω ↦ (X i ω, (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) := by
      rw [hψ_eq]
      exact hind_j.comp
        (by fun_prop : Measurable fun (w : ({j} : Finset (Fin m)) → α × β) ↦
          (w ⟨j, Finset.mem_singleton_self j⟩).2)
        (by fun_prop : Measurable ψ)
    exact (condMutualInfoRV_comm (hX i).aemeasurable (hY j).aemeasurable
      ((measurable_seqPrefix hX i.1).prodMk (measurable_seqPrefix hY j.1)).aemeasurable).trans
      (condMutualInfoRV_eq_zero_of_indepFun (hY j).aemeasurable (hX i).aemeasurable
        ((measurable_seqPrefix hX i.1).prodMk (measurable_seqPrefix hY j.1)).aemeasurable
        hind_comp)
  · have hi_not_mem : i ∉ insert j S := by
      simp only [S, Finset.mem_insert, hij, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, false_or]
      omega
    have hind_i :=
      (hind.indepFun_finset (insert j S) {i}
        (Finset.disjoint_singleton_right.mpr hi_not_mem) hpair).symm
    have hφ_eq :
        (fun ω ↦ (Y j ω, (seqPrefix X i.1 ω, seqPrefix Y j.1 ω))) =
          φ ∘ fun ω (k : (insert j S : Finset (Fin m))) ↦ (X k.1 ω, Y k.1 ω) := by
      funext ω
      dsimp only [φ, Function.comp_apply]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (ext r; simp [seqPrefix_apply])
    have hind_comp : X i ⟂ᵢ[P] fun ω ↦ (Y j ω, (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) := by
      rw [hφ_eq]
      exact hind_i.comp
        (by fun_prop : Measurable fun (w : ({i} : Finset (Fin m)) → α × β) ↦
          (w ⟨i, Finset.mem_singleton_self i⟩).1)
        (by fun_prop : Measurable φ)
    exact condMutualInfoRV_eq_zero_of_indepFun (hX i).aemeasurable (hY j).aemeasurable
      ((measurable_seqPrefix hX i.1).prodMk (measurable_seqPrefix hY j.1)).aemeasurable
      hind_comp

/-- **Section 5.1 diagonal InfoMat theorem** (`ISIT.tex:471-472`): when $(X_k, Y_k)$ are mutually
independent across time steps, `infoMat X Y P` is a diagonal matrix. -/
theorem infoMat_eq_diagonal_of_iIndepFun {X : Fin m → Ω → α} {Y : Fin m → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hind : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P) :
    infoMat X Y P = Matrix.diagonal fun i ↦ infoMat X Y P i i := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact infoMat_offDiag_eq_zero_of_iIndepFun hX hY hind hij

end InfoMatInvarianceAndStructure

/-! ### 3. Appendix E: Gap Between Mutual Information and Gaussian Mutual Information -/

section AppendixEGaussianGap

section JointGaussianIdentity

variable {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

/-- Concatenation of two Euclidean mean vectors `mX : EuclideanSpace ℝ ιX` and
`mY : EuclideanSpace ℝ ιY` into `EuclideanSpace ℝ (ιX ⊕ ιY)`. -/
noncomputable def jointVec (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY) :
    EuclideanSpace ℝ (ιX ⊕ ιY) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm (mX, mY)

omit [DecidableEq ιX] [DecidableEq ιY] in
/-- Definitional unfolding of `jointVec`. -/
theorem jointVec_def (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY) :
    jointVec mX mY =
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm (mX, mY) := by
  rfl

omit [DecidableEq ιX] [DecidableEq ιY] in
@[simp]
theorem jointVec_inl (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY) (i : ιX) :
    jointVec mX mY (Sum.inl i) = mX i := by
  rfl

omit [DecidableEq ιX] [DecidableEq ιY] in
@[simp]
theorem jointVec_inr (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY) (j : ιY) :
    jointVec mX mY (Sum.inr j) = mY j := by
  rfl

/-- Joint multivariate Gaussian Borel probability measure on
`EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY` with block means `(mX, mY)` and joint covariance
matrix `Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ`. -/
noncomputable def gaussianJointLaw (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY)
    (Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    Measure (EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY) :=
  (multivariateGaussian (jointVec mX mY) Cov).map
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY))

/-- Definitional unfolding of `gaussianJointLaw`. -/
theorem gaussianJointLaw_def (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY)
    (Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    gaussianJointLaw mX mY Cov =
      (multivariateGaussian (jointVec mX mY) Cov).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)) := by
  rfl

instance instIsProbabilityMeasureGaussianJointLaw
    (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY)
    (Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    IsProbabilityMeasure (gaussianJointLaw mX mY Cov) where
  measure_univ := by
    rw [gaussianJointLaw_def,
      Measure.map_apply
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).continuous.measurable
        MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

omit [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] in
private lemma posDef_submatrix_of_injective {ι κ : Type*} [Finite ι] [Finite κ]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {f : κ → ι} (hf : Function.Injective f) :
    (S.submatrix f f).PosDef := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hS.isHermitian.submatrix f) fun x hx ↦ ?_
  let y : ι → ℝ := Function.extend f x (0 : ι → ℝ)
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    ext k
    have := congrFun hy0 (f k)
    simpa [y, hf.extend_apply] using this
  have hquad : x ⬝ᵥ ((S.submatrix f f) *ᵥ x) = y ⬝ᵥ (S *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, y]
    have hsum : ∀ k : κ,
        x k * ∑ l : κ, S (f k) (f l) * x l =
          Function.extend f x (0 : ι → ℝ) (f k) *
            ∑ i : ι, S (f k) i * Function.extend f x (0 : ι → ℝ) i := by
      intro k
      rw [hf.extend_apply]
      congr 1
      symm
      have hsub1 :
          ∑ i : ι, S (f k) i * Function.extend f x (0 : ι → ℝ) i =
            ∑ i ∈ Finset.univ.image f, S (f k) i * Function.extend f x (0 : ι → ℝ) i := by
        refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) ?_).symm
        intro i _ hi
        have hnot : ¬ ∃ l, f l = i := by simpa using hi
        simp [Function.extend_apply' _ _ _ hnot]
      rw [hsub1, Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hf.extend_apply]
    simp_rw [hsum]
    symm
    have hsub2 :
        ∑ i : ι, Function.extend f x (0 : ι → ℝ) i *
            ∑ j : ι, S i j * Function.extend f x (0 : ι → ℝ) j =
          ∑ i ∈ Finset.univ.image f, Function.extend f x (0 : ι → ℝ) i *
            ∑ j : ι, S i j * Function.extend f x (0 : ι → ℝ) j := by
      refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) ?_).symm
      intro i _ hi
      have hnot : ¬ ∃ k, f k = i := by simpa using hi
      simp [Function.extend_apply' _ _ _ hnot]
    rw [hsub2, Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
  simp only [star_trivial]
  rw [hquad]
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hy

omit [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] in
private lemma posDef_fromBlocks_diag {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  have hherm : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    ext (i | j) (i' | j')
    · exact hA.isHermitian.apply i i'
    · simp
    · simp
    · exact hB.isHermitian.apply j j'
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun z hz ↦ ?_
  have hsplit : z ⬝ᵥ ((Matrix.fromBlocks A 0 0 B) *ᵥ z) =
      (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
  simp only [star_trivial]
  rw [hsplit]
  by_cases h1 : z ∘ Sum.inl = 0
  · have h2 : z ∘ Sum.inr ≠ 0 := by
      intro h20
      apply hz
      ext (i | j)
      · exact congrFun h1 i
      · exact congrFun h20 j
    have hq1 : (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) = 0 := by simp [h1]
    have hq2 : 0 < (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) := by
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos h2
    linarith
  · have hq1 : 0 < (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos h1
    have hq2 : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) := by
      by_cases h2 : z ∘ Sum.inr = 0
      · simp [h2]
      · exact le_of_lt (by simpa only [star_trivial] using hB.dotProduct_mulVec_pos h2)
    linarith

private lemma fst_gaussianJointLaw (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY)
    {Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hCov : Cov.PosSemidef) :
    (gaussianJointLaw mX mY Cov).fst =
      multivariateGaussian mX (Cov.submatrix Sum.inl Sum.inl) := by
  have hm_eq : (WithLp.toLp 2 fun i ↦ jointVec mX mY (Sum.inl i)) = mX := by
    ext i
    rfl
  rw [gaussianJointLaw_def, Measure.fst,
    Measure.map_map measurable_fst
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).continuous.measurable]
  exact (TauCeti.Probability.map_comp_multivariateGaussian
    (jointVec mX mY) hCov Sum.inl).trans (by rw [hm_eq])

private lemma snd_gaussianJointLaw (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY)
    {Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hCov : Cov.PosSemidef) :
    (gaussianJointLaw mX mY Cov).snd =
      multivariateGaussian mY (Cov.submatrix Sum.inr Sum.inr) := by
  have hm_eq : (WithLp.toLp 2 fun j ↦ jointVec mX mY (Sum.inr j)) = mY := by
    ext j
    rfl
  rw [gaussianJointLaw_def, Measure.snd,
    Measure.map_map measurable_snd
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).continuous.measurable]
  exact (TauCeti.Probability.map_comp_multivariateGaussian
    (jointVec mX mY) hCov Sum.inr).trans (by rw [hm_eq])

omit [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY] in
private lemma posDef_fromBlocks_submatrix {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {Cov : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hCov : Cov.PosDef) :
    (Matrix.fromBlocks (Cov.submatrix Sum.inl Sum.inl) 0 0
      (Cov.submatrix Sum.inr Sum.inr)).PosDef :=
  posDef_fromBlocks_diag
    (posDef_submatrix_of_injective hCov Sum.inl_injective)
    (posDef_submatrix_of_injective hCov Sum.inr_injective)

private lemma prod_marginals_gaussianJointLaw (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY)
    {Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hCov : Cov.PosDef) :
    (gaussianJointLaw mX mY Cov).fst.prod (gaussianJointLaw mX mY Cov).snd =
      gaussianJointLaw mX mY
        (Matrix.fromBlocks (Cov.submatrix Sum.inl Sum.inl) 0 0
          (Cov.submatrix Sum.inr Sum.inr)) := by
  set CovInd := Matrix.fromBlocks (Cov.submatrix Sum.inl Sum.inl) 0 0
    (Cov.submatrix Sum.inr Sum.inr)
  have hCovInd : CovInd.PosDef := posDef_fromBlocks_submatrix hCov
  have hzero : CovInd.submatrix Sum.inl Sum.inr = 0 := by
    ext i j
    simp [CovInd]
  have hind : IndepFun
      (fun x ↦ (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY) x).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY) x).2)
      (multivariateGaussian (jointVec mX mY) CovInd) :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
      (jointVec mX mY) hCovInd.posSemidef).2 hzero
  have hmap_prod := (indepFun_iff_map_prod_eq_prod_map_map
    (by fun_prop) (by fun_prop)).1 hind
  have hfst_ind : (gaussianJointLaw mX mY CovInd).fst = (gaussianJointLaw mX mY Cov).fst := by
    rw [fst_gaussianJointLaw mX mY hCovInd.posSemidef,
      fst_gaussianJointLaw mX mY hCov.posSemidef]
    congr 1
  have hsnd_ind : (gaussianJointLaw mX mY CovInd).snd = (gaussianJointLaw mX mY Cov).snd := by
    rw [snd_gaussianJointLaw mX mY hCovInd.posSemidef,
      snd_gaussianJointLaw mX mY hCov.posSemidef]
    congr 1
  rw [← hfst_ind, ← hsnd_ind, gaussianJointLaw_def, Measure.fst, Measure.snd,
    Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map measurable_snd (by fun_prop)]
  exact hmap_prod.symm

omit [DecidableEq ιX] [DecidableEq ιY] in
private lemma klDiv_map_sumEquivProd
    (μ ν : Measure (EuclideanSpace ℝ (ιX ⊕ ιY)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)))
      (ν.map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY))) = klDiv μ ν := by
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).toHomeomorph.toMeasurableEquiv
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **Finiteness of Gaussian mutual information** for any nondegenerate joint covariance `Cov`. -/
theorem mutualInfo_gaussianJointLaw_ne_top
    (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY)
    {Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hCov : Cov.PosDef) :
    mutualInfo (gaussianJointLaw mX mY Cov) ≠ ∞ := by
  rw [mutualInfo_def, prod_marginals_gaussianJointLaw mX mY hCov, gaussianJointLaw_def,
    gaussianJointLaw_def, klDiv_map_sumEquivProd]
  exact klDiv_multivariateGaussian_ne_top hCov (posDef_fromBlocks_submatrix hCov)

/-- **Extended-nonnegative Goldfeld--Greenewald--Nuradha--Reeves identity** (Appendix E,
`ISIT.tex:764-767`): for any square-integrable joint probability measure `ρ` on
`EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY` whose mean and covariance match
`gaussianJointLaw mX mY Cov` (`Cov.PosDef`),
$I(\rho) + D(\rho_X \otimes \rho_Y \Vert \gamma_X \otimes \gamma_Y) =
  D(\rho \Vert \gamma) + I(\gamma)$. -/
theorem ennreal_mutualInfo_add_klDiv_prod_eq
    {ρ : Measure (EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY)} [IsProbabilityMeasure ρ]
    (hρ : MemLp id 2 ρ) (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY)
    {Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hCov : Cov.PosDef)
    (hm : ∫ x, x ∂(ρ.map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) =
      jointVec mX mY)
    (hcov : TauCeti.covMatrix
        (ρ.map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) = Cov) :
    let γ := gaussianJointLaw mX mY Cov
    mutualInfo ρ + klDiv (ρ.fst.prod ρ.snd) (γ.fst.prod γ.snd) =
      klDiv ρ γ + mutualInfo γ := by
  intro γ
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).toHomeomorph.toMeasurableEquiv
  let eCLM := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm
  let ρ₀ := ρ.map e.symm
  have : IsProbabilityMeasure ρ₀ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable e.symm.measurable.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hρ₀_mem : MemLp id 2 ρ₀ := by
    have hcomp : MemLp (fun p ↦ eCLM p) 2 ρ :=
      hρ.continuousLinearMap_comp eCLM.toContinuousLinearMap
    exact (memLp_map_measure_iff aestronglyMeasurable_id e.symm.measurable.aemeasurable).2 hcomp
  set CovInd := Matrix.fromBlocks (Cov.submatrix Sum.inl Sum.inl) 0 0
    (Cov.submatrix Sum.inr Sum.inr)
  have hρ_map : ρ₀.map e = ρ := MeasurableEquiv.map_map_symm e
  have hpyth : klDiv ρ₀ (multivariateGaussian (jointVec mX mY) CovInd) =
      klDiv ρ₀ (multivariateGaussian (jointVec mX mY) Cov) +
        klDiv (multivariateGaussian (jointVec mX mY) Cov)
          (multivariateGaussian (jointVec mX mY) CovInd) :=
    klDiv_eq_klDiv_multivariateGaussian_add hρ₀_mem hCov hm hcov (jointVec mX mY)
      (posDef_fromBlocks_submatrix hCov)
  have hkl_prod : klDiv ρ (γ.fst.prod γ.snd) = klDiv ρ γ + mutualInfo γ := by
    dsimp only [γ]
    nth_rw 1 [prod_marginals_gaussianJointLaw mX mY hCov]
    rw [mutualInfo_def, prod_marginals_gaussianJointLaw mX mY hCov,
      ← hρ_map, gaussianJointLaw_def, gaussianJointLaw_def]
    change klDiv (ρ₀.map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY))) _ =
      klDiv (ρ₀.map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY))) _ +
        klDiv _ _
    rw [klDiv_map_sumEquivProd, klDiv_map_sumEquivProd, klDiv_map_sumEquivProd]
    exact hpyth
  have hkl_marg : klDiv (ρ.fst.prod ρ.snd) (γ.fst.prod γ.snd) =
      klDiv ρ.fst γ.fst + klDiv ρ.snd γ.snd := by
    rw [klDiv_prod_eq_mutualInfo_add, mutualInfo_prod, zero_add,
      Measure.fst_prod, Measure.snd_prod]
  rw [hkl_marg, ← add_assoc, ← klDiv_prod_eq_mutualInfo_add, hkl_prod]

/-- **Appendix E Goldfeld--Greenewald--Nuradha--Reeves (2022) identity** (`ISIT.tex:764-767`):
under matching first and second moments with a nondegenerate joint Gaussian $\gamma$,
$I(\rho) - I(\gamma) =
  D(\rho \Vert \gamma) - D(\rho_X \otimes \rho_Y \Vert \gamma_X \otimes \gamma_Y)$. -/
theorem mutualInfo_sub_gaussian_eq_klDiv_sub
    {ρ : Measure (EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY)} [IsProbabilityMeasure ρ]
    (hρ : MemLp id 2 ρ) (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY)
    {Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hCov : Cov.PosDef)
    (hm : ∫ x, x ∂(ρ.map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) =
      jointVec mX mY)
    (hcov : TauCeti.covMatrix
        (ρ.map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) = Cov)
    (hfin : klDiv ρ (gaussianJointLaw mX mY Cov) ≠ ∞) :
    let γ := gaussianJointLaw mX mY Cov
    (mutualInfo ρ).toReal - (mutualInfo γ).toReal =
      (klDiv ρ γ).toReal - (klDiv (ρ.fst.prod ρ.snd) (γ.fst.prod γ.snd)).toReal := by
  intro γ
  have henn := ennreal_mutualInfo_add_klDiv_prod_eq hρ mX mY hCov hm hcov
  dsimp only at henn
  have hγ_fin : mutualInfo γ ≠ ∞ := mutualInfo_gaussianJointLaw_ne_top mX mY hCov
  have hrhs_fin : klDiv ρ γ + mutualInfo γ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hfin, hγ_fin⟩
  have hlhs_fin : mutualInfo ρ + klDiv (ρ.fst.prod ρ.snd) (γ.fst.prod γ.snd) ≠ ∞ := by
    rw [henn]
    exact hrhs_fin
  have h1 : mutualInfo ρ ≠ ∞ := (ENNReal.add_ne_top.mp hlhs_fin).1
  have h2 : klDiv (ρ.fst.prod ρ.snd) (γ.fst.prod γ.snd) ≠ ∞ :=
    (ENNReal.add_ne_top.mp hlhs_fin).2
  have hreal := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_add hfin hγ_fin] at hreal
  linarith

/-- Convenience form of `mutualInfo_sub_gaussian_eq_klDiv_sub` taking componentwise mean-matching
hypotheses $\int p.\!1\,\mathrm{d}\rho = m_X$ and $\int p.\!2\,\mathrm{d}\rho = m_Y$. -/
theorem mutualInfo_sub_gaussian_eq_klDiv_sub_of_marginal_integrals
    {ρ : Measure (EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY)} [IsProbabilityMeasure ρ]
    (hρ : MemLp id 2 ρ) (mX : EuclideanSpace ℝ ιX) (mY : EuclideanSpace ℝ ιY)
    {Cov : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hCov : Cov.PosDef)
    (hmX : ∫ p, p.1 ∂ρ = mX) (hmY : ∫ p, p.2 ∂ρ = mY)
    (hcov : TauCeti.covMatrix
        (ρ.map (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) = Cov)
    (hfin : klDiv ρ (gaussianJointLaw mX mY Cov) ≠ ∞) :
    let γ := gaussianJointLaw mX mY Cov
    (mutualInfo ρ).toReal - (mutualInfo γ).toReal =
      (klDiv ρ γ).toReal - (klDiv (ρ.fst.prod ρ.snd) (γ.fst.prod γ.snd)).toReal := by
  let eCLM := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm
  have hint_id : Integrable (fun p : EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦ p) ρ :=
    hρ.integrable one_le_two
  have hint_pair : (∫ p, p ∂ρ) = (mX, mY) := by
    refine Prod.ext ?_ ?_
    · have h1 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ιX)
        (EuclideanSpace ℝ ιY)).integral_comp_comm hint_id
      exact h1.symm.trans hmX
    · have h2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ιX)
        (EuclideanSpace ℝ ιY)).integral_comp_comm hint_id
      exact h2.symm.trans hmY
  have hm : ∫ x, x ∂(ρ.map eCLM) = jointVec mX mY := by
    change ∫ y, id y ∂(ρ.map eCLM) = jointVec mX mY
    rw [integral_map eCLM.continuous.measurable.aemeasurable aestronglyMeasurable_id]
    change ∫ x, eCLM.toContinuousLinearMap x ∂ρ = jointVec mX mY
    rw [eCLM.toContinuousLinearMap.integral_comp_comm hint_id, hint_pair]
    rfl
  exact mutualInfo_sub_gaussian_eq_klDiv_sub hρ mX mY hCov hm hcov hfin

end JointGaussianIdentity

section ConditionalGapAndTVBound

variable {Ω ΩG α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]

/-- **Appendix E integral decomposition of the Gaussian conditional mutual information gap**
(`ISIT.tex:770-799`): under measurability and finite conditional mutual information
($I(X; Y \mid Z) < \infty$, $I(X_G; Y_G \mid Z_G) < \infty$, and
$\int I(X_G; Y_G \mid Z_G = z)\,\mathrm{d}P_Z(z) < \infty$),
$I(X; Y \mid Z) - I(X_G; Y_G \mid Z_G) = \Delta_G + \Delta_Z$, where
$\Delta_G = \int (I(X; Y \mid Z = z) - I(X_G; Y_G \mid Z_G = z))\,\mathrm{d}P_Z(z)$ and
$\Delta_Z = \int I(X_G; Y_G \mid Z_G = z)\,\mathrm{d}P_Z(z) -
\int I(X_G; Y_G \mid Z_G = z)\,\mathrm{d}P_{Z_G}(z)$. -/
theorem condMutualInfo_gaussian_gap_integral_decomposition
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    {XG : ΩG → α} {YG : ΩG → β} {ZG : ΩG → γ} {PG : Measure ΩG} [IsFiniteMeasure PG]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXG : AEMeasurable XG PG) (hYG : AEMeasurable YG PG) (hZG : AEMeasurable ZG PG)
    (hfinX : condMutualInfoRV X Y Z P ≠ ∞)
    (hfinG : condMutualInfoRV XG YG ZG PG ≠ ∞)
    (hlintG_Z : ∫⁻ z, sampleCondMutualInfo XG YG ZG PG z ∂(P.map Z) ≠ ∞) :
    (condMutualInfoRV X Y Z P).toReal - (condMutualInfoRV XG YG ZG PG).toReal =
      (∫ z, ((sampleCondMutualInfo X Y Z P z).toReal -
          (sampleCondMutualInfo XG YG ZG PG z).toReal) ∂(P.map Z)) +
        ((∫ z, (sampleCondMutualInfo XG YG ZG PG z).toReal ∂(P.map Z)) -
          (∫ z, (sampleCondMutualInfo XG YG ZG PG z).toReal ∂(PG.map ZG))) := by
  have h1_lint : ∫⁻ z, sampleCondMutualInfo X Y Z P z ∂(P.map Z) = condMutualInfoRV X Y Z P :=
    (condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hZ).symm
  have h1_ne_top : ∫⁻ z, sampleCondMutualInfo X Y Z P z ∂(P.map Z) ≠ ∞ := by
    rwa [h1_lint]
  have h1_ae : ∀ᵐ z ∂(P.map Z), sampleCondMutualInfo X Y Z P z < ∞ :=
    ae_lt_top measurable_sampleCondMutualInfo h1_ne_top
  have hint : Integrable (fun z ↦ (sampleCondMutualInfo X Y Z P z).toReal) (P.map Z) :=
    integrable_toReal_of_lintegral_ne_top measurable_sampleCondMutualInfo.aemeasurable h1_ne_top
  have h2_lint : ∫⁻ z, sampleCondMutualInfo XG YG ZG PG z ∂(PG.map ZG) =
      condMutualInfoRV XG YG ZG PG :=
    (condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hXG hYG hZG).symm
  have h2_ne_top : ∫⁻ z, sampleCondMutualInfo XG YG ZG PG z ∂(PG.map ZG) ≠ ∞ := by
    rwa [h2_lint]
  have h2_ae : ∀ᵐ z ∂(PG.map ZG), sampleCondMutualInfo XG YG ZG PG z < ∞ :=
    ae_lt_top measurable_sampleCondMutualInfo h2_ne_top
  have hintG_Z : Integrable (fun z ↦ (sampleCondMutualInfo XG YG ZG PG z).toReal) (P.map Z) :=
    integrable_toReal_of_lintegral_ne_top measurable_sampleCondMutualInfo.aemeasurable hlintG_Z
  have h1 : (condMutualInfoRV X Y Z P).toReal =
      ∫ z, (sampleCondMutualInfo X Y Z P z).toReal ∂(P.map Z) := by
    rw [← h1_lint, ← integral_toReal measurable_sampleCondMutualInfo.aemeasurable h1_ae]
  have h2 : (condMutualInfoRV XG YG ZG PG).toReal =
      ∫ z, (sampleCondMutualInfo XG YG ZG PG z).toReal ∂(PG.map ZG) := by
    rw [← h2_lint, ← integral_toReal measurable_sampleCondMutualInfo.aemeasurable h2_ae]
  rw [h1, h2, integral_sub hint hintG_Z]
  ring

/-- **Appendix E total-variation bound on $\Delta_Z$** (`ISIT.tex:800-806`):
for any two finite measures $P_Z, P_{Z_G}$ on $\gamma$ and any measurable function
$K : \gamma \to \mathbb{R}$ bounded by $M \ge 0$ ($\forall z, |K(z)| \le M$),
$\left|\int K(z)\,\mathrm{d}P_Z(z) - \int K(z)\,\mathrm{d}P_{Z_G}(z)\right| \le
  M \cdot \mathrm{tvDist}(P_Z, P_{Z_G})$
(where $\mathrm{tvDist}(P_Z, P_{Z_G}) = \|P_Z - P_{Z_G}\|_{\mathrm{TV}} =
2\,d_{\mathrm{TV}}(P_Z, P_{Z_G})$). -/
theorem condMutualInfo_gaussian_gap_tv_bound
    (PZ PZG : Measure γ) [IsFiniteMeasure PZ] [IsFiniteMeasure PZG]
    {K : γ → ℝ} (hK : Measurable K) {M : ℝ} (hM : ∀ z, |K z| ≤ M) :
    |(∫ z, K z ∂PZ) - (∫ z, K z ∂PZG)| ≤ M * tvDist PZ PZG :=
  ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist hK hM

/-- **Sharp Appendix E total-variation bound on $\Delta_Z$ for probability measures**
(`ISIT.tex:800-806`): for probability measures $P_Z, P_{Z_G}$ on $\gamma$ and any measurable
nonnegative function $K : \gamma \to \mathbb{R}$ bounded by $M$ ($\forall z, 0 \le K(z)$ and
$\forall z, K(z) \le M$),
$\left|\int K(z)\,\mathrm{d}P_Z(z) - \int K(z)\,\mathrm{d}P_{Z_G}(z)\right| \le
  M \cdot \left(\frac{1}{2}\,\mathrm{tvDist}(P_Z, P_{Z_G})\right) =
  M \cdot d_{\mathrm{TV}}(P_Z, P_{Z_G})$. -/
theorem condMutualInfo_gaussian_gap_half_tv_bound
    (PZ PZG : Measure γ) [IsProbabilityMeasure PZ] [IsProbabilityMeasure PZG]
    {K : γ → ℝ} (hK : Measurable K) {M : ℝ} (hK0 : ∀ z, 0 ≤ K z) (hM : ∀ z, K z ≤ M) :
    |(∫ z, K z ∂PZ) - (∫ z, K z ∂PZG)| ≤ M * (2⁻¹ * tvDist PZ PZG) := by
  have hK_bd : ∀ z, |K z| ≤ M := fun z ↦ by
    rw [abs_of_nonneg (hK0 z)]
    exact hM z
  have hK_intZ : Integrable K PZ :=
    Integrable.of_bound hK.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hK_bd z)
  have hK_intZG : Integrable K PZG :=
    Integrable.of_bound hK.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hK_bd z)
  let K' : γ → ℝ := fun z ↦ K z - M / 2
  have hK'_meas : Measurable K' := hK.sub measurable_const
  have hK'_bd : ∀ z, |K' z| ≤ M / 2 := fun z ↦ by
    dsimp only [K']
    exact abs_le.mpr ⟨by linarith [hK0 z], by linarith [hM z]⟩
  have heq : (∫ z, K z ∂PZ) - (∫ z, K z ∂PZG) =
      (∫ z, K' z ∂PZ) - (∫ z, K' z ∂PZG) := by
    rw [integral_sub hK_intZ (integrable_const _),
      integral_sub hK_intZG (integrable_const _)]
    simp [integral_const]
  rw [heq]
  calc |(∫ z, K' z ∂PZ) - (∫ z, K' z ∂PZG)|
      ≤ (M / 2) * tvDist PZ PZG :=
        ProbabilityTheory.abs_integral_sub_integral_le_mul_tvDist hK'_meas hK'_bd
    _ = M * (2⁻¹ * tvDist PZ PZG) := by ring

/-- **Appendix E density-form total-variation bound** (`ISIT.tex:797-805`):
when $P_Z$ and $P_{Z_G}$ have Radon--Nikodym densities $p_Z, p_{Z_G}$ with respect to a
$\sigma$-finite reference measure $\mu$ and $|K(z)| \le M$ for all $z$,
$\int |K(z)| \cdot |p_Z(z) - p_{Z_G}(z)|\,\mathrm{d}\mu(z) \le
  M \int |p_Z(z) - p_{Z_G}(z)|\,\mathrm{d}\mu(z)$. -/
theorem condMutualInfo_gaussian_gap_density_tv_bound
    {μ : Measure γ} {PZ PZG : Measure γ}
    [IsFiniteMeasure PZ] [IsFiniteMeasure PZG]
    {pZ pZG : γ → ℝ} (hpZ : pZ =ᵐ[μ] fun z ↦ (PZ.rnDeriv μ z).toReal)
    (hpZG : pZG =ᵐ[μ] fun z ↦ (PZG.rnDeriv μ z).toReal)
    {K : γ → ℝ} (hK : Measurable K) {M : ℝ} (hM : ∀ z, |K z| ≤ M) :
    ∫ z, |K z| * |pZ z - pZG z| ∂μ ≤ M * ∫ z, |pZ z - pZG z| ∂μ := by
  have hiZ : Integrable pZ μ := (integrable_congr hpZ).mpr Measure.integrable_toReal_rnDeriv
  have hiZG : Integrable pZG μ := (integrable_congr hpZG).mpr Measure.integrable_toReal_rnDeriv
  have hdiff_abs : Integrable (fun z ↦ |pZ z - pZG z|) μ := (hiZ.sub hiZG).abs
  have hprod_int : Integrable (fun z ↦ |K z| * |pZ z - pZG z|) μ :=
    hdiff_abs.bdd_mul (continuous_abs.measurable.comp hK).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hM z)
  rw [← integral_const_mul]
  refine integral_mono hprod_int (hdiff_abs.const_mul M) fun z ↦ ?_
  exact mul_le_mul_of_nonneg_right (hM z) (abs_nonneg _)

/-- **Sharp Appendix E density-form total-variation bound** (`ISIT.tex:797-805`):
when $p_Z, p_{Z_G}$ are integrable probability densities ($\int p_Z = \int p_{Z_G} = 1$) with
respect to $\mu$ and $0 \le K(z) \le M$ for all $z$,
$\left|\int K(z)\,(p_Z(z) - p_{Z_G}(z))\,\mathrm{d}\mu(z)\right| \le
  M \cdot \left(\frac{1}{2} \int |p_Z(z) - p_{Z_G}(z)|\,\mathrm{d}\mu(z)\right)$. -/
theorem condMutualInfo_gaussian_gap_density_half_tv_bound
    {μ : Measure γ} {pZ pZG : γ → ℝ}
    (hpZ_int : Integrable pZ μ) (hpZG_int : Integrable pZG μ)
    (hpZ_one : ∫ z, pZ z ∂μ = 1) (hpZG_one : ∫ z, pZG z ∂μ = 1)
    {K : γ → ℝ} (hK : Measurable K) {M : ℝ} (hK0 : ∀ z, 0 ≤ K z) (hM : ∀ z, K z ≤ M) :
    |∫ z, K z * (pZ z - pZG z) ∂μ| ≤ M * (2⁻¹ * ∫ z, |pZ z - pZG z| ∂μ) := by
  have hdiff_int : Integrable (fun z ↦ pZ z - pZG z) μ := hpZ_int.sub hpZG_int
  have hdiff_zero : ∫ z, (pZ z - pZG z) ∂μ = 0 := by
    rw [integral_sub hpZ_int hpZG_int, hpZ_one, hpZG_one, sub_self]
  have hK_bd : ∀ z, |K z| ≤ M := fun z ↦ by
    rw [abs_of_nonneg (hK0 z)]
    exact hM z
  have hK'_bd : ∀ z, |K z - M / 2| ≤ M / 2 := fun z ↦
    abs_le.mpr ⟨by linarith [hK0 z], by linarith [hM z]⟩
  have hK_int : Integrable (fun z ↦ K z * (pZ z - pZG z)) μ :=
    hdiff_int.bdd_mul hK.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hK_bd z)
  have hK'_int : Integrable (fun z ↦ (K z - M / 2) * (pZ z - pZG z)) μ :=
    hdiff_int.bdd_mul (hK.sub measurable_const).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hK'_bd z)
  have hshift : ∫ z, K z * (pZ z - pZG z) ∂μ =
      ∫ z, (K z - M / 2) * (pZ z - pZG z) ∂μ := by
    have hsplit : (fun z ↦ (K z - M / 2) * (pZ z - pZG z)) =
        fun z ↦ K z * (pZ z - pZG z) - (M / 2) * (pZ z - pZG z) := by
      funext z; ring
    rw [hsplit, integral_sub hK_int (hdiff_int.const_mul _),
      integral_const_mul, hdiff_zero, mul_zero, sub_zero]
  rw [hshift]
  have hdiff_abs : Integrable (fun z ↦ |pZ z - pZG z|) μ := hdiff_int.abs
  have hprod_abs_int : Integrable (fun z ↦ (M / 2) * |pZ z - pZG z|) μ :=
    hdiff_abs.const_mul _
  calc |∫ z, (K z - M / 2) * (pZ z - pZG z) ∂μ|
      ≤ ∫ z, |(K z - M / 2) * (pZ z - pZG z)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, (M / 2) * |pZ z - pZG z| ∂μ := by
        refine integral_mono hK'_int.abs hprod_abs_int fun z ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hK'_bd z) (abs_nonneg _)
    _ = (M / 2) * ∫ z, |pZ z - pZG z| ∂μ := integral_const_mul _ _
    _ = M * (2⁻¹ * ∫ z, |pZ z - pZG z| ∂μ) := by ring

private lemma sampleCondMutualInfo_lintegral_ne_top_of_le
    {XG : ΩG → α} {YG : ΩG → β} {ZG : ΩG → γ} {PG : Measure ΩG} [IsFiniteMeasure PG]
    {μ : Measure γ} [IsFiniteMeasure μ] {M : ℝ}
    (hM : ∀ z, sampleCondMutualInfo XG YG ZG PG z ≤ ENNReal.ofReal M) :
    ∫⁻ z, sampleCondMutualInfo XG YG ZG PG z ∂μ ≠ ∞ := by
  have hle : ∫⁻ z, sampleCondMutualInfo XG YG ZG PG z ∂μ ≤
      ∫⁻ _ : γ, ENNReal.ofReal M ∂μ := lintegral_mono hM
  have hconst : ∫⁻ _ : γ, ENNReal.ofReal M ∂μ = ENNReal.ofReal M * μ Set.univ := by simp
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ))
    (hle.trans_eq hconst)

private lemma condMutualInfoRV_ne_top_of_sample_le
    {XG : ΩG → α} {YG : ΩG → β} {ZG : ΩG → γ} {PG : Measure ΩG} [IsFiniteMeasure PG]
    (hXG : AEMeasurable XG PG) (hYG : AEMeasurable YG PG) (hZG : AEMeasurable ZG PG)
    {M : ℝ} (hM : ∀ z, sampleCondMutualInfo XG YG ZG PG z ≤ ENNReal.ofReal M) :
    condMutualInfoRV XG YG ZG PG ≠ ∞ := by
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hXG hYG hZG]
  exact sampleCondMutualInfo_lintegral_ne_top_of_le hM

private lemma condDistrib_fst_prod_snd_ae_eq
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    ∀ᵐ z ∂(P.map Z),
      (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z).fst.prod
          (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z).snd =
        (condDistrib X Z P ×ₖ condDistrib Y Z P) z := by
  have hfst : condDistrib X Z P =ᵐ[P.map Z]
      Kernel.fst (condDistrib (fun ω ↦ (X ω, Y ω)) Z P) := by
    have h := condDistrib_comp (μ := P) hZ (hX.prodMk hY) measurable_fst
    rwa [Kernel.fst_eq]
  have hsnd : condDistrib Y Z P =ᵐ[P.map Z]
      Kernel.snd (condDistrib (fun ω ↦ (X ω, Y ω)) Z P) := by
    have h := condDistrib_comp (μ := P) hZ (hX.prodMk hY) measurable_snd
    rwa [Kernel.snd_eq]
  filter_upwards [hfst, hsnd] with z h1 h2
  rw [Kernel.prod_apply, h1, h2, Kernel.fst_apply, Kernel.snd_apply]
  rfl

/-- **Combined Appendix E conditional mutual information gap bound** (`ISIT.tex:770-806`):
$|I(X; Y \mid Z) - I(X_G; Y_G \mid Z_G)| \le |\Delta_G| + M \cdot \mathrm{tvDist}(P_Z, P_{Z_G})$
whenever $(X, Y, Z)$ has finite conditional mutual information and the Gaussian fiberwise
conditional mutual information is uniformly bounded by $M \ge 0$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem abs_toReal_condMutualInfoRV_sub_le_tvDist
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    {XG : ΩG → α} {YG : ΩG → β} {ZG : ΩG → γ} {PG : Measure ΩG} [IsFiniteMeasure PG]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXG : AEMeasurable XG PG) (hYG : AEMeasurable YG PG) (hZG : AEMeasurable ZG PG)
    (hfinX : condMutualInfoRV X Y Z P ≠ ∞)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, sampleCondMutualInfo XG YG ZG PG z ≤ ENNReal.ofReal M) :
    |(condMutualInfoRV X Y Z P).toReal - (condMutualInfoRV XG YG ZG PG).toReal| ≤
      |∫ z, ((sampleCondMutualInfo X Y Z P z).toReal -
          (sampleCondMutualInfo XG YG ZG PG z).toReal) ∂(P.map Z)| +
        M * tvDist (P.map Z) (PG.map ZG) := by
  have hfinG := condMutualInfoRV_ne_top_of_sample_le hXG hYG hZG hM
  have hlintG_Z := sampleCondMutualInfo_lintegral_ne_top_of_le (μ := P.map Z) hM
  have hM_real : ∀ z, |(sampleCondMutualInfo XG YG ZG PG z).toReal| ≤ M := by
    intro z
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM z)).trans_eq (ENNReal.toReal_ofReal hM0)
  rw [condMutualInfo_gaussian_gap_integral_decomposition
    hX hY hZ hXG hYG hZG hfinX hfinG hlintG_Z]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact condMutualInfo_gaussian_gap_tv_bound (P.map Z) (PG.map ZG)
    measurable_sampleCondMutualInfo.ennreal_toReal hM_real

/-- **Sharp combined Appendix E conditional mutual information gap bound** (`ISIT.tex:770-806`):
for probability measures $P, P_G$,
$|I(X; Y \mid Z) - I(X_G; Y_G \mid Z_G)| \le |\Delta_G| +
  M \cdot \left(\frac{1}{2}\,\mathrm{tvDist}(P_Z, P_{Z_G})\right)$
matching $d_{\mathrm{TV}}(P_Z, P_{Z_G}) = \frac{1}{2}\,\mathrm{tvDist}(P_Z, P_{Z_G})$. -/
theorem abs_toReal_condMutualInfoRV_sub_le_half_tvDist
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    {XG : ΩG → α} {YG : ΩG → β} {ZG : ΩG → γ} {PG : Measure ΩG} [IsProbabilityMeasure PG]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXG : AEMeasurable XG PG) (hYG : AEMeasurable YG PG) (hZG : AEMeasurable ZG PG)
    (hfinX : condMutualInfoRV X Y Z P ≠ ∞)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, sampleCondMutualInfo XG YG ZG PG z ≤ ENNReal.ofReal M) :
    |(condMutualInfoRV X Y Z P).toReal - (condMutualInfoRV XG YG ZG PG).toReal| ≤
      |∫ z, ((sampleCondMutualInfo X Y Z P z).toReal -
          (sampleCondMutualInfo XG YG ZG PG z).toReal) ∂(P.map Z)| +
        M * (2⁻¹ * tvDist (P.map Z) (PG.map ZG)) := by
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (PG.map ZG) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZG MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hfinG := condMutualInfoRV_ne_top_of_sample_le hXG hYG hZG hM
  have hlintG_Z := sampleCondMutualInfo_lintegral_ne_top_of_le (μ := P.map Z) hM
  have hM_real : ∀ z, (sampleCondMutualInfo XG YG ZG PG z).toReal ≤ M := fun z ↦
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM z)).trans_eq (ENNReal.toReal_ofReal hM0)
  rw [condMutualInfo_gaussian_gap_integral_decomposition
    hX hY hZ hXG hYG hZG hfinX hfinG hlintG_Z]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact condMutualInfo_gaussian_gap_half_tv_bound (P.map Z) (PG.map ZG)
    measurable_sampleCondMutualInfo.ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg) hM_real

end ConditionalGapAndTVBound

section ConditionalKLGap

variable {Ω ΩG γ ιX ιY : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG] [MeasurableSpace γ]
  [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

/-- **Appendix E conditional KL decomposition of $\Delta_G^{\mathrm{fib}}$**
(`ISIT.tex:775-781`): let $\kappa_G$ be a Markov kernel on $\gamma$ whose fiber $\kappa_G(z)$
matches the first and second moments of the regular conditional law of $(X, Y)$ given $Z = z$ for
$P_Z$-a.e. $z$. Under finite conditional KL divergence
$D(P_{Z,X,Y} \Vert P_Z \otimes_m \kappa_G) < \infty$ and finite average Gaussian mutual
information $\int I(\kappa_G(z))\,\mathrm{d}P_Z(z) < \infty$,
$$\int \big(I(X; Y \mid Z = z) - I(\kappa_G(z))\big)\,\mathrm{d}P_Z(z) =
  D(P_{Z,X,Y} \Vert P_Z \otimes_m \kappa_G) -
  D(P_Z \otimes_m (P_{X|Z} \times_k P_{Y|Z}) \Vert
    P_Z \otimes_m (\kappa_{G,X} \times_k \kappa_{G,Y})).$$ -/
theorem condMutualInfo_sub_kernel_eq_condKL_sub
    {X : Ω → EuclideanSpace ℝ ιX} {Y : Ω → EuclideanSpace ℝ ιY} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (κG : Kernel γ (EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY)) [IsMarkovKernel κG]
    (mX : γ → EuclideanSpace ℝ ιX) (mY : γ → EuclideanSpace ℝ ιY)
    (Cov : γ → Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ)
    (hκG_eq : ∀ᵐ z ∂(P.map Z), κG z = gaussianJointLaw (mX z) (mY z) (Cov z))
    (hMem : ∀ᵐ z ∂(P.map Z), MemLp id 2 (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z))
    (hCov : ∀ᵐ z ∂(P.map Z), (Cov z).PosDef)
    (hm : ∀ᵐ z ∂(P.map Z),
      ∫ x, x ∂((condDistrib (fun ω ↦ (X ω, Y ω)) Z P z).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) =
        jointVec (mX z) (mY z))
    (hcov : ∀ᵐ z ∂(P.map Z),
      TauCeti.covMatrix ((condDistrib (fun ω ↦ (X ω, Y ω)) Z P z).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) = Cov z)
    (hfin_kl : klDiv (P.map fun ω ↦ (Z ω, (X ω, Y ω))) ((P.map Z) ⊗ₘ κG) ≠ ∞)
    (hfin_mi : ∫⁻ z, mutualInfo (κG z) ∂(P.map Z) ≠ ∞) :
    (∫ z, ((sampleCondMutualInfo X Y Z P z).toReal -
        (mutualInfo (κG z)).toReal) ∂(P.map Z)) =
      (klDiv (P.map fun ω ↦ (Z ω, (X ω, Y ω))) ((P.map Z) ⊗ₘ κG)).toReal -
        (klDiv ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P))
          ((P.map Z) ⊗ₘ (Kernel.fst κG ×ₖ Kernel.snd κG))).toReal := by
  have hprod_ae := condDistrib_fst_prod_snd_ae_eq hX hY hZ
  have hfib_ae : ∀ᵐ z ∂(P.map Z),
      sampleCondMutualInfo X Y Z P z +
          klDiv ((condDistrib X Z P ×ₖ condDistrib Y Z P) z)
            ((Kernel.fst κG ×ₖ Kernel.snd κG) z) =
        klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z) (κG z) + mutualInfo (κG z) := by
    filter_upwards [hκG_eq, hMem, hCov, hm, hcov, hprod_ae] with
      z hzκ hzMem hzCov hzm hzcov hzprod
    have hκ_prod : (κG z).fst.prod (κG z).snd = (Kernel.fst κG ×ₖ Kernel.snd κG) z := by
      rw [Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
      rfl
    have : IsProbabilityMeasure (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z) :=
      IsMarkovKernel.isProbabilityMeasure z
    have hpyth := ennreal_mutualInfo_add_klDiv_prod_eq hzMem (mX z) (mY z) hzCov hzm hzcov
    dsimp only at hpyth
    rw [← hzκ, hκ_prod, hzprod] at hpyth
    simpa [sampleCondMutualInfo_def] using hpyth
  have hmi_κ_eq : (fun z ↦ mutualInfo (κG z)) =
      fun z ↦ klDiv (κG z) ((Kernel.fst κG ×ₖ Kernel.snd κG) z) := by
    funext z
    rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
    rfl
  have hmeas_miκ : Measurable fun z ↦ mutualInfo (κG z) := by
    rw [hmi_κ_eq]
    exact ProbabilityTheory.Kernel.measurable_klDiv κG (Kernel.fst κG ×ₖ Kernel.snd κG)
  have hmeas_kl : Measurable fun z ↦ klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z) (κG z) :=
    ProbabilityTheory.Kernel.measurable_klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P) κG
  have henn : condMutualInfoRV X Y Z P +
      klDiv ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P))
        ((P.map Z) ⊗ₘ (Kernel.fst κG ×ₖ Kernel.snd κG)) =
      klDiv (P.map fun ω ↦ (Z ω, (X ω, Y ω))) ((P.map Z) ⊗ₘ κG) +
        ∫⁻ z, mutualInfo (κG z) ∂(P.map Z) := by
    have hint_eq := lintegral_congr_ae hfib_ae
    rw [lintegral_add_left measurable_sampleCondMutualInfo,
      lintegral_add_left hmeas_kl,
      ← condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hZ,
      ← TauCeti.klDiv_compProd_right,
      ← TauCeti.klDiv_compProd_right,
      compProd_map_condDistrib hZ (hX.prodMk hY)] at hint_eq
    exact hint_eq
  have hrhs_fin : klDiv (P.map fun ω ↦ (Z ω, (X ω, Y ω))) ((P.map Z) ⊗ₘ κG) +
      ∫⁻ z, mutualInfo (κG z) ∂(P.map Z) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hfin_kl, hfin_mi⟩
  have hlhs_fin : condMutualInfoRV X Y Z P +
      klDiv ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P))
        ((P.map Z) ⊗ₘ (Kernel.fst κG ×ₖ Kernel.snd κG)) ≠ ∞ := by
    rw [henn]
    exact hrhs_fin
  have hfin_cmi : condMutualInfoRV X Y Z P ≠ ∞ := (ENNReal.add_ne_top.mp hlhs_fin).1
  have hfin_kl_prod :
      klDiv ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P))
        ((P.map Z) ⊗ₘ (Kernel.fst κG ×ₖ Kernel.snd κG)) ≠ ∞ :=
    (ENNReal.add_ne_top.mp hlhs_fin).2
  have h1_lint : ∫⁻ z, sampleCondMutualInfo X Y Z P z ∂(P.map Z) ≠ ∞ := by
    rwa [← condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hZ]
  have h1_ae : ∀ᵐ z ∂(P.map Z), sampleCondMutualInfo X Y Z P z < ∞ :=
    ae_lt_top measurable_sampleCondMutualInfo h1_lint
  have h2_ae : ∀ᵐ z ∂(P.map Z), mutualInfo (κG z) < ∞ :=
    ae_lt_top hmeas_miκ hfin_mi
  have hint1 : Integrable (fun z ↦ (sampleCondMutualInfo X Y Z P z).toReal) (P.map Z) :=
    integrable_toReal_of_lintegral_ne_top measurable_sampleCondMutualInfo.aemeasurable h1_lint
  have hint2 : Integrable (fun z ↦ (mutualInfo (κG z)).toReal) (P.map Z) :=
    integrable_toReal_of_lintegral_ne_top hmeas_miκ.aemeasurable hfin_mi
  have hreal_cmi : (condMutualInfoRV X Y Z P).toReal =
      ∫ z, (sampleCondMutualInfo X Y Z P z).toReal ∂(P.map Z) := by
    rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hZ,
      ← integral_toReal measurable_sampleCondMutualInfo.aemeasurable h1_ae]
  have hreal_mi : (∫⁻ z, mutualInfo (κG z) ∂(P.map Z)).toReal =
      ∫ z, (mutualInfo (κG z)).toReal ∂(P.map Z) := by
    rw [← integral_toReal hmeas_miκ.aemeasurable h2_ae]
  have hreal := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_add hfin_cmi hfin_kl_prod, ENNReal.toReal_add hfin_kl hfin_mi,
    hreal_cmi, hreal_mi] at hreal
  rw [integral_sub hint1 hint2]
  linarith

/-- **Corrected Appendix E three-term integral decomposition** (`ISIT.tex:770-799`):
inserting both the fiberwise moment-matched Gaussian kernel $\kappa_G$ and the global Gaussian
conditional mutual information $I(X_G; Y_G \mid Z_G = z)$ yields
$I(X; Y \mid Z) - I(X_G; Y_G \mid Z_G) = \Delta_G^{\mathrm{fib}} + \Delta_{\mathrm{match}} +
\Delta_Z$, where $\Delta_G^{\mathrm{fib}}$ is the conditional KL difference,
$\Delta_{\mathrm{match}} = \int (I(\kappa_G(z)) - I(X_G; Y_G \mid Z_G = z))\,\mathrm{d}P_Z(z)$
is the term misstated at `ISIT.tex:795-796`, and
$\Delta_Z = \int I(X_G; Y_G \mid Z_G = z)\,\mathrm{d}P_Z(z) -
\int I(X_G; Y_G \mid Z_G = z)\,\mathrm{d}P_{Z_G}(z)$. -/
theorem condMutualInfo_gaussian_gap_three_term_decomposition
    {X : Ω → EuclideanSpace ℝ ιX} {Y : Ω → EuclideanSpace ℝ ιY} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {XG : ΩG → EuclideanSpace ℝ ιX} {YG : ΩG → EuclideanSpace ℝ ιY} {ZG : ΩG → γ}
    {PG : Measure ΩG} [IsProbabilityMeasure PG]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXG : AEMeasurable XG PG) (hYG : AEMeasurable YG PG) (hZG : AEMeasurable ZG PG)
    (κG : Kernel γ (EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY)) [IsMarkovKernel κG]
    (mX : γ → EuclideanSpace ℝ ιX) (mY : γ → EuclideanSpace ℝ ιY)
    (Cov : γ → Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ)
    (hκG_eq : ∀ᵐ z ∂(P.map Z), κG z = gaussianJointLaw (mX z) (mY z) (Cov z))
    (hMem : ∀ᵐ z ∂(P.map Z), MemLp id 2 (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z))
    (hCov : ∀ᵐ z ∂(P.map Z), (Cov z).PosDef)
    (hm : ∀ᵐ z ∂(P.map Z),
      ∫ x, x ∂((condDistrib (fun ω ↦ (X ω, Y ω)) Z P z).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) =
        jointVec (mX z) (mY z))
    (hcov : ∀ᵐ z ∂(P.map Z),
      TauCeti.covMatrix ((condDistrib (fun ω ↦ (X ω, Y ω)) Z P z).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) = Cov z)
    (hfin_kl : klDiv (P.map fun ω ↦ (Z ω, (X ω, Y ω))) ((P.map Z) ⊗ₘ κG) ≠ ∞)
    (hfin_mi : ∫⁻ z, mutualInfo (κG z) ∂(P.map Z) ≠ ∞)
    (hfinG : condMutualInfoRV XG YG ZG PG ≠ ∞)
    (hlintG_Z : ∫⁻ z, sampleCondMutualInfo XG YG ZG PG z ∂(P.map Z) ≠ ∞) :
    (condMutualInfoRV X Y Z P).toReal - (condMutualInfoRV XG YG ZG PG).toReal =
      ((klDiv (P.map fun ω ↦ (Z ω, (X ω, Y ω))) ((P.map Z) ⊗ₘ κG)).toReal -
        (klDiv ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P))
          ((P.map Z) ⊗ₘ (Kernel.fst κG ×ₖ Kernel.snd κG))).toReal) +
        (∫ z, ((mutualInfo (κG z)).toReal -
            (sampleCondMutualInfo XG YG ZG PG z).toReal) ∂(P.map Z)) +
        ((∫ z, (sampleCondMutualInfo XG YG ZG PG z).toReal ∂(P.map Z)) -
          (∫ z, (sampleCondMutualInfo XG YG ZG PG z).toReal ∂(PG.map ZG))) := by
  have hmi_κ_eq : (fun z ↦ mutualInfo (κG z)) =
      fun z ↦ klDiv (κG z) ((Kernel.fst κG ×ₖ Kernel.snd κG) z) := by
    funext z
    rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
    rfl
  have hmeas_miκ : Measurable fun z ↦ mutualInfo (κG z) := by
    rw [hmi_κ_eq]
    exact ProbabilityTheory.Kernel.measurable_klDiv κG (Kernel.fst κG ×ₖ Kernel.snd κG)
  have hint_κ : Integrable (fun z ↦ (mutualInfo (κG z)).toReal) (P.map Z) :=
    integrable_toReal_of_lintegral_ne_top hmeas_miκ.aemeasurable hfin_mi
  have hintG_Z : Integrable (fun z ↦ (sampleCondMutualInfo XG YG ZG PG z).toReal) (P.map Z) :=
    integrable_toReal_of_lintegral_ne_top measurable_sampleCondMutualInfo.aemeasurable hlintG_Z
  have hfinX : condMutualInfoRV X Y Z P ≠ ∞ := by
    have hprod_ae := condDistrib_fst_prod_snd_ae_eq hX hY hZ
    have hfib_le : ∀ᵐ z ∂(P.map Z),
        sampleCondMutualInfo X Y Z P z ≤
          klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z) (κG z) + mutualInfo (κG z) := by
      filter_upwards [hκG_eq, hMem, hCov, hm, hcov, hprod_ae] with
        z hzκ hzMem hzCov hzm hzcov hzprod
      have : IsProbabilityMeasure (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z) :=
        IsMarkovKernel.isProbabilityMeasure z
      have hpyth := ennreal_mutualInfo_add_klDiv_prod_eq hzMem (mX z) (mY z) hzCov hzm hzcov
      dsimp only at hpyth
      rw [← hzκ] at hpyth
      have hle : mutualInfo (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z) ≤
          klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z) (κG z) + mutualInfo (κG z) := by
        rw [← hpyth]
        exact le_self_add
      simpa [sampleCondMutualInfo_def] using hle
    have hlint_le : ∫⁻ z, sampleCondMutualInfo X Y Z P z ∂(P.map Z) ≤
        klDiv (P.map fun ω ↦ (Z ω, (X ω, Y ω))) ((P.map Z) ⊗ₘ κG) +
          ∫⁻ z, mutualInfo (κG z) ∂(P.map Z) := by
      have hmeas_kl : Measurable fun z ↦
          klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z) (κG z) :=
        ProbabilityTheory.Kernel.measurable_klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P) κG
      calc ∫⁻ z, sampleCondMutualInfo X Y Z P z ∂(P.map Z)
          ≤ ∫⁻ z, (klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z) (κG z) +
              mutualInfo (κG z)) ∂(P.map Z) := lintegral_mono_ae hfib_le
        _ = ∫⁻ z, klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z) (κG z) ∂(P.map Z) +
              ∫⁻ z, mutualInfo (κG z) ∂(P.map Z) := lintegral_add_left hmeas_kl _
        _ = klDiv (P.map fun ω ↦ (Z ω, (X ω, Y ω))) ((P.map Z) ⊗ₘ κG) +
              ∫⁻ z, mutualInfo (κG z) ∂(P.map Z) := by
            rw [← TauCeti.klDiv_compProd_right, compProd_map_condDistrib hZ (hX.prodMk hY)]
    rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hZ]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_kl, hfin_mi⟩) hlint_le
  have h1_lint : ∫⁻ z, sampleCondMutualInfo X Y Z P z ∂(P.map Z) ≠ ∞ := by
    rwa [← condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hZ]
  have hintX : Integrable (fun z ↦ (sampleCondMutualInfo X Y Z P z).toReal) (P.map Z) :=
    integrable_toReal_of_lintegral_ne_top measurable_sampleCondMutualInfo.aemeasurable h1_lint
  have hdec := condMutualInfo_gaussian_gap_integral_decomposition
    hX hY hZ hXG hYG hZG hfinX hfinG hlintG_Z
  have hkl := condMutualInfo_sub_kernel_eq_condKL_sub hX hY hZ κG mX mY Cov hκG_eq hMem hCov
    hm hcov hfin_kl hfin_mi
  have hsplit_int :
      (∫ z, ((sampleCondMutualInfo X Y Z P z).toReal -
          (sampleCondMutualInfo XG YG ZG PG z).toReal) ∂(P.map Z)) =
        (∫ z, ((sampleCondMutualInfo X Y Z P z).toReal -
            (mutualInfo (κG z)).toReal) ∂(P.map Z)) +
          (∫ z, ((mutualInfo (κG z)).toReal -
              (sampleCondMutualInfo XG YG ZG PG z).toReal) ∂(P.map Z)) := by
    rw [integral_sub hintX hintG_Z, integral_sub hintX hint_κ, integral_sub hint_κ hintG_Z]
    ring
  rw [hdec, hsplit_int, hkl]

/-- **Combined Appendix E conditional-KL and sharp half-TV gap bound** (`ISIT.tex:770-806`):
$|I(X; Y \mid Z) - I(X_G; Y_G \mid Z_G)| \le |\Delta_G^{\mathrm{fib}}| +
|\Delta_{\mathrm{match}}| + M \cdot \left(\frac{1}{2}\,\mathrm{tvDist}(P_Z, P_{Z_G})\right)$. -/
theorem abs_toReal_condMutualInfoRV_sub_le_condKL_add_half_tvDist
    {X : Ω → EuclideanSpace ℝ ιX} {Y : Ω → EuclideanSpace ℝ ιY} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {XG : ΩG → EuclideanSpace ℝ ιX} {YG : ΩG → EuclideanSpace ℝ ιY} {ZG : ΩG → γ}
    {PG : Measure ΩG} [IsProbabilityMeasure PG]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXG : AEMeasurable XG PG) (hYG : AEMeasurable YG PG) (hZG : AEMeasurable ZG PG)
    (κG : Kernel γ (EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY)) [IsMarkovKernel κG]
    (mX : γ → EuclideanSpace ℝ ιX) (mY : γ → EuclideanSpace ℝ ιY)
    (Cov : γ → Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ)
    (hκG_eq : ∀ᵐ z ∂(P.map Z), κG z = gaussianJointLaw (mX z) (mY z) (Cov z))
    (hMem : ∀ᵐ z ∂(P.map Z), MemLp id 2 (condDistrib (fun ω ↦ (X ω, Y ω)) Z P z))
    (hCov : ∀ᵐ z ∂(P.map Z), (Cov z).PosDef)
    (hm : ∀ᵐ z ∂(P.map Z),
      ∫ x, x ∂((condDistrib (fun ω ↦ (X ω, Y ω)) Z P z).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) =
        jointVec (mX z) (mY z))
    (hcov : ∀ᵐ z ∂(P.map Z),
      TauCeti.covMatrix ((condDistrib (fun ω ↦ (X ω, Y ω)) Z P z).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ιX) (κ := ιY)).symm) = Cov z)
    (hfin_kl : klDiv (P.map fun ω ↦ (Z ω, (X ω, Y ω))) ((P.map Z) ⊗ₘ κG) ≠ ∞)
    (hfin_mi : ∫⁻ z, mutualInfo (κG z) ∂(P.map Z) ≠ ∞)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, sampleCondMutualInfo XG YG ZG PG z ≤ ENNReal.ofReal M) :
    |(condMutualInfoRV X Y Z P).toReal - (condMutualInfoRV XG YG ZG PG).toReal| ≤
      |(klDiv (P.map fun ω ↦ (Z ω, (X ω, Y ω))) ((P.map Z) ⊗ₘ κG)).toReal -
        (klDiv ((P.map Z) ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P))
          ((P.map Z) ⊗ₘ (Kernel.fst κG ×ₖ Kernel.snd κG))).toReal| +
        |∫ z, ((mutualInfo (κG z)).toReal -
            (sampleCondMutualInfo XG YG ZG PG z).toReal) ∂(P.map Z)| +
        M * (2⁻¹ * tvDist (P.map Z) (PG.map ZG)) := by
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (PG.map ZG) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZG MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hfinG := condMutualInfoRV_ne_top_of_sample_le hXG hYG hZG hM
  have hlintG_Z := sampleCondMutualInfo_lintegral_ne_top_of_le (μ := P.map Z) hM
  have hM_real : ∀ z, (sampleCondMutualInfo XG YG ZG PG z).toReal ≤ M := fun z ↦
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM z)).trans_eq (ENNReal.toReal_ofReal hM0)
  rw [condMutualInfo_gaussian_gap_three_term_decomposition
    hX hY hZ hXG hYG hZG κG mX mY Cov hκG_eq hMem hCov hm hcov
    hfin_kl hfin_mi hfinG hlintG_Z]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
  exact condMutualInfo_gaussian_gap_half_tv_bound (P.map Z) (PG.map ZG)
    measurable_sampleCondMutualInfo.ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg) hM_real

end ConditionalKLGap

section AppendixECounterexample

/-- **Counterexample to the intermediate KL step in Appendix E (`ISIT.tex:795-796`)**:
the source derivation asserts that a difference of KL divergences
$D_{\mathrm{KL}}(P \Vert Q) - D_{\mathrm{KL}}(P' \Vert Q')$ equals
$D_{\mathrm{KL}}(P \Vert P') + D_{\mathrm{KL}}(Q \Vert Q')$.
Taking $P = P' = Q = \delta_{\mathrm{false}}$ and $Q' = \mathrm{Unif}(\mathrm{Bool})$ gives
$D_{\mathrm{KL}}(P \Vert Q) - D_{\mathrm{KL}}(P' \Vert Q') = -\log 2 < 0 < \log 2 =
D_{\mathrm{KL}}(P \Vert P') + D_{\mathrm{KL}}(Q \Vert Q')$. -/
theorem counterexample_klDiv_sub_ne_klDiv_add :
    ∃ (P Q P' Q' : Measure Bool),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsProbabilityMeasure P' ∧ IsProbabilityMeasure Q' ∧
      klDiv P Q ≠ ∞ ∧ klDiv P' Q' ≠ ∞ ∧ klDiv P P' ≠ ∞ ∧ klDiv Q Q' ≠ ∞ ∧
      (klDiv P Q).toReal - (klDiv P' Q').toReal ≠
        (klDiv P P').toReal + (klDiv Q Q').toReal := by
  let δ : Measure Bool := Measure.dirac false
  let u : Measure Bool := uniformBoolMeasure
  have hkl_du : klDiv δ u = ENNReal.ofReal (Real.log 2) := by
    have hac : δ ≪ u := by
      refine Measure.AbsolutelyContinuous.mk fun s hs hus ↦ ?_
      by_cases hf : false ∈ s
      · have hpos : 0 < u {false} := by
          simp [u, uniformBoolMeasure_def]
        have hle : u {false} ≤ u s := measure_mono (Set.singleton_subset_iff.mpr hf)
        rw [hus] at hle
        exact absurd hpos (not_lt.mpr hle)
      · simp [δ, Measure.dirac_apply' _ hs, hf]
    rw [klDiv_eq_lintegral_klFun]
    simp only [hac, ↓reduceIte]
    have htrue : (δ.rnDeriv u true).toReal = 0 := by
      have h1 : (∫⁻ x in ({true} : Set Bool), δ.rnDeriv u x ∂u) = δ {true} :=
        Measure.setLIntegral_rnDeriv hac {true}
      have h0 : δ {true} = 0 := by simp [δ]
      have hsing : (∫⁻ x in ({true} : Set Bool), δ.rnDeriv u x ∂u) =
          δ.rnDeriv u true * u {true} := by
        rw [lintegral_singleton]
      rw [h0, hsing] at h1
      have hu_pos : u {true} ≠ 0 := by simp [u, uniformBoolMeasure_def]
      have := (mul_eq_zero.mp h1).resolve_right hu_pos
      simp [this]
    have hu_false : u {false} = (2 : ℝ≥0∞)⁻¹ := by simp [u, uniformBoolMeasure_def]
    have hu_true : u {true} = (2 : ℝ≥0∞)⁻¹ := by simp [u, uniformBoolMeasure_def]
    have hrn_false : δ.rnDeriv u false = 2 := by
      have h1 : (∫⁻ x in ({false} : Set Bool), δ.rnDeriv u x ∂u) = δ {false} :=
        Measure.setLIntegral_rnDeriv hac {false}
      have hd1 : δ {false} = 1 := by simp [δ]
      rw [hd1, lintegral_singleton, hu_false] at h1
      have hmul := congrArg (· * (2 : ℝ≥0∞)) h1
      rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one,
        one_mul] at hmul
      exact hmul
    have hsum : ∫⁻ x, ENNReal.ofReal (klFun (δ.rnDeriv u x).toReal) ∂u =
        ENNReal.ofReal (klFun (δ.rnDeriv u false).toReal) * u {false} +
          ENNReal.ofReal (klFun (δ.rnDeriv u true).toReal) * u {true} := by
      rw [← lintegral_add_compl _ (MeasurableSet.singleton false)]
      have hcompl : ({false} : Set Bool)ᶜ = {true} := by ext b; cases b <;> simp
      rw [hcompl, lintegral_singleton, lintegral_singleton]
    rw [hsum, hrn_false, htrue, hu_false, hu_true]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2]
    have hkl2_nn : 0 ≤ klFun (2 : ℝ) := by
      have := klFun_nonneg (x := (2 : ℝ)) (by norm_num)
      exact this
    have hkl0_nn : 0 ≤ klFun (0 : ℝ) := by
      have := klFun_nonneg (x := (0 : ℝ)) le_rfl
      exact this
    have h2inv : ((2 : ℝ≥0∞)⁻¹) = ENNReal.ofReal (2⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h2inv, ← ENNReal.ofReal_mul hkl2_nn, ← ENNReal.ofReal_mul hkl0_nn,
      ← ENNReal.ofReal_add (mul_nonneg hkl2_nn (by norm_num)) (mul_nonneg hkl0_nn (by norm_num))]
    congr 1
    simp [klFun]
    ring
  refine ⟨δ, δ, δ, u, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [klDiv_self]
  · rw [hkl_du]; exact ENNReal.ofReal_ne_top
  · simp [klDiv_self]
  · rw [hkl_du]; exact ENNReal.ofReal_ne_top
  · simp only [klDiv_self, ENNReal.toReal_zero, hkl_du,
      ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    linarith [Real.log_pos one_lt_two]

end AppendixECounterexample

end AppendixEGaussianGap

end Papers.arxiv_2405_16463
