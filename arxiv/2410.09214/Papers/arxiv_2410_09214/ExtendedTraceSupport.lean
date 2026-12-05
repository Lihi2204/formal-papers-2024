module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxExtension
public import Papers.arxiv_2410_09214.NormalTraceSupport
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Extension of the Normal Trace to Arbitrary Subsets and Boundary Support

This module formalizes the first part of Section 10 ("Extension of the Normal Trace",
`main.tex` lines 4444–4552) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres,
*Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Lines 4450–4471, Definition 10.1 & Extended Balance Law (`\label{eq:extended_balance_law}`)**:
  `normalTraceW1Infty` (from `ProductRule.lean`) already implements Definition 10.1 on arbitrary
  Borel sets $E \subseteq \Omega$. Here we prove `normalTraceW1Infty_inter_self`,
  `normalTraceW1Infty_eq_of_eqOn_open`, `normalTraceW1Infty_w1pTopOfBoundedLipschitz_const`,
  `normalTraceW1Infty_w1pTopOfBoundedLipschitz_one`, `isExtendedDivMeasure_withDensityᵥ_id`,
  `divMeasure_withDensityᵥ_id`, `exists_extended_balance_law_missing_minus_counterexample`, and
  `exists_extended_balance_law_missing_minus_counterexample_dim_one`.
- **Lines 4493–4551, Remark 10.3 ($W^{1,\infty}(\Omega)$ boundary-distance decay criterion)**:
  `infEDist_frontier_le_of_isOpen_subset`, `frontierDist_le_of_isOpen_subset`,
  `parallelSet_subset_of_isOpen_subset`, `normalTraceW1Infty_eq_zero_of_frontier_eq_empty`,
  `normalTraceW1Infty_eq_zero_of_abs_le_frontierDist_near`,
  `normalTraceW1Infty_eq_zero_of_abs_le_mul_frontierDist`,
  `normalTraceW1Infty_eq_zero_of_abs_le_on_frontier_parallelSet`,
  `normalTraceW1Infty_eq_zero_of_frontierDist_lt`, and
  `normalTraceW1Infty_eq_zero_of_eqOn_zero_sdiff_parallelSet`.
- **Lines 4474–4535, Lemma 10.2 (`\label{lem:extended_flux_support}`) & $\overline{\Omega}$
  extension**: `uniformContinuousOn_of_isBoundedLipschitzOn`, `closureExtendBoundedLipschitz`,
  `existsUnique_continuousOn_closure_of_isBoundedLipschitzOn`,
  `tendsto_nhdsWithin_iff_closureExtendBoundedLipschitz_eq`,
  `normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_zero_of_tendsto_frontier`,
  `normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_zero_of_continuousOn_closure`, and
  `normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_zero_of_eq_zero_on_frontier`.
- **Lines 4482–4485, Extended boundary Lipschitz dual $N_U \in \mathrm{Lip}_{\mathrm{b}}(\partial
  U)^*$**: `extendedNormalTraceLipschitzDual`, `extendedNormalTraceLipschitzDual_restrict`,
  `extendedNormalTraceLipschitzDual_closureExtend`, `norm_extendedNormalTraceLipschitzDual_le`,
  `existsUnique_extendedNormalTraceLipschitzDual`,
  `extendedNormalTraceLipschitzDual_eq_normalTraceLipschitzDual`, and
  `extendedNormalTraceLipschitzDual_const_one`.

## Formalization notes

- **Equation (10.2) (`\label{eq:extended_balance_law}`, `main.tex` line 4468 of
  `arXiv:2410.09214v1`)**: Definition 10.1 (`main.tex` lines 4453–4456) defines
  $\langle \mathbf{F} \cdot \nu, \phi \rangle_{\partial E} := -\int_E \mathrm{d}\overline{\nabla\phi
  \cdot \mathbf{F}} - \int_E \phi\,\mathrm{d}(\mathrm{div}\,\mathbf{F})$ (interior unit normal,
  matching Eq. (2.22) `\label{eq:trace_balance_law}`). Since $\overline{\nabla\mathbf{1}_\Omega
  \cdot \mathbf{F}} = 0$, Definition 10.1 at $\phi = \mathbf{1}_\Omega$ gives $\langle \mathbf{F}
  \cdot \nu, \mathbf{1}_\Omega \rangle_{\partial U} = -(\mathrm{div}\,\mathbf{F})(U)$ for every
  $U \subseteq \Omega$ (`normalTraceW1Infty_w1pTopOne`,
  `normalTraceW1Infty_w1pTopOfBoundedLipschitz_one`). Equation (10.2) omits the minus sign and
  writes $+(\mathrm{div}\,\mathbf{F})(U)$, which fails on $\Omega = B_1(0) \subset \mathbb{R}^n$
  ($n \ge 1$) for $\mathbf{F}(x) = x$ with $\mathrm{div}\,\mathbf{F} = n\,\mathcal{L}^n
  \mathbin{\llcorner} \Omega$ and $U = \Omega$
  (`exists_extended_balance_law_missing_minus_counterexample`).
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace Topology
  Papers.arxiv_2410_09214

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Definition 10.1 consistency, extended balance law, and Eq. (10.2) counterexample -/

section ExtendedBalanceLaw
variable {n : ℕ}

private lemma signedMeasure_apply_eq_zero_of_variation_eq_zero {σ : SignM n}
    {E : Set (Euc (Fin n))} (h0 : σ.variation E = 0) : σ E = 0 :=
  eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <| (σ.eNorm_measure_le_variation E).trans_eq h0

private lemma signedMeasure_apply_sdiff_add {σ : SignM n} {A B : Set (Euc (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) : σ B + σ (A \ B) = σ A := by
  have heval (S : Set (Euc (Fin n))) : σ S = ∫ᵛ _ in S, (1 : ℝ) ∂[mulRR; σ] := by
    rw [VectorMeasure.setIntegral_const, mul_apply', one_mul]
  rw [heval B, heval (A \ B), heval A, ← VectorMeasure.integral_indicator hB,
    ← VectorMeasure.integral_indicator (hA.diff hB), ← VectorMeasure.integral_indicator hA,
    ← VectorMeasure.integral_fun_add
      ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator hB)
      ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator (hA.diff hB))]
  refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hxB : x ∈ B
  · simp [hxB, hBA hxB]
  · by_cases hxA : x ∈ A <;> simp [hxA, hxB]

/-- Because $\mathrm{div}(u\mathbf{F})$ is concentrated on $\Omega$, the extended normal trace on
any Borel set $E \subseteq \mathbb{R}^n$ depends only on $E \cap \Omega$. -/
theorem normalTraceW1Infty_inter_self (Ω : Opens (Euc (Fin n))) (F : VecM n)
    {E : Set (Euc (Fin n))} (hE : MeasurableSet E) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F (E ∩ (Ω : Set (Euc (Fin n)))) u = normalTraceW1Infty Ω F E u := by
  let σ : SignM n := divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω u) F)
  have hout : σ (E \ (Ω : Set (Euc (Fin n)))) = 0 :=
    signedMeasure_apply_eq_zero_of_variation_eq_zero <| measure_mono_null (fun _ hx ↦ hx.2)
      (isConcentratedOn_iff.mp (isConcentratedOn_divMeasure _ _))
  have hsdiff : E \ (E ∩ (Ω : Set (Euc (Fin n)))) = E \ (Ω : Set (Euc (Fin n))) := by
    ext x; exact ⟨fun h ↦ ⟨h.1, fun hx ↦ h.2 ⟨h.1, hx⟩⟩, fun h ↦ ⟨h.1, fun h' ↦ h.2 h'.2⟩⟩
  have hsum := signedMeasure_apply_sdiff_add (σ := σ) hE
    (hE.inter Ω.isOpen.measurableSet) inter_subset_left
  rw [hsdiff, hout, add_zero] at hsum
  rw [normalTraceW1Infty_def, normalTraceW1Infty_def]; exact congrArg Neg.neg hsum

/-- Open-set locality of Definition 10.1 on arbitrary sets $E \subseteq \Omega$: if $u_1, u_2 \in
W^{1,\infty}(\Omega)$ agree on an open set $O \subseteq \Omega$ containing $E$, then their normal
traces on $\partial E$ agree. -/
theorem normalTraceW1Infty_eq_of_eqOn_open (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {E O : Set (Euc (Fin n))}
    (hO : IsOpen O) (hEO : E ⊆ O) (hOΩ : O ⊆ (Ω : Set (Euc (Fin n))))
    {u₁ u₂ : TauCeti.W1p volume Ω ⊤} (heq : EqOn (w1pTopRep Ω u₁) (w1pTopRep Ω u₂) O) :
    normalTraceW1Infty Ω F E u₁ = normalTraceW1Infty Ω F E u₂ := by
  have hw0 : EqOn (w1pTopRep Ω (u₁ - u₂)) (fun _ ↦ 0) O := fun x hx ↦ by
    simp [w1pTopRep_sub, heq hx]
  have hanz0 : (anzellottiPairing Ω F (u₁ - u₂)) E = 0 :=
    signedMeasure_apply_eq_zero_of_variation_eq_zero <| measure_mono_null hEO <|
      variation_anzellottiPairing_open_eq_zero_of_eqOn_const Ω hF hO hOΩ hw0
  have hdiv0 : ∫ᵛ x in E, w1pTopRep Ω (u₁ - u₂) x ∂[mulRR; divMeasure Ω F] = 0 :=
    VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hxE ↦ hw0 (hEO hxE)
  have h0 : normalTraceW1Infty Ω F E (u₁ - u₂) = 0 := by
    rw [normalTraceW1Infty_eq_neg_integral_sub, hanz0, hdiv0]; ring
  linarith [normalTraceW1Infty_sub Ω hF E u₁ u₂, h0]

/-- Balance law for constant bounded Lipschitz multipliers on arbitrary subsets $U \subseteq
\Omega$: $\langle \mathbf{F} \cdot \nu, c\,\mathbf{1}_\Omega \rangle_{\partial U} =
-c\,(\mathrm{div}\,\mathbf{F})(U)$. -/
theorem normalTraceW1Infty_w1pTopOfBoundedLipschitz_const (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (U : Set (Euc (Fin n))) (c : ℝ) :
    normalTraceW1Infty Ω F U
        (w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_const (Ω : Set (Euc (Fin n))) c)) =
      -c * (divMeasure (Ω : Set (Euc (Fin n))) F) U := by
  have heq : w1pTopOfBoundedLipschitz Ω (φ := fun _ ↦ c)
      (isBoundedLipschitzOn_const (Ω : Set (Euc (Fin n))) c) = w1pTopConst Ω c :=
    w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]
  rw [heq, normalTraceW1Infty_w1pTopConst Ω hF U c]

/-- **Corrected Extended Balance Law (`\label{eq:extended_balance_law}`, `main.tex` line 4468)**:
for any $U \subseteq \Omega$, testing Definition 10.1 against $\mathbf{1}_\Omega \in
\mathrm{Lip}_{\mathrm{b}}(\Omega)$ yields $-(\mathrm{div}\,\mathbf{F})(U)$. -/
theorem normalTraceW1Infty_w1pTopOfBoundedLipschitz_one (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (U : Set (Euc (Fin n))) :
    normalTraceW1Infty Ω F U
        (w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_const (Ω : Set (Euc (Fin n))) 1)) =
      -(divMeasure (Ω : Set (Euc (Fin n))) F) U := by
  simpa using normalTraceW1Infty_w1pTopOfBoundedLipschitz_const Ω hF U 1

private lemma isConcentratedOn_restrict_withDensityᵥ_local {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set (Euc (Fin n))} (hΩ : MeasurableSet Ω)
    (f : Euc (Fin n) → E) : IsConcentratedOn ((volume.restrict Ω).withDensityᵥ f) Ω := by
  rw [isConcentratedOn_iff]
  refine nonpos_iff_eq_zero.mp <| (Measure.variation_withDensityᵥ_le _ _ _).trans ?_
  rw [withDensity_apply _ hΩ.compl, Measure.restrict_restrict hΩ.compl, compl_inter_self,
    setLIntegral_empty]

private lemma isExtendedDivMeasure_and_divMeasure_withDensityᵥ_id {Ω : Set (Euc (Fin n))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    IsExtendedDivMeasure Ω ((volume.restrict Ω).withDensityᵥ id) ∧
      divMeasure Ω ((volume.restrict Ω).withDensityᵥ id) =
        (volume.restrict Ω).withDensityᵥ (fun _ ↦ (n : ℝ)) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hint_id : IntegrableOn (id : Euc (Fin n) → Euc (Fin n)) Ω volume :=
    (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hbdd.measure_lt_top⟩
  have hint_const : Integrable (fun _ : Euc (Fin n) ↦ (n : ℝ)) (volume.restrict Ω) :=
    integrable_const (n : ℝ)
  refine isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ
    (isConcentratedOn_restrict_withDensityᵥ_local hΩ.measurableSet id)
    (isConcentratedOn_restrict_withDensityᵥ_local hΩ.measurableSet (fun _ ↦ (n : ℝ)))
    fun φ hφ hcφ hsφ ↦ ?_
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  rw [VectorMeasure.integral_withDensityᵥ mulRR hint_const
      (hφ.continuous.integrable_of_hasCompactSupport hcφ),
    integral_gradient_withDensityᵥ_eq hint_id hφ1 hcφ]
  have hts_grad : tsupport (gradient φ) ⊆ Ω :=
    (closure_minimal (fun _ hx ↦ by
      by_contra hx'; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hx']))
      (isClosed_tsupport φ)).trans hsφ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsφ hm)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hts_grad hm)]]
  let e : Fin n → Euc (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let proj : Fin n → Euc (Fin n) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  let g : Fin n → Euc (Fin n) → ℝ := fun i x ↦ φ x * proj i x
  have hfderiv_g (i : Fin n) (x : Euc (Fin n)) :
      fderiv ℝ (g i) x (e i) = (gradient φ x).ofLp i * x.ofLp i + φ x := by
    have hfd := ((hφ1.differentiable one_ne_zero x).hasFDerivAt.mul (proj i).hasFDerivAt).fderiv
    have happ := congrArg (fun L : Euc (Fin n) →L[ℝ] ℝ ↦ L (e i)) hfd
    have hgrad : fderiv ℝ φ x (e i) = (gradient φ x).ofLp i := by
      rw [← inner_gradient_left (f := φ) (x := x) (y := e i), PiLp.inner_apply]; simp [e]
    have he_proj : proj i (e i) = 1 := by simp [proj, e]
    change fderiv ℝ (g i) x (e i) = (φ x • proj i + proj i x • fderiv ℝ φ x) (e i) at happ
    simp only [add_apply, smul_apply, smul_eq_mul, hgrad, he_proj] at happ
    have happ' : fderiv ℝ (g i) x (e i) = φ x + proj i x * (gradient φ x).ofLp i := by
      simpa using happ
    change _ = φ x + x.ofLp i * (gradient φ x).ofLp i at happ'; linarith
  have hsum0 : ∑ i : Fin n, ∫ x, fderiv ℝ (g i) x (e i) = 0 := Finset.sum_eq_zero fun i _ ↦
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hφ1.mul (proj i).contDiff)
      hcφ.mul_right (e i)
  have hsum_int : ∀ s : Finset (Fin n),
      Integrable (fun x ↦ ∑ i ∈ s, fderiv ℝ (g i) x (e i)) volume ∧
        (∫ x, ∑ i ∈ s, fderiv ℝ (g i) x (e i)) = ∑ i ∈ s, ∫ x, fderiv ℝ (g i) x (e i) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      have ha := TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume)
        (hφ1.mul (proj a).contDiff) hcφ.mul_right (e a)
      simp_rw [Finset.sum_cons]; exact ⟨ha.add ih.1, by rw [integral_add ha ih.1, ih.2]⟩
  rw [← (hsum_int Finset.univ).2] at hsum0
  have hpoint (x : Euc (Fin n)) :
      (∑ i : Fin n, fderiv ℝ (g i) x (e i)) = ⟪gradient φ x, id x⟫ + φ x * (n : ℝ) := by
    simp_rw [hfderiv_g, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_comm (n : ℝ) (φ x), PiLp.inner_apply, id_eq, RCLike.inner_apply, conj_trivial,
      mul_comm (x.ofLp _) ((gradient φ x).ofLp _)]
  simp_rw [hpoint] at hsum0
  have hint1 : Integrable (fun x : Euc (Fin n) ↦ ⟪gradient φ x, id x⟫) volume :=
    (((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
      (hφ1.continuous_fderiv one_ne_zero)).inner continuous_id).integrable_of_hasCompactSupport
      (hcφ.isCompact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by
        by_contra hx'; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hx']))
        (isClosed_tsupport φ)))
  have hint2 : Integrable (fun x : Euc (Fin n) ↦ φ x * (n : ℝ)) volume :=
    (hφ.continuous.mul continuous_const).integrable_of_hasCompactSupport
      (hcφ.isCompact.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
  rw [integral_add hint1 hint2] at hsum0
  change ∫ x, mulRR (φ x) (n : ℝ) = -∫ x, ⟪gradient φ x, id x⟫
  simp only [mul_apply']; linarith

/-- On any bounded open set $\Omega \subseteq \mathbb{R}^n$, $\mathbf{F}(x) = x$ belongs to
$\mathcal{DM}^{\mathrm{ext}}(\Omega)$. -/
theorem isExtendedDivMeasure_withDensityᵥ_id {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) :
    IsExtendedDivMeasure Ω ((volume.restrict Ω).withDensityᵥ id) :=
  (isExtendedDivMeasure_and_divMeasure_withDensityᵥ_id hΩ hbdd).1

/-- On any bounded open set $\Omega \subseteq \mathbb{R}^n$, $\mathrm{div}\,x =
n\,\mathcal{L}^n \mathbin{\llcorner} \Omega$. -/
theorem divMeasure_withDensityᵥ_id {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) :
    divMeasure Ω ((volume.restrict Ω).withDensityᵥ id) =
      (volume.restrict Ω).withDensityᵥ (fun _ ↦ (n : ℝ)) :=
  (isExtendedDivMeasure_and_divMeasure_withDensityᵥ_id hΩ hbdd).2

/-- **Counterexample to the un-negated formula printed in Eq. (10.2)
(`\label{eq:extended_balance_law}`, `main.tex` line 4468)**: in every dimension $n \ge 1$, on
$\Omega = B_1(0) \subset \mathbb{R}^n$ with $U = \Omega$ and $\mathbf{F}(x) = x$,
$\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ satisfies $(\mathrm{div}\,\mathbf{F})(U) > 0$
and $\langle \mathbf{F} \cdot \nu, \mathbf{1}_\Omega \rangle_{\partial U} =
-(\mathrm{div}\,\mathbf{F})(U) \neq (\mathrm{div}\,\mathbf{F})(U)$. -/
theorem exists_extended_balance_law_missing_minus_counterexample (hn : 0 < n) :
    let Ω : Opens (Euc (Fin n)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ F : VecM n, IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F ∧
      0 < (divMeasure (Ω : Set (Euc (Fin n))) F) (Ω : Set (Euc (Fin n))) ∧
      normalTraceW1Infty Ω F (Ω : Set (Euc (Fin n))) (w1pTopOne Ω) =
        -(divMeasure (Ω : Set (Euc (Fin n))) F) (Ω : Set (Euc (Fin n))) ∧
      normalTraceW1Infty Ω F (Ω : Set (Euc (Fin n))) (w1pTopOne Ω) ≠
        (divMeasure (Ω : Set (Euc (Fin n))) F) (Ω : Set (Euc (Fin n))) := by
  let S : Set (Euc (Fin n)) := Metric.ball 0 1
  let Ω : Opens (Euc (Fin n)) := ⟨S, Metric.isOpen_ball⟩
  let F : VecM n := (volume.restrict S).withDensityᵥ id
  have hF : IsExtendedDivMeasure S F :=
    isExtendedDivMeasure_withDensityᵥ_id Metric.isOpen_ball Metric.isBounded_ball
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa [S, Measure.restrict_apply_univ] using
      measure_ball_lt_top (x := (0 : Euc (Fin n))) (r := 1)⟩
  have hdiv_pos : 0 < (divMeasure S F) S := by
    rw [divMeasure_withDensityᵥ_id Metric.isOpen_ball Metric.isBounded_ball,
      withDensityᵥ_apply (integrable_const (n : ℝ)) Metric.isOpen_ball.measurableSet,
      setIntegral_const, smul_eq_mul, measureReal_restrict_apply Metric.isOpen_ball.measurableSet,
      inter_self]
    exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne) (Nat.cast_pos.mpr hn)
  have hbal : normalTraceW1Infty Ω F S (w1pTopOne Ω) = -(divMeasure S F) S :=
    normalTraceW1Infty_w1pTopOne Ω hF S
  have hne : normalTraceW1Infty Ω F S (w1pTopOne Ω) ≠ (divMeasure S F) S := by
    rw [hbal]; exact ne_of_lt (by linarith)
  exact ⟨F, hF, hdiv_pos, hbal, hne⟩

/-- One-dimensional specialization of `exists_extended_balance_law_missing_minus_counterexample`
on $(-1, 1) \subset \mathbb{R}^1$. -/
theorem exists_extended_balance_law_missing_minus_counterexample_dim_one :
    let Ω : Opens (Euc (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ F : VecM 1, IsExtendedDivMeasure (Ω : Set (Euc (Fin 1))) F ∧
      normalTraceW1Infty Ω F (Ω : Set (Euc (Fin 1))) (w1pTopOne Ω) ≠
        (divMeasure (Ω : Set (Euc (Fin 1))) F) (Ω : Set (Euc (Fin 1))) := by
  obtain ⟨F, hF, -, -, hne⟩ :=
    exists_extended_balance_law_missing_minus_counterexample Nat.zero_lt_one
  exact ⟨F, hF, hne⟩

end ExtendedBalanceLaw

/-! ### 2. Boundary-distance monotonicity and $W^{1,\infty}(\Omega)$ decay criterion (Remark 10.3)
-/

section BoundaryDistanceDecay
variable {n : ℕ}

private lemma subset_of_isPreconnected_disjoint_frontier {U S : Set (Euc (Fin n))} (hU : IsOpen U)
    (hS : IsPreconnected S) {x : Euc (Fin n)} (hxS : x ∈ S) (hxU : x ∈ U)
    (hdisj : Disjoint S (frontier U)) : S ⊆ U := by
  intro w hwS; by_contra hwU
  have hcov : S ⊆ U ∪ (closure U)ᶜ := fun z hzS ↦ (em (z ∈ U)).elim Or.inl fun hzU ↦
    Or.inr fun hzcl ↦ disjoint_left.mp hdisj hzS ⟨hzcl, by rwa [hU.interior_eq]⟩
  have hw_compl : w ∈ (closure U)ᶜ := fun hwcl ↦
    disjoint_left.mp hdisj hwS ⟨hwcl, by rwa [hU.interior_eq]⟩
  obtain ⟨z, -, hzU, hz_compl⟩ :=
    hS U (closure U)ᶜ hU isClosed_closure.isOpen_compl hcov ⟨x, hxS, hxU⟩ ⟨w, hwS, hw_compl⟩
  exact hz_compl (subset_closure hzU)

/-- For nested open sets $U \subseteq \Omega \subseteq \mathbb{R}^n$ and $x \in U$,
$\mathrm{infEDist}(x, \partial U) \le \mathrm{infEDist}(x, \partial\Omega)$. -/
theorem infEDist_frontier_le_of_isOpen_subset {U Ω : Set (Euc (Fin n))} (hU : IsOpen U)
    (hΩ : IsOpen Ω) (hUΩ : U ⊆ Ω) {x : Euc (Fin n)} (hx : x ∈ U) :
    Metric.infEDist x (frontier U) ≤ Metric.infEDist x (frontier Ω) := by
  refine le_iInf₂ fun w hw ↦ ?_
  have hwU : w ∉ U := fun hwU ↦ hw.2 (hΩ.interior_eq.symm ▸ hUΩ hwU)
  have hnot_disj : ¬ Disjoint (segment ℝ x w) (frontier U) := fun hdisj ↦
    hwU (subset_of_isPreconnected_disjoint_frontier hU (convex_segment x w).isPreconnected
      (left_mem_segment ℝ x w) hx hdisj (right_mem_segment ℝ x w))
  obtain ⟨q, hq_seg, hq_fr⟩ := Set.not_disjoint_iff.mp hnot_disj
  rw [segment_eq_image] at hq_seg; obtain ⟨t, ht, rfl⟩ := hq_seg
  have hdist : dist x ((1 - t) • x + t • w) ≤ dist x w := by
    have hdiff : x - ((1 - t) • x + t • w) = t • (x - w) := by module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg ht.2
  exact (Metric.infEDist_le_edist_of_mem hq_fr).trans
    (by rw [edist_dist, edist_dist]; exact ENNReal.ofReal_le_ofReal hdist)

/-- For nested open sets $U \subseteq \Omega \subseteq \mathbb{R}^n$ with $\partial\Omega \neq
\emptyset$, $d_U(x) \le d_\Omega(x)$ for every $x \in \overline{U}$. -/
theorem frontierDist_le_of_isOpen_subset {U Ω : Set (Euc (Fin n))} (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hUΩ : U ⊆ Ω) (hfrΩ : (frontier Ω).Nonempty) {x : Euc (Fin n)} (hx : x ∈ closure U) :
    frontierDist U x ≤ frontierDist Ω x := by
  have honU : U ⊆ {y | frontierDist U y ≤ frontierDist Ω y} := fun y hy ↦ by
    rw [Set.mem_ofPred_eq, frontierDist_def, frontierDist_def, Metric.infDist, Metric.infDist]
    exact ENNReal.toReal_mono (Metric.infEDist_ne_top hfrΩ)
      (infEDist_frontier_le_of_isOpen_subset hU hΩ hUΩ hy)
  exact closure_minimal honU (isClosed_le (continuous_frontierDist U) (continuous_frontierDist Ω))
    hx

/-- For nested open sets $U \subseteq \Omega \subseteq \mathbb{R}^n$ and $0 \le \varepsilon$,
$U^\varepsilon \subseteq \Omega^\varepsilon$. -/
theorem parallelSet_subset_of_isOpen_subset {U Ω : Set (Euc (Fin n))} (hU : IsOpen U)
    (hΩ : IsOpen Ω) (hUΩ : U ⊆ Ω) {ε : ℝ} (hε : 0 ≤ ε) :
    parallelSet U ε ⊆ parallelSet Ω ε := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · simpa using hUΩ
  · rw [parallelSet_of_pos U hpos, parallelSet_of_pos Ω hpos]
    exact fun x ⟨hxU, hlt⟩ ↦
      ⟨hUΩ hxU, hlt.trans_le (infEDist_frontier_le_of_isOpen_subset hU hΩ hUΩ hxU)⟩

/-- When an open subset $U \subseteq \Omega$ in $\mathbb{R}^n$ has $\partial U = \emptyset$
($U = \emptyset$ or $U = \Omega = \mathbb{R}^n$), its normal trace vanishes identically on
$W^{1,\infty}(\Omega)$ by Lemma 2.10 (`divMeasure_apply_univ_eq_zero`). -/
theorem normalTraceW1Infty_eq_zero_of_frontier_eq_empty (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) (hfr : frontier U = ∅) (u : TauCeti.W1p volume Ω ⊤) :
    normalTraceW1Infty Ω F U u = 0 := by
  have hclopen : IsClopen U := ⟨by
    rw [← closure_subset_iff_isClosed]; intro x hxcl
    by_contra hxU; exact Set.eq_empty_iff_forall_notMem.mp hfr x ⟨hxcl, hU.interior_eq.symm ▸ hxU⟩,
    hU⟩
  rcases isClopen_iff.mp hclopen with rfl | rfl
  · exact normalTraceW1Infty_empty Ω F u
  · have hΩ_univ : (Ω : Set (Euc (Fin n))) = univ := Subset.antisymm (subset_univ _) hUΩ
    rw [normalTraceW1Infty_def, neg_eq_zero]
    exact divMeasure_apply_univ_eq_zero Ω.isOpen (isExtendedDivMeasure_w1pTop_smul Ω hF u)
      (hΩ_univ ▸ subset_univ _)

private lemma abs_max_sub_max_le_local (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  have h1 := le_abs_self (a - b); have h2 := neg_le_abs (a - b)
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;> rw [abs_le] <;> constructor <;> linarith

private lemma abs_min_sub_min_le_local (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have h1 := le_abs_self (a - b); have h2 := neg_le_abs (a - b)
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;> rw [abs_le] <;> constructor <;> linarith

private noncomputable def distCutoff (U : Set (Euc (Fin n))) (δ : ℝ) (x : Euc (Fin n)) : ℝ :=
  min 1 (max 0 ((frontierDist U x - δ) / δ))

private lemma distCutoff_mem_Icc (U : Set (Euc (Fin n))) (δ : ℝ) (x : Euc (Fin n)) :
    distCutoff U δ x ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma distCutoff_of_le {U : Set (Euc (Fin n))} {δ : ℝ} (hδ : 0 < δ) {x : Euc (Fin n)}
    (hx : frontierDist U x ≤ δ) : distCutoff U δ x = 0 := by
  simp [distCutoff, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le)]

private lemma distCutoff_of_two_mul_le {U : Set (Euc (Fin n))} {δ : ℝ} (hδ : 0 < δ)
    {x : Euc (Fin n)} (hx : 2 * δ ≤ frontierDist U x) : distCutoff U δ x = 1 := by
  have hge : 1 ≤ (frontierDist U x - δ) / δ := (one_le_div hδ).mpr (by linarith)
  simp [distCutoff, max_eq_right (zero_le_one.trans hge), min_eq_left hge]

private lemma lipschitzWith_distCutoff (U : Set (Euc (Fin n))) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal δ⁻¹) (distCutoff U δ) := by
  refine LipschitzWith.of_dist_le' fun x y ↦ ?_; rw [Real.dist_eq]
  refine ((abs_min_sub_min_le_local _ _ _).trans (abs_max_sub_max_le_local _ _ _)).trans ?_
  rw [show (frontierDist U x - δ) / δ - (frontierDist U y - δ) / δ =
      δ⁻¹ * (frontierDist U x - frontierDist U y) by ring,
    abs_mul, abs_of_pos (inv_pos.mpr hδ), ← Real.dist_eq]
  have hd := (lipschitzWith_frontierDist U).dist_le_mul x y; rw [NNReal.coe_one, one_mul] at hd
  exact mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hδ.le)

private lemma isBoundedLipschitzOn_distCutoff (S U : Set (Euc (Fin n))) {δ : ℝ} (hδ : 0 < δ) :
    IsBoundedLipschitzOn S (distCutoff U δ) :=
  isBoundedLipschitzOn_iff.mpr ⟨⟨1, fun x _ ↦ by
    rw [abs_of_nonneg (distCutoff_mem_Icc U δ x).1]; exact (distCutoff_mem_Icc U δ x).2⟩,
    ⟨Real.toNNReal δ⁻¹, (lipschitzWith_distCutoff U hδ).lipschitzOnWith⟩⟩

private noncomputable def radiusCutoff (n : ℕ) (δ : ℝ) (x : Euc (Fin n)) : ℝ :=
  min 1 (max 0 (2 - 2 * δ * ‖x‖))

private lemma radiusCutoff_mem_Icc (δ : ℝ) (x : Euc (Fin n)) :
    radiusCutoff n δ x ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma radiusCutoff_of_mul_le_one {δ : ℝ} {x : Euc (Fin n)} (hx : 2 * δ * ‖x‖ ≤ 1) :
    radiusCutoff n δ x = 1 := by
  have hge : 1 ≤ 2 - 2 * δ * ‖x‖ := by linarith
  simp [radiusCutoff, max_eq_right (zero_le_one.trans hge), min_eq_left hge]

private lemma radiusCutoff_of_inv_le {δ : ℝ} (hδ : 0 < δ) {x : Euc (Fin n)} (hx : δ⁻¹ ≤ ‖x‖) :
    radiusCutoff n δ x = 0 := by
  have h1 : 1 ≤ δ * ‖x‖ := (inv_le_iff_one_le_mul₀' hδ).mp hx
  simp [radiusCutoff, max_eq_left (show 2 - 2 * δ * ‖x‖ ≤ 0 by linarith)]

private lemma lipschitzWith_radiusCutoff (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (2 * δ)) (radiusCutoff n δ) := by
  refine LipschitzWith.of_dist_le' fun x y ↦ ?_; rw [Real.dist_eq]
  refine ((abs_min_sub_min_le_local _ _ _).trans (abs_max_sub_max_le_local _ _ _)).trans ?_
  rw [show (2 - 2 * δ * ‖x‖) - (2 - 2 * δ * ‖y‖) = (2 * δ) * (‖y‖ - ‖x‖) by ring,
    abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le x y).trans_eq (dist_eq_norm x y).symm)
    (by positivity)

private lemma isBoundedLipschitzOn_radiusCutoff (S : Set (Euc (Fin n))) {δ : ℝ} (hδ : 0 < δ) :
    IsBoundedLipschitzOn S (radiusCutoff n δ) :=
  isBoundedLipschitzOn_iff.mpr ⟨⟨1, fun x _ ↦ by
    rw [abs_of_nonneg (radiusCutoff_mem_Icc δ x).1]; exact (radiusCutoff_mem_Icc δ x).2⟩,
    ⟨Real.toNNReal (2 * δ), (lipschitzWith_radiusCutoff n hδ).lipschitzOnWith⟩⟩

private lemma setIntegral_mulRR_congr_eqOn {σ : SignM n} {E : Set (Euc (Fin n))}
    (hE : MeasurableSet E) {f g : Euc (Fin n) → ℝ} (hfg : EqOn f g E) :
    ∫ᵛ x in E, f x ∂[mulRR; σ] = ∫ᵛ x in E, g x ∂[mulRR; σ] := by
  rw [← VectorMeasure.integral_indicator hE, ← VectorMeasure.integral_indicator hE]
  exact VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ E <;> simp [hx, hfg.eq_of_mem])

private lemma normalTraceW1Infty_cutoff_mul_eq_zero (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) (hfr : (frontier U).Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (u : TauCeti.W1p volume Ω ⊤) :
    let uχ := w1pTopOfBoundedLipschitz Ω (φ := radiusCutoff n δ)
      (isBoundedLipschitzOn_radiusCutoff (Ω : Set (Euc (Fin n))) hδ)
    let ud := w1pTopOfBoundedLipschitz Ω (φ := distCutoff U δ)
      (isBoundedLipschitzOn_distCutoff (Ω : Set (Euc (Fin n))) U hδ)
    normalTraceW1Infty Ω F U (w1pTopMul Ω (w1pTopMul Ω uχ ud) u) = 0 := by
  intro uχ ud
  let w := w1pTopMul Ω (w1pTopMul Ω uχ ud) u
  let V : Set (Euc (Fin n)) := U ∩ exhaustionDomain (Ω : Set (Euc (Fin n))) (δ / 2)
  have hV_open : IsOpen V := hU.inter (isOpen_exhaustionDomain Ω.isOpen (δ / 2))
  have hVΩ : IsCompactlyContained V (Ω : Set (Euc (Fin n))) :=
    (isCompactlyContained_exhaustionDomain Ω.isOpen (half_pos hδ)).mono_left inter_subset_right
  let O : Set (Euc (Fin n)) :=
    (Ω : Set (Euc (Fin n))) ∩ ({z | δ⁻¹ < ‖z‖} ∪ {z | frontierDist U z < δ})
  have hO_open : IsOpen O := Ω.isOpen.inter ((isOpen_lt continuous_const continuous_norm).union
    (isOpen_lt (continuous_frontierDist U) continuous_const))
  have hw_zero_on_O : EqOn (w1pTopRep Ω w) (fun _ ↦ 0) O := fun z hz ↦ by
    rw [show w = w1pTopMul Ω (w1pTopMul Ω uχ ud) u from rfl, w1pTopRep_w1pTopMul,
      w1pTopRep_w1pTopMul, Pi.mul_apply, Pi.mul_apply,
      w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ hz.1,
      w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω _ hz.1]
    rcases hz.2 with hnorm | hdist
    · simp [radiusCutoff_of_inv_le hδ hnorm.le]
    · simp [distCutoff_of_le hδ hdist.le]
  have h_not_exh {x : Euc (Fin n)} (hxU : x ∈ U)
      (hx_not : x ∉ exhaustionDomain (Ω : Set (Euc (Fin n))) (δ / 2)) : x ∈ O := by
    refine ⟨hUΩ hxU, ?_⟩
    by_cases hball : x ∈ Metric.ball (0 : Euc (Fin n)) (δ / 2)⁻¹
    · have hnot_parU : x ∉ parallelSet U (δ / 2) := fun hpU ↦ hx_not
        ((mem_exhaustionDomain).mpr
          ⟨hball, parallelSet_subset_of_isOpen_subset hU Ω.isOpen hUΩ (half_pos hδ).le hpU⟩)
      rw [parallelSet_eq_setOf_frontierDist_gt (half_pos hδ) hfr] at hnot_parU
      exact Or.inr ((not_lt.mp fun hgt ↦ hnot_parU ⟨hxU, hgt⟩).trans_lt (by linarith))
    · rw [mem_ball_zero_iff, not_lt, inv_div] at hball
      exact Or.inl ((one_div δ).symm.trans_lt
        ((div_lt_div_of_pos_right one_lt_two hδ).trans_le hball))
  have hfrV_sub_O : frontier V ⊆ O := fun x hxfr ↦ by
    have hxΩ : x ∈ (Ω : Set (Euc (Fin n))) := hVΩ.closure_subset hxfr.1
    have hx_notV : x ∉ V := fun hxV ↦ hxfr.2 (hV_open.interior_eq.symm ▸ hxV)
    by_cases hxU : x ∈ U
    · exact h_not_exh hxU fun hexh ↦ hx_notV ⟨hxU, hexh⟩
    · have hx_frU : x ∈ frontier U :=
        ⟨closure_mono inter_subset_left hxfr.1, fun hxU' ↦ hxU (hU.interior_eq ▸ hxU')⟩
      have hd0 : frontierDist U x = 0 :=
        (frontierDist_def U x).trans (Metric.infDist_zero_of_mem hx_frU)
      exact ⟨hxΩ, Or.inr (show frontierDist U x < δ by rw [hd0]; exact hδ)⟩
  have hdisj : Disjoint (tsupport (w1pTopRep Ω w)) (frontier V) := by
    rw [disjoint_right]; intro x hxfr hxts; refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hxts
    filter_upwards [hO_open.mem_nhds (hfrV_sub_O hxfr)] with z hz using hw_zero_on_O hz
  have hV_tr0 := normalTraceW1Infty_eq_zero_of_disjoint_tsupport_frontier Ω hF
    hV_open.measurableSet hVΩ hdisj
  have hUV_tr0 : normalTraceW1Infty Ω F (U \ V) w = 0 := by
    have hUV_sub : U \ V ⊆ O := fun x hx ↦ h_not_exh hx.1 fun hexh ↦ hx.2 ⟨hx.1, hexh⟩
    have heq0 := normalTraceW1Infty_eq_of_eqOn_open Ω hF (u₂ := 0) hO_open hUV_sub
      inter_subset_left fun z hz ↦ (hw_zero_on_O hz).trans (by simp)
    rw [heq0, normalTraceW1Infty_zero_right]
  have hsum := signedMeasure_apply_sdiff_add
    (σ := divMeasure (Ω : Set (Euc (Fin n))) (smulVectorMeasure (w1pTopRep Ω w) F))
    hU.measurableSet hV_open.measurableSet inter_subset_left
  rw [normalTraceW1Infty_def] at hV_tr0 hUV_tr0 ⊢; linarith

/-- **Local boundary-distance decay criterion on $W^{1,\infty}(\Omega)$ (Remark 10.3,
`main.tex` lines 4493–4551)**: if $U \subseteq \Omega$ is open and $|u(x)| \le C\,d_U(x)$ on
$\{x \in U : d_U(x) \le \delta_0\}$ for some $\delta_0 > 0$ and $C \in \mathbb{R}$, then
$\langle \mathbf{F} \cdot \nu, u \rangle_{\partial U} = 0$. -/
theorem normalTraceW1Infty_eq_zero_of_abs_le_frontierDist_near (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {u : TauCeti.W1p volume Ω ⊤}
    {δ₀ C : ℝ} (hδ₀ : 0 < δ₀)
    (hdec : ∀ x ∈ U, frontierDist U x ≤ δ₀ → |w1pTopRep Ω u x| ≤ C * frontierDist U x) :
    normalTraceW1Infty Ω F U u = 0 := by
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · exact normalTraceW1Infty_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ hfr_emp u
  let C' : ℝ := max C 0
  have hdec' {x : Euc (Fin n)} (hxU : x ∈ U) (hxd : frontierDist U x ≤ δ₀) :
      |w1pTopRep Ω u x| ≤ C' * frontierDist U x :=
    (hdec x hxU hxd).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (by rw [frontierDist_def]; exact infDist_nonneg))
  let A : ℝ → Set (Euc (Fin n)) := fun δ ↦ {x | δ ≤ frontierDist U x ∧ frontierDist U x ≤ 2 * δ}
  have hA_meas (δ : ℝ) : MeasurableSet (A δ) :=
    (isClosed_le continuous_const (continuous_frontierDist U)).measurableSet.inter
      (isClosed_le (continuous_frontierDist U) continuous_const).measurableSet
  have h_step {δ : ℝ} (hδ : 0 < δ) (h2δ_le : 2 * δ ≤ δ₀) :
      |(∫ᵛ x in U, (radiusCutoff n δ x * distCutoff U δ x * w1pTopRep Ω u x)
          ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) F]) +
        (∫ᵛ x in U, (radiusCutoff n δ x * distCutoff U δ x) ∂[mulRR; anzellottiPairing Ω F u])| ≤
        2 * C' * (F.variation (U ∩ A δ)).toReal +
          2 * δ * ‖TauCeti.W1p.value u‖ * F.variation.real univ := by
    let hχ_bl := isBoundedLipschitzOn_radiusCutoff (Ω : Set (Euc (Fin n))) hδ
    let hd_bl := isBoundedLipschitzOn_distCutoff (Ω : Set (Euc (Fin n))) U hδ
    let uχ := w1pTopOfBoundedLipschitz Ω hχ_bl; let ud := w1pTopOfBoundedLipschitz Ω hd_bl
    let uψ := w1pTopMul Ω uχ ud
    have htr0 := normalTraceW1Infty_cutoff_mul_eq_zero Ω hF hU hUΩ hfr hδ u
    change normalTraceW1Infty Ω F U (w1pTopMul Ω uψ u) = 0 at htr0
    rw [normalTraceW1Infty_eq_neg_integral_sub, anzellottiPairing_w1pTopMul Ω hF uψ u,
      anzellottiPairing_w1pTopMul Ω hF uχ ud,
      signedSmul_add_right (integrable_w1pTopRep _ Ω u) (integrable_w1pTopRep _ Ω u)
        (integrable_w1pTopRep _ Ω u),
      signedSmul_signedSmul (integrable_w1pTopRep _ Ω uχ),
      signedSmul_signedSmul (integrable_w1pTopRep _ Ω ud),
      ← w1pTopRep_w1pTopMul Ω u uχ, ← w1pTopRep_w1pTopMul Ω u ud, add_apply, add_apply,
      signedSmul_apply (integrable_w1pTopRep _ Ω uψ),
      signedSmul_apply (integrable_w1pTopRep _ Ω (w1pTopMul Ω u uχ)),
      signedSmul_apply (integrable_w1pTopRep _ Ω (w1pTopMul Ω u ud))] at htr0
    have hind_ψ : EqOn (w1pTopRep Ω uψ) (fun x ↦ radiusCutoff n δ x * distCutoff U δ x) U :=
      fun x hxU ↦ by
        rw [w1pTopRep_w1pTopMul, Pi.mul_apply,
          w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hχ_bl (hUΩ hxU),
          w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hd_bl (hUΩ hxU)]
    have h_div_eq := setIntegral_mulRR_congr_eqOn (σ := divMeasure (Ω : Set _) F) hU.measurableSet
      (f := w1pTopRep Ω (w1pTopMul Ω uψ u))
      (g := fun x ↦ radiusCutoff n δ x * distCutoff U δ x * w1pTopRep Ω u x) fun x hxU ↦ by
        rw [w1pTopRep_w1pTopMul, Pi.mul_apply, hind_ψ hxU]
    have h_anz_eq := setIntegral_mulRR_congr_eqOn (σ := anzellottiPairing Ω F u) hU.measurableSet
      hind_ψ
    rw [show (∫ᵛ x in U, (radiusCutoff n δ x * distCutoff U δ x * w1pTopRep Ω u x)
          ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) F]) +
        (∫ᵛ x in U, (radiusCutoff n δ x * distCutoff U δ x) ∂[mulRR; anzellottiPairing Ω F u]) =
        -(∫ᵛ x in U, w1pTopRep Ω (w1pTopMul Ω u uχ) x ∂[mulRR; anzellottiPairing Ω F ud]) -
          ∫ᵛ x in U, w1pTopRep Ω (w1pTopMul Ω u ud) x ∂[mulRR; anzellottiPairing Ω F uχ] by
      linarith [htr0, h_div_eq, h_anz_eq], sub_eq_add_neg, ← neg_add, abs_neg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · let σd := (anzellottiPairing Ω F ud).restrict U
      have hV₁ := variation_anzellottiPairing_open_eq_zero_of_eqOn_const Ω hF
        (Ω.isOpen.inter (isOpen_lt (continuous_frontierDist U) continuous_const))
        inter_subset_left (u := ud) (c := 0) fun _ hx ↦
          (w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hd_bl hx.1).trans
            (distCutoff_of_le hδ hx.2.le)
      have hV₂ := variation_anzellottiPairing_open_eq_zero_of_eqOn_const Ω hF
        (Ω.isOpen.inter (isOpen_lt continuous_const (continuous_frontierDist U)))
        inter_subset_left (u := ud) (c := 1) fun _ hx ↦
          (w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hd_bl hx.1).trans
            (distCutoff_of_two_mul_le hδ hx.2.le)
      have hA_compl : (anzellottiPairing Ω F ud).variation (A δ)ᶜ = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (measure_union_null hV₁ hV₂)
          (isConcentratedOn_iff.mp (isConcentratedOn_anzellottiPairing Ω F ud)))
        exact (em (x ∈ Ω)).elim
          (fun hxΩ ↦ Or.inl (if h1 : frontierDist U x < δ then Or.inl ⟨hxΩ, h1⟩
            else Or.inr ⟨hxΩ, lt_of_not_ge fun h2 ↦ hx ⟨not_lt.mp h1, h2⟩⟩)) Or.inr
      have hUA_compl : σd.variation (U ∩ A δ)ᶜ = 0 := by
        rw [VectorMeasure.variation_restrict hU.measurableSet,
          Measure.restrict_apply (hU.measurableSet.inter (hA_meas δ)).compl]
        exact measure_mono_null
          (show (U ∩ A δ)ᶜ ∩ U ⊆ (A δ)ᶜ from fun _ ⟨hx_not, hxU⟩ hxA ↦ hx_not ⟨hxU, hxA⟩) hA_compl
      have hσd_univ : σd.variation.real univ ≤ δ⁻¹ * (F.variation (U ∩ A δ)).toReal := by
        have h1 : σd.variation univ = (anzellottiPairing Ω F ud).variation (U ∩ A δ) := by
          rw [← union_compl_self (U ∩ A δ),
            measure_union disjoint_compl_right (hU.measurableSet.inter (hA_meas δ)).compl,
            hUA_compl, add_zero, VectorMeasure.variation_restrict hU.measurableSet,
            Measure.restrict_apply (hU.measurableSet.inter (hA_meas δ)),
            inter_eq_self_of_subset_left inter_subset_left]
        have hgrad_le : ‖TauCeti.W1p.gradient ud‖ ≤ δ⁻¹ :=
          (norm_gradient_w1pTopOfBoundedLipschitz_le Ω hd_bl
            (lipschitzWith_distCutoff U hδ).lipschitzOnWith).trans_eq
            (Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le))
        have h2 : (anzellottiPairing Ω F ud).variation (U ∩ A δ) ≤
            ENNReal.ofReal δ⁻¹ * F.variation (U ∩ A δ) := by
          refine ((variation_anzellottiPairing_le Ω hF ud) (U ∩ A δ)).trans ?_
          rw [smul_apply, smul_eq_mul]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hgrad_le) _
        rw [Measure.real_def, h1]
        have h3 := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top F.variation _)) h2
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hδ.le)] at h3
      have hae_bd : ∀ᵐ x ∂σd.variation, ‖w1pTopRep Ω (w1pTopMul Ω u uχ) x‖ ≤ 2 * C' * δ := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hUA_compl] with x hx
        obtain ⟨hxU, hxA⟩ := not_not.mp hx
        rw [w1pTopRep_w1pTopMul, Pi.mul_apply, Real.norm_eq_abs, abs_mul,
          w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hχ_bl (hUΩ hxU),
          abs_of_nonneg (radiusCutoff_mem_Icc δ x).1]
        refine (mul_le_of_le_one_right (abs_nonneg _) (radiusCutoff_mem_Icc δ x).2).trans
          ((hdec' hxU (hxA.2.trans h2δ_le)).trans ?_)
        have hle_mul : C' * frontierDist U x ≤ C' * (2 * δ) :=
          mul_le_mul_of_nonneg_left hxA.2 (le_max_right C 0)
        linarith
      rw [← Real.norm_eq_abs]
      calc ‖∫ᵛ x, w1pTopRep Ω (w1pTopMul Ω u uχ) x ∂[mulRR; σd]‖
          ≤ (2 * C' * δ) * ‖mulRR‖ * σd.variation.real univ :=
            VectorMeasure.norm_integral_le_of_norm_le_const hae_bd
        _ ≤ (2 * C' * δ) * (δ⁻¹ * (F.variation (U ∩ A δ)).toReal) :=
            mul_le_mul (mul_le_of_le_one_right (by positivity) (by simp))
              hσd_univ measureReal_nonneg (by positivity)
        _ = 2 * C' * (F.variation (U ∩ A δ)).toReal := by
            have hδ0' : δ ≠ 0 := hδ.ne'; field_simp [hδ0']
    · let σχ := (anzellottiPairing Ω F uχ).restrict U
      have hgrad_χ : ‖TauCeti.W1p.gradient uχ‖ ≤ 2 * δ :=
        (norm_gradient_w1pTopOfBoundedLipschitz_le Ω hχ_bl
          (lipschitzWith_radiusCutoff n hδ).lipschitzOnWith).trans_eq
          (Real.coe_toNNReal _ (by positivity))
      have hσχ_univ : σχ.variation.real univ ≤ (2 * δ) * F.variation.real univ := by
        have h1 : σχ.variation univ ≤ ENNReal.ofReal (2 * δ) * F.variation univ := by
          refine (((VectorMeasure.variation_restrict_le (μ := anzellottiPairing Ω F uχ)
            (s := U)) univ).trans (Measure.restrict_le_self univ)).trans ?_
          refine ((variation_anzellottiPairing_le Ω hF uχ) univ).trans ?_
          rw [smul_apply, smul_eq_mul]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hgrad_χ) _
        rw [Measure.real_def, Measure.real_def]
        have h2 := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top F.variation univ)) h1
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
      have hae_bdχ : ∀ᵐ x ∂σχ.variation,
          ‖w1pTopRep Ω (w1pTopMul Ω u ud) x‖ ≤ ‖TauCeti.W1p.value u‖ :=
        ae_of_all _ fun x ↦ by
          rw [w1pTopRep_w1pTopMul, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
          have hd_le1 : |w1pTopRep Ω ud x| ≤ 1 := by
            by_cases hxΩ : x ∈ Ω
            · rw [w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hd_bl hxΩ,
                abs_of_nonneg (distCutoff_mem_Icc U δ x).1]; exact (distCutoff_mem_Icc U δ x).2
            · rw [w1pTopRep_of_notMem Ω ud hxΩ, abs_zero]; exact zero_le_one
          exact (mul_le_of_le_one_right (abs_nonneg _) hd_le1).trans (abs_w1pTopRep_le Ω u x)
      rw [← Real.norm_eq_abs]
      calc ‖∫ᵛ x, w1pTopRep Ω (w1pTopMul Ω u ud) x ∂[mulRR; σχ]‖
          ≤ ‖TauCeti.W1p.value u‖ * ‖mulRR‖ * σχ.variation.real univ :=
            VectorMeasure.norm_integral_le_of_norm_le_const hae_bdχ
        _ ≤ ‖TauCeti.W1p.value u‖ * ((2 * δ) * F.variation.real univ) :=
            mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (by simp))
              hσχ_univ measureReal_nonneg (norm_nonneg _)
        _ = 2 * δ * ‖TauCeti.W1p.value u‖ * F.variation.real univ := by ring
  let δseq : ℕ → ℝ := fun k ↦ (δ₀ / 2) / ((k : ℝ) + 1)
  have hδseq_pos (k : ℕ) : 0 < δseq k := div_pos (half_pos hδ₀) (by positivity)
  have h2δseq_le (k : ℕ) : 2 * δseq k ≤ δ₀ := by
    have := div_le_self (half_pos hδ₀).le (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      (1 : ℝ) ≤ (k : ℝ) + 1)
    dsimp [δseq]; linarith
  have hδseq_tend : Tendsto δseq atTop (𝓝 0) := by
    simpa [δseq, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ₀ / 2)
  have h2δseq_tend : Tendsto (fun k ↦ 2 * δseq k) atTop (𝓝 0) := by
    simpa using hδseq_tend.const_mul 2
  have hψ_tend {x : Euc (Fin n)} (hxU : x ∈ U) :
      Tendsto (fun k ↦ radiusCutoff n (δseq k) x * distCutoff U (δseq k) x) atTop (𝓝 1) := by
    have hev_d := h2δseq_tend.eventually (Iic_mem_nhds (frontierDist_pos_of_mem_open hU hfr hxU))
    have hev_χ : ∀ᶠ k in atTop, 2 * δseq k * ‖x‖ ≤ 1 :=
      (by simpa using h2δseq_tend.mul_const ‖x‖ : Tendsto (fun k ↦ 2 * δseq k * ‖x‖) atTop
        (𝓝 0)).eventually (Iic_mem_nhds zero_lt_one)
    refine tendsto_const_nhds.congr' ((hev_d.and hev_χ).mono fun k ⟨hkd, hkχ⟩ ↦ ?_)
    dsimp only
    rw [radiusCutoff_of_mul_le_one hkχ, distCutoff_of_two_mul_le (hδseq_pos k) hkd, mul_one]
  have hae_mem_U (σ : SignM n) : ∀ᵐ x ∂(σ.restrict U).variation, x ∈ U := by
    rw [VectorMeasure.variation_restrict hU.measurableSet]; exact ae_restrict_mem hU.measurableSet
  have ht_div : Tendsto
      (fun k ↦ ∫ᵛ x in U, (radiusCutoff n (δseq k) x * distCutoff U (δseq k) x * w1pTopRep Ω u x)
        ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) F])
      atTop (𝓝 (∫ᵛ x in U, w1pTopRep Ω u x ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) F])) := by
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖TauCeti.W1p.value u‖)
      (fun k ↦ (((lipschitzWith_radiusCutoff n (hδseq_pos k)).continuous.measurable.mul
        (lipschitzWith_distCutoff U (hδseq_pos k)).continuous.measurable).mul
        (measurable_w1pTopRep Ω u)).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ fun x ↦ ?_)
      ((hae_mem_U _).mono fun x hxU ↦ by simpa [one_mul] using (hψ_tend hxU).mul tendsto_const_nhds)
    have hχ01 := radiusCutoff_mem_Icc (δseq k) x; have hd01 := distCutoff_mem_Icc U (δseq k) x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hχ01.1, abs_of_nonneg hd01.1]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right hχ01.1 hd01.2).trans hχ01.2)).trans (abs_w1pTopRep_le Ω u x)
  have ht_anz : Tendsto
      (fun k ↦ ∫ᵛ x in U, (radiusCutoff n (δseq k) x * distCutoff U (δseq k) x)
        ∂[mulRR; anzellottiPairing Ω F u])
      atTop (𝓝 ((anzellottiPairing Ω F u) U)) := by
    have hrhs : (anzellottiPairing Ω F u) U =
        ∫ᵛ _ in U, (1 : ℝ) ∂[mulRR; anzellottiPairing Ω F u] := by
      rw [VectorMeasure.setIntegral_const, mul_apply', one_mul]
    rw [hrhs]
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((lipschitzWith_radiusCutoff n (hδseq_pos k)).continuous.mul
        (lipschitzWith_distCutoff U (hδseq_pos k)).continuous).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ ae_of_all _ fun x ↦ ?_)
      ((hae_mem_U _).mono fun _ hxU ↦ hψ_tend hxU)
    have hχ01 := radiusCutoff_mem_Icc (δseq k) x; have hd01 := distCutoff_mem_Icc U (δseq k) x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ01.1, abs_of_nonneg hd01.1]
    exact (mul_le_of_le_one_right hχ01.1 hd01.2).trans hχ01.2
  have ht_UA : Tendsto (fun k ↦ (F.variation (U ∩ A (δseq k))).toReal) atTop (𝓝 0) := by
    let B : ℕ → Set (Euc (Fin n)) := fun k ↦ U ∩ {x | frontierDist U x ≤ 2 * δseq k}
    have hB_meas (k : ℕ) : MeasurableSet (B k) := hU.measurableSet.inter
      (isClosed_le (continuous_frontierDist U) continuous_const).measurableSet
    have hB_anti : Antitone B := fun _ _ hk _ ⟨hxU, hxle⟩ ↦ ⟨hxU, hxle.trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (half_pos hδ₀).le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)) zero_le_two)⟩
    have hB_inter : ⋂ k : ℕ, B k = ∅ := by
      ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      by_cases hxU : x ∈ U
      · obtain ⟨k, hk⟩ :=
          (h2δseq_tend.eventually (Iio_mem_nhds (frontierDist_pos_of_mem_open hU hfr hxU))).exists
        exact ⟨k, fun hBk ↦ (mem_Iio.mp hk).not_ge hBk.2⟩
      · exact ⟨0, fun hB0 ↦ hxU hB0.1⟩
    have htB_enn : Tendsto (fun k ↦ F.variation (B k)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := F.variation)
        (fun k ↦ (hB_meas k).nullMeasurableSet) hB_anti ⟨0, measure_ne_top F.variation (B 0)⟩
      rwa [hB_inter, measure_empty] at h
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun k ↦ ENNReal.toReal_mono (measure_ne_top F.variation (B k))
        (measure_mono fun _ ⟨hxU, hxA⟩ ↦ ⟨hxU, hxA.2⟩))
      (ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htB_enn)
  have ht_rhs0 : Tendsto (fun k ↦ 2 * C' * (F.variation (U ∩ A (δseq k))).toReal +
        2 * δseq k * ‖TauCeti.W1p.value u‖ * F.variation.real univ) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k ↦ 2 * C' * (F.variation (U ∩ A (δseq k))).toReal) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht_UA.const_mul (2 * C')
    have ht2 : Tendsto (fun k ↦ 2 * δseq k * ‖TauCeti.W1p.value u‖ * F.variation.real univ)
        atTop (𝓝 0) := by
      simpa using (h2δseq_tend.mul_const ‖TauCeti.W1p.value u‖).mul_const (F.variation.real univ)
    simpa only [add_zero] using ht1.add ht2
  have ht_zero : Tendsto
      (fun k ↦ (∫ᵛ x in U, (radiusCutoff n (δseq k) x * distCutoff U (δseq k) x * w1pTopRep Ω u x)
          ∂[mulRR; divMeasure (Ω : Set (Euc (Fin n))) F]) +
        (∫ᵛ x in U, (radiusCutoff n (δseq k) x * distCutoff U (δseq k) x)
          ∂[mulRR; anzellottiPairing Ω F u])) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [sub_zero, Real.norm_eq_abs]; exact h_step (hδseq_pos k) (h2δseq_le k))
      ht_rhs0
  have hsum0 := tendsto_nhds_unique (ht_div.add ht_anz) ht_zero
  rw [normalTraceW1Infty_eq_neg_integral_sub]; linarith

/-- **Remark 10.3 (Boundary-distance decay criterion on $W^{1,\infty}(\Omega)$, `main.tex`
lines 4537–4551)**: if $U \subseteq \Omega$ is open and $|u(x)| \le C\,d_U(x)$ for all $x \in U$,
then $\langle \mathbf{F} \cdot \nu, u \rangle_{\partial U} = 0$. -/
theorem normalTraceW1Infty_eq_zero_of_abs_le_mul_frontierDist (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {u : TauCeti.W1p volume Ω ⊤} {C : ℝ}
    (hdec : ∀ x ∈ U, |w1pTopRep Ω u x| ≤ C * frontierDist U x) :
    normalTraceW1Infty Ω F U u = 0 :=
  normalTraceW1Infty_eq_zero_of_abs_le_frontierDist_near Ω hF hU hUΩ zero_lt_one
    fun x hxU _ ↦ hdec x hxU

/-- **Remark 10.3 (Parallel-set boundary formulation, `main.tex` lines 4546–4550)**: if $U
\subseteq \Omega$ is open and $|u(x)| \le C\,\delta$ on $\partial(U^\delta)$ for every $\delta > 0$,
then $\langle \mathbf{F} \cdot \nu, u \rangle_{\partial U} = 0$. -/
theorem normalTraceW1Infty_eq_zero_of_abs_le_on_frontier_parallelSet (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {u : TauCeti.W1p volume Ω ⊤} {C : ℝ}
    (hdec : ∀ δ > 0, ∀ x ∈ frontier (parallelSet U δ), |w1pTopRep Ω u x| ≤ C * δ) :
    normalTraceW1Infty Ω F U u = 0 := by
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · exact normalTraceW1Infty_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ hfr_emp u
  refine normalTraceW1Infty_eq_zero_of_abs_le_mul_frontierDist Ω hF hU hUΩ (C := C) fun x hxU ↦ ?_
  let r : ℝ := frontierDist U x
  have hr_pos : 0 < r := frontierDist_pos_of_mem_open hU hfr hxU
  obtain ⟨z, hz_fr, hdist_xz⟩ := isClosed_frontier.exists_infDist_eq_dist hfr x
  have hxz : dist x z = r := hdist_xz.symm.trans (frontierDist_def U x).symm
  have hball_sub_U : Metric.ball x r ⊆ U := by
    refine subset_of_isPreconnected_disjoint_frontier hU (convex_ball x r).isPreconnected
      (mem_ball_self hr_pos) hxU (disjoint_left.mpr fun q hq_ball hq_fr ↦ ?_)
    have hle := (frontierDist_def U x).trans_le (Metric.infDist_le_dist_of_mem hq_fr)
    rw [mem_ball, dist_comm] at hq_ball; exact hle.not_gt hq_ball
  let γ : ℝ → Euc (Fin n) := fun t ↦ (1 - t) • x + t • z
  have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hγ_mem_U {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : γ t ∈ U := by
    refine hball_sub_U (mem_ball.mpr ?_)
    have hdiff : γ t - x = t • (z - x) := by dsimp [γ]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, dist_comm, hxz]
    nlinarith
  have hγ_dist {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : frontierDist U (γ t) = (1 - t) * r := by
    have hdiff_z : γ t - z = (1 - t) • (x - z) := by dsimp [γ]; module
    have hdiff_x : x - γ t = t • (x - z) := by dsimp [γ]; module
    have hle : frontierDist U (γ t) ≤ (1 - t) * r := by
      have h1 := (frontierDist_def U (γ t)).trans_le (Metric.infDist_le_dist_of_mem hz_fr)
      rwa [dist_eq_norm, hdiff_z, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
        ← dist_eq_norm, hxz] at h1
    have hge : (1 - t) * r ≤ frontierDist U (γ t) := by
      have h1 := (lipschitzWith_frontierDist U).dist_le_mul x (γ t)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      have hdx : dist x (γ t) = t * r := by
        rw [dist_eq_norm, hdiff_x, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, hxz]
      have h2 : r - frontierDist U (γ t) ≤ dist x (γ t) :=
        (le_abs_self (frontierDist U x - frontierDist U (γ t))).trans h1
      linarith
    exact le_antisymm hle hge
  have hγ_fr {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : γ t ∈ frontier (parallelSet U ((1 - t) * r)) := by
    have hδ_pos : 0 < (1 - t) * r := mul_pos (sub_pos.mpr ht.2) hr_pos
    have hnot_int : γ t ∉ interior (parallelSet U ((1 - t) * r)) := by
      rw [(isOpen_parallelSet hU _).interior_eq, parallelSet_eq_setOf_frontierDist_gt hδ_pos hfr]
      intro ⟨_, hgt⟩; exact hgt.ne (hγ_dist ht.1.le ht.2.le).symm
    have hcl : γ t ∈ closure (parallelSet U ((1 - t) * r)) := by
      refine mem_closure_of_tendsto (f := γ) (b := 𝓝[<] t)
        (hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      rw [parallelSet_eq_setOf_frontierDist_gt hδ_pos hfr]
      refine ⟨hγ_mem_U hs.1.le (hs.2.trans ht.2), ?_⟩
      rw [hγ_dist hs.1.le (hs.2.trans ht.2).le]
      exact mul_lt_mul_of_pos_right (by linarith [hs.2]) hr_pos
    exact ⟨hcl, hnot_int⟩
  have ht_lhs : Tendsto (fun t ↦ |w1pTopRep Ω u (γ t)|) (𝓝[>] 0) (𝓝 |w1pTopRep Ω u x|) := by
    have hγ0 : γ 0 = x := by simp [γ]
    have hcont := (continuousOn_w1pTopRep Ω u).continuousAt (Ω.isOpen.mem_nhds (hUΩ hxU))
    exact (hcont.abs.tendsto.comp (hγ0 ▸ hγ_cont.continuousAt.tendsto)).mono_left
      nhdsWithin_le_nhds
  have ht_rhs : Tendsto (fun t : ℝ ↦ C * ((1 - t) * r)) (𝓝[>] 0) (𝓝 (C * r)) := by
    have hcont : Continuous fun t : ℝ ↦ C * ((1 - t) * r) :=
      continuous_const.mul ((continuous_const.sub continuous_id).mul continuous_const)
    have h0 : C * ((1 - (0 : ℝ)) * r) = C * r := by ring
    exact (h0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦
      hdec ((1 - s) * r) (mul_pos (sub_pos.mpr hs.2) hr_pos) (γ s) (hγ_fr hs))

/-- Vanishing of `normalTraceW1Infty` when $u \in W^{1,\infty}(\Omega)$ vanishes on $\{x \in U :
d_U(x) < r\}$ for some $r > 0$. -/
theorem normalTraceW1Infty_eq_zero_of_frontierDist_lt (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {u : TauCeti.W1p volume Ω ⊤} {r : ℝ} (hr : 0 < r)
    (hu0 : ∀ x ∈ U, frontierDist U x < r → w1pTopRep Ω u x = 0) :
    normalTraceW1Infty Ω F U u = 0 := by
  refine normalTraceW1Infty_eq_zero_of_abs_le_mul_frontierDist Ω hF hU hUΩ
    (C := ‖TauCeti.W1p.value u‖ / r) fun x hxU ↦ ?_
  by_cases hlt : frontierDist U x < r
  · rw [hu0 x hxU hlt, abs_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg _) hr.le)
      (by rw [frontierDist_def]; exact infDist_nonneg)
  · calc |w1pTopRep Ω u x| ≤ ‖TauCeti.W1p.value u‖ := abs_w1pTopRep_le Ω u x
      _ = (‖TauCeti.W1p.value u‖ / r) * r := (div_mul_cancel₀ _ hr.ne').symm
      _ ≤ (‖TauCeti.W1p.value u‖ / r) * frontierDist U x :=
          mul_le_mul_of_nonneg_left (not_lt.mp hlt) (div_nonneg (norm_nonneg _) hr.le)

/-- Vanishing of `normalTraceW1Infty` when $u \in W^{1,\infty}(\Omega)$ vanishes on $U \setminus
U^r$ for some $r > 0$. -/
theorem normalTraceW1Infty_eq_zero_of_eqOn_zero_sdiff_parallelSet (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {u : TauCeti.W1p volume Ω ⊤} {r : ℝ}
    (hr : 0 < r) (hu0 : ∀ x ∈ U \ parallelSet U r, w1pTopRep Ω u x = 0) :
    normalTraceW1Infty Ω F U u = 0 := by
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · exact normalTraceW1Infty_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ hfr_emp u
  refine normalTraceW1Infty_eq_zero_of_frontierDist_lt Ω hF hU hUΩ hr fun x hxU hlt ↦
    hu0 x ⟨hxU, ?_⟩
  rw [parallelSet_eq_setOf_frontierDist_gt hr hfr]; exact fun ⟨_, hgt⟩ ↦ hlt.not_gt hgt

end BoundaryDistanceDecay

/-! ### 3. Unique $\overline{\Omega}$ extension of $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ & Lemma 10.2
-/

section LemmaExtendedFluxSupport
variable {n : ℕ}

/-- Every $\phi \in \mathrm{Lip}_{\mathrm{b}}(S)$ is uniformly continuous on $S$. -/
theorem uniformContinuousOn_of_isBoundedLipschitzOn {S : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn S φ) : UniformContinuousOn φ S :=
  hφ.exists_lipschitzOnWith.choose_spec.uniformContinuousOn

/-- Canonical bounded Lipschitz extension of $\phi \in \mathrm{Lip}_{\mathrm{b}}(S)$ to
$\mathbb{R}^n$ (and hence to $\overline{S}$), preserving bound and Lipschitz constant (`main.tex`
lines 4489–4491). -/
noncomputable def closureExtendBoundedLipschitz (S : Set (Euc (Fin n))) (φ : Euc (Fin n) → ℝ)
    (hφ : IsBoundedLipschitzOn S φ) : Euc (Fin n) → ℝ :=
  extendBoundedLipschitz (restrictBoundedLipschitz S φ hφ)

theorem closureExtendBoundedLipschitz_def (S : Set (Euc (Fin n))) (φ : Euc (Fin n) → ℝ)
    (hφ : IsBoundedLipschitzOn S φ) :
    closureExtendBoundedLipschitz S φ hφ =
      extendBoundedLipschitz (restrictBoundedLipschitz S φ hφ) := (rfl)

@[simp] theorem closureExtendBoundedLipschitz_of_mem {S : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn S φ) {x : Euc (Fin n)} (hx : x ∈ S) :
    closureExtendBoundedLipschitz S φ hφ x = φ x := by
  rw [closureExtendBoundedLipschitz_def,
    extendBoundedLipschitz_eq_on (restrictBoundedLipschitz S φ hφ) ⟨x, hx⟩,
    restrictBoundedLipschitz_apply]

theorem lipschitzWith_closureExtendBoundedLipschitz {S : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn S φ) :
    LipschitzWith (restrictBoundedLipschitz S φ hφ).lipConst
      (closureExtendBoundedLipschitz S φ hφ) :=
  lipschitzWith_extendBoundedLipschitz (restrictBoundedLipschitz S φ hφ)

theorem abs_closureExtendBoundedLipschitz_le {S : Set (Euc (Fin n))} {φ : Euc (Fin n) → ℝ}
    (hφ : IsBoundedLipschitzOn S φ) (x : Euc (Fin n)) :
    |closureExtendBoundedLipschitz S φ hφ x| ≤ ‖(restrictBoundedLipschitz S φ hφ).toBCF‖ :=
  abs_extendBoundedLipschitz_le (restrictBoundedLipschitz S φ hφ) x

theorem isBoundedLipschitzOn_closureExtendBoundedLipschitz (T S : Set (Euc (Fin n)))
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn S φ) :
    IsBoundedLipschitzOn T (closureExtendBoundedLipschitz S φ hφ) :=
  isBoundedLipschitzOn_extendBoundedLipschitz T (restrictBoundedLipschitz S φ hφ)

/-- **Existence and uniqueness on $\overline{S}$ of the continuous bounded-Lipschitz extension** of
$\phi \in \mathrm{Lip}_{\mathrm{b}}(S)$ (`main.tex` lines 4489–4491). -/
theorem existsUnique_continuousOn_closure_of_isBoundedLipschitzOn {S : Set (Euc (Fin n))}
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn S φ) :
    ∃ ψ : Euc (Fin n) → ℝ, IsBoundedLipschitzOn (closure S) ψ ∧ EqOn ψ φ S ∧
      (∀ x ∈ closure S, |ψ x| ≤ ‖(restrictBoundedLipschitz S φ hφ).toBCF‖) ∧
      LipschitzOnWith (restrictBoundedLipschitz S φ hφ).lipConst ψ (closure S) ∧
      ∀ ψ' : Euc (Fin n) → ℝ, ContinuousOn ψ' (closure S) → EqOn ψ' φ S →
        EqOn ψ' ψ (closure S) := by
  refine ⟨closureExtendBoundedLipschitz S φ hφ,
    isBoundedLipschitzOn_closureExtendBoundedLipschitz (closure S) S hφ,
    fun _ hx ↦ closureExtendBoundedLipschitz_of_mem hφ hx,
    fun x _ ↦ abs_closureExtendBoundedLipschitz_le hφ x,
    (lipschitzWith_closureExtendBoundedLipschitz hφ).lipschitzOnWith,
    fun ψ' hψ'_cont hψ'_eq ↦ Set.EqOn.of_subset_closure
      (hψ'_eq.trans fun _ hx ↦ (closureExtendBoundedLipschitz_of_mem hφ hx).symm)
      hψ'_cont (lipschitzWith_closureExtendBoundedLipschitz hφ).continuous.continuousOn
      subset_closure subset_rfl⟩

/-- At every point $x \in \overline{S}$, `closureExtendBoundedLipschitz` captures the unique limit
of $\phi \in \mathrm{Lip}_{\mathrm{b}}(S)$ along $\mathcal{N}[S]\,x$. -/
theorem tendsto_nhdsWithin_iff_closureExtendBoundedLipschitz_eq {S : Set (Euc (Fin n))}
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn S φ) {x : Euc (Fin n)} (hx : x ∈ closure S)
    {y : ℝ} :
    Tendsto φ (𝓝[S] x) (𝓝 y) ↔ closureExtendBoundedLipschitz S φ hφ x = y := by
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht_ext : Tendsto φ (𝓝[S] x) (𝓝 (closureExtendBoundedLipschitz S φ hφ x)) :=
    (((lipschitzWith_closureExtendBoundedLipschitz hφ).continuous.continuousAt
      (x := x)).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun z hz ↦ closureExtendBoundedLipschitz_of_mem hφ hz)
  exact ⟨fun ht ↦ tendsto_nhds_unique ht_ext ht, fun h ↦ h ▸ ht_ext⟩

/-- **Lemma 10.2 (`\label{lem:extended_flux_support}`, intrinsic form, `main.tex` lines
4474–4535)**: if $U \subseteq \Omega$ is open and $\phi \in \mathrm{Lip}_{\mathrm{b}}(\Omega)$
satisfies $\lim_{y \to x,\, y \in \Omega} \phi(y) = 0$ for every $x \in \partial U$, then
$\langle \mathbf{F} \cdot \nu, \phi \rangle_{\partial U} = 0$. -/
theorem normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_zero_of_tendsto_frontier
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n))))
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ)
    (h0 : ∀ x ∈ frontier U, Tendsto φ (𝓝[(Ω : Set (Euc (Fin n)))] x) (𝓝 0)) :
    normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω hφ) = 0 := by
  rcases (frontier U).eq_empty_or_nonempty with hfr_emp | hfr
  · exact normalTraceW1Infty_eq_zero_of_frontier_eq_empty Ω hF hU hUΩ hfr_emp _
  have hfr_clΩ : frontier U ⊆ closure (Ω : Set (Euc (Fin n))) :=
    frontier_subset_closure.trans (closure_mono hUΩ)
  have hψ0 : ∀ y ∈ frontier U,
      closureExtendBoundedLipschitz (Ω : Set (Euc (Fin n))) φ hφ y = 0 := fun y hy ↦
    (tendsto_nhdsWithin_iff_closureExtendBoundedLipschitz_eq hφ (hfr_clΩ hy)).mp (h0 y hy)
  refine normalTraceW1Infty_eq_zero_of_abs_le_mul_frontierDist Ω hF hU hUΩ
    (C := (restrictBoundedLipschitz (Ω : Set (Euc (Fin n))) φ hφ).lipConst) fun x hxU ↦ ?_
  obtain ⟨y, hy_fr, hdist_eq⟩ := isClosed_frontier.exists_infDist_eq_dist hfr x
  rw [w1pTopRep_w1pTopOfBoundedLipschitz_of_mem Ω hφ (hUΩ hxU),
    ← closureExtendBoundedLipschitz_of_mem hφ (hUΩ hxU)]
  have hd := (lipschitzWith_closureExtendBoundedLipschitz hφ).dist_le_mul x y
  rwa [Real.dist_eq, hψ0 y hy_fr, sub_zero, ← hdist_eq, ← frontierDist_def] at hd

/-- **Lemma 10.2 (`\label{lem:extended_flux_support}`, continuous-on-$\overline{\Omega}$ form)**:
if $U \subseteq \Omega$ is open and $\phi \in \mathrm{Lip}_{\mathrm{b}}(\Omega)$ is continuous on
$\overline{\Omega}$ and vanishes on $\partial U$, then $\langle \mathbf{F} \cdot \nu, \phi
\rangle_{\partial U} = 0$. -/
theorem normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_zero_of_continuousOn_closure
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n))))
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ)
    (hcont : ContinuousOn φ (closure (Ω : Set (Euc (Fin n)))))
    (h0 : ∀ x ∈ frontier U, φ x = 0) :
    normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω hφ) = 0 :=
  normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_zero_of_tendsto_frontier Ω hF hU hUΩ hφ
    fun x hx ↦ by
      rw [← h0 x hx]
      exact (hcont x ((frontier_subset_closure.trans (closure_mono hUΩ)) hx)).mono subset_closure

/-- **Lemma 10.2 (`\label{lem:extended_flux_support}`, bounded-Lipschitz-on-$\overline{\Omega}$
form)**: if $U \subseteq \Omega$ is open and $\phi \in \mathrm{Lip}_{\mathrm{b}}(\overline{\Omega})$
vanishes on $\partial U$, then $\langle \mathbf{F} \cdot \nu, \phi \rangle_{\partial U} = 0$. -/
theorem normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_zero_of_eq_zero_on_frontier
    (Ω : Opens (Euc (Fin n))) {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F)
    {U : Set (Euc (Fin n))} (hU : IsOpen U) (hUΩ : U ⊆ (Ω : Set (Euc (Fin n))))
    {φ : Euc (Fin n) → ℝ} (hφ : IsBoundedLipschitzOn (closure (Ω : Set (Euc (Fin n)))) φ)
    (h0 : ∀ x ∈ frontier U, φ x = 0) :
    normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω (hφ.mono subset_closure)) = 0 :=
  normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_zero_of_continuousOn_closure Ω hF hU hUΩ
    (hφ.mono subset_closure) hφ.continuousOn h0

end LemmaExtendedFluxSupport

/-! ### 4. Extended boundary Lipschitz dual functional
$N_U \in \mathrm{Lip}_{\mathrm{b}}(\partial U)^*$ -/

section ExtendedNormalTraceDual
variable {n : ℕ}

private lemma normalTraceW1Infty_eq_of_eqOn_frontier_closure (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) {φ₁ φ₂ : Euc (Fin n) → ℝ}
    (hφ₁ : IsBoundedLipschitzOn (closure (Ω : Set (Euc (Fin n)))) φ₁)
    (hφ₂ : IsBoundedLipschitzOn (closure (Ω : Set (Euc (Fin n)))) φ₂)
    (heq : EqOn φ₁ φ₂ (frontier U)) :
    normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω (hφ₁.mono subset_closure)) =
      normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω (hφ₂.mono subset_closure)) := by
  have hsub_zero := normalTraceW1Infty_w1pTopOfBoundedLipschitz_eq_zero_of_eq_zero_on_frontier
    Ω hF hU hUΩ (hφ₁.sub hφ₂) fun x hx ↦ by simp [heq hx]
  have hsub_w1p : w1pTopOfBoundedLipschitz Ω ((hφ₁.sub hφ₂).mono subset_closure) =
      w1pTopOfBoundedLipschitz Ω (hφ₁.mono subset_closure) -
        w1pTopOfBoundedLipschitz Ω (hφ₂.mono subset_closure) :=
    w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]
  rw [hsub_w1p, normalTraceW1Infty_sub Ω hF] at hsub_zero; linarith

/-- **Extended boundary Lipschitz dual functional $N_U \in \mathrm{Lip}_{\mathrm{b}}(\partial U)^*$
(`main.tex` lines 4482–4485)**: for any open subset $U \subseteq \Omega$ (not necessarily
$U \Subset \Omega$), the normal trace on $\partial U$ induces a continuous linear functional on
`BoundedLipschitzOn (frontier U)`. -/
noncomputable def extendedNormalTraceLipschitzDual (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) : BoundedLipschitzOn (frontier U) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun φ₀ ↦ normalTraceW1Infty Ω F U
        (w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀))
      map_add' := fun φ₀ ψ₀ ↦ by
        let h₁ := isBoundedLipschitzOn_extendBoundedLipschitz (closure (Ω : Set _)) φ₀
        let h₂ := isBoundedLipschitzOn_extendBoundedLipschitz (closure (Ω : Set _)) ψ₀
        have heq := normalTraceW1Infty_eq_of_eqOn_frontier_closure Ω hF hU hUΩ
          (isBoundedLipschitzOn_extendBoundedLipschitz (closure (Ω : Set _)) (φ₀ + ψ₀))
          (h₁.add h₂) fun x hx ↦ by
            have e1 := extendBoundedLipschitz_eq_on (φ₀ + ψ₀) ⟨x, hx⟩
            have e2 := extendBoundedLipschitz_eq_on φ₀ ⟨x, hx⟩
            have e3 := extendBoundedLipschitz_eq_on ψ₀ ⟨x, hx⟩
            simp only [Pi.add_apply] at e1 e2 e3 ⊢; rw [e1, e2, e3]; rfl
        have hadd_eq : w1pTopOfBoundedLipschitz Ω ((h₁.add h₂).mono subset_closure) =
            w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀) +
              w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_extendBoundedLipschitz Ω ψ₀) :=
          w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]
        have hlhs_eq : w1pTopOfBoundedLipschitz Ω
              ((isBoundedLipschitzOn_extendBoundedLipschitz (closure (Ω : Set _)) (φ₀ + ψ₀)).mono
                subset_closure) =
            w1pTopOfBoundedLipschitz Ω
              (isBoundedLipschitzOn_extendBoundedLipschitz Ω (φ₀ + ψ₀)) :=
          w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]
        rw [← hlhs_eq, heq, hadd_eq, normalTraceW1Infty_add Ω hF]
      map_smul' := fun c φ₀ ↦ by
        let h₁ := isBoundedLipschitzOn_extendBoundedLipschitz (closure (Ω : Set _)) φ₀
        have heq := normalTraceW1Infty_eq_of_eqOn_frontier_closure Ω hF hU hUΩ
          (isBoundedLipschitzOn_extendBoundedLipschitz (closure (Ω : Set _)) (c • φ₀))
          (h₁.const_smul c) fun x hx ↦ by
            have e1 := extendBoundedLipschitz_eq_on (c • φ₀) ⟨x, hx⟩
            have e2 := extendBoundedLipschitz_eq_on φ₀ ⟨x, hx⟩
            simp only [Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢; rw [e1, e2]; rfl
        have hsmul_eq : w1pTopOfBoundedLipschitz Ω ((h₁.const_smul c).mono subset_closure) =
            c • w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀) :=
          w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]
        have hlhs_eq : w1pTopOfBoundedLipschitz Ω
              ((isBoundedLipschitzOn_extendBoundedLipschitz (closure (Ω : Set _)) (c • φ₀)).mono
                subset_closure) =
            w1pTopOfBoundedLipschitz Ω
              (isBoundedLipschitzOn_extendBoundedLipschitz Ω (c • φ₀)) :=
          w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]
        rw [← hlhs_eq, heq, hsmul_eq, normalTraceW1Infty_smul]; simp }
    (extDivMeasureNorm (Ω : Set (Euc (Fin n))) F) fun φ₀ ↦ by
      let h₁ := isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀
      let u := w1pTopOfBoundedLipschitz Ω h₁
      have hval : ‖TauCeti.W1p.value u‖ ≤ ‖φ₀.toBCF‖ := norm_value_w1pTopOfBoundedLipschitz_le Ω h₁
        (norm_nonneg _) fun x _ ↦ abs_extendBoundedLipschitz_le φ₀ x
      have hgrad : ‖TauCeti.W1p.gradient u‖ ≤ φ₀.lipConst :=
        norm_gradient_w1pTopOfBoundedLipschitz_le Ω h₁
          (lipschitzWith_extendBoundedLipschitz φ₀).lipschitzOnWith
      rw [Real.norm_eq_abs]; refine (abs_normalTraceW1Infty_le_add Ω hF U u).trans ?_
      rw [BoundedLipschitzOn.norm_def, extDivMeasureNorm_def]
      have hc : 0 ≤ (F.variation (Ω : Set _)).toReal := ENNReal.toReal_nonneg
      have hd : 0 ≤ ((divMeasure (Ω : Set _) F).variation (Ω : Set _)).toReal :=
        ENNReal.toReal_nonneg
      nlinarith [norm_nonneg φ₀.toBCF, φ₀.lipConst.coe_nonneg,
        mul_le_mul_of_nonneg_right hval hd, mul_le_mul_of_nonneg_right hgrad hc]

theorem extendedNormalTraceLipschitzDual_apply (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) (φ₀ : BoundedLipschitzOn (frontier U)) :
    extendedNormalTraceLipschitzDual Ω hF hU hUΩ φ₀ = normalTraceW1Infty Ω F U
      (w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀)) := (rfl)

/-- Restriction identity $N_U(\phi|_{\partial U}) = \langle \mathbf{F} \cdot \nu, \phi
\rangle_{\partial U}$ for any $\phi \in \mathrm{Lip}_{\mathrm{b}}(\overline{\Omega})$ and open
$U \subseteq \Omega$. -/
@[simp] theorem extendedNormalTraceLipschitzDual_restrict (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) (φ : Euc (Fin n) → ℝ)
    (hφ : IsBoundedLipschitzOn (closure (Ω : Set (Euc (Fin n)))) φ) :
    extendedNormalTraceLipschitzDual Ω hF hU hUΩ
        (restrictBoundedLipschitz (frontier U) φ
          (hφ.mono (frontier_subset_closure.trans (closure_mono hUΩ)))) =
      normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω (hφ.mono subset_closure)) := by
  let φ₀ := restrictBoundedLipschitz (frontier U) φ
    (hφ.mono (frontier_subset_closure.trans (closure_mono hUΩ)))
  have hlhs_eq : w1pTopOfBoundedLipschitz Ω (isBoundedLipschitzOn_extendBoundedLipschitz Ω φ₀) =
      w1pTopOfBoundedLipschitz Ω
        ((isBoundedLipschitzOn_extendBoundedLipschitz (closure (Ω : Set _)) φ₀).mono
          subset_closure) := w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]
  rw [extendedNormalTraceLipschitzDual_apply, hlhs_eq]
  exact normalTraceW1Infty_eq_of_eqOn_frontier_closure Ω hF hU hUΩ
    (isBoundedLipschitzOn_extendBoundedLipschitz (closure (Ω : Set _)) φ₀) hφ fun x hx ↦
      (extendBoundedLipschitz_eq_on φ₀ ⟨x, hx⟩).trans (restrictBoundedLipschitz_apply _ _ _ ⟨x, hx⟩)

/-- Intrinsic restriction identity on $\mathrm{Lip}_{\mathrm{b}}(\Omega)$ (`main.tex`
lines 4482–4491): evaluating $N_U$ on the unique continuous boundary extension of
$\phi \in \mathrm{Lip}_{\mathrm{b}}(\Omega)$ recovers $\langle \mathbf{F} \cdot \nu, \phi
\rangle_{\partial U}$. -/
theorem extendedNormalTraceLipschitzDual_closureExtend (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) (φ : Euc (Fin n) → ℝ)
    (hφ : IsBoundedLipschitzOn (Ω : Set (Euc (Fin n))) φ) :
    extendedNormalTraceLipschitzDual Ω hF hU hUΩ
        (restrictBoundedLipschitz (frontier U)
          (closureExtendBoundedLipschitz (Ω : Set (Euc (Fin n))) φ hφ)
          (isBoundedLipschitzOn_closureExtendBoundedLipschitz (frontier U) _ hφ)) =
      normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω hφ) := by
  have hcl := isBoundedLipschitzOn_closureExtendBoundedLipschitz
    (closure (Ω : Set (Euc (Fin n)))) (Ω : Set (Euc (Fin n))) hφ
  have hres : restrictBoundedLipschitz (frontier U)
        (closureExtendBoundedLipschitz (Ω : Set (Euc (Fin n))) φ hφ)
        (isBoundedLipschitzOn_closureExtendBoundedLipschitz (frontier U) _ hφ) =
      restrictBoundedLipschitz (frontier U)
        (closureExtendBoundedLipschitz (Ω : Set (Euc (Fin n))) φ hφ)
        (hcl.mono (frontier_subset_closure.trans (closure_mono hUΩ))) := rfl
  have hw1p : w1pTopOfBoundedLipschitz Ω (hcl.mono subset_closure) =
      w1pTopOfBoundedLipschitz Ω hφ := w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]
  rw [hres, extendedNormalTraceLipschitzDual_restrict Ω hF hU hUΩ _ hcl, hw1p]

/-- Operator norm bound $\|N_U\|_{\mathrm{Lip}_{\mathrm{b}}(\partial U)^*} \le
\|\mathbf{F}\|_{\mathcal{DM}^{\mathrm{ext}}(\Omega)}$ for arbitrary open $U \subseteq \Omega$. -/
theorem norm_extendedNormalTraceLipschitzDual_le (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    ‖extendedNormalTraceLipschitzDual Ω hF hU hUΩ‖ ≤
      extDivMeasureNorm (Ω : Set (Euc (Fin n))) F :=
  LinearMap.mkContinuous_norm_le _ (extDivMeasureNorm_nonneg _ _) _

/-- **Existence and uniqueness of $N_U \in \mathrm{Lip}_{\mathrm{b}}(\partial U)^*$** for any open
$U \subseteq \Omega$ (`main.tex` lines 4482–4485). -/
theorem existsUnique_extendedNormalTraceLipschitzDual (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    ∃! N : BoundedLipschitzOn (frontier U) →L[ℝ] ℝ,
      ∀ (φ : Euc (Fin n) → ℝ) (hφ : IsBoundedLipschitzOn (closure (Ω : Set (Euc (Fin n)))) φ),
        N (restrictBoundedLipschitz (frontier U) φ
            (hφ.mono (frontier_subset_closure.trans (closure_mono hUΩ)))) =
          normalTraceW1Infty Ω F U (w1pTopOfBoundedLipschitz Ω (hφ.mono subset_closure)) := by
  refine ⟨extendedNormalTraceLipschitzDual Ω hF hU hUΩ,
    extendedNormalTraceLipschitzDual_restrict Ω hF hU hUΩ, fun N hN ↦ ?_⟩
  ext φ₀
  let φ := extendBoundedLipschitz φ₀
  let hφ := isBoundedLipschitzOn_extendBoundedLipschitz (closure (Ω : Set (Euc (Fin n)))) φ₀
  have hres : restrictBoundedLipschitz (frontier U) φ
      (hφ.mono (frontier_subset_closure.trans (closure_mono hUΩ))) = φ₀ := by
    ext x; exact (restrictBoundedLipschitz_apply _ _ _ x).trans (extendBoundedLipschitz_eq_on φ₀ x)
  rw [← hres, hN φ hφ, extendedNormalTraceLipschitzDual_restrict Ω hF hU hUΩ φ hφ]

/-- When $U \Subset \Omega$, `extendedNormalTraceLipschitzDual` agrees identically with Corollary
2.17's `normalTraceLipschitzDual`. -/
theorem extendedNormalTraceLipschitzDual_eq_normalTraceLipschitzDual (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hUΩ : IsCompactlyContained U (Ω : Set (Euc (Fin n)))) :
    extendedNormalTraceLipschitzDual Ω hF hU hUΩ.subset =
      normalTraceLipschitzDual Ω hF hU hUΩ := by
  ext φ₀; rw [extendedNormalTraceLipschitzDual_apply, normalTraceLipschitzDual_apply]

/-- Balance law evaluated through $N_U \in \mathrm{Lip}_{\mathrm{b}}(\partial U)^*$:
$N_U(\mathbf{1}_{\partial U}) = -(\mathrm{div}\,\mathbf{F})(U)$ for every open $U \subseteq
\Omega$. -/
theorem extendedNormalTraceLipschitzDual_const_one (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hUΩ : U ⊆ (Ω : Set (Euc (Fin n)))) :
    extendedNormalTraceLipschitzDual Ω hF hU hUΩ
        (restrictBoundedLipschitz (frontier U) (fun _ ↦ 1)
          (isBoundedLipschitzOn_const (frontier U) 1)) =
      -(divMeasure (Ω : Set (Euc (Fin n))) F) U := by
  have h1 := isBoundedLipschitzOn_const (closure (Ω : Set (Euc (Fin n)))) 1
  have hres : restrictBoundedLipschitz (frontier U) (fun _ ↦ 1)
        (isBoundedLipschitzOn_const (frontier U) 1) =
      restrictBoundedLipschitz (frontier U) (fun _ ↦ 1)
        (h1.mono (frontier_subset_closure.trans (closure_mono hUΩ))) := rfl
  have hw1p : w1pTopOfBoundedLipschitz Ω (φ := fun _ ↦ 1) (h1.mono subset_closure) =
      w1pTopOne Ω := w1pTop_ext_w1pTopRep fun _ hx ↦ by simp [hx]
  rw [hres, extendedNormalTraceLipschitzDual_restrict Ω hF hU hUΩ _ h1, hw1p,
    normalTraceW1Infty_w1pTopOne Ω hF U]

end ExtendedNormalTraceDual

end Papers.arxiv_2410_09214
