module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Tornabene, Marco Veneroni,
   Giuseppe Savaré, "Generalized Wasserstein Barycenters", arXiv:2411.06838,
   https://arxiv.org/abs/2411.06838. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06838.Existence
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
public import TauCeti.Topology.Semicontinuity.GammaConvergence
import PaperLib.Probability.FunctionalLimit.SkorohodRepresentation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Separable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Generalized Wasserstein Barycenters: Γ-Convergence and Consistency (Section 6 and Theorem 1.2)

This module formalizes Section 6 (`sec:gamma`) and Theorem 1.2 (`th:gamma`) of Tornabene,
Veneroni, and Savaré, *Generalized Wasserstein Barycenters* (`arXiv:2411.06838v2`):
- Equicoercivity (`IsEquicoerciveSeq`), sequential `Γ`-convergence (`IsGammaLimInf`,
  `IsGammaLimSup`, `IsGammaConvergent`), Mosco convergence (`IsMoscoConvergent`), and direct
  bridges to `TauCeti.TendstoGamma` in both the strong `W₂` metric topology and the weak
  Wasserstein topology `𝒫₂^w(H)` (Definitions 6.1–6.2);
- Uniform-integrability and convergence of `λ_k^±` total masses, squared second moments, and
  squared `W₂` integrals (`\eqref{eq:contW}`) under narrow convergence of `λ_k^±` and convergence
  of `M₂²(|λ_k|)` (`\eqref{hyp:wconv}`, `\eqref{hyp:moment}`);
- Continuity of integrated interaction terms via Skorohod representation on `[0, 1]` and
  generalized dominated convergence (Lemma 6.4, `lemma:gammaR`);
- The `Γ`-liminf inequality in `𝒫₂^w(H)` (Lemma 6.5, `lemma:gammainf`), explicitly treating the
  vanishing-negative-part boundary case `(negPart lam).real Set.univ = 0`;
- The constant recovery sequence `Γ`-limsup inequality (Lemma 6.6, `lemma:gammasup`);
- Equicoercivity of `(ℰ_k)` in `𝒫₂^w(H)` (Lemma 6.7);
- Strong `W₂` and weak `𝒫₂^w(H)` `Γ`-convergence (Mosco convergence), relative sequential
  compactness of minimizers, cluster-point optimality, and convergence of minimal values
  (Theorem 1.2, `th:gamma`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_06838

open scoped Papers.arxiv_2411_06838

scoped instance instFactTwoNeTopGamma : Fact ((2 : ℝ≥0∞) ≠ ∞) :=
  ⟨by norm_num⟩

section GammaConvergenceDefs

/-- A sequence of real-valued functionals `F k : X → ℝ` is equicoercive with respect to a
topology `t` on `X` if every real sublevel `{x | F k x ≤ t_val}` is contained in a single
relatively sequentially compact subset `K ⊆ X` independent of `k`. -/
def IsEquicoerciveSeq {X : Type*} (t : TopologicalSpace X) (F : ℕ → X → ℝ) : Prop :=
  ∀ t_val : ℝ, ∃ K : Set X, IsRelativelySeqCompact t K ∧ ∀ n x, F n x ≤ t_val → x ∈ K

/-- Characterization lemma for `IsEquicoerciveSeq`. -/
theorem isEquicoerciveSeq_iff {X : Type*} (t : TopologicalSpace X) (F : ℕ → X → ℝ) :
    IsEquicoerciveSeq t F ↔
      ∀ t_val : ℝ, ∃ K : Set X, IsRelativelySeqCompact t K ∧ ∀ n x, F n x ≤ t_val → x ∈ K := by
  unfold IsEquicoerciveSeq
  exact Iff.rfl

/-- If `F` is equicoercive with respect to `t` and `F n (u n) ≤ t_val` for all `n`, then the
range of `u` is relatively sequentially compact with respect to `t`. -/
theorem IsEquicoerciveSeq.isRelativelySeqCompact_of_le {X : Type*} {t : TopologicalSpace X}
    {F : ℕ → X → ℝ} (hF : IsEquicoerciveSeq t F) {u : ℕ → X} {t_val : ℝ}
    (hu : ∀ n, F n (u n) ≤ t_val) :
    IsRelativelySeqCompact t (Set.range u) := by
  obtain ⟨K, hK_comp, hK_sub⟩ := (isEquicoerciveSeq_iff t F).1 hF t_val
  rw [isRelativelySeqCompact_iff]
  intro v hv
  have hvK : ∀ m, v m ∈ K := fun m ↦ by
    obtain ⟨n, hn⟩ := hv m
    rw [← hn]
    exact hK_sub n (u n) (hu n)
  exact (isRelativelySeqCompact_iff t K).1 hK_comp v hvK

/-- The sequential `Γ`-liminf inequality for real-valued functionals `F k : X → ℝ` toward `f`
with respect to a topology `t` on `X`, formulated in `EReal`. -/
def IsGammaLimInf {X : Type*} (t : TopologicalSpace X) (F : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄, Tendsto u atTop (@nhds _ t x) →
    (f x : EReal) ≤ liminf (fun n ↦ (F n (u n) : EReal)) atTop

/-- Characterization lemma for `IsGammaLimInf`. -/
theorem isGammaLimInf_iff {X : Type*} (t : TopologicalSpace X) (F : ℕ → X → ℝ) (f : X → ℝ) :
    IsGammaLimInf t F f ↔
      ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄, Tendsto u atTop (@nhds _ t x) →
        (f x : EReal) ≤ liminf (fun n ↦ (F n (u n) : EReal)) atTop := by
  unfold IsGammaLimInf
  exact Iff.rfl

/-- The sequential `Γ`-limsup (recovery-sequence) condition for real-valued functionals
`F k : X → ℝ` toward `f` with respect to a topology `t` on `X`, formulated in `EReal`. -/
def IsGammaLimSup {X : Type*} (t : TopologicalSpace X) (F : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  ∀ x : X, ∃ u : ℕ → X, Tendsto u atTop (@nhds _ t x) ∧
    limsup (fun n ↦ (F n (u n) : EReal)) atTop ≤ (f x : EReal)

/-- Characterization lemma for `IsGammaLimSup`. -/
theorem isGammaLimSup_iff {X : Type*} (t : TopologicalSpace X) (F : ℕ → X → ℝ) (f : X → ℝ) :
    IsGammaLimSup t F f ↔
      ∀ x : X, ∃ u : ℕ → X, Tendsto u atTop (@nhds _ t x) ∧
        limsup (fun n ↦ (F n (u n) : EReal)) atTop ≤ (f x : EReal) := by
  unfold IsGammaLimSup
  exact Iff.rfl

/-- Sequential `Γ`-convergence of real-valued functionals `F k : X → ℝ` to `f` with respect to
a topology `t` on `X`. -/
def IsGammaConvergent {X : Type*} (t : TopologicalSpace X) (F : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  IsGammaLimInf t F f ∧ IsGammaLimSup t F f

/-- Characterization lemma for `IsGammaConvergent`. -/
theorem isGammaConvergent_iff {X : Type*} (t : TopologicalSpace X) (F : ℕ → X → ℝ) (f : X → ℝ) :
    IsGammaConvergent t F f ↔ IsGammaLimInf t F f ∧ IsGammaLimSup t F f := by
  unfold IsGammaConvergent
  exact Iff.rfl

/-- Sequential Mosco convergence of real-valued functionals `F k : X → ℝ` to `f` with respect
to a weak topology `tw` (for the `Γ`-liminf inequality) and a strong topology `ts` (for recovery
sequences). -/
def IsMoscoConvergent {X : Type*} (tw ts : TopologicalSpace X) (F : ℕ → X → ℝ)
    (f : X → ℝ) : Prop :=
  IsGammaLimInf tw F f ∧ IsGammaLimSup ts F f

/-- Characterization lemma for `IsMoscoConvergent`. -/
theorem isMoscoConvergent_iff {X : Type*} (tw ts : TopologicalSpace X) (F : ℕ → X → ℝ)
    (f : X → ℝ) :
    IsMoscoConvergent tw ts F f ↔ IsGammaLimInf tw F f ∧ IsGammaLimSup ts F f := by
  unfold IsMoscoConvergent
  exact Iff.rfl

/-- Bridge between `IsGammaConvergent` and `TauCeti.TendstoGamma` for real-valued functionals
coerced to `EReal`. -/
theorem isGammaConvergent_iff_tendstoGamma {X : Type*} (t : TopologicalSpace X)
    (F : ℕ → X → ℝ) (f : X → ℝ) :
    IsGammaConvergent t F f ↔
      @TauCeti.TendstoGamma X t (fun k x ↦ (F k x : EReal)) (fun x ↦ (f x : EReal)) := by
  rw [isGammaConvergent_iff, isGammaLimInf_iff, isGammaLimSup_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.le_liminf, h.exists_tendsto_limsup_le⟩⟩

/-- Conversion from `IsGammaConvergent` to `TauCeti.TendstoGamma`. -/
theorem IsGammaConvergent.toTendstoGamma {X : Type*} {t : TopologicalSpace X}
    {F : ℕ → X → ℝ} {f : X → ℝ} (h : IsGammaConvergent t F f) :
    @TauCeti.TendstoGamma X t (fun k x ↦ (F k x : EReal)) (fun x ↦ (f x : EReal)) :=
  (isGammaConvergent_iff_tendstoGamma t F f).1 h

/-- When `id : (X, ts) → (X, tw)` is continuous, Mosco convergence with respect to `(tw, ts)`
is equivalent to simultaneous `TauCeti.TendstoGamma` convergence in both `tw` and `ts`. -/
theorem isMoscoConvergent_iff_tendstoGamma_of_continuous_id {X : Type*}
    {tw ts : TopologicalSpace X} (hcont : @Continuous X X ts tw id)
    (F : ℕ → X → ℝ) (f : X → ℝ) :
    IsMoscoConvergent tw ts F f ↔
      (@TauCeti.TendstoGamma X tw (fun k x ↦ (F k x : EReal)) (fun x ↦ (f x : EReal))) ∧
      (@TauCeti.TendstoGamma X ts (fun k x ↦ (F k x : EReal)) (fun x ↦ (f x : EReal))) := by
  rw [isMoscoConvergent_iff, isGammaLimInf_iff, isGammaLimSup_iff]
  constructor
  · rintro ⟨hinf, hsup⟩
    refine ⟨@TauCeti.TendstoGamma.mk X tw _ _ hinf fun x ↦ ?_,
      @TauCeti.TendstoGamma.mk X ts _ _
        (fun x u hu ↦ hinf ((@Continuous.tendsto X X ts tw id hcont x).comp hu)) hsup⟩
    obtain ⟨u, hu, hle⟩ := hsup x
    exact ⟨u, (@Continuous.tendsto X X ts tw id hcont x).comp hu, hle⟩
  · rintro ⟨hw, hs⟩
    exact ⟨@TauCeti.TendstoGamma.le_liminf X tw _ _ hw,
      @TauCeti.TendstoGamma.exists_tendsto_limsup_le X ts _ _ hs⟩

/-- Mosco convergence on `𝒫₂(H)` with respect to `weakWassersteinTopology H` and the strong
`W₂` topology is equivalent to simultaneous `TauCeti.TendstoGamma` convergence in both
topologies. -/
theorem isMoscoConvergent_iff_tendstoGamma_wasserstein {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H]
    [BorelSpace H] (F : ℕ → TauCeti.WassersteinSpace 2 H → ℝ)
    (f : TauCeti.WassersteinSpace 2 H → ℝ) :
    IsMoscoConvergent (weakWassersteinTopology H) inferInstance F f ↔
      (@TauCeti.TendstoGamma (TauCeti.WassersteinSpace 2 H) (weakWassersteinTopology H)
        (fun k μ ↦ (F k μ : EReal)) (fun μ ↦ (f μ : EReal))) ∧
      (TauCeti.TendstoGamma (fun k μ ↦ (F k μ : EReal)) (fun μ ↦ (f μ : EReal))) :=
  isMoscoConvergent_iff_tendstoGamma_of_continuous_id continuous_wasserstein_to_weakWasserstein F f

end GammaConvergenceDefs

section LiminfFatouHelpers

private theorem coe_le_liminf_ereal_of_le_liminf {u : ℕ → ℝ} {a : ℝ}
    (hu_ge : IsBoundedUnder (· ≥ ·) atTop u) (ha : a ≤ liminf u atTop) :
    (a : EReal) ≤ liminf (fun k ↦ (u k : EReal)) atTop := by
  rw [Filter.le_liminf_iff]
  intro y hy
  induction y using EReal.rec with
  | bot => exact Eventually.of_forall fun k ↦ EReal.bot_lt_coe (u k)
  | top => exact False.elim (lt_irrefl _ (hy.trans_le le_top))
  | coe b =>
    have hba : b < a := EReal.coe_lt_coe_iff.1 hy
    have hbu : b < liminf u atTop := hba.trans_le ha
    exact (eventually_lt_of_lt_liminf hbu hu_ge).mono fun k hk ↦ EReal.coe_lt_coe_iff.2 hk

private theorem integral_le_liminf_of_nonneg_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {I : Measure Ω} {u : ℕ → Ω → ℝ} {u₀ : Ω → ℝ}
    (hu_int : ∀ k, Integrable (u k) I) (hu₀_int : Integrable u₀ I)
    (hu_nn : ∀ k, ∀ᵐ t ∂I, 0 ≤ u k t) (hu₀_nn : ∀ᵐ t ∂I, 0 ≤ u₀ t)
    (hu_ae : ∀ᵐ t ∂I, Tendsto (fun k ↦ u k t) atTop (𝓝 (u₀ t)))
    (hbdd : BddAbove (Set.range fun k ↦ ∫ t, u k t ∂I)) :
    ∫ t, u₀ t ∂I ≤ liminf (fun k ↦ ∫ t, u k t ∂I) atTop := by
  let A : ℝ := ∫ t, u₀ t ∂I
  let a : ℕ → ℝ := fun k ↦ ∫ t, u k t ∂I
  have hA0 : 0 ≤ A := integral_nonneg_of_ae hu₀_nn
  have ha0 (k : ℕ) : 0 ≤ a k := integral_nonneg_of_ae (hu_nn k)
  have ha_ge : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨0, eventually_map.2 (.of_forall ha0)⟩
  have ha_le : IsBoundedUnder (· ≤ ·) atTop a := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, eventually_map.2 (.of_forall fun k ↦ hM ⟨k, rfl⟩)⟩
  have hliminf0 : 0 ≤ liminf a atTop :=
    le_liminf_of_le ha_le.isCoboundedUnder_ge (.of_forall ha0)
  have hofReal_le :
      ENNReal.ofReal A ≤ liminf (fun k ↦ ENNReal.ofReal (a k)) atTop := by
    have h1 :
        ENNReal.ofReal A = ∫⁻ t, liminf (fun k ↦ ENNReal.ofReal (u k t)) atTop ∂I := by
      dsimp only [A]
      rw [ofReal_integral_eq_lintegral_ofReal hu₀_int hu₀_nn]
      refine lintegral_congr_ae ?_
      filter_upwards [hu_ae] with t ht
      have ht_enn :
          Tendsto (fun k ↦ ENNReal.ofReal (u k t)) atTop (𝓝 (ENNReal.ofReal (u₀ t))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp ht
      exact ht_enn.liminf_eq.symm
    have h2 :
        ∫⁻ t, liminf (fun k ↦ ENNReal.ofReal (u k t)) atTop ∂I ≤
          liminf (fun k ↦ ∫⁻ t, ENNReal.ofReal (u k t) ∂I) atTop :=
      lintegral_liminf_le' fun k ↦
        (hu_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have h3 (k : ℕ) : ∫⁻ t, ENNReal.ofReal (u k t) ∂I = ENNReal.ofReal (a k) :=
      (ofReal_integral_eq_lintegral_ofReal (hu_int k) (hu_nn k)).symm
    simp_rw [h3] at h2
    exact h1.trans_le h2
  by_contra! hlt
  obtain ⟨b, hba, hbA⟩ := exists_between hlt
  have hbpos : 0 < b := hliminf0.trans_lt hba
  have hfreq : ∃ᶠ k in atTop, a k < b :=
    frequently_lt_of_liminf_lt ha_le.isCoboundedUnder_ge hba
  have hfreq_enn : ∃ᶠ k in atTop, ENNReal.ofReal (a k) ≤ ENNReal.ofReal b :=
    hfreq.mono fun k hk ↦ ENNReal.ofReal_le_ofReal hk.le
  have hle_b : liminf (fun k ↦ ENNReal.ofReal (a k)) atTop ≤ ENNReal.ofReal b :=
    liminf_le_of_frequently_le' hfreq_enn
  have hofReal_lt : ENNReal.ofReal b < ENNReal.ofReal A :=
    (ENNReal.ofReal_lt_ofReal_iff (hbpos.trans hbA)).2 hbA
  exact hofReal_lt.not_ge (hofReal_le.trans hle_b)

private theorem tendsto_of_two_sided_liminf_sub {a b : ℕ → ℝ} {L I₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 L))
    (hb_ge : IsBoundedUnder (· ≥ ·) atTop b) (hb_le : IsBoundedUnder (· ≤ ·) atTop b)
    (h1 : L + I₀ ≤ liminf (fun k ↦ a k + b k) atTop)
    (h2 : L - I₀ ≤ liminf (fun k ↦ a k - b k) atTop) :
    Tendsto b atTop (𝓝 I₀) := by
  have ha_ge : IsBoundedUnder (· ≥ ·) atTop a := ha.isBoundedUnder_ge
  have ha_le : IsBoundedUnder (· ≤ ·) atTop a := ha.isBoundedUnder_le
  have hsub_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ a k - b k) := by
    obtain ⟨A₁, hA₁⟩ := ha_ge
    obtain ⟨B₂, hB₂⟩ := hb_le
    refine ⟨A₁ - B₂, eventually_map.2 ?_⟩
    filter_upwards [eventually_map.1 hA₁, eventually_map.1 hB₂] with k hk1 hk2
    linarith
  have hsub_le : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ a k - b k) := by
    obtain ⟨A₂, hA₂⟩ := ha_le
    obtain ⟨B₁, hB₁⟩ := hb_ge
    refine ⟨A₂ - B₁, eventually_map.2 ?_⟩
    filter_upwards [eventually_map.1 hA₂, eventually_map.1 hB₁] with k hk1 hk2
    linarith
  have hle_inf : I₀ ≤ liminf b atTop := by
    have hadd := liminf_add_le ha_ge ha_le hb_ge hb_le.isCoboundedUnder_ge
    rw [ha.limsup_eq] at hadd
    have hadd' : L + I₀ ≤ L + liminf b atTop := h1.trans hadd
    linarith
  have hsup_le : limsup b atTop ≤ I₀ := by
    have hadd := le_limsup_add hb_le hb_ge.isCoboundedUnder_le hsub_le hsub_ge
    have hsum : b + (fun k ↦ a k - b k) = a := funext fun k ↦ by dsimp; ring
    rw [hsum, ha.limsup_eq] at hadd
    linarith
  exact tendsto_of_le_liminf_of_limsup_le hle_inf hsup_le hb_le hb_ge

private theorem tendsto_integral_of_dominated_of_tendsto_dom {Ω : Type*} [MeasurableSpace Ω]
    {I : Measure Ω} {g_k h_k : ℕ → Ω → ℝ} {g h : Ω → ℝ}
    (hg_int_k : ∀ k, Integrable (g_k k) I) (hg_int : Integrable g I)
    (hh_int_k : ∀ k, Integrable (h_k k) I) (hh_int : Integrable h I)
    (hg_ae : ∀ᵐ t ∂I, Tendsto (fun k ↦ g_k k t) atTop (𝓝 (g t)))
    (hh_ae : ∀ᵐ t ∂I, Tendsto (fun k ↦ h_k k t) atTop (𝓝 (h t)))
    (hdom_k : ∀ k, ∀ᵐ t ∂I, |h_k k t| ≤ g_k k t)
    (hdom : ∀ᵐ t ∂I, |h t| ≤ g t)
    (hg_lim : Tendsto (fun k ↦ ∫ t, g_k k t ∂I) atTop (𝓝 (∫ t, g t ∂I))) :
    Tendsto (fun k ↦ ∫ t, h_k k t ∂I) atTop (𝓝 (∫ t, h t ∂I)) := by
  let a : ℕ → ℝ := fun k ↦ ∫ t, g_k k t ∂I
  let b : ℕ → ℝ := fun k ↦ ∫ t, h_k k t ∂I
  let L : ℝ := ∫ t, g t ∂I
  let I₀ : ℝ := ∫ t, h t ∂I
  obtain ⟨M, hM⟩ := hg_lim.bddAbove_range
  have hb_abs (k : ℕ) : |b k| ≤ a k := by
    dsimp [a, b]
    calc |∫ t, h_k k t ∂I| ≤ ∫ t, |h_k k t| ∂I := abs_integral_le_integral_abs
      _ ≤ ∫ t, g_k k t ∂I := integral_mono_ae (hh_int_k k).abs (hg_int_k k) (hdom_k k)
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop b :=
    ⟨-M, eventually_map.2 (.of_forall fun k ↦ by
      have h1 := (abs_le.1 (hb_abs k)).1
      have h2 := hM ⟨k, rfl⟩
      linarith)⟩
  have hb_le : IsBoundedUnder (· ≤ ·) atTop b :=
    ⟨M, eventually_map.2 (.of_forall fun k ↦ by
      have h1 := (abs_le.1 (hb_abs k)).2
      have h2 := hM ⟨k, rfl⟩
      linarith)⟩
  have h1 : L + I₀ ≤ liminf (fun k ↦ a k + b k) atTop := by
    have heq : L + I₀ = ∫ t, (g t + h t) ∂I := (integral_add hg_int hh_int).symm
    have heq_k (k : ℕ) : a k + b k = ∫ t, (g_k k t + h_k k t) ∂I :=
      (integral_add (hg_int_k k) (hh_int_k k)).symm
    rw [heq]; simp_rw [heq_k]
    refine integral_le_liminf_of_nonneg_ae_tendsto
      (fun k ↦ (hg_int_k k).add (hh_int_k k)) (hg_int.add hh_int)
      (fun k ↦ (hdom_k k).mono fun t ht ↦ by linarith [(abs_le.1 ht).1])
      (hdom.mono fun t ht ↦ by linarith [(abs_le.1 ht).1])
      ((hg_ae.and hh_ae).mono fun t ⟨htg, hth⟩ ↦ htg.add hth)
      ⟨2 * M, by
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [← heq_k k]
        have h1 := (abs_le.1 (hb_abs k)).2
        have h2 := hM ⟨k, rfl⟩
        linarith⟩
  have h2 : L - I₀ ≤ liminf (fun k ↦ a k - b k) atTop := by
    have heq : L - I₀ = ∫ t, (g t - h t) ∂I := (integral_sub hg_int hh_int).symm
    have heq_k (k : ℕ) : a k - b k = ∫ t, (g_k k t - h_k k t) ∂I :=
      (integral_sub (hg_int_k k) (hh_int_k k)).symm
    rw [heq]; simp_rw [heq_k]
    refine integral_le_liminf_of_nonneg_ae_tendsto
      (fun k ↦ (hg_int_k k).sub (hh_int_k k)) (hg_int.sub hh_int)
      (fun k ↦ (hdom_k k).mono fun t ht ↦ by linarith [(abs_le.1 ht).2])
      (hdom.mono fun t ht ↦ by linarith [(abs_le.1 ht).2])
      ((hg_ae.and hh_ae).mono fun t ⟨htg, hth⟩ ↦ htg.sub hth)
      ⟨2 * M, by
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [← heq_k k]
        have h1 := (abs_le.1 (hb_abs k)).1
        have h2 := hM ⟨k, rfl⟩
        linarith⟩
  exact tendsto_of_two_sided_liminf_sub hg_lim hb_ge hb_le h1 h2

end LiminfFatouHelpers

section MomentAndQuadraticConvergence

variable {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] [SeparableSpace H]
  [MeasurableSpace H] [BorelSpace H]

private theorem continuous_secondMomentSq :
    Continuous (secondMomentSq : TauCeti.WassersteinSpace 2 H → ℝ) := by
  have heq : (secondMomentSq : TauCeti.WassersteinSpace 2 H → ℝ) =
      fun ν ↦ dist ν zeroDirac ^ 2 := by
    ext ν
    exact secondMomentSq_eq_dist_sq_dirac ν
  rw [heq]
  exact (continuous_id.dist continuous_const).pow 2

private theorem measurable_secondMomentSq :
    Measurable (secondMomentSq : TauCeti.WassersteinSpace 2 H → ℝ) :=
  continuous_secondMomentSq.measurable

private theorem continuous_interactionTerm_left (μ : TauCeti.WassersteinSpace 2 H) :
    Continuous (fun ν : TauCeti.WassersteinSpace 2 H ↦ interactionTerm ν μ) := by
  have heq : (fun ν : TauCeti.WassersteinSpace 2 H ↦ interactionTerm ν μ) =
      fun ν ↦ dist ν μ ^ 2 - secondMomentSq ν - secondMomentSq μ := by
    ext ν
    exact interactionTerm_def ν μ
  rw [heq]
  exact (((continuous_id.dist continuous_const).pow 2).sub continuous_secondMomentSq).sub
    continuous_const

private theorem integral_le_liminf_of_narrow_continuous_nonneg
    {m_k : ℕ → Measure (TauCeti.WassersteinSpace 2 H)}
    {m : Measure (TauCeti.WassersteinSpace 2 H)}
    [∀ k, IsFiniteMeasure (m_k k)] [IsFiniteMeasure m]
    (hm_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂(m_k k)) atTop (𝓝 (∫ ν, φ ν ∂m)))
    {g : TauCeti.WassersteinSpace 2 H → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ ν, 0 ≤ g ν)
    (hg_int_k : ∀ k, Integrable g (m_k k)) (hg_int : Integrable g m)
    (hbdd : BddAbove (Set.range fun k ↦ ∫ ν, g ν ∂(m_k k))) :
    ∫ ν, g ν ∂m ≤ liminf (fun k ↦ ∫ ν, g ν ∂(m_k k)) atTop := by
  let g_trunc : ℕ → BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ := fun R ↦
    BoundedContinuousFunction.mkOfBound ⟨fun ν ↦ min (g ν) (R : ℝ), hg_cont.min continuous_const⟩
      (R : ℝ) fun ν₁ ν₂ ↦ by
        change |min (g ν₁) (R : ℝ) - min (g ν₂) (R : ℝ)| ≤ (R : ℝ)
        rw [abs_le]
        have h1 : 0 ≤ min (g ν₁) (R : ℝ) := le_min (hg_nn ν₁) (Nat.cast_nonneg R)
        have h2 : min (g ν₁) (R : ℝ) ≤ (R : ℝ) := min_le_right _ _
        have h3 : 0 ≤ min (g ν₂) (R : ℝ) := le_min (hg_nn ν₂) (Nat.cast_nonneg R)
        have h4 : min (g ν₂) (R : ℝ) ≤ (R : ℝ) := min_le_right _ _
        constructor <;> linarith
  have hmct :
      Tendsto (fun R : ℕ ↦ ∫ ν, g_trunc R ν ∂m) atTop (𝓝 (∫ ν, g ν ∂m)) := by
    refine integral_tendsto_of_tendsto_of_monotone
      (fun R ↦ (g_trunc R).integrable m) hg_int
      (.of_forall fun ν a b hab ↦
        min_le_min le_rfl (by exact_mod_cast hab))
      (.of_forall fun ν ↦ ?_)
    have hev : ∀ᶠ R : ℕ in atTop, g_trunc R ν = g ν := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (g ν)] with R hR
      exact min_eq_left hR
    exact tendsto_const_nhds.congr' (hev.mono fun R hR ↦ hR.symm)
  refine le_of_tendsto' hmct fun R ↦ ?_
  have hlim_R :
      Tendsto (fun k ↦ ∫ ν, g_trunc R ν ∂(m_k k)) atTop (𝓝 (∫ ν, g_trunc R ν ∂m)) :=
    hm_wconv (g_trunc R)
  have hle_k (k : ℕ) : ∫ ν, g_trunc R ν ∂(m_k k) ≤ ∫ ν, g ν ∂(m_k k) :=
    integral_mono ((g_trunc R).integrable (m_k k)) (hg_int_k k)
      fun ν ↦ min_le_left _ _
  have ha_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ∫ ν, g_trunc R ν ∂(m_k k)) :=
    ⟨0, eventually_map.2 (.of_forall fun k ↦
      integral_nonneg fun ν ↦ le_min (hg_nn ν) (Nat.cast_nonneg R))⟩
  have hI_le : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ∫ ν, g ν ∂(m_k k)) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, eventually_map.2 (.of_forall fun k ↦ hM ⟨k, rfl⟩)⟩
  have hI_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ∫ ν, g ν ∂(m_k k)) :=
    ⟨0, eventually_map.2 (.of_forall fun k ↦ integral_nonneg hg_nn)⟩
  rw [← hlim_R.liminf_eq]
  exact liminf_le_liminf (.of_forall hle_k) ha_ge hI_le.isCoboundedUnder_ge

private theorem tendsto_integral_pratt_of_narrow
    {m_k : ℕ → Measure (TauCeti.WassersteinSpace 2 H)}
    {m : Measure (TauCeti.WassersteinSpace 2 H)}
    [∀ k, IsFiniteMeasure (m_k k)] [IsFiniteMeasure m]
    (hm_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂(m_k k)) atTop (𝓝 (∫ ν, φ ν ∂m)))
    {f U : TauCeti.WassersteinSpace 2 H → ℝ}
    (hf_cont : Continuous f) (hU_cont : Continuous U)
    (hf_nn : ∀ ν, 0 ≤ f ν) (hf_le : ∀ ν, f ν ≤ U ν)
    (hU_int_k : ∀ k, Integrable U (m_k k)) (hU_int : Integrable U m)
    (hU_lim : Tendsto (fun k ↦ ∫ ν, U ν ∂(m_k k)) atTop (𝓝 (∫ ν, U ν ∂m))) :
    Tendsto (fun k ↦ ∫ ν, f ν ∂(m_k k)) atTop (𝓝 (∫ ν, f ν ∂m)) := by
  have hf_int_k (k : ℕ) : Integrable f (m_k k) :=
    (hU_int_k k).mono' hf_cont.aestronglyMeasurable (.of_forall fun ν ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ν)]; exact hf_le ν)
  have hf_int : Integrable f m :=
    hU_int.mono' hf_cont.aestronglyMeasurable (.of_forall fun ν ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ν)]; exact hf_le ν)
  obtain ⟨M, hM⟩ := hU_lim.bddAbove_range
  let a : ℕ → ℝ := fun k ↦ ∫ ν, U ν ∂(m_k k)
  let b : ℕ → ℝ := fun k ↦ ∫ ν, f ν ∂(m_k k)
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop b :=
    ⟨0, eventually_map.2 (.of_forall fun k ↦ integral_nonneg hf_nn)⟩
  have hb_le : IsBoundedUnder (· ≤ ·) atTop b :=
    ⟨M, eventually_map.2 (.of_forall fun k ↦ by
      have h1 : b k ≤ a k := integral_mono (hf_int_k k) (hU_int_k k) hf_le
      exact h1.trans (hM ⟨k, rfl⟩))⟩
  have h1 : (∫ ν, U ν ∂m) + (∫ ν, f ν ∂m) ≤ liminf (fun k ↦ a k + b k) atTop := by
    have hinf_f := integral_le_liminf_of_narrow_continuous_nonneg hm_wconv hf_cont hf_nn
      hf_int_k hf_int ⟨M, by
        rintro _ ⟨k, rfl⟩
        dsimp only
        exact (integral_mono (hf_int_k k) (hU_int_k k) hf_le).trans (hM ⟨k, rfl⟩)⟩
    have ha_ge : IsBoundedUnder (· ≥ ·) atTop a := hU_lim.isBoundedUnder_ge
    have ha_le : IsBoundedUnder (· ≤ ·) atTop a := hU_lim.isBoundedUnder_le
    have hadd := le_liminf_add ha_ge ha_le hb_ge hb_le.isCoboundedUnder_ge
    rw [hU_lim.liminf_eq] at hadd
    calc (∫ ν, U ν ∂m) + ∫ ν, f ν ∂m
        ≤ (∫ ν, U ν ∂m) + liminf b atTop := by gcongr
      _ ≤ liminf (fun k ↦ a k + b k) atTop := hadd
  have h2 : (∫ ν, U ν ∂m) - (∫ ν, f ν ∂m) ≤ liminf (fun k ↦ a k - b k) atTop := by
    have heq : (∫ ν, U ν ∂m) - (∫ ν, f ν ∂m) = ∫ ν, (U ν - f ν) ∂m :=
      (integral_sub hU_int hf_int).symm
    have heq_k (k : ℕ) : a k - b k = ∫ ν, (U ν - f ν) ∂(m_k k) :=
      (integral_sub (hU_int_k k) (hf_int_k k)).symm
    rw [heq]; simp_rw [heq_k]
    refine integral_le_liminf_of_narrow_continuous_nonneg hm_wconv (hU_cont.sub hf_cont)
      (fun ν ↦ sub_nonneg.2 (hf_le ν)) (fun k ↦ (hU_int_k k).sub (hf_int_k k))
      (hU_int.sub hf_int) ⟨M, by
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [← heq_k k]
        have hb0 : 0 ≤ b k := integral_nonneg hf_nn
        linarith [hM ⟨k, rfl⟩]⟩
  exact tendsto_of_two_sided_liminf_sub hU_lim hb_ge hb_le h1 h2

/-- Under narrow convergence of `posPart (lam_k k)` to `posPart lam`, the positive total mass
`(posPart (lam_k k)).real Set.univ` converges to `(posPart lam).real Set.univ`. -/
theorem tendsto_posPart_real_univ
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam))) :
    Tendsto (fun k ↦ (posPart (lam_k k)).real Set.univ) atTop
      (𝓝 ((posPart lam).real Set.univ)) := by
  simpa using hpos_wconv (BoundedContinuousFunction.const (TauCeti.WassersteinSpace 2 H) (1 : ℝ))

/-- Under narrow convergence of `negPart (lam_k k)` to `negPart lam`, the negative total mass
`(negPart (lam_k k)).real Set.univ` converges to `(negPart lam).real Set.univ`. -/
theorem tendsto_negPart_real_univ
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam))) :
    Tendsto (fun k ↦ (negPart (lam_k k)).real Set.univ) atTop
      (𝓝 ((negPart lam).real Set.univ)) := by
  simpa using hneg_wconv (BoundedContinuousFunction.const (TauCeti.WassersteinSpace 2 H) (1 : ℝ))

/-- If each `lam_k k` has unit signed total mass and `posPart`/`negPart` converge narrowly, then
`lam` also has unit signed total mass. -/
theorem signedTotalMass_eq_one_of_tendsto
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam))) :
    signedTotalMass lam = 1 := by
  have hsub :
      Tendsto (fun k ↦ (posPart (lam_k k)).real Set.univ - (negPart (lam_k k)).real Set.univ)
        atTop (𝓝 ((posPart lam).real Set.univ - (negPart lam).real Set.univ)) :=
    (tendsto_posPart_real_univ hpos_wconv).sub (tendsto_negPart_real_univ hneg_wconv)
  have h1 : (fun k ↦ (posPart (lam_k k)).real Set.univ - (negPart (lam_k k)).real Set.univ) =
      fun _ ↦ (1 : ℝ) := by
    ext k
    rw [← signedTotalMass_def, hmass_k k]
  rw [h1, ← signedTotalMass_def] at hsub
  exact tendsto_nhds_unique hsub tendsto_const_nhds

/-- Narrow convergence of `posPart (lam_k k)` and `negPart (lam_k k)` implies uniform
boundedness of the total variation masses `M(|λ_k|)`. -/
theorem bddAbove_totalVariationMass_of_tendsto
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam))) :
    BddAbove (Set.range fun k ↦ totalVariationMass (lam_k k)) := by
  have hsum :
      Tendsto (fun k ↦ totalVariationMass (lam_k k)) atTop (𝓝 (totalVariationMass lam)) := by
    simp_rw [totalVariationMass_def]
    exact (tendsto_posPart_real_univ hpos_wconv).add (tendsto_negPart_real_univ hneg_wconv)
  exact hsum.bddAbove_range

omit [CompleteSpace H] [SeparableSpace H] [BorelSpace H] in
/-- Convergence of the total variation squared second moments `M₂²(|λ_k|)` implies uniform
boundedness of `M₂²(|λ_k|)`. -/
theorem bddAbove_totalVariationSecondMomentSq_of_tendsto
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam))) :
    BddAbove (Set.range fun k ↦ totalVariationSecondMomentSq (lam_k k)) :=
  hmom_conv.bddAbove_range

/-- Convergence of the squared second moment integral against `posPart (lam_k k)` under narrow
convergence of `λ_k^±` and convergence of `M₂²(|λ_k|)`. -/
theorem tendsto_integral_secondMomentSq_posPart
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam))) :
    Tendsto (fun k ↦ ∫ ν, secondMomentSq ν ∂posPart (lam_k k)) atTop
      (𝓝 (∫ ν, secondMomentSq ν ∂posPart lam)) := by
  obtain ⟨M, hM⟩ := bddAbove_totalVariationSecondMomentSq_of_tendsto hmom_conv
  let a : ℕ → ℝ := fun k ↦ totalVariationSecondMomentSq (lam_k k)
  let b : ℕ → ℝ := fun k ↦ ∫ ν, secondMomentSq ν ∂posPart (lam_k k)
  let c : ℕ → ℝ := fun k ↦ ∫ ν, secondMomentSq ν ∂negPart (lam_k k)
  have heq_k (k : ℕ) : a k = b k + c k := by
    dsimp [a, b, c]
    rw [totalVariationSecondMomentSq_def]
    exact integral_totalVariationMeasure ((hasFiniteSignedSecondMoment_iff _).1 (hlam_k k))
  have heq_0 :
      totalVariationSecondMomentSq lam =
        (∫ ν, secondMomentSq ν ∂posPart lam) + (∫ ν, secondMomentSq ν ∂negPart lam) := by
    rw [totalVariationSecondMomentSq_def]
    exact integral_totalVariationMeasure ((hasFiniteSignedSecondMoment_iff _).1 hlam)
  have hb_nn (k : ℕ) : 0 ≤ b k := integral_nonneg fun ν ↦ secondMomentSq_nonneg ν
  have hc_nn (k : ℕ) : 0 ≤ c k := integral_nonneg fun ν ↦ secondMomentSq_nonneg ν
  have hb_le_M (k : ℕ) : b k ≤ M := by
    have h1 := heq_k k
    have h2 := hc_nn k
    linarith [hM ⟨k, rfl⟩]
  have hc_le_M (k : ℕ) : c k ≤ M := by
    have h1 := heq_k k
    have h2 := hb_nn k
    linarith [hM ⟨k, rfl⟩]
  have hb_bdd : BddAbove (Set.range b) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hb_le_M k⟩
  have hc_bdd : BddAbove (Set.range c) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hc_le_M k⟩
  have hinf_pos : ∫ ν, secondMomentSq ν ∂posPart lam ≤ liminf b atTop :=
    integral_le_liminf_of_narrow_continuous_nonneg hpos_wconv continuous_secondMomentSq
      secondMomentSq_nonneg (fun k ↦ (hlam_k k).integrable_posPart) hlam.integrable_posPart
      hb_bdd
  have hinf_neg : ∫ ν, secondMomentSq ν ∂negPart lam ≤ liminf c atTop :=
    integral_le_liminf_of_narrow_continuous_nonneg hneg_wconv continuous_secondMomentSq
      secondMomentSq_nonneg (fun k ↦ (hlam_k k).integrable_negPart) hlam.integrable_negPart
      hc_bdd
  have hb_ge : IsBoundedUnder (· ≥ ·) atTop b := ⟨0, eventually_map.2 (.of_forall hb_nn)⟩
  have hb_le : IsBoundedUnder (· ≤ ·) atTop b := ⟨M, eventually_map.2 (.of_forall hb_le_M)⟩
  have hc_ge : IsBoundedUnder (· ≥ ·) atTop c := ⟨0, eventually_map.2 (.of_forall hc_nn)⟩
  have hc_le : IsBoundedUnder (· ≤ ·) atTop c := ⟨M, eventually_map.2 (.of_forall hc_le_M)⟩
  have hsup_pos : limsup b atTop ≤ ∫ ν, secondMomentSq ν ∂posPart lam := by
    have hadd := le_limsup_add hb_le hb_ge.isCoboundedUnder_le hc_le hc_ge
    have hsum : b + c = a := funext fun k ↦ (heq_k k).symm
    rw [hsum, hmom_conv.limsup_eq, heq_0] at hadd
    linarith
  exact tendsto_of_le_liminf_of_limsup_le hinf_pos hsup_pos hb_le hb_ge

/-- Convergence of the squared second moment integral against `negPart (lam_k k)` under narrow
convergence of `λ_k^±` and convergence of `M₂²(|λ_k|)`. -/
theorem tendsto_integral_secondMomentSq_negPart
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam))) :
    Tendsto (fun k ↦ ∫ ν, secondMomentSq ν ∂negPart (lam_k k)) atTop
      (𝓝 (∫ ν, secondMomentSq ν ∂negPart lam)) := by
  have heq_k (k : ℕ) :
      ∫ ν, secondMomentSq ν ∂negPart (lam_k k) =
        totalVariationSecondMomentSq (lam_k k) - ∫ ν, secondMomentSq ν ∂posPart (lam_k k) := by
    rw [totalVariationSecondMomentSq_def,
      integral_totalVariationMeasure ((hasFiniteSignedSecondMoment_iff _).1 (hlam_k k))]
    ring
  have heq_0 :
      ∫ ν, secondMomentSq ν ∂negPart lam =
        totalVariationSecondMomentSq lam - ∫ ν, secondMomentSq ν ∂posPart lam := by
    rw [totalVariationSecondMomentSq_def,
      integral_totalVariationMeasure ((hasFiniteSignedSecondMoment_iff _).1 hlam)]
    ring
  simp_rw [heq_k, heq_0]
  exact hmom_conv.sub (tendsto_integral_secondMomentSq_posPart hlam_k hlam hpos_wconv hneg_wconv
    hmom_conv)

/-- Convergence of `∫ ν, dist μ ν ^ 2 ∂posPart (lam_k k)` for every `μ ∈ 𝒫₂(H)` under narrow
convergence of `λ_k^±` and convergence of `M₂²(|λ_k|)`. -/
theorem tendsto_integral_dist_sq_posPart
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam)))
    (μ : TauCeti.WassersteinSpace 2 H) :
    Tendsto (fun k ↦ ∫ ν, dist μ ν ^ 2 ∂posPart (lam_k k)) atTop
      (𝓝 (∫ ν, dist μ ν ^ 2 ∂posPart lam)) := by
  let U : TauCeti.WassersteinSpace 2 H → ℝ := fun ν ↦ 2 * secondMomentSq μ + 2 * secondMomentSq ν
  have hU_int_m (m : Measure (TauCeti.WassersteinSpace 2 H)) [IsFiniteMeasure m]
      (hm : Integrable secondMomentSq m) : Integrable U m :=
    (integrable_const (2 * secondMomentSq μ)).add (hm.const_mul 2)
  have hU_eq (m : Measure (TauCeti.WassersteinSpace 2 H)) [IsFiniteMeasure m]
      (hm : Integrable secondMomentSq m) :
      ∫ ν, U ν ∂m = m.real Set.univ * (2 * secondMomentSq μ) + 2 * ∫ ν, secondMomentSq ν ∂m := by
    dsimp [U]
    rw [integral_add (integrable_const _) (hm.const_mul 2), integral_const, smul_eq_mul,
      integral_const_mul]
  have hU_lim :
      Tendsto (fun k ↦ ∫ ν, U ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, U ν ∂posPart lam)) := by
    simp_rw [hU_eq _ ((hlam_k _).integrable_posPart), hU_eq _ hlam.integrable_posPart]
    exact ((tendsto_posPart_real_univ hpos_wconv).mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul
        (tendsto_integral_secondMomentSq_posPart hlam_k hlam hpos_wconv hneg_wconv hmom_conv))
  exact tendsto_integral_pratt_of_narrow hpos_wconv ((continuous_const.dist continuous_id).pow 2)
    (continuous_const.add (continuous_const.mul continuous_secondMomentSq))
    (fun _ ↦ sq_nonneg _) (fun ν ↦ dist_sq_le_two_mul_secondMomentSq_add μ ν)
    (fun k ↦ hU_int_m _ (hlam_k k).integrable_posPart) (hU_int_m _ hlam.integrable_posPart)
    hU_lim

/-- Convergence of `∫ ν, dist μ ν ^ 2 ∂negPart (lam_k k)` for every `μ ∈ 𝒫₂(H)` under narrow
convergence of `λ_k^±` and convergence of `M₂²(|λ_k|)`. -/
theorem tendsto_integral_dist_sq_negPart
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam)))
    (μ : TauCeti.WassersteinSpace 2 H) :
    Tendsto (fun k ↦ ∫ ν, dist μ ν ^ 2 ∂negPart (lam_k k)) atTop
      (𝓝 (∫ ν, dist μ ν ^ 2 ∂negPart lam)) := by
  let U : TauCeti.WassersteinSpace 2 H → ℝ := fun ν ↦ 2 * secondMomentSq μ + 2 * secondMomentSq ν
  have hU_int_m (m : Measure (TauCeti.WassersteinSpace 2 H)) [IsFiniteMeasure m]
      (hm : Integrable secondMomentSq m) : Integrable U m :=
    (integrable_const (2 * secondMomentSq μ)).add (hm.const_mul 2)
  have hU_eq (m : Measure (TauCeti.WassersteinSpace 2 H)) [IsFiniteMeasure m]
      (hm : Integrable secondMomentSq m) :
      ∫ ν, U ν ∂m = m.real Set.univ * (2 * secondMomentSq μ) + 2 * ∫ ν, secondMomentSq ν ∂m := by
    dsimp [U]
    rw [integral_add (integrable_const _) (hm.const_mul 2), integral_const, smul_eq_mul,
      integral_const_mul]
  have hU_lim :
      Tendsto (fun k ↦ ∫ ν, U ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, U ν ∂negPart lam)) := by
    simp_rw [hU_eq _ ((hlam_k _).integrable_negPart), hU_eq _ hlam.integrable_negPart]
    exact ((tendsto_negPart_real_univ hneg_wconv).mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul
        (tendsto_integral_secondMomentSq_negPart hlam_k hlam hpos_wconv hneg_wconv hmom_conv))
  exact tendsto_integral_pratt_of_narrow hneg_wconv ((continuous_const.dist continuous_id).pow 2)
    (continuous_const.add (continuous_const.mul continuous_secondMomentSq))
    (fun _ ↦ sq_nonneg _) (fun ν ↦ dist_sq_le_two_mul_secondMomentSq_add μ ν)
    (fun k ↦ hU_int_m _ (hlam_k k).integrable_negPart) (hU_int_m _ hlam.integrable_negPart)
    hU_lim

end MomentAndQuadraticConvergence

section InteractionTermIntegralConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Continuity of the integrated interaction term `∫ ℛ(ν, μ_k) dη_k(ν) → ∫ ℛ(ν, μ) dη(ν)` when
`η_k → η` narrowly with `∫ m₂² dη_k → ∫ m₂² dη < ∞` and `μ_k → μ` in `𝒫₂^w(H)`. -/
theorem tendsto_integral_interactionTerm_of_tendsto_secondMomentSq
    {η_k : ℕ → ProbabilityMeasure (TauCeti.WassersteinSpace 2 H)}
    {η : ProbabilityMeasure (TauCeti.WassersteinSpace 2 H)}
    (hη_narrow : Tendsto η_k atTop (𝓝 η))
    (hη_int_k : ∀ k, Integrable secondMomentSq
      (η_k k : Measure (TauCeti.WassersteinSpace 2 H)))
    (hη_int : Integrable secondMomentSq (η : Measure (TauCeti.WassersteinSpace 2 H)))
    (hmom : Tendsto (fun k ↦ ∫ ν, secondMomentSq ν
        ∂(η_k k : Measure (TauCeti.WassersteinSpace 2 H)))
      atTop (𝓝 (∫ ν, secondMomentSq ν ∂(η : Measure (TauCeti.WassersteinSpace 2 H)))))
    {μ_k : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto μ_k atTop (@nhds _ (weakWassersteinTopology H) μ)) :
    Tendsto (fun k ↦ ∫ ν, interactionTerm ν (μ_k k)
        ∂(η_k k : Measure (TauCeti.WassersteinSpace 2 H)))
      atTop (𝓝 (∫ ν, interactionTerm ν μ ∂(η : Measure (TauCeti.WassersteinSpace 2 H)))) := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  obtain ⟨ξ, ξ₀, hξ_meas, hξ₀_meas, hξ_law, hξ₀_law, hξ_ae⟩ :=
    MeasureTheory.exists_skorohodRepresentation_unitInterval η_k η hη_narrow
  let I : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hI_prob : IsProbabilityMeasure I :=
    ⟨by dsimp [I]; rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  obtain ⟨_, S₀, hS₀⟩ := tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove.1 hμ
  let S : ℝ := max S₀ (secondMomentSq μ)
  have hS_k (k : ℕ) : secondMomentSq (μ_k k) ≤ S := (hS₀ ⟨k, rfl⟩).trans (le_max_left _ _)
  have hS_μ : secondMomentSq μ ≤ S := le_max_right _ _
  have hm2_str : StronglyMeasurable (secondMomentSq : TauCeti.WassersteinSpace 2 H → ℝ) :=
    continuous_secondMomentSq.stronglyMeasurable
  have hf_int_k (k : ℕ) : Integrable (fun t ↦ secondMomentSq (ξ k t)) I := by
    change Integrable (secondMomentSq ∘ ξ k) I
    rw [← integrable_map_measure hm2_str.aestronglyMeasurable (hξ_meas k).aemeasurable, hξ_law k]
    exact hη_int_k k
  have hf_int : Integrable (fun t ↦ secondMomentSq (ξ₀ t)) I := by
    change Integrable (secondMomentSq ∘ ξ₀) I
    rw [← integrable_map_measure hm2_str.aestronglyMeasurable hξ₀_meas.aemeasurable, hξ₀_law]
    exact hη_int
  have hf_eq_k (k : ℕ) :
      ∫ t, secondMomentSq (ξ k t) ∂I =
        ∫ ν, secondMomentSq ν ∂(η_k k : Measure (TauCeti.WassersteinSpace 2 H)) := by
    rw [← hξ_law k, integral_map (hξ_meas k).aemeasurable hm2_str.aestronglyMeasurable]
  have hf_eq :
      ∫ t, secondMomentSq (ξ₀ t) ∂I =
        ∫ ν, secondMomentSq ν ∂(η : Measure (TauCeti.WassersteinSpace 2 H)) := by
    rw [← hξ₀_law, integral_map hξ₀_meas.aemeasurable hm2_str.aestronglyMeasurable]
  have hR_int_eta_k (k : ℕ) :
      Integrable (fun ν ↦ interactionTerm ν (μ_k k))
        (η_k k : Measure (TauCeti.WassersteinSpace 2 H)) := by
    refine ((hη_int_k k).add (integrable_const (secondMomentSq (μ_k k)))).mono'
      (continuous_interactionTerm_left (μ_k k)).aestronglyMeasurable (.of_forall fun ν ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_interactionTerm_le ν (μ_k k)
  have hR_int_eta :
      Integrable (fun ν ↦ interactionTerm ν μ)
        (η : Measure (TauCeti.WassersteinSpace 2 H)) := by
    refine (hη_int.add (integrable_const (secondMomentSq μ))).mono'
      (continuous_interactionTerm_left μ).aestronglyMeasurable (.of_forall fun ν ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_interactionTerm_le ν μ
  have hR_int_k (k : ℕ) : Integrable (fun t ↦ interactionTerm (ξ k t) (μ_k k)) I := by
    change Integrable ((fun ν ↦ interactionTerm ν (μ_k k)) ∘ ξ k) I
    rw [← integrable_map_measure
      (continuous_interactionTerm_left (μ_k k)).stronglyMeasurable.aestronglyMeasurable
      (hξ_meas k).aemeasurable, hξ_law k]
    exact hR_int_eta_k k
  have hR_int : Integrable (fun t ↦ interactionTerm (ξ₀ t) μ) I := by
    change Integrable ((fun ν ↦ interactionTerm ν μ) ∘ ξ₀) I
    rw [← integrable_map_measure
      (continuous_interactionTerm_left μ).stronglyMeasurable.aestronglyMeasurable
      hξ₀_meas.aemeasurable, hξ₀_law]
    exact hR_int_eta
  have hR_eq_k (k : ℕ) :
      ∫ t, interactionTerm (ξ k t) (μ_k k) ∂I =
        ∫ ν, interactionTerm ν (μ_k k) ∂(η_k k : Measure (TauCeti.WassersteinSpace 2 H)) := by
    rw [← hξ_law k, integral_map (hξ_meas k).aemeasurable
      (continuous_interactionTerm_left (μ_k k)).stronglyMeasurable.aestronglyMeasurable]
  have hR_eq :
      ∫ t, interactionTerm (ξ₀ t) μ ∂I =
        ∫ ν, interactionTerm ν μ ∂(η : Measure (TauCeti.WassersteinSpace 2 H)) := by
    rw [← hξ₀_law, integral_map hξ₀_meas.aemeasurable
      (continuous_interactionTerm_left μ).stronglyMeasurable.aestronglyMeasurable]
  let g_k : ℕ → ℝ → ℝ := fun k t ↦ secondMomentSq (ξ k t) + S
  let g : ℝ → ℝ := fun t ↦ secondMomentSq (ξ₀ t) + S
  let h_k : ℕ → ℝ → ℝ := fun k t ↦ interactionTerm (ξ k t) (μ_k k)
  let h : ℝ → ℝ := fun t ↦ interactionTerm (ξ₀ t) μ
  have hg_lim : Tendsto (fun k ↦ ∫ t, g_k k t ∂I) atTop (𝓝 (∫ t, g t ∂I)) := by
    have hgk_eq (k : ℕ) :
        ∫ t, g_k k t ∂I =
          (∫ ν, secondMomentSq ν ∂(η_k k : Measure (TauCeti.WassersteinSpace 2 H))) + S := by
      dsimp [g_k]
      rw [integral_add (hf_int_k k) (integrable_const S), hf_eq_k k, integral_const]
      simp
    have hg_eq :
        ∫ t, g t ∂I =
          (∫ ν, secondMomentSq ν ∂(η : Measure (TauCeti.WassersteinSpace 2 H))) + S := by
      dsimp [g]
      rw [integral_add hf_int (integrable_const S), hf_eq, integral_const]
      simp
    simp_rw [hgk_eq, hg_eq]
    exact hmom.add tendsto_const_nhds
  have hconv_I : Tendsto (fun k ↦ ∫ t, h_k k t ∂I) atTop (𝓝 (∫ t, h t ∂I)) :=
    tendsto_integral_of_dominated_of_tendsto_dom
      (fun k ↦ (hf_int_k k).add (integrable_const S)) (hf_int.add (integrable_const S))
      hR_int_k hR_int
      (hξ_ae.mono fun t ht ↦
        ((continuous_secondMomentSq.tendsto _).comp ht).add tendsto_const_nhds)
      (hξ_ae.mono fun t ht ↦ tendsto_interactionTerm_of_tendsto_strong_weak ht hμ)
      (fun k ↦ .of_forall fun t ↦
        (abs_interactionTerm_le (ξ k t) (μ_k k)).trans (by dsimp [g_k]; linarith [hS_k k]))
      (.of_forall fun t ↦
        (abs_interactionTerm_le (ξ₀ t) μ).trans (by dsimp [g]; linarith [hS_μ]))
      hg_lim
  simpa only [h_k, h, hR_eq_k, hR_eq] using hconv_I

end InteractionTermIntegralConvergence

section GammaLiminfLimsupEquicoercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

private theorem tendsto_integral_interactionTerm_of_pos_mass
    {m_k : ℕ → Measure (TauCeti.WassersteinSpace 2 H)}
    {m : Measure (TauCeti.WassersteinSpace 2 H)}
    [∀ k, IsFiniteMeasure (m_k k)] [IsFiniteMeasure m]
    (hm_pos : 0 < m.real Set.univ)
    (hm_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂(m_k k)) atTop (𝓝 (∫ ν, φ ν ∂m)))
    (hm_int_k : ∀ k, Integrable secondMomentSq (m_k k))
    (hm_int : Integrable secondMomentSq m)
    (hm_mom : Tendsto (fun k ↦ ∫ ν, secondMomentSq ν ∂(m_k k)) atTop
      (𝓝 (∫ ν, secondMomentSq ν ∂m)))
    {μ_k : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto μ_k atTop (@nhds _ (weakWassersteinTopology H) μ)) :
    Tendsto (fun k ↦ ∫ ν, interactionTerm ν (μ_k k) ∂(m_k k)) atTop
      (𝓝 (∫ ν, interactionTerm ν μ ∂m)) := by
  have hm_mass : Tendsto (fun k ↦ (m_k k).real Set.univ) atTop (𝓝 (m.real Set.univ)) := by
    simpa using hm_wconv (BoundedContinuousFunction.const (TauCeti.WassersteinSpace 2 H) (1 : ℝ))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hm_mass.eventually (lt_mem_nhds hm_pos))
  let m_norm (m' : Measure (TauCeti.WassersteinSpace 2 H)) [IsFiniteMeasure m']
      (hm' : 0 < m'.real Set.univ) : ProbabilityMeasure (TauCeti.WassersteinSpace 2 H) :=
    ⟨(m' Set.univ)⁻¹ • m', ⟨by
      have hne0 : m' Set.univ ≠ 0 := by
        intro h0
        have : m'.real Set.univ = 0 := by simp [Measure.real, h0]
        linarith
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne0 (measure_ne_top m' _)]⟩⟩
  have hm_norm_int (m' : Measure (TauCeti.WassersteinSpace 2 H)) [IsFiniteMeasure m']
      (hm' : 0 < m'.real Set.univ) {f : TauCeti.WassersteinSpace 2 H → ℝ}
      (hf : Integrable f m') :
      Integrable f (m_norm m' hm' : Measure (TauCeti.WassersteinSpace 2 H)) := by
    change Integrable f ((m' Set.univ)⁻¹ • m')
    have hne0 : m' Set.univ ≠ 0 := by
      intro h0
      have : m'.real Set.univ = 0 := by simp [Measure.real, h0]
      linarith
    exact hf.smul_measure (ENNReal.inv_ne_top.2 hne0)
  have hm_norm_eval (m' : Measure (TauCeti.WassersteinSpace 2 H)) [IsFiniteMeasure m']
      (hm' : 0 < m'.real Set.univ) (f : TauCeti.WassersteinSpace 2 H → ℝ) :
      ∫ ν, f ν ∂(m_norm m' hm' : Measure (TauCeti.WassersteinSpace 2 H)) =
        (m'.real Set.univ)⁻¹ * ∫ ν, f ν ∂m' := by
    change ∫ ν, f ν ∂((m' Set.univ)⁻¹ • m') = _
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, Measure.real]
  let η_k : ℕ → ProbabilityMeasure (TauCeti.WassersteinSpace 2 H) := fun j ↦
    m_norm (m_k (j + K₀)) (hK₀ (j + K₀) (Nat.le_add_left K₀ j))
  let η : ProbabilityMeasure (TauCeti.WassersteinSpace 2 H) := m_norm m hm_pos
  have hη_narrow : Tendsto η_k atTop (𝓝 η) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have h1 : Tendsto (fun j ↦ ∫ ν, φ ν ∂(m_k (j + K₀))) atTop (𝓝 (∫ ν, φ ν ∂m)) :=
      (hm_wconv φ).comp (tendsto_add_atTop_nat K₀)
    have h2 : Tendsto (fun j ↦ ((m_k (j + K₀)).real Set.univ)⁻¹) atTop (𝓝 ((m.real Set.univ)⁻¹)) :=
      ((hm_mass.comp (tendsto_add_atTop_nat K₀)).inv₀ hm_pos.ne')
    have heq_j (j : ℕ) :
        ∫ ν, φ ν ∂(η_k j : Measure (TauCeti.WassersteinSpace 2 H)) =
          ((m_k (j + K₀)).real Set.univ)⁻¹ * ∫ ν, φ ν ∂(m_k (j + K₀)) :=
      hm_norm_eval _ (hK₀ (j + K₀) (Nat.le_add_left K₀ j)) φ
    have heq_0 :
        ∫ ν, φ ν ∂(η : Measure (TauCeti.WassersteinSpace 2 H)) =
          (m.real Set.univ)⁻¹ * ∫ ν, φ ν ∂m :=
      hm_norm_eval _ hm_pos φ
    simp_rw [heq_j, heq_0]
    exact h2.mul h1
  have hη_mom :
      Tendsto (fun j ↦ ∫ ν, secondMomentSq ν ∂(η_k j : Measure (TauCeti.WassersteinSpace 2 H)))
        atTop (𝓝 (∫ ν, secondMomentSq ν ∂(η : Measure (TauCeti.WassersteinSpace 2 H)))) := by
    have h1 : Tendsto (fun j ↦ ∫ ν, secondMomentSq ν ∂(m_k (j + K₀))) atTop
        (𝓝 (∫ ν, secondMomentSq ν ∂m)) :=
      hm_mom.comp (tendsto_add_atTop_nat K₀)
    have h2 : Tendsto (fun j ↦ ((m_k (j + K₀)).real Set.univ)⁻¹) atTop (𝓝 ((m.real Set.univ)⁻¹)) :=
      ((hm_mass.comp (tendsto_add_atTop_nat K₀)).inv₀ hm_pos.ne')
    have heq_j (j : ℕ) :
        ∫ ν, secondMomentSq ν ∂(η_k j : Measure (TauCeti.WassersteinSpace 2 H)) =
          ((m_k (j + K₀)).real Set.univ)⁻¹ * ∫ ν, secondMomentSq ν ∂(m_k (j + K₀)) :=
      hm_norm_eval _ (hK₀ (j + K₀) (Nat.le_add_left K₀ j)) secondMomentSq
    have heq_0 :
        ∫ ν, secondMomentSq ν ∂(η : Measure (TauCeti.WassersteinSpace 2 H)) =
          (m.real Set.univ)⁻¹ * ∫ ν, secondMomentSq ν ∂m :=
      hm_norm_eval _ hm_pos secondMomentSq
    simp_rw [heq_j, heq_0]
    exact h2.mul h1
  have hshift := tendsto_integral_interactionTerm_of_tendsto_secondMomentSq hη_narrow
    (fun j ↦ hm_norm_int _ (hK₀ (j + K₀) (Nat.le_add_left K₀ j)) (hm_int_k (j + K₀)))
    (hm_norm_int _ hm_pos hm_int) hη_mom (hμ.comp (tendsto_add_atTop_nat K₀))
  have hmul :
      Tendsto (fun j ↦ (m_k (j + K₀)).real Set.univ *
          ∫ ν, interactionTerm ν (μ_k (j + K₀))
            ∂(η_k j : Measure (TauCeti.WassersteinSpace 2 H)))
        atTop (𝓝 (m.real Set.univ * ∫ ν, interactionTerm ν μ
            ∂(η : Measure (TauCeti.WassersteinSpace 2 H)))) :=
    (hm_mass.comp (tendsto_add_atTop_nat K₀)).mul hshift
  have hsimp_j (j : ℕ) :
      (m_k (j + K₀)).real Set.univ *
          ∫ ν, interactionTerm ν (μ_k (j + K₀))
            ∂(η_k j : Measure (TauCeti.WassersteinSpace 2 H)) =
        ∫ ν, interactionTerm ν (μ_k (j + K₀)) ∂(m_k (j + K₀)) := by
    rw [hm_norm_eval _ (hK₀ (j + K₀) (Nat.le_add_left K₀ j))
        (fun ν ↦ interactionTerm ν (μ_k (j + K₀))),
      ← mul_assoc, mul_inv_cancel₀ (hK₀ (j + K₀) (Nat.le_add_left K₀ j)).ne', one_mul]
  have hsimp_0 :
      m.real Set.univ *
          ∫ ν, interactionTerm ν μ ∂(η : Measure (TauCeti.WassersteinSpace 2 H)) =
        ∫ ν, interactionTerm ν μ ∂m := by
    rw [hm_norm_eval _ hm_pos (fun ν ↦ interactionTerm ν μ), ← mul_assoc,
      mul_inv_cancel₀ hm_pos.ne', one_mul]
  simp_rw [hsimp_j, hsimp_0] at hmul
  exact (tendsto_add_atTop_iff_nat K₀).1 hmul

omit [InnerProductSpace ℝ H] in
private theorem barycenterEnergy_expansion_split
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass : signedTotalMass lam = 1) (hlam : HasFiniteSignedSecondMoment lam)
    (μ : TauCeti.WassersteinSpace 2 H) :
    barycenterEnergy lam μ =
      secondMomentSq μ +
        ((∫ ν, secondMomentSq ν ∂posPart lam - ∫ ν, secondMomentSq ν ∂negPart lam) +
          (∫ ν, interactionTerm ν μ ∂posPart lam - ∫ ν, interactionTerm ν μ ∂negPart lam)) := by
  rw [barycenterEnergy_eq_secondMomentSq_add_integral_interactionTerm hmass hlam μ,
    integral_add hlam.integrable_posPart (integrable_interactionTerm_posPart hlam μ),
    integral_add hlam.integrable_negPart (integrable_interactionTerm_negPart hlam μ)]
  ring

private theorem tendsto_residual_interaction_gamma
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam)))
    {μ_k : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto μ_k atTop (@nhds _ (weakWassersteinTopology H) μ)) :
    Tendsto (fun k ↦
        (∫ ν, secondMomentSq ν ∂posPart (lam_k k) - ∫ ν, secondMomentSq ν ∂negPart (lam_k k)) +
          (∫ ν, interactionTerm ν (μ_k k) ∂posPart (lam_k k) -
            ∫ ν, interactionTerm ν (μ_k k) ∂negPart (lam_k k)))
      atTop
      (𝓝 ((∫ ν, secondMomentSq ν ∂posPart lam - ∫ ν, secondMomentSq ν ∂negPart lam) +
        (∫ ν, interactionTerm ν μ ∂posPart lam - ∫ ν, interactionTerm ν μ ∂negPart lam))) := by
  have hmass : signedTotalMass lam = 1 :=
    signedTotalMass_eq_one_of_tendsto hmass_k hpos_wconv hneg_wconv
  have hpos_mom :=
    tendsto_integral_secondMomentSq_posPart hlam_k hlam hpos_wconv hneg_wconv hmom_conv
  have hneg_mom :=
    tendsto_integral_secondMomentSq_negPart hlam_k hlam hpos_wconv hneg_wconv hmom_conv
  have hpos_univ : 0 < (posPart lam).real Set.univ := by
    have h1 : (posPart lam).real Set.univ - (negPart lam).real Set.univ = 1 := by
      rw [← signedTotalMass_def, hmass]
    have hneg : 0 ≤ (negPart lam).real Set.univ := measureReal_nonneg
    linarith
  have hpos_inter :
      Tendsto (fun k ↦ ∫ ν, interactionTerm ν (μ_k k) ∂posPart (lam_k k)) atTop
        (𝓝 (∫ ν, interactionTerm ν μ ∂posPart lam)) :=
    tendsto_integral_interactionTerm_of_pos_mass hpos_univ hpos_wconv
      (fun k ↦ (hlam_k k).integrable_posPart) hlam.integrable_posPart hpos_mom hμ
  have hneg_inter :
      Tendsto (fun k ↦ ∫ ν, interactionTerm ν (μ_k k) ∂negPart (lam_k k)) atTop
        (𝓝 (∫ ν, interactionTerm ν μ ∂negPart lam)) := by
    rcases (measureReal_nonneg (μ := negPart lam) (s := Set.univ)).eq_or_lt with hneg0 | hneg_pos
    · have hneg_univ : (negPart lam) Set.univ = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).1 hneg0.symm).resolve_right (measure_ne_top _ _)
      have hneg_zero : negPart lam = 0 := Measure.measure_univ_eq_zero.1 hneg_univ
      rw [hneg_zero, integral_zero_measure]
      obtain ⟨_, S₀, hS₀⟩ := tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove.1 hμ
      let S : ℝ := max S₀ 0
      have hS_k (k : ℕ) : secondMomentSq (μ_k k) ≤ S := (hS₀ ⟨k, rfl⟩).trans (le_max_left _ _)
      have hneg_mass' : Tendsto (fun k ↦ (negPart (lam_k k)).real Set.univ) atTop (𝓝 0) := by
        simpa [hneg_zero] using tendsto_negPart_real_univ hneg_wconv
      have hneg_mom' :
          Tendsto (fun k ↦ ∫ ν, secondMomentSq ν ∂negPart (lam_k k)) atTop (𝓝 0) := by
        simpa [hneg_zero] using hneg_mom
      have hbd_lim :
          Tendsto (fun k ↦ ∫ ν, secondMomentSq ν ∂negPart (lam_k k) +
              S * (negPart (lam_k k)).real Set.univ) atTop (𝓝 0) := by
        simpa using hneg_mom'.add (tendsto_const_nhds.mul hneg_mass')
      refine (tendsto_zero_iff_abs_tendsto_zero _).2
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd_lim
          (fun _ ↦ abs_nonneg _) fun k ↦ ?_)
      have hdom (ν : TauCeti.WassersteinSpace 2 H) :
          |interactionTerm ν (μ_k k)| ≤ secondMomentSq ν + S :=
        (abs_interactionTerm_le ν (μ_k k)).trans (by linarith [hS_k k])
      calc |∫ ν, interactionTerm ν (μ_k k) ∂negPart (lam_k k)|
          ≤ ∫ ν, |interactionTerm ν (μ_k k)| ∂negPart (lam_k k) := abs_integral_le_integral_abs
        _ ≤ ∫ ν, (secondMomentSq ν + S) ∂negPart (lam_k k) :=
            integral_mono (integrable_interactionTerm_negPart (hlam_k k) (μ_k k)).abs
              ((hlam_k k).integrable_negPart.add (integrable_const S)) hdom
        _ = ∫ ν, secondMomentSq ν ∂negPart (lam_k k) + S * (negPart (lam_k k)).real Set.univ := by
            rw [integral_add (hlam_k k).integrable_negPart (integrable_const S), integral_const,
              smul_eq_mul, mul_comm]
    · exact tendsto_integral_interactionTerm_of_pos_mass hneg_pos hneg_wconv
        (fun k ↦ (hlam_k k).integrable_negPart) hlam.integrable_negPart hneg_mom hμ
  exact (hpos_mom.sub hneg_mom).add (hpos_inter.sub hneg_inter)

private theorem isBounded_barycenterEnergy_of_tendsto_weak
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam)))
    {μ_k : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto μ_k atTop (@nhds _ (weakWassersteinTopology H) μ)) :
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ barycenterEnergy (lam_k k) (μ_k k)) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ barycenterEnergy (lam_k k) (μ_k k)) := by
  have hres := tendsto_residual_interaction_gamma hmass_k hlam_k hlam hpos_wconv hneg_wconv
    hmom_conv hμ
  obtain ⟨_, S, hS⟩ := tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove.1 hμ
  let I : ℕ → ℝ := fun k ↦
    (∫ ν, secondMomentSq ν ∂posPart (lam_k k) - ∫ ν, secondMomentSq ν ∂negPart (lam_k k)) +
      (∫ ν, interactionTerm ν (μ_k k) ∂posPart (lam_k k) -
        ∫ ν, interactionTerm ν (μ_k k) ∂negPart (lam_k k))
  have hI_ge := hres.isBoundedUnder_ge
  have hI_le := hres.isBoundedUnder_le
  obtain ⟨B₁, hB₁⟩ := hI_ge
  obtain ⟨B₂, hB₂⟩ := hI_le
  have heq (k : ℕ) : barycenterEnergy (lam_k k) (μ_k k) = secondMomentSq (μ_k k) + I k :=
    barycenterEnergy_expansion_split (hmass_k k) (hlam_k k) (μ_k k)
  refine ⟨⟨B₁, eventually_map.2 ?_⟩, ⟨S + B₂, eventually_map.2 ?_⟩⟩
  · filter_upwards [eventually_map.1 hB₁] with k hk
    rw [heq k]
    linarith [secondMomentSq_nonneg (μ_k k)]
  · filter_upwards [eventually_map.1 hB₂] with k hk
    rw [heq k]
    linarith [hS ⟨k, rfl⟩]

/-- Sequential `Γ`-liminf inequality in `𝒫₂^w(H)` for `barycenterEnergy (lam_k k)` toward
`barycenterEnergy lam` under `\eqref{hyp:wconv}` and `\eqref{hyp:moment}`. -/
theorem barycenterEnergy_le_liminf_gamma
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam)))
    {μ_k : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto μ_k atTop (@nhds _ (weakWassersteinTopology H) μ)) :
    barycenterEnergy lam μ ≤ liminf (fun k ↦ barycenterEnergy (lam_k k) (μ_k k)) atTop := by
  have hmass : signedTotalMass lam = 1 :=
    signedTotalMass_eq_one_of_tendsto hmass_k hpos_wconv hneg_wconv
  have hres := tendsto_residual_interaction_gamma hmass_k hlam_k hlam hpos_wconv hneg_wconv
    hmom_conv hμ
  obtain ⟨_, S, hS⟩ := tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove.1 hμ
  let I : ℕ → ℝ := fun k ↦
    (∫ ν, secondMomentSq ν ∂posPart (lam_k k) - ∫ ν, secondMomentSq ν ∂negPart (lam_k k)) +
      (∫ ν, interactionTerm ν (μ_k k) ∂posPart (lam_k k) -
        ∫ ν, interactionTerm ν (μ_k k) ∂negPart (lam_k k))
  let I₀ : ℝ :=
    (∫ ν, secondMomentSq ν ∂posPart lam - ∫ ν, secondMomentSq ν ∂negPart lam) +
      (∫ ν, interactionTerm ν μ ∂posPart lam - ∫ ν, interactionTerm ν μ ∂negPart lam)
  have hu1 : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ secondMomentSq (μ_k k)) :=
    ⟨0, eventually_map.2 (.of_forall fun k ↦ secondMomentSq_nonneg (μ_k k))⟩
  have hu2 : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ secondMomentSq (μ_k k)) :=
    ⟨S, eventually_map.2 (.of_forall fun k ↦ hS ⟨k, rfl⟩)⟩
  have hadd := le_liminf_add hu1 hu2 hres.isBoundedUnder_ge hres.isCoboundedUnder_ge
  have hmom := secondMomentSq_le_liminf_of_tendsto_weakWassersteinTopology hμ
  rw [hres.liminf_eq] at hadd
  have hfun_eq : (fun k ↦ barycenterEnergy (lam_k k) (μ_k k)) =
      (fun k ↦ secondMomentSq (μ_k k)) + I :=
    funext fun k ↦ barycenterEnergy_expansion_split (hmass_k k) (hlam_k k) (μ_k k)
  rw [barycenterEnergy_expansion_split hmass hlam μ, hfun_eq]
  exact (add_le_add_left hmom I₀).trans (by linarith)

omit [InnerProductSpace ℝ H] in
/-- Pointwise convergence of the approximating energies along a constant sequence `μ_k := μ`. -/
theorem tendsto_barycenterEnergy_const
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam)))
    (μ : TauCeti.WassersteinSpace 2 H) :
    Tendsto (fun k ↦ barycenterEnergy (lam_k k) μ) atTop (𝓝 (barycenterEnergy lam μ)) := by
  simp_rw [barycenterEnergy_def]
  exact (tendsto_integral_dist_sq_posPart hlam_k hlam hpos_wconv hneg_wconv hmom_conv μ).sub
    (tendsto_integral_dist_sq_negPart hlam_k hlam hpos_wconv hneg_wconv hmom_conv μ)

omit [InnerProductSpace ℝ H] in
/-- Constant-sequence `Γ`-limsup inequality for `barycenterEnergy (lam_k k)` toward
`barycenterEnergy lam`. -/
theorem limsup_barycenterEnergy_const_le
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam)))
    (μ : TauCeti.WassersteinSpace 2 H) :
    limsup (fun k ↦ barycenterEnergy (lam_k k) μ) atTop ≤ barycenterEnergy lam μ :=
  (tendsto_barycenterEnergy_const hlam_k hlam hpos_wconv hneg_wconv hmom_conv μ).limsup_eq.le

/-- Equicoercivity of the approximating energy sequence `(k, μ) ↦ barycenterEnergy (lam_k k) μ`
with respect to the weak Wasserstein topology `𝒫₂^w(H)`. -/
theorem isEquicoerciveSeq_barycenterEnergy
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam))) :
    IsEquicoerciveSeq (weakWassersteinTopology H) (fun k μ ↦ barycenterEnergy (lam_k k) μ) := by
  obtain ⟨M₁', hM₁'⟩ := bddAbove_totalVariationMass_of_tendsto hpos_wconv hneg_wconv
  obtain ⟨M₂', hM₂'⟩ := bddAbove_totalVariationSecondMomentSq_of_tendsto hmom_conv
  let M₁ : ℝ := max M₁' 0
  let M₂ : ℝ := max M₂' 0
  have hM₁_k (k : ℕ) : totalVariationMass (lam_k k) ≤ M₁ :=
    (hM₁' ⟨k, rfl⟩).trans (le_max_left _ _)
  have hM₂_k (k : ℕ) : totalVariationSecondMomentSq (lam_k k) ≤ M₂ :=
    (hM₂' ⟨k, rfl⟩).trans (le_max_left _ _)
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  rw [isEquicoerciveSeq_iff]
  intro t_val
  let C : ℝ := 2 * (t_val + (1 + 2 * M₁) * M₂)
  let K : Set (TauCeti.WassersteinSpace 2 H) := {μ | secondMomentSq μ ≤ C}
  refine ⟨K, (isRelativelySeqCompact_weakWasserstein_iff_bddAbove K).2
    ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact hμ⟩, fun k μ hle ↦ ?_⟩
  have hlow := lower_bound_barycenterEnergy (hmass_k k) (hlam_k k) μ
  have htv_mul :
      (1 + 2 * totalVariationMass (lam_k k)) * totalVariationSecondMomentSq (lam_k k) ≤
        (1 + 2 * M₁) * M₂ :=
    mul_le_mul (by linarith [hM₁_k k]) (hM₂_k k) (totalVariationSecondMomentSq_nonneg _)
      (by linarith)
  change secondMomentSq μ ≤ C
  dsimp only [C]
  linarith

end GammaLiminfLimsupEquicoercive

section MainGammaConvergenceTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **Theorem 1.2-(i)** (Weak `Γ`-convergence): under `\eqref{eq:hypotheses}`, `\eqref{hyp:wconv}`,
and `\eqref{hyp:moment}`, `barycenterEnergy (lam_k k)` `Γ`-converges to `barycenterEnergy lam` in
the weak Wasserstein topology `𝒫₂^w(H)`. -/
theorem tendstoGamma_barycenterEnergy_weak
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam))) :
    @TauCeti.TendstoGamma (TauCeti.WassersteinSpace 2 H) (weakWassersteinTopology H)
      (fun k μ ↦ (barycenterEnergy (lam_k k) μ : EReal))
      (fun μ ↦ (barycenterEnergy lam μ : EReal)) :=
  @TauCeti.TendstoGamma.mk (TauCeti.WassersteinSpace 2 H) (weakWassersteinTopology H)
    (fun k μ ↦ (barycenterEnergy (lam_k k) μ : EReal))
    (fun μ ↦ (barycenterEnergy lam μ : EReal))
    (fun μ μ_k hμ ↦ by
      have hinf := barycenterEnergy_le_liminf_gamma hmass_k hlam_k hlam hpos_wconv hneg_wconv
        hmom_conv hμ
      have hbd := isBounded_barycenterEnergy_of_tendsto_weak hmass_k hlam_k hlam hpos_wconv
        hneg_wconv hmom_conv hμ
      exact coe_le_liminf_ereal_of_le_liminf hbd.1 hinf)
    (fun μ ↦ by
      refine ⟨fun _ ↦ μ, tendsto_weakWasserstein_of_tendsto tendsto_const_nhds, ?_⟩
      have hlim :
          Tendsto (fun k ↦ (barycenterEnergy (lam_k k) μ : EReal)) atTop
            (𝓝 (barycenterEnergy lam μ : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp
          (tendsto_barycenterEnergy_const hlam_k hlam hpos_wconv hneg_wconv hmom_conv μ)
      exact hlim.limsup_eq.le)

/-- **Theorem 1.2-(i)** (Strong `Γ`-convergence): under `\eqref{eq:hypotheses}`,
`\eqref{hyp:wconv}`, and `\eqref{hyp:moment}`, `barycenterEnergy (lam_k k)` `Γ`-converges to
`barycenterEnergy lam` with respect to the strong `2`-Wasserstein metric topology on `𝒫₂(H)`. -/
theorem tendstoGamma_barycenterEnergy_strong
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam))) :
    TauCeti.TendstoGamma
      (fun k μ ↦ (barycenterEnergy (lam_k k) μ : EReal))
      (fun μ ↦ (barycenterEnergy lam μ : EReal)) where
  le_liminf μ μ_k hμ :=
    @TauCeti.TendstoGamma.le_liminf _ (weakWassersteinTopology H) _ _
      (tendstoGamma_barycenterEnergy_weak hmass_k hlam_k hlam hpos_wconv hneg_wconv hmom_conv)
      _ _ (tendsto_weakWasserstein_of_tendsto hμ)
  exists_tendsto_limsup_le μ := by
    refine ⟨fun _ ↦ μ, tendsto_const_nhds, ?_⟩
    have hlim :
        Tendsto (fun k ↦ (barycenterEnergy (lam_k k) μ : EReal)) atTop
          (𝓝 (barycenterEnergy lam μ : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (tendsto_barycenterEnergy_const hlam_k hlam hpos_wconv hneg_wconv hmom_conv μ)
    exact hlim.limsup_eq.le

/-- **Theorem 1.2-(i)** (Mosco convergence): `barycenterEnergy (lam_k k)` Mosco-converges to
`barycenterEnergy lam` with respect to the weak topology of `𝒫₂^w(H)` and the strong `W₂`
topology. -/
theorem isMoscoConvergent_barycenterEnergy
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam))) :
    IsMoscoConvergent (weakWassersteinTopology H) inferInstance
      (fun k μ ↦ barycenterEnergy (lam_k k) μ) (barycenterEnergy lam) :=
  (isMoscoConvergent_iff_tendstoGamma_wasserstein _ _).2
    ⟨tendstoGamma_barycenterEnergy_weak hmass_k hlam_k hlam hpos_wconv hneg_wconv hmom_conv,
      tendstoGamma_barycenterEnergy_strong hmass_k hlam_k hlam hpos_wconv hneg_wconv hmom_conv⟩

/-- **Theorem 1.2-(ii)**: any sequence of global minimizers `(μ_k)` of `barycenterEnergy (lam_k k)`
is relatively sequentially compact in the weak Wasserstein topology `𝒫₂^w(H)`. -/
theorem isRelativelySeqCompact_minimizers_barycenterEnergy
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam)))
    {μ_k : ℕ → TauCeti.WassersteinSpace 2 H}
    (hmin : ∀ k, IsMinOn (barycenterEnergy (lam_k k)) Set.univ (μ_k k)) :
    IsRelativelySeqCompact (weakWassersteinTopology H) (Set.range μ_k) := by
  obtain ⟨M₂, hM₂⟩ := bddAbove_totalVariationSecondMomentSq_of_tendsto hmom_conv
  have heq := isEquicoerciveSeq_barycenterEnergy hmass_k hlam_k hpos_wconv hneg_wconv hmom_conv
  refine heq.isRelativelySeqCompact_of_le (t_val := M₂) fun k ↦ ?_
  calc barycenterEnergy (lam_k k) (μ_k k)
      ≤ barycenterEnergy (lam_k k) zeroDirac := hmin k (Set.mem_univ zeroDirac)
    _ = ∫ ν, dist zeroDirac ν ^ 2 ∂posPart (lam_k k) -
          ∫ ν, dist zeroDirac ν ^ 2 ∂negPart (lam_k k) := barycenterEnergy_def _ _
    _ ≤ ∫ ν, dist zeroDirac ν ^ 2 ∂posPart (lam_k k) := by
        have hneg_nn : 0 ≤ ∫ ν, dist zeroDirac ν ^ 2 ∂negPart (lam_k k) :=
          integral_nonneg fun ν ↦ sq_nonneg _
        linarith
    _ = ∫ ν, secondMomentSq ν ∂posPart (lam_k k) := by
        refine integral_congr_ae (.of_forall fun ν ↦ ?_)
        dsimp only
        rw [dist_comm, secondMomentSq_eq_dist_sq_dirac]
    _ ≤ totalVariationSecondMomentSq (lam_k k) := by
        rw [totalVariationSecondMomentSq_def,
          integral_totalVariationMeasure ((hasFiniteSignedSecondMoment_iff _).1 (hlam_k k))]
        have hneg_nn : 0 ≤ ∫ ν, secondMomentSq ν ∂negPart (lam_k k) :=
          integral_nonneg fun ν ↦ secondMomentSq_nonneg ν
        linarith
    _ ≤ M₂ := hM₂ ⟨k, rfl⟩

/-- **Theorem 1.2-(iii)** (Cluster points of minimizers and value convergence along
subsequences): if `(μ_k)` are global minimizers of `barycenterEnergy (lam_k k)` and a subsequence
`μ_k ∘ φ` converges to `μ_bar` in `𝒫₂^w(H)`, then `μ_bar` minimizes `barycenterEnergy lam` and
`barycenterEnergy (lam_k (φ j)) (μ_k (φ j)) → barycenterEnergy lam μ_bar` equals
`⨅ μ, barycenterEnergy lam μ`. -/
theorem isMinOn_and_tendsto_barycenterEnergy_of_subseq_minimizers
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam)))
    {μ_k : ℕ → TauCeti.WassersteinSpace 2 H}
    (hmin : ∀ k, IsMinOn (barycenterEnergy (lam_k k)) Set.univ (μ_k k))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ_bar : TauCeti.WassersteinSpace 2 H}
    (hμ_sub : Tendsto (μ_k ∘ φ) atTop (@nhds _ (weakWassersteinTopology H) μ_bar)) :
    IsMinOn (barycenterEnergy lam) Set.univ μ_bar ∧
      Tendsto (fun j ↦ barycenterEnergy (lam_k (φ j)) (μ_k (φ j))) atTop
        (𝓝 (barycenterEnergy lam μ_bar)) ∧
      barycenterEnergy lam μ_bar = ⨅ μ, barycenterEnergy lam μ := by
  have hγ := tendstoGamma_barycenterEnergy_weak hmass_k hlam_k hlam hpos_wconv hneg_wconv hmom_conv
  have hmin_ereal :
      ∀ k, @IsMinOn (TauCeti.WassersteinSpace 2 H) EReal _
        (fun μ ↦ (barycenterEnergy (lam_k k) μ : EReal)) Set.univ (μ_k k) :=
    fun k μ hμ ↦ EReal.coe_le_coe_iff.2 (hmin k hμ)
  have hmin_bar_ereal :=
    @TauCeti.TendstoGamma.isMinOn_of_tendsto _ (weakWassersteinTopology H) _ _ _ hγ hmin_ereal
      _ hφ _ hμ_sub
  have hmin_bar : IsMinOn (barycenterEnergy lam) Set.univ μ_bar :=
    fun μ hμ ↦ EReal.coe_le_coe_iff.1 (hmin_bar_ereal hμ)
  have hsub_pos (ψ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ) :
      Tendsto (fun j ↦ ∫ ν, ψ ν ∂posPart (lam_k (φ j))) atTop (𝓝 (∫ ν, ψ ν ∂posPart lam)) :=
    (hpos_wconv ψ).comp hφ
  have hsub_neg (ψ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ) :
      Tendsto (fun j ↦ ∫ ν, ψ ν ∂negPart (lam_k (φ j))) atTop (𝓝 (∫ ν, ψ ν ∂negPart lam)) :=
    (hneg_wconv ψ).comp hφ
  have hsub_mom :
      Tendsto (fun j ↦ totalVariationSecondMomentSq (lam_k (φ j))) atTop
        (𝓝 (totalVariationSecondMomentSq lam)) :=
    hmom_conv.comp hφ
  have hinf := barycenterEnergy_le_liminf_gamma (fun j ↦ hmass_k (φ j)) (fun j ↦ hlam_k (φ j))
    hlam hsub_pos hsub_neg hsub_mom hμ_sub
  have hbd := isBounded_barycenterEnergy_of_tendsto_weak (fun j ↦ hmass_k (φ j))
    (fun j ↦ hlam_k (φ j)) hlam hsub_pos hsub_neg hsub_mom hμ_sub
  have hconst_lim := (tendsto_barycenterEnergy_const hlam_k hlam hpos_wconv hneg_wconv
    hmom_conv μ_bar).comp hφ
  have hsup :
      limsup (fun j ↦ barycenterEnergy (lam_k (φ j)) (μ_k (φ j))) atTop ≤
        barycenterEnergy lam μ_bar := by
    rw [← hconst_lim.limsup_eq]
    exact limsup_le_limsup (.of_forall fun j ↦ hmin (φ j) (Set.mem_univ μ_bar))
      hbd.1.isCoboundedUnder_le hconst_lim.isBoundedUnder_le
  have hval_lim :
      Tendsto (fun j ↦ barycenterEnergy (lam_k (φ j)) (μ_k (φ j))) atTop
        (𝓝 (barycenterEnergy lam μ_bar)) :=
    tendsto_of_le_liminf_of_limsup_le hinf hsup hbd.2 hbd.1
  have hiInf_eq : barycenterEnergy lam μ_bar = ⨅ μ, barycenterEnergy lam μ := by
    have : Nonempty (TauCeti.WassersteinSpace 2 H) := ⟨zeroDirac⟩
    have hbdd : BddBelow (Set.range (barycenterEnergy lam)) :=
      ⟨barycenterEnergy lam μ_bar, by rintro _ ⟨μ, rfl⟩; exact hmin_bar (Set.mem_univ μ)⟩
    exact le_antisymm (le_ciInf fun μ ↦ hmin_bar (Set.mem_univ μ)) (ciInf_le hbdd μ_bar)
  exact ⟨hmin_bar, hval_lim, hiInf_eq⟩

/-- Full-sequence convergence of minimal energy values along any sequence of global minimizers:
`barycenterEnergy (lam_k k) (μ_k k) → ⨅ μ, barycenterEnergy lam μ`. -/
theorem tendsto_barycenterEnergy_minimizers_iInf
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam)))
    {μ_k : ℕ → TauCeti.WassersteinSpace 2 H}
    (hmin : ∀ k, IsMinOn (barycenterEnergy (lam_k k)) Set.univ (μ_k k)) :
    Tendsto (fun k ↦ barycenterEnergy (lam_k k) (μ_k k)) atTop
      (𝓝 (⨅ μ, barycenterEnergy lam μ)) := by
  have hcomp := isRelativelySeqCompact_minimizers_barycenterEnergy hmass_k hlam_k hpos_wconv
    hneg_wconv hmom_conv hmin
  refine Filter.tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  obtain ⟨μ_bar, χ, hχ_mono, hχ_lim⟩ :=
    (isRelativelySeqCompact_iff _ _).1 hcomp (μ_k ∘ ψ) fun j ↦ ⟨ψ j, rfl⟩
  have hcomp_tendsto : Tendsto (ψ ∘ χ) atTop atTop := hψ.comp hχ_mono.tendsto_atTop
  have hχ_lim' :
      Tendsto (μ_k ∘ (ψ ∘ χ)) atTop (@nhds _ (weakWassersteinTopology H) μ_bar) :=
    hχ_lim
  obtain ⟨_, hval_lim, hiInf_eq⟩ := isMinOn_and_tendsto_barycenterEnergy_of_subseq_minimizers
    hmass_k hlam_k hlam hpos_wconv hneg_wconv hmom_conv hmin hcomp_tendsto hχ_lim'
  rw [hiInf_eq] at hval_lim
  exact ⟨χ, hval_lim⟩

/-- Full-sequence convergence of infimal energies `⨅ μ, barycenterEnergy (lam_k k) μ` to
`⨅ μ, barycenterEnergy lam μ`. -/
theorem tendsto_iInf_barycenterEnergy
    {lam_k : ℕ → SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass_k : ∀ k, signedTotalMass (lam_k k) = 1)
    (hlam_k : ∀ k, HasFiniteSignedSecondMoment (lam_k k))
    (hlam : HasFiniteSignedSecondMoment lam)
    (hpos_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂posPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂posPart lam)))
    (hneg_wconv : ∀ φ : BoundedContinuousFunction (TauCeti.WassersteinSpace 2 H) ℝ,
      Tendsto (fun k ↦ ∫ ν, φ ν ∂negPart (lam_k k)) atTop (𝓝 (∫ ν, φ ν ∂negPart lam)))
    (hmom_conv : Tendsto (fun k ↦ totalVariationSecondMomentSq (lam_k k)) atTop
      (𝓝 (totalVariationSecondMomentSq lam))) :
    Tendsto (fun k ↦ ⨅ μ, barycenterEnergy (lam_k k) μ) atTop
      (𝓝 (⨅ μ, barycenterEnergy lam μ)) := by
  choose μ_k hμ_k using fun k ↦ exists_minimizer_barycenterEnergy (hmass_k k) (hlam_k k)
  have hmin : ∀ k, IsMinOn (barycenterEnergy (lam_k k)) Set.univ (μ_k k) :=
    fun k μ _ ↦ hμ_k k μ
  have heq (k : ℕ) : (⨅ μ, barycenterEnergy (lam_k k) μ) = barycenterEnergy (lam_k k) (μ_k k) := by
    have : Nonempty (TauCeti.WassersteinSpace 2 H) := ⟨zeroDirac⟩
    have hbdd : BddBelow (Set.range (barycenterEnergy (lam_k k))) :=
      ⟨barycenterEnergy (lam_k k) (μ_k k), by rintro _ ⟨μ, rfl⟩; exact hμ_k k μ⟩
    exact le_antisymm (ciInf_le hbdd (μ_k k)) (le_ciInf fun μ ↦ hμ_k k μ)
  simp_rw [heq]
  exact tendsto_barycenterEnergy_minimizers_iInf hmass_k hlam_k hlam hpos_wconv hneg_wconv
    hmom_conv hmin

end MainGammaConvergenceTheorem

end Papers.arxiv_2411_06838
