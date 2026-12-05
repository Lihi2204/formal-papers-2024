module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritika Singhal, N. Shravan Kumar,
   "Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl transform",
   arXiv:2410.09462, https://arxiv.org/abs/2410.09462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.QuantumHarmonic.FourierTransform
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.PontryaginDuality
public import Papers.arxiv_2410_09462.ApproxIdentity

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Schrödinger Representation and Quantum Harmonic Analysis Axioms

Constructs the vector-valued and scalar Schrödinger representations $\rho_E(x, \chi)$ and
$\rho(x, \chi)$ on $L^2(G; E)$ and $L^2(G)$ for a second-countable locally compact Hausdorff
abelian group $G$, verifies all four axioms of the `QuantumHarmonic` framework (strong continuity,
Heisenberg multiplier, topological irreducibility, and square-integrability), proves that the
formal dimension equals $1$, and establishes the isometric identification between
$L^q(G \times \widehat{G}, \mu_G \otimes \widehat{\mu}_G)$ and $L^q(\widehat{G \times \widehat{G}},
\nu_\rho)$.

## Main declarations

* `Papers.arxiv_2410_09462.vecSchrodingerAction`,
  `Papers.arxiv_2410_09462.vecSchrodingerRep`: vector-valued Schrödinger representation
  $(\rho_E(x, \chi)\varphi)(y) = \chi(y)\,\varphi(xy)$ on $L^2(G; E)$.
* `Papers.arxiv_2410_09462.schrodingerRep`,
  `Papers.arxiv_2410_09462.schrodingerRepCLM`,
  `Papers.arxiv_2410_09462.schrodingerMultiplier`: scalar Schrödinger representation on
  $L^2(G)$ and its $2$-cocycle $m((x_1, \chi_1), (x_2, \chi_2)) = \chi_2(x_1)$.
* `Papers.arxiv_2410_09462.isContUnitaryProjectiveRep_schrodinger`,
  `Papers.arxiv_2410_09462.isHeisenbergMultiplier_schrodinger`,
  `Papers.arxiv_2410_09462.isTopIrreducible_schrodinger`,
  `Papers.arxiv_2410_09462.isSquareIntegrableProjRep_schrodinger`,
  `Papers.arxiv_2410_09462.formalDim_schrodinger`: verification of the `QuantumHarmonic` axioms
  and unit formal dimension via Moyal–Plancherel orthogonality.
* `Papers.arxiv_2410_09462.phaseToPlancherelLp`: isometric identification of phase-space $L^q$
  with the canonical Plancherel–Weyl dual $L^q$ space.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Pointwise QuantumHarmonic

namespace Papers.arxiv_2410_09462

/-! ### Section 1: Vector-Valued and Scalar Schrödinger Representation -/

section PointwiseSchrodinger

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Multiplier (2-cocycle) $m((x_1, \chi_1), (x_2, \chi_2)) = \chi_2(x_1)$ of the Schrödinger
representation on $G \times \widehat{G}$. -/
def schrodingerMultiplier (p₁ p₂ : G × PontryaginDual G) : Circle :=
  p₂.2 p₁.1

/-- Definitional unfolding of `schrodingerMultiplier`. -/
lemma schrodingerMultiplier_def (p₁ p₂ : G × PontryaginDual G) :
    schrodingerMultiplier p₁ p₂ = p₂.2 p₁.1 := by rfl

/-- Evaluation formula for `schrodingerMultiplier`. -/
@[simp]
theorem schrodingerMultiplier_apply (p₁ p₂ : G × PontryaginDual G) :
    schrodingerMultiplier p₁ p₂ = p₂.2 p₁.1 := by rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pointwise Schrödinger action $(\rho_E(x, \chi)\varphi)(y) = \chi(y) \cdot \varphi(x y)$
on $E$-valued functions on $G$ (`CWM.tex:100`). -/
def vecSchrodingerAction (p : G × PontryaginDual G) (φ : G → E) : G → E :=
  fun y ↦ (p.2 y : ℂ) • φ (p.1 * y)

/-- Definitional unfolding of `vecSchrodingerAction`. -/
lemma vecSchrodingerAction_def (p : G × PontryaginDual G) (φ : G → E) :
    vecSchrodingerAction p φ = fun y ↦ (p.2 y : ℂ) • φ (p.1 * y) := by rfl

/-- Evaluation formula for `vecSchrodingerAction`. -/
@[simp]
theorem vecSchrodingerAction_apply (p : G × PontryaginDual G) (φ : G → E) (y : G) :
    vecSchrodingerAction p φ y = (p.2 y : ℂ) • φ (p.1 * y) := by rfl

/-- Pointwise norm invariance of `vecSchrodingerAction`. -/
theorem norm_vecSchrodingerAction (p : G × PontryaginDual G) (φ : G → E) (y : G) :
    ‖vecSchrodingerAction p φ y‖ = ‖φ (p.1 * y)‖ := by
  rw [vecSchrodingerAction_apply, norm_smul, Circle.norm_coe, one_mul]

/-- The identity phase-space point acts trivially under `vecSchrodingerAction`. -/
@[simp]
theorem vecSchrodingerAction_one (φ : G → E) :
    vecSchrodingerAction (1 : G × PontryaginDual G) φ = φ := by
  ext y; simp

/-- Pointwise cocycle composition law for `vecSchrodingerAction`. -/
theorem vecSchrodingerAction_comp (p₁ p₂ : G × PontryaginDual G) (φ : G → E) :
    vecSchrodingerAction p₁ (vecSchrodingerAction p₂ φ) =
      fun y ↦ (schrodingerMultiplier p₁ p₂ : ℂ) • vecSchrodingerAction (p₁ * p₂) φ y := by
  ext y
  simp only [vecSchrodingerAction_apply, schrodingerMultiplier_apply, Prod.fst_mul, Prod.snd_mul,
    PontryaginDual.mul_apply, map_mul, Circle.coe_mul, smul_smul]
  rw [show p₂.1 * (p₁.1 * y) = p₁.1 * p₂.1 * y by rw [← mul_assoc, mul_comm p₂.1 p₁.1]]
  congr 1; ring

end PointwiseSchrodinger

section SchrodingerRep

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private lemma eLpNorm_vecSchrodingerAction (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} {φ : G → E} (hφ : AEStronglyMeasurable φ μG) (p : G × PontryaginDual G) :
    eLpNorm (vecSchrodingerAction p φ) q μG = eLpNorm φ q μG := by
  have hmp : MeasurePreserving (p.1 * ·) μG μG := measurePreserving_mul_left μG p.1
  have hcomp : AEStronglyMeasurable (fun y ↦ φ (p.1 * y)) μG := hφ.comp_measurePreserving hmp
  have hcont : Continuous (fun y : G ↦ (p.2 y : ℂ)) :=
    continuous_subtype_val.comp (map_continuous p.2)
  have hact : AEStronglyMeasurable (vecSchrodingerAction p φ) μG :=
    hcont.aestronglyMeasurable.smul hcomp
  rw [eLpNorm_congr_norm_ae hact hcomp (.of_forall fun y ↦ norm_vecSchrodingerAction p φ y)]
  exact eLpNorm_comp_measurePreserving hφ hmp

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- `MemLp` is preserved by `vecSchrodingerAction`. -/
theorem memLp_vecSchrodingerAction (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} {φ : G → E} (hφ : MemLp φ q μG) (p : G × PontryaginDual G) :
    MemLp (vecSchrodingerAction p φ) q μG := by
  rw [memLp_iff, eLpNorm_vecSchrodingerAction μG hφ.aestronglyMeasurable p]
  exact hφ.eLpNorm_lt_top

private def vecSchrodingerRepLI (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) : Lp E 2 μG →ₗᵢ[ℂ] Lp E 2 μG where
  toFun φ := (memLp_vecSchrodingerAction μG (Lp.memLp φ) p).toLp (vecSchrodingerAction p φ)
  map_add' φ ψ := by
    apply Lp.ext
    have hmp := measurePreserving_mul_left μG p.1
    filter_upwards [(memLp_vecSchrodingerAction μG (Lp.memLp (φ + ψ)) p).coeFn_toLp,
      Lp.coeFn_add ((memLp_vecSchrodingerAction μG (Lp.memLp φ) p).toLp _)
        ((memLp_vecSchrodingerAction μG (Lp.memLp ψ) p).toLp _),
      (memLp_vecSchrodingerAction μG (Lp.memLp φ) p).coeFn_toLp,
      (memLp_vecSchrodingerAction μG (Lp.memLp ψ) p).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_add φ ψ)] with y h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, vecSchrodingerAction_apply, vecSchrodingerAction_apply,
      vecSchrodingerAction_apply, h5, Pi.add_apply, smul_add]
  map_smul' c φ := by
    apply Lp.ext
    have hmp := measurePreserving_mul_left μG p.1
    filter_upwards [(memLp_vecSchrodingerAction μG (Lp.memLp (c • φ)) p).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_vecSchrodingerAction μG (Lp.memLp φ) p).toLp _),
      (memLp_vecSchrodingerAction μG (Lp.memLp φ) p).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c φ)] with y h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, vecSchrodingerAction_apply,
      vecSchrodingerAction_apply, h4, Pi.smul_apply, smul_comm]
  norm_map' φ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    change eLpNorm (⇑((memLp_vecSchrodingerAction μG (Lp.memLp φ) p).toLp
      (vecSchrodingerAction p φ))) 2 μG = eLpNorm (⇑φ) 2 μG
    rw [eLpNorm_congr_ae (memLp_vecSchrodingerAction μG (Lp.memLp φ) p).coeFn_toLp]
    exact eLpNorm_vecSchrodingerAction μG (Lp.aestronglyMeasurable φ) p

/-- Vector-valued Schrödinger representation $\rho_E(x, \chi) \in \mathcal{U}(L^2(G; E))$
(`CWM.tex:100, 170`). -/
def vecSchrodingerRep (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) : Lp E 2 μG ≃ₗᵢ[ℂ] Lp E 2 μG :=
  LinearIsometryEquiv.ofSurjective (vecSchrodingerRepLI μG p) fun ψ ↦ by
    set φ : Lp E 2 μG := (p.2 p.1 : ℂ) • vecSchrodingerRepLI μG p⁻¹ ψ
    refine ⟨φ, ?_⟩
    apply Lp.ext
    have hmp := measurePreserving_mul_left μG p.1
    filter_upwards [(memLp_vecSchrodingerAction μG (Lp.memLp φ) p).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul (p.2 p.1 : ℂ) (vecSchrodingerRepLI μG p⁻¹ ψ)),
      hmp.quasiMeasurePreserving.ae
        (memLp_vecSchrodingerAction μG (Lp.memLp ψ) p⁻¹).coeFn_toLp] with y h1 h2 h3
    change ((memLp_vecSchrodingerAction μG (Lp.memLp φ) p).toLp (vecSchrodingerAction p φ)) y = ψ y
    rw [h1, vecSchrodingerAction_apply, h2, Pi.smul_apply]
    change (p.2 y : ℂ) • (p.2 p.1 : ℂ) •
      ((memLp_vecSchrodingerAction μG (Lp.memLp ψ) p⁻¹).toLp (vecSchrodingerAction p⁻¹ ψ))
        (p.1 * y) = ψ y
    rw [h3, vecSchrodingerAction_apply]
    have hmul : p⁻¹.1 * (p.1 * y) = y := inv_mul_cancel_left p.1 y
    rw [hmul, smul_smul, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul]
    have hcancel : p.2 y * p.2 p.1 * p⁻¹.2 (p.1 * y) = 1 := by
      simp only [Prod.snd_inv, PontryaginDual.inv_apply, map_mul]
      group
    rw [hcancel, Circle.coe_one, one_smul]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Almost-everywhere evaluation formula for `vecSchrodingerRep`. -/
theorem coeFn_vecSchrodingerRep (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) (φ : Lp E 2 μG) :
    (vecSchrodingerRep μG p φ : G → E) =ᵐ[μG] vecSchrodingerAction p φ :=
  (memLp_vecSchrodingerAction μG (Lp.memLp φ) p).coeFn_toLp

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- `vecSchrodingerRep` at `(1, 1)` is the identity operator. -/
@[simp]
theorem vecSchrodingerRep_one (μG : Measure G) [μG.IsHaarMeasure] (φ : Lp E 2 μG) :
    vecSchrodingerRep μG 1 φ = φ := by
  apply Lp.ext
  filter_upwards [coeFn_vecSchrodingerRep μG 1 φ] with y hy
  rw [hy, vecSchrodingerAction_one]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Projective cocycle composition law for `vecSchrodingerRep`:
$\rho_E(p_1)(\rho_E(p_2)\varphi) = m(p_1, p_2) \cdot \rho_E(p_1 p_2)\varphi$. -/
theorem vecSchrodingerRep_comp (μG : Measure G) [μG.IsHaarMeasure]
    (p₁ p₂ : G × PontryaginDual G) (φ : Lp E 2 μG) :
    vecSchrodingerRep μG p₁ (vecSchrodingerRep μG p₂ φ) =
      (schrodingerMultiplier p₁ p₂ : ℂ) • vecSchrodingerRep μG (p₁ * p₂) φ := by
  apply Lp.ext
  have hmp := measurePreserving_mul_left μG p₁.1
  filter_upwards [coeFn_vecSchrodingerRep μG p₁ (vecSchrodingerRep μG p₂ φ),
    Lp.coeFn_smul (schrodingerMultiplier p₁ p₂ : ℂ) (vecSchrodingerRep μG (p₁ * p₂) φ),
    coeFn_vecSchrodingerRep μG (p₁ * p₂) φ,
    hmp.quasiMeasurePreserving.ae (coeFn_vecSchrodingerRep μG p₂ φ)] with y h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, vecSchrodingerAction_apply, h4]
  exact congr_fun (vecSchrodingerAction_comp p₁ p₂ φ) y

/-- Strong continuity of `p ↦ vecSchrodingerRep μG p φ` on $G \times \widehat{G}$. -/
theorem continuous_vecSchrodingerRep (μG : Measure G) [μG.IsHaarMeasure] (φ : Lp E 2 μG) :
    Continuous (fun p : G × PontryaginDual G ↦ vecSchrodingerRep μG p φ) := by
  have : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hdense := MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (Lp.memLp φ)
    (ENNReal.ofReal_pos.mpr (div_pos hε (by norm_num : (0 : ℝ) < 3))).ne'
  obtain ⟨g, hg_supp, hφg, hg_cont, hg_mem⟩ := hdense
  set gLp : Lp E 2 μG := hg_mem.toLp g
  have hφg_norm : ‖φ - gLp‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    have heq : eLpNorm (⇑(φ - gLp)) 2 μG = eLpNorm (⇑φ - g) 2 μG := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub φ gLp, hg_mem.coeFn_toLp] with y hy1 hy2
      rw [hy1, Pi.sub_apply, hy2]; rfl
    rw [heq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hφg
  have hcont_g : ContinuousAt (fun p ↦ vecSchrodingerRep μG p gLp) p₀ := by
    obtain ⟨U, hU_comp, hU_mem⟩ := exists_compact_mem_nhds p₀
    set K : Set G := (Prod.fst '' U)⁻¹ * tsupport g
    have hK_comp : IsCompact K := (hU_comp.image continuous_fst).inv.mul hg_supp
    have hμK_lt : μG K < ∞ := hK_comp.measure_lt_top
    have hF_cont : Continuous (fun pair : (G × PontryaginDual G) × G ↦
        vecSchrodingerAction pair.1 g pair.2) := by
      have hphase : Continuous (fun pair : (G × PontryaginDual G) × G ↦ (pair.1.2 pair.2 : ℂ)) :=
        continuous_char_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      exact hphase.smul (hg_cont.comp ((continuous_fst.comp continuous_fst).mul continuous_snd))
    have hten : Tendsto (fun p ↦ eLpNorm (vecSchrodingerAction p g - vecSchrodingerAction p₀ g)
        2 μG) (𝓝 p₀) (𝓝 0) := by
      have hK_unif : ∀ δ > (0 : ℝ), ∀ᶠ p in 𝓝 p₀,
          ∀ y ∈ K, ‖vecSchrodingerAction p g y - vecSchrodingerAction p₀ g y‖ < δ := by
        intro δ hδ
        have hopen : IsOpen {pair : (G × PontryaginDual G) × G |
            ‖vecSchrodingerAction pair.1 g pair.2 - vecSchrodingerAction p₀ g pair.2‖ < δ} :=
          isOpen_lt (hF_cont.sub (hF_cont.comp (continuous_const.prodMk continuous_snd))).norm
            continuous_const
        have hsub : {p₀} ×ˢ K ⊆ {pair | ‖vecSchrodingerAction pair.1 g pair.2 -
            vecSchrodingerAction p₀ g pair.2‖ < δ} := by
          rintro ⟨p, y⟩ ⟨hp, _⟩
          have hp' : p = p₀ := hp
          simpa [hp'] using hδ
        obtain ⟨V, W, hV_open, _, hp₀V, hKW, hVW⟩ :=
          generalized_tube_lemma isCompact_singleton hK_comp hopen hsub
        filter_upwards [hV_open.mem_nhds (hp₀V rfl)] with p hp y hy
        exact @hVW (p, y) ⟨hp, hKW hy⟩
      have hzero_out : ∀ p ∈ U, ∀ y ∉ K, vecSchrodingerAction p g y = 0 := by
        intro p hpU y hyK
        have hy_not : p.1 * y ∉ tsupport g := by
          intro hmem
          apply hyK
          refine ⟨p.1⁻¹, ?_, p.1 * y, hmem, inv_mul_cancel_left p.1 y⟩
          exact Set.mem_inv.mpr ⟨p, hpU, by simp⟩
        simp [vecSchrodingerAction_apply, image_eq_zero_of_notMem_tsupport hy_not]
      rw [ENNReal.tendsto_nhds_zero]
      intro δ hδ
      by_cases hμ0 : μG K = 0
      · filter_upwards [hU_mem] with p hpU
        have hzero : vecSchrodingerAction p g - vecSchrodingerAction p₀ g =ᵐ[μG] 0 := by
          refine Filter.mem_of_superset (compl_mem_ae_iff.mpr hμ0) fun y hyK ↦ ?_
          change (vecSchrodingerAction p g - vecSchrodingerAction p₀ g) y = 0
          rw [Pi.sub_apply, hzero_out p hpU y hyK,
            hzero_out p₀ (mem_of_mem_nhds hU_mem) y hyK, sub_self]
        rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
        exact bot_le
      · set M : ℝ := (μG K ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
        have hM_pos : 0 < M := ENNReal.toReal_pos
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hμ0) hμK_lt.ne).ne'
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμK_lt.ne).ne
        obtain ⟨δ', hδ'_pos, hδ'_le⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal (δ' * M) ≤ δ := by
          cases δ with
          | top => exact ⟨1, one_pos, le_top⟩
          | coe r =>
            have hr : 0 < (r : ℝ) := by exact_mod_cast hδ
            refine ⟨(r : ℝ) / (2 * M), by positivity, ?_⟩
            rw [show (r : ℝ) / (2 * M) * M = (r : ℝ) / 2 by field_simp [hM_pos.ne']]
            rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
            exact_mod_cast (half_le_self hr.le)
        filter_upwards [hU_mem, hK_unif δ' hδ'_pos] with p hpU hp_unif
        have hbound : ∀ y, ‖(vecSchrodingerAction p g - vecSchrodingerAction p₀ g) y‖ ≤
            K.indicator (fun _ ↦ δ') y := by
          intro y
          by_cases hy : y ∈ K
          · rw [Set.indicator_of_mem hy]; exact (hp_unif y hy).le
          · rw [Set.indicator_of_notMem hy, Pi.sub_apply, hzero_out p hpU y hy,
              hzero_out p₀ (mem_of_mem_nhds hU_mem) y hy, sub_self, norm_zero]
        have hmeas :
            AEStronglyMeasurable (vecSchrodingerAction p g - vecSchrodingerAction p₀ g) μG :=
          ((hF_cont.comp (continuous_const.prodMk continuous_id)).sub
            (hF_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        calc eLpNorm (vecSchrodingerAction p g - vecSchrodingerAction p₀ g) 2 μG
            ≤ eLpNorm (K.indicator (fun _ ↦ δ')) 2 μG := eLpNorm_mono_real hmeas hbound
          _ = ENNReal.ofReal δ' * μG K ^ (2 : ℝ≥0∞).toReal⁻¹ := by
              rw [eLpNorm_indicator_const hK_comp.isClosed.measurableSet.nullMeasurableSet
                (by norm_num) (by norm_num)]
              simp [Real.eNorm_eq_ofReal hδ'_pos.le]
          _ = ENNReal.ofReal (δ' * M) := by
              rw [ENNReal.ofReal_mul hδ'_pos.le,
                ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμK_lt.ne).ne]
          _ ≤ δ := hδ'_le
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro δ hδ
    have hten' : Tendsto (fun p ↦ (eLpNorm (vecSchrodingerAction p g -
        vecSchrodingerAction p₀ g) 2 μG).toReal) (𝓝 p₀) (𝓝 0) := by
      have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hten
      simpa only [Function.comp_def, ENNReal.toReal_zero] using h0
    filter_upwards [Metric.tendsto_nhds.mp hten' δ hδ] with p hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hp
    rw [dist_eq_norm, Lp.norm_def]
    have heq : eLpNorm (⇑(vecSchrodingerRep μG p gLp - vecSchrodingerRep μG p₀ gLp)) 2 μG =
        eLpNorm (vecSchrodingerAction p g - vecSchrodingerAction p₀ g) 2 μG := by
      refine eLpNorm_congr_ae ?_
      have hmp := measurePreserving_mul_left μG p.1
      have hmp₀ := measurePreserving_mul_left μG p₀.1
      filter_upwards [Lp.coeFn_sub (vecSchrodingerRep μG p gLp) (vecSchrodingerRep μG p₀ gLp),
        coeFn_vecSchrodingerRep μG p gLp, coeFn_vecSchrodingerRep μG p₀ gLp,
        hmp.quasiMeasurePreserving.ae hg_mem.coeFn_toLp,
        hmp₀.quasiMeasurePreserving.ae hg_mem.coeFn_toLp] with y h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, vecSchrodingerAction_apply, vecSchrodingerAction_apply,
        h4, h5]; rfl
    rw [heq]
    exact hp
  filter_upwards [Metric.tendsto_nhds.mp hcont_g (ε / 3) (by positivity)] with p hp
  have h1 : ‖vecSchrodingerRep μG p φ - vecSchrodingerRep μG p gLp‖ ≤ ε / 3 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hφg_norm
  have h2 : ‖vecSchrodingerRep μG p gLp - vecSchrodingerRep μG p₀ gLp‖ < ε / 3 := by
    simpa [dist_eq_norm] using hp
  have h3 : ‖vecSchrodingerRep μG p₀ gLp - vecSchrodingerRep μG p₀ φ‖ ≤ ε / 3 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]; exact hφg_norm
  rw [dist_eq_norm]
  have hsplit : vecSchrodingerRep μG p φ - vecSchrodingerRep μG p₀ φ =
      (vecSchrodingerRep μG p φ - vecSchrodingerRep μG p gLp) +
      (vecSchrodingerRep μG p gLp - vecSchrodingerRep μG p₀ gLp) +
      (vecSchrodingerRep μG p₀ gLp - vecSchrodingerRep μG p₀ φ) := by abel
  rw [hsplit]
  linarith [norm_add_le (vecSchrodingerRep μG p φ - vecSchrodingerRep μG p gLp)
      (vecSchrodingerRep μG p gLp - vecSchrodingerRep μG p₀ gLp),
    norm_add_le ((vecSchrodingerRep μG p φ - vecSchrodingerRep μG p gLp) +
      (vecSchrodingerRep μG p gLp - vecSchrodingerRep μG p₀ gLp))
      (vecSchrodingerRep μG p₀ gLp - vecSchrodingerRep μG p₀ φ)]

/-- Scalar Schrödinger representation $\rho(x, \chi) : L^2(G) \simeq_{\mathrm{li}} L^2(G)$
(`CWM.tex:100`). -/
def schrodingerRep (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) : Lp ℂ 2 μG ≃ₗᵢ[ℂ] Lp ℂ 2 μG :=
  vecSchrodingerRep μG p

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Definitional unfolding of `schrodingerRep`. -/
lemma schrodingerRep_def (μG : Measure G) [μG.IsHaarMeasure] (p : G × PontryaginDual G) :
    schrodingerRep μG p = vecSchrodingerRep μG p := by rfl

/-- Scalar Schrödinger representation as a bounded linear operator on $L^2(G)$. -/
def schrodingerRepCLM (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG :=
  (schrodingerRep μG p).toLinearIsometry.toContinuousLinearMap

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Definitional unfolding of `schrodingerRepCLM`. -/
lemma schrodingerRepCLM_def (μG : Measure G) [μG.IsHaarMeasure] (p : G × PontryaginDual G) :
    schrodingerRepCLM μG p = (schrodingerRep μG p).toLinearIsometry.toContinuousLinearMap := by rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Evaluation of `schrodingerRepCLM`. -/
@[simp]
theorem schrodingerRepCLM_apply (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) (φ : Lp ℂ 2 μG) :
    schrodingerRepCLM μG p φ = schrodingerRep μG p φ := by rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Almost-everywhere evaluation of `schrodingerRep`. -/
theorem coeFn_schrodingerRep (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) (φ : Lp ℂ 2 μG) :
    (schrodingerRep μG p φ : G → ℂ) =ᵐ[μG] fun y ↦ (p.2 y : ℂ) * φ (p.1 * y) :=
  coeFn_vecSchrodingerRep μG p φ

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- $L^2(G, \mu_G)$ is nontrivial for any Haar measure $\mu_G$. -/
theorem nontrivial_lp_two_haar (μG : Measure G) [μG.IsHaarMeasure] :
    Nontrivial (Lp ℂ 2 μG) := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hpos : 0 < μG K :=
    (isOpen_interior.measure_pos μG ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩).trans_le
      (measure_mono interior_subset)
  have hlt : μG K < ∞ := hK_comp.measure_lt_top
  refine ⟨⟨indicatorConstLp 2 hK_comp.isClosed.measurableSet hlt.ne (1 : ℂ), 0, ?_⟩⟩
  intro h0
  have hnorm := congrArg norm h0
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_zero, norm_one, one_mul] at hnorm
  have hr_pos : 0 < μG.real K := ENNReal.toReal_pos hpos.ne' hlt.ne
  exact (Real.rpow_pos_of_pos hr_pos _).ne' hnorm

end SchrodingerRep

/-! ### Section 2: QuantumHarmonic Axioms, Moyal Identity, and Formal Dimension -/

section QuantumHarmonicAxioms

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma linearIsometryEquiv_mem_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : H ≃ₗᵢ[ℂ] H) :
    e.toLinearIsometry.toContinuousLinearMap ∈ unitary (H →L[ℂ] H) := by
  have hadj : ContinuousLinearMap.adjoint e.toLinearIsometry.toContinuousLinearMap =
      e.symm.toLinearIsometry.toContinuousLinearMap := by
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    exact e.symm.inner_map_eq_flip x y
  rw [Unitary.mem_iff]
  change (ContinuousLinearMap.adjoint e.toLinearIsometry.toContinuousLinearMap).comp
      e.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℂ H ∧
    e.toLinearIsometry.toContinuousLinearMap.comp
      (ContinuousLinearMap.adjoint e.toLinearIsometry.toContinuousLinearMap) =
      ContinuousLinearMap.id ℂ H
  rw [hadj]
  constructor <;> ext x <;> simp

/-- **Axiom 1**: `schrodingerRepCLM μG` is a strongly continuous unitary projective representation
of $G \times \widehat{G}$ on $L^2(G, \mu_G)$ with multiplier `schrodingerMultiplier`. -/
theorem isContUnitaryProjectiveRep_schrodinger (μG : Measure G) [μG.IsHaarMeasure] :
    QuantumHarmonic.IsContUnitaryProjectiveRep
      (schrodingerRepCLM μG) (schrodingerMultiplier (G := G)) where
  unitary_mem p := linearIsometryEquiv_mem_unitary (schrodingerRep μG p)
  map_one := by ext1 φ; exact vecSchrodingerRep_one μG φ
  map_mul_eq p₁ p₂ := by ext1 φ; exact vecSchrodingerRep_comp μG p₁ p₂ φ
  continuous_apply φ := continuous_vecSchrodingerRep μG φ

/-- Symplectic topological group isomorphism
$(G \times \widehat{G}) \simeq_{\mathrm{t}^*} \widehat{G \times \widehat{G}}$
sending $(x_1, \chi_1)$ to $((x_2, \chi_2) \mapsto \chi_2(x_1) \chi_1(x_2)^{-1})$. -/
def schrodingerSymplecticEquiv :
    (G × PontryaginDual G) ≃ₜ* PontryaginDual (G × PontryaginDual G) :=
  let inl : G →ₜ* G × PontryaginDual G :=
    { toFun := fun x ↦ (x, 1)
      map_one' := rfl
      map_mul' := fun _ _ ↦ by ext <;> simp
      continuous_toFun := continuous_id.prodMk continuous_const }
  let inr : PontryaginDual G →ₜ* G × PontryaginDual G :=
    { toFun := fun χ ↦ (1, χ)
      map_one' := rfl
      map_mul' := fun _ _ ↦ by ext <;> simp
      continuous_toFun := continuous_const.prodMk continuous_id }
  let toFun : (G × PontryaginDual G) → PontryaginDual (G × PontryaginDual G) := fun p₁ ↦
    { toFun := fun p₂ ↦ p₂.2 p₁.1 / p₁.2 p₂.1
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, PontryaginDual.mul_apply, map_mul, div_mul_div_comm]
      continuous_toFun :=
        ((continuous_eval (F := C(G, Circle))).comp
          (((continuous_induced_dom : Continuous (fun χ : PontryaginDual G ↦ (χ : C(G, Circle))))
            |>.comp continuous_snd).prodMk continuous_const)).div'
          ((map_continuous p₁.2).comp continuous_fst) }
  let invFun : PontryaginDual (G × PontryaginDual G) → G × PontryaginDual G := fun ξ ↦
    ((PontryaginDual.pontryaginDualityEquiv G).symm (PontryaginDual.map inr ξ),
      (PontryaginDual.map inl ξ)⁻¹)
  { toFun := toFun
    invFun := invFun
    map_mul' := fun a b ↦ PontryaginDual.ext fun c ↦ by
      change c.2 (a.1 * b.1) / (a.2 * b.2) c.1 = (c.2 a.1 / a.2 c.1) * (c.2 b.1 / b.2 c.1)
      rw [map_mul, PontryaginDual.mul_apply, div_mul_div_comm]
    left_inv := fun ⟨x₁, χ₁⟩ ↦ by
      refine Prod.ext ?_ ?_
      · change (PontryaginDual.pontryaginDualityEquiv G).symm
            (PontryaginDual.map inr (toFun (x₁, χ₁))) = x₁
        have h : PontryaginDual.map inr (toFun (x₁, χ₁)) =
            PontryaginDual.pontryaginDualityEquiv G x₁ := by
          refine PontryaginDual.ext fun χ₂ ↦ ?_
          rw [PontryaginDual.pontryaginDualityEquiv_apply, PontryaginDual.bidualHom_apply]
          change χ₂ x₁ / χ₁ 1 = χ₂ x₁
          rw [map_one, div_one]
        rw [h, ContinuousMulEquiv.symm_apply_apply]
      · refine PontryaginDual.ext fun x₂ ↦ ?_
        change ((1 : PontryaginDual G) x₁ / χ₁ x₂)⁻¹ = χ₁ x₂
        simp
    right_inv := fun ξ ↦ PontryaginDual.ext fun ⟨x₂, χ₂⟩ ↦ by
      have hsplit : ξ (x₂, χ₂) = ξ (x₂, 1) * ξ (1, χ₂) := by
        rw [← map_mul]; congr 1; ext <;> simp
      have h2 : χ₂ ((PontryaginDual.pontryaginDualityEquiv G).symm (PontryaginDual.map inr ξ)) =
          ξ (1, χ₂) := by
        have := DFunLike.congr_fun
          (PontryaginDual.bidualHom_pontryaginDualityEquiv_symm (G := G) (PontryaginDual.map inr ξ))
          χ₂
        exact this
      have h1 : ((PontryaginDual.map inl ξ)⁻¹ x₂)⁻¹ = ξ (x₂, 1) := by
        rw [PontryaginDual.inv_apply, inv_inv]
        rfl
      rw [hsplit]
      change χ₂ ((PontryaginDual.pontryaginDualityEquiv G).symm (PontryaginDual.map inr ξ)) /
        (PontryaginDual.map inl ξ)⁻¹ x₂ = ξ (x₂, 1) * ξ (1, χ₂)
      rw [div_eq_mul_inv, h2, h1, mul_comm]
    continuous_toFun := by
      refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
      have heval : Continuous (fun pair : PontryaginDual G × G ↦ pair.1 pair.2) :=
        (continuous_eval (F := C(G, Circle))).comp
          ((continuous_induced_dom : Continuous fun χ : PontryaginDual G ↦ (χ : C(G, Circle)))
            |>.prodMap continuous_id)
      refine ((heval.comp ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_fst))).div'
        (heval.comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd)))).congr fun _ ↦ rfl
    continuous_invFun :=
      ((map_continuous (PontryaginDual.pontryaginDualityEquiv G).symm).comp
        (map_continuous (PontryaginDual.map inr))).prodMk
        (map_continuous (PontryaginDual.map inl)).inv }

/-- **Axiom 2**: `schrodingerMultiplier` is a Heisenberg multiplier for `schrodingerRepCLM μG`. -/
theorem isHeisenbergMultiplier_schrodinger (μG : Measure G) [μG.IsHaarMeasure] :
    have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
    (isContUnitaryProjectiveRep_schrodinger μG).IsHeisenbergMultiplier := by
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  refine (isContUnitaryProjectiveRep_schrodinger μG).isHeisenbergMultiplier_of_continuousMulEquiv
    schrodingerSymplecticEquiv fun p₁ p₂ ↦ ?_
  rw [QuantumHarmonic.symplecticBicharacter_apply, schrodingerMultiplier_apply,
    schrodingerMultiplier_apply]
  rfl

private def ccToLp2 (μG : Measure G) [μG.IsHaarMeasure] (φ : C_c(G, ℂ)) : Lp ℂ 2 μG :=
  (φ.continuous.memLp_of_hasCompactSupport (μ := μG) φ.hasCompactSupport).toLp φ

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private lemma coeFn_ccToLp2 (μG : Measure G) [μG.IsHaarMeasure] (φ : C_c(G, ℂ)) :
    (ccToLp2 μG φ : G → ℂ) =ᵐ[μG] φ :=
  (φ.continuous.memLp_of_hasCompactSupport (μ := μG) φ.hasCompactSupport).coeFn_toLp

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private lemma ccToLp2_sub (μG : Measure G) [μG.IsHaarMeasure] (φ ψ : C_c(G, ℂ)) :
    ccToLp2 μG φ - ccToLp2 μG ψ = ccToLp2 μG (φ - ψ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (ccToLp2 μG φ) (ccToLp2 μG ψ),
    coeFn_ccToLp2 μG φ, coeFn_ccToLp2 μG ψ, coeFn_ccToLp2 μG (φ - ψ)] with y h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4]; rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private lemma inner_schrodingerRep_cc (μG : Measure G) [μG.IsHaarMeasure]
    (φ ψ : C_c(G, ℂ)) (x : G) (χ : PontryaginDual G) :
    ⟪schrodingerRep μG (x, χ) (ccToLp2 μG φ), ccToLp2 μG ψ⟫_ℂ =
      PontryaginDual.l1FourierTransform μG (fun y ↦ star (φ (x * y)) * ψ y) χ := by
  rw [L2.inner_def, PontryaginDual.l1FourierTransform_apply]
  refine integral_congr_ae ?_
  have hmp := measurePreserving_mul_left μG x
  filter_upwards [coeFn_schrodingerRep μG (x, χ) (ccToLp2 μG φ),
    hmp.quasiMeasurePreserving.ae (coeFn_ccToLp2 μG φ), coeFn_ccToLp2 μG ψ] with y h1 h2 h3
  rw [h1, h2, h3, RCLike.inner_apply (𝕜 := ℂ), starRingEnd_apply, star_mul']
  ring

private lemma integral_norm_inner_schrodingerRep_sq_cc (μG : Measure G) [μG.IsHaarMeasure]
    (φ ψ : C_c(G, ℂ)) :
    MemLp (fun p ↦ ⟪schrodingerRep μG p (ccToLp2 μG φ), ccToLp2 μG ψ⟫_ℂ) 2 (phaseMeasure μG) ∧
      ∫ p, ‖⟪schrodingerRep μG p (ccToLp2 μG φ), ccToLp2 μG ψ⟫_ℂ‖ ^ 2 ∂phaseMeasure μG =
        ‖ccToLp2 μG φ‖ ^ 2 * ‖ccToLp2 μG ψ‖ ^ 2 := by
  have hreg : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  have hφ : MemLp φ 2 μG := φ.continuous.memLp_of_hasCompactSupport (μ := μG) φ.hasCompactSupport
  have hψ : MemLp ψ 2 μG := ψ.continuous.memLp_of_hasCompactSupport (μ := μG) ψ.hasCompactSupport
  set φLp : Lp ℂ 2 μG := ccToLp2 μG φ
  set ψLp : Lp ℂ 2 μG := ccToLp2 μG ψ
  have hcont : Continuous fun p : G × PontryaginDual G ↦ ⟪schrodingerRep μG p φLp, ψLp⟫_ℂ :=
    (continuous_vecSchrodingerRep μG φLp).inner continuous_const
  let hCc (x : G) : C_c(G, ℂ) :=
    { toFun := fun y ↦ star (φ (x * y)) * ψ y
      continuous_toFun :=
        (continuous_star.comp (φ.continuous.comp (continuous_const.mul continuous_id))).mul
          ψ.continuous
      hasCompactSupport' := HasCompactSupport.mul_left ψ.hasCompactSupport }
  have hslice (x : G) :
      ∫⁻ χ, ENNReal.ofReal (‖⟪schrodingerRep μG (x, χ) φLp, ψLp⟫_ℂ‖ ^ 2)
          ∂(PontryaginDual.dualMeasure μG) =
        ∫⁻ y, ENNReal.ofReal (‖φ (x * y)‖ ^ 2 * ‖ψ y‖ ^ 2) ∂μG := by
    have hpt : ∀ χ, ENNReal.ofReal (‖⟪schrodingerRep μG (x, χ) φLp, ψLp⟫_ℂ‖ ^ 2) =
        ENNReal.ofReal (‖PontryaginDual.l1FourierTransform μG (hCc x) χ‖ ^ 2) := fun χ ↦ by
      rw [inner_schrodingerRep_cc μG φ ψ x χ]; rfl
    simp_rw [hpt]
    have hmemF := PontryaginDual.memLp_l1FourierTransform μG (hCc x)
    have hintF : Integrable (fun χ ↦ ‖PontryaginDual.l1FourierTransform μG (hCc x) χ‖ ^ 2)
        (PontryaginDual.dualMeasure μG) :=
      (memLp_two_iff_integrable_sq_norm hmemF.aestronglyMeasurable).mp hmemF
    have hmemH := (hCc x).continuous.memLp_of_hasCompactSupport (hCc x).hasCompactSupport (p := 2)
      (μ := μG)
    have hintH : Integrable (fun y ↦ ‖(hCc x) y‖ ^ 2) μG :=
      (memLp_two_iff_integrable_sq_norm hmemH.aestronglyMeasurable).mp hmemH
    rw [← ofReal_integral_eq_lintegral_ofReal hintF (.of_forall fun _ ↦ sq_nonneg _),
      PontryaginDual.plancherel_norm_sq_eq μG (hCc x),
      ofReal_integral_eq_lintegral_ofReal hintH (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun y ↦ ?_
    simp [hCc, mul_pow]
  have hlint_eq : ∫⁻ p, ENNReal.ofReal (‖⟪schrodingerRep μG p φLp, ψLp⟫_ℂ‖ ^ 2)
        ∂phaseMeasure μG =
      ENNReal.ofReal (‖φLp‖ ^ 2 * ‖ψLp‖ ^ 2) := by
    have hmeas_g : AEMeasurable
        (fun p : G × PontryaginDual G ↦ ENNReal.ofReal (‖⟪schrodingerRep μG p φLp, ψLp⟫_ℂ‖ ^ 2))
        (μG.prod (PontryaginDual.dualMeasure μG)) :=
      (ENNReal.continuous_ofReal.comp (hcont.norm.pow 2)).aemeasurable
    rw [phaseMeasure_def, lintegral_prod _ hmeas_g]
    simp_rw [hslice]
    have hmeas_prod : AEMeasurable (fun pair : G × G ↦
        ENNReal.ofReal (‖φ (pair.1 * pair.2)‖ ^ 2 * ‖ψ pair.2‖ ^ 2)) (μG.prod μG) :=
      (ENNReal.continuous_ofReal.comp (((φ.continuous.comp continuous_mul).norm.pow 2).mul
        ((ψ.continuous.comp continuous_snd).norm.pow 2))).aemeasurable
    rw [← lintegral_prod _ hmeas_prod, lintegral_prod_symm _ hmeas_prod]
    have hinner : ∀ y : G,
        ∫⁻ x, ENNReal.ofReal (‖φ (x * y)‖ ^ 2 * ‖ψ y‖ ^ 2) ∂μG =
          (∫⁻ x, ENNReal.ofReal (‖φ x‖ ^ 2) ∂μG) * ENNReal.ofReal (‖ψ y‖ ^ 2) := by
      intro y
      simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
      have hmφ : Measurable (fun x ↦ ENNReal.ofReal (‖φ (x * y)‖ ^ 2)) :=
        (ENNReal.continuous_ofReal.comp
          ((φ.continuous.comp (continuous_id.mul continuous_const)).norm.pow 2)).measurable
      rw [lintegral_mul_const _ hmφ]
      congr 1
      have hmp := measurePreserving_mul_right μG y
      exact hmp.lintegral_comp (ENNReal.continuous_ofReal.comp (φ.continuous.norm.pow 2)).measurable
    simp_rw [hinner]
    have hmψ : Measurable (fun y ↦ ENNReal.ofReal (‖ψ y‖ ^ 2)) :=
      (ENNReal.continuous_ofReal.comp (ψ.continuous.norm.pow 2)).measurable
    rw [lintegral_const_mul _ hmψ]
    have hφ_int : Integrable (fun x ↦ ‖φ x‖ ^ 2) μG :=
      (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).mp hφ
    have hψ_int : Integrable (fun y ↦ ‖ψ y‖ ^ 2) μG :=
      (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hψ_int (.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hnorm_eq : ∀ f : C_c(G, ℂ),
        ∫ x, ‖f x‖ ^ 2 ∂μG = ‖ccToLp2 μG f‖ ^ 2 := fun f ↦ by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
        ← integral_re (L2.integrable_inner (ccToLp2 μG f) (ccToLp2 μG f))]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_ccToLp2 μG f] with x hx
      rw [hx, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [hnorm_eq φ, hnorm_eq ψ]
  have hint_sq : Integrable (fun p ↦ ‖⟪schrodingerRep μG p φLp, ψLp⟫_ℂ‖ ^ 2) (phaseMeasure μG) := by
    refine ⟨(hcont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun p ↦ ‖‖⟪schrodingerRep μG p φLp, ψLp⟫_ℂ‖ ^ 2‖ₑ) =
        fun p ↦ ENNReal.ofReal (‖⟪schrodingerRep μG p φLp, ψLp⟫_ℂ‖ ^ 2) :=
      funext fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [heq, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint_sq, ?_⟩
  have h1 := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)).trans hlint_eq)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at h1

private lemma memLp_and_integral_sq_of_dense_cc (μG : Measure G) [μG.IsHaarMeasure]
    (hstep : ∀ φ ψ : C_c(G, ℂ),
      MemLp (fun p ↦ ⟪schrodingerRep μG p (ccToLp2 μG φ), ccToLp2 μG ψ⟫_ℂ) 2 (phaseMeasure μG) ∧
        ∫ p, ‖⟪schrodingerRep μG p (ccToLp2 μG φ), ccToLp2 μG ψ⟫_ℂ‖ ^ 2 ∂phaseMeasure μG =
          ‖ccToLp2 μG φ‖ ^ 2 * ‖ccToLp2 μG ψ‖ ^ 2)
    (φ ψ : Lp ℂ 2 μG) :
    MemLp (fun p ↦ ⟪schrodingerRep μG p φ, ψ⟫_ℂ) 2 (phaseMeasure μG) ∧
      ∫ p, ‖⟪schrodingerRep μG p φ, ψ⟫_ℂ‖ ^ 2 ∂phaseMeasure μG = ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
  have hreg : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  have happrox : ∀ u : Lp ℂ 2 μG, ∃ s : ℕ → C_c(G, ℂ),
      Tendsto (fun n ↦ ccToLp2 μG (s n)) atTop (𝓝 u) := by
    intro u
    have hchoose : ∀ n : ℕ, ∃ g : C_c(G, ℂ), ‖u - ccToLp2 μG g‖ ≤ ((n + 1 : ℝ))⁻¹ := fun n ↦ by
      obtain ⟨f, hf_supp, huf, hf_cont, hf_mem⟩ :=
        MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          (Lp.memLp u) (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ((n + 1 : ℝ))⁻¹)).ne'
      let g : C_c(G, ℂ) := ⟨⟨f, hf_cont⟩, hf_supp⟩
      refine ⟨g, ?_⟩
      rw [Lp.norm_def]
      have heq : eLpNorm (⇑(u - ccToLp2 μG g)) 2 μG = eLpNorm (⇑u - f) 2 μG := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub u (ccToLp2 μG g), coeFn_ccToLp2 μG g] with y h1 h2
        rw [h1, Pi.sub_apply, h2]; rfl
      rw [heq]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) huf
    choose s hs using hchoose
    refine ⟨s, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    calc ‖u - ccToLp2 μG (s n)‖
        ≤ ((n + 1 : ℝ))⁻¹ := hs n
      _ < ε := by
        rw [inv_lt_comm₀ (by positivity) hε]
        have : (N : ℝ) ≤ n + 1 := by exact_mod_cast Nat.le_succ_of_le hn
        linarith
  have hnorm_sq_eq_lp (f : G × PontryaginDual G → ℂ) (hf : MemLp f 2 (phaseMeasure μG)) :
      ‖hf.toLp f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂phaseMeasure μG := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner (hf.toLp f) (hf.toLp f))]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with p hp
    rw [hp, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hstep1 (φc : C_c(G, ℂ)) (ψ' : Lp ℂ 2 μG) :
      MemLp (fun p ↦ ⟪schrodingerRep μG p (ccToLp2 μG φc), ψ'⟫_ℂ) 2 (phaseMeasure μG) ∧
        ∫ p, ‖⟪schrodingerRep μG p (ccToLp2 μG φc), ψ'⟫_ℂ‖ ^ 2 ∂phaseMeasure μG =
          ‖ccToLp2 μG φc‖ ^ 2 * ‖ψ'‖ ^ 2 := by
    obtain ⟨s, hs⟩ := happrox ψ'
    let F (n : ℕ) : Lp ℂ 2 (phaseMeasure μG) :=
      (hstep φc (s n)).1.toLp
        (fun p ↦ ⟪schrodingerRep μG p (ccToLp2 μG φc), ccToLp2 μG (s n)⟫_ℂ)
    have hF_dist (m n : ℕ) :
        ‖F m - F n‖ = ‖ccToLp2 μG φc‖ * ‖ccToLp2 μG (s m) - ccToLp2 μG (s n)‖ := by
      have hF_sub : F m - F n = (hstep φc (s m - s n)).1.toLp
          (fun p ↦ ⟪schrodingerRep μG p (ccToLp2 μG φc), ccToLp2 μG (s m - s n)⟫_ℂ) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (F m) (F n), (hstep φc (s m)).1.coeFn_toLp,
          (hstep φc (s n)).1.coeFn_toLp, (hstep φc (s m - s n)).1.coeFn_toLp] with p h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, ← ccToLp2_sub, inner_sub_right]
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, hF_sub,
        hnorm_sq_eq_lp _ (hstep φc (s m - s n)).1, ccToLp2_sub]
      exact (hstep φc (s m - s n)).2
    have hCauchy : CauchySeq F := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq
        (ε / (‖ccToLp2 μG φc‖ + 1)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, hF_dist]
      have hlt : ‖ccToLp2 μG (s m) - ccToLp2 μG (s n)‖ < ε / (‖ccToLp2 μG φc‖ + 1) := by
        simpa [dist_eq_norm] using hN m hm n hn
      calc ‖ccToLp2 μG φc‖ * ‖ccToLp2 μG (s m) - ccToLp2 μG (s n)‖
          ≤ (‖ccToLp2 μG φc‖ + 1) * ‖ccToLp2 μG (s m) - ccToLp2 μG (s n)‖ := by gcongr; linarith
        _ < (‖ccToLp2 μG φc‖ + 1) * (ε / (‖ccToLp2 μG φc‖ + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by positivity)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
    obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
    have hL_ae : (L : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG]
        fun p ↦ ⟪schrodingerRep μG p (ccToLp2 μG φc), ψ'⟫_ℂ := by
      filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ (hstep φc (s (ns k))).1.coeFn_toLp]
        with p hp heq
      have hpt : Tendsto (fun k ↦ ⟪schrodingerRep μG p (ccToLp2 μG φc), ccToLp2 μG (s (ns k))⟫_ℂ)
          atTop (𝓝 ⟪schrodingerRep μG p (ccToLp2 μG φc), ψ'⟫_ℂ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp
          (hs.comp hns_mono.tendsto_atTop)
      exact tendsto_nhds_unique (hp.congr heq) hpt
    have hmem : MemLp (fun p ↦ ⟪schrodingerRep μG p (ccToLp2 μG φc), ψ'⟫_ℂ) 2 (phaseMeasure μG) :=
      (Lp.memLp L).ae_eq hL_ae
    refine ⟨hmem, ?_⟩
    have hnorm_lim : Tendsto (fun n ↦ ‖F n‖ ^ 2) atTop (𝓝 (‖L‖ ^ 2)) := (hL.norm).pow 2
    have hnorm_rhs : Tendsto (fun n ↦ ‖ccToLp2 μG φc‖ ^ 2 * ‖ccToLp2 μG (s n)‖ ^ 2) atTop
        (𝓝 (‖ccToLp2 μG φc‖ ^ 2 * ‖ψ'‖ ^ 2)) :=
      tendsto_const_nhds.mul ((hs.norm).pow 2)
    have hFn_sq : ∀ n, ‖F n‖ ^ 2 = ‖ccToLp2 μG φc‖ ^ 2 * ‖ccToLp2 μG (s n)‖ ^ 2 := fun n ↦ by
      rw [hnorm_sq_eq_lp _ (hstep φc (s n)).1]
      exact (hstep φc (s n)).2
    have hL_sq : ‖L‖ ^ 2 = ‖ccToLp2 μG φc‖ ^ 2 * ‖ψ'‖ ^ 2 :=
      tendsto_nhds_unique (hnorm_lim.congr hFn_sq) hnorm_rhs
    have hL_eq : L = hmem.toLp (fun p ↦ ⟪schrodingerRep μG p (ccToLp2 μG φc), ψ'⟫_ℂ) :=
      Lp.ext (hL_ae.trans hmem.coeFn_toLp.symm)
    rw [← hL_sq, hL_eq, hnorm_sq_eq_lp _ hmem]
  obtain ⟨s, hs⟩ := happrox φ
  let F (n : ℕ) : Lp ℂ 2 (phaseMeasure μG) :=
    (hstep1 (s n) ψ).1.toLp (fun p ↦ ⟪schrodingerRep μG p (ccToLp2 μG (s n)), ψ⟫_ℂ)
  have hF_dist (m n : ℕ) : ‖F m - F n‖ = ‖ccToLp2 μG (s m) - ccToLp2 μG (s n)‖ * ‖ψ‖ := by
    have hF_sub : F m - F n = (hstep1 (s m - s n) ψ).1.toLp
        (fun p ↦ ⟪schrodingerRep μG p (ccToLp2 μG (s m - s n)), ψ⟫_ℂ) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (F m) (F n), (hstep1 (s m) ψ).1.coeFn_toLp,
        (hstep1 (s n) ψ).1.coeFn_toLp, (hstep1 (s m - s n) ψ).1.coeFn_toLp] with p h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, ← ccToLp2_sub, map_sub, inner_sub_left]
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, hF_sub,
      hnorm_sq_eq_lp _ (hstep1 (s m - s n) ψ).1, ccToLp2_sub]
    exact (hstep1 (s m - s n) ψ).2
  have hCauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq (ε / (‖ψ‖ + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, hF_dist]
    have hlt : ‖ccToLp2 μG (s m) - ccToLp2 μG (s n)‖ < ε / (‖ψ‖ + 1) := by
      simpa [dist_eq_norm] using hN m hm n hn
    calc ‖ccToLp2 μG (s m) - ccToLp2 μG (s n)‖ * ‖ψ‖
        ≤ ‖ccToLp2 μG (s m) - ccToLp2 μG (s n)‖ * (‖ψ‖ + 1) := by gcongr; linarith
      _ < (ε / (‖ψ‖ + 1)) * (‖ψ‖ + 1) := by gcongr
      _ = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hL_ae : (L : G × PontryaginDual G → ℂ) =ᵐ[phaseMeasure μG]
      fun p ↦ ⟪schrodingerRep μG p φ, ψ⟫_ℂ := by
    filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ (hstep1 (s (ns k)) ψ).1.coeFn_toLp] with p hp heq
    have hpt : Tendsto (fun k ↦ ⟪schrodingerRep μG p (ccToLp2 μG (s (ns k))), ψ⟫_ℂ) atTop
        (𝓝 ⟪schrodingerRep μG p φ, ψ⟫_ℂ) :=
      (((schrodingerRep μG p).continuous).inner continuous_const).continuousAt.tendsto.comp
        (hs.comp hns_mono.tendsto_atTop)
    exact tendsto_nhds_unique (hp.congr heq) hpt
  have hmem : MemLp (fun p ↦ ⟪schrodingerRep μG p φ, ψ⟫_ℂ) 2 (phaseMeasure μG) :=
    (Lp.memLp L).ae_eq hL_ae
  refine ⟨hmem, ?_⟩
  have hnorm_lim : Tendsto (fun n ↦ ‖F n‖ ^ 2) atTop (𝓝 (‖L‖ ^ 2)) := (hL.norm).pow 2
  have hnorm_rhs : Tendsto (fun n ↦ ‖ccToLp2 μG (s n)‖ ^ 2 * ‖ψ‖ ^ 2) atTop
      (𝓝 (‖φ‖ ^ 2 * ‖ψ‖ ^ 2)) :=
    ((hs.norm).pow 2).mul tendsto_const_nhds
  have hFn_sq : ∀ n, ‖F n‖ ^ 2 = ‖ccToLp2 μG (s n)‖ ^ 2 * ‖ψ‖ ^ 2 := fun n ↦ by
    rw [hnorm_sq_eq_lp _ (hstep1 (s n) ψ).1]
    exact (hstep1 (s n) ψ).2
  have hL_sq : ‖L‖ ^ 2 = ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 :=
    tendsto_nhds_unique (hnorm_lim.congr hFn_sq) hnorm_rhs
  have hL_eq : L = hmem.toLp (fun p ↦ ⟪schrodingerRep μG p φ, ψ⟫_ℂ) :=
    Lp.ext (hL_ae.trans hmem.coeFn_toLp.symm)
  rw [← hL_sq, hL_eq, hnorm_sq_eq_lp _ hmem]

/-- Matrix coefficients of the Schrödinger representation lie in $L^2(G \times \widehat{G})$. -/
theorem memLp_inner_schrodingerRep_two (μG : Measure G) [μG.IsHaarMeasure] (φ ψ : Lp ℂ 2 μG) :
    MemLp (fun p ↦ ⟪schrodingerRepCLM μG p φ, ψ⟫_ℂ) 2 (phaseMeasure μG) :=
  (memLp_and_integral_sq_of_dense_cc μG (integral_norm_inner_schrodingerRep_sq_cc μG) φ ψ).1

/-- Unit-normalized Moyal–Plancherel identity for the Schrödinger representation:
$\int_{G \times \widehat{G}} |\langle \rho(p)\varphi, \psi \rangle|^2\,dp =
\|\varphi\|_2^2 \|\psi\|_2^2$. -/
theorem integral_norm_inner_schrodingerRep_sq (μG : Measure G) [μG.IsHaarMeasure]
    (φ ψ : Lp ℂ 2 μG) :
    ∫ p, ‖⟪schrodingerRepCLM μG p φ, ψ⟫_ℂ‖ ^ 2 ∂phaseMeasure μG = ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 :=
  (memLp_and_integral_sq_of_dense_cc μG (integral_norm_inner_schrodingerRep_sq_cc μG) φ ψ).2

/-- **Axiom 3**: `schrodingerRepCLM μG` is topologically irreducible on $L^2(G, \mu_G)$. -/
theorem isTopIrreducible_schrodinger (μG : Measure G) [μG.IsHaarMeasure] :
    QuantumHarmonic.IsTopIrreducible (schrodingerRepCLM μG) := by
  rw [QuantumHarmonic.isTopIrreducible_iff]
  refine ⟨nontrivial_lp_two_haar μG, fun K hK_closed hK_inv ↦ ?_⟩
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · right
    have : CompleteSpace K := hK_closed.completeSpace_coe
    by_contra htop
    have horth : Kᗮ ≠ ⊥ := by
      intro h0
      apply htop
      rw [← Submodule.orthogonal_orthogonal K, h0, Submodule.bot_orthogonal_eq_top]
    obtain ⟨φ, hφK, hφne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨ψ, hψK, hψne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
    have hinner_zero : ∀ p : G × PontryaginDual G, ⟪schrodingerRepCLM μG p φ, ψ⟫_ℂ = 0 :=
      fun p ↦ (Submodule.mem_orthogonal K ψ).mp hψK _ (hK_inv p φ hφK)
    have hmul : ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 = 0 := by
      rw [← integral_norm_inner_schrodingerRep_sq μG φ ψ]
      simp_rw [hinner_zero]
      simp
    have hpos : 0 < ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 :=
      mul_pos (pow_pos (norm_pos_iff.mpr hφne) 2) (pow_pos (norm_pos_iff.mpr hψne) 2)
    linarith

/-- **Axiom 4**: `schrodingerRepCLM μG` is square-integrable with respect to `phaseMeasure μG`. -/
theorem isSquareIntegrableProjRep_schrodinger (μG : Measure G) [μG.IsHaarMeasure] :
    QuantumHarmonic.IsSquareIntegrableProjRep (schrodingerRepCLM μG) (phaseMeasure μG) := by
  rw [QuantumHarmonic.isSquareIntegrableProjRep_iff]
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  obtain ⟨φ, hφ⟩ := exists_ne (0 : Lp ℂ 2 μG)
  exact ⟨φ, φ, hφ, hφ, memLp_inner_schrodingerRep_two μG φ φ⟩

/-- The formal dimension of `schrodingerRepCLM μG` relative to `phaseMeasure μG` equals `1`. -/
theorem formalDim_schrodinger (μG : Measure G) [μG.IsHaarMeasure] :
    (isContUnitaryProjectiveRep_schrodinger μG).formalDim
      (isTopIrreducible_schrodinger μG) (isSquareIntegrableProjRep_schrodinger μG) = 1 := by
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  obtain ⟨v, hv⟩ := exists_ne (0 : Lp ℂ 2 μG)
  set u : Lp ℂ 2 μG := (‖v‖ : ℂ)⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  rw [(isContUnitaryProjectiveRep_schrodinger μG).formalDim_eq_inv_integral_norm_sq
    (isTopIrreducible_schrodinger μG) (isSquareIntegrableProjRep_schrodinger μG) hu,
    integral_norm_inner_schrodingerRep_sq μG u u, hu]
  simp

/-- The canonical Plancherel–Weyl dual Haar measure of `schrodingerRepCLM μG` equals the pushforward
of `phaseMeasure μG` along `symplecticEquiv`. -/
theorem plancherelMeasure_schrodinger_eq_map (μG : Measure G) [μG.IsHaarMeasure] :
    have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
    (isHeisenbergMultiplier_schrodinger μG).plancherelMeasure
      (isTopIrreducible_schrodinger μG) (isSquareIntegrableProjRep_schrodinger μG) =
      Measure.map (isHeisenbergMultiplier_schrodinger μG).symplecticEquiv (phaseMeasure μG) := by
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  rw [QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.plancherelMeasure_def,
    formalDim_schrodinger μG, ENNReal.ofReal_one, one_smul]

/-- `symplecticEquiv` is measure-preserving from `phaseMeasure μG` to the Plancherel–Weyl dual
measure of `schrodingerRepCLM μG`. -/
theorem measurePreserving_symplecticEquiv_schrodinger (μG : Measure G) [μG.IsHaarMeasure] :
    have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
    MeasurePreserving (isHeisenbergMultiplier_schrodinger μG).symplecticEquiv
      (phaseMeasure μG)
      ((isHeisenbergMultiplier_schrodinger μG).plancherelMeasure
        (isTopIrreducible_schrodinger μG) (isSquareIntegrableProjRep_schrodinger μG)) := by
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  have h := (isHeisenbergMultiplier_schrodinger μG).measurePreserving_symplecticEquiv
    (isTopIrreducible_schrodinger μG) (isSquareIntegrableProjRep_schrodinger μG)
  rwa [formalDim_schrodinger μG, ENNReal.ofReal_one, one_smul] at h

/-- `symplecticEquiv.symm` is measure-preserving from the Plancherel–Weyl dual measure of
`schrodingerRepCLM μG` to `phaseMeasure μG`. -/
theorem measurePreserving_symplecticEquiv_symm_schrodinger (μG : Measure G) [μG.IsHaarMeasure] :
    have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
    MeasurePreserving (isHeisenbergMultiplier_schrodinger μG).symplecticEquiv.symm
      ((isHeisenbergMultiplier_schrodinger μG).plancherelMeasure
        (isTopIrreducible_schrodinger μG) (isSquareIntegrableProjRep_schrodinger μG))
      (phaseMeasure μG) := by
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  have h := (isHeisenbergMultiplier_schrodinger μG).measurePreserving_symplecticEquiv_symm
    (isTopIrreducible_schrodinger μG) (isSquareIntegrableProjRep_schrodinger μG)
  rwa [formalDim_schrodinger μG, ENNReal.ofReal_one, one_smul] at h

/-- Isometric identification between $L^q(G \times \widehat{G}, \mu_G \otimes \widehat{\mu}_G)$ and
$L^q(\widehat{G \times \widehat{G}}, \nu_\rho)$ induced by `symplecticEquiv.symm`. -/
def phaseToPlancherelLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
    Lp ℂ q (phaseMeasure μG) ≃ₗᵢ[ℂ]
      Lp ℂ q ((isHeisenbergMultiplier_schrodinger μG).plancherelMeasure
        (isTopIrreducible_schrodinger μG) (isSquareIntegrableProjRep_schrodinger μG)) :=
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  let e := (isHeisenbergMultiplier_schrodinger μG).symplecticEquiv
  let hmp := measurePreserving_symplecticEquiv_schrodinger μG
  let hmps := measurePreserving_symplecticEquiv_symm_schrodinger μG
  let toLI : Lp ℂ q (phaseMeasure μG) →ₗᵢ[ℂ]
      Lp ℂ q ((isHeisenbergMultiplier_schrodinger μG).plancherelMeasure
        (isTopIrreducible_schrodinger μG) (isSquareIntegrableProjRep_schrodinger μG)) :=
    { toFun := fun f ↦ ((Lp.memLp f).comp_measurePreserving hmps).toLp (f ∘ e.symm)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (f + g)).comp_measurePreserving hmps).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).comp_measurePreserving hmps).toLp (f ∘ e.symm))
            (((Lp.memLp g).comp_measurePreserving hmps).toLp (g ∘ e.symm)),
          ((Lp.memLp f).comp_measurePreserving hmps).coeFn_toLp,
          ((Lp.memLp g).comp_measurePreserving hmps).coeFn_toLp,
          hmps.quasiMeasurePreserving.ae (Lp.coeFn_add f g)] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, Function.comp_apply, Function.comp_apply,
          Function.comp_apply, h5, Pi.add_apply]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • f)).comp_measurePreserving hmps).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).comp_measurePreserving hmps).toLp (f ∘ e.symm)),
          ((Lp.memLp f).comp_measurePreserving hmps).coeFn_toLp,
          hmps.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)] with ξ h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, Function.comp_apply, Function.comp_apply,
          h4, Pi.smul_apply]
      norm_map' := fun f ↦ by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        change eLpNorm (⇑(((Lp.memLp f).comp_measurePreserving hmps).toLp (f ∘ e.symm))) q _ = _
        rw [eLpNorm_congr_ae ((Lp.memLp f).comp_measurePreserving hmps).coeFn_toLp]
        exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) hmps }
  LinearIsometryEquiv.ofSurjective toLI fun g ↦ by
    set f : Lp ℂ q (phaseMeasure μG) := ((Lp.memLp g).comp_measurePreserving hmp).toLp (g ∘ e)
    refine ⟨f, ?_⟩
    apply Lp.ext
    filter_upwards [((Lp.memLp f).comp_measurePreserving hmps).coeFn_toLp,
      hmps.quasiMeasurePreserving.ae ((Lp.memLp g).comp_measurePreserving hmp).coeFn_toLp]
      with ξ h1 h2
    change (((Lp.memLp f).comp_measurePreserving hmps).toLp (f ∘ e.symm)) ξ = g ξ
    rw [h1, Function.comp_apply, h2, Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]

/-- Almost-everywhere evaluation of `phaseToPlancherelLp`. -/
theorem coeFn_phaseToPlancherelLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : Lp ℂ q (phaseMeasure μG)) :
    have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
    (phaseToPlancherelLp μG q f : PontryaginDual (G × PontryaginDual G) → ℂ)
      =ᵐ[(isHeisenbergMultiplier_schrodinger μG).plancherelMeasure
        (isTopIrreducible_schrodinger μG) (isSquareIntegrableProjRep_schrodinger μG)]
      (f ∘ (isHeisenbergMultiplier_schrodinger μG).symplecticEquiv.symm) := by
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  exact ((Lp.memLp f).comp_measurePreserving
    (measurePreserving_symplecticEquiv_symm_schrodinger μG)).coeFn_toLp

/-- `Lp ℂ 2 μG` is separable for a second-countable locally compact group $G$. -/
theorem separableSpace_lp_two_haar (μG : Measure G) [μG.IsHaarMeasure] :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 μG) := by
  have hreg : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
  have hcg : MeasurableSpace.CountablyGenerated G := by
    obtain ⟨b, hb_count, -, hb_basis⟩ := TopologicalSpace.exists_countable_basis G
    refine ⟨b, hb_count, ?_⟩
    rw [BorelSpace.measurable_eq (α := G)]
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
      obtain ⟨S, hSb, rfl⟩ := hb_basis.open_iff_eq_sUnion.mp hs
      exact MeasurableSet.sUnion (hb_count.mono hSb) fun t ht ↦
        MeasurableSpace.measurableSet_generateFrom (hSb ht)
    · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
      exact MeasurableSpace.measurableSet_generateFrom (hb_basis.isOpen hs)
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

end QuantumHarmonicAxioms

/-! ### Section 3: Scalar Weyl Transform on $L^1$ and Lemma 2.2 ($p = 1$) -/

section ScalarWeylL1

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Integrability of `p ↦ f p • schrodingerRep μG p φ` for $f \in L^1(G \times \widehat{G})$ and
$\varphi \in L^2(G)$. -/
theorem integrable_smul_schrodingerRep (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 (phaseMeasure μG)) (φ : Lp ℂ 2 μG) :
    Integrable (fun p ↦ f p • schrodingerRep μG p φ) (phaseMeasure μG) := by
  have hmeas : AEStronglyMeasurable (fun p ↦ f p • schrodingerRep μG p φ) (phaseMeasure μG) :=
    (Lp.aestronglyMeasurable f).smul
      (continuous_vecSchrodingerRep (E := ℂ) μG φ).aestronglyMeasurable
  refine (L1.integrable_coeFn f).norm.mul_const ‖φ‖ |>.mono' hmeas (.of_forall fun p ↦ ?_)
  rw [norm_smul, LinearIsometryEquiv.norm_map]

private def weylTransformL1Op (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 (phaseMeasure μG)) : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ p, f p • schrodingerRep μG p φ ∂phaseMeasure μG
      map_add' := fun φ ψ ↦ by
        simp_rw [map_add, smul_add]
        exact integral_add (integrable_smul_schrodingerRep μG f φ)
          (integrable_smul_schrodingerRep μG f ψ)
      map_smul' := fun c φ ↦ by
        simp_rw [map_smul, smul_comm _ c, RingHom.id_apply]
        exact integral_smul c (fun p ↦ f p • schrodingerRep μG p φ) }
    ‖f‖
    fun φ ↦ by
      calc ‖∫ p, f p • schrodingerRep μG p φ ∂phaseMeasure μG‖
          ≤ ∫ p, ‖f p • schrodingerRep μG p φ‖ ∂phaseMeasure μG :=
            norm_integral_le_integral_norm _
        _ = (∫ p, ‖f p‖ ∂phaseMeasure μG) * ‖φ‖ := by
            simp_rw [norm_smul, LinearIsometryEquiv.norm_map]
            exact integral_mul_const _ _
        _ = ‖f‖ * ‖φ‖ := by rw [L1.norm_eq_integral_norm]

private lemma norm_weylTransformL1Op_le (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 (phaseMeasure μG)) : ‖weylTransformL1Op μG f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _

/-- Scalar Weyl transform $W : L^1(G \times \widehat{G}) \toL[\mathbb{C}] \mathcal{B}(L^2(G))$
(`CWM.tex:98-100`). -/
def weylTransformL1 (μG : Measure G) [μG.IsHaarMeasure] :
    Lp ℂ 1 (phaseMeasure μG) →L[ℂ] (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) :=
  LinearMap.mkContinuous
    { toFun := weylTransformL1Op μG
      map_add' := fun f g ↦ ContinuousLinearMap.ext fun φ ↦ by
        change ∫ p, (f + g : Lp ℂ 1 (phaseMeasure μG)) p • schrodingerRep μG p φ ∂phaseMeasure μG =
          (∫ p, f p • schrodingerRep μG p φ ∂phaseMeasure μG) +
            ∫ p, g p • schrodingerRep μG p φ ∂phaseMeasure μG
        rw [← integral_add (integrable_smul_schrodingerRep μG f φ)
          (integrable_smul_schrodingerRep μG g φ)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with p hp
        rw [hp, Pi.add_apply, add_smul]
      map_smul' := fun c f ↦ ContinuousLinearMap.ext fun φ ↦ by
        change ∫ p, (c • f : Lp ℂ 1 (phaseMeasure μG)) p • schrodingerRep μG p φ ∂phaseMeasure μG =
          c • ∫ p, f p • schrodingerRep μG p φ ∂phaseMeasure μG
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with p hp
        rw [hp, Pi.smul_apply, smul_eq_mul, mul_smul] }
    1
    fun f ↦ by
      rw [one_mul]
      exact norm_weylTransformL1Op_le μG f

/-- Evaluation formula for `weylTransformL1` (`CWM.tex:99`). -/
theorem weylTransformL1_apply (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 (phaseMeasure μG)) (φ : Lp ℂ 2 μG) :
    weylTransformL1 μG f φ = ∫ p, f p • schrodingerRep μG p φ ∂phaseMeasure μG := by rfl

/-- Contraction bound $\|W(f)\|_{\mathrm{op}} \le \|f\|_1$. -/
theorem norm_weylTransformL1_le (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 (phaseMeasure μG)) :
    ‖weylTransformL1 μG f‖ ≤ ‖f‖ :=
  norm_weylTransformL1Op_le μG f

/-- `weylTransformL1` agrees with `QuantumHarmonic.invQuantumFourier` after transporting along
`phaseToPlancherelLp`. -/
theorem weylTransformL1_eq_invQuantumFourier (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp ℂ 1 (phaseMeasure μG)) :
    have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
    have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μG) := separableSpace_lp_two_haar μG
    weylTransformL1 μG f =
      QuantumHarmonic.invQuantumFourier
        (isHeisenbergMultiplier_schrodinger μG)
        (isTopIrreducible_schrodinger μG)
        (isSquareIntegrableProjRep_schrodinger μG)
        (phaseToPlancherelLp μG 1 f)
        (L1.integrable_coeFn (phaseToPlancherelLp μG 1 f)) := by
  have : Nontrivial (Lp ℂ 2 μG) := nontrivial_lp_two_haar μG
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μG) := separableSpace_lp_two_haar μG
  let hm := isHeisenbergMultiplier_schrodinger μG
  let hirr := isTopIrreducible_schrodinger μG
  let hsq := isSquareIntegrableProjRep_schrodinger μG
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [weylTransformL1_apply, QuantumHarmonic.invQuantumFourier_apply]
  have hae : (fun ξ ↦ (phaseToPlancherelLp μG 1 f : PontryaginDual (G × PontryaginDual G) → ℂ) ξ •
        hm.dualOp ξ φ) =ᵐ[hm.plancherelMeasure hirr hsq]
      fun ξ ↦ f (hm.symplecticEquiv.symm ξ) • hm.dualOp ξ φ := by
    filter_upwards [coeFn_phaseToPlancherelLp μG 1 f] with ξ hξ
    rw [hξ, Function.comp_apply]
  have hmp := measurePreserving_symplecticEquiv_schrodinger μG
  have hcomp := hmp.integral_comp
    hm.symplecticEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun ξ ↦ f (hm.symplecticEquiv.symm ξ) • hm.dualOp ξ φ)
  change _ = ∫ ξ, (phaseToPlancherelLp μG 1 f : PontryaginDual (G × PontryaginDual G) → ℂ) ξ •
    hm.dualOp ξ φ ∂(hm.plancherelMeasure hirr hsq)
  rw [integral_congr_ae hae, ← hcomp]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [ContinuousMulEquiv.symm_apply_apply, hm.dualOp_symplecticEquiv, schrodingerRepCLM_apply]

/-- **Lemma 2.2(i)** for $p = 1$ (`CWM.tex:145`):
$W(T^t_p f) = W(f)\,\rho(p)$. -/
theorem lemma_2_2_twistedRightTranslate_L1 (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) (f : Lp ℂ 1 (phaseMeasure μG)) :
    weylTransformL1 μG (twistedRightTranslateLp μG 1 p f) =
      (weylTransformL1 μG f).comp (schrodingerRepCLM μG p) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, schrodingerRepCLM_apply, weylTransformL1_apply,
    weylTransformL1_apply]
  have h1 : (∫ q, f q • schrodingerRep μG q (schrodingerRep μG p φ) ∂phaseMeasure μG) =
      ∫ q, (f q * (schrodingerMultiplier q p : ℂ)) •
        schrodingerRep μG (q * p) φ ∂phaseMeasure μG := by
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    rw [schrodingerRep_def, schrodingerRep_def, vecSchrodingerRep_comp, smul_smul,
      schrodingerRep_def]
  rw [h1]
  have hmp : MeasurePreserving (fun q ↦ q * p⁻¹) (phaseMeasure μG) (phaseMeasure μG) :=
    measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  have h2 := hmp.integral_comp (Homeomorph.mulRight p⁻¹).toMeasurableEquiv.measurableEmbedding
    (fun q ↦ (f q * (schrodingerMultiplier q p : ℂ)) • schrodingerRep μG (q * p) φ)
  rw [← h2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_twistedRightTranslateLp μG 1 p f] with q hq
  rw [hq, twistedRightTranslate_apply, inv_mul_cancel_right, smul_eq_mul,
    schrodingerMultiplier_apply]
  simp only [Prod.fst_mul, Prod.fst_inv]
  rw [mul_comm]

/-- **Lemma 2.2(ii)** for $p = 1$ (`CWM.tex:146`):
$W(L^t_p f) = \rho(p)\,W(f)$. -/
theorem lemma_2_2_twistedLeftTranslate_L1 (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) (f : Lp ℂ 1 (phaseMeasure μG)) :
    weylTransformL1 μG (twistedLeftTranslateLp μG 1 p f) =
      (schrodingerRepCLM μG p).comp (weylTransformL1 μG f) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, weylTransformL1_apply, weylTransformL1_apply]
  rw [← (schrodingerRepCLM μG p).integral_comp_comm (integrable_smul_schrodingerRep μG f φ)]
  have h1 : (∫ q, schrodingerRepCLM μG p (f q • schrodingerRep μG q φ) ∂phaseMeasure μG) =
      ∫ q, (f q * (schrodingerMultiplier p q : ℂ)) •
        schrodingerRep μG (p * q) φ ∂phaseMeasure μG := by
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    rw [map_smul, schrodingerRepCLM_apply, schrodingerRep_def, schrodingerRep_def,
      vecSchrodingerRep_comp, smul_smul, schrodingerRep_def]
  rw [h1]
  have hmp : MeasurePreserving (fun q ↦ p⁻¹ * q) (phaseMeasure μG) (phaseMeasure μG) :=
    measurePreserving_mul_left (phaseMeasure μG) p⁻¹
  have h2 := hmp.integral_comp (Homeomorph.mulLeft p⁻¹).toMeasurableEquiv.measurableEmbedding
    (fun q ↦ (f q * (schrodingerMultiplier p q : ℂ)) • schrodingerRep μG (p * q) φ)
  rw [← h2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_twistedLeftTranslateLp μG 1 p f] with q hq
  rw [hq, twistedLeftTranslate_apply, mul_inv_cancel_left, smul_eq_mul,
    schrodingerMultiplier_apply, mul_comm p⁻¹ q, Prod.snd_mul, Prod.snd_inv, mul_comm]

/-- Multiplicativity of the scalar Weyl transform on $L^1(G \times \widehat{G})$:
$W(f \times g) = W(f) \circ W(g)$ (`CWM.tex:122`). -/
theorem weylTransformL1_twistedConv (μG : Measure G) [μG.IsHaarMeasure]
    (f g : Lp ℂ 1 (phaseMeasure μG)) :
    weylTransformL1 μG (twistedConvLp μG f g) =
      (weylTransformL1 μG f).comp (weylTransformL1 μG g) := by
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, twistedConvLp_def, twistedConvLpLeft_def]
  let ev : Lp ℂ 1 (phaseMeasure μG) →L[ℂ] Lp ℂ 2 μG :=
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μG) φ).comp (weylTransformL1 μG)
  change ev (∫ p, leftMulLp μG 1 (f p) (twistedLeftTranslateLp μG 1 p g) ∂phaseMeasure μG) =
    weylTransformL1 μG f (weylTransformL1 μG g φ)
  rw [← ev.integral_comp_comm
    (integrable_leftMul_twistedLeftTranslateLp μG ENNReal.one_ne_top f g),
    weylTransformL1_apply]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  have hsmul : leftMulLp μG 1 (f p) (twistedLeftTranslateLp μG 1 p g) =
      f p • twistedLeftTranslateLp μG 1 p g := by
    apply Lp.ext
    filter_upwards [coeFn_leftMulLp μG 1 (f p) (twistedLeftTranslateLp μG 1 p g),
      Lp.coeFn_smul (f p) (twistedLeftTranslateLp μG 1 p g)] with q h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul]
  change weylTransformL1 μG (leftMulLp μG 1 (f p) (twistedLeftTranslateLp μG 1 p g)) φ = _
  rw [hsmul, map_smul, smul_apply, lemma_2_2_twistedLeftTranslate_L1,
    ContinuousLinearMap.comp_apply, schrodingerRepCLM_apply]

end ScalarWeylL1

/-! ### Section 4: Vector $L^2(G; A)$ Left-Multiplication and Schrödinger Operators -/

section VectorLeftMulLpG

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A]

/-- Pointwise left multiplication by $a \in A$ on $L^2(G; A)$. -/
def leftMulLpG (μG : Measure G) (a : A) :
    Lp A 2 μG →L[ℂ] Lp A 2 μG :=
  (leftMulOp a).compLpL 2 μG

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace A] in
/-- Almost-everywhere evaluation of `leftMulLpG`. -/
theorem coeFn_leftMulLpG (μG : Measure G) (a : A) (φ : Lp A 2 μG) :
    (leftMulLpG μG a φ : G → A) =ᵐ[μG] fun y ↦ a * φ y := by
  filter_upwards [(leftMulOp a).coeFn_compLp φ] with y hy
  exact hy.trans (leftMulOp_apply a (φ y))

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace A] in
/-- Operator norm bound $\|L_a \varphi\|_{L^2(G;A)} \le \|a\| \|\varphi\|_{L^2(G;A)}$. -/
theorem norm_leftMulLpG_le (μG : Measure G) (a : A) (φ : Lp A 2 μG) :
    ‖leftMulLpG μG a φ‖ ≤ ‖a‖ * ‖φ‖ := by
  have h1 : ‖leftMulLpG μG a φ‖ ≤ ‖leftMulOp a‖ * ‖φ‖ :=
    ContinuousLinearMap.norm_compLp_le (leftMulOp a) φ
  have h2 : ‖leftMulOp a‖ ≤ ‖a‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ by
      rw [leftMulOp_apply]
      exact norm_mul_le a b
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg φ))

/-- Continuous $\mathbb{C}$-bilinear left multiplication
$A \times L^2(G; A) \to L^2(G; A)$. -/
def leftMulLpGBilin (μG : Measure G) :
    A →L[ℂ] Lp A 2 μG →L[ℂ] Lp A 2 μG :=
  LinearMap.mkContinuous
    { toFun := leftMulLpG μG
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun φ ↦ by
        apply Lp.ext
        filter_upwards [coeFn_leftMulLpG μG (a + b) φ,
          Lp.coeFn_add (leftMulLpG μG a φ) (leftMulLpG μG b φ),
          coeFn_leftMulLpG μG a φ, coeFn_leftMulLpG μG b φ] with y h1 h2 h3 h4
        rw [h1, add_apply, h2, Pi.add_apply, h3, h4, add_mul]
      map_smul' := fun c a ↦ ContinuousLinearMap.ext fun φ ↦ by
        apply Lp.ext
        filter_upwards [coeFn_leftMulLpG μG (c • a) φ,
          Lp.coeFn_smul c (leftMulLpG μG a φ), coeFn_leftMulLpG μG a φ] with y h1 h2 h3
        rw [h1, RingHom.id_apply, smul_apply, h2, Pi.smul_apply, h3,
          smul_mul_assoc] }
    1
    fun a ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (norm_leftMulLpG_le μG a)

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace A] in
/-- Evaluation of `leftMulLpGBilin`. -/
@[simp]
theorem leftMulLpGBilin_apply (μG : Measure G) (a : A) (φ : Lp A 2 μG) :
    leftMulLpGBilin μG a φ = leftMulLpG μG a φ := by rfl

/-- Vector Schrödinger representation as a bounded linear operator on $L^2(G; A)$. -/
def vecSchrodingerRepCLM (μG : Measure G) [μG.IsHaarMeasure] (p : G × PontryaginDual G) :
    Lp A 2 μG →L[ℂ] Lp A 2 μG :=
  (vecSchrodingerRep μG p).toLinearIsometry.toContinuousLinearMap

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
/-- Evaluation of `vecSchrodingerRepCLM`. -/
@[simp]
theorem vecSchrodingerRepCLM_apply (μG : Measure G) [μG.IsHaarMeasure]
    (p : G × PontryaginDual G) (φ : Lp A 2 μG) :
    vecSchrodingerRepCLM μG p φ = vecSchrodingerRep μG p φ := by rfl

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [CompleteSpace A] in
/-- Left multiplication by $a \in A$ commutes with `vecSchrodingerRep`. -/
theorem leftMulLpG_vecSchrodingerRep (μG : Measure G) [μG.IsHaarMeasure]
    (a : A) (p : G × PontryaginDual G) (φ : Lp A 2 μG) :
    leftMulLpG μG a (vecSchrodingerRep μG p φ) = vecSchrodingerRep μG p (leftMulLpG μG a φ) := by
  apply Lp.ext
  have hmp := measurePreserving_mul_left μG p.1
  filter_upwards [coeFn_leftMulLpG μG a (vecSchrodingerRep μG p φ),
    coeFn_vecSchrodingerRep μG p φ, coeFn_vecSchrodingerRep μG p (leftMulLpG μG a φ),
    hmp.quasiMeasurePreserving.ae (coeFn_leftMulLpG μG a φ)] with y h1 h2 h3 h4
  rw [h1, h2, h3, vecSchrodingerAction_apply, vecSchrodingerAction_apply, h4, mul_smul_comm]

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [CompleteSpace A] in
/-- Associativity of `leftMulLpG`: $L_{ab}\varphi = L_a(L_b\varphi)$. -/
theorem leftMulLpG_mul (μG : Measure G) (a b : A) (φ : Lp A 2 μG) :
    leftMulLpG μG (a * b) φ = leftMulLpG μG a (leftMulLpG μG b φ) := by
  apply Lp.ext
  filter_upwards [coeFn_leftMulLpG μG (a * b) φ,
    coeFn_leftMulLpG μG a (leftMulLpG μG b φ), coeFn_leftMulLpG μG b φ] with y h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

omit [CompleteSpace A] in
/-- Integrability of `p ↦ leftMulLpG μG (f p) (vecSchrodingerRep μG p φ)` for
$f \in L^1(G \times \widehat{G}; A)$ and $\varphi \in L^2(G; A)$. -/
theorem integrable_leftMulLpG_vecSchrodingerRep (μG : Measure G) [μG.IsHaarMeasure]
    (f : Lp A 1 (phaseMeasure μG)) (φ : Lp A 2 μG) :
    Integrable (fun p ↦ leftMulLpG μG (f p) (vecSchrodingerRep μG p φ)) (phaseMeasure μG) := by
  have hmeas : AEStronglyMeasurable
      (fun p ↦ leftMulLpG μG (f p) (vecSchrodingerRep μG p φ)) (phaseMeasure μG) := by
    have hcont : Continuous (fun pair : A × Lp A 2 μG ↦ leftMulLpGBilin μG pair.1 pair.2) :=
      ((leftMulLpGBilin μG).continuous.comp continuous_fst).clm_apply continuous_snd
    exact hcont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).prodMk (continuous_vecSchrodingerRep μG φ).aestronglyMeasurable)
  refine (L1.integrable_coeFn f).norm.mul_const ‖φ‖ |>.mono' hmeas (.of_forall fun p ↦ ?_)
  exact (norm_leftMulLpG_le μG (f p) _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

end VectorLeftMulLpG

end Papers.arxiv_2410_09462
