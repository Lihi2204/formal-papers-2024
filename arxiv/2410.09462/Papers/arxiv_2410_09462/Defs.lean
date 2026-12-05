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

public import PaperLib.Analysis.Fourier.QuantumHarmonic.Moyal
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.PlancherelLCA
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_2.ComplexRadon
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Core Definitions: Phase Space, Twisted Translations, Algebra Operators, and Weyl Multipliers

Core definitions and basic operator properties for the formalization of Singhal and Shravan Kumar,
*Characterization of vector-valued $L^1$-$L^p$ multipliers for Weyl transform*
(`arXiv:2410.09462`).

## Main declarations

* `Papers.arxiv_2410_09462.phaseMeasure`: product Haar measure on $G \times \widehat{G}$ formed
  from a Haar measure $\mu_G$ on a second-countable locally compact Hausdorff abelian group $G$ and
  its canonical Plancherel dual Haar measure on $\widehat{G}$.
* `Papers.arxiv_2410_09462.HasApproxIdentity`,
  `Papers.arxiv_2410_09462.HasBoundedApproxIdentity`,
  `Papers.arxiv_2410_09462.IsReflexiveBanachSpace`: approximate identities and reflexivity.
* `Papers.arxiv_2410_09462.twistedRightTranslate`,
  `Papers.arxiv_2410_09462.twistedLeftTranslate`,
  `Papers.arxiv_2410_09462.twistedRightTranslateLp`,
  `Papers.arxiv_2410_09462.twistedLeftTranslateLp`: twisted translation operators
  $T^t_{(x, \chi)}$ and $L^t_{(x, \chi)}$ on $L^p(G \times \widehat{G}; E)$, proved to be strongly
  continuous families of linear isometries.
* `Papers.arxiv_2410_09462.rightMulOp`, `Papers.arxiv_2410_09462.leftMulOp`,
  `Papers.arxiv_2410_09462.rightMulLp`, `Papers.arxiv_2410_09462.leftMulLp`,
  `Papers.arxiv_2410_09462.rightMulTwistedTranslateLp`,
  `Papers.arxiv_2410_09462.leftMulTwistedTranslateLp`,
  `Papers.arxiv_2410_09462.elemTensorLp`: algebra multiplication operators $M_a$, $\Lambda_a$,
  tensor operators $M_a \widehat{\otimes} T^t_{(x, \chi)}$, and elementary tensors.
* `Papers.arxiv_2410_09462.IsWeylMultiplier`: Definition 2.5 of vector-valued $L^1$-$L^p$ Weyl
  multipliers.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise QuantumHarmonic

namespace Papers.arxiv_2410_09462

/-! ### Section 1: Phase Space Measure and Approximate Identities -/

section PhaseMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] in
private lemma regular_of_isHaarMeasure (μG : Measure G) [μG.IsHaarMeasure] : μG.Regular :=
  Measure.regular_of_locallyCompact_secondCountable μG

/-- Product Haar measure $\mu_G \otimes \widehat{\mu}_G$ on the phase space $G \times \widehat{G}$,
using the canonical Plancherel dual Haar measure `PontryaginDual.dualMeasure μG`. -/
def phaseMeasure (μG : Measure G) [μG.IsHaarMeasure] :
    Measure (G × PontryaginDual G) :=
  have : μG.Regular := regular_of_isHaarMeasure μG
  μG.prod (PontryaginDual.dualMeasure μG)

/-- Definitional unfolding of `phaseMeasure`. -/
lemma phaseMeasure_def (μG : Measure G) [μG.IsHaarMeasure] :
    have : μG.Regular := Measure.regular_of_locallyCompact_secondCountable μG
    phaseMeasure μG = μG.prod (PontryaginDual.dualMeasure μG) := by rfl

instance isHaarMeasure_phaseMeasure (μG : Measure G) [μG.IsHaarMeasure] :
    (phaseMeasure μG).IsHaarMeasure := by
  have : μG.Regular := regular_of_isHaarMeasure μG
  rw [phaseMeasure_def]
  infer_instance

instance sigmaFinite_phaseMeasure (μG : Measure G) [μG.IsHaarMeasure] :
    SigmaFinite (phaseMeasure μG) := by
  have : μG.Regular := regular_of_isHaarMeasure μG
  rw [phaseMeasure_def]
  infer_instance

instance regular_phaseMeasure (μG : Measure G) [μG.IsHaarMeasure] :
    (phaseMeasure μG).Regular := by
  have : (phaseMeasure μG).IsHaarMeasure := isHaarMeasure_phaseMeasure μG
  exact Measure.regular_of_locallyCompact_secondCountable (phaseMeasure μG)

instance isMulRightInvariant_phaseMeasure (μG : Measure G) [μG.IsHaarMeasure] :
    (phaseMeasure μG).IsMulRightInvariant := by
  have : (phaseMeasure μG).IsHaarMeasure := isHaarMeasure_phaseMeasure μG
  infer_instance

instance isInvInvariant_phaseMeasure (μG : Measure G) [μG.IsHaarMeasure] :
    (phaseMeasure μG).IsInvInvariant := by
  have : (phaseMeasure μG).IsHaarMeasure := isHaarMeasure_phaseMeasure μG
  have : (phaseMeasure μG).Regular := regular_phaseMeasure μG
  infer_instance

end PhaseMeasure

section ApproxIdentity

/-- A non-unital normed ring `A` has an approximate identity if there exists a proper filter `l` on
`A` along which left and right multiplication converge pointwise to the identity map. -/
def HasApproxIdentity (A : Type*) [NonUnitalNormedRing A] : Prop :=
  ∃ l : Filter A, l.NeBot ∧
    (∀ a : A, Tendsto (fun e ↦ e * a) l (𝓝 a)) ∧
    (∀ a : A, Tendsto (fun e ↦ a * e) l (𝓝 a))

/-- Definitional unfolding of `HasApproxIdentity`. -/
lemma hasApproxIdentity_def (A : Type*) [NonUnitalNormedRing A] :
    HasApproxIdentity A =
      (∃ l : Filter A, l.NeBot ∧
        (∀ a : A, Tendsto (fun e ↦ e * a) l (𝓝 a)) ∧
        (∀ a : A, Tendsto (fun e ↦ a * e) l (𝓝 a))) := by rfl

/-- Characterization of `HasApproxIdentity`. -/
@[simp]
theorem hasApproxIdentity_iff (A : Type*) [NonUnitalNormedRing A] :
    HasApproxIdentity A ↔
      ∃ l : Filter A, l.NeBot ∧
        (∀ a : A, Tendsto (fun e ↦ e * a) l (𝓝 a)) ∧
        (∀ a : A, Tendsto (fun e ↦ a * e) l (𝓝 a)) := by rfl

/-- A non-unital normed ring `A` has a bounded approximate identity if there exists a constant
`C ≥ 0` and a proper filter `l` on `A` eventually supported in the closed ball of radius `C` along
which left and right multiplication converge pointwise to the identity map. -/
def HasBoundedApproxIdentity (A : Type*) [NonUnitalNormedRing A] : Prop :=
  ∃ (C : ℝ) (l : Filter A), 0 ≤ C ∧ l.NeBot ∧
    (∀ᶠ e in l, ‖e‖ ≤ C) ∧
    (∀ a : A, Tendsto (fun e ↦ e * a) l (𝓝 a)) ∧
    (∀ a : A, Tendsto (fun e ↦ a * e) l (𝓝 a))

/-- Definitional unfolding of `HasBoundedApproxIdentity`. -/
lemma hasBoundedApproxIdentity_def (A : Type*) [NonUnitalNormedRing A] :
    HasBoundedApproxIdentity A =
      (∃ (C : ℝ) (l : Filter A), 0 ≤ C ∧ l.NeBot ∧
        (∀ᶠ e in l, ‖e‖ ≤ C) ∧
        (∀ a : A, Tendsto (fun e ↦ e * a) l (𝓝 a)) ∧
        (∀ a : A, Tendsto (fun e ↦ a * e) l (𝓝 a))) := by rfl

/-- Characterization of `HasBoundedApproxIdentity`. -/
@[simp]
theorem hasBoundedApproxIdentity_iff (A : Type*) [NonUnitalNormedRing A] :
    HasBoundedApproxIdentity A ↔
      ∃ (C : ℝ) (l : Filter A), 0 ≤ C ∧ l.NeBot ∧
        (∀ᶠ e in l, ‖e‖ ≤ C) ∧
        (∀ a : A, Tendsto (fun e ↦ e * a) l (𝓝 a)) ∧
        (∀ a : A, Tendsto (fun e ↦ a * e) l (𝓝 a)) := by rfl

/-- Every bounded approximate identity is in particular an approximate identity. -/
theorem HasBoundedApproxIdentity.hasApproxIdentity {A : Type*} [NonUnitalNormedRing A]
    (h : HasBoundedApproxIdentity A) : HasApproxIdentity A := by
  rcases h with ⟨_, l, _, hl, _, hL, hR⟩
  exact ⟨l, hl, hL, hR⟩

/-- Any net indexed by a nonempty directed preorder forming a bounded approximate identity yields
`HasBoundedApproxIdentity`. -/
theorem hasBoundedApproxIdentity_of_net {A ι : Type*} [NonUnitalNormedRing A]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (e : ι → A) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ i, ‖e i‖ ≤ C)
    (hL : ∀ a : A, Tendsto (fun i ↦ e i * a) atTop (𝓝 a))
    (hR : ∀ a : A, Tendsto (fun i ↦ a * e i) atTop (𝓝 a)) :
    HasBoundedApproxIdentity A := by
  refine ⟨C, Filter.map e atTop, hC, Filter.map_neBot, ?_, ?_, ?_⟩
  · exact Filter.eventually_map.mpr (Eventually.of_forall hbd)
  · intro a; exact tendsto_map'_iff.mpr (hL a)
  · intro a; exact tendsto_map'_iff.mpr (hR a)

/-- Any unital normed ring has a bounded approximate identity (the constant `1`). -/
theorem hasBoundedApproxIdentity_of_normedRing (A : Type*) [NormedRing A] :
    HasBoundedApproxIdentity A := by
  refine ⟨‖(1 : A)‖, (pure (1 : A) : Filter A), norm_nonneg _, pure_neBot, ?_, ?_, ?_⟩
  · exact Filter.eventually_pure.mpr le_rfl
  · intro a
    rw [Filter.tendsto_pure_left]
    intro s hs; simpa using mem_of_mem_nhds hs
  · intro a
    rw [Filter.tendsto_pure_left]
    intro s hs; simpa using mem_of_mem_nhds hs

/-- A complex Banach space `E` is reflexive if the canonical evaluation map into its bidual is
surjective. -/
def IsReflexiveBanachSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E)

/-- Definitional unfolding of `IsReflexiveBanachSpace`. -/
lemma isReflexiveBanachSpace_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsReflexiveBanachSpace E =
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E) := by rfl

/-- Characterization of `IsReflexiveBanachSpace`. -/
@[simp]
theorem isReflexiveBanachSpace_iff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsReflexiveBanachSpace E ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E) := by rfl

end ApproxIdentity

/-! ### Section 2: Twisted Translations $T^t_{(x, \chi)}$ and $L^t_{(x, \chi)}$ -/

section PointwiseTwistedTranslations

variable {G E : Type*} [CommGroup G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Pointwise right twisted translation $(T^t_{(x', \chi')} f)(x, \chi) =
\chi'(x x'^{-1}) f(x x'^{-1}, \chi \overline{\chi'})$ (Section 2). -/
def twistedRightTranslate (p : G × PontryaginDual G) (f : G × PontryaginDual G → E) :
    G × PontryaginDual G → E :=
  fun q ↦ (p.2 (q.1 * p.1⁻¹) : ℂ) • f (q * p⁻¹)

/-- Definitional unfolding of `twistedRightTranslate`. -/
lemma twistedRightTranslate_def (p : G × PontryaginDual G) (f : G × PontryaginDual G → E) :
    twistedRightTranslate p f = fun q ↦ (p.2 (q.1 * p.1⁻¹) : ℂ) • f (q * p⁻¹) := by rfl

/-- Evaluation formula for `twistedRightTranslate`. -/
@[simp]
theorem twistedRightTranslate_apply (p : G × PontryaginDual G) (f : G × PontryaginDual G → E)
    (q : G × PontryaginDual G) :
    twistedRightTranslate p f q = (p.2 (q.1 * p.1⁻¹) : ℂ) • f (q * p⁻¹) := by rfl

/-- Pointwise left twisted translation $(L^t_{(x', \chi')} f)(x, \chi) =
(\chi \overline{\chi'})(x') f(x x'^{-1}, \chi \overline{\chi'})$ (Section 2). -/
def twistedLeftTranslate (p : G × PontryaginDual G) (f : G × PontryaginDual G → E) :
    G × PontryaginDual G → E :=
  fun q ↦ ((q.2 * p.2⁻¹) p.1 : ℂ) • f (q * p⁻¹)

/-- Definitional unfolding of `twistedLeftTranslate`. -/
lemma twistedLeftTranslate_def (p : G × PontryaginDual G) (f : G × PontryaginDual G → E) :
    twistedLeftTranslate p f = fun q ↦ ((q.2 * p.2⁻¹) p.1 : ℂ) • f (q * p⁻¹) := by rfl

/-- Evaluation formula for `twistedLeftTranslate`. -/
@[simp]
theorem twistedLeftTranslate_apply (p : G × PontryaginDual G) (f : G × PontryaginDual G → E)
    (q : G × PontryaginDual G) :
    twistedLeftTranslate p f q = ((q.2 * p.2⁻¹) p.1 : ℂ) • f (q * p⁻¹) := by rfl

/-- The identity element acts trivially under `twistedRightTranslate`. -/
@[simp]
theorem twistedRightTranslate_one (f : G × PontryaginDual G → E) :
    twistedRightTranslate (1 : G × PontryaginDual G) f = f := by
  ext q; simp

/-- The identity element acts trivially under `twistedLeftTranslate`. -/
@[simp]
theorem twistedLeftTranslate_one (f : G × PontryaginDual G → E) :
    twistedLeftTranslate (1 : G × PontryaginDual G) f = f := by
  ext q; simp

/-- Right and left twisted translations commute pointwise: $T^t_r (L^t_p f) = L^t_p (T^t_r f)$. -/
theorem twistedRightTranslate_twistedLeftTranslate (r p : G × PontryaginDual G)
    (f : G × PontryaginDual G → E) :
    twistedRightTranslate r (twistedLeftTranslate p f) =
      twistedLeftTranslate p (twistedRightTranslate r f) := by
  ext ⟨x, χ⟩
  simp only [twistedRightTranslate_apply, twistedLeftTranslate_apply, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_inv, Prod.snd_inv, smul_smul]
  have harg : (x, χ) * r⁻¹ * p⁻¹ = (x, χ) * p⁻¹ * r⁻¹ := by
    ext <;> simp [mul_comm, mul_left_comm]
  rw [harg]
  congr 1
  simp only [PontryaginDual.mul_apply, PontryaginDual.inv_apply, map_mul, map_inv,
    Circle.coe_mul, Circle.coe_inv]
  ring

/-- Composition law for `twistedLeftTranslate`:
$L^t_p (L^t_r f) = r_2(p_1) \cdot L^t_{p r} f$. -/
theorem twistedLeftTranslate_twistedLeftTranslate (p r : G × PontryaginDual G)
    (f : G × PontryaginDual G → E) :
    twistedLeftTranslate p (twistedLeftTranslate r f) =
      fun q ↦ (r.2 p.1 : ℂ) • twistedLeftTranslate (p * r) f q := by
  ext ⟨x, χ⟩
  simp only [twistedLeftTranslate_apply, Prod.fst_mul, Prod.snd_mul, Prod.snd_inv, smul_smul]
  have harg : (x, χ) * p⁻¹ * r⁻¹ = (x, χ) * (p * r)⁻¹ := by
    rw [mul_inv_rev, mul_assoc]; congr 1; exact mul_comm _ _
  rw [harg]
  congr 1
  simp only [PontryaginDual.mul_apply, PontryaginDual.inv_apply, map_mul,
    Circle.coe_mul, Circle.coe_inv, mul_inv_rev]
  have hcancel : (r.2 p.1 : ℂ) * (r.2 p.1 : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Circle.coe_ne_zero _)
  calc
    ((χ p.1 : ℂ) * (p.2 p.1 : ℂ)⁻¹) *
        ((χ r.1 : ℂ) * (p.2 r.1 : ℂ)⁻¹ * (r.2 r.1 : ℂ)⁻¹) =
      (r.2 p.1 : ℂ) * (r.2 p.1 : ℂ)⁻¹ *
        ((χ p.1 : ℂ) * (p.2 p.1 : ℂ)⁻¹ * ((χ r.1 : ℂ) * (p.2 r.1 : ℂ)⁻¹ * (r.2 r.1 : ℂ)⁻¹)) := by
      rw [hcancel, one_mul]
    _ = _ := by ring

/-- Composition law for `twistedRightTranslate`:
$T^t_r (T^t_p f) = r_2(p_1) \cdot T^t_{p r} f$. -/
theorem twistedRightTranslate_twistedRightTranslate (r p : G × PontryaginDual G)
    (f : G × PontryaginDual G → E) :
    twistedRightTranslate r (twistedRightTranslate p f) =
      fun q ↦ (r.2 p.1 : ℂ) • twistedRightTranslate (p * r) f q := by
  ext ⟨x, χ⟩
  simp only [twistedRightTranslate_apply, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, smul_smul]
  have harg : (x, χ) * r⁻¹ * p⁻¹ = (x, χ) * (p * r)⁻¹ := by
    rw [mul_inv_rev, mul_assoc]
  rw [harg]
  congr 1
  simp only [PontryaginDual.mul_apply, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv,
    mul_inv_rev]
  have hcancel : (r.2 p.1 : ℂ) * (r.2 p.1 : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Circle.coe_ne_zero _)
  calc
    (r.2 x : ℂ) * (r.2 r.1 : ℂ)⁻¹ * ((p.2 x : ℂ) * (p.2 r.1 : ℂ)⁻¹ * (p.2 p.1 : ℂ)⁻¹) =
      (r.2 p.1 : ℂ) * (r.2 p.1 : ℂ)⁻¹ *
        ((r.2 x : ℂ) * (r.2 r.1 : ℂ)⁻¹ * ((p.2 x : ℂ) * (p.2 r.1 : ℂ)⁻¹ * (p.2 p.1 : ℂ)⁻¹)) := by
      rw [hcancel, one_mul]
    _ = _ := by ring

/-- Norm identity for `twistedRightTranslate`. -/
theorem norm_twistedRightTranslate (p : G × PontryaginDual G) (f : G × PontryaginDual G → E)
    (q : G × PontryaginDual G) :
    ‖twistedRightTranslate p f q‖ = ‖f (q * p⁻¹)‖ := by
  rw [twistedRightTranslate_apply, norm_smul, Circle.norm_coe, one_mul]

/-- Norm identity for `twistedLeftTranslate`. -/
theorem norm_twistedLeftTranslate (p : G × PontryaginDual G) (f : G × PontryaginDual G → E)
    (q : G × PontryaginDual G) :
    ‖twistedLeftTranslate p f q‖ = ‖f (q * p⁻¹)‖ := by
  rw [twistedLeftTranslate_apply, norm_smul, Circle.norm_coe, one_mul]

end PointwiseTwistedTranslations

section LpTwistedTranslations

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Joint continuity of the Pontryagin duality pairing
$(\chi, x) \mapsto \chi(x) \in \mathbb{C}$. -/
theorem continuous_char_eval :
    Continuous (fun pair : PontryaginDual G × G ↦ (pair.1 pair.2 : ℂ)) := by
  have h1 : Continuous (fun χ : PontryaginDual G ↦ (χ : C(G, Circle))) := continuous_induced_dom
  exact continuous_subtype_val.comp
    ((continuous_eval (F := C(G, Circle))).comp (h1.prodMap continuous_id))

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_rightPhase (p : G × PontryaginDual G) :
    Continuous (fun q : G × PontryaginDual G ↦ (p.2 (q.1 * p.1⁻¹) : ℂ)) :=
  continuous_subtype_val.comp ((map_continuous p.2).comp (continuous_fst.mul continuous_const))

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_leftPhase (p : G × PontryaginDual G) :
    Continuous (fun q : G × PontryaginDual G ↦ ((q.2 * p.2⁻¹) p.1 : ℂ)) :=
  continuous_char_eval.comp ((continuous_snd.mul continuous_const).prodMk continuous_const)

private lemma eLpNorm_twistedRightTranslate (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} {f : G × PontryaginDual G → E} (hf : AEStronglyMeasurable f (phaseMeasure μG))
    (p : G × PontryaginDual G) :
    eLpNorm (twistedRightTranslate p f) q (phaseMeasure μG) = eLpNorm f q (phaseMeasure μG) := by
  have hmp : MeasurePreserving (· * p⁻¹) (phaseMeasure μG) (phaseMeasure μG) :=
    measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  have hcomp : AEStronglyMeasurable (fun z ↦ f (z * p⁻¹)) (phaseMeasure μG) :=
    hf.comp_measurePreserving hmp
  have htr : AEStronglyMeasurable (twistedRightTranslate p f) (phaseMeasure μG) :=
    (continuous_rightPhase p).aestronglyMeasurable.smul hcomp
  rw [eLpNorm_congr_norm_ae htr hcomp (.of_forall fun z ↦ norm_twistedRightTranslate p f z)]
  exact eLpNorm_comp_measurePreserving hf hmp

private lemma eLpNorm_twistedLeftTranslate (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} {f : G × PontryaginDual G → E} (hf : AEStronglyMeasurable f (phaseMeasure μG))
    (p : G × PontryaginDual G) :
    eLpNorm (twistedLeftTranslate p f) q (phaseMeasure μG) = eLpNorm f q (phaseMeasure μG) := by
  have hmp : MeasurePreserving (· * p⁻¹) (phaseMeasure μG) (phaseMeasure μG) :=
    measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  have hcomp : AEStronglyMeasurable (fun z ↦ f (z * p⁻¹)) (phaseMeasure μG) :=
    hf.comp_measurePreserving hmp
  have htr : AEStronglyMeasurable (twistedLeftTranslate p f) (phaseMeasure μG) :=
    (continuous_leftPhase p).aestronglyMeasurable.smul hcomp
  rw [eLpNorm_congr_norm_ae htr hcomp (.of_forall fun z ↦ norm_twistedLeftTranslate p f z)]
  exact eLpNorm_comp_measurePreserving hf hmp

/-- `MemLp` is preserved by `twistedRightTranslate`. -/
theorem memLp_twistedRightTranslate (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} {f : G × PontryaginDual G → E} (hf : MemLp f q (phaseMeasure μG))
    (p : G × PontryaginDual G) :
    MemLp (twistedRightTranslate p f) q (phaseMeasure μG) := by
  rw [memLp_iff, eLpNorm_twistedRightTranslate μG hf.aestronglyMeasurable p]
  exact hf.eLpNorm_lt_top

/-- `MemLp` is preserved by `twistedLeftTranslate`. -/
theorem memLp_twistedLeftTranslate (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} {f : G × PontryaginDual G → E} (hf : MemLp f q (phaseMeasure μG))
    (p : G × PontryaginDual G) :
    MemLp (twistedLeftTranslate p f) q (phaseMeasure μG) := by
  rw [memLp_iff, eLpNorm_twistedLeftTranslate μG hf.aestronglyMeasurable p]
  exact hf.eLpNorm_lt_top

private def twistedRightTranslateLpIsometry (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (p : G × PontryaginDual G) :
    Lp E q (phaseMeasure μG) →ₗᵢ[ℂ] Lp E q (phaseMeasure μG) where
  toFun f := (memLp_twistedRightTranslate μG (Lp.memLp f) p).toLp (twistedRightTranslate p f)
  map_add' f g := by
    apply Lp.ext
    have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
    have hadd : ∀ᵐ z ∂phaseMeasure μG, (⇑(f + g)) z = f z + g z := Lp.coeFn_add f g
    filter_upwards [(memLp_twistedRightTranslate μG (Lp.memLp (f + g)) p).coeFn_toLp,
      Lp.coeFn_add ((memLp_twistedRightTranslate μG (Lp.memLp f) p).toLp _)
        ((memLp_twistedRightTranslate μG (Lp.memLp g) p).toLp _),
      (memLp_twistedRightTranslate μG (Lp.memLp f) p).coeFn_toLp,
      (memLp_twistedRightTranslate μG (Lp.memLp g) p).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae hadd] with z h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, twistedRightTranslate_apply, twistedRightTranslate_apply,
      twistedRightTranslate_apply, h5, smul_add]
  map_smul' c f := by
    apply Lp.ext
    have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
    have hsmul : ∀ᵐ z ∂phaseMeasure μG, (⇑(c • f)) z = c • f z := Lp.coeFn_smul c f
    filter_upwards [(memLp_twistedRightTranslate μG (Lp.memLp (c • f)) p).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_twistedRightTranslate μG (Lp.memLp f) p).toLp _),
      (memLp_twistedRightTranslate μG (Lp.memLp f) p).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae hsmul] with z h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, twistedRightTranslate_apply,
      twistedRightTranslate_apply, h4, smul_comm]
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    change eLpNorm (⇑((memLp_twistedRightTranslate μG (Lp.memLp f) p).toLp
      (twistedRightTranslate p f))) q (phaseMeasure μG) = eLpNorm (⇑f) q (phaseMeasure μG)
    rw [eLpNorm_congr_ae (memLp_twistedRightTranslate μG (Lp.memLp f) p).coeFn_toLp]
    exact eLpNorm_twistedRightTranslate μG (Lp.aestronglyMeasurable f) p

private def twistedLeftTranslateLpIsometry (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (p : G × PontryaginDual G) :
    Lp E q (phaseMeasure μG) →ₗᵢ[ℂ] Lp E q (phaseMeasure μG) where
  toFun f := (memLp_twistedLeftTranslate μG (Lp.memLp f) p).toLp (twistedLeftTranslate p f)
  map_add' f g := by
    apply Lp.ext
    have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
    have hadd : ∀ᵐ z ∂phaseMeasure μG, (⇑(f + g)) z = f z + g z := Lp.coeFn_add f g
    filter_upwards [(memLp_twistedLeftTranslate μG (Lp.memLp (f + g)) p).coeFn_toLp,
      Lp.coeFn_add ((memLp_twistedLeftTranslate μG (Lp.memLp f) p).toLp _)
        ((memLp_twistedLeftTranslate μG (Lp.memLp g) p).toLp _),
      (memLp_twistedLeftTranslate μG (Lp.memLp f) p).coeFn_toLp,
      (memLp_twistedLeftTranslate μG (Lp.memLp g) p).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae hadd] with z h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, twistedLeftTranslate_apply, twistedLeftTranslate_apply,
      twistedLeftTranslate_apply, h5, smul_add]
  map_smul' c f := by
    apply Lp.ext
    have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
    have hsmul : ∀ᵐ z ∂phaseMeasure μG, (⇑(c • f)) z = c • f z := Lp.coeFn_smul c f
    filter_upwards [(memLp_twistedLeftTranslate μG (Lp.memLp (c • f)) p).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_twistedLeftTranslate μG (Lp.memLp f) p).toLp _),
      (memLp_twistedLeftTranslate μG (Lp.memLp f) p).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae hsmul] with z h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, twistedLeftTranslate_apply,
      twistedLeftTranslate_apply, h4, smul_comm]
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    change eLpNorm (⇑((memLp_twistedLeftTranslate μG (Lp.memLp f) p).toLp
      (twistedLeftTranslate p f))) q (phaseMeasure μG) = eLpNorm (⇑f) q (phaseMeasure μG)
    rw [eLpNorm_congr_ae (memLp_twistedLeftTranslate μG (Lp.memLp f) p).coeFn_toLp]
    exact eLpNorm_twistedLeftTranslate μG (Lp.aestronglyMeasurable f) p

/-- Right twisted translation $T^t_{(x, \chi)}$ as a linear isometry equivalence on
$L^q(G \times \widehat{G}; E)$. -/
def twistedRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (p : G × PontryaginDual G) :
    Lp E q (phaseMeasure μG) ≃ₗᵢ[ℂ] Lp E q (phaseMeasure μG) :=
  LinearIsometryEquiv.ofSurjective (twistedRightTranslateLpIsometry μG q p) fun g ↦ by
    set h : Lp E q (phaseMeasure μG) :=
      (p.2 p.1 : ℂ) • twistedRightTranslateLpIsometry μG q p⁻¹ g
    refine ⟨h, ?_⟩
    apply Lp.ext
    have hmp1 := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
    have hsmul : ∀ᵐ z ∂phaseMeasure μG,
        h z = (p.2 p.1 : ℂ) • (twistedRightTranslateLpIsometry μG q p⁻¹ g) z :=
      Lp.coeFn_smul (p.2 p.1 : ℂ) (twistedRightTranslateLpIsometry μG q p⁻¹ g)
    have hz1_ae : ∀ᵐ z ∂phaseMeasure μG,
        (twistedRightTranslateLpIsometry μG q p h) z = twistedRightTranslate p h z :=
      (memLp_twistedRightTranslate μG (Lp.memLp h) p).coeFn_toLp
    have hz3_ae : ∀ᵐ z ∂phaseMeasure μG,
        (twistedRightTranslateLpIsometry μG q p⁻¹ g) z = twistedRightTranslate p⁻¹ g z :=
      (memLp_twistedRightTranslate μG (Lp.memLp g) p⁻¹).coeFn_toLp
    filter_upwards [hz1_ae, hmp1.quasiMeasurePreserving.ae hsmul,
      hmp1.quasiMeasurePreserving.ae hz3_ae] with z hz1 hz2 hz3
    rw [hz1, twistedRightTranslate_apply, hz2, hz3, twistedRightTranslate_apply]
    have hmul : z * p⁻¹ * p = z := inv_mul_cancel_right z p
    have hfst : (z * p⁻¹).1 = z.1 * p.1⁻¹ := rfl
    rw [inv_inv, hmul, hfst, smul_smul, smul_smul]
    simp only [Prod.snd_inv, Prod.fst_inv, PontryaginDual.inv_apply, map_mul, map_inv,
      Circle.coe_mul, Circle.coe_inv, inv_inv]
    suffices ((p.2 z.1 : ℂ) * (p.2 p.1 : ℂ)⁻¹ * (p.2 p.1 : ℂ) *
        ((p.2 z.1 : ℂ)⁻¹ * (p.2 p.1 : ℂ) * (p.2 p.1 : ℂ)⁻¹)) = 1 by
      rw [this, one_smul]
    field_simp [Circle.coe_ne_zero]

/-- Left twisted translation $L^t_{(x, \chi)}$ as a linear isometry equivalence on
$L^q(G \times \widehat{G}; E)$. -/
def twistedLeftTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (p : G × PontryaginDual G) :
    Lp E q (phaseMeasure μG) ≃ₗᵢ[ℂ] Lp E q (phaseMeasure μG) :=
  LinearIsometryEquiv.ofSurjective (twistedLeftTranslateLpIsometry μG q p) fun g ↦ by
    set h : Lp E q (phaseMeasure μG) :=
      (p.2 p.1 : ℂ) • twistedLeftTranslateLpIsometry μG q p⁻¹ g
    refine ⟨h, ?_⟩
    apply Lp.ext
    have hmp1 := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
    have hsmul : ∀ᵐ z ∂phaseMeasure μG,
        h z = (p.2 p.1 : ℂ) • (twistedLeftTranslateLpIsometry μG q p⁻¹ g) z :=
      Lp.coeFn_smul (p.2 p.1 : ℂ) (twistedLeftTranslateLpIsometry μG q p⁻¹ g)
    have hz1_ae : ∀ᵐ z ∂phaseMeasure μG,
        (twistedLeftTranslateLpIsometry μG q p h) z = twistedLeftTranslate p h z :=
      (memLp_twistedLeftTranslate μG (Lp.memLp h) p).coeFn_toLp
    have hz3_ae : ∀ᵐ z ∂phaseMeasure μG,
        (twistedLeftTranslateLpIsometry μG q p⁻¹ g) z = twistedLeftTranslate p⁻¹ g z :=
      (memLp_twistedLeftTranslate μG (Lp.memLp g) p⁻¹).coeFn_toLp
    filter_upwards [hz1_ae, hmp1.quasiMeasurePreserving.ae hsmul,
      hmp1.quasiMeasurePreserving.ae hz3_ae] with z hz1 hz2 hz3
    rw [hz1, twistedLeftTranslate_apply, hz2, hz3, twistedLeftTranslate_apply]
    have hmul : z * p⁻¹ * p = z := inv_mul_cancel_right z p
    have hsnd : (z * p⁻¹).2 = z.2 * p.2⁻¹ := rfl
    rw [inv_inv, hmul, hsnd, smul_smul, smul_smul]
    simp only [Prod.snd_inv, Prod.fst_inv, PontryaginDual.mul_apply, PontryaginDual.inv_apply,
      map_inv, Circle.coe_mul, Circle.coe_inv, inv_inv]
    suffices ((z.2 p.1 : ℂ) * (p.2 p.1 : ℂ)⁻¹ * (p.2 p.1 : ℂ) *
        ((z.2 p.1 : ℂ) * (p.2 p.1 : ℂ)⁻¹ * (p.2 p.1 : ℂ))⁻¹) = 1 by
      rw [this, one_smul]
    field_simp [Circle.coe_ne_zero]

/-- Almost-everywhere evaluation of `twistedRightTranslateLp`. -/
theorem coeFn_twistedRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (p : G × PontryaginDual G) (f : Lp E q (phaseMeasure μG)) :
    (twistedRightTranslateLp μG q p f : G × PontryaginDual G → E) =ᵐ[phaseMeasure μG]
      twistedRightTranslate p f :=
  (memLp_twistedRightTranslate μG (Lp.memLp f) p).coeFn_toLp

/-- Almost-everywhere evaluation of `twistedLeftTranslateLp`. -/
theorem coeFn_twistedLeftTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (p : G × PontryaginDual G) (f : Lp E q (phaseMeasure μG)) :
    (twistedLeftTranslateLp μG q p f : G × PontryaginDual G → E) =ᵐ[phaseMeasure μG]
      twistedLeftTranslate p f :=
  (memLp_twistedLeftTranslate μG (Lp.memLp f) p).coeFn_toLp

/-- `twistedRightTranslateLp` at `(1, 1)` is the identity. -/
@[simp]
theorem twistedRightTranslateLp_one (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : Lp E q (phaseMeasure μG)) :
    twistedRightTranslateLp μG q 1 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_twistedRightTranslateLp μG q 1 f] with z hz
  rw [hz, twistedRightTranslate_one]

/-- `twistedLeftTranslateLp` at `(1, 1)` is the identity. -/
@[simp]
theorem twistedLeftTranslateLp_one (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : Lp E q (phaseMeasure μG)) :
    twistedLeftTranslateLp μG q 1 f = f := by
  apply Lp.ext
  filter_upwards [coeFn_twistedLeftTranslateLp μG q 1 f] with z hz
  rw [hz, twistedLeftTranslate_one]

/-- Right and left twisted translations commute on `Lp`. -/
theorem twistedRightTranslateLp_twistedLeftTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (r p : G × PontryaginDual G)
    (f : Lp E q (phaseMeasure μG)) :
    twistedRightTranslateLp μG q r (twistedLeftTranslateLp μG q p f) =
      twistedLeftTranslateLp μG q p (twistedRightTranslateLp μG q r f) := by
  apply Lp.ext
  have hmpr := measurePreserving_mul_right (phaseMeasure μG) r⁻¹
  have hmpp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  filter_upwards [coeFn_twistedRightTranslateLp μG q r (twistedLeftTranslateLp μG q p f),
    coeFn_twistedLeftTranslateLp μG q p (twistedRightTranslateLp μG q r f),
    hmpr.quasiMeasurePreserving.ae (coeFn_twistedLeftTranslateLp μG q p f),
    hmpp.quasiMeasurePreserving.ae (coeFn_twistedRightTranslateLp μG q r f)] with z h1 h2 h3 h4
  rw [h1, h2, twistedRightTranslate_apply, twistedLeftTranslate_apply, h3, h4]
  exact congr_fun (twistedRightTranslate_twistedLeftTranslate r p f) z

/-- Composition law for `twistedLeftTranslateLp`:
$L^t_p (L^t_r f) = r_2(p_1) \cdot L^t_{p r} f$. -/
theorem twistedLeftTranslateLp_comp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (p r : G × PontryaginDual G) (f : Lp E q (phaseMeasure μG)) :
    twistedLeftTranslateLp μG q p (twistedLeftTranslateLp μG q r f) =
      (r.2 p.1 : ℂ) • twistedLeftTranslateLp μG q (p * r) f := by
  apply Lp.ext
  have hmpp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  filter_upwards [coeFn_twistedLeftTranslateLp μG q p (twistedLeftTranslateLp μG q r f),
    Lp.coeFn_smul (r.2 p.1 : ℂ) (twistedLeftTranslateLp μG q (p * r) f),
    coeFn_twistedLeftTranslateLp μG q (p * r) f,
    hmpp.quasiMeasurePreserving.ae (coeFn_twistedLeftTranslateLp μG q r f)] with z h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, twistedLeftTranslate_apply, h4]
  exact congr_fun (twistedLeftTranslate_twistedLeftTranslate p r f) z

/-- Composition law for `twistedRightTranslateLp`:
$T^t_r (T^t_p f) = r_2(p_1) \cdot T^t_{p r} f$. -/
theorem twistedRightTranslateLp_comp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (r p : G × PontryaginDual G) (f : Lp E q (phaseMeasure μG)) :
    twistedRightTranslateLp μG q r (twistedRightTranslateLp μG q p f) =
      (r.2 p.1 : ℂ) • twistedRightTranslateLp μG q (p * r) f := by
  apply Lp.ext
  have hmpr := measurePreserving_mul_right (phaseMeasure μG) r⁻¹
  filter_upwards [coeFn_twistedRightTranslateLp μG q r (twistedRightTranslateLp μG q p f),
    Lp.coeFn_smul (r.2 p.1 : ℂ) (twistedRightTranslateLp μG q (p * r) f),
    coeFn_twistedRightTranslateLp μG q (p * r) f,
    hmpr.quasiMeasurePreserving.ae (coeFn_twistedRightTranslateLp μG q p f)] with z h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, twistedRightTranslate_apply, h4]
  exact congr_fun (twistedRightTranslate_twistedRightTranslate r p f) z

private lemma continuous_twistedTranslateLp_aux (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (Φ : G × PontryaginDual G → (G × PontryaginDual G → E) → G × PontryaginDual G → E)
    (ΦLp : G × PontryaginDual G → Lp E q (phaseMeasure μG) ≃ₗᵢ[ℂ] Lp E q (phaseMeasure μG))
    (hΦ_coe : ∀ p f, (ΦLp p f : G × PontryaginDual G → E) =ᵐ[phaseMeasure μG] Φ p f)
    (hΦ_cont : ∀ g : G × PontryaginDual G → E, Continuous g →
      Continuous (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
        Φ pair.1 g pair.2))
    (hΦ_zero : ∀ p g z, g (z * p⁻¹) = 0 → Φ p g z = 0)
    (hΦ_ae : ∀ (p : G × PontryaginDual G) {g₁ g₂ : G × PontryaginDual G → E},
      g₁ =ᵐ[phaseMeasure μG] g₂ → Φ p g₁ =ᵐ[phaseMeasure μG] Φ p g₂)
    (f : Lp E q (phaseMeasure μG)) :
    Continuous (fun p : G × PontryaginDual G ↦ ΦLp p f) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hdense := MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le hq
    (Lp.memLp f) (ENNReal.ofReal_pos.mpr (div_pos hε (by norm_num : (0 : ℝ) < 3))).ne'
  obtain ⟨g, hg_supp, hfg, hg_cont, hg_mem⟩ := hdense
  set gLp : Lp E q (phaseMeasure μG) := hg_mem.toLp g
  have hfg_norm : ‖f - gLp‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    have heq : eLpNorm (⇑(f - gLp)) q (phaseMeasure μG) =
        eLpNorm (⇑f - g) q (phaseMeasure μG) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f gLp, hg_mem.coeFn_toLp] with z hz1 hz2
      rw [hz1, Pi.sub_apply, hz2]; rfl
    rw [heq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfg
  have hcont_g : ContinuousAt (fun p ↦ ΦLp p gLp) p₀ := by
    obtain ⟨U, hU_comp, hU_mem⟩ := exists_compact_mem_nhds p₀
    set K : Set (G × PontryaginDual G) := tsupport g * U
    have hK_comp : IsCompact K := hg_supp.mul hU_comp
    have hμK_lt : phaseMeasure μG K < ∞ := hK_comp.measure_lt_top
    have hF_cont := hΦ_cont g hg_cont
    have hten : Tendsto (fun p ↦ eLpNorm (Φ p g - Φ p₀ g) q (phaseMeasure μG)) (𝓝 p₀) (𝓝 0) := by
      have hK_unif : ∀ δ > (0 : ℝ), ∀ᶠ p in 𝓝 p₀,
          ∀ z ∈ K, ‖Φ p g z - Φ p₀ g z‖ < δ := by
        intro δ hδ
        have hopen : IsOpen {pair : (G × PontryaginDual G) × (G × PontryaginDual G) |
            ‖Φ pair.1 g pair.2 - Φ p₀ g pair.2‖ < δ} :=
          isOpen_lt (hF_cont.sub (hF_cont.comp (continuous_const.prodMk continuous_snd))).norm
            continuous_const
        have hsub : {p₀} ×ˢ K ⊆ {pair | ‖Φ pair.1 g pair.2 - Φ p₀ g pair.2‖ < δ} := by
          rintro ⟨p, z⟩ ⟨hp, _⟩
          have hp' : p = p₀ := hp
          simpa [hp'] using hδ
        obtain ⟨V, W, hV_open, _, hp₀V, hKW, hVW⟩ :=
          generalized_tube_lemma isCompact_singleton hK_comp hopen hsub
        filter_upwards [hV_open.mem_nhds (hp₀V rfl)] with p hp z hz
        exact @hVW (p, z) ⟨hp, hKW hz⟩
      rw [ENNReal.tendsto_nhds_zero]
      intro δ hδ
      have hδ_pos : 0 < δ := hδ
      by_cases hμ0 : phaseMeasure μG K = 0
      · filter_upwards [hU_mem] with p hpU
        have hzero : Φ p g - Φ p₀ g =ᵐ[phaseMeasure μG] 0 := by
          have hsupp_sub : Function.support (Φ p g - Φ p₀ g) ⊆ K := by
            intro z hz
            by_contra hzK
            apply hz
            have h1 : z * p⁻¹ ∉ tsupport g := fun h ↦ hzK ⟨z * p⁻¹, h, p, hpU, by simp⟩
            have h2 : z * p₀⁻¹ ∉ tsupport g :=
              fun h ↦ hzK ⟨z * p₀⁻¹, h, p₀, mem_of_mem_nhds hU_mem, by simp⟩
            simp [hΦ_zero p g z (image_eq_zero_of_notMem_tsupport h1),
              hΦ_zero p₀ g z (image_eq_zero_of_notMem_tsupport h2)]
          exact Filter.mem_of_superset (compl_mem_ae_iff.mpr hμ0) fun z hz ↦ by
            by_contra hne; exact hz (hsupp_sub hne)
        rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
        exact bot_le
      · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
        set M : ℝ := (phaseMeasure μG K ^ q.toReal⁻¹).toReal
        have hM_pos : 0 < M := ENNReal.toReal_pos
          (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hμ0) hμK_lt.ne).ne'
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμK_lt.ne).ne
        obtain ⟨δ', hδ'_pos, hδ'_le⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal (δ' * M) ≤ δ := by
          cases δ with
          | top => exact ⟨1, one_pos, le_top⟩
          | coe r =>
            have hr : 0 < (r : ℝ) := by exact_mod_cast hδ_pos
            refine ⟨(r : ℝ) / (2 * M), by positivity, ?_⟩
            rw [show (r : ℝ) / (2 * M) * M = (r : ℝ) / 2 by field_simp [hM_pos.ne']]
            rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
            exact_mod_cast (half_le_self hr.le)
        filter_upwards [hU_mem, hK_unif δ' hδ'_pos] with p hpU hp_unif
        have hbound : ∀ z, ‖(Φ p g - Φ p₀ g) z‖ ≤ K.indicator (fun _ ↦ δ') z := by
          intro z
          by_cases hz : z ∈ K
          · rw [Set.indicator_of_mem hz]; exact (hp_unif z hz).le
          · rw [Set.indicator_of_notMem hz]
            have h1 : z * p⁻¹ ∉ tsupport g := fun h ↦ hz ⟨z * p⁻¹, h, p, hpU, by simp⟩
            have h2 : z * p₀⁻¹ ∉ tsupport g :=
              fun h ↦ hz ⟨z * p₀⁻¹, h, p₀, mem_of_mem_nhds hU_mem, by simp⟩
            simp [hΦ_zero p g z (image_eq_zero_of_notMem_tsupport h1),
              hΦ_zero p₀ g z (image_eq_zero_of_notMem_tsupport h2)]
        have hmeas : AEStronglyMeasurable (Φ p g - Φ p₀ g) (phaseMeasure μG) :=
          ((hF_cont.comp (continuous_const.prodMk continuous_id)).sub
            (hF_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
        calc eLpNorm (Φ p g - Φ p₀ g) q (phaseMeasure μG)
            ≤ eLpNorm (K.indicator (fun _ ↦ δ')) q (phaseMeasure μG) :=
              eLpNorm_mono_real hmeas hbound
          _ = ENNReal.ofReal δ' * phaseMeasure μG K ^ q.toReal⁻¹ := by
              rw [eLpNorm_indicator_const hK_comp.isClosed.measurableSet.nullMeasurableSet hq0 hq]
              simp [Real.eNorm_eq_ofReal hδ'_pos.le]
          _ = ENNReal.ofReal (δ' * M) := by
              rw [ENNReal.ofReal_mul hδ'_pos.le,
                ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμK_lt.ne).ne]
          _ ≤ δ := hδ'_le
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro δ hδ
    have hten' : Tendsto (fun p ↦ (eLpNorm (Φ p g - Φ p₀ g) q (phaseMeasure μG)).toReal)
        (𝓝 p₀) (𝓝 0) := by
      have h0 : Tendsto (ENNReal.toReal ∘ fun p ↦ eLpNorm (Φ p g - Φ p₀ g) q (phaseMeasure μG))
          (𝓝 p₀) (𝓝 (0 : ℝ≥0∞).toReal) :=
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hten
      simpa only [Function.comp_def, ENNReal.toReal_zero] using h0
    filter_upwards [Metric.tendsto_nhds.mp hten' δ hδ] with p hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hp
    rw [dist_eq_norm, Lp.norm_def]
    have heq : eLpNorm (⇑(ΦLp p gLp - ΦLp p₀ gLp)) q (phaseMeasure μG) =
        eLpNorm (Φ p g - Φ p₀ g) q (phaseMeasure μG) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ΦLp p gLp) (ΦLp p₀ gLp),
        hΦ_coe p gLp, hΦ_coe p₀ gLp,
        hΦ_ae p hg_mem.coeFn_toLp, hΦ_ae p₀ hg_mem.coeFn_toLp] with z h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, h5]; rfl
    rw [heq]
    exact hp
  filter_upwards [Metric.tendsto_nhds.mp hcont_g (ε / 3) (by positivity)] with p hp
  have h1 : ‖ΦLp p f - ΦLp p gLp‖ ≤ ε / 3 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hfg_norm
  have h2 : ‖ΦLp p gLp - ΦLp p₀ gLp‖ < ε / 3 := by
    simpa [dist_eq_norm] using hp
  have h3 : ‖ΦLp p₀ gLp - ΦLp p₀ f‖ ≤ ε / 3 := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]; exact hfg_norm
  rw [dist_eq_norm]
  have hsplit : ΦLp p f - ΦLp p₀ f =
      (ΦLp p f - ΦLp p gLp) + (ΦLp p gLp - ΦLp p₀ gLp) + (ΦLp p₀ gLp - ΦLp p₀ f) := by abel
  rw [hsplit]
  linarith [norm_add_le (ΦLp p f - ΦLp p gLp) (ΦLp p gLp - ΦLp p₀ gLp),
    norm_add_le ((ΦLp p f - ΦLp p gLp) + (ΦLp p gLp - ΦLp p₀ gLp)) (ΦLp p₀ gLp - ΦLp p₀ f)]

/-- Strong continuity of `p ↦ twistedRightTranslateLp μG q p f` for $1 \le q < \infty$. -/
theorem continuous_twistedRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (f : Lp E q (phaseMeasure μG)) :
    Continuous (fun p : G × PontryaginDual G ↦ twistedRightTranslateLp μG q p f) := by
  refine continuous_twistedTranslateLp_aux μG hq twistedRightTranslate
    (twistedRightTranslateLp μG q) (coeFn_twistedRightTranslateLp μG q) ?_ ?_ ?_ f
  · intro g hg_cont
    have hphase : Continuous (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
        (pair.1.2 (pair.2.1 * pair.1.1⁻¹) : ℂ)) :=
      continuous_char_eval.comp
        ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_fst.comp continuous_snd).mul (continuous_fst.comp continuous_fst).inv))
    exact hphase.smul (hg_cont.comp (continuous_snd.mul continuous_fst.inv))
  · intro p g z hz; simp [twistedRightTranslate_apply, hz]
  · intro p g₁ g₂ h
    filter_upwards [(measurePreserving_mul_right (phaseMeasure μG) p⁻¹).quasiMeasurePreserving.ae h]
      with z hz
    simp [twistedRightTranslate_apply, hz]

/-- Strong continuity of `p ↦ twistedLeftTranslateLp μG q p f` for $1 \le q < \infty$. -/
theorem continuous_twistedLeftTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) (f : Lp E q (phaseMeasure μG)) :
    Continuous (fun p : G × PontryaginDual G ↦ twistedLeftTranslateLp μG q p f) := by
  refine continuous_twistedTranslateLp_aux μG hq twistedLeftTranslate
    (twistedLeftTranslateLp μG q) (coeFn_twistedLeftTranslateLp μG q) ?_ ?_ ?_ f
  · intro g hg_cont
    have hphase : Continuous (fun pair : (G × PontryaginDual G) × (G × PontryaginDual G) ↦
        ((pair.2.2 * pair.1.2⁻¹) pair.1.1 : ℂ)) :=
      continuous_char_eval.comp
        (((continuous_snd.comp continuous_snd).mul (continuous_snd.comp continuous_fst).inv).prodMk
          (continuous_fst.comp continuous_fst))
    exact hphase.smul (hg_cont.comp (continuous_snd.mul continuous_fst.inv))
  · intro p g z hz; simp [twistedLeftTranslate_apply, hz]
  · intro p g₁ g₂ h
    filter_upwards [(measurePreserving_mul_right (phaseMeasure μG) p⁻¹).quasiMeasurePreserving.ae h]
      with z hz
    simp [twistedLeftTranslate_apply, hz]

end LpTwistedTranslations

/-! ### Section 3: Algebra Multiplication Operators, Elementary Tensors, and Definition 2.5 -/

section AlgebraOperators

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- Right multiplication operator $M_a(b) = b a$ on `A` (Equation (2) of the paper). -/
def rightMulOp (a : A) : A →L[ℂ] A :=
  (ContinuousLinearMap.mul ℂ A).flip a

/-- Evaluation of `rightMulOp`. -/
@[simp]
theorem rightMulOp_apply (a b : A) : rightMulOp a b = b * a := by rfl

/-- Left multiplication operator $b \mapsto a b$ on `A`. -/
def leftMulOp (a : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A a

/-- Evaluation of `leftMulOp`. -/
@[simp]
theorem leftMulOp_apply (a b : A) : leftMulOp a b = a * b := by rfl

end AlgebraOperators

section LpAlgebraOperators

variable {G A : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- Pointwise right multiplication $f \mapsto f a$ on $L^q(G \times \widehat{G}; A)$. -/
def rightMulLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) :
    Lp A q (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG) :=
  (rightMulOp a).compLpL q (phaseMeasure μG)

/-- Pointwise left multiplication $\Lambda_a(f) = a f$ on $L^q(G \times \widehat{G}; A)$
(Equation (4) of the paper). -/
def leftMulLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) :
    Lp A q (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG) :=
  (leftMulOp a).compLpL q (phaseMeasure μG)

/-- Almost-everywhere evaluation of `rightMulLp`. -/
theorem coeFn_rightMulLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (f : Lp A q (phaseMeasure μG)) :
    (rightMulLp μG q a f : G × PontryaginDual G → A) =ᵐ[phaseMeasure μG] fun z ↦ f z * a :=
  (rightMulOp a).coeFn_compLp f

/-- Almost-everywhere evaluation of `leftMulLp`. -/
theorem coeFn_leftMulLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (f : Lp A q (phaseMeasure μG)) :
    (leftMulLp μG q a f : G × PontryaginDual G → A) =ᵐ[phaseMeasure μG] fun z ↦ a * f z :=
  (leftMulOp a).coeFn_compLp f

/-- Norm bound for `rightMulLp`. -/
theorem norm_rightMulLp_le (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (f : Lp A q (phaseMeasure μG)) :
    ‖rightMulLp μG q a f‖ ≤ ‖f‖ * ‖a‖ := by
  calc ‖rightMulLp μG q a f‖
      ≤ ‖rightMulOp a‖ * ‖f‖ := ContinuousLinearMap.norm_compLp_le (rightMulOp a) f
    _ ≤ ‖a‖ * ‖f‖ := by
        gcongr
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ ?_
        simpa [mul_comm] using norm_mul_le b a
    _ = ‖f‖ * ‖a‖ := mul_comm _ _

/-- Norm bound for `leftMulLp`. -/
theorem norm_leftMulLp_le (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (f : Lp A q (phaseMeasure μG)) :
    ‖leftMulLp μG q a f‖ ≤ ‖a‖ * ‖f‖ := by
  calc ‖leftMulLp μG q a f‖
      ≤ ‖leftMulOp a‖ * ‖f‖ := ContinuousLinearMap.norm_compLp_le (leftMulOp a) f
    _ ≤ ‖a‖ * ‖f‖ := by
        gcongr
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ ?_
        exact norm_mul_le a b

/-- `rightMulLp` commutes with `twistedRightTranslateLp`. -/
theorem rightMulLp_twistedRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (p : G × PontryaginDual G) (f : Lp A q (phaseMeasure μG)) :
    rightMulLp μG q a (twistedRightTranslateLp μG q p f) =
      twistedRightTranslateLp μG q p (rightMulLp μG q a f) := by
  apply Lp.ext
  have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  filter_upwards [coeFn_rightMulLp μG q a (twistedRightTranslateLp μG q p f),
    coeFn_twistedRightTranslateLp μG q p (rightMulLp μG q a f),
    coeFn_twistedRightTranslateLp μG q p f,
    hmp.quasiMeasurePreserving.ae (coeFn_rightMulLp μG q a f)] with z h1 h2 h3 h4
  rw [h1, h2, h3, twistedRightTranslate_apply, twistedRightTranslate_apply, h4, smul_mul_assoc]

/-- `leftMulLp` commutes with `twistedRightTranslateLp`. -/
theorem leftMulLp_twistedRightTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (p : G × PontryaginDual G) (f : Lp A q (phaseMeasure μG)) :
    leftMulLp μG q a (twistedRightTranslateLp μG q p f) =
      twistedRightTranslateLp μG q p (leftMulLp μG q a f) := by
  apply Lp.ext
  have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  filter_upwards [coeFn_leftMulLp μG q a (twistedRightTranslateLp μG q p f),
    coeFn_twistedRightTranslateLp μG q p (leftMulLp μG q a f),
    coeFn_twistedRightTranslateLp μG q p f,
    hmp.quasiMeasurePreserving.ae (coeFn_leftMulLp μG q a f)] with z h1 h2 h3 h4
  rw [h1, h2, h3, twistedRightTranslate_apply, twistedRightTranslate_apply, h4, mul_smul_comm]

/-- `rightMulLp` commutes with `twistedLeftTranslateLp`. -/
theorem rightMulLp_twistedLeftTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (p : G × PontryaginDual G) (f : Lp A q (phaseMeasure μG)) :
    rightMulLp μG q a (twistedLeftTranslateLp μG q p f) =
      twistedLeftTranslateLp μG q p (rightMulLp μG q a f) := by
  apply Lp.ext
  have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  filter_upwards [coeFn_rightMulLp μG q a (twistedLeftTranslateLp μG q p f),
    coeFn_twistedLeftTranslateLp μG q p (rightMulLp μG q a f),
    coeFn_twistedLeftTranslateLp μG q p f,
    hmp.quasiMeasurePreserving.ae (coeFn_rightMulLp μG q a f)] with z h1 h2 h3 h4
  rw [h1, h2, h3, twistedLeftTranslate_apply, twistedLeftTranslate_apply, h4, smul_mul_assoc]

/-- `leftMulLp` commutes with `twistedLeftTranslateLp`. -/
theorem leftMulLp_twistedLeftTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (p : G × PontryaginDual G) (f : Lp A q (phaseMeasure μG)) :
    leftMulLp μG q a (twistedLeftTranslateLp μG q p f) =
      twistedLeftTranslateLp μG q p (leftMulLp μG q a f) := by
  apply Lp.ext
  have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  filter_upwards [coeFn_leftMulLp μG q a (twistedLeftTranslateLp μG q p f),
    coeFn_twistedLeftTranslateLp μG q p (leftMulLp μG q a f),
    coeFn_twistedLeftTranslateLp μG q p f,
    hmp.quasiMeasurePreserving.ae (coeFn_leftMulLp μG q a f)] with z h1 h2 h3 h4
  rw [h1, h2, h3, twistedLeftTranslate_apply, twistedLeftTranslate_apply, h4, mul_smul_comm]

/-- `rightMulLp` and `leftMulLp` commute by associativity of `A`. -/
theorem rightMulLp_leftMulLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a b : A) (f : Lp A q (phaseMeasure μG)) :
    rightMulLp μG q b (leftMulLp μG q a f) = leftMulLp μG q a (rightMulLp μG q b f) := by
  apply Lp.ext
  filter_upwards [coeFn_rightMulLp μG q b (leftMulLp μG q a f),
    coeFn_leftMulLp μG q a (rightMulLp μG q b f),
    coeFn_leftMulLp μG q a f, coeFn_rightMulLp μG q b f] with z h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_assoc]

/-- `leftMulLp` composes with multiplication in `A`. -/
theorem leftMulLp_mul (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a b : A) (f : Lp A q (phaseMeasure μG)) :
    leftMulLp μG q (a * b) f = leftMulLp μG q a (leftMulLp μG q b f) := by
  apply Lp.ext
  filter_upwards [coeFn_leftMulLp μG q (a * b) f,
    coeFn_leftMulLp μG q a (leftMulLp μG q b f),
    coeFn_leftMulLp μG q b f] with z h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

/-- The projective tensor product operator $M_a \widehat{\otimes} T^t_{(x, \chi)}$ acting on
$L^q(G \times \widehat{G}; A)$ by $f \mapsto (T^t_{(x, \chi)} f) a$. -/
def rightMulTwistedTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (p : G × PontryaginDual G) :
    Lp A q (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG) :=
  (rightMulLp μG q a).comp
    (twistedRightTranslateLp μG q p).toLinearIsometry.toContinuousLinearMap

/-- Evaluation of `rightMulTwistedTranslateLp`. -/
@[simp]
theorem rightMulTwistedTranslateLp_apply (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (p : G × PontryaginDual G) (f : Lp A q (phaseMeasure μG)) :
    rightMulTwistedTranslateLp μG q a p f =
      rightMulLp μG q a (twistedRightTranslateLp μG q p f) := by rfl

/-- The operator $\Lambda_a T^t_{(x, \chi)}$ acting on $L^q(G \times \widehat{G}; A)$ by
$f \mapsto a (T^t_{(x, \chi)} f)$. -/
def leftMulTwistedTranslateLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (p : G × PontryaginDual G) :
    Lp A q (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG) :=
  (leftMulLp μG q a).comp
    (twistedRightTranslateLp μG q p).toLinearIsometry.toContinuousLinearMap

/-- Evaluation of `leftMulTwistedTranslateLp`. -/
@[simp]
theorem leftMulTwistedTranslateLp_apply (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a : A) (p : G × PontryaginDual G) (f : Lp A q (phaseMeasure μG)) :
    leftMulTwistedTranslateLp μG q a p f =
      leftMulLp μG q a (twistedRightTranslateLp μG q p f) := by rfl

/-- Elementary tensor $\varphi \otimes a \in L^q(G \times \widehat{G}; E)$ for
$\varphi \in L^q(G \times \widehat{G})$ and $a \in E$. -/
def elemTensorLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (φ : Lp ℂ q (phaseMeasure μG)) (a : E) : Lp E q (phaseMeasure μG) :=
  (ContinuousLinearMap.toSpanSingleton ℂ a).compLpL q (phaseMeasure μG) φ

/-- Almost-everywhere evaluation of `elemTensorLp`. -/
theorem coeFn_elemTensorLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (φ : Lp ℂ q (phaseMeasure μG)) (a : E) :
    (elemTensorLp μG q φ a : G × PontryaginDual G → E) =ᵐ[phaseMeasure μG] fun z ↦ φ z • a :=
  (ContinuousLinearMap.toSpanSingleton ℂ a).coeFn_compLp φ

/-- Norm of an elementary tensor: `‖φ ⊗ a‖_q = ‖φ‖_q * ‖a‖`. -/
theorem norm_elemTensorLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μG : Measure G) [μG.IsHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (φ : Lp ℂ q (phaseMeasure μG)) (a : E) :
    ‖elemTensorLp μG q φ a‖ = ‖φ‖ * ‖a‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have heq : eLpNorm (⇑(elemTensorLp μG q φ a)) q (phaseMeasure μG) =
      ENNReal.ofReal ‖a‖ * eLpNorm (⇑φ) q (phaseMeasure μG) := by
    rw [eLpNorm_congr_ae (coeFn_elemTensorLp μG q φ a)]
    have hm1 : AEStronglyMeasurable (fun z ↦ φ z • a) (phaseMeasure μG) :=
      (Lp.aestronglyMeasurable φ).smul_const a
    have hm2 : AEStronglyMeasurable ((‖a‖ : ℝ) • ⇑φ) (phaseMeasure μG) :=
      (Lp.aestronglyMeasurable φ).const_smul (‖a‖ : ℝ)
    rw [eLpNorm_congr_norm_ae hm1 hm2 (.of_forall fun z ↦ by
      rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg a), mul_comm])]
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (norm_nonneg a)]
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg a), mul_comm]

/-- Action of `rightMulTwistedTranslateLp` on elementary tensors:
$(M_a \widehat{\otimes} T^t_p)(\varphi \otimes b) = (T^t_p \varphi) \otimes (M_a b)$. -/
theorem rightMulTwistedTranslateLp_elemTensorLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a b : A) (p : G × PontryaginDual G)
    (φ : Lp ℂ q (phaseMeasure μG)) :
    rightMulTwistedTranslateLp μG q a p (elemTensorLp μG q φ b) =
      elemTensorLp μG q (twistedRightTranslateLp μG q p φ) (rightMulOp a b) := by
  apply Lp.ext
  have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  filter_upwards [coeFn_rightMulLp μG q a (twistedRightTranslateLp μG q p (elemTensorLp μG q φ b)),
    coeFn_twistedRightTranslateLp μG q p (elemTensorLp μG q φ b),
    hmp.quasiMeasurePreserving.ae (coeFn_elemTensorLp μG q φ b),
    coeFn_elemTensorLp μG q (twistedRightTranslateLp μG q p φ) (rightMulOp a b),
    coeFn_twistedRightTranslateLp μG q p φ] with z h1 h2 h3 h4 h5
  rw [rightMulTwistedTranslateLp_apply, h1, h2, twistedRightTranslate_apply, h3, h4, h5,
    twistedRightTranslate_apply, rightMulOp_apply, smul_eq_mul, smul_smul, smul_mul_assoc]

/-- Action of `leftMulTwistedTranslateLp` on elementary tensors:
$(\Lambda_a T^t_p)(\varphi \otimes b) = (T^t_p \varphi) \otimes (a b)$. -/
theorem leftMulTwistedTranslateLp_elemTensorLp (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (a b : A) (p : G × PontryaginDual G)
    (φ : Lp ℂ q (phaseMeasure μG)) :
    leftMulTwistedTranslateLp μG q a p (elemTensorLp μG q φ b) =
      elemTensorLp μG q (twistedRightTranslateLp μG q p φ) (a * b) := by
  apply Lp.ext
  have hmp := measurePreserving_mul_right (phaseMeasure μG) p⁻¹
  filter_upwards [coeFn_leftMulLp μG q a (twistedRightTranslateLp μG q p (elemTensorLp μG q φ b)),
    coeFn_twistedRightTranslateLp μG q p (elemTensorLp μG q φ b),
    hmp.quasiMeasurePreserving.ae (coeFn_elemTensorLp μG q φ b),
    coeFn_elemTensorLp μG q (twistedRightTranslateLp μG q p φ) (a * b),
    coeFn_twistedRightTranslateLp μG q p φ] with z h1 h2 h3 h4 h5
  rw [leftMulTwistedTranslateLp_apply, h1, h2, twistedRightTranslate_apply, h3, h4, h5,
    twistedRightTranslate_apply, smul_eq_mul, smul_smul, mul_smul_comm]

/-- Continuous linear maps on $L^q(G \times \widehat{G}; E)$ ($1 \le q < \infty$) agree everywhere
if they agree on all elementary tensors $\varphi \otimes a$. -/
theorem continuousLinearMap_ext_elemTensorLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (μG : Measure G) [μG.IsHaarMeasure]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {S T : Lp E q (phaseMeasure μG) →L[ℂ] F}
    (h : ∀ (φ : Lp ℂ q (phaseMeasure μG)) (a : E),
      S (elemTensorLp μG q φ a) = T (elemTensorLp μG q φ a)) :
    S = T := by
  apply ContinuousLinearMap.ext
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have h_ind : ∀ (s : Set (G × PontryaginDual G)) (hs : MeasurableSet s)
      (hμs : phaseMeasure μG s ≠ ∞) (a : E),
      S (indicatorConstLp q hs hμs a) = T (indicatorConstLp q hs hμs a) := by
    intro s hs hμs a
    have heq : indicatorConstLp q hs hμs a =
        elemTensorLp μG q (indicatorConstLp q hs hμs (1 : ℂ)) a := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := q) (μ := phaseMeasure μG) (hs := hs)
          (hμs := hμs) (c := a),
        coeFn_elemTensorLp μG q (indicatorConstLp q hs hμs (1 : ℂ)) a,
        indicatorConstLp_coeFn (p := q) (μ := phaseMeasure μG) (hs := hs)
          (hμs := hμs) (c := (1 : ℂ))] with z h1 h2 h3
      rw [h1, h2, h3]
      by_cases hz : z ∈ s <;> simp [hz]
    rw [heq]
    exact h _ a
  have hdense := Lp.simpleFunc.denseRange hq (E := E) (μ := phaseMeasure μG)
  have hclosed : IsClosed {f : Lp E q (phaseMeasure μG) | S f = T f} :=
    isClosed_eq S.continuous T.continuous
  intro f
  have hsub : Set.range ((↑) : Lp.simpleFunc E q (phaseMeasure μG) → Lp E q (phaseMeasure μG)) ⊆
      {f | S f = T f} := by
    rintro _ ⟨sf, rfl⟩
    exact Lp.simpleFunc.induction
      (P := fun x : Lp.simpleFunc E q (phaseMeasure μG) ↦
        S (x : Lp E q (phaseMeasure μG)) = T (x : Lp E q (phaseMeasure μG)))
      hq0 hq
      (fun c {s} hs hμs ↦ h_ind s hs hμs.ne c)
      (fun {f₁ f₂} hf₁ hf₂ _ h1 h2 ↦ by
        rw [AddSubgroup.coe_add, map_add, map_add, h1, h2])
      sf
  exact closure_minimal hsub hclosed (hdense f)

/-- **Definition 2.5**: A continuous linear operator
$T : L^1(G \times \widehat{G}; A) \to L^q(G \times \widehat{G}; A)$ ($1 \le q < \infty$) is a
*Weyl multiplier* if it commutes with all right twisted translations $T^t_{(x, \chi)}$ and is
right $A$-linear ($T(f a) = T(f) a$). -/
def IsWeylMultiplier (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG)) : Prop :=
  (∀ (p : G × PontryaginDual G) (f : Lp A 1 (phaseMeasure μG)),
    T (twistedRightTranslateLp μG 1 p f) = twistedRightTranslateLp μG q p (T f)) ∧
  (∀ (a : A) (f : Lp A 1 (phaseMeasure μG)),
    T (rightMulLp μG 1 a f) = rightMulLp μG q a (T f))

/-- Definitional unfolding of `IsWeylMultiplier`. -/
lemma isWeylMultiplier_def (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG)) :
    IsWeylMultiplier μG q T =
      ((∀ (p : G × PontryaginDual G) (f : Lp A 1 (phaseMeasure μG)),
        T (twistedRightTranslateLp μG 1 p f) = twistedRightTranslateLp μG q p (T f)) ∧
      (∀ (a : A) (f : Lp A 1 (phaseMeasure μG)),
        T (rightMulLp μG 1 a f) = rightMulLp μG q a (T f))) := by rfl

/-- Characterization of `IsWeylMultiplier`. -/
@[simp]
theorem isWeylMultiplier_iff (μG : Measure G) [μG.IsHaarMeasure]
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (T : Lp A 1 (phaseMeasure μG) →L[ℂ] Lp A q (phaseMeasure μG)) :
    IsWeylMultiplier μG q T ↔
      (∀ (p : G × PontryaginDual G) (f : Lp A 1 (phaseMeasure μG)),
        T (twistedRightTranslateLp μG 1 p f) = twistedRightTranslateLp μG q p (T f)) ∧
      (∀ (a : A) (f : Lp A 1 (phaseMeasure μG)),
        T (rightMulLp μG 1 a f) = rightMulLp μG q a (T f)) := by rfl

end LpAlgebraOperators

end Papers.arxiv_2410_09462
