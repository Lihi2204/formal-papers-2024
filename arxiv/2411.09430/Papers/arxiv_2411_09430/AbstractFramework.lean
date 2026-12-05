module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.KadecKlee
public import Papers.arxiv_2411_09430.DirectSums
public import Papers.arxiv_2411_09430.KotheDual

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Abstract Kadets--Klee Properties and Direct-Sum Framework

Section 3 (`main.tex` lines 946--1575) and Section 1.d Theorems A, B, C (`main.tex` lines 353--400)
of `arXiv:2411.09430`: linear coarser topologies (`IsLinearCoarserTopology`), abstract Kadets--Klee
`H(𝔗)` (`HasAbstractKadecKlee`), sequential lower semicontinuity (`IsSeqLowerSemicontinuous`),
`OC(𝔗)` (`IsOrderContinuousWRT`), pre-Lebesgue topologies (`IsPreLebesgueTopology`), abstract Schur
(`HasAbstractSchur`), `⊕`-compatibility (`IsDirectSumCompatibleAt`, `IsDirectSumCompatible`), and
Theorems 3.b.2 / A, 3.b.3 / B, and 3.b.6 / C. Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2411_09430
open Filter Metric Set TopologicalSpace Topology

private lemma extract_subseq_nat {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  choose step hge hp using h; let φ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step (prev + 1)
  exact ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hge (φ k + 1),
    fun k ↦ by cases k with | zero => exact hp 0 | succ k => exact hp (φ k + 1)⟩
private lemma norm_inv_norm_smul {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} (hv : 0 < ‖v‖) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']

/-! ### 1. Linear Coarser Topologies, Canonical Topologies, and `H(𝔗)` (§3.a) -/

/-- Linear Hausdorff topology coarser than norm (`UniformSpace.toTopologicalSpace ≤ τ`). -/
def IsLinearCoarserTopology (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (τ : TopologicalSpace X) : Prop :=
  @IsTopologicalAddGroup X τ _ ∧ @ContinuousSMul ℝ X _ _ τ ∧ @T2Space X τ ∧
    (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ
@[simp] theorem isLinearCoarserTopology_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {τ : TopologicalSpace X} : IsLinearCoarserTopology X τ ↔
      @IsTopologicalAddGroup X τ _ ∧ @ContinuousSMul ℝ X _ _ τ ∧ @T2Space X τ ∧
        (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ := by rfl
theorem IsLinearCoarserTopology.tendsto_const {X : Type*} {τ : TopologicalSpace X} (x : X) :
    Tendsto (fun _ : ℕ ↦ x) atTop (@nhds X τ x) := by let _ := τ; exact tendsto_const_nhds

section LinearTopologyHelpers
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {τ : TopologicalSpace X}
theorem IsLinearCoarserTopology.tendsto_of_norm (hτ : IsLinearCoarserTopology X τ) {u : ℕ → X}
    {x : X} (hu : Tendsto u atTop (@nhds X UniformSpace.toTopologicalSpace x)) :
    Tendsto u atTop (@nhds X τ x) := hu.mono_right (nhds_mono hτ.2.2.2)
theorem IsLinearCoarserTopology.tendsto_add (hτ : IsLinearCoarserTopology X τ) {u v : ℕ → X}
    {x y : X} (hu : Tendsto u atTop (@nhds X τ x)) (hv : Tendsto v atTop (@nhds X τ y)) :
    Tendsto (fun n ↦ u n + v n) atTop (@nhds X τ (x + y)) := by
  let _ : TopologicalSpace X := τ; have _ : IsTopologicalAddGroup X := hτ.1; exact hu.add hv
theorem IsLinearCoarserTopology.tendsto_sub (hτ : IsLinearCoarserTopology X τ) {u v : ℕ → X}
    {x y : X} (hu : Tendsto u atTop (@nhds X τ x)) (hv : Tendsto v atTop (@nhds X τ y)) :
    Tendsto (fun n ↦ u n - v n) atTop (@nhds X τ (x - y)) := by
  let _ : TopologicalSpace X := τ; have _ : IsTopologicalAddGroup X := hτ.1; exact hu.sub hv
theorem IsLinearCoarserTopology.tendsto_smul (hτ : IsLinearCoarserTopology X τ) {c : ℕ → ℝ}
    {u : ℕ → X} {a : ℝ} {x : X} (hc : Tendsto c atTop (𝓝 a)) (hu : Tendsto u atTop (@nhds X τ x)) :
    Tendsto (fun n ↦ c n • u n) atTop (@nhds X τ (a • x)) := by
  let _ : TopologicalSpace X := τ; have _ : ContinuousSMul ℝ X := hτ.2.1; exact hc.smul hu
theorem IsLinearCoarserTopology.tendsto_const_smul (hτ : IsLinearCoarserTopology X τ) (a : ℝ)
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (@nhds X τ x)) :
    Tendsto (fun n ↦ a • u n) atTop (@nhds X τ (a • x)) := hτ.tendsto_smul tendsto_const_nhds hu
end LinearTopologyHelpers

/-- The weak topology `σ(X, X^*)` on a real seminormed space `X`, induced from `WeakSpace ℝ X`. -/
@[instance_reducible] noncomputable def weakTop (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] : TopologicalSpace X := induced (toWeakSpace ℝ X) inferInstance
@[simp, grind =] theorem tendsto_weakTop_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {u : ℕ → X} {x : X} : Tendsto u atTop (@nhds X (weakTop X) x) ↔
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) := by
  rw [weakTop, nhds_induced, tendsto_comap_iff]; rfl
theorem tendsto_weakTop_iff_forall_dual {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X} {x : X} : Tendsto u atTop (@nhds X (weakTop X) x) ↔
      ∀ φ : StrongDual ℝ X, Tendsto (fun n ↦ φ (u n)) atTop (𝓝 (φ x)) :=
  tendsto_weakTop_iff.trans TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto
private lemma weakTop_le_induced_dual {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : StrongDual ℝ X) : weakTop X ≤ TopologicalSpace.induced φ inferInstance := by
  have heval : Continuous (fun w : WeakSpace ℝ X ↦ φ ((toWeakSpace ℝ X).symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ X).flip φ
  simpa [weakTop, induced_compose, Function.comp_def] using
    induced_mono (g := toWeakSpace ℝ X) (continuous_iff_le_induced.mp heval)
/-- On any real normed space `X`, `weakTop X` is a linear Hausdorff topology coarser than norm. -/
theorem isLinearCoarserTopology_weakTop (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsLinearCoarserTopology X (weakTop X) := by
  let f := toWeakSpace ℝ X
  have hcont : ∀ φ : StrongDual ℝ X, @Continuous X ℝ (weakTop X) _ φ := fun φ ↦
    continuous_iff_le_induced.mpr (weakTop_le_induced_dual φ)
  refine ⟨isTopologicalAddGroup_induced f, continuousSMul_induced f, ?_,
    continuous_iff_le_induced.mp (toWeakSpaceCLM ℝ X).continuous⟩
  let _ : TopologicalSpace X := weakTop X; refine t2Space_iff_nhds.mpr fun x y hxy ↦ ?_
  obtain ⟨φ, _, hφ_sub⟩ := exists_dual_vector ℝ (x - y) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation (x := φ x) (y := φ y) fun hEq ↦
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).ne (by simpa [map_sub, hEq] using hφ_sub)
  exact ⟨φ ⁻¹' U, ((hcont φ).isOpen_preimage U hU).mem_nhds hxU,
    φ ⁻¹' V, ((hcont φ).isOpen_preimage V hV).mem_nhds hyV, hdisj.preimage φ⟩
/-- The topology of coordinatewise (pointwise) convergence on a sequence space `E` over `Γ`. -/
@[instance_reducible] def pointwiseTop (Γ E : Type*) [CoeFun E (fun _ ↦ Γ → ℝ)] :
    TopologicalSpace E := TopologicalSpace.induced (fun x : E ↦ (x : Γ → ℝ)) inferInstance
@[simp, grind =] theorem tendsto_pointwiseTop_iff {Γ E : Type*} [CoeFun E (fun _ ↦ Γ → ℝ)]
    {u : ℕ → E} {x : E} : Tendsto u atTop (@nhds E (pointwiseTop Γ E) x) ↔
      ∀ γ : Γ, Tendsto (fun n ↦ u n γ) atTop (𝓝 (x γ)) := by
  rw [pointwiseTop, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]; rfl
/-- **Definition 3.a.2** (*Abstract Kadets--Klee property* `H(𝔗)`, `main.tex` lines 974--979). -/
def HasAbstractKadecKlee (X : Type*) [SeminormedAddCommGroup X] (τ : TopologicalSpace X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, (∀ n, ‖u n‖ = 1) → ‖x‖ = 1 →
    Tendsto u atTop (@nhds X τ x) → Tendsto u atTop (@nhds X UniformSpace.toTopologicalSpace x)
@[simp] theorem hasAbstractKadecKlee_iff {X : Type*} [SeminormedAddCommGroup X]
    {τ : TopologicalSpace X} : HasAbstractKadecKlee X τ ↔ ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
      (∀ n, ‖u n‖ = 1) → ‖x‖ = 1 → Tendsto u atTop (@nhds X τ x) →
        Tendsto u atTop (@nhds X UniformSpace.toTopologicalSpace x) := by rfl
/-- Monotonicity of `H(𝔗)` (`main.tex` Remark 3.a.4): `τ₁ ≤ τ₂` implies `H(τ₂) → H(τ₁)`. -/
theorem HasAbstractKadecKlee.mono {X : Type*} [SeminormedAddCommGroup X]
    {τ₁ τ₂ : TopologicalSpace X} (hle : τ₁ ≤ τ₂) (h : HasAbstractKadecKlee X τ₂) :
    HasAbstractKadecKlee X τ₁ := fun _ _ hu hx h1 ↦ h hu hx (h1.mono_right (nhds_mono hle))
/-- Sphere-convergence agreement characterization of `HasAbstractKadecKlee`. -/
theorem hasAbstractKadecKlee_iff_sphere_tendsto {X : Type*} [SeminormedAddCommGroup X]
    {τ : TopologicalSpace X} (hle : (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ) :
    HasAbstractKadecKlee X τ ↔ ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, (∀ n, ‖u n‖ = 1) → ‖x‖ = 1 →
      (Tendsto u atTop (@nhds X UniformSpace.toTopologicalSpace x) ↔
        Tendsto u atTop (@nhds X τ x)) :=
  ⟨fun h _ _ hu hx ↦ ⟨(·.mono_right (nhds_mono hle)), h hu hx⟩, fun h _ _ hu hx ↦ (h hu hx).mpr⟩
/-- **Definition 3.a.4** (*Sequential lower semicontinuity*, `main.tex` lines 1030--1036). -/
def IsSeqLowerSemicontinuous {X : Type*} (τ : TopologicalSpace X) (f : X → ℝ) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Tendsto u atTop (@nhds X τ x) →
    (f x : EReal) ≤ Filter.liminf (fun n ↦ (f (u n) : EReal)) atTop
@[simp] theorem isSeqLowerSemicontinuous_iff {X : Type*} {τ : TopologicalSpace X} {f : X → ℝ} :
    IsSeqLowerSemicontinuous τ f ↔ ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Tendsto u atTop (@nhds X τ x) →
      (f x : EReal) ≤ Filter.liminf (fun n ↦ (f (u n) : EReal)) atTop := by rfl
/-- Threshold characterization of `IsSeqLowerSemicontinuous`. -/
theorem isSeqLowerSemicontinuous_iff_eventually_lt {X : Type*} {τ : TopologicalSpace X}
    {f : X → ℝ} : IsSeqLowerSemicontinuous τ f ↔ ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
      Tendsto u atTop (@nhds X τ x) → ∀ c : ℝ, c < f x → ∀ᶠ n in atTop, c < f (u n) := by
  refine ⟨fun hlsc u x hu c hc ↦ ?_, fun hev u x hu ↦ le_of_forall_lt fun (b : EReal) hb ↦ ?_⟩
  · exact (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hc).trans_le (hlsc hu))).mono
      fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
  · have hlow : ∀ d < f x, (d : EReal) ≤ Filter.liminf (fun n ↦ (f (u n) : EReal)) atTop :=
      fun d hd ↦ le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩
        ((hev hu d hd).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
    induction b with
    | bot => exact (EReal.bot_lt_coe (f x - 1)).trans_le (hlow _ (sub_one_lt _))
    | coe c => obtain ⟨d, hcd, hdf⟩ := exists_between (EReal.coe_lt_coe_iff.mp hb)
               exact (EReal.coe_lt_coe_iff.mpr hcd).trans_le (hlow d hdf)
    | top => exact (not_top_lt hb).elim
theorem IsSeqLowerSemicontinuous.le_of_tendsto {X : Type*} {τ : TopologicalSpace X} {f : X → ℝ}
    (hf : IsSeqLowerSemicontinuous τ f) {u : ℕ → X} {x : X} {L : ℝ}
    (hu : Tendsto u atTop (@nhds X τ x)) (hL : Tendsto (fun n ↦ f (u n)) atTop (𝓝 L)) :
    f x ≤ L := by
  by_contra! hlt; obtain ⟨c, hLc, hcf⟩ := exists_between hlt; exact hLc.not_ge (ge_of_tendsto hL
    ((isSeqLowerSemicontinuous_iff_eventually_lt.mp hf hu c hcf).mono fun _ ↦ le_of_lt))
/-- Guarded real-`liminf` inequality for `IsSeqLowerSemicontinuous` when `f ∘ u` is cobounded. -/
theorem IsSeqLowerSemicontinuous.le_liminf_real {X : Type*} {τ : TopologicalSpace X} {f : X → ℝ}
    (hf : IsSeqLowerSemicontinuous τ f) {u : ℕ → X} {x : X} (hu : Tendsto u atTop (@nhds X τ x))
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ f (u n))) :
    f x ≤ Filter.liminf (fun n ↦ f (u n)) atTop := by
  by_contra! hlt; obtain ⟨c, hLc, hcf⟩ := exists_between hlt; exact hLc.not_ge (le_liminf_of_le
    hcobdd ((isSeqLowerSemicontinuous_iff_eventually_lt.mp hf hu c hcf).mono fun _ ↦ le_of_lt))
/-- **Definition 3.a.10** (*Abstract Schur property*, `main.tex` lines 1169--1173). -/
def HasAbstractSchur (X : Type*) [SeminormedAddCommGroup X] (τ : TopologicalSpace X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Tendsto u atTop (@nhds X τ x) →
    Tendsto u atTop (@nhds X UniformSpace.toTopologicalSpace x)
@[simp] theorem hasAbstractSchur_iff {X : Type*} [SeminormedAddCommGroup X]
    {τ : TopologicalSpace X} : HasAbstractSchur X τ ↔ ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
      Tendsto u atTop (@nhds X τ x) →
        Tendsto u atTop (@nhds X UniformSpace.toTopologicalSpace x) := by rfl
/-- **Lemma 3.a.11** (`main.tex` lines 1181--1185): `HasAbstractSchur` implies `H(𝔗)`. -/
theorem hasAbstractKadecKlee_of_hasAbstractSchur {X : Type*} [SeminormedAddCommGroup X]
    {τ : TopologicalSpace X} (h : HasAbstractSchur X τ) : HasAbstractKadecKlee X τ :=
  fun _ _ _ _ hu ↦ h hu
/-- Classical Schur theorem for `ℓ¹(Γ)` wrt `weakTop` (`main.tex` line 1175). -/
theorem hasAbstractSchur_weakTop_lp_one (Γ : Type*) :
    HasAbstractSchur (lp (fun _ : Γ ↦ ℝ) 1) (weakTop (lp (fun _ : Γ ↦ ℝ) 1)) :=
  fun _ _ hu ↦ lp.tendsto_of_tendsto_toWeakSpace_one (tendsto_weakTop_iff.mp hu)

section NormedSpaceProperties
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- **Remark 3.a.3** (*Equivalent definition of* `H(𝔗)`, `main.tex` lines 985--991). -/
theorem hasAbstractKadecKlee_iff_tendsto_norm {τ : TopologicalSpace X}
    (hτ : IsLinearCoarserTopology X τ) : HasAbstractKadecKlee X τ ↔ ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄,
      Tendsto u atTop (@nhds X τ x) → Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖x‖) →
        Tendsto u atTop (@nhds X UniformSpace.toTopologicalSpace x) := by
  refine ⟨fun hKK u x hu_τ hu_norm ↦ ?_, fun h u x hu1 hx1 hu_τ ↦
    h hu_τ (by simp_rw [hu1, hx1]; exact tendsto_const_nhds)⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero] at hu_norm; exact tendsto_zero_iff_norm_tendsto_zero.mpr hu_norm
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu_norm.eventually (Ioi_mem_nhds hx_pos))
    have hv_norm := hKK (fun k ↦ norm_inv_norm_smul (hN (k + N) (Nat.le_add_left N k)))
      (norm_inv_norm_smul hx_pos) <| hτ.tendsto_smul
        ((hu_norm.comp (tendsto_add_atTop_nat N)).inv₀ hx_pos.ne')
        (hu_τ.comp (tendsto_add_atTop_nat N))
    let _ : TopologicalSpace X := UniformSpace.toTopologicalSpace
    have hmul := (hu_norm.comp (tendsto_add_atTop_nat N)).smul hv_norm
    exact (tendsto_add_atTop_iff_nat N).mp <| (smul_inv_smul₀ hx_pos.ne' x ▸ hmul).congr fun k ↦
      smul_inv_smul₀ (hN (k + N) (Nat.le_add_left N k)).ne' (u (k + N))
/-- `H(weak)` coincides with `NormedSpace.HasKadecKlee ℝ X` (`main.tex` line 981). -/
theorem hasAbstractKadecKlee_weakTop_iff :
    HasAbstractKadecKlee X (weakTop X) ↔ NormedSpace.HasKadecKlee ℝ X := by
  rw [hasAbstractKadecKlee_iff_tendsto_norm (isLinearCoarserTopology_weakTop X),
    NormedSpace.hasKadecKlee_iff]; simp only [tendsto_weakTop_iff]
variable (X) in
/-- On every real normed space `X`, the norm is sequentially lower semicontinuous wrt `weakTop`. -/
theorem isSeqLowerSemicontinuous_norm_weakTop :
    IsSeqLowerSemicontinuous (weakTop X) (norm : X → ℝ) := by
  rw [isSeqLowerSemicontinuous_iff_eventually_lt]; intro u x hu c hc
  rcases lt_or_ge c 0 with hc_neg | hc_nn
  · exact Eventually.of_forall fun n ↦ hc_neg.trans_le (norm_nonneg (u n))
  · obtain ⟨φ, hφ_norm, hφx⟩ := exists_dual_vector ℝ x (hc_nn.trans_lt hc).ne'
    have hlim := tendsto_weakTop_iff_forall_dual.mp hu φ; rw [hφx] at hlim
    exact (hlim.eventually (Ioi_mem_nhds hc)).mono fun n hn ↦ hn.trans_le <|
      (le_abs_self (φ (u n))).trans ((φ.le_opNorm (u n)).trans_eq (by rw [hφ_norm, one_mul]))
/-- **Lemma 3.a.5** (`main.tex` lines 1042--1047, Dodd--Dodds--Sukochev--Swartz, Prop. 2.2). -/
theorem isSeqLowerSemicontinuous_norm_of_hasAbstractKadecKlee {τ : TopologicalSpace X}
    (hτ : IsLinearCoarserTopology X τ) (hKK : HasAbstractKadecKlee X τ) :
    IsSeqLowerSemicontinuous τ (norm : X → ℝ) := by
  rw [isSeqLowerSemicontinuous_iff_eventually_lt]; intro u x hu c hc
  rcases lt_or_ge c 0 with hc_neg | hc_nn
  · exact Eventually.of_forall fun n ↦ hc_neg.trans_le (norm_nonneg (u n))
  · have hx_pos : 0 < ‖x‖ := hc_nn.trans_lt hc; by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨φ, hφ_mono, hφ_le⟩ := extract_subseq_nat fun N ↦ by
      obtain ⟨n, hn, hle⟩ := Filter.frequently_atTop.mp hnot N; exact ⟨n, hn, not_lt.mp hle⟩
    let w : X := ‖x‖⁻¹ • x; have hw1 : ‖w‖ = 1 := norm_inv_norm_smul hx_pos
    let v : ℕ → X := fun k ↦ ‖x‖⁻¹ • u (φ k); let r : ℝ := c / ‖x‖
    have hr_lt : r < 1 := (div_lt_one hx_pos).mpr hc; have hv_le : ∀ k, ‖v k‖ ≤ r := fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hφ_le k) hx_pos.le
    have hv_diff : ∀ k, 1 - r ≤ ‖v k - w‖ := fun k ↦ by
      have h1 := norm_sub_norm_le w (v k); rw [hw1, norm_sub_rev] at h1; linarith [hv_le k]
    let M : ℝ := 4 / (1 - r); have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have h1M : 1 ≤ M := by rw [le_div_iff₀ h1r_pos]; linarith [hv_le 0, norm_nonneg (v 0)]
    have ht_ex : ∀ k, ∃ t ∈ Set.Icc (1 : ℝ) M, ‖w + t • (v k - w)‖ = 1 := fun k ↦ by
      let _ : TopologicalSpace X := UniformSpace.toTopologicalSpace
      have hg_cont : Continuous (fun t : ℝ ↦ ‖w + t • (v k - w)‖) :=
        (continuous_const.add (continuous_id.smul continuous_const)).norm
      have hg1 : ‖w + (1 : ℝ) • (v k - w)‖ ≤ 1 := by
        rw [one_smul, add_sub_cancel]; exact (hv_le k).trans hr_lt.le
      have hgM : 1 ≤ ‖w + M • (v k - w)‖ := by
        have htri := norm_sub_norm_le (M • (v k - w)) (-w)
        rw [sub_neg_eq_add, add_comm (M • (v k - w)) w, norm_neg, hw1, norm_smul,
          Real.norm_of_nonneg (zero_le_one.trans h1M)] at htri
        have hmul := (div_mul_cancel₀ (4 : ℝ) h1r_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (hv_diff k) (zero_le_one.trans h1M))
        linarith
      exact intermediate_value_Icc h1M hg_cont.continuousOn ⟨hg1, hgM⟩
    choose t ht_mem ht_norm using ht_ex
    obtain ⟨t₀, _, ψ, hψ_mono, ht_conv⟩ := isCompact_Icc.isSeqCompact ht_mem
    let z : ℕ → X := fun j ↦ w + t (ψ j) • (v (ψ j) - w)
    have hv_τ := hτ.tendsto_const_smul ‖x‖⁻¹ (hu.comp hφ_mono.tendsto_atTop)
    have hz_τ : Tendsto z atTop (@nhds X τ w) := by
      have hsub := hτ.tendsto_sub (hv_τ.comp hψ_mono.tendsto_atTop)
        (IsLinearCoarserTopology.tendsto_const w); rw [sub_self] at hsub
      have hsmul := hτ.tendsto_smul ht_conv hsub; rw [smul_zero] at hsmul
      simpa using hτ.tendsto_add (IsLinearCoarserTopology.tendsto_const w) hsmul
    have hdist0 := tendsto_iff_norm_sub_tendsto_zero.mp (hKK (fun j ↦ ht_norm (ψ j)) hw1 hz_τ)
    refine h1r_pos.not_ge (ge_of_tendsto hdist0 (Eventually.of_forall fun j ↦ ?_))
    have ht1 : 1 ≤ t (ψ j) := (ht_mem (ψ j)).1; change 1 - r ≤ ‖(w + t (ψ j) • (v (ψ j) - w)) - w‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht1)]
    exact (one_mul (1 - r)).symm.trans_le
      (mul_le_mul ht1 (hv_diff (ψ j)) h1r_pos.le (zero_le_one.trans ht1))
/-- **Lemma 3.a.9** (`main.tex` lines 1160--1165, Dodd--Dodds--Sukochev--Swartz, Prop. 2.3). -/
theorem hasAbstractKadecKlee_of_isLocallyUniformlyConvex [NormedSpace.IsLocallyUniformlyConvex X]
    {τ : TopologicalSpace X} (hτ : IsLinearCoarserTopology X τ)
    (hlsc : IsSeqLowerSemicontinuous τ (norm : X → ℝ)) : HasAbstractKadecKlee X τ := by
  intro u x hu1 hx1 hu_τ
  refine NormedSpace.isLocallyUniformlyConvex_iff_tendsto.mp inferInstance x hx1 u hu1 ?_
  have hadd_τ := hτ.tendsto_add (IsLinearCoarserTopology.tendsto_const x) hu_τ
  have hnorm_2x : ‖x + x‖ = 2 := by
    rw [← two_smul ℝ x, norm_smul, Real.norm_of_nonneg zero_le_two, hx1, mul_one]
  exact tendsto_order.mpr
    ⟨fun c hc ↦ isSeqLowerSemicontinuous_iff_eventually_lt.mp hlsc hadd_τ c (hnorm_2x.symm ▸ hc),
     fun c hc ↦ Eventually.of_forall fun n ↦
       (norm_add_le x (u n)).trans_lt (by rw [hx1, hu1 n]; norm_num at hc ⊢; exact hc)⟩
/-- Failure of `HasAbstractSchur X τ` produces a unit-sphere `τ`-null sequence. -/
theorem exists_norm_eq_one_tendsto_zero_of_not_hasAbstractSchur {τ : TopologicalSpace X}
    (hτ : IsLinearCoarserTopology X τ) (hnot : ¬ HasAbstractSchur X τ) :
    ∃ w : ℕ → X, (∀ n, ‖w n‖ = 1) ∧ Tendsto w atTop (@nhds X τ 0) := by
  rw [hasAbstractSchur_iff] at hnot; push Not at hnot; obtain ⟨u, x, hu_τ, hnt⟩ := hnot
  let d : ℕ → X := fun n ↦ u n - x
  have hd_τ := hτ.tendsto_sub hu_τ (IsLinearCoarserTopology.tendsto_const x); rw [sub_self] at hd_τ
  have hd_nt : ¬ Tendsto d atTop (@nhds X UniformSpace.toTopologicalSpace 0) := fun h ↦ by
    let _ : TopologicalSpace X := UniformSpace.toTopologicalSpace
    exact hnt (by simpa [d] using h.add (tendsto_const_nhds (x := x)))
  rw [Metric.tendsto_atTop] at hd_nt; push Not at hd_nt; obtain ⟨ε, hε, hbad⟩ := hd_nt
  obtain ⟨φ, hφ_mono, hφ_norm⟩ := extract_subseq_nat fun N ↦ by
    obtain ⟨n, hn, hge⟩ := hbad N; exact ⟨n, hn, by simpa [dist_zero_right] using hge⟩
  obtain ⟨c₀, _, ψ, hψ_mono, hc_conv⟩ := isCompact_Icc.isSeqCompact (s := Set.Icc (0 : ℝ) ε⁻¹)
    fun k ↦ ⟨inv_nonneg.mpr (norm_nonneg (d (φ k))), inv_anti₀ hε (hφ_norm k)⟩
  exact ⟨fun j ↦ ‖d (φ (ψ j))‖⁻¹ • d (φ (ψ j)),
    fun j ↦ norm_inv_norm_smul (hε.trans_le (hφ_norm (ψ j))),
    by simpa using hτ.tendsto_smul hc_conv (hd_τ.comp (hφ_mono.comp hψ_mono).tendsto_atTop)⟩
end NormedSpaceProperties

/-! ### 2. `OC(𝔗)` & Pre-Lebesgue Topologies on Banach Sequence Spaces (§3.a & Example 3.b.4) -/
/-- **Definition 3.a.6** (*Order continuity wrt `𝔗`*, `OC(𝔗)`, `main.tex` lines 1051--1058). -/
def IsOrderContinuousWRT (Γ E : Type*) [SeminormedAddCommGroup E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    (τ : TopologicalSpace E) : Prop :=
  ∀ ⦃x : E⦄, IsSeqNonneg Γ x → ∀ ⦃u : ℕ → E⦄, (∀ n, IsSeqNonneg Γ (u n)) →
    (∀ n, SeqLe Γ (u n) x) → Tendsto u atTop (@nhds E τ 0) →
      Tendsto u atTop (@nhds E UniformSpace.toTopologicalSpace 0)
@[simp] theorem isOrderContinuousWRT_iff {Γ E : Type*} [SeminormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] {τ : TopologicalSpace E} :
    IsOrderContinuousWRT Γ E τ ↔ ∀ ⦃x : E⦄, IsSeqNonneg Γ x → ∀ ⦃u : ℕ → E⦄,
      (∀ n, IsSeqNonneg Γ (u n)) → (∀ n, SeqLe Γ (u n) x) → Tendsto u atTop (@nhds E τ 0) →
        Tendsto u atTop (@nhds E UniformSpace.toTopologicalSpace 0) := by rfl
/-- **Definition 3.a.7** (*Pre-Lebesgue topology*, `main.tex` lines 1119--1126). -/
def IsPreLebesgueTopology (Γ E : Type*) [Zero E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    (τ : TopologicalSpace E) : Prop :=
  ∀ ⦃x : E⦄, IsSeqNonneg Γ x → ∀ ⦃u : ℕ → E⦄, (∀ n, IsSeqNonneg Γ (u n)) →
    Pairwise (fun m n ↦ IsSeqDisjoint Γ (u m) (u n)) → (∀ n, SeqLe Γ (u n) x) →
      Tendsto u atTop (@nhds E τ 0)
@[simp] theorem isPreLebesgueTopology_iff {Γ E : Type*} [Zero E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    {τ : TopologicalSpace E} : IsPreLebesgueTopology Γ E τ ↔ ∀ ⦃x : E⦄, IsSeqNonneg Γ x →
      ∀ ⦃u : ℕ → E⦄, (∀ n, IsSeqNonneg Γ (u n)) →
        Pairwise (fun m n ↦ IsSeqDisjoint Γ (u m) (u n)) →
        (∀ n, SeqLe Γ (u n) x) → Tendsto u atTop (@nhds E τ 0) := by rfl
/-- Remark 3.b.7(A1)/(A4) (`main.tex` lines 1536 & 1570): `HasWeakFatou` ↔ `pointwiseTop` lsc. -/
theorem hasWeakFatou_iff_isSeqLowerSemicontinuous_pointwiseTop {Γ E : Type*}
    [NormedAddCommGroup E] [CoeFun E (fun _ ↦ Γ → ℝ)] :
    HasWeakFatou Γ E ↔ IsSeqLowerSemicontinuous (pointwiseTop Γ E) (norm : E → ℝ) := by
  simp only [hasWeakFatou_iff, isSeqLowerSemicontinuous_iff, tendsto_pointwiseTop_iff]

section SequenceSpaceTopologies
variable {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
variable (Γ E) in
/-- `pointwiseTop Γ E` is a linear Hausdorff topology coarser than the norm topology. -/
theorem isLinearCoarserTopology_pointwiseTop : IsLinearCoarserTopology E (pointwiseTop Γ E) := by
  let e : E →ₗ[ℝ] (Γ → ℝ) := ⟨⟨fun x ↦ (x : Γ → ℝ), fun x y ↦ funext (coe_add x y)⟩,
    fun c x ↦ funext (coe_smul c x)⟩
  have hinj : Function.Injective e := fun _ _ h ↦ IsBanachSequenceSpace.ext _ _ (congrFun h)
  have hcont : Continuous (fun x : E ↦ (x : Γ → ℝ)) :=
    continuous_pi fun γ ↦ (seqEvalCLM Γ E γ).continuous.congr (seqEvalCLM_apply γ)
  refine ⟨isTopologicalAddGroup_induced e, continuousSMul_induced e, ?_,
    continuous_iff_le_induced.mp hcont⟩
  let _ : TopologicalSpace E := pointwiseTop Γ E; exact (Topology.IsEmbedding.mk ⟨rfl⟩ hinj).t2Space
variable (Γ E) in
/-- On any Banach sequence space `E`, `pointwiseTop Γ E` is coarser than `weakTop E`. -/
theorem weakTop_le_pointwiseTop : weakTop E ≤ pointwiseTop Γ E := by
  rw [pointwiseTop, Pi.topologicalSpace, induced_iInf, le_iInf_iff]; intro γ
  have hfn : ((fun f : Γ → ℝ ↦ f γ) ∘ fun x : E ↦ (x : Γ → ℝ)) = ⇑(seqEvalCLM Γ E γ) :=
    funext fun x ↦ (seqEvalCLM_apply γ x).symm
  rw [induced_compose, hfn]; exact weakTop_le_induced_dual (seqEvalCLM Γ E γ)
/-- Over `[Countable Γ]`, `OC(pointwise)` coincides with `IsSeqOrderContinuous Γ E` (line 1062). -/
theorem isOrderContinuousWRT_pointwiseTop_iff [Countable Γ] :
    IsOrderContinuousWRT Γ E (pointwiseTop Γ E) ↔ IsSeqOrderContinuous Γ E := by
  rw [isOrderContinuousWRT_iff, isSeqOrderContinuous_iff]
  refine ⟨fun h x u hnn hdisj hdom ↦ ?_, fun hOC x _ u hnn hle hpt ↦ ?_⟩
  · have h0 := h (isSeqNonneg_seqAbs x) hnn
      (fun n ↦ seqLe_iff.mpr fun γ ↦ by rw [seqAbs_apply]; exact hdom n γ)
      (tendsto_pointwiseTop_iff.mpr fun γ ↦ by
        rw [coe_zero (Γ := Γ) (E := E)]; exact tendsto_coord_zero_of_pairwise_isSeqDisjoint hdisj γ)
    simpa using h0.norm
  · exact tendsto_of_abs_le_of_pointwise (isSeqOrderContinuous_iff.mpr hOC)
      (fun n γ ↦ by
        have hnn_n := isSeqNonneg_iff.mp (hnn n) γ; have hle_n := seqLe_iff.mp (hle n) γ
        rw [abs_of_nonneg hnn_n, abs_of_nonneg (hnn_n.trans hle_n)]; exact hle_n)
      (fun γ ↦ by simpa [coe_zero (Γ := Γ) (E := E)] using tendsto_pointwiseTop_iff.mp hpt γ)
/-- Remark 3.a.6 (`main.tex` line 1065): `OC` implies `OC(τ)` whenever `τ ≤ pointwiseTop Γ E`. -/
theorem IsSeqOrderContinuous.isOrderContinuousWRT [Countable Γ] {τ : TopologicalSpace E}
    (hOC : IsSeqOrderContinuous Γ E) (hle : τ ≤ pointwiseTop Γ E) : IsOrderContinuousWRT Γ E τ :=
  fun _ hx _ hnn hdom hu ↦
    (isOrderContinuousWRT_pointwiseTop_iff.mpr hOC) hx hnn hdom (hu.mono_right (nhds_mono hle))
variable (Γ E) in
/-- The pointwise topology on any Banach sequence space is pre-Lebesgue (`main.tex` line 1384). -/
theorem isPreLebesgueTopology_pointwiseTop : IsPreLebesgueTopology Γ E (pointwiseTop Γ E) :=
  fun _ _ _ _ hdisj _ ↦ tendsto_pointwiseTop_iff.mpr fun γ ↦ by
    rw [coe_zero (Γ := Γ) (E := E)]; exact tendsto_coord_zero_of_pairwise_isSeqDisjoint hdisj γ
variable (Γ E) in
/-- **Example 3.b.4** (`main.tex` lines 1386--1400): `weakTop E` is pre-Lebesgue. -/
theorem isPreLebesgueTopology_weakTop : IsPreLebesgueTopology Γ E (weakTop E) := by
  intro x hx u hnn hdisj hle; rw [tendsto_weakTop_iff_forall_dual]; intro φ; rw [map_zero]
  let s : ℕ → ℝ := fun n ↦ if 0 ≤ φ (u n) then 1 else -1
  have hsum_fin : ∀ F : Finset ℕ, ∑ n ∈ F, |φ (u n)| ≤ ‖φ‖ * ‖x‖ := fun F ↦ by
    let z : E := ∑ n ∈ F, s n • u n
    have hz_norm : ‖z‖ ≤ ‖x‖ := norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
      dsimp only [z]; rw [coe_sum, abs_of_nonneg (isSeqNonneg_iff.mp hx γ)]
      by_cases hex : ∃ n ∈ F, u n γ ≠ 0
      · obtain ⟨n₀, hn₀, hne₀⟩ := hex; rw [Finset.sum_eq_single n₀]
        · rw [coe_smul, abs_mul]; have hs1 : |s n₀| = 1 := by dsimp only [s]; split_ifs <;> norm_num
          rw [hs1, one_mul, abs_of_nonneg (isSeqNonneg_iff.mp (hnn n₀) γ)]
          exact seqLe_iff.mp (hle n₀) γ
        · intro m _ hm_ne
          rw [coe_smul, (isSeqDisjoint_iff_eq_zero_or_eq_zero.mp (hdisj hm_ne) γ).resolve_right
            hne₀, mul_zero]
        · exact fun h' ↦ absurd hn₀ h'
      · push Not at hex
        rw [Finset.sum_eq_zero fun n hn ↦ by rw [coe_smul, hex n hn, mul_zero], abs_zero]
        exact isSeqNonneg_iff.mp hx γ
    have hφz : φ z = ∑ n ∈ F, |φ (u n)| := by
      dsimp only [z]; rw [map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, smul_eq_mul]; dsimp only [s]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    exact hφz ▸ (le_abs_self (φ z)).trans
      ((φ.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz_norm (norm_nonneg φ)))
  exact ((summable_of_sum_le (fun _ ↦ abs_nonneg _) hsum_fin).of_abs).tendsto_atTop_zero
/-- Any topology satisfying both `OC(𝔗)` and the pre-Lebesgue property forces `OC` on `E`. -/
theorem isSeqOrderContinuous_of_isOrderContinuousWRT_of_isPreLebesgue {τ : TopologicalSpace E}
    (hOCτ : IsOrderContinuousWRT Γ E τ) (hPL : IsPreLebesgueTopology Γ E τ) :
    IsSeqOrderContinuous Γ E := isSeqOrderContinuous_iff.mpr fun x u hnn hdisj hdom ↦ by
  have hdom' (n : ℕ) : SeqLe Γ (u n) (seqAbs Γ E x) :=
    seqLe_iff.mpr fun γ ↦ (seqAbs_apply x γ).symm ▸ hdom n γ
  let _ : TopologicalSpace E := UniformSpace.toTopologicalSpace
  simpa using (hOCτ (isSeqNonneg_seqAbs x) hnn hdom'
    (hPL (isSeqNonneg_seqAbs x) hnn hdisj hdom')).norm
/-- Over `[Countable Γ]`, `OC(weak)` coincides with `IsSeqOrderContinuous Γ E` (Example 3.b.4). -/
theorem isOrderContinuousWRT_weakTop_iff [Countable Γ] :
    IsOrderContinuousWRT Γ E (weakTop E) ↔ IsSeqOrderContinuous Γ E :=
  ⟨fun h ↦ isSeqOrderContinuous_of_isOrderContinuousWRT_of_isPreLebesgue h
    (isPreLebesgueTopology_weakTop Γ E),
   fun hOC ↦ hOC.isOrderContinuousWRT (weakTop_le_pointwiseTop Γ E)⟩
/-- **Lemma 3.a.8(1)** (`main.tex` lines 1130--1150): `H(𝔗)` implies `OC(𝔗)`. -/
theorem isOrderContinuousWRT_of_hasAbstractKadecKlee {τ : TopologicalSpace E}
    (hτ : IsLinearCoarserTopology E τ) (hKK : HasAbstractKadecKlee E τ) :
    IsOrderContinuousWRT Γ E τ := by
  intro x hx u hnn hle hu_τ
  have hsub_τ : Tendsto (fun n ↦ x - u n) atTop (@nhds E τ x) := by
    simpa using hτ.tendsto_sub (IsLinearCoarserTopology.tendsto_const x) hu_τ
  have hsub_le : ∀ n, ‖x - u n‖ ≤ ‖x‖ := fun n ↦ norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
    have h0 := isSeqNonneg_iff.mp (hnn n) γ; have h1 := seqLe_iff.mp (hle n) γ
    rw [coe_sub, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (h0.trans h1)]; linarith
  have hlsc := isSeqLowerSemicontinuous_norm_of_hasAbstractKadecKlee hτ hKK
  have hconv := (hasAbstractKadecKlee_iff_tendsto_norm hτ).mp hKK hsub_τ <|
    tendsto_order.mpr ⟨fun c hc ↦ isSeqLowerSemicontinuous_iff_eventually_lt.mp hlsc hsub_τ c hc,
      fun c hc ↦ Eventually.of_forall fun n ↦ (hsub_le n).trans_lt hc⟩
  let _ : TopologicalSpace E := UniformSpace.toTopologicalSpace
  simpa using (tendsto_const_nhds (x := x)).sub hconv
/-- **Lemma 3.a.8(2)** (`main.tex` lines 1134 & 1151): `H(𝔗)` + pre-Lebesgue implies `OC`. -/
theorem isSeqOrderContinuous_of_hasAbstractKadecKlee_of_isPreLebesgue {τ : TopologicalSpace E}
    (hτ : IsLinearCoarserTopology E τ) (hKK : HasAbstractKadecKlee E τ)
    (hPL : IsPreLebesgueTopology Γ E τ) : IsSeqOrderContinuous Γ E :=
  isSeqOrderContinuous_of_isOrderContinuousWRT_of_isPreLebesgue
    (isOrderContinuousWRT_of_hasAbstractKadecKlee hτ hKK) hPL
variable (Γ E) in
/-- No Banach sequence space over an infinite `Γ` has Schur wrt `pointwiseTop Γ E` (line 1176). -/
theorem not_hasAbstractSchur_pointwiseTop [Infinite Γ] :
    ¬ HasAbstractSchur E (pointwiseTop Γ E) := fun hS ↦ by
  let g : ℕ ↪ Γ := Infinite.natEmbedding Γ
  let u : ℕ → E := fun n ↦ ‖seqSingle Γ E (g n)‖⁻¹ • seqSingle Γ E (g n)
  have hu1 : ∀ n, ‖u n‖ = 1 := fun n ↦ norm_inv_norm_smul (norm_seqSingle_pos (Γ := Γ) (E := E) _)
  have hdisj : Pairwise (fun m n ↦ IsSeqDisjoint Γ (u m) (u n)) := fun m n hmn ↦
    isSeqDisjoint_iff_eq_zero_or_eq_zero.mpr fun γ ↦ by
      dsimp only [u]; rw [coe_smul, coe_smul]; by_cases hm : γ = g m
      · exact .inr (by rw [seqSingle_apply_ne (hm ▸ fun h ↦ hmn (g.injective h)), mul_zero])
      · exact .inl (by rw [seqSingle_apply_ne hm, mul_zero])
  have hu_pt : Tendsto u atTop (@nhds E (pointwiseTop Γ E) 0) :=
    tendsto_pointwiseTop_iff.mpr fun γ ↦ by
      rw [coe_zero (Γ := Γ) (E := E)]; exact tendsto_coord_zero_of_pairwise_isSeqDisjoint hdisj γ
  let _ : TopologicalSpace E := UniformSpace.toTopologicalSpace
  have h0 : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by simpa using (hS hu_pt).norm
  simp_rw [hu1] at h0; exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
end SequenceSpaceTopologies

/-! ### 3. Abstract Direct-Sum Framework: Inheritance, Lifting & Equivalence (§3.b) -/

/-- Sequential continuity of `f : A → B` from `(A, τ₁)` to `(B, τ₂)`. -/
def IsSeqContinuousWRT {A B : Type*} (τ₁ : TopologicalSpace A) (τ₂ : TopologicalSpace B)
    (f : A → B) : Prop :=
  ∀ ⦃u : ℕ → A⦄ ⦃x : A⦄, Tendsto u atTop (@nhds A τ₁ x) →
    Tendsto (fun n ↦ f (u n)) atTop (@nhds B τ₂ (f x))
@[simp] theorem isSeqContinuousWRT_iff {A B : Type*} {τ₁ : TopologicalSpace A}
    {τ₂ : TopologicalSpace B} {f : A → B} : IsSeqContinuousWRT τ₁ τ₂ f ↔ ∀ ⦃u : ℕ → A⦄ ⦃x : A⦄,
      Tendsto u atTop (@nhds A τ₁ x) → Tendsto (fun n ↦ f (u n)) atTop (@nhds B τ₂ (f x)) := by rfl
/-- Sequential continuity of `f : A → B` restricted to the unit sphere (`(♝)`, lines 374 & 1311). -/
def IsSeqContinuousOnSphereWRT {A B : Type*} [SeminormedAddCommGroup A]
    (τ₁ : TopologicalSpace A) (τ₂ : TopologicalSpace B) (f : A → B) : Prop :=
  ∀ ⦃u : ℕ → A⦄ ⦃x : A⦄, (∀ n, ‖u n‖ = 1) → ‖x‖ = 1 →
    Tendsto u atTop (@nhds A τ₁ x) → Tendsto (fun n ↦ f (u n)) atTop (@nhds B τ₂ (f x))
@[simp] theorem isSeqContinuousOnSphereWRT_iff {A B : Type*} [SeminormedAddCommGroup A]
    {τ₁ : TopologicalSpace A} {τ₂ : TopologicalSpace B} {f : A → B} :
    IsSeqContinuousOnSphereWRT τ₁ τ₂ f ↔ ∀ ⦃u : ℕ → A⦄ ⦃x : A⦄, (∀ n, ‖u n‖ = 1) → ‖x‖ = 1 →
      Tendsto u atTop (@nhds A τ₁ x) → Tendsto (fun n ↦ f (u n)) atTop (@nhds B τ₂ (f x)) := by rfl
/-- Condition `(A3)` of Theorem 3.b.6 (`main.tex` lines 1434--1435). -/
def AgreesWithPointwiseOnNonnegSphere (Γ E : Type*) [SeminormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] (τE : TopologicalSpace E) : Prop :=
  ∀ ⦃v : ℕ → E⦄ ⦃y : E⦄, (∀ n, IsSeqNonneg Γ (v n)) → IsSeqNonneg Γ y → (∀ n, ‖v n‖ = 1) →
    ‖y‖ = 1 → (Tendsto v atTop (@nhds E τE y) ↔ Tendsto v atTop (@nhds E (pointwiseTop Γ E) y))
@[simp] theorem agreesWithPointwiseOnNonnegSphere_iff {Γ E : Type*} [SeminormedAddCommGroup E]
    [CoeFun E (fun _ ↦ Γ → ℝ)] {τE : TopologicalSpace E} :
    AgreesWithPointwiseOnNonnegSphere Γ E τE ↔ ∀ ⦃v : ℕ → E⦄ ⦃y : E⦄,
      (∀ n, IsSeqNonneg Γ (v n)) → IsSeqNonneg Γ y → (∀ n, ‖v n‖ = 1) → ‖y‖ = 1 →
        (Tendsto v atTop (@nhds E τE y) ↔ Tendsto v atTop (@nhds E (pointwiseTop Γ E) y)) := by rfl
/-- Remark 3.b.7(A3) (`main.tex` lines 1563--1568): `H(pointwise)` implies `(A3)`. -/
theorem agreesWithPointwiseOnNonnegSphere_of_hasAbstractKadecKlee_pointwiseTop
    {Γ E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [CoeFun E (fun _ ↦ Γ → ℝ)]
    {τE : TopologicalSpace E} (hτE : IsLinearCoarserTopology E τE)
    (hpt_le : ∀ ⦃v : ℕ → E⦄ ⦃y : E⦄, Tendsto v atTop (@nhds E τE y) →
      Tendsto v atTop (@nhds E (pointwiseTop Γ E) y))
    (hKK_pt : HasAbstractKadecKlee E (pointwiseTop Γ E)) :
    AgreesWithPointwiseOnNonnegSphere Γ E τE :=
  fun _ _ _ _ hv1 hy1 ↦ ⟨fun h ↦ hpt_le h, fun h ↦ hτE.tendsto_of_norm (hKK_pt hv1 hy1 h)⟩
/-- Condition `(♜)` (`main.tex` lines 367--370, 1232--1235, 1443--1445). -/
def HasSchurStrictMonotoneSplit (Γ E : Type*) (X : Γ → Type*)
    [NormedAddCommGroup E] [CoeFun E (fun _ ↦ Γ → ℝ)] [∀ γ, SeminormedAddCommGroup (X γ)]
    (τX : ∀ γ, TopologicalSpace (X γ)) : Prop :=
  ∃ Γ₁ Γ₂ : Set Γ, Disjoint Γ₁ Γ₂ ∧ Γ₁ ∪ Γ₂ = Set.univ ∧
    (∀ γ ∈ Γ₁, HasAbstractSchur (X γ) (τX γ)) ∧ (∀ γ ∈ Γ₂, IsStrictlyMonotoneAt Γ E γ)
@[simp] theorem hasSchurStrictMonotoneSplit_iff {Γ E : Type*} {X : Γ → Type*}
    [NormedAddCommGroup E] [CoeFun E (fun _ ↦ Γ → ℝ)] [∀ γ, SeminormedAddCommGroup (X γ)]
    {τX : ∀ γ, TopologicalSpace (X γ)} : HasSchurStrictMonotoneSplit Γ E X τX ↔
      ∀ γ : Γ, HasAbstractSchur (X γ) (τX γ) ∨ IsStrictlyMonotoneAt Γ E γ :=
  ⟨fun ⟨Γ₁, Γ₂, _, huniv, h₁, h₂⟩ γ ↦ (huniv ▸ Set.mem_univ γ : γ ∈ Γ₁ ∪ Γ₂).elim
      (fun h ↦ .inl (h₁ γ h)) (fun h ↦ .inr (h₂ γ h)),
   fun hall ↦ ⟨{ γ | HasAbstractSchur (X γ) (τX γ) }, { γ | ¬ HasAbstractSchur (X γ) (τX γ) },
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂ h₁, Set.eq_univ_of_forall fun _ ↦ em _,
      fun _ h ↦ h, fun γ hnot ↦ (hall γ).resolve_left hnot⟩⟩

section DirectSumTheorems
variable {Γ E : Type*} {X : Γ → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CoeFun E (fun _ ↦ Γ → ℝ)] [IsBanachSequenceSpace Γ E]
  [∀ γ, NormedAddCommGroup (X γ)] [∀ γ, NormedSpace ℝ (X γ)]
  {τE : TopologicalSpace E} {τX : ∀ γ, TopologicalSpace (X γ)}
  {τ : TopologicalSpace (DirectSumSeq Γ E X)}

/-- **Definition 3.b.1** (`⊕`-compatible topology wrt `(u, hu)`, `main.tex` lines 1192--1211). -/
def IsDirectSumCompatibleAt (τE : TopologicalSpace E) (τX : ∀ γ, TopologicalSpace (X γ))
    (τ : TopologicalSpace (DirectSumSeq Γ E X)) (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) : Prop :=
  IsLinearCoarserTopology (DirectSumSeq Γ E X) τ ∧
    (∀ γ, IsSeqContinuousWRT τ (τX γ) (coordProj (E := E) (X := X) γ)) ∧
    (∀ γ, IsSeqContinuousWRT (τX γ) τ (coordEmbed (E := E) (X := X) γ)) ∧
    IsSeqContinuousWRT τE τ (seqEmbed (E := E) u hu)
@[simp] theorem isDirectSumCompatibleAt_iff {u : ∀ γ, X γ} {hu : ∀ γ, ‖u γ‖ = 1} :
    IsDirectSumCompatibleAt τE τX τ u hu ↔ IsLinearCoarserTopology (DirectSumSeq Γ E X) τ ∧
      (∀ γ, IsSeqContinuousWRT τ (τX γ) (coordProj (E := E) (X := X) γ)) ∧
      (∀ γ, IsSeqContinuousWRT (τX γ) τ (coordEmbed (E := E) (X := X) γ)) ∧
      IsSeqContinuousWRT τE τ (seqEmbed (E := E) u hu) := by rfl
/-- Universal `⊕`-compatibility holding for every unit-vector selector `(u, hu)`. -/
def IsDirectSumCompatible (τE : TopologicalSpace E) (τX : ∀ γ, TopologicalSpace (X γ))
    (τ : TopologicalSpace (DirectSumSeq Γ E X)) : Prop :=
  IsLinearCoarserTopology (DirectSumSeq Γ E X) τ ∧
    (∀ γ, IsSeqContinuousWRT τ (τX γ) (coordProj (E := E) (X := X) γ)) ∧
    (∀ γ, IsSeqContinuousWRT (τX γ) τ (coordEmbed (E := E) (X := X) γ)) ∧
    ∀ (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1), IsSeqContinuousWRT τE τ (seqEmbed (E := E) u hu)
@[simp] theorem isDirectSumCompatible_iff :
    IsDirectSumCompatible τE τX τ ↔ IsLinearCoarserTopology (DirectSumSeq Γ E X) τ ∧
      (∀ γ, IsSeqContinuousWRT τ (τX γ) (coordProj (E := E) (X := X) γ)) ∧
      (∀ γ, IsSeqContinuousWRT (τX γ) τ (coordEmbed (E := E) (X := X) γ)) ∧
      ∀ u (hu : ∀ γ, ‖u γ‖ = 1), IsSeqContinuousWRT τE τ (seqEmbed (E := E) u hu) := by rfl
theorem IsDirectSumCompatible.at (h : IsDirectSumCompatible τE τX τ) (u : ∀ γ, X γ)
    (hu : ∀ γ, ‖u γ‖ = 1) : IsDirectSumCompatibleAt τE τX τ u hu :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 u hu⟩
private lemma exists_unit_selector [∀ γ, Nontrivial (X γ)] : ∃ u : ∀ γ, X γ, ∀ γ, ‖u γ‖ = 1 := by
  choose u hu using fun γ ↦ let ⟨w, hw⟩ := exists_ne (0 : X γ)
    (⟨‖w‖⁻¹ • w, norm_inv_norm_smul (norm_pos_iff.mpr hw)⟩ : ∃ v : X γ, ‖v‖ = 1)
  exact ⟨u, hu⟩

private lemma exists_sphere_witness_of_not_schur_not_sm
    (hτX : ∀ γ, IsLinearCoarserTopology (X γ) (τX γ)) (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1)
    (hC : IsDirectSumCompatibleAt τE τX τ u hu) {γ₀ : Γ}
    (hns : ¬ HasAbstractSchur (X γ₀) (τX γ₀)) (hnm : ¬ IsStrictlyMonotoneAt Γ E γ₀) :
    ∃ (y : DirectSumSeq Γ E X) (ys : ℕ → DirectSumSeq Γ E X) (a : E),
      ‖y‖ = 1 ∧ (∀ n, ‖ys n‖ = 1) ∧ Tendsto ys atTop (@nhds _ τ y) ∧
      IsSeqNonneg Γ a ∧ ‖a‖ = 1 ∧ 0 < a γ₀ ∧ IsSeqNonneg Γ (normProfile y) ∧
      normProfile y γ₀ = 0 ∧ (∀ n, normProfile (ys n) = a) ∧
      (∀ n, ‖ys n - y‖ = a γ₀ * ‖seqSingle Γ E γ₀‖) := by
  obtain ⟨w, hw1, hw_τ⟩ := exists_norm_eq_one_tendsto_zero_of_not_hasAbstractSchur (hτX γ₀) hns
  obtain ⟨a, ha_nn, ha1, ha0_pos, ha_compl⟩ := exists_norm_eq_one_of_not_isStrictlyMonotoneAt hnm
  let a' : E := seqRestrictCLM Γ E ({γ₀}ᶜ : Set Γ) a; let y : DirectSumSeq Γ E X := seqEmbed u hu a'
  let ys : ℕ → DirectSumSeq Γ E X := fun n ↦ y + coordEmbed γ₀ (a γ₀ • w n)
  have ha'_nn : IsSeqNonneg Γ a' := isSeqNonneg_seqRestrictCLM _ ha_nn
  have hpy : normProfile y = a' := by
    rw [normProfile_seqEmbed]; exact IsBanachSequenceSpace.ext (Γ := Γ) _ _ fun γ ↦ by
      rw [seqAbs_apply, abs_of_nonneg (isSeqNonneg_iff.mp ha'_nn γ)]
  have hy0 : y γ₀ = 0 := by
    rw [seqEmbed_apply, (seqRestrictCLM_apply_of_notMem a (by simp) : a' γ₀ = 0), zero_smul]
  have hpys : ∀ n, normProfile (ys n) = a := fun n ↦ IsBanachSequenceSpace.ext _ _ fun γ ↦ by
    rw [normProfile_apply, DirectSumSeq.add_apply]; by_cases hγ : γ = γ₀
    · subst hγ; rw [hy0, zero_add, coordEmbed_apply_self, norm_smul,
        Real.norm_of_nonneg ha0_pos.le, hw1 n, mul_one]
    · rw [coordEmbed_apply_ne _ hγ, add_zero, seqEmbed_apply, norm_smul, hu γ, mul_one,
        Real.norm_of_nonneg (isSeqNonneg_iff.mp ha'_nn γ)]
      exact seqRestrictCLM_apply_of_mem a (by simpa using hγ)
  have hys_τ : Tendsto ys atTop (@nhds _ τ y) := by
    have hemb := hC.2.2.1 γ₀ (by simpa using (hτX γ₀).tendsto_const_smul (a γ₀) hw_τ)
    simpa [map_zero, ys] using hC.1.tendsto_add (IsLinearCoarserTopology.tendsto_const y) hemb
  refine ⟨y, ys, a, by rw [DirectSumSeq.norm_def, hpy]; exact ha_compl,
    fun n ↦ by rw [DirectSumSeq.norm_def, hpys n, ha1], hys_τ, ha_nn, ha1, ha0_pos,
    hpy ▸ ha'_nn, by rw [hpy]; exact seqRestrictCLM_apply_of_notMem a (by simp), hpys, fun n ↦ ?_⟩
  dsimp only [ys]; rw [add_sub_cancel_left, norm_coordEmbed_apply, norm_smul,
    Real.norm_of_nonneg ha0_pos.le, hw1 n, mul_one]

/-- **Theorem 3.b.2 / Theorem A** (*Inheritance result*, `main.tex` lines 383--385 & 1221--1298). -/
theorem hereditary_of_hasAbstractKadecKlee_at (hτX : ∀ γ, IsLinearCoarserTopology (X γ) (τX γ))
    (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1) (hCompat : IsDirectSumCompatibleAt τE τX τ u hu)
    (hKK : HasAbstractKadecKlee (DirectSumSeq Γ E X) τ) :
    ((∀ γ, HasAbstractKadecKlee (X γ) (τX γ)) ∧ HasAbstractKadecKlee E τE) ∧
      HasSchurStrictMonotoneSplit Γ E X τX := by
  refine ⟨⟨fun γ v x hv1 hx1 hv_τ ↦ ?_, fun v x hv1 hx1 hv_τ ↦ ?_⟩, ?_⟩
  · have hemb_τ : Tendsto (fun n ↦ coordEmbedNormedLI (E := E) (X := X) γ (v n)) atTop
        (@nhds _ τ (coordEmbedNormedLI (E := E) (X := X) γ x)) := by
      simp_rw [coordEmbedNormedLI_apply, ← map_smul]
      exact hCompat.2.2.1 γ ((hτX γ).tendsto_const_smul ‖seqSingle Γ E γ‖⁻¹ hv_τ)
    have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp <| hKK
      (fun n ↦ by rw [(coordEmbedNormedLI (E := E) (X := X) γ).norm_map, hv1 n])
      (by rw [(coordEmbedNormedLI (E := E) (X := X) γ).norm_map, hx1]) hemb_τ
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (hnorm.congr fun n ↦ by
      rw [← map_sub, (coordEmbedNormedLI (E := E) (X := X) γ).norm_map])
  · have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp <| hKK
      (fun n ↦ by rw [(seqEmbed (E := E) u hu).norm_map, hv1 n])
      (by rw [(seqEmbed (E := E) u hu).norm_map, hx1]) (hCompat.2.2.2 hv_τ)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (hnorm.congr fun n ↦ by
      rw [← map_sub, (seqEmbed (E := E) u hu).norm_map])
  · rw [hasSchurStrictMonotoneSplit_iff]; intro γ₀; by_contra! hboth
    obtain ⟨y, ys, a, hy1, hys1, hys_τ, _, _, ha0_pos, _, _, _, hdiff⟩ :=
      exists_sphere_witness_of_not_schur_not_sm hτX u hu hCompat hboth.1 hboth.2
    have hconv := tendsto_iff_norm_sub_tendsto_zero.mp (hKK hys1 hy1 hys_τ)
    simp_rw [hdiff] at hconv; exact (mul_pos ha0_pos (norm_seqSingle_pos (Γ := Γ) (E := E) γ₀)).ne'
      (tendsto_nhds_unique tendsto_const_nhds hconv)
/-- **Theorem 3.b.2 / Theorem A** for universal `⊕`-compatibility on nontrivial fibers. -/
theorem hereditary_of_hasAbstractKadecKlee [∀ γ, Nontrivial (X γ)]
    (hτX : ∀ γ, IsLinearCoarserTopology (X γ) (τX γ)) (hCompat : IsDirectSumCompatible τE τX τ)
    (hKK : HasAbstractKadecKlee (DirectSumSeq Γ E X) τ) :
    ((∀ γ, HasAbstractKadecKlee (X γ) (τX γ)) ∧ HasAbstractKadecKlee E τE) ∧
      HasSchurStrictMonotoneSplit Γ E X τX :=
  let ⟨u, hu⟩ := exists_unit_selector (X := X)
  hereditary_of_hasAbstractKadecKlee_at hτX u hu (hCompat.at u hu) hKK

private lemma hasAbstractKadecKlee_directSumSeq_core [Countable Γ]
    (hτE : IsLinearCoarserTopology E τE) (hτX : ∀ γ, IsLinearCoarserTopology (X γ) (τX γ))
    (hA1 : IsPreLebesgueTopology Γ E τE)
    (hC2 : ∀ γ, IsSeqContinuousWRT τ (τX γ) (coordProj (E := E) (X := X) γ))
    (hA3 : IsSeqContinuousOnSphereWRT τ τE (normProfile (Γ := Γ) (E := E) (X := X)))
    (hKKX : ∀ γ, HasAbstractKadecKlee (X γ) (τX γ)) (hKKE : HasAbstractKadecKlee E τE) :
    HasAbstractKadecKlee (DirectSumSeq Γ E X) τ := by
  have hOC := isSeqOrderContinuous_of_hasAbstractKadecKlee_of_isPreLebesgue hτE hKKE hA1
  intro xs x hxs1 hx1 hxs_τ
  let _ : TopologicalSpace (DirectSumSeq Γ E X) := UniformSpace.toTopologicalSpace
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let xs' : ℕ → DirectSumSeq Γ E X := fun k ↦ xs (ns k)
  have hxs'1 : ∀ k, ‖xs' k‖ = 1 := fun k ↦ hxs1 (ns k); have hxs'_τ := hxs_τ.comp hns
  obtain ⟨φ, y, δ, hφ_mono, hy_nn, hδ_anti, hδ_pos, hδ_zero, hmaj⟩ :=
    exists_subseq_abs_sub_le_smul <| hKKE (fun k ↦ by rw [norm_normProfile, hxs'1 k])
      (by rw [norm_normProfile, hx1]) (hA3 hxs'1 hx1 hxs'_τ)
  refine ⟨φ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let z : ℕ → DirectSumSeq Γ E X := fun m ↦ xs' (φ m)
  obtain ⟨F, hF_mono, hF_univ⟩ := exists_finset_exhaustion Γ; let S k := (F k : Set Γ)ᶜ
  have hS_anti : Antitone S := fun _ _ h ↦
    Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (hF_mono h))
  have hS_empty : (⋂ k, S k) = ∅ := by rw [← Set.compl_iUnion, hF_univ, Set.compl_univ]
  let w : E := (2 : ℝ) • normProfile x + δ 0 • y
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_seqRestrictCLM_of_antitone_iInter_empty hOC w hS_anti hS_empty) (ε / 2) (half_pos hε)
  have htail_w : ‖seqRestrictCLM Γ E (S k₀) w‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk₀ k₀ le_rfl
  have hz_coord : ∀ γ, Tendsto (fun m ↦ ‖x γ - z m γ‖) atTop (𝓝 0) := fun γ ↦ by
    have hz_τ : Tendsto (fun m ↦ z m γ) atTop (@nhds (X γ) (τX γ) (x γ)) := by
      simpa [coordProj_apply, z] using hC2 γ (hxs'_τ.comp hφ_mono.tendsto_atTop)
    have hz_n : Tendsto (fun m ↦ ‖z m γ‖) atTop (𝓝 ‖x γ‖) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (g := fun m ↦ δ m * y γ)
        (fun _ ↦ norm_nonneg _) (fun m ↦ by rw [Real.norm_eq_abs, abs_sub_comm,
          ← normProfile_apply x γ, ← normProfile_apply (z m) γ]; exact hmaj m γ)
        (by simpa using hδ_zero.mul_const (y γ))
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp <|
      (hasAbstractKadecKlee_iff_tendsto_norm (hτX γ)).mp (hKKX γ) hz_τ hz_n
  let _ : TopologicalSpace E := UniformSpace.toTopologicalSpace
  have hfin_lim : Tendsto (fun m ↦ seqRestrictCLM Γ E (F k₀ : Set Γ)
      (normProfile (x - z m))) atTop (𝓝 0) := by
    simp_rw [seqRestrictCLM_finset_eq_sum, normProfile_apply, DirectSumSeq.sub_apply]
    simpa using tendsto_sum_finset (F k₀) fun γ _ ↦ (hz_coord γ).smul_const (seqSingle Γ E γ)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 2) (half_pos hε)
  refine ⟨M₀, fun m hm ↦ ?_⟩; rw [dist_comm, dist_eq_norm, DirectSumSeq.norm_def]
  have htail_le : ‖seqRestrictCLM Γ E (S k₀) (normProfile (x - z m))‖ ≤
      ‖seqRestrictCLM Γ E (S k₀) w‖ := norm_le_of_abs_le (Γ := Γ) fun γ ↦ by
    classical rw [seqRestrictCLM_apply, seqRestrictCLM_apply]; split_ifs with hS
    · have hyγ := isSeqNonneg_iff.mp hy_nn γ; have htri := norm_sub_le (x γ) (z m γ)
      have hm0 := (hmaj m γ).trans (mul_le_mul_of_nonneg_right (hδ_anti (Nat.zero_le m)) hyγ)
      have hw_nn : 0 ≤ w γ := by
        dsimp only [w]; rw [coe_add, coe_smul, coe_smul, normProfile_apply]
        exact add_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (mul_nonneg (hδ_pos 0).le hyγ)
      rw [normProfile_apply, DirectSumSeq.sub_apply, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg hw_nn]; dsimp only [w]; rw [coe_add, coe_smul, coe_smul, normProfile_apply]
      have ha := le_abs_self (normProfile (z m) γ - normProfile x γ); rw [abs_sub_comm] at ha
      have hb := ha.trans hm0; rw [normProfile_apply, normProfile_apply] at hb; linarith
    · simp
  have hsplit : seqRestrictCLM Γ E (F k₀ : Set Γ) (normProfile (x - z m)) +
      seqRestrictCLM Γ E (S k₀) (normProfile (x - z m)) = normProfile (x - z m) :=
    congrArg (fun T : E →L[ℝ] E ↦ T (normProfile (x - z m)))
      (seqRestrictCLM_add_compl (Γ := Γ) (F k₀ : Set Γ))
  exact (hsplit ▸ norm_add_le _ _).trans_lt <| (add_lt_add
    (by simpa [dist_zero_right] using hM₀ m hm) (htail_le.trans_lt htail_w)).trans_eq
    (add_halves ε)
/-- **Theorem 3.b.3 / Theorem B** (*Lifting result*, `main.tex` lines 387--389 & 1302--1378). -/
theorem hasAbstractKadecKlee_directSumSeq_at [Countable Γ] (hτE : IsLinearCoarserTopology E τE)
    (hτX : ∀ γ, IsLinearCoarserTopology (X γ) (τX γ)) {u : ∀ γ, X γ} {hu : ∀ γ, ‖u γ‖ = 1}
    (hA1 : IsPreLebesgueTopology Γ E τE) (hA2 : IsDirectSumCompatibleAt τE τX τ u hu)
    (hA3 : IsSeqContinuousOnSphereWRT τ τE (normProfile (Γ := Γ) (E := E) (X := X)))
    (hKKX : ∀ γ, HasAbstractKadecKlee (X γ) (τX γ)) (hKKE : HasAbstractKadecKlee E τE) :
    HasAbstractKadecKlee (DirectSumSeq Γ E X) τ :=
  hasAbstractKadecKlee_directSumSeq_core hτE hτX hA1 hA2.2.1 hA3 hKKX hKKE
/-- **Theorem 3.b.3 / Theorem B** for universal `⊕`-compatible topologies. -/
theorem hasAbstractKadecKlee_directSumSeq [Countable Γ] (hτE : IsLinearCoarserTopology E τE)
    (hτX : ∀ γ, IsLinearCoarserTopology (X γ) (τX γ)) (hA1 : IsPreLebesgueTopology Γ E τE)
    (hA2 : IsDirectSumCompatible τE τX τ)
    (hA3 : IsSeqContinuousOnSphereWRT τ τE (normProfile (Γ := Γ) (E := E) (X := X)))
    (hKKX : ∀ γ, HasAbstractKadecKlee (X γ) (τX γ)) (hKKE : HasAbstractKadecKlee E τE) :
    HasAbstractKadecKlee (DirectSumSeq Γ E X) τ :=
  hasAbstractKadecKlee_directSumSeq_core hτE hτX hA1 hA2.2.1 hA3 hKKX hKKE
/-- **Theorem 3.b.6 / Theorem C** (*Compatibility*, `main.tex` lines 394--396 & 1424--1520). -/
theorem isSeqContinuousOnSphereWRT_normProfile_iff_at [Countable Γ]
    (hτX : ∀ γ, IsLinearCoarserTopology (X γ) (τX γ)) (u : ∀ γ, X γ) (hu : ∀ γ, ‖u γ‖ = 1)
    (hA1 : IsUnitBallPointwiseSeqClosed Γ E) (hA2 : IsDirectSumCompatibleAt τE τX τ u hu)
    (hA3 : AgreesWithPointwiseOnNonnegSphere Γ E τE)
    (hA4 : ∀ γ, IsSeqLowerSemicontinuous (τX γ) (norm : X γ → ℝ)) :
    IsSeqContinuousOnSphereWRT τ τE (normProfile (Γ := Γ) (E := E) (X := X)) ↔
      HasSchurStrictMonotoneSplit Γ E X τX := by
  have hnn (z : DirectSumSeq Γ E X) : IsSeqNonneg Γ (normProfile z) :=
    isSeqNonneg_iff.mpr fun γ ↦ by rw [normProfile_apply]; exact norm_nonneg _
  refine ⟨fun hcont ↦ ?_, fun hsplit xs x hxs1 hx1 hxs_τ ↦ ?_⟩
  · rw [hasSchurStrictMonotoneSplit_iff]; intro γ₀; by_contra! hboth
    obtain ⟨y, ys, a, hy1, hys1, hys_τ, ha_nn, ha1, ha0_pos, hpy_nn, hpy0, hpys, _⟩ :=
      exists_sphere_witness_of_not_schur_not_sm hτX u hu hA2 hboth.1 hboth.2
    have hp_pt := (hA3 (fun n ↦ (hpys n).symm ▸ ha_nn) hpy_nn
      (fun n ↦ by rw [norm_normProfile, hys1 n]) (by rw [norm_normProfile, hy1])).mp
      (hcont hys1 hy1 hys_τ)
    have hcoord := tendsto_pointwiseTop_iff.mp hp_pt γ₀; simp_rw [hpys, hpy0] at hcoord
    exact ha0_pos.ne' (tendsto_nhds_unique tendsto_const_nhds hcoord)
  · refine (hA3 (fun n ↦ hnn (xs n)) (hnn x) (fun n ↦ by rw [norm_normProfile, hxs1 n])
      (by rw [norm_normProfile, hx1])).mpr (tendsto_pointwiseTop_iff.mpr fun γ₀ ↦ ?_)
    rcases hasSchurStrictMonotoneSplit_iff.mp hsplit γ₀ with hSchur | hSM
    · let _ : TopologicalSpace (X γ₀) := UniformSpace.toTopologicalSpace
      simp_rw [normProfile_apply]
      exact ((by simpa [coordProj_apply] using hSchur (hA2.2.1 γ₀ hxs_τ) :
        Tendsto (fun n ↦ xs n γ₀) atTop (𝓝 (x γ₀)))).norm
    · refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      let K : Set (Γ → ℝ) := univ.pi fun γ : Γ ↦ Icc (0 : ℝ) ‖seqSingle Γ E γ‖⁻¹
      have hmem : ∀ k, (fun γ ↦ normProfile (xs (ns k)) γ) ∈ K := fun k γ _ ↦ by
        dsimp only; rw [normProfile_apply]; refine ⟨norm_nonneg _, ?_⟩
        rw [← one_div, le_div_iff₀ (norm_seqSingle_pos (Γ := Γ) (E := E) γ)]
        exact (norm_apply_mul_norm_seqSingle_le (xs (ns k)) γ).trans_eq (hxs1 (ns k))
      obtain ⟨f, hf_mem, φ, hφ_mono, hf_conv⟩ :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).isSeqCompact hmem
      have hf_pt := tendsto_pi_nhds.mp hf_conv
      obtain ⟨g, hgf, hg_norm⟩ := isUnitBallPointwiseSeqClosed_iff_def.mp hA1
        (fun k ↦ normProfile (xs (ns (φ k)))) f
        (fun k ↦ by rw [norm_normProfile, hxs1 (ns (φ k))]) hf_pt
      have hg_nn : IsSeqNonneg Γ g :=
        isSeqNonneg_iff.mpr fun γ ↦ (hgf γ).symm ▸ (hf_mem γ (mem_univ γ)).1
      have hle_all : ∀ γ, normProfile x γ ≤ g γ := fun γ ↦ by
        rw [normProfile_apply, hgf γ]
        refine (hA4 γ).le_of_tendsto ?_ (by simpa [normProfile_apply] using hf_pt γ)
        simpa [coordProj_apply] using hA2.2.1 γ (hxs_τ.comp (hns.comp hφ_mono.tendsto_atTop))
      have hEq0 : g γ₀ = normProfile x γ₀ := le_antisymm (by
        by_contra! hlt
        have hlt' := isStrictlyMonotoneAt_iff.mp hSM _ _ (hnn x) hg_nn (fun γ _ ↦ hle_all γ) hlt
        exact ((by rwa [norm_normProfile, hx1] at hlt' : 1 < ‖g‖).trans_le hg_norm).false)
        (hle_all γ₀)
      exact ⟨φ, by rw [← hEq0, hgf γ₀]; exact hf_pt γ₀⟩
/-- **Theorem 3.b.6 / Theorem C** for universal `⊕`-compatibility on nontrivial fibers. -/
theorem isSeqContinuousOnSphereWRT_normProfile_iff [Countable Γ] [∀ γ, Nontrivial (X γ)]
    (hτX : ∀ γ, IsLinearCoarserTopology (X γ) (τX γ))
    (hA1 : IsUnitBallPointwiseSeqClosed Γ E) (hA2 : IsDirectSumCompatible τE τX τ)
    (hA3 : AgreesWithPointwiseOnNonnegSphere Γ E τE)
    (hA4 : ∀ γ, IsSeqLowerSemicontinuous (τX γ) (norm : X γ → ℝ)) :
    IsSeqContinuousOnSphereWRT τ τE (normProfile (Γ := Γ) (E := E) (X := X)) ↔
      HasSchurStrictMonotoneSplit Γ E X τX :=
  let ⟨u, hu⟩ := exists_unit_selector (X := X)
  isSeqContinuousOnSphereWRT_normProfile_iff_at hτX u hu hA1 (hA2.at u hu) hA3 hA4
end DirectSumTheorems
end Papers.arxiv_2411_09430
