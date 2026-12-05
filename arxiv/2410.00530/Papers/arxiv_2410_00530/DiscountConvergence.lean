module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2410.00530/README.md. -/

public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.UniformSpace.Completion
public import Papers.arxiv_2410_00530.Stability

import Papers.arxiv_2410_00530.Determination
import Papers.arxiv_2410_00530.Variational

/-!
# Discount Monotonicity, Completion Invariance, and Convergence of Discounted Solutions

Formalizes Section 5.2 of Lê and Tapia-García (`arXiv:2410.00530v1`) under standard Lean axioms:
discount antitonicity of Perron solutions (Proposition 5.7(a)), maximal lower semicontinuous
extension to `UniformSpace.Completion X` and completion invariance (Proposition 5.7(b)), the
zero-discount Perron reformulation for `ℓ - lam * u_lam` (Proposition 5.7(c)), pointwise left-hand
convergence `lam → α⁻` on arbitrary metric spaces (Proposition 5.8), and uniform convergence as
`lam → 0` on bounded spaces and `lam → α` on compact spaces (Corollary 5.6(a)–(b)).

## Main declarations

- `isRealSubsolution_of_le`, `perronSolution_antitone`, `perronSolution_antitone_pos`,
  `perronSolution_le_perronSolution`, `IsPerronSolution.antitone_complete`,
  `exists_complete_bounded_not_exists_isPerronSolution_zero`: Proposition 5.7(a) & `(H₀)` witness.
- `completionLscExt`, `lowerSemicontinuous_completionLscExt`, `completionLscExt_coe`,
  `isGLB_completionLscExt`, `bddAbove_completionLscExt`, `hasCriticalDecaySeq_completionLscExt`,
  `perronSolution_eq_completion_perronSolution`,
  `perronSolution_eq_completion_perronSolution_of_pos`, `isPerronSolution_zero_sub_mul`,
  `isPerronSolution_zero_sub_mul_perronSolution`: Proposition 5.7(b)–(c).
- `tendsto_perronSolution_nhdsLT`, `tendsto_isPerronSolution_nhdsLT`: Proposition 5.8.
- `tendstoUniformly_perronSolution_nhdsGE_zero`, `tendstoUniformly_perronSolution_nhdsGT_zero`,
  `tendstoUniformly_perronSolution_nhds_of_compact`: Corollary 5.6(a)–(b).

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`), Section 5.2
(`\label{subsec: discount converg}`, lines 1439–1548): Corollary 5.6
(`\label{cor: stability fathi}`), Proposition 5.7 (`\label{prop: facts}`), and Proposition 5.8
(`\label{prop.lambda-to-alpha}`). -/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section PrivateHelpers
private lemma nonempty_of_isGLB_range {X : Type*} {f : X → ℝ} {c : ℝ} (h : IsGLB (range f) c) :
    Nonempty X := by
  by_contra! hemp
  linarith [h.2 (show c + 1 ∈ lowerBounds (range f) by rintro _ ⟨x, _⟩; exact hemp.elim x)]
private lemma lowerSemicontinuous_toReal_of_ne_top {Y : Type*} [TopologicalSpace Y] {F : Y → ℝ≥0∞}
    (hF : LowerSemicontinuous F) (htop : ∀ y, F y ≠ ⊤) :
    LowerSemicontinuous (fun y ↦ (F y).toReal) := by
  rw [lowerSemicontinuous_iff]; intro y; rw [lowerSemicontinuousAt_iff]; intro a ha
  by_cases ha0 : a < 0
  · exact Eventually.of_forall fun _ ↦ ha0.trans_le ENNReal.toReal_nonneg
  · push Not at ha0
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hF y))
      (ENNReal.ofReal a) ((ENNReal.ofReal_lt_iff_lt_toReal ha0 (htop y)).2 ha)] with z hz
    exact (ENNReal.ofReal_lt_iff_lt_toReal ha0 (htop z)).1 hz
private lemma globalSlope_ne_top_of_lipschitzWith {Y : Type*} [MetricSpace Y] {K : ℝ≥0} {w : Y → ℝ}
    (hw : LipschitzWith K w) (y : Y) : globalSlope (fun z ↦ (w z : EReal)) y ≠ ⊤ := by
  have h := (globalSlope_coe_le_iff K.coe_nonneg (u := w) (x := y)).2 fun z ↦
    (le_abs_self _).trans (Real.dist_eq (w y) (w z) ▸ hw.dist_le_mul y z)
  exact (lt_of_le_of_lt (by simpa using h) ENNReal.coe_lt_top).ne
private lemma isPerronSolution_perronSolution_of_nonneg {X : Type*} [MetricSpace X] {lam : ℝ}
    (hlam : 0 ≤ lam) {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0)
    (hH : lam = 0 → HasCriticalDecaySeq ℓ) : IsPerronSolution lam ℓ (perronSolution lam ℓ) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · exact isPerronSolution_perronSolution_zero hℓ_lsc (fun x ↦ hℓ_glb.1 (mem_range_self x))
      (hH rfl)
  · exact isPerronSolution_perronSolution_of_pos hlam_pos hℓ_lsc hℓ_glb
private lemma zero_sub_mul_props {Y : Type*} [MetricSpace Y] {lam M : ℝ} (hlam : 0 ≤ lam)
    {ℓ u : Y → ℝ} (hℓ0 : ∀ y, 0 ≤ ℓ y) (hℓM : ∀ y, ℓ y ≤ M) (hu : IsRealSolution lam ℓ u) :
    LipschitzWith M.toNNReal u ∧ (∀ y, globalSlope (fun z ↦ (u z : EReal)) y ≠ ⊤) ∧
      (∀ y, ℓ y - lam * u y = (globalSlope (fun z ↦ (u z : EReal)) y).toReal) ∧
      (∀ y, 0 ≤ ℓ y - lam * u y) ∧ LowerSemicontinuous (fun y ↦ ℓ y - lam * u y) ∧
      IsRealSolution 0 (fun y ↦ ℓ y - lam * u y) u := by
  have hlip := lipschitzWith_of_isRealSubsolution hℓM (isRealSolution_iff.1 hu).1
  have htop := globalSlope_ne_top_of_lipschitzWith hlip
  have heq_sub (y : Y) : ℓ y - lam * u y = (globalSlope (fun z ↦ (u z : EReal)) y).toReal := by
    have hmul : 0 ≤ lam * u y := mul_nonneg hlam ((isRealSolution_iff.1 hu).1.nonneg y)
    have heq := (isRealSolution_iff_eq.1 hu).2.2 y
    rw [← ENNReal.ofReal_toReal (htop y), ← ENNReal.ofReal_add hmul ENNReal.toReal_nonneg] at heq
    linarith [(ENNReal.ofReal_eq_ofReal_iff (add_nonneg hmul ENNReal.toReal_nonneg) (hℓ0 y)).1 heq]
  have hlsc : LowerSemicontinuous (fun y ↦ ℓ y - lam * u y) := (funext heq_sub).symm ▸
    lowerSemicontinuous_toReal_of_ne_top
      (lowerSemicontinuous_globalSlope_coe hlip.continuous.lowerSemicontinuous) htop
  exact ⟨hlip, htop, heq_sub, fun y ↦ (heq_sub y).symm ▸ ENNReal.toReal_nonneg, hlsc,
    isRealSolution_iff_eq.2 ⟨hlip.continuous.lowerSemicontinuous,
      (isRealSubsolution_iff.1 (isRealSolution_iff.1 hu).1).1,
      fun y ↦ by simp [heq_sub y, ENNReal.ofReal_toReal (htop y)]⟩⟩
private lemma liminf_le_liminf_add_tendsto {ι : Type*} {F : Filter ι} [F.NeBot] (f g : ι → ℝ)
    {L : ℝ} (hf_lo : ∃ a, ∀ᶠ i in F, a ≤ f i) (hf_hi : ∃ B, ∀ᶠ i in F, f i ≤ B)
    (hg : Tendsto g F (𝓝 L)) : liminf f F + L ≤ liminf (fun i ↦ f i + g i) F := by
  obtain ⟨a, ha⟩ := hf_lo; obtain ⟨B, hB⟩ := hf_hi
  have hfg_bdd : BddAbove {c : ℝ | ∀ᶠ i in F, c ≤ f i + g i} := ⟨B + (L + 1), fun c hc ↦ by
    obtain ⟨_, hci, hBi, hgi⟩ :=
      ((mem_ofPred.1 hc).and (hB.and (hg.eventually (gt_mem_nhds (lt_add_one L))))).exists
    linarith⟩
  by_contra! hlt
  let ε : ℝ := (liminf f F + L - liminf (fun i ↦ f i + g i) F) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hsup : sSup {c : ℝ | ∀ᶠ i in F, c ≤ f i} ≤ liminf (fun i ↦ f i + g i) F - L + ε :=
    csSup_le ⟨a, mem_ofPred.2 ha⟩ fun c hc ↦ by
      have hmem : c + L - ε ∈ {d : ℝ | ∀ᶠ i in F, d ≤ f i + g i} := mem_ofPred.2 (by
        filter_upwards [mem_ofPred.1 hc, hg.eventually (lt_mem_nhds (sub_lt_self L hε))] with
          _ h1 h2; linarith)
      have hle := le_csSup hfg_bdd hmem; rw [← liminf_eq] at hle; linarith
  rw [← liminf_eq] at hsup; dsimp [ε] at hsup; linarith
private lemma liminf_add_tendsto {ι : Type*} {F : Filter ι} [F.NeBot] (f g : ι → ℝ) {L : ℝ}
    (hf_lo : ∃ a, ∀ᶠ i in F, a ≤ f i) (hf_hi : ∃ B, ∀ᶠ i in F, f i ≤ B)
    (hg : Tendsto g F (𝓝 L)) : liminf (fun i ↦ f i + g i) F = liminf f F + L := by
  refine le_antisymm ?_ (liminf_le_liminf_add_tendsto f g hf_lo hf_hi hg)
  obtain ⟨a, ha⟩ := hf_lo; obtain ⟨B, hB⟩ := hf_hi
  have hrev := liminf_le_liminf_add_tendsto (fun i ↦ f i + g i) (fun i ↦ -g i)
    ⟨a + (L - 1), by
      filter_upwards [ha, hg.eventually (lt_mem_nhds (sub_lt_self L zero_lt_one))] with _ h1 h2
      linarith⟩
    ⟨B + (L + 1), by
      filter_upwards [hB, hg.eventually (gt_mem_nhds (lt_add_one L))] with _ h1 h2
      linarith⟩ hg.neg
  rw [show (fun i ↦ f i + g i + -g i) = f from funext fun _ ↦ add_neg_cancel_right _ _] at hrev
  linarith
private lemma eventually_all_finset {ι α : Type*} {F : Filter ι} (s : Finset α) {p : α → ι → Prop}
    (h : ∀ a ∈ s, ∀ᶠ i in F, p a i) : ∀ᶠ i in F, ∀ a ∈ s, p a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)] with i ha hs b hb
    exact (Finset.mem_insert.1 hb).elim (fun hba ↦ hba ▸ ha) (hs b)
private lemma lipschitzWith_of_tendsto {X ι : Type*} [MetricSpace X] {F : Filter ι} [F.NeBot]
    {K : ℝ≥0} {f : ι → X → ℝ} {g : X → ℝ} (hf : ∀ᶠ i in F, LipschitzWith K (f i))
    (hpt : ∀ x : X, Tendsto (fun i ↦ f i x) F (𝓝 (g x))) : LipschitzWith K g :=
  LipschitzWith.of_dist_le_mul fun x y ↦ le_of_tendsto ((hpt x).dist (hpt y))
    (by filter_upwards [hf] with i hi; exact hi.dist_le_mul x y)
private lemma tendstoUniformly_of_lipschitzWith_of_tendsto {X ι : Type*} [MetricSpace X]
    [CompactSpace X] {F : Filter ι} (K : ℝ≥0) {f : ι → X → ℝ} {g : X → ℝ}
    (hf : ∀ᶠ i in F, LipschitzWith K (f i)) (hpt : ∀ x : X, Tendsto (fun i ↦ f i x) F (𝓝 (g x))) :
    TendstoUniformly f g F := by
  by_cases hne : F.NeBot
  · have hg_lip := lipschitzWith_of_tendsto hf hpt
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    let δ : ℝ := (ε / 3) / ((K : ℝ) + 1)
    have hδ : 0 < δ := div_pos (by positivity) (by positivity)
    have hKδ : (K : ℝ) * δ < ε / 3 := (mul_lt_mul_of_pos_right (lt_add_one (K : ℝ)) hδ).trans_eq
      (mul_div_cancel₀ _ (by positivity))
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : X ↦ Metric.ball y δ)
      (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self hδ⟩)
    filter_upwards [hf, eventually_all_finset s fun y _ ↦
      (Metric.tendsto_nhds.1 (hpt y)) (ε / 3) (by positivity)] with i hi_lip hi_net x
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    have hbound : (K : ℝ) * dist x y < ε / 3 :=
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hxy).le K.coe_nonneg).trans_lt hKδ
    have hd1 : dist (g x) (g y) < ε / 3 := (hg_lip.dist_le_mul x y).trans_lt hbound
    have hd2 : dist (g y) (f i y) < ε / 3 := dist_comm (g y) (f i y) ▸ hi_net y hys
    have hd3 : dist (f i y) (f i x) < ε / 3 :=
      dist_comm (f i y) (f i x) ▸ (hi_lip.dist_le_mul x y).trans_lt hbound
    linarith [dist_triangle4 (g x) (g y) (f i y) (f i x)]
  · rw [not_neBot] at hne; subst hne
    rw [Metric.tendstoUniformly_iff]; exact fun _ _ ↦ eventually_bot
end PrivateHelpers

section DiscountMonotonicity
variable {X : Type*} [MetricSpace X]

/-! ### Proposition 5.7(a): Antitonicity in the discount factor and `(H₀)` boundary at `0` -/

/-- Decreasing the discount factor preserves real-valued subsolutions. -/
theorem isRealSubsolution_of_le {α β : ℝ} (hαβ : α ≤ β) {ℓ u : X → ℝ}
    (hu : IsRealSubsolution β ℓ u) : IsRealSubsolution α ℓ u := by
  obtain ⟨hglb, hle⟩ := isRealSubsolution_iff.1 hu
  exact isRealSubsolution_iff.2 ⟨hglb, fun x ↦
    (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hαβ (hu.nonneg x)))
      le_rfl).trans (hle x)⟩

/-- Antitonicity of Perron solutions in the discount factor: if `0 ≤ α ≤ β` and
`α = 0 → HasCriticalDecaySeq ℓ`, any Perron solutions `uα` and `uβ` satisfy `uβ ≤ uα`. -/
theorem perronSolution_antitone {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) {ℓ uα uβ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0)
    (hH : α = 0 → HasCriticalDecaySeq ℓ) (huα : IsPerronSolution α ℓ uα)
    (huβ : IsPerronSolution β ℓ uβ) : uβ ≤ uα := by
  have hsub := isRealSubsolution_of_le hαβ huβ.isRealSubsolution
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact huα.le_of_isRealSubsolution_zero hℓ_lsc (fun x ↦ hℓ_glb.1 (mem_range_self x)) (hH rfl)
      hsub
  · exact huα.le_of_isRealSubsolution_of_pos hα_pos hℓ_lsc hℓ_glb hsub

/-- For `0 < α ≤ β` and lower semicontinuous `ℓ : X → ℝ` with `IsGLB (range ℓ) 0`,
`perronSolution β ℓ ≤ perronSolution α ℓ`. -/
theorem perronSolution_antitone_pos {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) :
    perronSolution β ℓ ≤ perronSolution α ℓ :=
  perronSolution_antitone hα.le hαβ hℓ_lsc hℓ_glb (fun h0 ↦ absurd h0 hα.ne')
    (isPerronSolution_perronSolution_of_pos hα hℓ_lsc hℓ_glb)
    (isPerronSolution_perronSolution_of_pos (hα.trans_le hαβ) hℓ_lsc hℓ_glb)

/-- For `0 ≤ α ≤ β`, lower semicontinuous `ℓ : X → ℝ` with `IsGLB (range ℓ) 0`, and
`α = 0 → HasCriticalDecaySeq ℓ`, `perronSolution β ℓ ≤ perronSolution α ℓ`. -/
theorem perronSolution_le_perronSolution {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0)
    (hH : α = 0 → HasCriticalDecaySeq ℓ) : perronSolution β ℓ ≤ perronSolution α ℓ :=
  perronSolution_antitone hα hαβ hℓ_lsc hℓ_glb hH
    (isPerronSolution_perronSolution_of_nonneg hα hℓ_lsc hℓ_glb hH)
    (isPerronSolution_perronSolution_of_nonneg (hα.trans hαβ) hℓ_lsc hℓ_glb
      fun hβ0 ↦ hH (le_antisymm (hβ0 ▸ hαβ) hα))

/-- On a complete metric space, any Perron solutions `uα` and `uβ` for `0 ≤ α ≤ β` satisfy
`uβ ≤ uα` without an explicit `HasCriticalDecaySeq ℓ` binder. -/
theorem IsPerronSolution.antitone_complete [CompleteSpace X] {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    {ℓ uα uβ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0)
    (huα : IsPerronSolution α ℓ uα) (huβ : IsPerronSolution β ℓ uβ) : uβ ≤ uα :=
  perronSolution_antitone hα hαβ hℓ_lsc hℓ_glb
    (fun h0 ↦ (h0 ▸ huα.isRealSolution).hasCriticalDecaySeq fun x ↦ hℓ_glb.1 (mem_range_self x))
    huα huβ

/-- Counterexample on a complete unbounded metric space (`SqNatSet = {n^2 : n ∈ ℕ} ⊆ ℝ` with
`ℓ(x) = 1 / (√x + 1)`): `ℓ` is continuous, bounded (`0 < ℓ ≤ 1`), and has `IsGLB (range ℓ) 0`, yet
violates `HasCriticalDecaySeq ℓ` and admits no Perron solution at discount `0`. -/
theorem exists_complete_bounded_not_exists_isPerronSolution_zero :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (ℓ : Y → ℝ),
      Continuous ℓ ∧ LowerSemicontinuous ℓ ∧ (∀ y, 0 < ℓ y ∧ ℓ y ≤ 1) ∧
      IsGLB (range ℓ) 0 ∧ BddAbove (range ℓ) ∧ ¬ HasCriticalDecaySeq ℓ ∧
      ¬ ∃ u : Y → ℝ, IsPerronSolution 0 ℓ u := by
  obtain ⟨_, hc, hct, hl, hb, _, hg, hnH, hns⟩ := not_exists_isRealSolution_zero_sqNat
  exact ⟨SqNatSet, inferInstance, hc, sqNatData, hct, hl, hb, hg,
    ⟨1, fun _ ⟨y, hy⟩ ↦ hy ▸ (hb y).2⟩, hnH, fun ⟨u, hu⟩ ↦ hns ⟨u, hu.isRealSolution⟩⟩
end DiscountMonotonicity

section CompletionExtension
variable {X : Type*} [MetricSpace X]

/-! ### Proposition 5.7(b)–(c): Completion extension invariance and zero-discount reformulation -/

/-- Maximal lower semicontinuous extension of `ℓ : X → ℝ` to `UniformSpace.Completion X`. -/
noncomputable def completionLscExt (ℓ : X → ℝ) (xT : UniformSpace.Completion X) : ℝ :=
  liminf ℓ (Filter.comap (UniformSpace.Completion.coe' : X → UniformSpace.Completion X) (𝓝 xT))

theorem completionLscExt_def (ℓ : X → ℝ) (xT : UniformSpace.Completion X) :
    completionLscExt ℓ xT = liminf ℓ
      (Filter.comap (UniformSpace.Completion.coe' : X → UniformSpace.Completion X) (𝓝 xT)) := by
  rfl

private abbrev completionNhds (xT : UniformSpace.Completion X) : Filter X :=
  Filter.comap (UniformSpace.Completion.coe' : X → UniformSpace.Completion X) (𝓝 xT)
private lemma completionComap_neBot (xT : UniformSpace.Completion X) :
    (completionNhds xT).NeBot := UniformSpace.Completion.isDenseInducing_coe.comap_nhds_neBot xT
private lemma bddAbove_eventually_le_completion (xT : UniformSpace.Completion X) {ℓ : X → ℝ}
    (hbdd : BddAbove (range ℓ)) : BddAbove {c : ℝ | ∀ᶠ y in completionNhds xT, c ≤ ℓ y} := by
  obtain ⟨B, hB⟩ := hbdd; have := completionComap_neBot xT; refine ⟨B, fun c hc ↦ ?_⟩
  obtain ⟨y, hy⟩ := (mem_ofPred.1 hc).exists; exact hy.trans (hB (mem_range_self y))
private lemma nonempty_eventually_le_completion (xT : UniformSpace.Completion X) {ℓ : X → ℝ}
    (hbdd : BddBelow (range ℓ)) : {c : ℝ | ∀ᶠ y in completionNhds xT, c ≤ ℓ y}.Nonempty :=
  let ⟨a, ha⟩ := hbdd; ⟨a, mem_ofPred.2 (Eventually.of_forall fun y ↦ ha (mem_range_self y))⟩
private lemma le_completionLscExt_of_forall_le {ℓ : X → ℝ} {a : ℝ} (ha : ∀ x, a ≤ ℓ x)
    (hbdd_above : BddAbove (range ℓ)) (xT : UniformSpace.Completion X) :
    a ≤ completionLscExt ℓ xT := by
  rw [completionLscExt_def, liminf_eq]
  exact le_csSup (bddAbove_eventually_le_completion xT hbdd_above)
    (mem_ofPred.2 (Eventually.of_forall ha))
private lemma completionLscExt_le_of_forall_le {ℓ : X → ℝ} {B : ℝ}
    (hbdd_below : BddBelow (range ℓ)) (hB : ∀ x, ℓ x ≤ B) (xT : UniformSpace.Completion X) :
    completionLscExt ℓ xT ≤ B := by
  rw [completionLscExt_def, liminf_eq]; have := completionComap_neBot xT
  refine csSup_le (nonempty_eventually_le_completion xT hbdd_below) fun c hc ↦ ?_
  obtain ⟨y, hy⟩ := (mem_ofPred.1 hc).exists; exact hy.trans (hB y)

/-- `completionLscExt ℓ` is bounded above whenever `ℓ` is bounded below and above. -/
theorem bddAbove_completionLscExt {ℓ : X → ℝ} (hbdd_below : BddBelow (range ℓ))
    (hbdd_above : BddAbove (range ℓ)) : BddAbove (range (completionLscExt ℓ)) :=
  let ⟨B, hB⟩ := hbdd_above
  ⟨B, fun _ ⟨xT, hxT⟩ ↦ hxT ▸
    completionLscExt_le_of_forall_le hbdd_below (fun x ↦ hB (mem_range_self x)) xT⟩

/-- `completionLscExt ℓ` is lower semicontinuous on `UniformSpace.Completion X`. -/
theorem lowerSemicontinuous_completionLscExt {ℓ : X → ℝ} (hbdd_below : BddBelow (range ℓ))
    (hbdd_above : BddAbove (range ℓ)) : LowerSemicontinuous (completionLscExt ℓ) := by
  rw [lowerSemicontinuous_iff]; intro xT; rw [lowerSemicontinuousAt_iff]; intro r hr
  rw [completionLscExt_def, liminf_eq] at hr
  obtain ⟨c, hc_mem, hrc⟩ := (lt_csSup_iff (bddAbove_eventually_le_completion xT hbdd_above)
    (nonempty_eventually_le_completion xT hbdd_below)).1 hr
  obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.1 (mem_ofPred.1 hc_mem)
  obtain ⟨V, hVU, hV_open, hxTV⟩ := mem_nhds_iff.1 hU_nhds
  filter_upwards [hV_open.mem_nhds hxTV] with zT hzTV
  have hc_zT : c ∈ {d : ℝ | ∀ᶠ y in completionNhds zT, d ≤ ℓ y} := mem_ofPred.2
    (Filter.mem_comap.2 ⟨V, hV_open.mem_nhds hzTV, (preimage_mono hVU).trans hU_sub⟩)
  rw [completionLscExt_def, liminf_eq]
  exact hrc.trans_le (le_csSup (bddAbove_eventually_le_completion zT hbdd_above) hc_zT)

/-- For lower semicontinuous `ℓ : X → ℝ`, `completionLscExt ℓ` agrees with `ℓ` on `X`. -/
theorem completionLscExt_coe {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (x : X) :
    completionLscExt ℓ x = ℓ x := by
  rw [completionLscExt_def, ← UniformSpace.Completion.isDenseInducing_coe.nhds_eq_comap x,
    liminf_eq]
  have hne : {c : ℝ | ∀ᶠ y in 𝓝 x, c ≤ ℓ y}.Nonempty := ⟨ℓ x - 1, mem_ofPred.2 (by
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hℓ_lsc x))
      (ℓ x - 1) (sub_lt_self _ zero_lt_one)] with _ hy; exact hy.le)⟩
  have hbdd : BddAbove {c : ℝ | ∀ᶠ y in 𝓝 x, c ≤ ℓ y} :=
    ⟨ℓ x, fun _ hc ↦ (mem_ofPred.1 hc).self_of_nhds⟩
  refine le_antisymm (csSup_le hne fun _ hc ↦ (mem_ofPred.1 hc).self_of_nhds) ?_
  by_contra! hlt
  let r : ℝ := (sSup {c : ℝ | ∀ᶠ y in 𝓝 x, c ≤ ℓ y} + ℓ x) / 2
  have hr_mem : r ∈ {c : ℝ | ∀ᶠ y in 𝓝 x, c ≤ ℓ y} := mem_ofPred.2 (by
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hℓ_lsc x))
      r (by dsimp [r]; linarith)] with _ hy; exact hy.le)
  have hr_le := le_csSup hbdd hr_mem; dsimp [r] at hr_le; linarith

/-- Maximality of `completionLscExt ℓ` among lower semicontinuous extensions dominated by `ℓ`. -/
theorem le_completionLscExt_of_lowerSemicontinuous {ℓ : X → ℝ} {g : UniformSpace.Completion X → ℝ}
    (hbdd_above : BddAbove (range ℓ)) (hg_lsc : LowerSemicontinuous g) (hle : ∀ x : X, g x ≤ ℓ x)
    (xT : UniformSpace.Completion X) : g xT ≤ completionLscExt ℓ xT := by
  rw [completionLscExt_def, liminf_eq]; by_contra! hlt
  let r : ℝ := (sSup {c : ℝ | ∀ᶠ y in completionNhds xT, c ≤ ℓ y} + g xT) / 2
  have hr_lt : r < g xT := by dsimp [r]; linarith
  have hr_mem : r ∈ {c : ℝ | ∀ᶠ y in completionNhds xT, c ≤ ℓ y} := mem_ofPred.2
    (Filter.mem_comap.2 ⟨{zT | r < g zT},
      (lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hg_lsc xT)) r hr_lt,
      fun y hy ↦ (le_of_lt hy).trans (hle y)⟩)
  have hr_le := le_csSup (bddAbove_eventually_le_completion xT hbdd_above) hr_mem
  dsimp [r] at hr_le; linarith

/-- `completionLscExt ℓ` preserves greatest lower bounds of bounded-above lsc functions. -/
theorem isGLB_completionLscExt {ℓ : X → ℝ} {c : ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ_glb : IsGLB (range ℓ) c) (hbdd_above : BddAbove (range ℓ)) :
    IsGLB (range (completionLscExt ℓ)) c :=
  ⟨fun _ ⟨xT, hxT⟩ ↦ hxT ▸ le_completionLscExt_of_forall_le
      (fun x ↦ hℓ_glb.1 (mem_range_self x)) hbdd_above xT,
    fun _ hd ↦ hℓ_glb.2 fun _ ⟨x, hx⟩ ↦ hx ▸ completionLscExt_coe hℓ_lsc x ▸
      hd (mem_range_self (x : UniformSpace.Completion X))⟩

/-- `HasCriticalDecaySeq` pushes forward from `ℓ` to `completionLscExt ℓ` for lsc `ℓ`. -/
theorem hasCriticalDecaySeq_completionLscExt {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hH : HasCriticalDecaySeq ℓ) : HasCriticalDecaySeq (completionLscExt ℓ) := by
  obtain ⟨z, hz_sum, hz_lim⟩ := hasCriticalDecaySeq_iff.1 hH
  exact hasCriticalDecaySeq_iff.2 ⟨fun n ↦ (z n : UniformSpace.Completion X),
    by simpa only [completionLscExt_coe hℓ_lsc, UniformSpace.Completion.edist_eq] using hz_sum,
    by simpa only [Function.comp_def, completionLscExt_coe hℓ_lsc] using hz_lim⟩

private lemma completionLscExt_add_continuous {f : X → ℝ} (g : UniformSpace.Completion X → ℝ)
    (hf_lo : BddBelow (range f)) (hf_hi : BddAbove (range f)) (hg : Continuous g)
    (xT : UniformSpace.Completion X) :
    completionLscExt (fun y ↦ f y + g y) xT = completionLscExt f xT + g xT := by
  obtain ⟨a, ha⟩ := hf_lo; obtain ⟨B, hB⟩ := hf_hi; have := completionComap_neBot xT
  exact liminf_add_tendsto f (fun y ↦ g y) ⟨a, Eventually.of_forall fun y ↦ ha (mem_range_self y)⟩
    ⟨B, Eventually.of_forall fun y ↦ hB (mem_range_self y)⟩ ((hg.tendsto xT).comp tendsto_comap)
private lemma isRealSubsolution_completion_extension {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ0 : ∀ x, 0 ≤ ℓ x) (hℓ_bdd : BddAbove (range ℓ)) (hu : IsRealSubsolution lam ℓ u) :
    IsRealSubsolution lam (completionLscExt ℓ) (UniformSpace.Completion.extension u) := by
  have ⟨M₀, hM₀⟩ := hℓ_bdd
  have hu_lip : LipschitzWith (max M₀ 0).toNNReal u := lipschitzWith_of_isRealSubsolution
    (fun x ↦ (hM₀ (mem_range_self x)).trans (le_max_left M₀ 0)) hu
  let uExt : UniformSpace.Completion X → ℝ := UniformSpace.Completion.extension u
  have huExt_lip : LipschitzWith (max M₀ 0).toNNReal uExt := hu_lip.completion_extension
  have huExt_cont : Continuous uExt := huExt_lip.continuous
  have huExt_coe (x : X) : uExt x = u x :=
    UniformSpace.Completion.extension_coe hu_lip.uniformContinuous x
  have huExt_nn (xT : UniformSpace.Completion X) : 0 ≤ uExt xT :=
    UniformSpace.Completion.induction_on xT (isClosed_le continuous_const huExt_cont)
      fun x ↦ (huExt_coe x).symm ▸ hu.nonneg x
  have huExt_glb : IsGLB (range uExt) 0 := ⟨fun _ ⟨xT, hxT⟩ ↦ hxT ▸ huExt_nn xT,
    fun _ hb ↦ (isRealSubsolution_iff.1 hu).1.2 fun _ ⟨x, hx⟩ ↦
      hx ▸ huExt_coe x ▸ hb (mem_range_self (x : UniformSpace.Completion X))⟩
  have hg_top := globalSlope_ne_top_of_lipschitzWith huExt_lip
  let g : UniformSpace.Completion X → ℝ :=
    fun xT ↦ lam * uExt xT + (globalSlope (fun y ↦ (uExt y : EReal)) xT).toReal
  have hg_lsc : LowerSemicontinuous g := (continuous_const.mul huExt_cont).lowerSemicontinuous.add
    (lowerSemicontinuous_toReal_of_ne_top
      (lowerSemicontinuous_globalSlope_coe huExt_cont.lowerSemicontinuous) hg_top)
  have hg_le (x : X) : g x ≤ ℓ x := by
    have hsl := globalSlope_comp_eq_of_isometry_denseRange
      UniformSpace.Completion.coe_isometry UniformSpace.Completion.denseRange_coe huExt_cont x
    simp only [huExt_coe] at hsl; refine (ENNReal.ofReal_le_ofReal_iff (hℓ0 x)).1 ?_
    dsimp only [g]
    rw [huExt_coe x, ENNReal.ofReal_add (mul_nonneg hlam (hu.nonneg x)) ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hg_top x), ← hsl]
    exact (isRealSubsolution_iff.1 hu).2 x
  refine isRealSubsolution_iff.2 ⟨huExt_glb, fun xT ↦ ?_⟩
  have hgle := le_completionLscExt_of_lowerSemicontinuous hℓ_bdd hg_lsc hg_le xT
  calc ENNReal.ofReal (lam * uExt xT) + globalSlope (fun y ↦ (uExt y : EReal)) xT
      = ENNReal.ofReal (g xT) := by
        dsimp only [g]
        rw [ENNReal.ofReal_add (mul_nonneg hlam (huExt_nn xT)) ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hg_top xT)]
    _ ≤ ENNReal.ofReal (completionLscExt ℓ xT) := ENNReal.ofReal_le_ofReal hgle

/-- Completion invariance of Perron solutions: for `0 ≤ lam` and bounded-above lower
semicontinuous `ℓ` with `IsGLB (range ℓ) 0`, if `u` and `v` are the Perron solutions at discount
`lam` for `ℓ` on `X` and `completionLscExt ℓ` on `Completion X`, then `v = Completion.extension u`
and `u x = v x` for all `x : X`. -/
theorem perronSolution_eq_completion_perronSolution {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    {u : X → ℝ} {v : UniformSpace.Completion X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ_glb : IsGLB (range ℓ) 0) (hℓ_bdd : BddAbove (range ℓ)) (hu : IsPerronSolution lam ℓ u)
    (hv : IsPerronSolution lam (completionLscExt ℓ) v) :
    v = UniformSpace.Completion.extension u ∧ ∀ x : X, u x = v x := by
  have hℓ0 (x : X) : 0 ≤ ℓ x := hℓ_glb.1 (mem_range_self x)
  have hℓExt_lsc := lowerSemicontinuous_completionLscExt ⟨0, hℓ_glb.1⟩ hℓ_bdd
  have hℓExt_glb := isGLB_completionLscExt hℓ_lsc hℓ_glb hℓ_bdd
  have ⟨M₀, hM₀⟩ := hℓ_bdd; have ⟨B₀, hB₀⟩ := bddAbove_completionLscExt ⟨0, hℓ_glb.1⟩ hℓ_bdd
  have hu_lip : LipschitzWith (max M₀ 0).toNNReal u := lipschitzWith_of_isRealSubsolution
    (fun x ↦ (hM₀ (mem_range_self x)).trans (le_max_left M₀ 0)) hu.isRealSubsolution
  have hv_cont : Continuous v := (lipschitzWith_of_isRealSubsolution
    (fun xT ↦ (hB₀ (mem_range_self xT)).trans (le_max_left B₀ 0)) hv.isRealSubsolution).continuous
  let uExt : UniformSpace.Completion X → ℝ := UniformSpace.Completion.extension u
  have huExt_cont : Continuous uExt := hu_lip.completion_extension.continuous
  have huExt_coe (x : X) : uExt x = u x :=
    UniformSpace.Completion.extension_coe hu_lip.uniformContinuous x
  have huExt_sub := isRealSubsolution_completion_extension hlam hℓ0 hℓ_bdd hu.isRealSubsolution
  have huExt_le_v : uExt ≤ v := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have hH_ext : HasCriticalDecaySeq (completionLscExt ℓ) :=
        hv.isRealSolution.hasCriticalDecaySeq fun xT ↦ hℓExt_glb.1 (mem_range_self xT)
      exact hv.le_of_isRealSubsolution_zero hℓExt_lsc
        (fun xT ↦ hℓExt_glb.1 (mem_range_self xT)) hH_ext huExt_sub
    · exact hv.le_of_isRealSubsolution_of_pos hlam_pos hℓExt_lsc hℓExt_glb huExt_sub
  have hv_res_sol : IsRealSolution lam ℓ (fun x : X ↦ v x) := by
    refine isRealSolution_iff_eq.2
      ⟨(hv_cont.comp (UniformSpace.Completion.continuous_coe X)).lowerSemicontinuous,
        ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ hv.nonneg x, fun b hb ↦
          (isRealSubsolution_iff.1 hv.isRealSubsolution).1.2 fun _ ⟨xT, hxT⟩ ↦ hxT ▸
            UniformSpace.Completion.induction_on xT (isClosed_le continuous_const hv_cont)
              fun x ↦ hb (mem_range_self x)⟩, fun x ↦ ?_⟩
    rw [globalSlope_comp_eq_of_isometry_denseRange UniformSpace.Completion.coe_isometry
      UniformSpace.Completion.denseRange_coe hv_cont x,
      (isRealSolution_iff_eq.1 hv.isRealSolution).2.2 x, completionLscExt_coe hℓ_lsc x]
  have hv_le_uExt : v ≤ uExt := fun xT ↦
    UniformSpace.Completion.induction_on xT (isClosed_le hv_cont huExt_cont)
      fun x ↦ (hu.le_of_isRealSolution hv_res_sol x).trans_eq (huExt_coe x).symm
  have heq : v = uExt := le_antisymm hv_le_uExt huExt_le_v
  exact ⟨heq, fun x ↦ by rw [heq, huExt_coe x]⟩

/-- Completion invariance of Perron solutions for strictly positive discount `0 < lam`. -/
theorem perronSolution_eq_completion_perronSolution_of_pos {lam : ℝ} (hlam : 0 < lam) {ℓ : X → ℝ}
    {u : X → ℝ} {v : UniformSpace.Completion X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ_glb : IsGLB (range ℓ) 0) (hℓ_bdd : BddAbove (range ℓ)) (hu : IsPerronSolution lam ℓ u)
    (hv : IsPerronSolution lam (completionLscExt ℓ) v) :
    v = UniformSpace.Completion.extension u ∧ ∀ x : X, u x = v x :=
  perronSolution_eq_completion_perronSolution hlam.le hℓ_lsc hℓ_glb hℓ_bdd hu hv

/-- Zero-discount reformulation of discounted Perron solutions: if `0 ≤ lam`, `ℓ` is bounded above,
lower semicontinuous, and satisfies `IsGLB (range ℓ) 0`, and `u` is the Perron solution at discount
`lam`, then `x ↦ ℓ x - lam * u x` is lower semicontinuous with infimum `0` and `u` is its
undiscounted Perron solution. -/
theorem isPerronSolution_zero_sub_mul {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) (hℓ_bdd : BddAbove (range ℓ))
    (hu : IsPerronSolution lam ℓ u) :
    LowerSemicontinuous (fun x ↦ ℓ x - lam * u x) ∧
      IsGLB (range fun x ↦ ℓ x - lam * u x) 0 ∧
      IsPerronSolution 0 (fun x ↦ ℓ x - lam * u x) u := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [zero_mul, sub_zero]; exact ⟨hℓ_lsc, hℓ_glb, hu⟩
  · have : Nonempty X := nonempty_of_isGLB_range hℓ_glb
    have : Nonempty (UniformSpace.Completion X) := ⟨(Nonempty.some ‹Nonempty X› : X)⟩
    have hℓ0 (x : X) : 0 ≤ ℓ x := hℓ_glb.1 (mem_range_self x)
    have hℓExt_lsc := lowerSemicontinuous_completionLscExt ⟨0, hℓ_glb.1⟩ hℓ_bdd
    have hℓExt_glb := isGLB_completionLscExt hℓ_lsc hℓ_glb hℓ_bdd
    have ⟨M₀, hM₀⟩ := hℓ_bdd; let M : ℝ := max M₀ 0
    have hℓ_le (x : X) : ℓ x ≤ M := (hM₀ (mem_range_self x)).trans (le_max_left M₀ 0)
    have hℓExt_le (xT : UniformSpace.Completion X) : completionLscExt ℓ xT ≤ M :=
      completionLscExt_le_of_forall_le ⟨0, hℓ_glb.1⟩ hℓ_le xT
    obtain ⟨hu_lip, _, _, hℓ_lam_nn, hℓ_lam_lsc, hu_zero_sol⟩ :=
      zero_sub_mul_props hlam_pos.le hℓ0 hℓ_le hu.isRealSolution
    let uExt : UniformSpace.Completion X → ℝ := UniformSpace.Completion.extension u
    have huExt_coe (x : X) : uExt x = u x :=
      UniformSpace.Completion.extension_coe hu_lip.uniformContinuous x
    have hv_P := isPerronSolution_perronSolution_of_pos hlam_pos hℓExt_lsc hℓExt_glb
    have hv_eq : perronSolution lam (completionLscExt ℓ) = uExt :=
      (perronSolution_eq_completion_perronSolution_of_pos hlam_pos hℓ_lsc hℓ_glb hℓ_bdd hu hv_P).1
    have huExt_P : IsPerronSolution lam (completionLscExt ℓ) uExt := hv_eq ▸ hv_P
    obtain ⟨huExt_lip, huExt_top, hkExt_eq, hkExt_nn, hkExt_lsc, huExt_zero_sol⟩ :=
      zero_sub_mul_props hlam_pos.le (fun zT ↦ hℓExt_glb.1 (mem_range_self zT)) hℓExt_le
        huExt_P.isRealSolution
    have huExt_cont : Continuous uExt := huExt_lip.continuous
    have hℓ_lam_le (x : X) : ℓ x - lam * u x ≤ M := by
      linarith [hℓ_le x, mul_nonneg hlam_pos.le (hu.nonneg x)]
    have hℓ_lam_bdd : BddAbove (range fun x ↦ ℓ x - lam * u x) :=
      ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ hℓ_lam_le x⟩
    have hkExt_ext : completionLscExt (fun x ↦ ℓ x - lam * u x) =
        fun xT ↦ completionLscExt ℓ xT - lam * uExt xT := funext fun xT ↦ by
      let g : UniformSpace.Completion X → ℝ := fun zT ↦ -lam * uExt zT
      have hfun : (fun y : X ↦ ℓ y - lam * u y) = fun y : X ↦ ℓ y + g y := funext fun y ↦ by
        dsimp [g]; rw [huExt_coe y]; ring
      rw [hfun, completionLscExt_add_continuous g ⟨0, hℓ_glb.1⟩ hℓ_bdd
        (continuous_const.mul huExt_cont) xT]; dsimp [g]; ring
    have hkExt_glb : IsGLB (range fun xT ↦ completionLscExt ℓ xT - lam * uExt xT) 0 := by
      refine ⟨fun _ ⟨xT, hxT⟩ ↦ hxT ▸ hkExt_nn xT, fun b hb ↦ ?_⟩
      by_contra! hb_pos
      have hiInf := (iInf_descendingSlope_eq_zero_and_iInf_globalSlope_eq_zero
        huExt_cont.lowerSemicontinuous ⟨0, fun _ ⟨xT, hxT⟩ ↦ hxT ▸ huExt_P.nonneg xT⟩).2
      have hle : ENNReal.ofReal b ≤ ⨅ xT, globalSlope (fun y ↦ (uExt y : EReal)) xT :=
        le_iInf fun xT ↦ by
          rw [← ENNReal.ofReal_toReal (huExt_top xT), ← hkExt_eq xT]
          exact ENNReal.ofReal_le_ofReal (hb (mem_range_self xT))
      exact not_lt_of_ge (hiInf ▸ hle) (ENNReal.ofReal_pos.2 hb_pos)
    have hℓ_lam_glb : IsGLB (range fun x ↦ ℓ x - lam * u x) 0 :=
      ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ hℓ_lam_nn x, fun d hd ↦ hkExt_glb.2 fun _ ⟨xT, hxT⟩ ↦ hxT ▸
        hkExt_ext ▸ le_completionLscExt_of_forall_le (fun x ↦ hd (mem_range_self x)) hℓ_lam_bdd xT⟩
    have hkExt_H := huExt_zero_sol.hasCriticalDecaySeq hkExt_nn
    refine ⟨hℓ_lam_lsc, hℓ_lam_glb, isPerronSolution_iff.2 ⟨hu_zero_sol, fun w hw x ↦ ?_⟩⟩
    have hwExt_sub := hkExt_ext ▸ isRealSubsolution_completion_extension le_rfl hℓ_lam_nn
      hℓ_lam_bdd (isRealSolution_iff.1 hw).1
    have hw_lip := lipschitzWith_of_isRealSubsolution hℓ_lam_le (isRealSolution_iff.1 hw).1
    have hpt := (le_seriesSolution_of_isRealSubsolution hkExt_nn hkExt_H hwExt_sub x).trans_eq
      (congrFun (eq_of_isRealSolution_zero
        (isRealSolution_zero_seriesSolution hkExt_lsc hkExt_nn hkExt_H) huExt_zero_sol) x)
    rwa [UniformSpace.Completion.extension_coe hw_lip.uniformContinuous x, huExt_coe x] at hpt

/-- Zero-discount Perron reformulation stated directly for `perronSolution lam ℓ`. -/
theorem isPerronSolution_zero_sub_mul_perronSolution {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) (hℓ_bdd : BddAbove (range ℓ))
    (hH : lam = 0 → HasCriticalDecaySeq ℓ) :
    LowerSemicontinuous (fun x ↦ ℓ x - lam * perronSolution lam ℓ x) ∧
      IsGLB (range fun x ↦ ℓ x - lam * perronSolution lam ℓ x) 0 ∧
      IsPerronSolution 0 (fun x ↦ ℓ x - lam * perronSolution lam ℓ x) (perronSolution lam ℓ) :=
  isPerronSolution_zero_sub_mul hlam hℓ_lsc hℓ_glb hℓ_bdd
    (isPerronSolution_perronSolution_of_nonneg hlam hℓ_lsc hℓ_glb hH)
end CompletionExtension

section PointwiseLeftConvergence
variable {X : Type*} [MetricSpace X]

/-! ### Proposition 5.8: Pointwise left-hand convergence `lam → α⁻` on arbitrary metric spaces -/

private lemma continuous_discountProd (γ : ℕ → X) (m : ℕ) :
    Continuous (fun lam : ℝ ↦ discountProd lam γ m) := by
  induction m with
  | zero => simp only [discountProd_zero]; exact continuous_const
  | succ m ih =>
    simp only [discountProd_succ]
    exact ih.mul (continuous_const.add (continuous_id.mul continuous_const))
private lemma continuousAt_laxStepCost {α : ℝ} (hα : 0 ≤ α) (ℓ u : X → ℝ) (n : ℕ) (γ : ℕ → X) :
    ContinuousAt (fun lam : ℝ ↦ laxStepCost lam ℓ u n γ) α := by
  have hsum : ContinuousAt (fun lam : ℝ ↦
      ∑ j ∈ Finset.range n, ℓ (γ j) * dist (γ j) (γ (j + 1)) / discountProd lam γ (j + 1)) α := by
    induction n with
    | zero => simp only [Finset.sum_range_zero]; exact continuousAt_const
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (continuousAt_const.div (continuous_discountProd γ (m + 1)).continuousAt
        (discountProd_pos hα γ (m + 1)).ne')
  simp only [laxStepCost_def]
  exact (continuousAt_const.div (continuous_discountProd γ n).continuousAt
    (discountProd_pos hα γ n).ne').add hsum
private lemma perronSolution_eq_laxOleinikInfty_two_div {α lam : ℝ} (hα : 0 < α)
    (hlam : α / 2 ≤ lam) {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ_glb : IsGLB (range ℓ) 0) :
    perronSolution lam ℓ = laxOleinikInfty lam ℓ (fun y ↦ 2 * ℓ y / α) := by
  have hlam_pos : 0 < lam := (half_pos hα).trans_le hlam
  have hℓ0 (y : X) : 0 ≤ ℓ y := hℓ_glb.1 (mem_range_self y)
  let U : X → ℝ := fun y ↦ 2 * ℓ y / α
  have hU_glb : IsGLB (range U) 0 := by
    refine ⟨fun _ ⟨y, hy⟩ ↦ hy ▸ div_nonneg (mul_nonneg zero_le_two (hℓ0 y)) hα.le, fun b hb ↦ ?_⟩
    have hlb : α * b / 2 ∈ lowerBounds (range ℓ) := fun _ ⟨y, hy⟩ ↦ hy ▸ by
      have hy' := hb (mem_range_self y); dsimp [U] at hy'
      exact (div_le_iff₀ zero_lt_two).2 (by linarith [(le_div_iff₀ hα).1 hy'])
    exact nonpos_of_mul_nonpos_right (by linarith [(div_le_iff₀ zero_lt_two).1 (hℓ_glb.2 hlb)]) hα
  have hu_P := isPerronSolution_perronSolution_of_pos hlam_pos hℓ_lsc hℓ_glb
  refine le_antisymm ?_ (le_perronSolution_of_isRealSubsolution_of_pos hlam_pos hℓ0
    (isRealSubsolution_laxOleinikInfty_of_isGLB hlam_pos.le hℓ0 hU_glb))
  refine le_laxOleinikInfty_of_isRealSubsolution_of_le hlam_pos.le hℓ0 hu_P.isRealSubsolution
    fun y ↦ (le_div_of_isRealSubsolution hlam_pos hℓ0 hu_P.isRealSubsolution y).trans
      ((div_le_div_of_nonneg_left (hℓ0 y) (half_pos hα) hlam).trans_eq (by ring))

/-- Pointwise left-hand continuity in the discount factor: on any metric space `X`, for lower
semicontinuous `ℓ : X → ℝ` with `IsGLB (range ℓ) 0`, `α > 0`, and `x : X`,
`perronSolution lam ℓ x → perronSolution α ℓ x` along `𝓝[<] α`. -/
theorem tendsto_perronSolution_nhdsLT {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ_glb : IsGLB (range ℓ) 0) {α : ℝ} (hα : 0 < α) (x : X) :
    Tendsto (fun lam : ℝ ↦ perronSolution lam ℓ x) (𝓝[<] α) (𝓝 (perronSolution α ℓ x)) := by
  have hℓ0 (y : X) : 0 ≤ ℓ y := hℓ_glb.1 (mem_range_self y)
  let U : X → ℝ := fun y ↦ 2 * ℓ y / α
  have hU0 (y : X) : 0 ≤ U y := div_nonneg (mul_nonneg zero_le_two (hℓ0 y)) hα.le
  have hα_U : perronSolution α ℓ x = laxOleinikInfty α ℓ U x :=
    congrFun (perronSolution_eq_laxOleinikInfty_two_div hα (half_le_self hα.le) hℓ_lsc hℓ_glb) x
  rw [Metric.tendsto_nhds]; intro ε hε
  have hiter_lim := hα_U ▸ tendsto_iterate_laxOleinik hα.le hℓ0 hU0 x
  obtain ⟨k, hk⟩ := (hiter_lim.eventually
    (gt_mem_nhds (lt_add_of_pos_right (perronSolution α ℓ x) (half_pos hε)))).exists
  rw [iterate_laxOleinik_eq_iInf hα.le hℓ0 hU0 k x] at hk
  have : Nonempty {γ : ℕ → X // γ 0 = x} := ⟨⟨fun _ ↦ x, rfl⟩⟩
  have hbdd_cost : BddBelow (range fun γ : {γ : ℕ → X // γ 0 = x} ↦ laxStepCost α ℓ U k γ.1) :=
    ⟨0, fun _ ⟨γ, hγ⟩ ↦ hγ ▸ by
      dsimp only; rw [laxStepCost_def]
      exact add_nonneg (div_nonneg (hU0 _) (discountProd_pos hα.le γ.1 k).le)
        (Finset.sum_nonneg fun j _ ↦
          div_nonneg (mul_nonneg (hℓ0 _) dist_nonneg) (discountProd_pos hα.le γ.1 (j + 1)).le)⟩
  obtain ⟨γ, hγ_lt⟩ := (ciInf_lt_iff hbdd_cost).1 hk
  have hcont_ev : ∀ᶠ lam in 𝓝[<] α, laxStepCost lam ℓ U k γ.1 < perronSolution α ℓ x + ε :=
    nhdsWithin_le_nhds ((continuousAt_laxStepCost hα.le ℓ U k γ.1).eventually
      (gt_mem_nhds (by linarith [hγ_lt, half_lt_self hε])))
  filter_upwards [Ioo_mem_nhdsLT (half_lt_self hα), hcont_ev] with lam ⟨hlam_gt, hlam_lt⟩ hcost_lt
  have hlam_pos : 0 < lam := (half_pos hα).trans hlam_gt
  have hlo := perronSolution_antitone_pos hlam_pos hlam_lt.le hℓ_lsc hℓ_glb x
  have hhi : perronSolution lam ℓ x < perronSolution α ℓ x + ε :=
    (congrFun (perronSolution_eq_laxOleinikInfty_two_div hα hlam_gt.le hℓ_lsc hℓ_glb) x).symm ▸
      (laxOleinikInfty_le_laxStepCost hlam_pos.le hℓ0 hU0 k γ.2).trans_lt hcost_lt
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlo)]; linarith

/-- Pointwise left-hand convergence along `𝓝[<] α` for any family `u` of Perron solutions near
`α⁻`. -/
theorem tendsto_isPerronSolution_nhdsLT {ℓ : X → ℝ} {u : ℝ → X → ℝ} {uα : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) {α : ℝ} (hα : 0 < α)
    (hu : ∀ᶠ lam in 𝓝[<] α, IsPerronSolution lam ℓ (u lam)) (huα : IsPerronSolution α ℓ uα)
    (x : X) : Tendsto (fun lam : ℝ ↦ u lam x) (𝓝[<] α) (𝓝 (uα x)) := by
  rw [congrFun (huα.unique (isPerronSolution_perronSolution_of_pos hα hℓ_lsc hℓ_glb)) x]
  refine (tendsto_perronSolution_nhdsLT hℓ_lsc hℓ_glb hα x).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hα, hu] with lam ⟨hlam_pos, _⟩ hP
  exact congrFun ((isPerronSolution_perronSolution_of_pos hlam_pos hℓ_lsc hℓ_glb).unique hP) x
end PointwiseLeftConvergence

section UniformDiscountConvergence
variable {X : Type*} [MetricSpace X]

/-! ### Corollary 5.6: Uniform discount convergence on bounded and compact metric spaces -/

/-- On a bounded metric space, `perronSolution lam ℓ` converges uniformly to `perronSolution 0 ℓ`
along `𝓝[≥] 0`. -/
theorem tendstoUniformly_perronSolution_nhdsGE_zero (hbdd : Bornology.IsBounded (univ : Set X))
    {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0)
    (hℓ_bdd : BddAbove (range ℓ)) :
    TendstoUniformly (fun lam : ℝ ↦ perronSolution lam ℓ) (perronSolution 0 ℓ) (𝓝[≥] 0) := by
  have hH : HasCriticalDecaySeq ℓ := hasCriticalDecaySeq_of_isBounded hbdd hℓ_glb
  have hℓ0 (x : X) : 0 ≤ ℓ x := hℓ_glb.1 (mem_range_self x)
  have ⟨M₀, hM₀⟩ := hℓ_bdd; let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have hℓ_le (x : X) : ℓ x ≤ M := (hM₀ (mem_range_self x)).trans (le_max_left M₀ 0)
  let D : ℝ := Metric.diam (univ : Set X); have hD : 0 ≤ D := Metric.diam_nonneg
  let ℓSeq : ℝ → X → ℝ := fun lam x ↦ ℓ x - lam * perronSolution lam ℓ x
  have hu0 := isPerronSolution_perronSolution_of_isBounded hbdd le_rfl hℓ_lsc hℓ_glb
  have hev : ∀ᶠ lam in 𝓝[≥] (0 : ℝ), LowerSemicontinuous (ℓSeq lam) ∧
      IsGLB (range (ℓSeq lam)) 0 ∧ IsPerronSolution 0 (ℓSeq lam) (perronSolution lam ℓ) := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact isPerronSolution_zero_sub_mul_perronSolution hlam hℓ_lsc hℓ_glb hℓ_bdd fun _ ↦ hH
  have hunif : TendstoUniformly ℓSeq ℓ (𝓝[≥] 0) := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε; let δ : ℝ := ε / (M * D + 1)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < δ from div_pos hε (by positivity)))] with
      lam hlam0 hlamδ x
    have hP := isPerronSolution_perronSolution_of_isBounded hbdd hlam0 hℓ_lsc hℓ_glb
    have hu_le : perronSolution lam ℓ x ≤ M * D + 1 :=
      ((le_mul_diam_of_isRealSubsolution hbdd hℓ0 hP.isRealSubsolution x).trans
        (mul_le_mul_of_nonneg_right (hℓ_le x) hD)).trans (le_add_of_nonneg_right zero_le_one)
    rw [Real.dist_eq, show ℓ x - ℓSeq lam x = lam * perronSolution lam ℓ x by dsimp [ℓSeq]; ring,
      abs_of_nonneg (mul_nonneg hlam0 (hP.nonneg x))]
    exact (mul_le_mul_of_nonneg_left hu_le hlam0).trans_lt
      ((mul_lt_mul_of_pos_right hlamδ (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by positivity)))
  exact tendstoUniformly_perronSolution_of_filter hbdd le_rfl hℓ_lsc hℓ_glb hℓ_bdd hu0 hev hunif

/-- On a bounded metric space, `perronSolution lam ℓ` converges uniformly to `perronSolution 0 ℓ`
along `𝓝[>] 0`. -/
theorem tendstoUniformly_perronSolution_nhdsGT_zero (hbdd : Bornology.IsBounded (univ : Set X))
    {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0)
    (hℓ_bdd : BddAbove (range ℓ)) :
    TendstoUniformly (fun lam : ℝ ↦ perronSolution lam ℓ) (perronSolution 0 ℓ) (𝓝[>] 0) :=
  fun u hu ↦ nhdsWithin_mono 0 Ioi_subset_Ici_self
    (tendstoUniformly_perronSolution_nhdsGE_zero hbdd hℓ_lsc hℓ_glb hℓ_bdd u hu)

/-- On a compact metric space, for bounded-above lower semicontinuous `ℓ : X → ℝ` with
`IsGLB (range ℓ) 0` and any `α > 0`, `perronSolution lam ℓ` converges uniformly to
`perronSolution α ℓ` along `𝓝 α`. -/
theorem tendstoUniformly_perronSolution_nhds_of_compact [CompactSpace X] {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) (hℓ_bdd : BddAbove (range ℓ))
    {α : ℝ} (hα : 0 < α) :
    TendstoUniformly (fun lam : ℝ ↦ perronSolution lam ℓ) (perronSolution α ℓ) (𝓝 α) := by
  have hbdd : Bornology.IsBounded (univ : Set X) := isCompact_univ.isBounded
  have hℓ0 (x : X) : 0 ≤ ℓ x := hℓ_glb.1 (mem_range_self x)
  have ⟨M₀, hM₀⟩ := hℓ_bdd; let M : ℝ := max M₀ 0; have hM : 0 ≤ M := le_max_right M₀ 0
  have hℓ_le (x : X) : ℓ x ≤ M := (hM₀ (mem_range_self x)).trans (le_max_left M₀ 0)
  let D : ℝ := Metric.diam (univ : Set X); have hD : 0 ≤ D := Metric.diam_nonneg
  have huα_P := isPerronSolution_perronSolution_of_pos hα hℓ_lsc hℓ_glb
  have hlip_of_pos {lam : ℝ} (hlam : 0 < lam) : LipschitzWith M.toNNReal (perronSolution lam ℓ) :=
    lipschitzWith_of_isRealSubsolution hℓ_le
      (isPerronSolution_perronSolution_of_pos hlam hℓ_lsc hℓ_glb).isRealSubsolution
  have hleft : TendstoUniformly (fun lam : ℝ ↦ perronSolution lam ℓ)
      (perronSolution α ℓ) (𝓝[<] α) := by
    refine tendstoUniformly_of_lipschitzWith_of_tendsto M.toNNReal ?_
      (tendsto_perronSolution_nhdsLT hℓ_lsc hℓ_glb hα)
    filter_upwards [Ioo_mem_nhdsLT (half_lt_self hα)] with lam ⟨hlam_gt, _⟩
    exact hlip_of_pos ((half_pos hα).trans hlam_gt)
  let S : X → Set ℝ := fun x ↦ (fun lam : ℝ ↦ perronSolution lam ℓ x) '' Ioo α (2 * α)
  have hS_ne (x : X) : (S x).Nonempty := ⟨_, 3 * α / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hS_bdd (x : X) : BddAbove (S x) := ⟨perronSolution α ℓ x, fun _ ⟨lam, ⟨hgt, _⟩, h⟩ ↦
    h ▸ perronSolution_antitone_pos hα hgt.le hℓ_lsc hℓ_glb x⟩
  let vR : X → ℝ := fun x ↦ sSup (S x)
  have hvR_pt : ∀ x : X, Tendsto (fun lam : ℝ ↦ perronSolution lam ℓ x) (𝓝[>] α) (𝓝 (vR x)) := by
    intro x; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨_, ⟨lam₀, ⟨hlam₀_gt, hlam₀_lt⟩, rfl⟩, hgt⟩ :=
      (lt_csSup_iff (hS_bdd x) (hS_ne x)).1 (sub_lt_self (vR x) hε)
    filter_upwards [Ioo_mem_nhdsGT hlam₀_gt] with lam ⟨hlam_gt, hlam_lt⟩
    have hle_vR : perronSolution lam ℓ x ≤ vR x :=
      le_csSup (hS_bdd x) ⟨lam, ⟨hlam_gt, hlam_lt.trans hlam₀_lt⟩, rfl⟩
    have hge_lam₀ := perronSolution_antitone_pos (hα.trans hlam_gt) hlam_lt.le hℓ_lsc hℓ_glb x
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle_vR)]; linarith
  have hlip_ev : ∀ᶠ lam in 𝓝[>] α, LipschitzWith M.toNNReal (perronSolution lam ℓ) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_two_mul_self hα)] with lam ⟨hlam_gt, _⟩
    exact hlip_of_pos (hα.trans hlam_gt)
  have hvR_unif := tendstoUniformly_of_lipschitzWith_of_tendsto M.toNNReal hlip_ev hvR_pt
  have : (𝓝[>] α).NeBot := inferInstance
  have hvR_lip := lipschitzWith_of_tendsto hlip_ev hvR_pt
  have hvR_nn (x : X) : 0 ≤ vR x :=
    ge_of_tendsto (hvR_pt x) (Eventually.of_forall fun lam ↦ perronSolution_nonneg lam ℓ x)
  have hvR_le_MD (x : X) : vR x ≤ M * D :=
    (csSup_le (hS_ne x) fun _ ⟨lam, ⟨hlam_gt, _⟩, h⟩ ↦
      h ▸ perronSolution_antitone_pos hα hlam_gt.le hℓ_lsc hℓ_glb x).trans
      ((le_mul_diam_of_isRealSubsolution hbdd hℓ0 huα_P.isRealSubsolution x).trans
        (mul_le_mul_of_nonneg_right (hℓ_le x) hD))
  let ℓSeq : ℝ → X → ℝ := fun lam x ↦ ℓ x - lam * perronSolution lam ℓ x
  let k : X → ℝ := fun x ↦ ℓ x - α * vR x
  have hk_lsc : LowerSemicontinuous k :=
    hℓ_lsc.add (continuous_const.mul hvR_lip.continuous).neg.lowerSemicontinuous
  have hk_bdd : BddAbove (range k) := ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ by
    dsimp [k]; linarith [hℓ_le x, mul_nonneg hα.le (hvR_nn x)]⟩
  have hk_unif : TendstoUniformly ℓSeq k (𝓝[>] α) := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    let δ₁ : ℝ := (ε / 2) / (2 * α + 1); have hδ₁ : 0 < δ₁ := div_pos (half_pos hε) (by positivity)
    let δ₂ : ℝ := (ε / 2) / (M * D + 1); have hδ₂ : 0 < δ₂ := div_pos (half_pos hε) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (lt_two_mul_self hα),
      Ioo_mem_nhdsGT (lt_add_of_pos_right α hδ₂),
      (Metric.tendstoUniformly_iff.1 hvR_unif) δ₁ hδ₁] with
      lam ⟨hlam_gt, hlam_2α⟩ ⟨_, hlam_δ₂⟩ hδ₁x x
    rw [Real.dist_eq, show k x - ℓSeq lam x =
      lam * (perronSolution lam ℓ x - vR x) + (lam - α) * vR x by dsimp [k, ℓSeq]; ring]
    have hvx := hδ₁x x; rw [Real.dist_eq, abs_sub_comm] at hvx
    have h1 : |lam * (perronSolution lam ℓ x - vR x)| < ε / 2 := by
      rw [abs_mul, abs_of_pos (hα.trans hlam_gt)]
      exact (mul_le_mul hlam_2α.le hvx.le (abs_nonneg _) (by positivity)).trans_lt
        ((mul_lt_mul_of_pos_right (lt_add_one _) hδ₁).trans_eq (mul_div_cancel₀ _ (by positivity)))
    have h2 : |(lam - α) * vR x| < ε / 2 := by
      rw [abs_mul, abs_of_pos (sub_pos.2 hlam_gt), abs_of_nonneg (hvR_nn x)]
      exact (mul_le_mul_of_nonneg_left ((hvR_le_MD x).trans (le_add_of_nonneg_right zero_le_one))
        (sub_pos.2 hlam_gt).le).trans_lt ((mul_lt_mul_of_pos_right (by linarith)
          (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity)))
    linarith [abs_add_le (lam * (perronSolution lam ℓ x - vR x)) ((lam - α) * vR x)]
  have hev_zero : ∀ᶠ lam in 𝓝[>] α, LowerSemicontinuous (ℓSeq lam) ∧
      IsGLB (range (ℓSeq lam)) 0 ∧ IsPerronSolution 0 (ℓSeq lam) (perronSolution lam ℓ) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam_gt : α < lam)
    exact isPerronSolution_zero_sub_mul (hα.trans hlam_gt).le hℓ_lsc hℓ_glb hℓ_bdd
      (isPerronSolution_perronSolution_of_pos (hα.trans hlam_gt) hℓ_lsc hℓ_glb)
  have hk_glb : IsGLB (range k) 0 := by
    refine ⟨fun _ ⟨x, hx⟩ ↦ hx ▸ ge_of_tendsto (hk_unif.tendsto_at x)
      (by filter_upwards [hev_zero] with lam hlam; exact hlam.2.1.1 (mem_range_self x)),
      fun b hb ↦ ?_⟩
    by_contra! hb_pos
    obtain ⟨lam, ⟨_, hglb_lam, _⟩, hclose⟩ :=
      (hev_zero.and ((Metric.tendstoUniformly_iff.1 hk_unif) (b / 2) (half_pos hb_pos))).exists
    have hlb : b / 2 ∈ lowerBounds (range (ℓSeq lam)) := fun _ ⟨x, hx'⟩ ↦ hx' ▸ by
      have hx := hclose x; rw [Real.dist_eq] at hx
      linarith [hb (mem_range_self x), (abs_lt.1 hx).2]
    linarith [hglb_lam.2 hlb]
  have hw_P := isPerronSolution_perronSolution_of_isBounded hbdd le_rfl hk_lsc hk_glb
  have hw_unif := tendstoUniformly_perronSolution_of_filter hbdd le_rfl hk_lsc hk_glb hk_bdd hw_P
    hev_zero hk_unif
  have hvR_eq_w : vR = perronSolution 0 k :=
    funext fun x ↦ tendsto_nhds_unique (hvR_pt x) (hw_unif.tendsto_at x)
  have hvR_α_sol : IsRealSolution α ℓ vR := by
    obtain ⟨hvR_lsc, hvR_glb, hvR_eq0⟩ :=
      isRealSolution_iff_eq.1 (hvR_eq_w.symm ▸ hw_P.isRealSolution)
    refine isRealSolution_iff_eq.2 ⟨hvR_lsc, hvR_glb, fun x ↦ ?_⟩
    have h0 := hvR_eq0 x; simp only [zero_mul, ENNReal.ofReal_zero, zero_add] at h0
    rw [h0, ← ENNReal.ofReal_add (mul_nonneg hα.le (hvR_nn x)) (hk_glb.1 (mem_range_self x))]
    congr 1; dsimp [k]; ring
  have hright : TendstoUniformly (fun lam : ℝ ↦ perronSolution lam ℓ)
      (perronSolution α ℓ) (𝓝[>] α) :=
    (isRealSolution_eq_of_isRealSolution_compact hα hℓ_bdd hvR_α_sol huα_P.isRealSolution) ▸
      hvR_unif
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [eventually_nhdsWithin_iff.1 ((Metric.tendstoUniformly_iff.1 hleft) ε hε),
    eventually_nhdsWithin_iff.1 ((Metric.tendstoUniformly_iff.1 hright) ε hε)] with
    lam hlam₁ hlam₂ x
  rcases lt_trichotomy lam α with hlt | rfl | hgt
  exacts [hlam₁ hlt x, by simpa using hε, hlam₂ hgt x]
end UniformDiscountConvergence

end Papers.arxiv_2410_00530
