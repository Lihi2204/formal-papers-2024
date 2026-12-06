module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2410_00530.SeriesSolution

import Papers.arxiv_2410_00530.Variational

/-!
# Global-Slope Integration Formula, Comparison, and Extended-Data Uniqueness

This module formalizes the lower semicontinuous envelope on topological spaces, existence of
extended-nonnegative solutions to the undiscounted global Eikonal equation for data admitting `+∞`,
the global-slope path-series integration formula recovering lower semicontinuous functions on
complete metric spaces, global-slope comparison and determination up to additive constants, and
unique solvability for extended-nonnegative data, following Section 6.2 of Lê and Tapia-García
(`arXiv:2410.00530v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.00530».lscEnvelopeENN`, `Papers.«arxiv-2410.00530».lscEnvelope`: lower
  semicontinuous envelopes `x ↦ liminf f (𝓝 x)` for `X → ℝ≥0∞` and `X → EReal`, with
  `lowerSemicontinuous_lscEnvelopeENN`, `iInf_lscEnvelopeENN_eq`, and
  `lscEnvelopeENN_eq_on_ne_top`.
- `Papers.«arxiv-2410.00530».isSolutionENN_zero_lscEnvelopeENN_seriesSolutionENN`: lower
  semicontinuous envelope of `seriesSolutionENN ℓ` solves `IsSolutionENN 0 ℓ` under `(H₀)`.
- `Papers.«arxiv-2410.00530».slopeIntegralENN`, `Papers.«arxiv-2410.00530».slopeIntegral`,
  `Papers.«arxiv-2410.00530».lscEnvelopeENN_slopeIntegralENN_eq`,
  `Papers.«arxiv-2410.00530».coe_lscEnvelopeENN_slopeIntegral_eq`: global-slope integration formula
  recovering proper lower semicontinuous functions on complete metric spaces.
- `Papers.«arxiv-2410.00530».sub_iInf_le_sub_iInf_of_globalSlope_le`,
  `Papers.«arxiv-2410.00530».globalSlope_eq_iff_eq_add_const`,
  `Papers.«arxiv-2410.00530».existsUnique_isSolutionENN_zero`: global-slope determination and
  unique solvability for extended-nonnegative data on complete metric spaces.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`):
- Section 6.2 (`\label{subsec: integration}`): lsc envelope remarks (lines 1891–1895),
  Proposition 6.9 (`\label{thm: ell infty}`, lines 1899–1960), Theorem 6.10
  (`\label{corol.recovering}`, lines 1962–2049), Corollary 6.13 (`\label{corol.deter.global}`,
  lines 2072–2086), and Corollary 6.14 (`\label{corol.unique.improve}`, lines 2094–2096).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section PrivateHelpers

private lemma ennreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + (∑' n, f (n + k)) = ∑' n, f n :=
  ((CompleteLattice.summable (f := fun n ↦ f (n + k))).hasSum.sum_range_add).tsum_eq.symm

private lemma edist_le_sum_Ico {X : Type*} [MetricSpace X] (γ : ℕ → X) {a b : ℕ} (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ ∑ j ∈ Finset.Ico a b, edist (γ j) (γ (j + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
    exact (edist_triangle _ _ _).trans (add_le_add (ih (Nat.le_add_right a d)) le_rfl)

private lemma lowerSemicontinuous_coe_ennreal {X : Type*} [TopologicalSpace X] {u : X → ℝ≥0∞}
    (hu : LowerSemicontinuous u) : LowerSemicontinuous (fun y ↦ (u y : EReal)) := by
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  induction a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe_ennreal _
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    by_cases hr : r < 0
    · exact Eventually.of_forall fun y ↦
        (EReal.coe_lt_coe_iff.2 hr).trans_le (EReal.coe_ennreal_nonneg (u y))
    · push Not at hr
      have hr' : (ENNReal.ofReal r : EReal) = (r : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
      have ha' : ENNReal.ofReal r < u x := by
        rwa [← hr', EReal.coe_ennreal_lt_coe_ennreal_iff] at ha
      filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x))
        (ENNReal.ofReal r) ha'] with y hy
      rwa [← hr', EReal.coe_ennreal_lt_coe_ennreal_iff]

private lemma lowerSemicontinuous_add_coe_real {X : Type*} [TopologicalSpace X] {u : X → EReal}
    (hu : LowerSemicontinuous u) (c : ℝ) :
    LowerSemicontinuous (fun y ↦ u y + (c : EReal)) := by
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  induction a using EReal.rec with
  | bot =>
    have hux_bot : ⊥ < u x := by
      by_contra! hb; rw [le_bot_iff.1 hb, EReal.bot_add] at ha; exact not_lt_bot ha
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x)) ⊥ hux_bot]
      with y hy
    by_contra! hbot; rw [le_bot_iff, EReal.add_eq_bot_iff] at hbot
    exact hbot.elim hy.ne' (EReal.coe_ne_bot c)
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    have ha' : ((r - c : ℝ) : EReal) < u x := by
      induction hux : u x using EReal.rec with
      | bot => rw [hux, EReal.bot_add] at ha; exact absurd ha not_lt_bot
      | top => exact EReal.coe_lt_top _
      | coe s =>
        rw [hux, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
        exact EReal.coe_lt_coe_iff.2 (by linarith)
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x)) _ ha'] with y hy
    induction huy : u y using EReal.rec with
    | bot => rw [huy] at hy; exact absurd hy not_lt_bot
    | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]; exact EReal.coe_lt_top _
    | coe s =>
      rw [huy, EReal.coe_lt_coe_iff] at hy
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

end PrivateHelpers

section LscEnvelope

variable {X : Type*} [TopologicalSpace X]

/-! ### Lower semicontinuous envelope -/

/-- Lower semicontinuous envelope of `f : X → ℝ≥0∞` at `x : X`, defined as `liminf f (𝓝 x)`. -/
noncomputable def lscEnvelopeENN (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ := liminf f (𝓝 x)

theorem lscEnvelopeENN_def (f : X → ℝ≥0∞) (x : X) : lscEnvelopeENN f x = liminf f (𝓝 x) := by rfl

/-- Lower semicontinuous envelope of `f : X → EReal` at `x : X`, defined as `liminf f (𝓝 x)`. -/
noncomputable def lscEnvelope (f : X → EReal) (x : X) : EReal := liminf f (𝓝 x)

theorem lscEnvelope_def (f : X → EReal) (x : X) : lscEnvelope f x = liminf f (𝓝 x) := by rfl

private lemma liminf_nhds_le_self {γ : Type*} [CompleteLinearOrder γ] (f : X → γ) (x : X) :
    liminf f (𝓝 x) ≤ f x := by
  rw [liminf_eq]; exact sSup_le fun _ ha ↦ ha.self_of_nhds

private lemma liminf_nhds_mono {γ : Type*} [CompleteLinearOrder γ] {f g : X → γ}
    (h : ∀ y, f y ≤ g y) (x : X) : liminf f (𝓝 x) ≤ liminf g (𝓝 x) := by
  rw [liminf_eq, liminf_eq]; exact sSup_le_sSup fun _ ha ↦ ha.mono fun y hy ↦ hy.trans (h y)

private lemma lowerSemicontinuous_liminf_nhds {γ : Type*} [CompleteLinearOrder γ] (f : X → γ) :
    LowerSemicontinuous (fun x ↦ liminf f (𝓝 x)) := by
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  rw [liminf_eq, lt_sSup_iff] at ha; obtain ⟨c, hc, hac⟩ := ha
  filter_upwards [eventually_eventually_nhds.2 hc] with y hy
  exact hac.trans_le (by rw [liminf_eq]; exact le_sSup hy)

private lemma liminf_nhds_eq_on_ne_top {γ : Type*} [CompleteLinearOrder γ] {f : X → γ}
    (hf : LowerSemicontinuousOn f {x | f x ≠ ⊤}) {x : X} (hx : f x ≠ ⊤) :
    liminf f (𝓝 x) = f x := by
  refine le_antisymm (liminf_nhds_le_self f x) (lowerSemicontinuousAt_iff_le_liminf.1 ?_)
  rw [lowerSemicontinuousAt_iff]; intro a ha
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((lowerSemicontinuousWithinAt_iff.1 (hf x hx)) a ha)
  filter_upwards [hU] with y hy
  exact if hy_top : f y = ⊤ then hy_top ▸ ha.trans_le le_top else hsub ⟨hy, hy_top⟩

/-- The lower semicontinuous envelope minorizes `f` pointwise. -/
theorem lscEnvelopeENN_le_self (f : X → ℝ≥0∞) (x : X) : lscEnvelopeENN f x ≤ f x :=
  liminf_nhds_le_self f x

/-- The `EReal` lower semicontinuous envelope minorizes `f` pointwise. -/
theorem lscEnvelope_le_self (f : X → EReal) (x : X) : lscEnvelope f x ≤ f x :=
  liminf_nhds_le_self f x

/-- Pointwise monotonicity of `lscEnvelopeENN`. -/
theorem lscEnvelopeENN_mono {f g : X → ℝ≥0∞} (h : ∀ y, f y ≤ g y) (x : X) :
    lscEnvelopeENN f x ≤ lscEnvelopeENN g x := liminf_nhds_mono h x

/-- Pointwise monotonicity of `lscEnvelope`. -/
theorem lscEnvelope_mono {f g : X → EReal} (h : ∀ y, f y ≤ g y) (x : X) :
    lscEnvelope f x ≤ lscEnvelope g x := liminf_nhds_mono h x

/-- `lscEnvelopeENN f` is lower semicontinuous for every `f : X → ℝ≥0∞`. -/
theorem lowerSemicontinuous_lscEnvelopeENN (f : X → ℝ≥0∞) :
    LowerSemicontinuous (lscEnvelopeENN f) := lowerSemicontinuous_liminf_nhds f

/-- `lscEnvelope f` is lower semicontinuous for every `f : X → EReal`. -/
theorem lowerSemicontinuous_lscEnvelope (f : X → EReal) :
    LowerSemicontinuous (lscEnvelope f) := lowerSemicontinuous_liminf_nhds f

/-- A lower semicontinuous `f : X → ℝ≥0∞` equals its lower semicontinuous envelope. -/
theorem lscEnvelopeENN_eq_self_of_lowerSemicontinuous {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    lscEnvelopeENN f = f :=
  funext fun x ↦ le_antisymm (lscEnvelopeENN_le_self f x) (hf.le_liminf x)

/-- A lower semicontinuous `f : X → EReal` equals its lower semicontinuous envelope. -/
theorem lscEnvelope_eq_self_of_lowerSemicontinuous {f : X → EReal} (hf : LowerSemicontinuous f) :
    lscEnvelope f = f := funext fun x ↦ le_antisymm (lscEnvelope_le_self f x) (hf.le_liminf x)

/-- Taking `lscEnvelopeENN` preserves the global infimum on `X → ℝ≥0∞`. -/
theorem iInf_lscEnvelopeENN_eq (f : X → ℝ≥0∞) : (⨅ x, lscEnvelopeENN f x) = ⨅ x, f x :=
  le_antisymm (iInf_mono (lscEnvelopeENN_le_self f)) <| le_iInf fun x ↦ by
    rw [lscEnvelopeENN_def, liminf_eq]; exact le_sSup (Eventually.of_forall fun y ↦ iInf_le f y)

/-- Taking `lscEnvelope` preserves the global infimum on `X → EReal`. -/
theorem iInf_lscEnvelope_eq (f : X → EReal) : (⨅ x, lscEnvelope f x) = ⨅ x, f x :=
  le_antisymm (iInf_mono (lscEnvelope_le_self f)) <| le_iInf fun x ↦ by
    rw [lscEnvelope_def, liminf_eq]; exact le_sSup (Eventually.of_forall fun y ↦ iInf_le f y)

/-- If `f : X → ℝ≥0∞` is lower semicontinuous on `{x | f x ≠ ⊤}`, then `lscEnvelopeENN f = f`
there. -/
theorem lscEnvelopeENN_eq_on_ne_top {f : X → ℝ≥0∞} (hf : LowerSemicontinuousOn f {x | f x ≠ ⊤}) :
    ∀ x, f x ≠ ⊤ → lscEnvelopeENN f x = f x := fun _ hx ↦ liminf_nhds_eq_on_ne_top hf hx

/-- If `f : X → EReal` is lower semicontinuous on `{x | f x ≠ ⊤}`, then `lscEnvelope f = f`
there. -/
theorem lscEnvelope_eq_on_ne_top {f : X → EReal} (hf : LowerSemicontinuousOn f {x | f x ≠ ⊤}) :
    ∀ x, f x ≠ ⊤ → lscEnvelope f x = f x := fun _ hx ↦ liminf_nhds_eq_on_ne_top hf hx

/-- Coercing `lscEnvelopeENN f` to `EReal` agrees with `lscEnvelope` of `x ↦ (f x : EReal)`. -/
theorem coe_lscEnvelopeENN (f : X → ℝ≥0∞) (x : X) :
    (lscEnvelopeENN f x : EReal) = lscEnvelope (fun y ↦ (f y : EReal)) x := by
  rw [lscEnvelopeENN_def, lscEnvelope_def, liminf_eq, liminf_eq]; refine le_antisymm ?_ ?_
  · have h0 : (0 : EReal) ≤ sSup {a : EReal | ∀ᶠ y in 𝓝 x, a ≤ (f y : EReal)} :=
      le_sSup (Eventually.of_forall fun y ↦ EReal.coe_ennreal_nonneg (f y))
    set E := sSup {a : EReal | ∀ᶠ y in 𝓝 x, a ≤ (f y : EReal)}
    lift E to ℝ≥0∞ using h0 with c hc; rw [EReal.coe_ennreal_le_coe_ennreal_iff]
    exact sSup_le fun b hb ↦ EReal.coe_ennreal_le_coe_ennreal_iff.1
      (hc ▸ le_sSup (hb.mono fun y hy ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 hy))
  · refine sSup_le fun a ha ↦ ?_
    by_cases ha0 : a ≤ 0
    · exact ha0.trans (EReal.coe_ennreal_nonneg _)
    · push Not at ha0; lift a to ℝ≥0∞ using ha0.le with c
      rw [EReal.coe_ennreal_le_coe_ennreal_iff]
      exact le_sSup (ha.mono fun y hy ↦ EReal.coe_ennreal_le_coe_ennreal_iff.1 hy)

end LscEnvelope

section ExtendedDataExistence

variable {X : Type*} [MetricSpace X]

/-! ### Existence of extended-nonnegative solutions for data admitting `+∞` -/

/-- On any metric space, if `ℓ : X → ℝ≥0∞` is lower semicontinuous and satisfies
`HasCriticalDecaySeqENN ℓ`, then `lscEnvelopeENN (seriesSolutionENN ℓ)` solves the undiscounted
global Eikonal equation `IsSolutionENN 0 ℓ`. -/
theorem isSolutionENN_zero_lscEnvelopeENN_seriesSolutionENN {ℓ : X → ℝ≥0∞}
    (hℓ : LowerSemicontinuous ℓ) (hH : HasCriticalDecaySeqENN ℓ) :
    IsSolutionENN 0 ℓ (lscEnvelopeENN (seriesSolutionENN ℓ)) := by
  set uf := seriesSolutionENN ℓ; set u := lscEnvelopeENN uf
  let Xf : Set X := {y : X | ℓ y ≠ ⊤}
  have hsub_uf := isSubsolutionENN_iff.1 (isSubsolutionENN_zero_seriesSolutionENN hH)
  have hℓ_sub_lsc : LowerSemicontinuous (fun y : Xf ↦ (ℓ y.1).toReal) := by
    rw [lowerSemicontinuous_iff]; intro y; rw [lowerSemicontinuousAt_iff]; intro a ha
    by_cases ha0 : a < 0
    · exact Eventually.of_forall fun z ↦ ha0.trans_le ENNReal.toReal_nonneg
    · push Not at ha0
      have ha' : ENNReal.ofReal a < ℓ y.1 := by
        rw [← ENNReal.ofReal_toReal y.2]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).2 ha
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        ((lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hℓ y.1)) _ ha')] with z hz
      rw [← ENNReal.ofReal_toReal z.2] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).1 hz
  have hsol_sub : IsSolution 0 (fun y : Xf ↦ (ℓ y.1).toReal) (uf ∘ Subtype.val) := by
    have h1 := isSolution_zero_seriesSolutionENN hℓ_sub_lsc (fun _ ↦ ENNReal.toReal_nonneg)
      (hasCriticalDecaySeq_subtype_ne_top hH)
    have heq : (fun y : Xf ↦ ENNReal.ofReal (ℓ y.1).toReal) = ℓ ∘ Subtype.val :=
      funext fun y ↦ ENNReal.ofReal_toReal y.2
    have h2 : seriesSolutionENN (ℓ ∘ Subtype.val) = uf ∘ Subtype.val :=
      funext fun y ↦ seriesSolutionENN_subtype_ne_top ℓ y
    rwa [heq, h2] at h1
  have hsol_sub_eq := isSolution_iff_eq.1 hsol_sub
  have hdom_iff (y : X) : uf y ≠ ⊤ ↔ ℓ y ≠ ⊤ := by
    rw [← lt_top_iff_ne_top, ← lt_top_iff_ne_top]; exact seriesSolutionENN_lt_top_iff hH y
  have huf_lsc_on : LowerSemicontinuousOn uf {y : X | uf y ≠ ⊤} := by
    rw [show {y : X | uf y ≠ ⊤} = Xf from Set.ext hdom_iff, lowerSemicontinuousOn_iff]
    intro y hy; rw [lowerSemicontinuousWithinAt_iff]; intro a ha
    have hev :=
      (lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hsol_sub_eq.1 ⟨y, hy⟩)) a ha
    obtain ⟨U, hU, hsubU⟩ := (mem_nhds_subtype Xf ⟨y, hy⟩ _).1 hev
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2
      ⟨U, hU, fun z hz ↦ @hsubU ⟨z, hz.2⟩ hz.1⟩
  have hu_eq_uf {y : X} (hy : ℓ y ≠ ⊤) : u y = uf y :=
    lscEnvelopeENN_eq_on_ne_top huf_lsc_on y ((hdom_iff y).2 hy)
  rw [isSolutionENN_iff_eq]
  refine ⟨lowerSemicontinuous_lscEnvelopeENN uf, (iInf_lscEnvelopeENN_eq uf).trans hsub_uf.1,
    fun x ↦ ?_⟩
  simp only [ENNReal.ofReal_zero, zero_mul, zero_add]
  by_cases hx : ℓ x ≠ ⊤
  · have hux_ne : u x ≠ ⊤ :=
      (lt_of_eq_of_lt (hu_eq_uf hx) (seriesSolutionENN_lt_top_of_ne_top hH hx)).ne
    refine le_antisymm ?_ ?_
    · rw [globalSlopeENN_le_iff_le_add hux_ne]; intro y
      by_cases htop : u y + ℓ x * edist x y = ⊤
      · rw [htop]; exact le_top
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hmul_ne : ℓ x * edist x y ≠ ⊤ := ENNReal.mul_ne_top hx (edist_ne_top x y)
        have hed : Tendsto (fun z ↦ edist x z) (𝓝 y) (𝓝 (edist x y)) :=
          ((continuous_const (y := x)).edist continuous_id).tendsto y
        have hlim : Tendsto (fun z ↦ ℓ x * edist x z) (𝓝 y) (𝓝 (ℓ x * edist x y)) :=
          ENNReal.Tendsto.const_mul hed (Or.inr hx)
        have hev : ∀ᶠ z in 𝓝 y, ℓ x * edist x z < ℓ x * edist x y + ε :=
          hlim.eventually (gt_mem_nhds (ENNReal.lt_add_right hmul_ne (ENNReal.coe_pos.2 hε).ne'))
        have hbound : ∀ᶠ z in 𝓝 y, u x - (ℓ x * edist x y + ε) ≤ uf z := hev.mono fun z hz ↦
          tsub_le_iff_right.2 <| (lscEnvelopeENN_le_self uf x).trans <|
            ((seriesSolutionENN_bellman ℓ x).le.trans
              (iInf_le (fun w ↦ uf w + ℓ x * edist x w) z)).trans (add_le_add le_rfl hz.le)
        have hle_u : u x - (ℓ x * edist x y + ε) ≤ u y := by
          rw [show u y = liminf uf (𝓝 y) from rfl, liminf_eq]; exact le_sSup hbound
        exact (tsub_le_iff_right.1 hle_u).trans_eq (add_assoc _ _ _).symm
    · have hsub_eq : u ∘ (Subtype.val : Xf → X) = uf ∘ Subtype.val := funext fun z ↦ hu_eq_uf z.2
      calc ℓ x = ENNReal.ofReal (ℓ x).toReal := (ENNReal.ofReal_toReal hx).symm
        _ = globalSlopeENN (uf ∘ Subtype.val) (⟨x, hx⟩ : Xf) := by
            simpa using (hsol_sub_eq.2.2 ⟨x, hx⟩).symm
        _ = globalSlopeENN (u ∘ Subtype.val) (⟨x, hx⟩ : Xf) := by rw [hsub_eq]
        _ ≤ globalSlopeENN u x := globalSlopeENN_subtype_le u hx
  · push Not at hx; rw [hx]
    by_cases hux : u x = ⊤
    · exact globalSlopeENN_of_eq_top hux
    · refine eq_top_iff.2 (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
      rcases eq_or_ne r 0 with rfl | hr0
      · exact bot_le
      · classical
        have hr_ne : r ≠ ⊤ := hr.ne_top; set R : ℝ := r.toReal
        have hR : 0 < R := ENNReal.toReal_pos hr0 hr_ne
        let M : ℝ := (4 * R + 2) / 3; have hM_pos : 0 < M := by positivity
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1
          ((lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hℓ x)) (ENNReal.ofReal M)
            (hx ▸ ENNReal.ofReal_lt_top))
        have hδ4_pos : 0 < δ / 4 := by positivity
        have hex_y : ∃ y ∈ Metric.ball x (δ / 4), uf y < u x + ENNReal.ofReal (δ / 4) := by
          by_contra! hall
          have hge : u x + ENNReal.ofReal (δ / 4) ≤ u x := by
            rw [show u x = liminf uf (𝓝 x) from rfl, liminf_eq]
            exact le_sSup (Filter.Eventually.mono (Metric.ball_mem_nhds x hδ4_pos) hall)
          exact (not_le_of_gt
            (ENNReal.lt_add_right hux (ENNReal.ofReal_pos.2 hδ4_pos).ne')) hge
        obtain ⟨y, hy_ball, hy_uf⟩ := hex_y
        have hufy_ne : uf y ≠ ⊤ := (lt_trans hy_uf
          (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hux, ENNReal.ofReal_lt_top⟩)).ne
        have hlt_uf : seriesSolutionENN ℓ y < uf y + ENNReal.ofReal (δ / 4) :=
          ENNReal.lt_add_right hufy_ne (ENNReal.ofReal_pos.2 hδ4_pos).ne'
        rw [seriesSolutionENN_def] at hlt_uf
        obtain ⟨γ, hγ_lt⟩ := iInf_lt_iff.1 hlt_uf
        have hγ := mem_decayPathsENN_iff.1 γ.2
        have hex_out : ∃ n, γ.1 n ∉ Metric.ball x δ :=
          let ⟨n, hn⟩ := (hγ.2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hM_pos))).exists
          ⟨n, fun hm ↦ (not_lt_of_ge hn.le) (hball hm)⟩
        let N := Nat.find hex_out
        have hdist_ge : δ ≤ dist x (γ.1 N) := by
          have hm := Nat.find_spec hex_out; rwa [Metric.mem_ball, dist_comm, not_lt] at hm
        have hγN_ne_x : γ.1 N ≠ x := fun h ↦ by rw [h, dist_self] at hdist_ge; linarith
        have hin : ∀ j < N, ENNReal.ofReal M ≤ ℓ (γ.1 j) := fun j hj ↦
          (hball (not_not.1 (Nat.find_min hex_out hj))).le
        have hpref : ENNReal.ofReal M * edist y (γ.1 N) ≤
            ∑ j ∈ Finset.range N, ℓ (γ.1 j) * edist (γ.1 j) (γ.1 (j + 1)) := by
          calc ENNReal.ofReal M * edist y (γ.1 N)
              = ENNReal.ofReal M * edist (γ.1 0) (γ.1 N) := by rw [hγ.1]
            _ ≤ ENNReal.ofReal M * ∑ j ∈ Finset.Ico 0 N, edist (γ.1 j) (γ.1 (j + 1)) :=
                mul_le_mul_of_nonneg_left (edist_le_sum_Ico γ.1 (Nat.zero_le N)) zero_le
            _ = ∑ j ∈ Finset.range N, ENNReal.ofReal M * edist (γ.1 j) (γ.1 (j + 1)) := by
                rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
            _ ≤ ∑ j ∈ Finset.range N, ℓ (γ.1 j) * edist (γ.1 j) (γ.1 (j + 1)) :=
                Finset.sum_le_sum fun j hj ↦
                  mul_le_mul_of_nonneg_right (hin j (Finset.mem_range.1 hj)) zero_le
        have htail : u (γ.1 N) ≤
            ∑' k, ℓ (γ.1 (k + N)) * edist (γ.1 (k + N)) (γ.1 (k + N + 1)) := by
          refine (lscEnvelopeENN_le_self uf (γ.1 N)).trans ?_
          simpa only [uf, Nat.add_right_comm] using
            seriesSolutionENN_le_tsum (decayPathsENN_shift γ.2 N)
        have hcomb : ENNReal.ofReal M * edist y (γ.1 N) + u (γ.1 N) <
            u x + ENNReal.ofReal (δ / 2) := by
          calc ENNReal.ofReal M * edist y (γ.1 N) + u (γ.1 N)
              ≤ (∑ j ∈ Finset.range N, ℓ (γ.1 j) * edist (γ.1 j) (γ.1 (j + 1))) +
                  ∑' k, ℓ (γ.1 (k + N)) * edist (γ.1 (k + N)) (γ.1 (k + N + 1)) :=
                add_le_add hpref htail
            _ = ∑' n, ℓ (γ.1 n) * edist (γ.1 n) (γ.1 (n + 1)) :=
                ennreal_sum_add_tsum_nat_add _ N
            _ < uf y + ENNReal.ofReal (δ / 4) := hγ_lt
            _ < (u x + ENNReal.ofReal (δ / 4)) + ENNReal.ofReal (δ / 4) :=
                ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hy_uf
            _ = u x + ENNReal.ofReal (δ / 2) := by
                rw [add_assoc, ← ENNReal.ofReal_add hδ4_pos.le hδ4_pos.le]; ring_nf
        have huN_ne : u (γ.1 N) ≠ ⊤ := (lt_of_le_of_lt le_add_self (lt_trans hcomb
          (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hux, ENNReal.ofReal_lt_top⟩))).ne
        have hreal_ineq : M * dist y (γ.1 N) + (u (γ.1 N)).toReal ≤ (u x).toReal + δ / 2 := by
          have hc := hcomb.le
          rw [edist_dist, ← ENNReal.ofReal_mul hM_pos.le, ← ENNReal.ofReal_toReal huN_ne,
            ← ENNReal.ofReal_toReal hux, ← ENNReal.ofReal_add (mul_nonneg hM_pos.le dist_nonneg)
              ENNReal.toReal_nonneg, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
            at hc
          exact (ENNReal.ofReal_le_ofReal_iff
            (add_nonneg ENNReal.toReal_nonneg (by positivity))).1 hc
        have hdist_yx : dist x y < δ / 4 := by rwa [Metric.mem_ball, dist_comm] at hy_ball
        have hdist_yN : (3 / 4) * dist x (γ.1 N) ≤ dist y (γ.1 N) := by
          linarith [dist_triangle x y (γ.1 N)]
        have hR_sub : R * dist x (γ.1 N) ≤ (u x).toReal - (u (γ.1 N)).toReal := by
          have hM_eq : M * ((3 / 4) * dist x (γ.1 N)) =
              R * dist x (γ.1 N) + (1 / 2) * dist x (γ.1 N) := by simp only [M]; ring
          linarith [mul_le_mul_of_nonneg_left hdist_yN hM_pos.le]
        have hedist_le : r * edist x (γ.1 N) ≤ u x - u (γ.1 N) := by
          rw [← ENNReal.ofReal_toReal hr_ne, edist_dist, ← ENNReal.ofReal_mul hR.le,
            ← ENNReal.ofReal_toReal hux, ← ENNReal.ofReal_toReal huN_ne,
            ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_le_ofReal hR_sub
        exact (ENNReal.le_div_iff_mul_le (Or.inl (edist_pos.2 hγN_ne_x.symm).ne')
          (Or.inl (edist_ne_top x (γ.1 N)))).2 hedist_le |>.trans
          (div_edist_le_globalSlopeENN u hγN_ne_x)

/-- Under lower semicontinuity of `ℓ : X → ℝ≥0∞` and `HasCriticalDecaySeqENN ℓ`, the undiscounted
global Eikonal equation admits an `ℝ≥0∞`-valued solution. -/
theorem exists_isSolutionENN_zero {ℓ : X → ℝ≥0∞} (hℓ : LowerSemicontinuous ℓ)
    (hH : HasCriticalDecaySeqENN ℓ) : ∃ u : X → ℝ≥0∞, IsSolutionENN 0 ℓ u :=
  ⟨lscEnvelopeENN (seriesSolutionENN ℓ), isSolutionENN_zero_lscEnvelopeENN_seriesSolutionENN hℓ hH⟩

end ExtendedDataExistence

section SlopeIntegration

variable {X : Type*} [MetricSpace X]

/-! ### Global-slope path-series integration formula -/

/-- Path-series global-slope integral `ℐ[f]` for `f : X → ℝ≥0∞`. -/
noncomputable def slopeIntegralENN (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  seriesSolutionENN (globalSlopeENN f) x

theorem slopeIntegralENN_def (f : X → ℝ≥0∞) (x : X) :
    slopeIntegralENN f x = seriesSolutionENN (globalSlopeENN f) x := by rfl

/-- Path-series global-slope integral `ℐ[f]` for `f : X → EReal`. -/
noncomputable def slopeIntegral (f : X → EReal) (x : X) : ℝ≥0∞ :=
  seriesSolutionENN (globalSlope f) x

theorem slopeIntegral_def (f : X → EReal) (x : X) :
    slopeIntegral f x = seriesSolutionENN (globalSlope f) x := by rfl

/-- Restricting a lower semicontinuous function `f : X → ℝ≥0∞` on a complete metric space to its
global-slope domain `D = {y | globalSlopeENN f y ≠ ⊤}` preserves its global slope on `D`. -/
theorem globalSlopeENN_subtype_dom_eq [CompleteSpace X] {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f)
    {x : X} (hx : globalSlopeENN f x ≠ ⊤) :
    globalSlopeENN (f ∘ Subtype.val) (⟨x, hx⟩ : {y : X | globalSlopeENN f y ≠ ⊤}) =
      globalSlopeENN f x := by
  let D : Set X := {y : X | globalSlopeENN f y ≠ ⊤}
  refine le_antisymm (globalSlopeENN_subtype_le f (s := D) hx) ?_
  have hfx : f x ≠ ⊤ := ne_top_of_globalSlopeENN_ne_top hx
  set c := globalSlopeENN (f ∘ Subtype.val) (⟨x, hx⟩ : D)
  by_cases hc : c = ⊤
  · rw [hc]; exact le_top
  · rw [globalSlopeENN_le_iff_le_add hfx]; intro y
    by_cases hfy : f y = ⊤
    · rw [hfy, top_add]; exact le_top
    · obtain ⟨z, hz_slope, hz_lim, hz_le, _⟩ := exists_tendsto_dom_globalSlope_le
        (lowerSemicontinuous_coe_ennreal hf) ⟨0, fun w ↦ EReal.coe_ennreal_nonneg (f w)⟩
        (mt EReal.coe_ennreal_eq_top_iff.1 hfy)
      have hstep (n : ℕ) : f x ≤ f y + c * edist x (z n) := by
        have hzD : z n ∈ D := by simpa only [D, mem_ofPred_eq, globalSlopeENN_def] using hz_slope n
        exact ((globalSlopeENN_le_iff_le_add (u := f ∘ Subtype.val) (x := (⟨x, hx⟩ : D))
          hfx).1 le_rfl ⟨z n, hzD⟩).trans
          (add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.1 (hz_le n)) le_rfl)
      have hed : Tendsto (fun n ↦ edist x (z n)) atTop (𝓝 (edist x y)) :=
        (((continuous_const (y := x)).edist continuous_id).tendsto y).comp hz_lim
      exact ge_of_tendsto' (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hed (Or.inr hc)))
        hstep

/-- Global-slope integration formula on complete metric spaces (`ℝ≥0∞` version): for any lower
semicontinuous `f : X → ℝ≥0∞` with `(⨅ x, f x) = 0` (which automatically forces properness), the
lower semicontinuous envelope of `slopeIntegralENN f` recovers `f` everywhere on `X`. -/
theorem lscEnvelopeENN_slopeIntegralENN_eq [CompleteSpace X] {f : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) (hinf : (⨅ x, f x) = 0) :
    lscEnvelopeENN (slopeIntegralENN f) = f := by
  funext x
  have hf_le_int (y : X) : f y ≤ slopeIntegralENN f y :=
    le_seriesSolutionENN_of_isSubsolutionENN (isSubsolutionENN_iff.2 ⟨hinf, fun z ↦ by simp⟩) y
  have hf_le : f x ≤ lscEnvelopeENN (slopeIntegralENN f) x := by
    rw [← congrFun (lscEnvelopeENN_eq_self_of_lowerSemicontinuous hf) x]
    exact lscEnvelopeENN_mono hf_le_int x
  refine le_antisymm ?_ hf_le
  have hint_le_dom {y : X} (hy : globalSlopeENN f y ≠ ⊤) : slopeIntegralENN f y ≤ f y := by
    have hfy : f y ≠ ⊤ := ne_top_of_globalSlopeENN_ne_top hy
    have hmul_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
        ENNReal.ofReal (1 - σ) * slopeIntegralENN f y ≤ f y := by
      obtain ⟨z, hz0, hz_slope, _, hz_lim, _, _, hz_dissip⟩ := exists_ekeland_descent_seq
        (lowerSemicontinuous_coe_ennreal hf) ⟨0, fun w ↦ EReal.coe_ennreal_nonneg (f w)⟩ hσ0 hσ1
        (by simpa only [← globalSlopeENN_def] using hy)
      have hz_mem : z ∈ decayPathsENN (globalSlopeENN f) y := mem_decayPathsENN_iff.2
        ⟨hz0, by simpa only [Function.comp_def, globalSlopeENN_def] using hz_lim⟩
      have htele (N : ℕ) : ∑ k ∈ Finset.range N, ((f (z k)).toReal - (f (z (k + 1))).toReal) =
          (f (z 0)).toReal - (f (z N)).toReal := by
        induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
      have hsum_N (N : ℕ) : ENNReal.ofReal (1 - σ) *
          (∑ k ∈ Finset.range N, globalSlopeENN f (z k) * edist (z k) (z (k + 1))) ≤ f y := by
        have hreal : (1 - σ) * ∑ k ∈ Finset.range N,
            (globalSlopeENN f (z k)).toReal * dist (z k) (z (k + 1)) ≤ (f y).toReal := by
          rw [Finset.mul_sum]
          have h1 : ∑ k ∈ Finset.range N,
              (1 - σ) * ((globalSlopeENN f (z k)).toReal * dist (z k) (z (k + 1))) ≤
              ∑ k ∈ Finset.range N, ((f (z k)).toReal - (f (z (k + 1))).toReal) :=
            Finset.sum_le_sum fun k _ ↦ by
              simpa [globalSlopeENN_def, mul_assoc] using hz_dissip k
          rw [htele N, hz0] at h1; linarith [ENNReal.toReal_nonneg (a := f (z N))]
        have hlhs : ENNReal.ofReal (1 - σ) *
            (∑ k ∈ Finset.range N, globalSlopeENN f (z k) * edist (z k) (z (k + 1))) =
            ENNReal.ofReal ((1 - σ) * ∑ k ∈ Finset.range N,
              (globalSlopeENN f (z k)).toReal * dist (z k) (z (k + 1))) := by
          rw [ENNReal.ofReal_mul (by linarith),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg dist_nonneg)]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (by simpa only [globalSlopeENN_def] using hz_slope k),
            edist_dist]
        rw [hlhs, ← ENNReal.ofReal_toReal hfy]; exact ENNReal.ofReal_le_ofReal hreal
      calc ENNReal.ofReal (1 - σ) * slopeIntegralENN f y
          ≤ ENNReal.ofReal (1 - σ) * ∑' k, globalSlopeENN f (z k) * edist (z k) (z (k + 1)) :=
            mul_le_mul_of_nonneg_left (seriesSolutionENN_le_tsum hz_mem) zero_le
        _ = ⨆ N, ENNReal.ofReal (1 - σ) *
              ∑ k ∈ Finset.range N, globalSlopeENN f (z k) * edist (z k) (z (k + 1)) := by
            rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
        _ ≤ f y := iSup_le hsum_N
    have hint_ne_top : slopeIntegralENN f y ≠ ⊤ := by
      have hhalf := hmul_le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      intro ht; rw [ht, ENNReal.mul_top (by norm_num)] at hhalf; exact hfy (top_unique hhalf)
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 1).comp (by simpa using tendsto_const_nhds.sub h0)
    have hlim_σ : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) * slopeIntegralENN f y) atTop
        (𝓝 (slopeIntegralENN f y)) := by
      simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hint_ne_top)
    exact le_of_tendsto' hlim_σ fun (n : ℕ) ↦ hmul_le (by positivity)
      ((div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2 (by linarith))
  by_cases hfx : f x = ⊤
  · rw [hfx]; exact le_top
  · obtain ⟨z, hz_slope, hz_lim, hz_le, _⟩ := exists_tendsto_dom_globalSlope_le
      (lowerSemicontinuous_coe_ennreal hf) ⟨0, fun w ↦ EReal.coe_ennreal_nonneg (f w)⟩
      (mt EReal.coe_ennreal_eq_top_iff.1 hfx)
    rw [lscEnvelopeENN_def, liminf_eq]; refine sSup_le fun a ha ↦ ?_
    obtain ⟨n, hn⟩ := (hz_lim.eventually ha).exists
    exact hn.trans ((hint_le_dom (by simpa only [globalSlopeENN_def] using hz_slope n)).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.1 (hz_le n)))

private lemma coe_toENNReal_of_nonneg {a : EReal} (ha : 0 ≤ a) :
    ((a.toENNReal : ℝ≥0∞) : EReal) = a := by
  induction a using EReal.rec with
  | bot => exact absurd ha (not_le_of_gt EReal.bot_lt_zero)
  | coe r => rw [EReal.real_coe_toENNReal, EReal.coe_ennreal_ofReal, max_eq_left
      (EReal.coe_nonneg.1 ha)]
  | top => rfl

/-- Global-slope integration formula on complete metric spaces (`EReal` version): for any lower
semicontinuous `f : X → EReal` with `(⨅ x, f x) = 0` (which automatically forces properness and
nonnegativity), coercing `lscEnvelopeENN (slopeIntegral f)` to `EReal` recovers `f` everywhere. -/
theorem coe_lscEnvelopeENN_slopeIntegral_eq [CompleteSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) (hinf : (⨅ x, f x) = 0) (x : X) :
    (lscEnvelopeENN (slopeIntegral f) x : EReal) = f x := by
  let f₀ : X → ℝ≥0∞ := fun y ↦ (f y).toENNReal
  have hf₀_coe (y : X) : (f₀ y : EReal) = f y := coe_toENNReal_of_nonneg (hinf ▸ iInf_le f y)
  have hf₀_lsc : LowerSemicontinuous f₀ := by
    rw [lowerSemicontinuous_iff]; intro y; rw [lowerSemicontinuousAt_iff]; intro a ha
    have ha' : (a : EReal) < f y := hf₀_coe y ▸ EReal.coe_ennreal_lt_coe_ennreal_iff.2 ha
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hf y)) _ ha'] with z hz
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.1 (hf₀_coe z ▸ hz)
  have hf₀_inf : (⨅ y, f₀ y) = 0 := by
    apply EReal.coe_ennreal_injective; rw [EReal.coe_ennreal_zero, ← hinf]
    refine le_antisymm (le_iInf fun y ↦ hf₀_coe y ▸ EReal.coe_ennreal_le_coe_ennreal_iff.2
      (iInf_le f₀ y)) (hinf ▸ EReal.coe_ennreal_nonneg _)
  have hint_eq : slopeIntegral f = slopeIntegralENN f₀ := by
    funext y; rw [slopeIntegral_def, slopeIntegralENN_def]; congr 1
    funext z; rw [globalSlopeENN_def]; congr 1; exact funext fun w ↦ (hf₀_coe w).symm
  rw [hint_eq, lscEnvelopeENN_slopeIntegralENN_eq hf₀_lsc hf₀_inf, hf₀_coe]

/-- Shifted global-slope integration formula: for any proper lower semicontinuous `f : X → EReal`
bounded below by a real constant on a complete metric space,
`(lscEnvelopeENN (slopeIntegral f) x : EReal) = f x - (⨅ y, f y)`. -/
theorem coe_lscEnvelopeENN_slopeIntegral_eq_sub_iInf [CompleteSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) (hproper : ∃ x, f x ≠ ⊤)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x) (x : X) :
    (lscEnvelopeENN (slopeIntegral f) x : EReal) = f x - ⨅ y, f y := by
  obtain ⟨x₀, hx₀⟩ := hproper; obtain ⟨m, hm⟩ := hbdd
  have hinf_top : (⨅ y, f y) ≠ ⊤ := (lt_of_le_of_lt (iInf_le f x₀) (lt_top_iff_ne_top.2 hx₀)).ne
  have hinf_bot : (⨅ y, f y) ≠ ⊥ := ((EReal.bot_lt_coe m).trans_le (le_iInf hm)).ne'
  set c : ℝ := (⨅ y, f y).toReal
  have hc_eq : (c : EReal) = ⨅ y, f y := EReal.coe_toReal hinf_top hinf_bot
  let fs : X → EReal := fun y ↦ f y + ((-c : ℝ) : EReal)
  have hfs_eq_sub (y : X) : fs y = f y - ⨅ z, f z := by
    rw [← hc_eq, sub_eq_add_neg, ← EReal.coe_neg]
  have hfs_inf : (⨅ y, fs y) = 0 := by
    refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_) (le_iInf fun y ↦ ?_)
    · have hb_top : b ≠ ⊤ := (lt_trans (lt_of_lt_of_le hb (iInf_le fs x₀))
        (lt_top_iff_ne_top.2 (EReal.add_ne_top hx₀ (EReal.coe_ne_top _)))).ne
      by_cases hb_bot : b = ⊥
      · subst hb_bot; exact bot_le
      · set r := b.toReal
        have hr_eq : (r : EReal) = b := EReal.coe_toReal hb_top hb_bot
        have hle_all (y : X) : ((r + c : ℝ) : EReal) ≤ f y := by
          have hy' := (hr_eq ▸ hb.le).trans (iInf_le fs y)
          by_cases hfy : f y = ⊤
          · rw [hfy]; exact le_top
          · have hfy_bot : f y ≠ ⊥ := ((EReal.bot_lt_coe m).trans_le (hm y)).ne'
            rw [show fs y = f y + ((-c : ℝ) : EReal) from rfl,
              ← EReal.coe_toReal hfy hfy_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy'
            rw [← EReal.coe_toReal hfy hfy_bot, EReal.coe_le_coe_iff]; linarith
        have hrc : ((r + c : ℝ) : EReal) ≤ (c : EReal) := hc_eq ▸ le_iInf hle_all
        rw [← hr_eq]; exact EReal.coe_le_coe_iff.2 (by linarith [EReal.coe_le_coe_iff.1 hrc])
    · have hcy : (c : EReal) ≤ f y := hc_eq ▸ iInf_le f y
      by_cases hfy : f y = ⊤
      · simp [fs, hfy]
      · have hfy_bot : f y ≠ ⊥ := ((EReal.bot_lt_coe m).trans_le (hm y)).ne'
        rw [← EReal.coe_toReal hfy hfy_bot, EReal.coe_le_coe_iff] at hcy
        simp only [fs]; rw [← EReal.coe_toReal hfy hfy_bot, ← EReal.coe_add, EReal.coe_nonneg]
        linarith
  have hsint : slopeIntegral fs = slopeIntegral f := by
    funext y; rw [slopeIntegral_def, slopeIntegral_def]
    congr 1; exact funext fun z ↦ globalSlope_add_const f (-c) z
  rw [← hfs_eq_sub, ← hsint]
  exact coe_lscEnvelopeENN_slopeIntegral_eq (lowerSemicontinuous_add_coe_real hf (-c)) hfs_inf x

end SlopeIntegration

section DeterminationAndUniqueness

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-! ### Global-slope determination and extended-data uniqueness -/

/-- If `f : X → EReal` avoids `⊥`, `g : X → EReal` is proper, lower semicontinuous, and bounded
below by a real constant on a complete metric space, and `globalSlope f ≤ globalSlope g`
pointwise, then `f` is also bounded below by a real constant. -/
theorem bddBelow_of_globalSlope_le {f g : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥)
    (hg_lsc : LowerSemicontinuous g) (hg_proper : ∃ x, g x ≠ ⊤)
    (hg_bdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ g x) (hle : ∀ x, globalSlope f x ≤ globalSlope g x) :
    ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x := by
  obtain ⟨z, hz_lim, hz_sum⟩ := exists_globalSlope_tendsto_zero_tsum_lt_top hg_lsc hg_proper hg_bdd
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hz_lim.eventually (gt_mem_nhds zero_lt_one))
  let z' : ℕ → X := fun k ↦ z (k + N₀)
  have hz'_lim : Tendsto (fun k ↦ globalSlope f (z' k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_add_atTop_iff_nat N₀).2 hz_lim) (fun _ ↦ bot_le) (fun k ↦ hle (z' k))
  have hz'_sum : (∑' k, globalSlope f (z' k) * edist (z' k) (z' (k + 1))) < ⊤ := by
    have htail : (∑' k, globalSlope g (z' k) * edist (z' k) (z' (k + 1))) ≤
        ∑' n, globalSlope g (z n) * edist (z n) (z (n + 1)) := by
      rw [← ennreal_sum_add_tsum_nat_add
        (fun n ↦ globalSlope g (z n) * edist (z n) (z (n + 1))) N₀]
      simpa only [z', Nat.add_right_comm] using
        (le_add_self :
          (∑' k, globalSlope g (z (k + N₀)) * edist (z (k + N₀)) (z (k + N₀ + 1))) ≤ _)
    have hfg : (∑' k, globalSlope f (z' k) * edist (z' k) (z' (k + 1))) ≤
        ∑' k, globalSlope g (z' k) * edist (z' k) (z' (k + 1)) := by
      gcongr with k; exact hle (z' k)
    exact lt_of_le_of_lt (hfg.trans htail) hz_sum
  obtain ⟨η, hη0, hanti, hη_lim, hη_le⟩ := exists_antitone_decay_pathENN_le hz'_lim
  set S : ℝ≥0∞ := ∑' k, globalSlope f (η k) * edist (η k) (η (k + 1))
  have hS_lt : S < ⊤ := lt_of_le_of_lt hη_le hz'_sum
  have hη_tsum_succ : (∑' k, globalSlope f (η (k + 1)) * edist (η k) (η (k + 1))) < ⊤ := by
    have h1 : (∑' k, globalSlope f (η (k + 1)) * edist (η k) (η (k + 1))) ≤ S := by
      dsimp only [S]; gcongr with k; exact hanti (Nat.le_succ k)
    exact lt_of_le_of_lt h1 hS_lt
  have hliminf := liminf_eq_iInf_of_tendsto_globalSlope_zero hf_bot hη_lim hη_tsum_succ
  have hη_slope_lt (k : ℕ) : globalSlope f (η k) < 1 := by
    calc globalSlope f (η k) ≤ globalSlope f (η 0) := hanti (Nat.zero_le k)
      _ = globalSlope f (z N₀) := by simp [hη0, z']
      _ ≤ globalSlope g (z N₀) := hle (z N₀)
      _ < 1 := hN₀ N₀ le_rfl
  have hη_dom (k : ℕ) : f (η k) ≠ ⊤ := ne_top_of_globalSlope_ne_top (hη_slope_lt k).ne_top
  have htele (k : ℕ) : (f (η 0)).toReal - (f (η k)).toReal ≤ S.toReal := by
    have hstep (j : ℕ) : (f (η j)).toReal - (f (η (j + 1))).toReal ≤
        (globalSlope f (η j) * edist (η j) (η (j + 1))).toReal := by
      have h1 := toENNReal_sub_le_globalSlope_mul_edist f (η j) (η (j + 1))
      have hmul_ne : globalSlope f (η j) * edist (η j) (η (j + 1)) ≠ ⊤ :=
        ENNReal.mul_ne_top (hη_slope_lt j).ne_top (edist_ne_top _ _)
      rw [← EReal.coe_toReal (hη_dom j) (hf_bot _), ← EReal.coe_toReal (hη_dom (j + 1)) (hf_bot _),
        ← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal hmul_ne] at h1
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h1
    have hsum_eq : ∑ j ∈ Finset.range k, ((f (η j)).toReal - (f (η (j + 1))).toReal) =
        (f (η 0)).toReal - (f (η k)).toReal := by
      induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_le_S : ∑ j ∈ Finset.range k,
        (globalSlope f (η j) * edist (η j) (η (j + 1))).toReal ≤ S.toReal := by
      have hne (j : ℕ) : globalSlope f (η j) * edist (η j) (η (j + 1)) ≠ ⊤ :=
        ENNReal.mul_ne_top (hη_slope_lt j).ne_top (edist_ne_top _ _)
      have h2 : ENNReal.ofReal (∑ j ∈ Finset.range k,
          (globalSlope f (η j) * edist (η j) (η (j + 1))).toReal) ≤ ENNReal.ofReal S.toReal := by
        rw [ENNReal.ofReal_toReal hS_lt.ne,
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
        exact (Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_toReal (hne j)).trans_le
          (CompleteLattice.summable.sum_le_tsum (Finset.range k) fun _ _ ↦ zero_le)
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h2
    linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.range k) ↦ hstep j]
  refine ⟨(f (η 0)).toReal - S.toReal, fun x ↦ ?_⟩
  have hle_inf : (((f (η 0)).toReal - S.toReal : ℝ) : EReal) ≤ ⨅ y, f y := by
    rw [← hliminf, liminf_eq]; refine le_sSup (Eventually.of_forall fun k ↦ ?_)
    rw [Function.comp_apply, ← EReal.coe_toReal (hη_dom k) (hf_bot _), EReal.coe_le_coe_iff]
    linarith [htele k]
  exact hle_inf.trans (iInf_le f x)

/-- Global-slope comparison principle: on a complete metric space, if `f, g : X → EReal` are proper
and lower semicontinuous, `f` avoids `⊥`, `g` is bounded below by a real constant, and
`globalSlope f ≤ globalSlope g` pointwise, then `f x - (⨅ y, f y) ≤ g x - (⨅ y, g y)` for all
`x : X`. -/
theorem sub_iInf_le_sub_iInf_of_globalSlope_le {f g : X → EReal}
    (hf_lsc : LowerSemicontinuous f) (hf_proper : ∃ x, f x ≠ ⊤) (hf_bot : ∀ x, f x ≠ ⊥)
    (hg_lsc : LowerSemicontinuous g) (hg_proper : ∃ x, g x ≠ ⊤)
    (hg_bdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ g x)
    (hle : ∀ x, globalSlope f x ≤ globalSlope g x) (x : X) :
    f x - (⨅ y, f y) ≤ g x - ⨅ y, g y := by
  have hf_bdd := bddBelow_of_globalSlope_le hf_bot hg_lsc hg_proper hg_bdd hle
  rw [← coe_lscEnvelopeENN_slopeIntegral_eq_sub_iInf hf_lsc hf_proper hf_bdd x,
    ← coe_lscEnvelopeENN_slopeIntegral_eq_sub_iInf hg_lsc hg_proper hg_bdd x,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact lscEnvelopeENN_mono (fun z ↦ seriesSolutionENN_mono hle z) x

/-- Global-slope determination theorem: on a complete metric space, for proper lower semicontinuous
`f, g : X → EReal` with `f` avoiding `⊥` and `g` bounded below by a real constant,
`globalSlope f = globalSlope g` pointwise if and only if `f` and `g` differ by a real constant. -/
theorem globalSlope_eq_iff_eq_add_const {f g : X → EReal}
    (hf_lsc : LowerSemicontinuous f) (hf_proper : ∃ x, f x ≠ ⊤) (hf_bot : ∀ x, f x ≠ ⊥)
    (hg_lsc : LowerSemicontinuous g) (hg_proper : ∃ x, g x ≠ ⊤)
    (hg_bdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ g x) :
    (∀ x, globalSlope f x = globalSlope g x) ↔ ∃ c : ℝ, ∀ x, f x = g x + (c : EReal) := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ x ↦ by
    have hfun : f = fun y ↦ g y + (c : EReal) := funext hc
    rw [hfun, globalSlope_add_const]⟩
  have hf_bdd := bddBelow_of_globalSlope_le hf_bot hg_lsc hg_proper hg_bdd fun x ↦ (heq x).le
  obtain ⟨mf, hmf⟩ := hf_bdd; obtain ⟨mg, hmg⟩ := hg_bdd
  have hg_bot (x : X) : g x ≠ ⊥ := ((EReal.bot_lt_coe mg).trans_le (hmg x)).ne'
  obtain ⟨xf, hxf⟩ := hf_proper; obtain ⟨xg, hxg⟩ := hg_proper
  have hif_top : (⨅ y, f y) ≠ ⊤ := (lt_of_le_of_lt (iInf_le f xf) (lt_top_iff_ne_top.2 hxf)).ne
  have hif_bot : (⨅ y, f y) ≠ ⊥ := ((EReal.bot_lt_coe mf).trans_le (le_iInf hmf)).ne'
  have hig_top : (⨅ y, g y) ≠ ⊤ := (lt_of_le_of_lt (iInf_le g xg) (lt_top_iff_ne_top.2 hxg)).ne
  have hig_bot : (⨅ y, g y) ≠ ⊥ := ((EReal.bot_lt_coe mg).trans_le (le_iInf hmg)).ne'
  set cf : ℝ := (⨅ y, f y).toReal; set cg : ℝ := (⨅ y, g y).toReal
  have hcf : (cf : EReal) = ⨅ y, f y := EReal.coe_toReal hif_top hif_bot
  have hcg : (cg : EReal) = ⨅ y, g y := EReal.coe_toReal hig_top hig_bot
  refine ⟨cf - cg, fun x ↦ ?_⟩
  have hsub_eq : f x - (cf : EReal) = g x - (cg : EReal) := by
    rw [hcf, hcg]
    exact le_antisymm
      (sub_iInf_le_sub_iInf_of_globalSlope_le hf_lsc ⟨xf, hxf⟩ hf_bot hg_lsc ⟨xg, hxg⟩ ⟨mg, hmg⟩
        (fun z ↦ (heq z).le) x)
      (sub_iInf_le_sub_iInf_of_globalSlope_le hg_lsc ⟨xg, hxg⟩ hg_bot hf_lsc ⟨xf, hxf⟩ ⟨mf, hmf⟩
        (fun z ↦ (heq z).ge) x)
  by_cases hgx : g x = ⊤
  · rw [hgx, sub_eq_add_neg (⊤ : EReal), ← EReal.coe_neg,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hsub_eq
    have hfx : f x = ⊤ := by
      by_contra hfx_ne
      rw [← EReal.coe_toReal hfx_ne (hf_bot x), ← EReal.coe_sub] at hsub_eq
      exact EReal.coe_ne_top _ hsub_eq
    rw [hfx, hgx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · have hfx : f x ≠ ⊤ := by
      intro hft; rw [hft, sub_eq_add_neg (⊤ : EReal), ← EReal.coe_neg,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        ← EReal.coe_toReal hgx (hg_bot x), ← EReal.coe_sub] at hsub_eq
      exact EReal.coe_ne_top _ hsub_eq.symm
    rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hgx (hg_bot x)] at hsub_eq ⊢
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hsub_eq
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; linarith

/-- Any function `ℓ : X → ℝ≥0∞` satisfying `HasCriticalDecaySeqENN ℓ` has global infimum `0`. -/
theorem HasCriticalDecaySeqENN.iInf_eq_zero {Y : Type*} [MetricSpace Y] {ℓ : Y → ℝ≥0∞}
    (hH : HasCriticalDecaySeqENN ℓ) : (⨅ x, ℓ x) = 0 := by
  obtain ⟨z, _, hz_lim⟩ := hasCriticalDecaySeqENN_iff.1 hH; by_contra hc0
  obtain ⟨n, hn⟩ := (hz_lim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hc0))).exists
  exact (not_lt_of_ge (iInf_le ℓ (z n))) hn

/-- On a complete metric space, for any lower semicontinuous `ℓ : X → ℝ≥0∞` satisfying
`HasCriticalDecaySeqENN ℓ`, the undiscounted global Eikonal equation admits a unique solution
`u : X → ℝ≥0∞` (namely `lscEnvelopeENN (seriesSolutionENN ℓ)`, which is automatically proper). -/
theorem existsUnique_isSolutionENN_zero {ℓ : X → ℝ≥0∞} (hℓ : LowerSemicontinuous ℓ)
    (hH : HasCriticalDecaySeqENN ℓ) : ∃! u : X → ℝ≥0∞, IsSolutionENN 0 ℓ u := by
  refine ⟨lscEnvelopeENN (seriesSolutionENN ℓ),
    isSolutionENN_zero_lscEnvelopeENN_seriesSolutionENN hℓ hH, fun u hu ↦ ?_⟩
  obtain ⟨hu_lsc, hu_inf, hu_eq⟩ := isSolutionENN_iff_eq.1 hu
  have hslope_eq : globalSlopeENN u = ℓ := funext fun x ↦ by simpa using hu_eq x
  calc u = lscEnvelopeENN (slopeIntegralENN u) :=
        (lscEnvelopeENN_slopeIntegralENN_eq hu_lsc hu_inf).symm
    _ = lscEnvelopeENN (seriesSolutionENN ℓ) := by rw [funext (slopeIntegralENN_def u), hslope_eq]

/-- Equivalent formulation of `existsUnique_isSolutionENN_zero` making properness explicit in the
solution predicate. -/
theorem existsUnique_proper_isSolutionENN_zero {ℓ : X → ℝ≥0∞} (hℓ : LowerSemicontinuous ℓ)
    (hH : HasCriticalDecaySeqENN ℓ) :
    ∃! u : X → ℝ≥0∞, (∃ x, u x ≠ ⊤) ∧ IsSolutionENN 0 ℓ u := by
  obtain ⟨u₀, hu₀, hunique⟩ := existsUnique_isSolutionENN_zero hℓ hH
  obtain ⟨z, _, _⟩ := hasCriticalDecaySeqENN_iff.1 hH
  have hu₀_prop : ∃ x, u₀ x ≠ ⊤ := by
    by_contra! hall
    have htop : (⨅ x, u₀ x) = ⊤ := by have : Nonempty X := ⟨z 0⟩; simp [hall]
    exact ENNReal.top_ne_zero (htop.symm.trans (isSolutionENN_iff_eq.1 hu₀).2.1)
  exact ⟨u₀, ⟨hu₀_prop, hu₀⟩, fun u hu ↦ hunique u hu.2⟩

end DeterminationAndUniqueness

end Papers.arxiv_2410_00530
