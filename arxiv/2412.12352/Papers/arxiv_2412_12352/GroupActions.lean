module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. V. Tikhonov, "On mixing actions of locally compact groups", arXiv:2412.12352,
https://arxiv.org/abs/2412.12352. Original paper copyright (c) 2024 S. V. Tikhonov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2412_12352.Pseudometrics
public import Papers.arxiv_2412_12352.WeakMetrics

/-!
# Measure-Preserving Actions of Locally Compact Groups and Metrics `d_G`, `a_G`

This module formalizes the space $\mathcal{A}_{\mathcal{G}}$ of continuous measure-preserving
actions of a topological group $\mathcal{G}$ on a probability space $(X, \mu)$, compact generating
covers and open exhaustions of locally compact second-countable Hausdorff groups, the weak metrics
$\mathrm{d}_{\mathcal{G}}$ and $\mathrm{a}_{\mathcal{G}}$ together with their finite partial
pseudometrics $\mathrm{d}_{\mathcal{G}}^{(n)}$, $\mathrm{a}_{\mathcal{G}}^{(n)}$, and
$\mathrm{a}_{\mathcal{G}}^{(n,k)}$, and the Polishness and topological-equivalence theorems for
$\mathcal{A}_{\mathcal{G}}$ from S. V. Tikhonov, *On mixing actions of locally compact groups*
(`main.tex`, `arXiv:2412.12352v1`).

## Main declarations

- `Papers.«arxiv-2412.12352».MeasureAction`,
  `Papers.«arxiv-2412.12352».MeasureAction.trivial`,
  `Papers.«arxiv-2412.12352».MeasureAction.ofContinuousHom`,
  `Papers.«arxiv-2412.12352».MeasureAction.preimage_pball_wotDistPartial_mem_nhds`,
  `Papers.«arxiv-2412.12352».MeasureAction.continuous`,
  `Papers.«arxiv-2412.12352».MeasureAction.continuous_iff_continuous_measure_inter`:
  continuous measure-preserving `G`-actions (`𝒜_G`), direct preimage openness of `a_n`-balls, and
  equivalence between continuity of `g ↦ μ(T^g A ∩ B)` and weak continuity into
  `MeasureAlgebraAut μ`.
- `Papers.«arxiv-2412.12352».exists_compact_generating_family`,
  `Papers.«arxiv-2412.12352».exists_open_compactClosure_exhaustion`,
  `Papers.«arxiv-2412.12352».isCompact_Icc_zero_one_generates_real`,
  `Papers.«arxiv-2412.12352».isCompact_unitCube_generates_piReal`,
  `Papers.«arxiv-2412.12352».isCompact_singleton_generates_discrete`,
  `Papers.«arxiv-2412.12352».exists_compact_singleton_generating_family`:
  existence of compact generating covers and open exhaustions with compact closure on locally
  compact second-countable Hausdorff groups, plus concrete compact generators for `ℝ`, `ℝ^n`, and
  countable discrete groups.
- `Papers.«arxiv-2412.12352».groupWeakDist`, `Papers.«arxiv-2412.12352».groupWeakDistPartial`,
  `Papers.«arxiv-2412.12352».groupWeakDistMetricSpace`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_groupWeakDistPartial`,
  `Papers.«arxiv-2412.12352».isTopologicalBasis_groupWeakDistPartial`:
  the metric `d_G` and partial pseudometrics `d_G^{(n)}` on `MeasureAction G μ`, uniform
  convergence, and neighborhood/topological bases.
- `Papers.«arxiv-2412.12352».completeSpace_groupWeakDistMetricSpace`,
  `Papers.«arxiv-2412.12352».separableSpace_groupWeakDistMetricSpace`:
  completeness and separability (Polishness) of `(MeasureAction G μ, d_G)`.
- `Papers.«arxiv-2412.12352».groupWotDist`, `Papers.«arxiv-2412.12352».groupWotDistPartial`,
  `Papers.«arxiv-2412.12352».groupWotDistPartial₂`,
  `Papers.«arxiv-2412.12352».groupWotDistMetricSpace`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_groupWotDistPartial`,
  `Papers.«arxiv-2412.12352».isTopologicalBasis_groupWotDistPartial`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_groupWotDistPartial₂`,
  `Papers.«arxiv-2412.12352».isTopologicalBasis_groupWotDistPartial₂`,
  `Papers.«arxiv-2412.12352».exists_groupWotDistPartial_subset_groupWeakDistPartial`,
  `Papers.«arxiv-2412.12352».exists_groupWotDist_subset_groupWeakDist`,
  `Papers.«arxiv-2412.12352».groupWotDist_topology_eq_groupWeakDist`:
  the weak-operator group metric `a_G`, its partial pseudometrics `a_G^{(n)}` and `a_G^{(n,k)}`,
  and coincidence of the `a_G`- and `d_G`-topologies.

## Source correspondence

`main.tex` (`arXiv:2412.12352v1`):
- Introduction (`lines 115–124`): `MeasureAction`, `exists_compact_generating_family`.
- Introduction, Remark 1 (`lines 138–153`): `isCompact_Icc_zero_one_generates_real`,
  `isCompact_unitCube_generates_piReal`, `isCompact_singleton_generates_discrete`,
  `exists_compact_singleton_generating_family`.
- Section 1, Claim 2 (`lines 378–389`): `MeasureAction.preimage_pball_wotDistPartial_mem_nhds`,
  `MeasureAction.continuous`, `MeasureAction.continuous_iff_continuous_measure_inter`.
- Section 1, metrics on `𝒜_G` and Theorem 1 (`lines 390–496`): `groupWeakDist`,
  `groupWeakDistPartial`, `groupWeakDistMetricSpace`, `completeSpace_groupWeakDistMetricSpace`,
  `hasBasis_nhds_groupWeakDistPartial`, `isTopologicalBasis_groupWeakDistPartial`.
- Section 1, Theorem 2 (`lines 497–544`): `separableSpace_groupWeakDistMetricSpace`.
- Section 1, Lemma 1 setup (`lines 561–562`): `exists_open_compactClosure_exhaustion`.
- Section 2, Claim 4 and double-indexed partial pseudometrics (`lines 686–741, 774–777`):
  `groupWotDist`, `groupWotDistPartial`, `groupWotDistPartial₂`, `groupWotDistMetricSpace`,
  `hasBasis_nhds_groupWotDistPartial`, `isTopologicalBasis_groupWotDistPartial`,
  `hasBasis_nhds_groupWotDistPartial₂`, `isTopologicalBasis_groupWotDistPartial₂`,
  `exists_groupWotDistPartial_subset_groupWeakDistPartial`,
  `exists_groupWotDist_subset_groupWeakDist`, `groupWotDist_topology_eq_groupWeakDist`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2412_12352

/-! ### Private Elementary Helpers -/

section PrivateHelpers

private lemma summable_half_pow_succ : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
  simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = 1 := by
  have h : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
    simp only [pow_succ']; exact summable_geometric_two.tsum_mul_left (1 / 2 : ℝ)
  rw [h, tsum_geometric_two]; norm_num

private lemma tsum_half_pow_tail (n : ℕ) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (n + 1) + 1)) = (1 / 2 : ℝ) ^ (n + 1) := by
  have heq : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + (n + 1) + 1)) =
      fun i ↦ (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (n + 1) := by
    ext i; rw [← pow_add]; ring_nf
  rw [heq, summable_half_pow_succ.tsum_mul_right, tsum_half_pow_succ, one_mul]

private lemma sum_half_pow_range_lt_one (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) < 1 := by
  have hsplit := summable_half_pow_succ.sum_add_tsum_nat_add (n + 1)
  have hpos : 0 < ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (n + 1) + 1) := by
    rw [tsum_half_pow_tail n]; positivity
  linarith [tsum_half_pow_succ]

private lemma sSup_image_nonneg {α : Type*} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (s : Set α) :
    0 ≤ sSup (f '' s) := Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ hf x

private lemma sSup_image_le {α : Type*} {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C) {s : Set α}
    (hf : ∀ x ∈ s, f x ≤ C) : sSup (f '' s) ≤ C :=
  Real.sSup_le (fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hf x hx) hC

private lemma le_sSup_image_of_mem {α : Type*} {f : α → ℝ} {C : ℝ} (hf : ∀ x, f x ≤ C)
    {s : Set α} {x : α} (hx : x ∈ s) : f x ≤ sSup (f '' s) :=
  le_csSup ⟨C, fun _ ⟨y, _, hfy⟩ ↦ hfy ▸ hf y⟩ (Set.mem_image_of_mem f hx)

private lemma sSup_image_zero {α : Type*} (s : Set α) :
    sSup ((fun _ : α ↦ (0 : ℝ)) '' s) = 0 :=
  le_antisymm (sSup_image_le le_rfl fun _ _ ↦ le_rfl) (sSup_image_nonneg (fun _ ↦ le_rfl) s)

private lemma sSup_image_mono {α : Type*} {f g : α → ℝ} {C : ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hgC : ∀ x, g x ≤ C) (hfg : ∀ x, f x ≤ g x) (s : Set α) :
    sSup (f '' s) ≤ sSup (g '' s) :=
  sSup_image_le (sSup_image_nonneg hg0 s) fun x hx ↦ (hfg x).trans (le_sSup_image_of_mem hgC hx)

private lemma sSup_image_triangle {α : Type*} {f g h : α → ℝ} {C : ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x) (hgC : ∀ x, g x ≤ C) (hhC : ∀ x, h x ≤ C)
    (htri : ∀ x, f x ≤ g x + h x) (s : Set α) :
    sSup (f '' s) ≤ sSup (g '' s) + sSup (h '' s) :=
  sSup_image_le (add_nonneg (sSup_image_nonneg hg0 s) (sSup_image_nonneg hh0 s)) fun x hx ↦
    (htri x).trans (add_le_add (le_sSup_image_of_mem hgC hx) (le_sSup_image_of_mem hhC hx))

private lemma sSup_image_le_add_const {α : Type*} {f g : α → ℝ} {C r : ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgC : ∀ x, g x ≤ C) (hr : 0 ≤ r) (hfg : ∀ x, f x ≤ g x + r)
    (s : Set α) : sSup (f '' s) ≤ sSup (g '' s) + r :=
  sSup_image_le (add_nonneg (sSup_image_nonneg hg0 s) hr) fun x hx ↦
    (hfg x).trans (add_le_add (le_sSup_image_of_mem hgC hx) le_rfl)

private lemma summable_weighted_of_le {c : ℕ → ℝ} {C : ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hcC : ∀ i, c i ≤ C) : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) * c i) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (by positivity) (hc0 i))
    (fun i ↦ (mul_le_mul_of_nonneg_left (hcC i) (by positivity)).trans_eq (mul_comm _ _))
    (summable_half_pow_succ.mul_left C)

private lemma weighted_tsum_le {c : ℕ → ℝ} {C : ℝ} (hc0 : ∀ i, 0 ≤ c i) (hcC : ∀ i, c i ≤ C) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * c i) ≤ C :=
  ((summable_weighted_of_le hc0 hcC).tsum_le_tsum
    (fun i ↦ (mul_le_mul_of_nonneg_left (hcC i) (by positivity)).trans_eq (mul_comm _ _))
    (summable_half_pow_succ.mul_left C)).trans_eq
    (by rw [summable_half_pow_succ.tsum_mul_left, tsum_half_pow_succ, mul_one])

private lemma weighted_tsum_sub_partial_le {c : ℕ → ℝ} {C : ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hcC : ∀ i, c i ≤ C) (n : ℕ) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * c i) -
        ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * c i ≤
      C * (1 / 2 : ℝ) ^ (n + 1) := by
  have hsumm := summable_weighted_of_le hc0 hcC
  have hdiff : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * c i) -
      ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * c i =
      ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (n + 1) + 1) * c (i + (n + 1)) :=
    sub_eq_iff_eq_add'.mpr (hsumm.sum_add_tsum_nat_add (n + 1)).symm
  rw [hdiff]
  refine (((summable_nat_add_iff (n + 1)).mpr hsumm).tsum_le_tsum (fun i ↦ ?_)
    (((summable_nat_add_iff (n + 1)).mpr summable_half_pow_succ).mul_left C)).trans_eq ?_
  · exact (mul_le_mul_of_nonneg_left (hcC (i + (n + 1))) (by positivity)).trans_eq (mul_comm _ _)
  · rw [((summable_nat_add_iff (n + 1)).mpr summable_half_pow_succ).tsum_mul_left,
      tsum_half_pow_tail n]

private lemma weighted_tsum_triangle {a b c : ℕ → ℝ} {C : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hc0 : ∀ i, 0 ≤ c i)
    (haC : ∀ i, a i ≤ C) (hbC : ∀ i, b i ≤ C) (hcC : ∀ i, c i ≤ C)
    (htri : ∀ i, a i ≤ b i + c i) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * a i) ≤
      (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * b i) + ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * c i := by
  have hb := summable_weighted_of_le hb0 hbC
  have hc := summable_weighted_of_le hc0 hcC
  rw [← hb.tsum_add hc]
  exact (summable_weighted_of_le ha0 haC).tsum_le_tsum
    (fun i ↦ (mul_le_mul_of_nonneg_left (htri i) (by positivity)).trans_eq (mul_add _ _ _))
    (hb.add hc)

private lemma weighted_sum_triangle {a b c : ℕ → ℝ} (htri : ∀ i, a i ≤ b i + c i) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * a i) ≤
      (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * b i) +
        ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * c i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    (mul_le_mul_of_nonneg_left (htri i) (by positivity)).trans_eq (mul_add _ _ _)

private lemma measure_inf_toReal_sub_le_dist {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (a b c : MeasureAlgebra μ) :
    |(a ⊓ c).measure.toReal - (b ⊓ c).measure.toReal| ≤ dist a b := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  induction c using MeasureAlgebra.ind with | _ C hC =>
  rw [← MeasureAlgebra.mk_inter, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
    MeasureAlgebra.measure_mk, MeasureAlgebra.dist_mk_mk]
  refine abs_sub_le_iff.mpr ⟨(le_measureReal_sdiff (measure_ne_top μ _)).trans (measureReal_mono
    (fun _ ⟨⟨hA', _⟩, hBC⟩ ↦ Or.inl ⟨hA', fun hB' ↦ hBC ⟨hB', ‹_›⟩⟩) (measure_ne_top μ _)),
    (le_measureReal_sdiff (measure_ne_top μ _)).trans (measureReal_mono
    (fun _ ⟨⟨hB', _⟩, hAC⟩ ↦ Or.inr ⟨hB', fun hA' ↦ hAC ⟨hA', ‹_›⟩⟩) (measure_ne_top μ _))⟩

private lemma dist_eq_two_mul_sub_inf {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (a b : MeasureAlgebra μ) (hab : a.measure = b.measure) :
    dist a b = 2 * (b.measure.toReal - (a ⊓ b).measure.toReal) := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk] at hab
  rw [MeasureAlgebra.dist_mk_mk, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
    MeasureAlgebra.measure_mk, measureReal_symmDiff_eq hA hB]
  have h1 := measureReal_sdiff_add_inter (μ := μ) (s := A) hB (measure_ne_top μ A)
  have h2 := measureReal_sdiff_add_inter (μ := μ) (s := B) hA (measure_ne_top μ B)
  have hAB_eq : μ.real A = μ.real B := by simp only [measureReal_def, hab]
  rw [inter_comm B A] at h2
  change μ.real (A \ B) + μ.real (B \ A) = 2 * (μ.real B - μ.real (A ∩ B)); linarith

private lemma finset_inf_pos_and_le {α : Type*} (I : Finset α) (r : α → ℝ)
    (hr_pos : ∀ a ∈ I, 0 < r a) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ a ∈ I, δ₀ ≤ r a := by
  classical
  by_cases hI : I.Nonempty
  · exact ⟨I.inf' hI r, (Finset.lt_inf'_iff hI).mpr hr_pos, fun a ha ↦ Finset.inf'_le r ha⟩
  · exact ⟨1, zero_lt_one, fun a ha ↦ False.elim (hI ⟨a, ha⟩)⟩

end PrivateHelpers

/-! ### 1. The Space `MeasureAction G μ` (`𝒜_G`) and Weak Continuity -/

section MeasureActionDef

/-- A continuous measure-preserving action of a topological group `G` on `(X, μ)`: a group
homomorphism `G →* MeasureAlgebraAut μ` for which `g ↦ (T g a ⊓ b).measure.toReal` is continuous
for all `a, b : MeasureAlgebra μ`. -/
structure MeasureAction (G : Type*) [Group G] [TopologicalSpace G]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  /-- Underlying group homomorphism into the measure-algebra automorphism group. -/
  toMonoidHom : G →* MeasureAlgebraAut μ
  /-- Weak-operator continuity of `g ↦ μ(T^g a ∩ b)` for all events `a, b`. -/
  continuous_measure_inter :
    ∀ a b : MeasureAlgebra μ, Continuous (fun g : G ↦ (toMonoidHom g a ⊓ b).measure.toReal)

namespace MeasureAction

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- `MeasureAction G μ` coerces to functions `G → MeasureAlgebraAut μ`. -/
instance instFunLike : FunLike (MeasureAction G μ) G (MeasureAlgebraAut μ) where
  coe T := T.toMonoidHom
  coe_injective T S h := by cases T; cases S; congr 1; exact DFunLike.ext' h

/-- Elements of `MeasureAction G μ` act as group homomorphisms `G →* MeasureAlgebraAut μ`. -/
instance instMonoidHomClass : MonoidHomClass (MeasureAction G μ) G (MeasureAlgebraAut μ) where
  map_mul T := T.toMonoidHom.map_mul
  map_one T := T.toMonoidHom.map_one

@[ext]
theorem ext {T S : MeasureAction G μ} (h : ∀ g : G, T g = S g) : T = S := DFunLike.ext T S h

/-- Definitional unfolding of coercion on `Papers.«arxiv-2412.12352».MeasureAction`. -/
theorem coe_toMonoidHom (T : MeasureAction G μ) :
    (T.toMonoidHom : G → MeasureAlgebraAut μ) = T := rfl

@[simp, grind =]
theorem toMonoidHom_apply (T : MeasureAction G μ) (g : G) : T.toMonoidHom g = T g := rfl

@[grind =]
theorem map_one (T : MeasureAction G μ) : T 1 = 1 := T.toMonoidHom.map_one

@[grind =]
theorem map_mul (T : MeasureAction G μ) (g h : G) : T (g * h) = T g * T h :=
  T.toMonoidHom.map_mul g h

@[grind =]
theorem map_inv (T : MeasureAction G μ) (g : G) : T g⁻¹ = (T g)⁻¹ := T.toMonoidHom.map_inv g

/-- The trivial measure-preserving `G`-action sending every `g : G` to `1`. -/
def trivial : MeasureAction G μ where
  toMonoidHom := 1
  continuous_measure_inter a b := by
    simpa only [MonoidHom.one_apply, MeasureAlgebraAut.one_apply] using
      (continuous_const : Continuous fun _ : G ↦ (a ⊓ b).measure.toReal)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».MeasureAction.trivial`. -/
theorem trivial_def : (trivial : MeasureAction G μ).toMonoidHom = 1 := rfl

@[simp, grind =]
theorem trivial_apply (g : G) : (trivial : MeasureAction G μ) g = 1 := MonoidHom.one_apply g

/-- Construct a `MeasureAction G μ` from a weakly continuous group homomorphism
`φ : G →* MeasureAlgebraAut μ` when `μ` is a finite measure. -/
def ofContinuousHom [IsFiniteMeasure μ] (φ : G →* MeasureAlgebraAut μ) (hφ : Continuous φ) :
    MeasureAction G μ where
  toMonoidHom := φ
  continuous_measure_inter a b := by
    have hlip : Continuous (fun c : MeasureAlgebra μ ↦ (c ⊓ b).measure.toReal) := by
      rw [Metric.continuous_iff]
      exact fun c ε hε ↦ ⟨ε, hε, fun d hd ↦ by
        rw [Real.dist_eq]; exact (measure_inf_toReal_sub_le_dist d c b).trans_lt hd⟩
    exact hlip.comp ((MeasureAlgebraAut.continuous_eval a).comp hφ)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».MeasureAction.ofContinuousHom`. -/
theorem ofContinuousHom_def [IsFiniteMeasure μ] (φ : G →* MeasureAlgebraAut μ)
    (hφ : Continuous φ) : (ofContinuousHom φ hφ).toMonoidHom = φ := rfl

@[simp, grind =]
theorem ofContinuousHom_apply [IsFiniteMeasure μ] (φ : G →* MeasureAlgebraAut μ)
    (hφ : Continuous φ) (g : G) : ofContinuousHom φ hφ g = φ g := rfl

/-- Direct preimage openness of `wotDistPartial` balls under any `MeasureAction G μ`: for every
sequence `A`, truncation `n`, element `g : G`, and `ε > 0`, `{h | a_n(T g, T h) < ε}` is a
neighborhood of `g`. -/
theorem preimage_pball_wotDistPartial_mem_nhds (A : ℕ → MeasureAlgebra μ) (T : MeasureAction G μ)
    (n : ℕ) (g : G) {ε : ℝ} (hε : 0 < ε) :
    {h : G | wotDistPartial A n (T g) (T h) < ε} ∈ 𝓝 g := by
  have hpair : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1), ∀ᶠ h in 𝓝 g,
      |(T g (A i) ⊓ A j).measure.toReal - (T h (A i) ⊓ A j).measure.toReal| < ε := fun i _ j _ ↦ by
    have hcont := (T.continuous_measure_inter (A i) (A j)).continuousAt (x := g)
    filter_upwards [Metric.tendsto_nhds.mp hcont ε hε] with h hh
    rwa [Real.dist_eq, abs_sub_comm] at hh
  have hev : ∀ᶠ h in 𝓝 g, ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
      |(T g (A i) ⊓ A j).measure.toReal - (T h (A i) ⊓ A j).measure.toReal| < ε := by
    rw [eventually_all_finset]; intro i hi
    rw [eventually_all_finset]; exact fun j hj ↦ hpair i hi j hj
  filter_upwards [hev] with h hh
  rw [wotDistPartial_def]
  have hsum_le :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
            |(T g (A i) ⊓ A j).measure.toReal - (T h (A i) ⊓ A j).measure.toReal| ≤
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) * ε :=
    Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hh i hi j hj).le (by positivity)
  have hfact : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) * ε =
      (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) *
        ((∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (j + 1)) * ε) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hpos : 0 < ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (j + 1) :=
    Finset.sum_pos (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have hlt := sum_half_pow_range_lt_one n
  exact (hsum_le.trans_eq hfact).trans_lt
    ((mul_lt_mul_of_pos_right hlt (mul_pos hpos hε)).trans_le
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlt.le hε.le) zero_le_one).trans_eq
        (by ring)))

/-- Every `MeasureAction G μ` on a finite measure space is continuous with respect to the weak
topology on `MeasureAlgebraAut μ`. -/
theorem continuous [IsFiniteMeasure μ] (T : MeasureAction G μ) :
    Continuous (T : G → MeasureAlgebraAut μ) := by
  rw [MeasureAlgebraAut.continuous_iff_forall_eval]
  intro a
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hdist : (fun g ↦ dist (T g a) (T g₀ a)) =
      fun g ↦ 2 * ((T g₀ a).measure.toReal - (T g a ⊓ T g₀ a).measure.toReal) :=
    funext fun g ↦ dist_eq_two_mul_sub_inf (T g a) (T g₀ a) (by simp)
  rw [hdist]
  have hcont : Continuous
      (fun g ↦ 2 * ((T g₀ a).measure.toReal - (T g a ⊓ T g₀ a).measure.toReal)) :=
    continuous_const.mul (continuous_const.sub (T.continuous_measure_inter a (T g₀ a)))
  simpa only [ContinuousAt, inf_idem, sub_self, mul_zero] using hcont.continuousAt (x := g₀)

/-- A group homomorphism `φ : G →* MeasureAlgebraAut μ` on a finite measure space is weakly
continuous if and only if `g ↦ (φ g a ⊓ b).measure.toReal` is continuous for all `a, b`. -/
theorem continuous_iff_continuous_measure_inter [IsFiniteMeasure μ]
    (φ : G →* MeasureAlgebraAut μ) :
    Continuous φ ↔
      ∀ a b : MeasureAlgebra μ, Continuous (fun g : G ↦ (φ g a ⊓ b).measure.toReal) :=
  ⟨fun hφ ↦ (ofContinuousHom φ hφ).continuous_measure_inter,
   fun h ↦ (MeasureAction.mk φ h).continuous⟩

end MeasureAction

end MeasureActionDef

/-! ### 2. Compact Generating Covers, Open Exhaustions, and Concrete Generators -/

section CompactCoversAndRemark

/-- Every locally compact second-countable topological group admits a countable sequence of
compact sets with nonempty interior that cover the group (and hence generate it). -/
theorem exists_compact_generating_family (G : Type*) [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] :
    ∃ K : ℕ → Set G, (∀ i, IsCompact (K i)) ∧ (∀ i, (interior (K i)).Nonempty) ∧
      (⋃ i, K i = Set.univ) ∧ Subgroup.closure (⋃ i, K i) = ⊤ := by
  let E : CompactExhaustion G := CompactExhaustion.choice G
  let n₀ : ℕ := E.find 1
  have hcov : ⋃ i, E (n₀ + i + 1) = Set.univ :=
    eq_univ_of_forall fun g ↦ mem_iUnion.mpr ⟨E.find g, E.subset (by omega) (E.mem_find g)⟩
  refine ⟨fun i ↦ E (n₀ + i + 1), fun i ↦ E.isCompact _, fun i ↦ ?_, hcov, by
    rw [hcov, Subgroup.closure_univ]⟩
  exact ⟨1, E.subset_interior_succ (n₀ + i) (E.subset (Nat.le_add_right n₀ i) (E.mem_find 1))⟩

/-- Every nonempty locally compact second-countable Hausdorff space admits a monotone open
exhaustion by nonempty sets with compact closures. -/
theorem exists_open_compactClosure_exhaustion (G : Type*) [TopologicalSpace G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [Nonempty G] :
    ∃ U : ℕ → Set G, (∀ i, IsOpen (U i)) ∧ (∀ i, IsCompact (closure (U i))) ∧
      Monotone U ∧ (⋃ i, U i = Set.univ) ∧ (∀ i, (U i).Nonempty) := by
  let E : CompactExhaustion G := CompactExhaustion.choice G
  obtain ⟨x₀⟩ := ‹Nonempty G›
  let n₀ : ℕ := E.find x₀
  refine ⟨fun i ↦ interior (E (n₀ + i + 1)), fun _ ↦ isOpen_interior, fun i ↦ ?_,
    fun i j hij ↦ interior_mono (E.subset (by omega)), ?_, fun i ↦ ?_⟩
  · exact (E.isCompact (n₀ + i + 1)).of_isClosed_subset isClosed_closure
      ((E.isCompact (n₀ + i + 1)).isClosed.closure_subset_iff.mpr interior_subset)
  · exact eq_univ_of_forall fun g ↦
      mem_iUnion.mpr ⟨E.find g, E.subset_interior (by omega) (E.mem_find g)⟩
  · exact ⟨x₀, E.subset_interior_succ (n₀ + i) (E.subset (Nat.le_add_right n₀ i) (E.mem_find x₀))⟩

/-- On `Multiplicative ℝ`, the closed unit interval `[0, 1]` is compact, has nonempty interior,
and generates the whole group. -/
theorem isCompact_Icc_zero_one_generates_real :
    let K₀ : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) 1
    IsCompact K₀ ∧ (interior K₀).Nonempty ∧ Subgroup.closure K₀ = ⊤ := by
  intro K₀
  refine ⟨isCompact_Icc.image continuous_ofAdd, ?_, ?_⟩
  · refine ⟨Multiplicative.ofAdd (1 / 2 : ℝ), ?_⟩
    have hsub : Multiplicative.ofAdd '' Set.Ioo (0 : ℝ) 1 ⊆ interior K₀ :=
      interior_maximal (Set.image_mono Set.Ioo_subset_Icc_self) (isOpenMap_ofAdd _ isOpen_Ioo)
    exact hsub ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    let r : ℝ := Multiplicative.toAdd x
    have h1 : Multiplicative.ofAdd (1 : ℝ) ∈ Subgroup.closure K₀ :=
      Subgroup.subset_closure ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hfloor : (Multiplicative.ofAdd (1 : ℝ)) ^ ⌊r⌋ ∈ Subgroup.closure K₀ := zpow_mem h1 ⌊r⌋
    have hfract : Multiplicative.ofAdd (Int.fract r) ∈ Subgroup.closure K₀ :=
      Subgroup.subset_closure ⟨Int.fract r, ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, rfl⟩
    have hprod : (Multiplicative.ofAdd (1 : ℝ)) ^ ⌊r⌋ * Multiplicative.ofAdd (Int.fract r) = x := by
      rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, ← ofAdd_add, Int.floor_add_fract]; rfl
    exact hprod ▸ mul_mem hfloor hfract

/-- On `Multiplicative (Fin n → ℝ)`, the closed unit cube `[0, 1]^n` is compact, has nonempty
interior, and generates the whole group. -/
theorem isCompact_unitCube_generates_piReal (n : ℕ) :
    let K₀ : Set (Multiplicative (Fin n → ℝ)) :=
      Multiplicative.ofAdd '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
    IsCompact K₀ ∧ (interior K₀).Nonempty ∧ Subgroup.closure K₀ = ⊤ := by
  intro K₀
  refine ⟨(isCompact_univ_pi fun _ ↦ isCompact_Icc).image continuous_ofAdd, ?_, ?_⟩
  · refine ⟨Multiplicative.ofAdd (fun _ : Fin n ↦ (1 / 2 : ℝ)), ?_⟩
    have hsub :
        Multiplicative.ofAdd '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ⊆
          interior K₀ :=
      interior_maximal (Set.image_mono (Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self))
        (isOpenMap_ofAdd _ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo))
    exact hsub ⟨fun _ ↦ (1 / 2 : ℝ), fun _ _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    let v : Fin n → ℝ := Multiplicative.toAdd x
    have hsingle : ∀ i : Fin n,
        (Multiplicative.ofAdd (Pi.single i (1 : ℝ) : Fin n → ℝ)) ^ ⌊v i⌋ ∈
          Subgroup.closure K₀ := fun i ↦ by
      have hmem : Multiplicative.ofAdd (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ K₀ := by
        refine ⟨Pi.single i (1 : ℝ), fun j _ ↦ ?_, rfl⟩
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      exact zpow_mem (Subgroup.subset_closure hmem) ⌊v i⌋
    have hint :
        (∏ i : Fin n, (Multiplicative.ofAdd (Pi.single i (1 : ℝ) : Fin n → ℝ)) ^ ⌊v i⌋) ∈
          Subgroup.closure K₀ := Subgroup.prod_mem _ fun i _ ↦ hsingle i
    have hfract : Multiplicative.ofAdd (fun i : Fin n ↦ Int.fract (v i)) ∈ Subgroup.closure K₀ :=
      Subgroup.subset_closure
        ⟨fun i ↦ Int.fract (v i), fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
    have hprod :
        (∏ i : Fin n, (Multiplicative.ofAdd (Pi.single i (1 : ℝ) : Fin n → ℝ)) ^ ⌊v i⌋) *
            Multiplicative.ofAdd (fun i : Fin n ↦ Int.fract (v i)) = x := by
      have hsum_eq :
          (∏ i : Fin n, (Multiplicative.ofAdd (Pi.single i (1 : ℝ) : Fin n → ℝ)) ^ ⌊v i⌋) =
            Multiplicative.ofAdd (fun i : Fin n ↦ (⌊v i⌋ : ℝ)) := by
        simp_rw [← ofAdd_zsmul, ← ofAdd_sum]
        congr 1; ext j; rw [Finset.sum_apply]; simp [Pi.single_apply]
      rw [hsum_eq, ← ofAdd_add]
      have hadd : (fun i : Fin n ↦ (⌊v i⌋ : ℝ)) + (fun i : Fin n ↦ Int.fract (v i)) = v :=
        funext fun i ↦ Int.floor_add_fract (v i)
      rw [hadd]; rfl
    exact hprod ▸ mul_mem hint hfract

/-- On a discrete topological group, the singletons `{g i}` along any surjection `g : ℕ → G`
are compact with nonempty interior, cover `G`, and generate `G`. -/
theorem isCompact_singleton_generates_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {g : ℕ → G} (hg : Function.Surjective g) :
    (∀ i, IsCompact ({g i} : Set G)) ∧ (∀ i, (interior ({g i} : Set G)).Nonempty) ∧
      (⋃ i, ({g i} : Set G)) = Set.univ ∧ Subgroup.closure (⋃ i, ({g i} : Set G)) = ⊤ := by
  have hcov : (⋃ i, ({g i} : Set G)) = Set.univ :=
    eq_univ_of_forall fun x ↦ by obtain ⟨i, hi⟩ := hg x; exact mem_iUnion.mpr ⟨i, hi.symm⟩
  refine ⟨fun _ ↦ isCompact_singleton, fun i ↦ ?_, hcov, by rw [hcov, Subgroup.closure_univ]⟩
  rw [(isOpen_discrete _).interior_eq]; exact singleton_nonempty (g i)

/-- Every countable discrete topological group admits a sequence of singletons `{g i}` forming a
compact generating family with nonempty interiors. -/
theorem exists_compact_singleton_generating_family (G : Type*) [Group G] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] :
    ∃ g : ℕ → G, (∀ i, IsCompact ({g i} : Set G)) ∧ (∀ i, (interior ({g i} : Set G)).Nonempty) ∧
      (⋃ i, ({g i} : Set G)) = Set.univ ∧ Subgroup.closure (⋃ i, ({g i} : Set G)) = ⊤ := by
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  exact ⟨g, isCompact_singleton_generates_discrete hg⟩

end CompactCoversAndRemark

/-! ### 3. Metric `d_G` (`groupWeakDist`) and Partial Pseudometrics `d_G^{(n)}` -/

section GroupWeakDist

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The weak metric `d_G(T, S) = ∑' i, (1 / 2) ^ (i + 1) * sup_{g ∈ K i} d(T g, S g)` on
`MeasureAction G μ`. -/
noncomputable def groupWeakDist [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (T S : MeasureAction G μ) : ℝ :=
  ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ weakDist A (T g) (S g)) '' K i)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».groupWeakDist`. -/
theorem groupWeakDist_def [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (T S : MeasureAction G μ) :
    groupWeakDist A K T S =
      ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ weakDist A (T g) (S g)) '' K i) := rfl

/-- The `n`-th finite partial pseudometric `d_G^{(n)}(T, S)` truncating `groupWeakDist` to
`i ≤ n`. -/
noncomputable def groupWeakDistPartial [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (K : ℕ → Set G) (n : ℕ) (T S : MeasureAction G μ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ weakDist A (T g) (S g)) '' K i)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».groupWeakDistPartial`. -/
theorem groupWeakDistPartial_def [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (n : ℕ) (T S : MeasureAction G μ) :
    groupWeakDistPartial A K n T S =
      ∑ i ∈ Finset.range (n + 1),
        (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ weakDist A (T g) (S g)) '' K i) := rfl

private lemma eq_of_groupDist_eq_zero {ρ : MeasureAlgebraAut μ → MeasureAlgebraAut μ → ℝ}
    {K : ℕ → Set G} {T S : MeasureAction G μ} (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤)
    (hρ0 : ∀ Φ Ψ, 0 ≤ ρ Φ Ψ) (hsep : ∀ Φ Ψ, ρ Φ Ψ = 0 → Φ = Ψ)
    (hle : ∀ i, ∀ g ∈ K i, (1 / 2 : ℝ) ^ (i + 1) * ρ (T g) (S g) ≤ 0) : T = S := by
  have hsub : Subgroup.closure (⋃ i, K i) ≤ T.toMonoidHom.eqLocus S.toMonoidHom := by
    rw [Subgroup.closure_le]
    rintro g hg
    obtain ⟨i, hgi⟩ := mem_iUnion.mp hg
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i + 1) := by positivity
    exact hsep (T g) (S g) (le_antisymm (nonpos_of_mul_nonpos_right (hle i g hgi) hpos) (hρ0 _ _))
  exact MeasureAction.ext fun g ↦ hsub (hK_gen ▸ Subgroup.mem_top g)

section GroupWeakDistFinite

variable [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)

private lemma sSup_weakDist_nonneg (T S : MeasureAction G μ) (i : ℕ) :
    0 ≤ sSup ((fun g ↦ weakDist A (T g) (S g)) '' K i) :=
  sSup_image_nonneg (fun g ↦ weakDist_nonneg A (T g) (S g)) (K i)

theorem groupWeakDist_nonneg (T S : MeasureAction G μ) : 0 ≤ groupWeakDist A K T S :=
  tsum_nonneg fun i ↦ mul_nonneg (by positivity) (sSup_weakDist_nonneg A K T S i)

@[simp, grind =]
theorem groupWeakDist_self (T : MeasureAction G μ) : groupWeakDist A K T T = 0 := by
  rw [groupWeakDist_def]; simp_rw [weakDist_self, sSup_image_zero]; simp

theorem groupWeakDist_comm (T S : MeasureAction G μ) :
    groupWeakDist A K T S = groupWeakDist A K S T :=
  tsum_congr fun i ↦ by simp_rw [weakDist_comm A (T _) (S _)]

theorem groupWeakDistPartial_nonneg (n : ℕ) (T S : MeasureAction G μ) :
    0 ≤ groupWeakDistPartial A K n T S :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (sSup_weakDist_nonneg A K T S i)

@[simp, grind =]
theorem groupWeakDistPartial_self (n : ℕ) (T : MeasureAction G μ) :
    groupWeakDistPartial A K n T T = 0 := by
  rw [groupWeakDistPartial_def]; simp_rw [weakDist_self, sSup_image_zero]; simp

theorem groupWeakDistPartial_comm (n : ℕ) (T S : MeasureAction G μ) :
    groupWeakDistPartial A K n T S = groupWeakDistPartial A K n S T :=
  Finset.sum_congr rfl fun i _ ↦ by simp_rw [weakDist_comm A (T _) (S _)]

theorem groupWeakDistPartial_mono {n m : ℕ} (hnm : n ≤ m) (T S : MeasureAction G μ) :
    groupWeakDistPartial A K n T S ≤ groupWeakDistPartial A K m T S :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnm))
    fun i _ _ ↦ mul_nonneg (by positivity) (sSup_weakDist_nonneg A K T S i)

theorem isIncreasingSeq_groupWeakDistPartial : IsIncreasingSeq (groupWeakDistPartial A K) :=
  fun _ _ hnm T S ↦ groupWeakDistPartial_mono A K hnm T S

end GroupWeakDistFinite

section GroupWeakDistProb

variable [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)

private lemma sSup_weakDist_le_two (T S : MeasureAction G μ) (i : ℕ) :
    sSup ((fun g ↦ weakDist A (T g) (S g)) '' K i) ≤ 2 :=
  sSup_image_le zero_le_two fun g _ ↦ weakDist_le_two A (T g) (S g)

private lemma sSup_weakDist_triangle (T U S : MeasureAction G μ) (i : ℕ) :
    sSup ((fun g ↦ weakDist A (T g) (S g)) '' K i) ≤
      sSup ((fun g ↦ weakDist A (T g) (U g)) '' K i) +
        sSup ((fun g ↦ weakDist A (U g) (S g)) '' K i) :=
  sSup_image_triangle (fun g ↦ weakDist_nonneg A (T g) (U g))
    (fun g ↦ weakDist_nonneg A (U g) (S g)) (fun g ↦ weakDist_le_two A (T g) (U g))
    (fun g ↦ weakDist_le_two A (U g) (S g)) (fun g ↦ weakDist_triangle A (T g) (U g) (S g)) (K i)

/-- Summability of the series defining `Papers.«arxiv-2412.12352».groupWeakDist`. -/
theorem summable_groupWeakDist (T S : MeasureAction G μ) :
    Summable (fun i : ℕ ↦
      (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ weakDist A (T g) (S g)) '' K i)) :=
  summable_weighted_of_le (sSup_weakDist_nonneg A K T S) (sSup_weakDist_le_two A K T S)

theorem groupWeakDist_triangle (T U S : MeasureAction G μ) :
    groupWeakDist A K T S ≤ groupWeakDist A K T U + groupWeakDist A K U S :=
  weighted_tsum_triangle (sSup_weakDist_nonneg A K T S) (sSup_weakDist_nonneg A K T U)
    (sSup_weakDist_nonneg A K U S) (sSup_weakDist_le_two A K T S) (sSup_weakDist_le_two A K T U)
    (sSup_weakDist_le_two A K U S) (sSup_weakDist_triangle A K T U S)

/-- Uniform upper bound `d_G(T, S) ≤ 2` on a probability space. -/
theorem groupWeakDist_le_two (T S : MeasureAction G μ) : groupWeakDist A K T S ≤ 2 :=
  weighted_tsum_le (sSup_weakDist_nonneg A K T S) (sSup_weakDist_le_two A K T S)

/-- Pointwise bound on `K i` from `groupWeakDist`. -/
theorem weakDist_le_of_groupWeakDist (T S : MeasureAction G μ) {i : ℕ} {g : G} (hg : g ∈ K i) :
    (1 / 2 : ℝ) ^ (i + 1) * weakDist A (T g) (S g) ≤ groupWeakDist A K T S :=
  (mul_le_mul_of_nonneg_left (le_sSup_image_of_mem (fun h ↦ weakDist_le_two A (T h) (S h)) hg)
    (by positivity)).trans
    ((summable_groupWeakDist A K T S).le_tsum i fun k _ ↦
      mul_nonneg (by positivity) (sSup_weakDist_nonneg A K T S k))

theorem isPseudometricFun_groupWeakDist : IsPseudometricFun (groupWeakDist A K) :=
  ⟨groupWeakDist_self A K, groupWeakDist_comm A K, groupWeakDist_triangle A K⟩

theorem groupWeakDistPartial_triangle (n : ℕ) (T U S : MeasureAction G μ) :
    groupWeakDistPartial A K n T S ≤
      groupWeakDistPartial A K n T U + groupWeakDistPartial A K n U S :=
  weighted_sum_triangle (sSup_weakDist_triangle A K T U S) n

theorem isPseudometricFun_groupWeakDistPartial (n : ℕ) :
    IsPseudometricFun (groupWeakDistPartial A K n) :=
  ⟨groupWeakDistPartial_self A K n, groupWeakDistPartial_comm A K n,
   groupWeakDistPartial_triangle A K n⟩

theorem groupWeakDistPartial_le_groupWeakDist (n : ℕ) (T S : MeasureAction G μ) :
    groupWeakDistPartial A K n T S ≤ groupWeakDist A K T S :=
  (summable_groupWeakDist A K T S).sum_le_tsum (Finset.range (n + 1))
    fun i _ ↦ mul_nonneg (by positivity) (sSup_weakDist_nonneg A K T S i)

/-- Pointwise bound on `K i` (`i ≤ n`) from `groupWeakDistPartial`. -/
theorem weakDist_le_of_groupWeakDistPartial (n : ℕ) (T S : MeasureAction G μ) {i : ℕ}
    (hi : i ∈ Finset.range (n + 1)) {g : G} (hg : g ∈ K i) :
    (1 / 2 : ℝ) ^ (i + 1) * weakDist A (T g) (S g) ≤ groupWeakDistPartial A K n T S := by
  rw [groupWeakDistPartial_def]
  exact (mul_le_mul_of_nonneg_left
    (le_sSup_image_of_mem (fun h ↦ weakDist_le_two A (T h) (S h)) hg) (by positivity)).trans
    (Finset.single_le_sum (f := fun j ↦ (1 / 2 : ℝ) ^ (j + 1) *
      sSup ((fun h ↦ weakDist A (T h) (S h)) '' K j))
      (fun j _ ↦ mul_nonneg (by positivity) (sSup_weakDist_nonneg A K T S j)) hi)

/-- Uniform tail estimate for `d_G^{(n)}`: `d_G(T, S) - d_G^{(n)}(T, S) ≤ (1 / 2) ^ n`. -/
theorem groupWeakDist_sub_partial_le (n : ℕ) (T S : MeasureAction G μ) :
    groupWeakDist A K T S - groupWeakDistPartial A K n T S ≤ (1 / 2 : ℝ) ^ n :=
  (weighted_tsum_sub_partial_le (sSup_weakDist_nonneg A K T S)
    (sSup_weakDist_le_two A K T S) n).trans_eq (by rw [pow_succ']; ring)

/-- The finite partial pseudometrics `d_G^{(n)}` converge uniformly to `d_G`. -/
theorem tendstoUniformlyTo_groupWeakDistPartial :
    TendstoUniformlyTo (groupWeakDistPartial A K) (groupWeakDist A K) :=
  tendstoUniformlyTo_of_bound (groupWeakDistPartial_le_groupWeakDist A K)
    ⟨fun n ↦ (1 / 2 : ℝ) ^ n,
     tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num),
     groupWeakDist_sub_partial_le A K⟩

/-- Point separation for `groupWeakDist`: when `A` has dense range and `⋃ i, K i` generates `G`,
`groupWeakDist A K T S = 0 ↔ T = S`. -/
theorem groupWeakDist_eq_zero_iff (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) {T S : MeasureAction G μ} :
    groupWeakDist A K T S = 0 ↔ T = S :=
  ⟨fun h0 ↦ eq_of_groupDist_eq_zero hK_gen (weakDist_nonneg A)
    (fun _ _ h ↦ (weakDist_eq_zero_iff hA).mp h)
    (fun _ _ hg ↦ (weakDist_le_of_groupWeakDist A K T S hg).trans_eq h0),
   fun h ↦ h ▸ groupWeakDist_self A K T⟩

/-- Metric space structure on `MeasureAction G μ` induced by `groupWeakDist A K`
(non-instance). -/
@[instance_reducible]
noncomputable def groupWeakDistMetricSpace (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) : MetricSpace (MeasureAction G μ) :=
  (isPseudometricFun_groupWeakDist A K).toMetricSpace
    fun _ _ h ↦ (groupWeakDist_eq_zero_iff A K hA hK_gen).mp h

/-- Neighborhood basis at `T` for the `d_G`-topology formed by partial pseudometric balls
`pball (groupWeakDistPartial A K n) T ε`. -/
theorem hasBasis_nhds_groupWeakDistPartial (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) (T : MeasureAction G μ) :
    (@nhds (MeasureAction G μ)
      (groupWeakDistMetricSpace A K hA hK_gen).toUniformSpace.toTopologicalSpace T).HasBasis
      (fun p : ℕ × ℝ ↦ 0 < p.2) (fun p ↦ pball (groupWeakDistPartial A K p.1) T p.2) := by
  let _ : MetricSpace (MeasureAction G μ) := groupWeakDistMetricSpace A K hA hK_gen
  exact hasBasis_nhds_pball_of_tendstoUniformlyTo (isPseudometricFun_groupWeakDistPartial A K)
    (isIncreasingSeq_groupWeakDistPartial A K) (tendstoUniformlyTo_groupWeakDistPartial A K) T

/-- Topological basis for the `d_G`-topology formed by partial pseudometric balls
`pball (groupWeakDistPartial A K n) T ε`. -/
theorem isTopologicalBasis_groupWeakDistPartial (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @IsTopologicalBasis (MeasureAction G μ)
      (groupWeakDistMetricSpace A K hA hK_gen).toUniformSpace.toTopologicalSpace
      {U : Set (MeasureAction G μ) | ∃ (n : ℕ) (T : MeasureAction G μ) (ε : ℝ),
        0 < ε ∧ U = pball (groupWeakDistPartial A K n) T ε} := by
  let _ : MetricSpace (MeasureAction G μ) := groupWeakDistMetricSpace A K hA hK_gen
  exact isTopologicalBasis_pball_of_tendstoUniformlyTo (isPseudometricFun_groupWeakDistPartial A K)
    (isIncreasingSeq_groupWeakDistPartial A K) (tendstoUniformlyTo_groupWeakDistPartial A K)

end GroupWeakDistProb

end GroupWeakDist

/-! ### 4. Completeness and Separability of `(MeasureAction G μ, d_G)` -/

section CompletenessAndSeparability

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Completeness of `(MeasureAction G μ, groupWeakDist A K)` for any topological group `G`, dense
sequence `A` in `MeasureAlgebra μ`, and generating family `K` having at least one set with
nonempty interior. -/
theorem completeSpace_groupWeakDistMetricSpace [IsTopologicalGroup G]
    (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (hA : DenseRange A)
    (hK_int : ∃ i, (interior (K i)).Nonempty) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @CompleteSpace (MeasureAction G μ) (groupWeakDistMetricSpace A K hA hK_gen).toUniformSpace := by
  classical
  let _ : MetricSpace (MeasureAction G μ) := groupWeakDistMetricSpace A K hA hK_gen
  refine Metric.complete_of_cauchySeq_tendsto fun T hT_cauchy ↦ ?_
  have hT_eps : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, groupWeakDist A K (T m) (T n) < ε :=
    Metric.cauchySeq_iff.mp hT_cauchy
  let H : Subgroup G :=
    { carrier := {g : G | ∃ Φ : MeasureAlgebraAut μ, Tendsto (fun n ↦ T n g) atTop (𝓝 Φ)}
      one_mem' := ⟨1, by simp only [MeasureAction.map_one]; exact tendsto_const_nhds⟩
      mul_mem' := by
        rintro g h ⟨Φ, hΦ⟩ ⟨Ψ, hΨ⟩
        exact ⟨Φ * Ψ, by simp only [MeasureAction.map_mul]; exact hΦ.mul hΨ⟩
      inv_mem' := by
        rintro g ⟨Φ, hΦ⟩
        exact ⟨Φ⁻¹, by simp only [MeasureAction.map_inv]; exact hΦ.inv⟩ }
  have hK_le : Subgroup.closure (⋃ i, K i) ≤ H := by
    rw [Subgroup.closure_le]
    rintro g hg
    obtain ⟨i, hgi⟩ := mem_iUnion.mp hg
    let _ : MetricSpace (MeasureAlgebraAut μ) := weakDistMetricSpace hA
    have _ : CompleteSpace (MeasureAlgebraAut μ) := completeSpace_weakDistMetricSpace hA
    have hcauchy_g : CauchySeq (fun n ↦ T n g) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hT_eps ((1 / 2 : ℝ) ^ (i + 1) * ε) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hle := (weakDist_le_of_groupWeakDist A K (T m) (T n) hgi).trans_lt (hN m hm n hn)
      exact lt_of_mul_lt_mul_left hle (by positivity)
    exact cauchySeq_tendsto_of_complete hcauchy_g
  choose F hF using fun g : G ↦ hK_le (hK_gen ▸ Subgroup.mem_top g)
  let φ : G →* MeasureAlgebraAut μ :=
    { toFun := F
      map_one' := tendsto_nhds_unique (hF 1)
        (by simp only [MeasureAction.map_one]; exact tendsto_const_nhds)
      map_mul' := fun g h ↦ tendsto_nhds_unique (hF (g * h))
        (by simp only [MeasureAction.map_mul]; exact (hF g).mul (hF h)) }
  have hunif : ∀ (i : ℕ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ m ≥ N, ∀ g ∈ K i, weakDist A (T m g) (φ g) ≤ ε := by
    intro i ε hε
    obtain ⟨N, hN⟩ := hT_eps ((1 / 2 : ℝ) ^ (i + 1) * ε) (by positivity)
    refine ⟨N, fun m hm g hg ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
    obtain ⟨M, hM⟩ :=
      Metric.tendsto_atTop.mp ((tendsto_weak_iff_tendsto_weakDist hA).mp (hF g)) δ hδ
    let n := max N M
    have h1 : weakDist A (T m g) (T n g) < ε :=
      lt_of_mul_lt_mul_left ((weakDist_le_of_groupWeakDist A K (T m) (T n) hg).trans_lt
        (hN m hm n (le_max_left N M))) (by positivity)
    have h2 : weakDist A (T n g) (φ g) < δ := by
      change weakDist A (T n g) (F g) < δ
      simpa only [Real.dist_0_eq_abs, abs_of_nonneg (weakDist_nonneg A _ _)] using
        hM n (le_max_right N M)
    linarith [weakDist_triangle A (T m g) (T n g) (φ g)]
  obtain ⟨i₀, g₀, hg₀⟩ := hK_int
  have hcont_g₀ : ContinuousAt φ g₀ := by
    rw [ContinuousAt, tendsto_weak_iff_tendsto_weakDist hA, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif i₀ (ε / 3) (by positivity)
    have hTN_nhds := Metric.tendsto_nhds.mp
      ((tendsto_weak_iff_tendsto_weakDist hA).mp ((T N).continuous.continuousAt (x := g₀)))
      (ε / 3) (by positivity)
    filter_upwards [mem_interior_iff_mem_nhds.mp hg₀, hTN_nhds] with g hgK hgN
    rw [Real.dist_0_eq_abs, abs_of_nonneg (weakDist_nonneg A _ _)] at hgN ⊢
    have h1 : weakDist A (φ g) (T N g) ≤ ε / 3 := by rw [weakDist_comm]; exact hN N le_rfl g hgK
    have h3 : weakDist A (T N g₀) (φ g₀) ≤ ε / 3 := hN N le_rfl g₀ (interior_subset hg₀)
    linarith [weakDist_triangle A (φ g) (T N g) (φ g₀), weakDist_triangle A (T N g) (T N g₀) (φ g₀)]
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro g
    have heq : (φ : G → MeasureAlgebraAut μ) =
        (fun Ψ ↦ φ (g * g₀⁻¹) * Ψ) ∘ φ ∘ (fun h ↦ g₀ * g⁻¹ * h) := funext fun h ↦ by
      simp only [comp_apply, ← map_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
    rw [heq]
    have hcont_at : ContinuousAt φ (g₀ * g⁻¹ * g) := by rwa [show g₀ * g⁻¹ * g = g₀ by simp]
    exact (continuous_const.mul continuous_id).continuousAt.comp
      (hcont_at.comp (continuous_const.mul continuous_id).continuousAt)
  let Tlim : MeasureAction G μ := MeasureAction.ofContinuousHom φ hφ_cont
  refine ⟨Tlim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  choose N hN using fun i : ℕ ↦ hunif i (ε / 2) (half_pos hε)
  refine ⟨(Finset.range (n + 1)).sup N, fun m hm ↦ ?_⟩
  change groupWeakDist A K (T m) Tlim < ε
  have hpart : groupWeakDistPartial A K n (T m) Tlim < ε / 2 := by
    rw [groupWeakDistPartial_def]
    have hle_sum :
        ∑ i ∈ Finset.range (n + 1),
            (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ weakDist A (T m g) (Tlim g)) '' K i) ≤
          ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * (ε / 2) :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (sSup_image_le (half_pos hε).le fun g hg ↦ hN i m ((Finset.le_sup hi).trans hm) g hg)
        (by positivity)
    exact (hle_sum.trans_eq (Finset.sum_mul _ _ _).symm).trans_lt
      ((mul_lt_mul_of_pos_right (sum_half_pow_range_lt_one n) (half_pos hε)).trans_eq (one_mul _))
  linarith [groupWeakDist_sub_partial_le A K n (T m) Tlim]

/-- Separability of `(MeasureAction G μ, groupWeakDist A K)` for any second-countable topological
group `G`, dense sequence `A` in `MeasureAlgebra μ`, and compact generating family `K`. -/
theorem separableSpace_groupWeakDistMetricSpace [SecondCountableTopology G]
    (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (hA : DenseRange A)
    (hK_compact : ∀ i, IsCompact (K i)) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @SeparableSpace (MeasureAction G μ)
      (groupWeakDistMetricSpace A K hA hK_gen).toUniformSpace.toTopologicalSpace := by
  classical
  let _ : MetricSpace (MeasureAction G μ) := groupWeakDistMetricSpace A K hA hK_gen
  refine separableSpace_of_tendstoUniformlyTo_cover
    (tendstoUniformlyTo_groupWeakDistPartial A K) fun n ε hε ↦ ?_
  let Kn : Set G := ⋃ i ∈ Finset.range (n + 1), K i
  have hKn_compact : IsCompact Kn :=
    (Finset.finite_toSet (Finset.range (n + 1))).isCompact_biUnion fun i _ ↦ hK_compact i
  let B : Set (Set G) := TopologicalSpace.countableBasis G
  have hB_basis : IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis G
  have _ : Countable B := (TopologicalSpace.countable_countableBasis G).to_subtype
  have _ : SeparableSpace (MeasureAlgebraAut μ) := separableSpace_weakDistMetricSpace hA
  let Φ : ℕ → MeasureAlgebraAut μ := TopologicalSpace.denseSeq (MeasureAlgebraAut μ)
  have hΦ : DenseRange Φ := TopologicalSpace.denseRange_denseSeq (MeasureAlgebraAut μ)
  let U : (Σ f : Finset B, (f → ℕ)) → Set (MeasureAction G μ) := fun ⟨f, m⟩ ↦
    {T : MeasureAction G μ | Kn ⊆ (⋃ V ∈ f, (V : Set G)) ∧
      ∀ V : f, ∀ g ∈ (V.1 : Set G), weakDist A (T g) (Φ (m V)) < ε / 3}
  refine ⟨Σ f : Finset B, (f → ℕ), inferInstance, U, ?_, ?_⟩
  · refine eq_univ_of_forall fun T ↦ mem_iUnion.mpr ?_
    let J := {V : B // ∃ m : ℕ, ∀ g ∈ (V : Set G), weakDist A (T g) (Φ m) < ε / 3}
    have hcov : Kn ⊆ ⋃ V : J, (V.1 : Set G) := fun g _ ↦ by
      have hnhds : {Ψ : MeasureAlgebraAut μ | weakDist A (T g) Ψ < ε / 3} ∈ 𝓝 (T g) :=
        (hasBasis_nhds_weakDist hA (T g)).mem_of_mem (by positivity)
      obtain ⟨_, hm, m, rfl⟩ := mem_closure_iff_nhds.mp (hΦ (T g)) _ hnhds
      have hW_open : IsOpen {h : G | weakDist A (T h) (Φ m) < ε / 3} := by
        let _ : MetricSpace (MeasureAlgebraAut μ) := weakDistMetricSpace hA
        exact (Metric.isOpen_ball (x := Φ m) (ε := ε / 3)).preimage T.continuous
      obtain ⟨V, hVB, hgV, hVW⟩ := hB_basis.mem_nhds_iff.mp (hW_open.mem_nhds hm)
      exact mem_iUnion.mpr ⟨⟨⟨V, hVB⟩, m, fun h hh ↦ hVW hh⟩, hgV⟩
    obtain ⟨t, ht⟩ := hKn_compact.elim_finite_subcover (fun V : J ↦ (V.1 : Set G))
      (fun V ↦ TopologicalSpace.isOpen_of_mem_countableBasis V.1.2) hcov
    let f : Finset B := t.image Subtype.val
    have hf_cov : Kn ⊆ ⋃ V ∈ f, (V : Set G) := fun g hg ↦ by
      obtain ⟨j, hj, hgj⟩ := mem_iUnion₂.mp (ht hg)
      exact mem_iUnion₂.mpr ⟨j.1, Finset.mem_image_of_mem _ hj, hgj⟩
    have hf_ex : ∀ V : f, ∃ m : ℕ, ∀ g ∈ (V.1 : Set G), weakDist A (T g) (Φ m) < ε / 3 := by
      intro V; obtain ⟨j, _, hjV⟩ := Finset.mem_image.mp V.2; exact hjV ▸ j.2
    choose m hm using hf_ex
    exact ⟨⟨f, m⟩, hf_cov, hm⟩
  · rintro ⟨f, m⟩ T ⟨hT_cov, hT_ball⟩ S ⟨_, hS_ball⟩
    rw [groupWeakDistPartial_def]
    have hle_sum :
        ∑ i ∈ Finset.range (n + 1),
            (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ weakDist A (T g) (S g)) '' K i) ≤
          ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * (2 * ε / 3) := by
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine sSup_image_le (by positivity) fun g hg ↦ ?_
      obtain ⟨V, hVf, hgV⟩ := mem_iUnion₂.mp (hT_cov (mem_iUnion₂.mpr ⟨i, hi, hg⟩))
      have h1 : weakDist A (T g) (Φ (m ⟨V, hVf⟩)) < ε / 3 := hT_ball ⟨V, hVf⟩ g hgV
      have h2 : weakDist A (Φ (m ⟨V, hVf⟩)) (S g) < ε / 3 := by
        rw [weakDist_comm]; exact hS_ball ⟨V, hVf⟩ g hgV
      linarith [weakDist_triangle A (T g) (Φ (m ⟨V, hVf⟩)) (S g)]
    have hlt := (hle_sum.trans_eq (Finset.sum_mul _ _ _).symm).trans_lt
      (mul_lt_mul_of_pos_right (sum_half_pow_range_lt_one n) (by positivity))
    linarith

end CompletenessAndSeparability

/-! ### 5. Weak-Operator Group Metric `a_G`, Partial Pseudometrics, and Topological Equivalence -/

section GroupWotDist

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The weak-operator metric `a_G(T, S) = ∑' i, (1 / 2) ^ (i + 1) * sup_{g ∈ K i} a(T g, S g)` on
`MeasureAction G μ`. -/
noncomputable def groupWotDist (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (T S : MeasureAction G μ) : ℝ :=
  ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ wotDist A (T g) (S g)) '' K i)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».groupWotDist`. -/
theorem groupWotDist_def (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)
    (T S : MeasureAction G μ) :
    groupWotDist A K T S =
      ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ wotDist A (T g) (S g)) '' K i) := rfl

/-- The `n`-th finite partial pseudometric `a_G^{(n)}(T, S)` truncating `groupWotDist` to
`i ≤ n`. -/
noncomputable def groupWotDistPartial (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (n : ℕ)
    (T S : MeasureAction G μ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ wotDist A (T g) (S g)) '' K i)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».groupWotDistPartial`. -/
theorem groupWotDistPartial_def (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (n : ℕ)
    (T S : MeasureAction G μ) :
    groupWotDistPartial A K n T S =
      ∑ i ∈ Finset.range (n + 1),
        (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ wotDist A (T g) (S g)) '' K i) := rfl

/-- The doubly truncated partial pseudometric
`a_G^{(n, k)}(T, S) = ∑_{i ≤ n} (1 / 2) ^ (i + 1) * sup_{g ∈ K i} a_k(T g, S g)`. -/
noncomputable def groupWotDistPartial₂ (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (n k : ℕ)
    (T S : MeasureAction G μ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ wotDistPartial A k (T g) (S g)) '' K i)

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».groupWotDistPartial₂`. -/
theorem groupWotDistPartial₂_def (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G) (n k : ℕ)
    (T S : MeasureAction G μ) :
    groupWotDistPartial₂ A K n k T S =
      ∑ i ∈ Finset.range (n + 1),
        (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ wotDistPartial A k (T g) (S g)) '' K i) := rfl

section GroupWotDistBasic

variable (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)

private lemma sSup_wotDist_nonneg (T S : MeasureAction G μ) (i : ℕ) :
    0 ≤ sSup ((fun g ↦ wotDist A (T g) (S g)) '' K i) :=
  sSup_image_nonneg (fun g ↦ wotDist_nonneg A (T g) (S g)) (K i)

private lemma sSup_wotDistPartial_nonneg (k : ℕ) (T S : MeasureAction G μ) (i : ℕ) :
    0 ≤ sSup ((fun g ↦ wotDistPartial A k (T g) (S g)) '' K i) :=
  sSup_image_nonneg (fun g ↦ wotDistPartial_nonneg A k (T g) (S g)) (K i)

theorem groupWotDist_nonneg (T S : MeasureAction G μ) : 0 ≤ groupWotDist A K T S :=
  tsum_nonneg fun i ↦ mul_nonneg (by positivity) (sSup_wotDist_nonneg A K T S i)

@[simp, grind =]
theorem groupWotDist_self (T : MeasureAction G μ) : groupWotDist A K T T = 0 := by
  rw [groupWotDist_def]; simp_rw [wotDist_self, sSup_image_zero]; simp

theorem groupWotDist_comm (T S : MeasureAction G μ) :
    groupWotDist A K T S = groupWotDist A K S T :=
  tsum_congr fun i ↦ by simp_rw [wotDist_comm A (T _) (S _)]

theorem groupWotDistPartial_nonneg (n : ℕ) (T S : MeasureAction G μ) :
    0 ≤ groupWotDistPartial A K n T S :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (sSup_wotDist_nonneg A K T S i)

@[simp, grind =]
theorem groupWotDistPartial_self (n : ℕ) (T : MeasureAction G μ) :
    groupWotDistPartial A K n T T = 0 := by
  rw [groupWotDistPartial_def]; simp_rw [wotDist_self, sSup_image_zero]; simp

theorem groupWotDistPartial_comm (n : ℕ) (T S : MeasureAction G μ) :
    groupWotDistPartial A K n T S = groupWotDistPartial A K n S T :=
  Finset.sum_congr rfl fun i _ ↦ by simp_rw [wotDist_comm A (T _) (S _)]

theorem groupWotDistPartial_mono {n m : ℕ} (hnm : n ≤ m) (T S : MeasureAction G μ) :
    groupWotDistPartial A K n T S ≤ groupWotDistPartial A K m T S :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnm))
    fun i _ _ ↦ mul_nonneg (by positivity) (sSup_wotDist_nonneg A K T S i)

theorem isIncreasingSeq_groupWotDistPartial : IsIncreasingSeq (groupWotDistPartial A K) :=
  fun _ _ hnm T S ↦ groupWotDistPartial_mono A K hnm T S

theorem groupWotDistPartial₂_nonneg (n k : ℕ) (T S : MeasureAction G μ) :
    0 ≤ groupWotDistPartial₂ A K n k T S :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (sSup_wotDistPartial_nonneg A K k T S i)

@[simp, grind =]
theorem groupWotDistPartial₂_self (n k : ℕ) (T : MeasureAction G μ) :
    groupWotDistPartial₂ A K n k T T = 0 := by
  rw [groupWotDistPartial₂_def]; simp_rw [wotDistPartial_self, sSup_image_zero]; simp

theorem groupWotDistPartial₂_comm (n k : ℕ) (T S : MeasureAction G μ) :
    groupWotDistPartial₂ A K n k T S = groupWotDistPartial₂ A K n k S T :=
  Finset.sum_congr rfl fun i _ ↦ by simp_rw [wotDistPartial_comm A k (T _) (S _)]

theorem groupWotDistPartial₂_mono_left {n m : ℕ} (hnm : n ≤ m) (k : ℕ)
    (T S : MeasureAction G μ) :
    groupWotDistPartial₂ A K n k T S ≤ groupWotDistPartial₂ A K m k T S :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnm))
    fun i _ _ ↦ mul_nonneg (by positivity) (sSup_wotDistPartial_nonneg A K k T S i)

end GroupWotDistBasic

section GroupWotDistProb

variable [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ) (K : ℕ → Set G)

private lemma sSup_wotDist_le_one (T S : MeasureAction G μ) (i : ℕ) :
    sSup ((fun g ↦ wotDist A (T g) (S g)) '' K i) ≤ 1 :=
  sSup_image_le zero_le_one fun g _ ↦ wotDist_le_one A (T g) (S g)

private lemma sSup_wotDist_triangle (T U S : MeasureAction G μ) (i : ℕ) :
    sSup ((fun g ↦ wotDist A (T g) (S g)) '' K i) ≤
      sSup ((fun g ↦ wotDist A (T g) (U g)) '' K i) +
        sSup ((fun g ↦ wotDist A (U g) (S g)) '' K i) :=
  sSup_image_triangle (fun g ↦ wotDist_nonneg A (T g) (U g))
    (fun g ↦ wotDist_nonneg A (U g) (S g)) (fun g ↦ wotDist_le_one A (T g) (U g))
    (fun g ↦ wotDist_le_one A (U g) (S g)) (fun g ↦ wotDist_triangle A (T g) (U g) (S g)) (K i)

private lemma wotDistPartial_le_one (k : ℕ) (Φ Ψ : MeasureAlgebraAut μ) :
    wotDistPartial A k Φ Ψ ≤ 1 :=
  (wotDistPartial_le_wotDist A k Φ Ψ).trans (wotDist_le_one A Φ Ψ)

private lemma sSup_wotDistPartial_triangle (k : ℕ) (T U S : MeasureAction G μ) (i : ℕ) :
    sSup ((fun g ↦ wotDistPartial A k (T g) (S g)) '' K i) ≤
      sSup ((fun g ↦ wotDistPartial A k (T g) (U g)) '' K i) +
        sSup ((fun g ↦ wotDistPartial A k (U g) (S g)) '' K i) :=
  sSup_image_triangle (fun g ↦ wotDistPartial_nonneg A k (T g) (U g))
    (fun g ↦ wotDistPartial_nonneg A k (U g) (S g))
    (fun g ↦ wotDistPartial_le_one A k (T g) (U g))
    (fun g ↦ wotDistPartial_le_one A k (U g) (S g))
    (fun g ↦ wotDistPartial_triangle A k (T g) (U g) (S g)) (K i)

/-- Summability of the series defining `Papers.«arxiv-2412.12352».groupWotDist`. -/
theorem summable_groupWotDist (T S : MeasureAction G μ) :
    Summable (fun i : ℕ ↦
      (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ wotDist A (T g) (S g)) '' K i)) :=
  summable_weighted_of_le (sSup_wotDist_nonneg A K T S) (sSup_wotDist_le_one A K T S)

theorem groupWotDist_triangle (T U S : MeasureAction G μ) :
    groupWotDist A K T S ≤ groupWotDist A K T U + groupWotDist A K U S :=
  weighted_tsum_triangle (sSup_wotDist_nonneg A K T S) (sSup_wotDist_nonneg A K T U)
    (sSup_wotDist_nonneg A K U S) (sSup_wotDist_le_one A K T S) (sSup_wotDist_le_one A K T U)
    (sSup_wotDist_le_one A K U S) (sSup_wotDist_triangle A K T U S)

/-- Uniform upper bound `a_G(T, S) ≤ 1` on a probability space. -/
theorem groupWotDist_le_one (T S : MeasureAction G μ) : groupWotDist A K T S ≤ 1 :=
  weighted_tsum_le (sSup_wotDist_nonneg A K T S) (sSup_wotDist_le_one A K T S)

/-- Comparison inequality `a_G(T, S) ≤ d_G(T, S)`. -/
theorem groupWotDist_le_groupWeakDist (T S : MeasureAction G μ) :
    groupWotDist A K T S ≤ groupWeakDist A K T S :=
  (summable_groupWotDist A K T S).tsum_le_tsum
    (fun i ↦ mul_le_mul_of_nonneg_left
      (sSup_image_mono (fun g ↦ weakDist_nonneg A (T g) (S g))
        (fun g ↦ weakDist_le_two A (T g) (S g)) (fun g ↦ wotDist_le_weakDist A (T g) (S g)) (K i))
      (by positivity))
    (summable_groupWeakDist A K T S)

/-- Pointwise bound on `K i` from `groupWotDist`. -/
theorem wotDist_le_of_groupWotDist (T S : MeasureAction G μ) {i : ℕ} {g : G} (hg : g ∈ K i) :
    (1 / 2 : ℝ) ^ (i + 1) * wotDist A (T g) (S g) ≤ groupWotDist A K T S :=
  (mul_le_mul_of_nonneg_left (le_sSup_image_of_mem (fun h ↦ wotDist_le_one A (T h) (S h)) hg)
    (by positivity)).trans
    ((summable_groupWotDist A K T S).le_tsum i fun k _ ↦
      mul_nonneg (by positivity) (sSup_wotDist_nonneg A K T S k))

theorem isPseudometricFun_groupWotDist : IsPseudometricFun (groupWotDist A K) :=
  ⟨groupWotDist_self A K, groupWotDist_comm A K, groupWotDist_triangle A K⟩

theorem groupWotDistPartial_triangle (n : ℕ) (T U S : MeasureAction G μ) :
    groupWotDistPartial A K n T S ≤
      groupWotDistPartial A K n T U + groupWotDistPartial A K n U S :=
  weighted_sum_triangle (sSup_wotDist_triangle A K T U S) n

theorem isPseudometricFun_groupWotDistPartial (n : ℕ) :
    IsPseudometricFun (groupWotDistPartial A K n) :=
  ⟨groupWotDistPartial_self A K n, groupWotDistPartial_comm A K n,
   groupWotDistPartial_triangle A K n⟩

theorem groupWotDistPartial_le_groupWotDist (n : ℕ) (T S : MeasureAction G μ) :
    groupWotDistPartial A K n T S ≤ groupWotDist A K T S :=
  (summable_groupWotDist A K T S).sum_le_tsum (Finset.range (n + 1))
    fun i _ ↦ mul_nonneg (by positivity) (sSup_wotDist_nonneg A K T S i)

theorem groupWotDistPartial_le_groupWeakDistPartial (n : ℕ) (T S : MeasureAction G μ) :
    groupWotDistPartial A K n T S ≤ groupWeakDistPartial A K n T S :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (sSup_image_mono (fun g ↦ weakDist_nonneg A (T g) (S g))
      (fun g ↦ weakDist_le_two A (T g) (S g)) (fun g ↦ wotDist_le_weakDist A (T g) (S g)) (K i))
    (by positivity)

/-- Pointwise bound on `K i` (`i ≤ n`) from `groupWotDistPartial`. -/
theorem wotDist_le_of_groupWotDistPartial (n : ℕ) (T S : MeasureAction G μ) {i : ℕ}
    (hi : i ∈ Finset.range (n + 1)) {g : G} (hg : g ∈ K i) :
    (1 / 2 : ℝ) ^ (i + 1) * wotDist A (T g) (S g) ≤ groupWotDistPartial A K n T S := by
  rw [groupWotDistPartial_def]
  exact (mul_le_mul_of_nonneg_left
    (le_sSup_image_of_mem (fun h ↦ wotDist_le_one A (T h) (S h)) hg) (by positivity)).trans
    (Finset.single_le_sum (f := fun j ↦ (1 / 2 : ℝ) ^ (j + 1) *
      sSup ((fun h ↦ wotDist A (T h) (S h)) '' K j))
      (fun j _ ↦ mul_nonneg (by positivity) (sSup_wotDist_nonneg A K T S j)) hi)

/-- Uniform tail estimate for `a_G^{(n)}`: `a_G(T, S) - a_G^{(n)}(T, S) ≤ (1 / 2) ^ (n + 1)`. -/
theorem groupWotDist_sub_partial_le (n : ℕ) (T S : MeasureAction G μ) :
    groupWotDist A K T S - groupWotDistPartial A K n T S ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  rw [groupWotDist_def, groupWotDistPartial_def]
  simpa only [one_mul] using
    weighted_tsum_sub_partial_le (sSup_wotDist_nonneg A K T S) (sSup_wotDist_le_one A K T S) n

/-- The finite partial pseudometrics `a_G^{(n)}` converge uniformly to `a_G`. -/
theorem tendstoUniformlyTo_groupWotDistPartial :
    TendstoUniformlyTo (groupWotDistPartial A K) (groupWotDist A K) :=
  tendstoUniformlyTo_of_bound (groupWotDistPartial_le_groupWotDist A K)
    ⟨fun n ↦ (1 / 2 : ℝ) ^ (n + 1),
     (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
       (tendsto_add_atTop_nat 1),
     groupWotDist_sub_partial_le A K⟩

theorem groupWotDistPartial₂_triangle (n k : ℕ) (T U S : MeasureAction G μ) :
    groupWotDistPartial₂ A K n k T S ≤
      groupWotDistPartial₂ A K n k T U + groupWotDistPartial₂ A K n k U S :=
  weighted_sum_triangle (sSup_wotDistPartial_triangle A K k T U S) n

theorem isPseudometricFun_groupWotDistPartial₂ (n k : ℕ) :
    IsPseudometricFun (groupWotDistPartial₂ A K n k) :=
  ⟨groupWotDistPartial₂_self A K n k, groupWotDistPartial₂_comm A K n k,
   groupWotDistPartial₂_triangle A K n k⟩

theorem groupWotDistPartial₂_mono_right (n : ℕ) {k l : ℕ} (hkl : k ≤ l)
    (T S : MeasureAction G μ) :
    groupWotDistPartial₂ A K n k T S ≤ groupWotDistPartial₂ A K n l T S :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (sSup_image_mono (fun g ↦ wotDistPartial_nonneg A l (T g) (S g))
      (fun g ↦ wotDistPartial_le_one A l (T g) (S g))
      (fun g ↦ wotDistPartial_mono A hkl (T g) (S g)) (K i))
    (by positivity)

theorem isIncreasingSeq_groupWotDistPartial₂ (n : ℕ) :
    IsIncreasingSeq (groupWotDistPartial₂ A K n) :=
  fun _ _ hkl T S ↦ groupWotDistPartial₂_mono_right A K n hkl T S

theorem groupWotDistPartial₂_le_groupWotDistPartial (n k : ℕ) (T S : MeasureAction G μ) :
    groupWotDistPartial₂ A K n k T S ≤ groupWotDistPartial A K n T S :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (sSup_image_mono (fun g ↦ wotDist_nonneg A (T g) (S g))
      (fun g ↦ wotDist_le_one A (T g) (S g))
      (fun g ↦ wotDistPartial_le_wotDist A k (T g) (S g)) (K i))
    (by positivity)

/-- Pointwise bound on `K i` (`i ≤ n`) from `groupWotDistPartial₂`. -/
theorem wotDistPartial_le_of_groupWotDistPartial₂ (n k : ℕ) (T S : MeasureAction G μ) {i : ℕ}
    (hi : i ∈ Finset.range (n + 1)) {g : G} (hg : g ∈ K i) :
    (1 / 2 : ℝ) ^ (i + 1) * wotDistPartial A k (T g) (S g) ≤
      groupWotDistPartial₂ A K n k T S := by
  rw [groupWotDistPartial₂_def]
  exact (mul_le_mul_of_nonneg_left
    (le_sSup_image_of_mem (fun h ↦ wotDistPartial_le_one A k (T h) (S h)) hg) (by positivity)).trans
    (Finset.single_le_sum (f := fun j ↦ (1 / 2 : ℝ) ^ (j + 1) *
      sSup ((fun h ↦ wotDistPartial A k (T h) (S h)) '' K j))
      (fun j _ ↦ mul_nonneg (by positivity) (sSup_wotDistPartial_nonneg A K k T S j)) hi)

/-- Uniform tail estimate for `a_G^{(n, k)}`:
`a_G^{(n)}(T, S) - a_G^{(n, k)}(T, S) ≤ (1 / 2) ^ k`. -/
theorem groupWotDistPartial_sub_partial₂_le (n k : ℕ) (T S : MeasureAction G μ) :
    groupWotDistPartial A K n T S - groupWotDistPartial₂ A K n k T S ≤ (1 / 2 : ℝ) ^ k := by
  have hsup : ∀ i, sSup ((fun g ↦ wotDist A (T g) (S g)) '' K i) ≤
      sSup ((fun g ↦ wotDistPartial A k (T g) (S g)) '' K i) + (1 / 2 : ℝ) ^ k := fun i ↦
    sSup_image_le_add_const (fun g ↦ wotDistPartial_nonneg A k (T g) (S g))
      (fun g ↦ wotDistPartial_le_one A k (T g) (S g)) (by positivity)
      (fun g ↦ by linarith [wotDist_sub_wotDistPartial_le A k (T g) (S g)]) (K i)
  have hsum : groupWotDistPartial A K n T S ≤
      groupWotDistPartial₂ A K n k T S +
        (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) * (1 / 2 : ℝ) ^ k := by
    rw [groupWotDistPartial_def, groupWotDistPartial₂_def, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (hsup i) (by positivity)).trans_eq (mul_add _ _ _)
  have hgeom : (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) * (1 / 2 : ℝ) ^ k ≤
      (1 / 2 : ℝ) ^ k :=
    (mul_le_mul_of_nonneg_right (sum_half_pow_range_lt_one n).le (by positivity)).trans_eq
      (one_mul _)
  linarith

/-- For each `n`, the doubly truncated pseudometrics `a_G^{(n, k)}` converge uniformly as `k → ∞`
to `a_G^{(n)}`. -/
theorem tendstoUniformlyTo_groupWotDistPartial₂ (n : ℕ) :
    TendstoUniformlyTo (groupWotDistPartial₂ A K n) (groupWotDistPartial A K n) :=
  tendstoUniformlyTo_of_bound (groupWotDistPartial₂_le_groupWotDistPartial A K n)
    ⟨fun k ↦ (1 / 2 : ℝ) ^ k,
     tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num),
     groupWotDistPartial_sub_partial₂_le A K n⟩

/-- Point separation for `groupWotDist`: when `A` has dense range and `⋃ i, K i` generates `G`,
`groupWotDist A K T S = 0 ↔ T = S`. -/
theorem groupWotDist_eq_zero_iff (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) {T S : MeasureAction G μ} :
    groupWotDist A K T S = 0 ↔ T = S :=
  ⟨fun h0 ↦ eq_of_groupDist_eq_zero hK_gen (wotDist_nonneg A)
    (fun _ _ h ↦ (wotDist_eq_zero_iff hA).mp h)
    (fun _ _ hg ↦ (wotDist_le_of_groupWotDist A K T S hg).trans_eq h0),
   fun h ↦ h ▸ groupWotDist_self A K T⟩

/-- Metric space structure on `MeasureAction G μ` induced by `groupWotDist A K`
(non-instance). -/
@[instance_reducible]
noncomputable def groupWotDistMetricSpace (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) : MetricSpace (MeasureAction G μ) :=
  (isPseudometricFun_groupWotDist A K).toMetricSpace
    fun _ _ h ↦ (groupWotDist_eq_zero_iff A K hA hK_gen).mp h

/-- Neighborhood basis at `T` for the `a_G`-topology formed by partial pseudometric balls
`pball (groupWotDistPartial A K n) T ε`. -/
theorem hasBasis_nhds_groupWotDistPartial (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) (T : MeasureAction G μ) :
    (@nhds (MeasureAction G μ)
      (groupWotDistMetricSpace A K hA hK_gen).toUniformSpace.toTopologicalSpace T).HasBasis
      (fun p : ℕ × ℝ ↦ 0 < p.2) (fun p ↦ pball (groupWotDistPartial A K p.1) T p.2) := by
  let _ : MetricSpace (MeasureAction G μ) := groupWotDistMetricSpace A K hA hK_gen
  exact hasBasis_nhds_pball_of_tendstoUniformlyTo (isPseudometricFun_groupWotDistPartial A K)
    (isIncreasingSeq_groupWotDistPartial A K) (tendstoUniformlyTo_groupWotDistPartial A K) T

/-- Topological basis for the `a_G`-topology formed by partial pseudometric balls
`pball (groupWotDistPartial A K n) T ε`. -/
theorem isTopologicalBasis_groupWotDistPartial (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @IsTopologicalBasis (MeasureAction G μ)
      (groupWotDistMetricSpace A K hA hK_gen).toUniformSpace.toTopologicalSpace
      {U : Set (MeasureAction G μ) | ∃ (n : ℕ) (T : MeasureAction G μ) (ε : ℝ),
        0 < ε ∧ U = pball (groupWotDistPartial A K n) T ε} := by
  let _ : MetricSpace (MeasureAction G μ) := groupWotDistMetricSpace A K hA hK_gen
  exact isTopologicalBasis_pball_of_tendstoUniformlyTo (isPseudometricFun_groupWotDistPartial A K)
    (isIncreasingSeq_groupWotDistPartial A K) (tendstoUniformlyTo_groupWotDistPartial A K)

/-- Double-indexed neighborhood basis at `T` for the `a_G`-topology formed by balls of
`groupWotDistPartial₂ A K n k`. -/
theorem hasBasis_nhds_groupWotDistPartial₂ (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) (T : MeasureAction G μ) :
    (@nhds (MeasureAction G μ)
      (groupWotDistMetricSpace A K hA hK_gen).toUniformSpace.toTopologicalSpace T).HasBasis
      (fun p : (ℕ × ℕ) × ℝ ↦ 0 < p.2)
      (fun p ↦ pball (groupWotDistPartial₂ A K p.1.1 p.1.2) T p.2) := by
  let _ : MetricSpace (MeasureAction G μ) := groupWotDistMetricSpace A K hA hK_gen
  exact hasBasis_nhds_of_double_tendstoUniformlyTo (isPseudometricFun_groupWotDistPartial A K)
    (isIncreasingSeq_groupWotDistPartial A K) (tendstoUniformlyTo_groupWotDistPartial A K)
    (isPseudometricFun_groupWotDistPartial₂ A K) (isIncreasingSeq_groupWotDistPartial₂ A K)
    (tendstoUniformlyTo_groupWotDistPartial₂ A K) T

/-- Double-indexed topological basis for the `a_G`-topology formed by balls of
`groupWotDistPartial₂ A K n k`. -/
theorem isTopologicalBasis_groupWotDistPartial₂ (hA : DenseRange A)
    (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    @IsTopologicalBasis (MeasureAction G μ)
      (groupWotDistMetricSpace A K hA hK_gen).toUniformSpace.toTopologicalSpace
      {U : Set (MeasureAction G μ) | ∃ (n k : ℕ) (T : MeasureAction G μ) (ε : ℝ),
        0 < ε ∧ U = pball (groupWotDistPartial₂ A K n k) T ε} := by
  let _ : MetricSpace (MeasureAction G μ) := groupWotDistMetricSpace A K hA hK_gen
  exact isTopologicalBasis_of_double_tendstoUniformlyTo (isPseudometricFun_groupWotDistPartial A K)
    (isIncreasingSeq_groupWotDistPartial A K) (tendstoUniformlyTo_groupWotDistPartial A K)
    (isPseudometricFun_groupWotDistPartial₂ A K) (isIncreasingSeq_groupWotDistPartial₂ A K)
    (tendstoUniformlyTo_groupWotDistPartial₂ A K)

/-- For every action `T`, truncation index `n`, and radius `ε > 0`, some `a_G^{(n)}`-ball around
`T` is contained in the `d_G^{(n)}`-ball of radius `ε` around `T` (whenever each `K i` is
compact). -/
theorem exists_groupWotDistPartial_subset_groupWeakDistPartial (hA : DenseRange A)
    (hK_compact : ∀ i, IsCompact (K i)) (T : MeasureAction G μ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0,
      pball (groupWotDistPartial A K n) T δ ⊆ pball (groupWeakDistPartial A K n) T ε := by
  classical
  let Kn : Set G := ⋃ i ∈ Finset.range (n + 1), K i
  have hKn_compact : IsCompact Kn :=
    (Finset.finite_toSet (Finset.range (n + 1))).isCompact_biUnion fun i _ ↦ hK_compact i
  choose δg hδg_pos hδg_imp using fun g : G ↦
    (hasBasis_nhds_wotDist hA (T g)).mem_iff.mp
      ((hasBasis_nhds_weakDist hA (T g)).mem_of_mem (half_pos hε))
  let O : G → Set G := fun g ↦
    {h : G | weakDist A (T g) (T h) < ε / 2 ∧ wotDist A (T g) (T h) < δg g / 2}
  have hO_open : ∀ g : G, IsOpen (O g) := fun g ↦ by
    have h1 : IsOpen {U : MeasureAlgebraAut μ | weakDist A (T g) U < ε / 2} := by
      let _ : MetricSpace (MeasureAlgebraAut μ) := weakDistMetricSpace hA
      exact isOpen_pball_of_le_dist ⟨weakDist_self A, weakDist_comm A, weakDist_triangle A⟩
        (fun _ _ ↦ le_rfl) (T g) (ε / 2)
    have h2 : IsOpen {U : MeasureAlgebraAut μ | wotDist A (T g) U < δg g / 2} := by
      let _ : MetricSpace (MeasureAlgebraAut μ) := wotDistMetricSpace hA
      exact isOpen_pball_of_le_dist ⟨wotDist_self A, wotDist_comm A, wotDist_triangle A⟩
        (fun _ _ ↦ le_rfl) (T g) (δg g / 2)
    exact (h1.preimage T.continuous).inter (h2.preimage T.continuous)
  have hcov : Kn ⊆ ⋃ g : G, O g := fun g _ ↦
    mem_iUnion.mpr ⟨g, by simp [O, half_pos hε, half_pos (hδg_pos g)]⟩
  obtain ⟨t, ht⟩ := hKn_compact.elim_finite_subcover O hO_open hcov
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ :=
    finset_inf_pos_and_le t (fun g ↦ δg g / 2) fun g _ ↦ half_pos (hδg_pos g)
  refine ⟨(1 / 2 : ℝ) ^ (n + 1) * δ₀, by positivity, fun S hS ↦ ?_⟩
  rw [mem_pball] at hS ⊢
  rw [groupWeakDistPartial_def]
  have hle_sum :
      ∑ i ∈ Finset.range (n + 1),
          (1 / 2 : ℝ) ^ (i + 1) * sSup ((fun g ↦ weakDist A (T g) (S g)) '' K i) ≤
        ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * ε := by
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sSup_image_le hε.le fun g hg ↦ ?_
    have hi_le : i + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hi_le
    have hwot_lt : wotDist A (T g) (S g) < δ₀ := lt_of_mul_lt_mul_left
      (((wotDist_le_of_groupWotDistPartial A K n T S hi hg).trans_lt hS).trans_le
        (mul_le_mul_of_nonneg_right hpow hδ₀_pos.le)) (by positivity)
    obtain ⟨g', hg't, hgg'⟩ := mem_iUnion₂.mp (ht (mem_iUnion₂.mpr ⟨i, hi, hg⟩))
    have hwot_g' : wotDist A (T g') (S g) < δg g' := by
      have h1 : wotDist A (T g') (T g) < δg g' / 2 := hgg'.2
      have h2 : δ₀ ≤ δg g' / 2 := hδ₀_le g' hg't
      linarith [wotDist_triangle A (T g') (T g) (S g)]
    have hweak_g' : weakDist A (T g') (S g) < ε / 2 := hδg_imp g' hwot_g'
    have hweak_gg' : weakDist A (T g) (T g') < ε / 2 := by rw [weakDist_comm]; exact hgg'.1
    linarith [weakDist_triangle A (T g) (T g') (S g)]
  exact (hle_sum.trans_eq (Finset.sum_mul _ _ _).symm).trans_lt
    ((mul_lt_mul_of_pos_right (sum_half_pow_range_lt_one n) hε).trans_eq (one_mul ε))

/-- For every action `T` and radius `ε > 0`, some `a_G`-ball around `T` is contained in the
`d_G`-ball of radius `ε` around `T` (whenever each `K i` is compact). -/
theorem exists_groupWotDist_subset_groupWeakDist (hA : DenseRange A)
    (hK_compact : ∀ i, IsCompact (K i)) (T : MeasureAction G μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, pball (groupWotDist A K) T δ ⊆ pball (groupWeakDist A K) T ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨δ, hδ, hsub⟩ :=
    exists_groupWotDistPartial_subset_groupWeakDistPartial A K hA hK_compact T n (half_pos hε)
  refine ⟨δ, hδ, fun S hS ↦ ?_⟩
  rw [mem_pball] at hS ⊢
  have hpart : groupWeakDistPartial A K n T S < ε / 2 :=
    hsub ((groupWotDistPartial_le_groupWotDist A K n T S).trans_lt hS)
  linarith [groupWeakDist_sub_partial_le A K n T S]

/-- The metrics `a_G` (`groupWotDist`) and `d_G` (`groupWeakDist`) induce the same topology on
`MeasureAction G μ` whenever `A` has dense range and `K` is a compact generating family. -/
theorem groupWotDist_topology_eq_groupWeakDist (hA : DenseRange A)
    (hK_compact : ∀ i, IsCompact (K i)) (hK_gen : Subgroup.closure (⋃ i, K i) = ⊤) :
    (groupWotDistMetricSpace A K hA hK_gen).toUniformSpace.toTopologicalSpace =
      (groupWeakDistMetricSpace A K hA hK_gen).toUniformSpace.toTopologicalSpace := by
  refine (topologicalSpace_eq_of_pball_subset
    (groupWotDistMetricSpace A K hA hK_gen).toPseudoMetricSpace
    (groupWeakDistMetricSpace A K hA hK_gen).toPseudoMetricSpace).mpr fun T ε hε ↦ ?_
  exact ⟨exists_groupWotDist_subset_groupWeakDist A K hA hK_compact T hε,
    ⟨ε, hε, pball_antitone_fun (groupWotDist_le_groupWeakDist A K) T ε⟩⟩

end GroupWotDistProb

end GroupWotDist

end Papers.arxiv_2412_12352
