module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "Relatively uniformly continuous semigroups on ordered vector spaces",
   arXiv:2412.21074, https://arxiv.org/abs/2412.21074v1, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130556. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.ContDiffIcc
public import PaperLib.Analysis.Semigroups.Spectral
public import Papers.arxiv_2412_21074.Defs

import PaperLib.Analysis.Normed.BanachLattice.ConeIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Generator-Domain Regularity and Norm-vs-`ru` Lemmas (`arXiv:2412.21074v1`, Section 4a)

Formalization of the first half of Section 4 (`\label{localization at zero 1}`,
and `\label{Lemma 2.2-OBS}`) of E. Emelyanov, N. Erkurşun-Özcan, and S. Gorokhova, *Relatively
uniformly continuous semigroups on ordered vector spaces* (`arXiv:2412.21074v1`), together with
counterexamples and repaired statements for the three Section 4 statement discrepancies documented
in `README.md#formalization-notes`:

- **Lemma 4.1**:
  - `almostArchDecaySemigroup` and `almostArchDecaySemigroup_ruc_not_isOrderContinuousAtZero`:
    counterexample on `Order.WithCone almostArchCone` showing that `IsAlmostArchimedeanOVS` (even
    with a normal generating cone and a positive `IsRuc` semigroup) does not imply
    `IsOrderContinuousAtZero`.
  - `IsRucAtZero.isOrderContinuousAtZero` and `isOrderContinuousAtZero_of_isClosed_of_isRucAtZero`:
    repaired theorem under `IsArchimedeanOVS X` and under a closed positive cone.
- **Lemma 4.2**:
  - `subseq_ruTendsto_of_tendsto`: `(i) → (ii)` without cone normality.
  - `contDiffIcc_not_tendsto_of_subseq_ruTendsto`: counterexample to `(ii) → (i)` without cone
    normality on `NormedSpace.ContDiffIcc 0 1 1`.
  - `tendsto_iff_forall_subseq_exists_ruTendsto`: repaired equivalence assuming `IsNormalCone X`.
- **Lemma 4.3**:
  - `shearOp`, `shearSemigroup`, and `shearSemigroup_growthBound_unbounded`: counterexample on
    `ℝ × ℝ` showing `shearSemigroup.growthBound = 0` while no `z` bounds `± S(s) g` by `e^(0 s) z`.
  - `exists_domain_abs_le_exp_smul_of_growthBound_lt` and `exists_domain_abs_le_exp_smul`: repaired
    part `(i)` for every `λ` strictly exceeding `S.growthBound` (or an achieved bound `ω < λ`).
  - `ruTendsto_domain`: part `(ii)` (`S(s) y →^{ru} y` with regulator `q ∈ S.domain`).

## Main declarations

- `Papers.arxiv_2412_21074.almostArchDecaySemigroup`,
  `Papers.arxiv_2412_21074.almostArchDecaySemigroup_ruc_not_isOrderContinuousAtZero`,
  `Papers.arxiv_2412_21074.IsRucAtZero.isOrderContinuousAtZero`,
  `Papers.arxiv_2412_21074.isOrderContinuousAtZero_of_isClosed_of_isRucAtZero`
- `Papers.arxiv_2412_21074.subseq_ruTendsto_of_tendsto`,
  `Papers.arxiv_2412_21074.contDiffIcc_not_tendsto_of_subseq_ruTendsto`,
  `Papers.arxiv_2412_21074.tendsto_iff_forall_subseq_exists_ruTendsto`
- `Papers.arxiv_2412_21074.shearOp`, `Papers.arxiv_2412_21074.shearSemigroup`,
  `Papers.arxiv_2412_21074.shearSemigroup_growthBound_unbounded`,
  `Papers.arxiv_2412_21074.exists_domain_abs_le_exp_smul_of_growthBound_lt`,
  `Papers.arxiv_2412_21074.exists_domain_abs_le_exp_smul`,
  `Papers.arxiv_2412_21074.ruTendsto_domain`

## Source correspondence (`main.tex`, `arXiv:2412.21074v1`)

- `\label{localization at zero 1}` (`main.tex:669`): disproved for `IsAlmostArchimedeanOVS` by
  `almostArchDecaySemigroup_ruc_not_isOrderContinuousAtZero`; repaired by
  `IsRucAtZero.isOrderContinuousAtZero` and `isOrderContinuousAtZero_of_isClosed_of_isRucAtZero`.
- `\label{normtoru}` (`main.tex:680`): `subseq_ruTendsto_of_tendsto`,
  `contDiffIcc_not_tendsto_of_subseq_ruTendsto`, `tendsto_iff_forall_subseq_exists_ruTendsto`.
- `\label{Lemma 2.2-OBS}` (`main.tex:712`): `shearSemigroup_growthBound_unbounded`,
  `exists_domain_abs_le_exp_smul_of_growthBound_lt`, `exists_domain_abs_le_exp_smul`,
  `ruTendsto_domain`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1–3).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_21074

open scoped NNReal Topology
open Filter MeasureTheory NormedSpace OrderedVectorSpace PaperLib
  PaperLib.OrderedVectorSpace TauCeti.Semigroups

/-- Construct a positive antitone sequence `g ≤ f` from any positive sequence `f : ℕ → ℝ`. -/
lemma exists_antitone_pos_le (f : ℕ → ℝ) (hf : ∀ k : ℕ, 0 < f k) :
    ∃ g : ℕ → ℝ, Antitone g ∧ (∀ k : ℕ, 0 < g k) ∧ ∀ k : ℕ, g k ≤ f k := by
  let g : ℕ → ℝ := Nat.rec (f 0) fun k prev ↦ min prev (f (k + 1))
  refine ⟨g, antitone_nat_of_succ_le fun k ↦ min_le_left _ _, fun k ↦ ?_, fun k ↦ ?_⟩
  · induction k with
    | zero => exact hf 0
    | succ k ih => exact lt_min ih (hf (k + 1))
  · cases k with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _

/-! ### Lemma 4.1: Disproof and Archimedean Repair -/

section Lemma41

/-- The exponential contraction semigroup `T s = exp (-s) • id` on the almost Archimedean
generating-cone OVS `Order.WithCone almostArchCone`. -/
def almostArchDecaySemigroup (s : ℝ) :
    Order.WithCone almostArchCone →ₗ[ℝ] Order.WithCone almostArchCone :=
  Real.exp (-s) • LinearMap.id

/-- Definitional unfolding of `almostArchDecaySemigroup`. -/
theorem almostArchDecaySemigroup_def (s : ℝ) :
    almostArchDecaySemigroup s = Real.exp (-s) • LinearMap.id := by
  rfl

@[simp]
theorem almostArchDecaySemigroup_apply (s : ℝ) (x : Order.WithCone almostArchCone) :
    almostArchDecaySemigroup s x = Real.exp (-s) • x := by
  rfl

@[simp]
theorem almostArchDecaySemigroup_zero :
    almostArchDecaySemigroup 0 = LinearMap.id := by
  ext x
  simp [almostArchDecaySemigroup_apply]

/-- Semigroup composition law for `almostArchDecaySemigroup`. -/
theorem almostArchDecaySemigroup_add (s t : ℝ) :
    almostArchDecaySemigroup (s + t) =
      (almostArchDecaySemigroup s).comp (almostArchDecaySemigroup t) := by
  ext x
  simp only [almostArchDecaySemigroup_apply, LinearMap.comp_apply]
  rw [← mul_smul, ← Real.exp_add, show -s + -t = -(s + t) by ring]

/-- `almostArchDecaySemigroup` is positive for all real times `s`. -/
theorem almostArchDecaySemigroup_pos (s : ℝ) {x : Order.WithCone almostArchCone} (hx : 0 ≤ x) :
    0 ≤ almostArchDecaySemigroup s x := by
  rw [almostArchDecaySemigroup_apply]
  exact smul_nonneg (Real.exp_pos (-s)).le hx

private lemma symm_smul_bound {X : Type*} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] {c b : ℝ} {x u : X} (hc : |c| ≤ b) (hu : 0 ≤ u)
    (hx : -u ≤ x ∧ x ≤ u) :
    -(b • u) ≤ c • x ∧ c • x ≤ b • u := by
  have hsmul_le : ∀ {r : ℝ}, 0 ≤ r → r ≤ b → r • u ≤ b • u := fun {r} _ hrb ↦
    sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hrb) hu)
  rcases le_total 0 c with hc0 | hc0
  · have hcb : c ≤ b := (le_abs_self c).trans hc
    have hlo : -(c • u) ≤ c • x := by
      simpa only [smul_neg] using smul_le_smul_of_nonneg_left hx.1 hc0
    have hhi : c • x ≤ c • u := smul_le_smul_of_nonneg_left hx.2 hc0
    exact ⟨(neg_le_neg (hsmul_le hc0 hcb)).trans hlo, hhi.trans (hsmul_le hc0 hcb)⟩
  · have hnc0 : 0 ≤ -c := neg_nonneg.mpr hc0
    have hncb : -c ≤ b := by simpa [abs_of_nonpos hc0] using hc
    have h1 : (-c) • (-u) ≤ (-c) • x := smul_le_smul_of_nonneg_left hx.1 hnc0
    have h2 : (-c) • x ≤ (-c) • u := smul_le_smul_of_nonneg_left hx.2 hnc0
    rw [neg_smul, smul_neg, neg_neg, neg_smul] at h1
    rw [neg_smul, neg_smul] at h2
    have hlo1 : -(b • u) ≤ c • u := by
      have h := neg_le_neg (hsmul_le hnc0 hncb)
      rwa [neg_smul, neg_neg] at h
    have hhi1 : -(c • u) ≤ b • u := by
      have h := hsmul_le hnc0 hncb
      rwa [neg_smul] at h
    exact ⟨hlo1.trans (neg_le_neg_iff.mp h2), (le_neg.mp h1).trans hhi1⟩

private lemma almostArchDecaySemigroup_isRuc : IsRuc almostArchDecaySemigroup := by
  have _ : IsDirectedOrder (Order.WithCone almostArchCone) := isDirectedOrder_almostArchCone
  refine isRuc_iff_two_sided.mpr fun s _ x ↦ ?_
  obtain ⟨u, hu0, hux, hxu⟩ := exists_nonneg_neg_le_le x
  have hcont : ∀ n : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ t : ℝ, |t - s| ≤ δ₀ → |Real.exp (-t) - Real.exp (-s)| ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
    fun n ↦ by
      have hca : ContinuousAt (fun t : ℝ ↦ Real.exp (-t)) s :=
        (Real.continuous_exp.comp continuous_neg).continuousAt
      obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hca ((n + 1 : ℕ) : ℝ)⁻¹
        (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
      refine ⟨η / 2, half_pos hη, fun t ht ↦ ?_⟩
      exact (hball (by simpa [Real.dist_eq] using ht.trans_lt (half_lt_self hη))).le
  choose δ₀ hδ₀_pos hδ₀_bd using hcont
  obtain ⟨δ, hanti, hδ_pos, hδ_le⟩ := exists_antitone_pos_le δ₀ hδ₀_pos
  refine ⟨u, δ, hanti, hδ_pos, fun n t _ hts ↦ ?_⟩
  simp only [almostArchDecaySemigroup_apply, ← sub_smul]
  exact symm_smul_bound (hδ₀_bd n t (hts.trans (hδ_le n))) hu0 ⟨hux, hxu⟩

section
open scoped AlmostArchNorm

/-- **Counterexample (`Order.WithCone almostArchCone`)**: `almostArchDecaySemigroup` is a positive,
globally `IsRuc` (hence `IsRucAtZero`) operator semigroup on the almost Archimedean,
generating-cone, normal-cone OVS `Order.WithCone almostArchCone` that fails
`IsOrderContinuousAtZero`. -/
theorem almostArchDecaySemigroup_ruc_not_isOrderContinuousAtZero :
    IsGeneratingCone (Order.WithCone almostArchCone) ∧
    IsAlmostArchimedeanOVS (Order.WithCone almostArchCone) ∧
    IsNormalCone (Order.WithCone almostArchCone) ∧
    almostArchDecaySemigroup 0 = LinearMap.id ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      almostArchDecaySemigroup (s + t) =
        (almostArchDecaySemigroup s).comp (almostArchDecaySemigroup t)) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ x : Order.WithCone almostArchCone, 0 ≤ x →
      0 ≤ almostArchDecaySemigroup s x) ∧
    IsRuc almostArchDecaySemigroup ∧
    IsRucAtZero almostArchDecaySemigroup ∧
    ¬ IsOrderContinuousAtZero almostArchDecaySemigroup := by
  have hgen : IsGeneratingCone (Order.WithCone almostArchCone) :=
    isDirectedOrder_iff_isGeneratingCone.mp isDirectedOrder_almostArchCone
  have hruc : IsRuc almostArchDecaySemigroup := almostArchDecaySemigroup_isRuc
  have hruc0 : IsRucAtZero almostArchDecaySemigroup :=
    hruc.isRucAtZero almostArchDecaySemigroup_zero
  refine ⟨hgen, isAlmostArchimedeanOVS_almostArchCone, isNormalCone_almostArchCone,
    almostArchDecaySemigroup_zero, fun s t _ _ ↦ almostArchDecaySemigroup_add s t,
    fun s _ _ hx ↦ almostArchDecaySemigroup_pos s hx, hruc, hruc0, fun hoc ↦ ?_⟩
  let x₀ : Order.WithCone almostArchCone := Order.WithCone.toCone almostArchCone (0, 1)
  have h0 : OrderTendsto
      (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦
        x₀ - almostArchDecaySemigroup (OrderDual.ofDual h).1 x₀) 0 := by
    obtain ⟨S, hSne, hdir, hglb, hbd⟩ := isOrderContinuousAtZero_iff.mp hoc x₀
    refine ⟨S, hSne, hdir, hglb, fun s hs ↦ ?_⟩
    obtain ⟨h₁, hh₁⟩ := hbd s hs
    refine ⟨h₁, fun h hh ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hh₁ h hh
    simpa only [sub_zero, neg_sub] using And.intro (neg_le_neg hhi) (neg_le.mp hlo)
  refine not_orderTendsto_zero_of_cofinal_ne_zero_almostArchCone (fun h ↦ ?_) (fun h₀ ↦ ?_) h0
  · have hc_nn : 0 ≤ 1 - Real.exp (-(OrderDual.ofDual h).1) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (OrderDual.ofDual h).2.le))
    have hx₀_nn : 0 ≤ x₀ := by
      have : Fact almostArchCone.IsPointed := ⟨isPointed_almostArchCone⟩
      rw [Order.WithCone.nonneg_iff_mem, Order.WithCone.ofCone_toCone, mem_almostArchCone_iff]
      exact Or.inl ⟨le_rfl, zero_lt_one⟩
    have hEq : x₀ - almostArchDecaySemigroup (OrderDual.ofDual h).1 x₀ =
        (1 - Real.exp (-(OrderDual.ofDual h).1)) • x₀ := by
      simp [almostArchDecaySemigroup_apply, sub_smul]
    rw [hEq]
    exact smul_nonneg hc_nn hx₀_nn
  · refine ⟨h₀, le_rfl, fun heq ↦ ?_⟩
    have hsnd := congrArg (fun z ↦ (Order.WithCone.ofCone almostArchCone z).2) heq
    dsimp only [x₀] at hsnd
    simp only [map_sub, map_zero, almostArchDecaySemigroup_apply, ofCone_smul_almostArchCone,
      Order.WithCone.ofCone_toCone, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, mul_one,
      Prod.snd_zero] at hsnd
    have hlt : Real.exp (-(OrderDual.ofDual h₀).1) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (OrderDual.ofDual h₀).2)
    linarith

end

/-- On an Archimedean ordered real vector space, every operator family `(T s)_{s ≥ 0}` that is
`ruc` at zero is order continuous at zero. -/
theorem IsRucAtZero.isOrderContinuousAtZero {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanOVS X]
    {T : ℝ → (X →ₗ[ℝ] X)} (hT : IsRucAtZero T) : IsOrderContinuousAtZero T :=
  isOrderContinuousAtZero_iff.mpr fun x ↦
    let ⟨_, hu⟩ := isRucAtZero_iff.mp hT x
    hu.orderTendsto_of_isArchimedeanOVS

/-- On a topological ordered real vector space with closed positive cone, every linear-operator
family `(T s)_{s ≥ 0}` that is `ruc` at zero is order continuous at zero. -/
theorem isOrderContinuousAtZero_of_isClosed_of_isRucAtZero {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [IsTopologicalAddGroup X] [Module ℝ X] [ContinuousSMul ℝ X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) {T : ℝ → (X →ₗ[ℝ] X)} (hT : IsRucAtZero T) :
    IsOrderContinuousAtZero T := by
  have _ : OrderClosedTopology X := orderClosedTopology_iff_isClosed_nonneg.mpr hclosed
  have _ : IsArchimedeanOVS X := isArchimedeanOVS_of_orderClosedTopology X
  exact hT.isOrderContinuousAtZero

end Lemma41

/-! ### Lemma 4.2: Norm vs. Relative-Uniform Subsequence Equivalence -/

section Lemma42

private lemma term_le_tsum_nonneg {X : Type*} [NormedAddCommGroup X]
    [PartialOrder X] [IsOrderedAddMonoid X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) {f : ℕ → X} (hf_nn : ∀ n : ℕ, 0 ≤ f n)
    (hf_sum : Summable f) :
    0 ≤ (∑' n : ℕ, f n) ∧ ∀ m : ℕ, f m ≤ ∑' n : ℕ, f n := by
  refine ⟨hclosed.mem_of_tendsto hf_sum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hf_nn k), fun m ↦ ?_⟩
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + m + 1), f k - f m)
      atTop (𝓝 ((∑' n : ℕ, f n) - f m)) :=
    (hf_sum.hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat (m + 1))).sub tendsto_const_nhds
  have hmem : ∀ N : ℕ, ∑ k ∈ Finset.range (N + m + 1), f k - f m ∈ {z : X | 0 ≤ z} := fun N ↦ by
    change 0 ≤ _
    have hm : m ∈ Finset.range (N + m + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hm, add_sub_cancel_left]
    exact Finset.sum_nonneg fun k _ ↦ hf_nn k
  exact sub_nonneg.mp (hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem))

/-- In an ordered Banach space with a closed generating cone, every norm-convergent sequence admits,
within every subsequence, a further subsequence that `ru`-converges to the same limit. -/
theorem subseq_ruTendsto_of_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) {x : ℕ → X} {a : X}
    (hlim : Tendsto x atTop (𝓝 a)) :
    ∀ k : ℕ → ℕ, StrictMono k → ∃ j : ℕ → ℕ, StrictMono j ∧ RuTendsto (fun m ↦ x (k (j m))) a := by
  obtain ⟨c, hc_pos, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosed hgen
  intro k hk_mono
  have hlim_sub : Tendsto (fun n : ℕ ↦ x (k n) - a) atTop (𝓝 0) :=
    sub_self a ▸ (hlim.comp hk_mono.tendsto_atTop).sub tendsto_const_nhds
  have hN : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ‖x (k n) - a‖ < (((m + 1 : ℕ) : ℝ)⁻¹ * (1 / 2 : ℝ) ^ m) / (c + 1) := fun m ↦ by
    have hpos : 0 < (((m + 1 : ℕ) : ℝ)⁻¹ * (1 / 2 : ℝ) ^ m) / (c + 1) := by positivity
    simpa [dist_zero_right] using Metric.tendsto_atTop.mp hlim_sub _ hpos
  choose N hN_spec using hN
  let j : ℕ → ℕ := Nat.rec (N 0) fun m prev ↦ max (prev + 1) (N (m + 1))
  have hj_mono : StrictMono j :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hj_ge : ∀ m : ℕ, N m ≤ j m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ m' => exact le_max_right _ _
  have hpair : ∀ m : ℕ, ∃ v w : X, 0 ≤ v ∧ 0 ≤ w ∧ x (k (j m)) - a = v - w ∧
      ‖v‖ + ‖w‖ ≤ c * ‖x (k (j m)) - a‖ := fun m ↦ hdecomp (x (k (j m)) - a)
  choose v w hv_nn hw_nn hvw_eq hvw_norm using hpair
  let term : ℕ → X := fun m ↦ ((m + 1 : ℕ) : ℝ) • (v m + w m)
  have hterm_nn : ∀ m : ℕ, 0 ≤ term m := fun m ↦
    smul_nonneg (Nat.cast_nonneg _) (add_nonneg (hv_nn m) (hw_nn m))
  have hterm_norm : ∀ m : ℕ, ‖term m‖ ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hlt := hN_spec m (j m) (hj_ge m)
    have hc_le : c / (c + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc ‖term m‖ = ((m + 1 : ℕ) : ℝ) * ‖v m + w m‖ := by
          dsimp only [term]
          rw [norm_smul, Real.norm_of_nonneg hm_pos.le]
      _ ≤ ((m + 1 : ℕ) : ℝ) * (‖v m‖ + ‖w m‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hm_pos.le
      _ ≤ ((m + 1 : ℕ) : ℝ) * (c * ‖x (k (j m)) - a‖) :=
          mul_le_mul_of_nonneg_left (hvw_norm m) hm_pos.le
      _ ≤ ((m + 1 : ℕ) : ℝ) * (c * ((((m + 1 : ℕ) : ℝ)⁻¹ * (1 / 2 : ℝ) ^ m) / (c + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt.le hc_pos.le) hm_pos.le
      _ = (c / (c + 1)) * (1 / 2 : ℝ) ^ m := by field_simp
      _ ≤ 1 * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = (1 / 2 : ℝ) ^ m := one_mul _
  have hsum : Summable term := Summable.of_norm_bounded summable_geometric_two hterm_norm
  obtain ⟨_, hu_ge⟩ := term_le_tsum_nonneg hclosed hterm_nn hsum
  let u : X := ∑' m : ℕ, term m
  refine ⟨j, hj_mono, u, id, monotone_id, fun n m hmn ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hle_u : v m + w m ≤ ((m + 1 : ℕ) : ℝ)⁻¹ • u := by
    have h1 := smul_le_smul_of_nonneg_left (hu_ge m) (inv_nonneg.mpr hm_pos.le)
    simpa only [term, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul] using h1
  have hu_nn : 0 ≤ u := term_le_tsum_nonneg hclosed hterm_nn hsum |>.1
  have hinv_le : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos n)) (by exact_mod_cast Nat.succ_le_succ hmn)
  have hsmul_le : ((m + 1 : ℕ) : ℝ)⁻¹ • u ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u :=
    sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hinv_le) hu_nn)
  have hvw_le : v m + w m ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := hle_u.trans hsmul_le
  have hdiff_lo : -(v m + w m) ≤ x (k (j m)) - a := by
    rw [hvw_eq m, neg_add, sub_eq_add_neg]
    exact add_le_add (le_trans (neg_nonpos.mpr (hv_nn m)) (hv_nn m)) le_rfl
  have hdiff_hi : x (k (j m)) - a ≤ v m + w m := by
    rw [hvw_eq m, sub_eq_add_neg]
    exact add_le_add le_rfl ((neg_nonpos.mpr (hw_nn m)).trans (hw_nn m))
  exact ⟨(neg_le_neg hvw_le).trans hdiff_lo, hdiff_hi.trans hvw_le⟩

/-- **Non-normality counterexample (`NormedSpace.ContDiffIcc 0 1 1`)**: in the ordered Banach space
`ContDiffIcc 0 1 1` (which has a closed generating cone that fails normality), there exists a
sequence `x` every subsequence of which `ru`-converges to `0`, yet `x` does not converge to `0` in
norm. -/
theorem contDiffIcc_not_tendsto_of_subseq_ruTendsto :
    IsClosed {f : ContDiffIcc (0 : ℝ) 1 1 | 0 ≤ f} ∧
    IsGeneratingCone (ContDiffIcc (0 : ℝ) 1 1) ∧
    ¬ IsNormalCone (ContDiffIcc (0 : ℝ) 1 1) ∧
    ∃ x : ℕ → ContDiffIcc (0 : ℝ) 1 1,
      (∀ k : ℕ → ℕ, StrictMono k →
        ∃ j : ℕ → ℕ, StrictMono j ∧ RuTendsto (fun m ↦ x (k (j m))) 0) ∧
      ¬ Tendsto x atTop (𝓝 0) := by
  have hclosed : IsClosed {f : ContDiffIcc (0 : ℝ) 1 1 | 0 ≤ f} :=
    orderClosedTopology_iff_isClosed_nonneg.mp inferInstance
  obtain ⟨x, hx_bd, hx_norm⟩ := ContDiffIcc.not_normtoru_witness le_rfl zero_lt_one
  refine ⟨hclosed, ContDiffIcc.isGeneratingCone,
    ContDiffIcc.not_isNormalCone le_rfl zero_lt_one, x,
    fun k hk_mono ↦ ⟨id, strictMono_id, 1, id, monotone_id, fun n m hmn ↦ ?_⟩, fun hlim ↦ ?_⟩
  · have hkm : n ≤ k m := hmn.trans (hk_mono.id_le m)
    have hinv : ((k m + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos n)) (by exact_mod_cast Nat.succ_le_succ hkm)
    have hsm : ((k m + 1 : ℕ) : ℝ)⁻¹ • (1 : ContDiffIcc (0 : ℝ) 1 1) ≤
        ((n + 1 : ℕ) : ℝ)⁻¹ • (1 : ContDiffIcc (0 : ℝ) 1 1) :=
      sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hinv) zero_le_one)
    rw [sub_zero]
    exact ⟨(neg_le_neg hsm).trans (hx_bd (k m)).1, (hx_bd (k m)).2.trans hsm⟩
  · have hlt := Metric.tendsto_atTop.mp hlim (1 / 2 : ℝ) (by positivity)
    obtain ⟨N, hN⟩ := hlt
    have h1 : ‖x N‖ < 1 / 2 := by simpa [dist_zero_right] using hN N le_rfl
    have h2 : (1 : ℝ) ≤ ‖x N‖ :=
      le_trans (by exact_mod_cast Nat.succ_pos N) (hx_norm N)
    linarith

/-- **Norm-vs-`ru` subsequence equivalence**: in an ordered Banach space with a closed generating
normal cone, a sequence `x` norm-converges to `a` if and only if every subsequence contains a
further subsequence that `ru`-converges to `a`. -/
theorem tendsto_iff_forall_subseq_exists_ruTendsto {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (hnorm : IsNormalCone X) {x : ℕ → X} {a : X} :
    Tendsto x atTop (𝓝 a) ↔
      ∀ k : ℕ → ℕ, StrictMono k → ∃ j : ℕ → ℕ, StrictMono j ∧
        RuTendsto (fun m ↦ x (k (j m))) a := by
  refine ⟨subseq_ruTendsto_of_tendsto hclosed hgen, fun hsub ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let k : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ prev ↦ (hfreq (prev + 1)).choose
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hfreq (k m + 1)).choose_spec.1
  have hk_ge : ∀ m : ℕ, ε ≤ dist (x (k m)) a := fun m ↦ by
    cases m with
    | zero => exact (hfreq 0).choose_spec.2
    | succ m' => exact (hfreq (k m' + 1)).choose_spec.2
  obtain ⟨j, _, hj_ru⟩ := hsub k hk_mono
  have hj_lim := hj_ru.tendsto_of_isNormalCone hnorm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hj_lim ε hε
  exact (hk_ge (j N)).not_gt (hN N le_rfl)

end Lemma42

/-! ### Lemma 4.3: Growth-Bound Sharpness and Domain `ru`-Continuity -/

section Lemma43

/-- Sequential density of the generator domain `S.domain` in `X`. -/
theorem exists_domain_seq_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : StronglyContinuousSemigroup X) (w : X) :
    ∃ x₀ : ℕ → X, (∀ n : ℕ, x₀ n ∈ S.domain) ∧ Tendsto x₀ atTop (𝓝 w) := by
  have hx : ∀ n : ℕ, ∃ x_n ∈ S.domain, dist x_n w < ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
    have hmem : w ∈ closure (S.domain : Set X) := S.dense_domain w
    obtain ⟨y, hy_dom, hy_dist⟩ :=
      Metric.mem_closure_iff.mp hmem ((n + 1 : ℕ) : ℝ)⁻¹ (by positivity)
    exact ⟨y, hy_dom, by rwa [dist_comm] at hy_dist⟩
  choose x₀ hx₀_dom hx₀_dist using hx
  refine ⟨x₀, hx₀_dom, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ lt_trans (hx₀_dist n) ?_⟩
  have hn1 : (N : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  exact (inv_anti₀ (by positivity) hn1).trans_lt (by simpa [one_div] using hN)

/-- Nilpotent bounded operator `(x, y) ↦ (0, x)` on `ℝ × ℝ`. -/
def shearOp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prod 0 (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Definitional unfolding of `shearOp`. -/
theorem shearOp_def :
    shearOp = ContinuousLinearMap.prod 0 (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  rfl

@[simp]
theorem shearOp_apply (p : ℝ × ℝ) : shearOp p = (0, p.1) := by
  rfl

@[simp]
theorem shearOp_comp_self : shearOp.comp shearOp = 0 :=
  ContinuousLinearMap.ext fun p ↦ by simp

private lemma exp_smul_shearOp (s : ℝ) :
    NormedSpace.exp (s • shearOp) = 1 + s • shearOp := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hpow (m : ℕ) (hm : 2 ≤ m) : (s • shearOp) ^ m = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_add, pow_two, smul_mul_smul_comm]
    have hmul : shearOp * shearOp = 0 := shearOp_comp_self
    simp [hmul]
  rw [tsum_eq_sum (s := {0, 1}) fun m hm ↦ ?_]
  · simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  · have hm2 : 2 ≤ m := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      omega
    simp [hpow m hm2]

/-- The positive `C₀`-semigroup `S(s)(x, y) = (x, s x + y)` generated by `shearOp` on `ℝ × ℝ`. -/
def shearSemigroup : StronglyContinuousSemigroup (ℝ × ℝ) :=
  StronglyContinuousSemigroup.ofBounded shearOp

/-- Definitional unfolding of `shearSemigroup`. -/
theorem shearSemigroup_def :
    shearSemigroup = StronglyContinuousSemigroup.ofBounded shearOp := by
  rfl

@[simp]
theorem shearSemigroup_apply (t : ℝ≥0) (p : ℝ × ℝ) :
    shearSemigroup t p = (p.1, (t : ℝ) * p.1 + p.2) := by
  rw [shearSemigroup_def, StronglyContinuousSemigroup.ofBounded_apply_apply, exp_smul_shearOp]
  ext <;> simp [ContinuousLinearMap.one_def, add_comm]

/-- Explicit real-time action of `shearSemigroup.realOperator s` for `0 ≤ s`. -/
theorem shearSemigroup_realOperator_apply {s : ℝ} (hs : 0 ≤ s) (p : ℝ × ℝ) :
    shearSemigroup.realOperator s p = (p.1, s * p.1 + p.2) := by
  rw [StronglyContinuousSemigroup.realOperator_def, shearSemigroup_apply,
    Real.coe_toNNReal s hs]

/-- `shearSemigroup` is a positive semigroup on `ℝ × ℝ`. -/
theorem shearSemigroup_nonneg {s : ℝ} (hs : 0 ≤ s) {p : ℝ × ℝ} (hp : 0 ≤ p) :
    0 ≤ shearSemigroup.realOperator s p := by
  rw [shearSemigroup_realOperator_apply hs]
  exact ⟨hp.1, add_nonneg (mul_nonneg hs hp.1) hp.2⟩

/-- **Growth-bound sharpness counterexample (`shearSemigroup`)**: `shearSemigroup` on `ℝ × ℝ` is a
positive `C₀`-semigroup on an ordered Banach lattice with a closed generating normal cone whose
canonical growth bound is `shearSemigroup.growthBound = 0`, yet `0` is not an achieved growth bound
and some `g ∈ shearSemigroup.domain` has no `z : ℝ × ℝ` bounding `± S(s) g` by `e^(0 * s) • z`. -/
theorem shearSemigroup_growthBound_unbounded :
    IsClosed {p : ℝ × ℝ | 0 ≤ p} ∧
    IsGeneratingCone (ℝ × ℝ) ∧
    IsNormalCone (ℝ × ℝ) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ p : ℝ × ℝ, 0 ≤ p → 0 ≤ shearSemigroup.realOperator s p) ∧
    shearSemigroup.growthBound = 0 ∧
    IsGLB {ω : ℝ | ∃ M : ℝ, shearSemigroup.HasGrowthBound ω M} 0 ∧
    (¬ ∃ M : ℝ, shearSemigroup.HasGrowthBound 0 M) ∧
    ∃ g : shearSemigroup.domain, ∀ z : ℝ × ℝ,
      ¬ ∀ s : ℝ, 0 ≤ s →
        -(Real.exp (0 * s) • z) ≤ shearSemigroup.realOperator s (g : ℝ × ℝ) ∧
          shearSemigroup.realOperator s (g : ℝ × ℝ) ≤ Real.exp (0 * s) • z := by
  have hclosed : IsClosed {p : ℝ × ℝ | 0 ≤ p} :=
    orderClosedTopology_iff_isClosed_nonneg.mp inferInstance
  have hgen : IsGeneratingCone (ℝ × ℝ) := fun p ↦
    isDirectedOrder_iff_isGeneratingCone.mp inferInstance p
  have hnorm : IsNormalCone (ℝ × ℝ) := ⟨1, zero_lt_one, fun x y hx hxy ↦ by
    rw [one_mul, Prod.norm_def, Prod.norm_def]
    exact max_le_max
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hx.1, abs_of_nonneg (hx.1.trans hxy.1)] using
        hxy.1)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hx.2, abs_of_nonneg (hx.2.trans hxy.2)] using
        hxy.2)⟩
  have homega_pos : ∀ {ω M : ℝ}, shearSemigroup.HasGrowthBound ω M → 0 < ω := by
    intro ω M hb
    by_contra hle
    have hω0 : ω ≤ 0 := not_lt.mp hle
    let t : ℝ := max 0 (M + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hstep1 : ‖shearSemigroup.realOperator t (1, 0)‖ ≤ ‖shearSemigroup.realOperator t‖ * 1 := by
      simpa [Prod.norm_def] using (shearSemigroup.realOperator t).le_opNorm (1, 0)
    have hstep2 : t ≤ ‖shearSemigroup.realOperator t (1, 0)‖ := by
      rw [shearSemigroup_realOperator_apply ht0 (1, 0), Prod.norm_def]
      simp only [mul_one, add_zero, Real.norm_of_nonneg ht0, norm_one]
      exact le_max_right 1 t
    have hexp : Real.exp (ω * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hω0 ht0)
    have hM0 : 0 ≤ M := zero_le_one.trans hb.one_le
    have hbd := hstep2.trans (hstep1.trans (by simpa only [mul_one] using hb.bound t ht0))
    have hfin : t ≤ M := hbd.trans (mul_le_of_le_one_right hM0 hexp)
    linarith [le_max_right 0 (M + 1)]
  have hhas : ∀ ω : ℝ, 0 < ω → ∃ M : ℝ, shearSemigroup.HasGrowthBound ω M := fun ω hωpos ↦ by
    let M : ℝ := max 1 ω⁻¹
    have hM1 : 1 ≤ M := le_max_left _ _
    refine ⟨M, StronglyContinuousSemigroup.hasGrowthBound_of_bound hM1 fun t ht ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ ?_
    have hop : ‖shearSemigroup.realOperator t p‖ ≤ (1 + t) * ‖p‖ := by
      rw [shearSemigroup_realOperator_apply ht p, Prod.norm_def]
      refine max_le ?_ ?_
      · calc ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
          _ = (1 + 0) * ‖p‖ := by ring
          _ ≤ (1 + t) * ‖p‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg p)
      · calc ‖t * p.1 + p.2‖ ≤ ‖t * p.1‖ + ‖p.2‖ := norm_add_le _ _
          _ = t * ‖p.1‖ + ‖p.2‖ := by rw [norm_mul, Real.norm_of_nonneg ht]
          _ ≤ t * ‖p‖ + ‖p‖ := add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le p) ht)
              (norm_snd_le p)
          _ = (1 + t) * ‖p‖ := by ring
    have hexp_bound : 1 + t ≤ M * Real.exp (ω * t) := by
      have hadd := Real.add_one_le_exp (ω * t)
      rcases le_or_gt 1 ω with hω1 | hω1
      · calc 1 + t ≤ 1 + ω * t := by nlinarith [ht, hω1]
          _ ≤ Real.exp (ω * t) := by linarith
          _ = 1 * Real.exp (ω * t) := (one_mul _).symm
          _ ≤ M * Real.exp (ω * t) := mul_le_mul_of_nonneg_right hM1 (Real.exp_nonneg _)
      · have h1le : 1 ≤ ω⁻¹ := (one_le_inv₀ hωpos).mpr hω1.le
        have hinv_le : ω⁻¹ ≤ M := le_max_right _ _
        calc 1 + t = 1 + ω⁻¹ * (ω * t) := by field_simp
          _ ≤ ω⁻¹ + ω⁻¹ * (ω * t) := add_le_add h1le le_rfl
          _ = ω⁻¹ * (1 + ω * t) := by ring
          _ ≤ ω⁻¹ * Real.exp (ω * t) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hωpos.le)
          _ ≤ M * Real.exp (ω * t) := mul_le_mul_of_nonneg_right hinv_le (Real.exp_nonneg _)
    exact hop.trans (mul_le_mul_of_nonneg_right hexp_bound (norm_nonneg p))
  have hglb : IsGLB {ω : ℝ | ∃ M : ℝ, shearSemigroup.HasGrowthBound ω M} 0 := by
    refine ⟨fun ω ⟨M, hb⟩ ↦ (homega_pos hb).le, fun b hb ↦ ?_⟩
    by_contra hnot
    have hbpos : 0 < b := not_le.mp hnot
    obtain ⟨M, hbound⟩ := hhas (b / 2) (half_pos hbpos)
    have hble : b ≤ b / 2 := hb ⟨M, hbound⟩
    linarith
  have hgb_eq : shearSemigroup.growthBound = 0 := by
    refine le_antisymm ?_ ?_
    · by_contra hnot
      have hlt : (0 : EReal) < shearSemigroup.growthBound := not_le.mp hnot
      have htop : shearSemigroup.growthBound ≠ ⊤ := shearSemigroup.growthBound_lt_top.ne
      have hbot : shearSemigroup.growthBound ≠ ⊥ := by
        intro hbot
        rw [hbot] at hlt
        exact not_lt_bot hlt
      lift shearSemigroup.growthBound to ℝ using ⟨htop, hbot⟩ with r hr
      have hr_pos : 0 < r := EReal.coe_pos.mp hlt
      obtain ⟨M, hb⟩ := hhas (r / 2) (half_pos hr_pos)
      have hle := shearSemigroup.growthBound_le_of_hasGrowthBound hb
      rw [← hr, EReal.coe_le_coe_iff] at hle
      linarith
    · rw [StronglyContinuousSemigroup.growthBound_def]
      refine le_sInf ?_
      rintro _ ⟨ω, ⟨M, hb⟩, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (homega_pos hb).le
  refine ⟨hclosed, hgen, hnorm, fun s hs p hp ↦ shearSemigroup_nonneg hs hp, hgb_eq, hglb,
    fun ⟨M, hb⟩ ↦ lt_irrefl 0 (homega_pos hb),
    ⟨⟨(1, 0), StronglyContinuousSemigroup.mem_ofBounded_domain shearOp (1, 0)⟩, fun z hz ↦ ?_⟩⟩
  let s : ℝ := max 0 (z.2 + 1)
  have hle := (hz s (le_max_left _ _)).2.2
  rw [zero_mul, Real.exp_zero, one_smul,
    shearSemigroup_realOperator_apply (le_max_left _ _) (1, 0)] at hle
  dsimp only at hle
  linarith [le_max_right 0 (z.2 + 1)]

private lemma integral_Ioi_comp_add_right {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℝ → X) (h : ℝ) :
    ∫ t in Set.Ioi 0, f (t + h) = ∫ u in Set.Ioi h, f u := by
  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  have hkey : ∀ t : ℝ, Set.indicator (Set.Ioi 0) (fun t ↦ f (t + h)) t =
      Set.indicator (Set.Ioi h) f (t + h) := fun t ↦ by
    simp only [Set.indicator, Set.mem_Ioi]
    split_ifs <;> first | rfl | linarith
  simp_rw [hkey]
  exact MeasureTheory.integral_add_right_eq_self _ h

private lemma exists_resolvent_abs_le_exp_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] (hclosed : IsClosed {x : X | 0 ≤ x})
    (hgen : IsGeneratingCone X) (S : StronglyContinuousSemigroup X)
    (hpos : ∀ s : ℝ, 0 ≤ s → ∀ x : X, 0 ≤ x → 0 ≤ S.realOperator s x)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (lambda : ℝ) (hlam : ω < lambda) (g : S.domain) :
    ∃ b : X, 0 ≤ b ∧ ∀ s : ℝ, 0 ≤ s →
      -(Real.exp (lambda * s) • S.resolvent hb lambda hlam b) ≤ S.realOperator s (g : X) ∧
        S.realOperator s (g : X) ≤ Real.exp (lambda * s) • S.resolvent hb lambda hlam b := by
  have _ : IsDirectedOrder X := isDirectedOrder_iff_isGeneratingCone.mpr hgen
  let w : X := lambda • (g : X) - S.generator ⟨(g : X), by rw [S.generator_domain]; exact g.2⟩
  obtain ⟨b, hb0, hbw_lo, hbw_hi⟩ := exists_nonneg_neg_le_le w
  refine ⟨b, hb0, fun s hs ↦ ?_⟩
  have hmono_S : Monotone (S.realOperator s) := fun x y hxy ↦
    sub_nonneg.mp (by rw [← ContinuousLinearMap.map_sub]; exact hpos s hs _ (sub_nonneg.mpr hxy))
  have hmono_R : Monotone (S.resolvent hb lambda hlam) := fun x y hxy ↦
    sub_nonneg.mp (by
      rw [← ContinuousLinearMap.map_sub]
      exact resolvent_nonneg_of_pos hclosed S hpos hb lambda hlam (sub_nonneg.mpr hxy))
  have hSw_lo : -(S.realOperator s b) ≤ S.realOperator s w := by
    simpa only [ContinuousLinearMap.map_neg] using hmono_S hbw_lo
  have hSw_hi : S.realOperator s w ≤ S.realOperator s b := hmono_S hbw_hi
  have hRw_eq : S.resolvent hb lambda hlam (S.realOperator s w) = S.realOperator s (g : X) := by
    rw [← resolvent_commute_realOperator S hb lambda hlam s w,
      S.resolventLeftInv hb lambda hlam g]
  have hRS_lo : -(S.resolvent hb lambda hlam (S.realOperator s b)) ≤ S.realOperator s (g : X) := by
    rw [← hRw_eq, ← ContinuousLinearMap.map_neg]
    exact hmono_R hSw_lo
  have hRS_hi : S.realOperator s (g : X) ≤ S.resolvent hb lambda hlam (S.realOperator s b) := by
    rw [← hRw_eq]
    exact hmono_R hSw_hi
  have hRS_le : S.resolvent hb lambda hlam (S.realOperator s b) ≤
      Real.exp (lambda * s) • S.resolvent hb lambda hlam b := by
    rw [S.resolvent_apply, S.resolvent_apply]
    let F : ℝ → X := fun u ↦ Real.exp (-(lambda * u)) • S.realOperator u b
    have hshift :
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lambda * t)) •
            S.realOperator t (S.realOperator s b) =
          Real.exp (lambda * s) • ∫ u in Set.Ioi s, F u := by
      have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
          Real.exp (-(lambda * t)) • S.realOperator t (S.realOperator s b) =
            Real.exp (lambda * s) • F (t + s) := fun t ht ↦ by
        dsimp only [F]
        rw [← S.realOperator_add_apply t s (Set.mem_Ioi.mp ht).le hs, smul_smul, ← Real.exp_add]
        congr 1
        ring_nf
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint,
        integral_smul (μ := volume.restrict (Set.Ioi (0 : ℝ))),
        integral_Ioi_comp_add_right F s]
    rw [hshift]
    have hF_int : IntegrableOn F (Set.Ioi 0) := S.integrableOn_resolvent_integrand hb lambda hlam b
    have hF_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] F :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦
        smul_nonneg (Real.exp_pos _).le (hpos t (Set.mem_Ioi.mp ht).le b hb0))
    have htail := MeasureTheory.integral_Ioi_mono_of_nonneg_closedCone hclosed hs hF_int hF_nn
    exact smul_le_smul_of_nonneg_left htail (Real.exp_pos _).le
  exact ⟨(neg_le_neg hRS_le).trans hRS_lo, hRS_hi.trans hRS_le⟩

/-- For a positive `C₀`-semigroup `(S(s))_{s ≥ 0}` on an ordered Banach space with a closed
generating cone, an achieved growth bound `hb : S.HasGrowthBound ω M`, and any `λ > ω`, every
`g ∈ S.domain` admits `z ∈ S.domain` with `± S(s) g ≤ e^(λ s) • z` for all `s ≥ 0`. -/
theorem exists_domain_abs_le_exp_smul {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (hclosed : IsClosed {x : X | 0 ≤ x})
    (hgen : IsGeneratingCone X) (S : StronglyContinuousSemigroup X)
    (hpos : ∀ s : ℝ, 0 ≤ s → ∀ x : X, 0 ≤ x → 0 ≤ S.realOperator s x)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) {lambda : ℝ} (hlam : ω < lambda) (g : S.domain) :
    ∃ z : S.domain, ∀ s : ℝ, 0 ≤ s →
      -(Real.exp (lambda * s) • (z : X)) ≤ S.realOperator s (g : X) ∧
        S.realOperator s (g : X) ≤ Real.exp (lambda * s) • (z : X) := by
  obtain ⟨b, _, hb_spec⟩ := exists_resolvent_abs_le_exp_smul hclosed hgen S hpos hb lambda hlam g
  exact ⟨⟨S.resolvent hb lambda hlam b, S.resolvent_mem_domain hb lambda hlam b⟩, hb_spec⟩

/-- **Repaired exponential domain bound (`S.growthBound < λ`)**: for a positive `C₀`-semigroup
`(S(s))_{s ≥ 0}` on an ordered Banach space with a closed generating cone and every real `λ`
strictly greater than `S.growthBound`, every `g ∈ S.domain` admits `z ∈ S.domain` satisfying
`± S(s) g ≤ e^(λ s) • z` for all `s ≥ 0`. -/
theorem exists_domain_abs_le_exp_smul_of_growthBound_lt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (hclosed : IsClosed {x : X | 0 ≤ x})
    (hgen : IsGeneratingCone X) (S : StronglyContinuousSemigroup X)
    (hpos : ∀ s : ℝ, 0 ≤ s → ∀ x : X, 0 ≤ x → 0 ≤ S.realOperator s x)
    {lambda : ℝ} (hlam : S.growthBound < (lambda : EReal)) (g : S.domain) :
    ∃ z : S.domain, ∀ s : ℝ, 0 ≤ s →
      -(Real.exp (lambda * s) • (z : X)) ≤ S.realOperator s (g : X) ∧
        S.realOperator s (g : X) ≤ Real.exp (lambda * s) • (z : X) := by
  have hmid : ∃ ω : ℝ, S.growthBound < (ω : EReal) ∧ ω < lambda := by
    by_cases hbot : S.growthBound = ⊥
    · exact ⟨lambda - 1, hbot ▸ EReal.bot_lt_coe _, sub_one_lt lambda⟩
    · have htop : S.growthBound ≠ ⊤ :=
        (hlam.trans (EReal.coe_lt_top lambda)).ne
      lift S.growthBound to ℝ using ⟨htop, hbot⟩ with r hr
      have hrlt : r < lambda := EReal.coe_lt_coe_iff.mp hlam
      refine ⟨(r + lambda) / 2, ?_, by linarith⟩
      rw [EReal.coe_lt_coe_iff]
      linarith
  obtain ⟨ω, hgb_lt, hω_lt⟩ := hmid
  obtain ⟨M, hb⟩ := S.exists_hasGrowthBound_of_growthBound_lt hgb_lt
  exact exists_domain_abs_le_exp_smul hclosed hgen S hpos hb hω_lt g

/-- For a positive `C₀`-semigroup `(S(s))_{s ≥ 0}` on an ordered Banach space with a closed
generating cone, every `y ∈ S.domain` satisfies `S(s) y →^{ru} y` as `s ↓ 0` with a regulator
`q ∈ S.domain`. -/
theorem ruTendsto_domain {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [PartialOrder X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (hclosed : IsClosed {x : X | 0 ≤ x})
    (hgen : IsGeneratingCone X) (S : StronglyContinuousSemigroup X)
    (hpos : ∀ s : ℝ, 0 ≤ s → ∀ x : X, 0 ≤ x → 0 ≤ S.realOperator s x) (y : S.domain) :
    ∃ q : S.domain, RuTendstoWith
      (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ S.realOperator (OrderDual.ofDual h).1 (y : X))
      (y : X) (q : X) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let lam : ℝ := max ω 0 + 1
  have hlam : ω < lam := (le_max_left ω 0).trans_lt (lt_add_one _)
  have hlam_pos : 0 < lam := by positivity
  let w : X := lam • (y : X) - S.generator ⟨(y : X), by rw [S.generator_domain]; exact y.2⟩
  obtain ⟨x₀, hx₀_dom, hx₀_lim⟩ := exists_domain_seq_tendsto S w
  obtain ⟨j, _, u, α_u, _, hαu⟩ :=
    subseq_ruTendsto_of_tendsto hclosed hgen hx₀_lim id strictMono_id
  have hu0 : 0 ≤ u := RuTendstoWith.nonneg ⟨α_u, ‹_›, hαu⟩
  let x : ℕ → S.domain := fun n ↦ ⟨x₀ (j (α_u n)), hx₀_dom (j (α_u n))⟩
  have hx_bd : ∀ n : ℕ,
      -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ (x n : X) - w ∧
        (x n : X) - w ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := fun n ↦ hαu n (α_u n) le_rfl
  let yn : ℕ → S.domain := fun n ↦
    ⟨S.resolvent hb lam hlam (x n : X), S.resolvent_mem_domain hb lam hlam (x n : X)⟩
  have hmono_R : Monotone (S.resolvent hb lam hlam) := fun a₁ a₂ ha ↦
    sub_nonneg.mp (by
      rw [← ContinuousLinearMap.map_sub]
      exact resolvent_nonneg_of_pos hclosed S hpos hb lam hlam (sub_nonneg.mpr ha))
  have hyn_bd : ∀ n : ℕ,
      -(((n + 1 : ℕ) : ℝ)⁻¹ • S.resolvent hb lam hlam u) ≤ (yn n : X) - (y : X) ∧
        (yn n : X) - (y : X) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • S.resolvent hb lam hlam u := fun n ↦ by
    have hEq : (yn n : X) - (y : X) = S.resolvent hb lam hlam ((x n : X) - w) := by
      dsimp only [yn]
      rw [ContinuousLinearMap.map_sub, S.resolventLeftInv hb lam hlam y]
    rw [hEq]
    have h1 := hmono_R (hx_bd n).1
    have h2 := hmono_R (hx_bd n).2
    simpa only [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul] using And.intro h1 h2
  let Ayn : ℕ → S.domain := fun n ↦
    ⟨S.generator ⟨(yn n : X), by rw [S.generator_domain]; exact (yn n).2⟩, by
      have hgen_eq :
          (S.generator ⟨(yn n : X), by rw [S.generator_domain]; exact (yn n).2⟩ : X) =
            lam • (yn n : X) - (x n : X) := by
        calc (S.generator ⟨(yn n : X), by rw [S.generator_domain]; exact (yn n).2⟩ : X)
            = lam • (yn n : X) - (lam • (yn n : X) -
                (S.generator ⟨(yn n : X),
                  by rw [S.generator_domain]; exact (yn n).2⟩ : X)) := by abel
          _ = lam • (yn n : X) - (x n : X) := by
              congr 1
              exact S.resolventRightInv hb lam hlam (x n : X)
      rw [hgen_eq]
      exact S.domain.sub_mem (S.domain.smul_mem lam (yn n).2) (x n).2⟩
  have hbn : ∀ n : ℕ, ∃ b : X, 0 ≤ b ∧ ∀ s : ℝ, 0 ≤ s →
      -(Real.exp (lam * s) • S.resolvent hb lam hlam b) ≤ S.realOperator s (Ayn n : X) ∧
        S.realOperator s (Ayn n : X) ≤ Real.exp (lam * s) • S.resolvent hb lam hlam b :=
    fun n ↦ exists_resolvent_abs_le_exp_smul hclosed hgen S hpos hb lam hlam (Ayn n)
  choose b hb_nn hb_bd using hbn
  obtain ⟨v, hv0, hv_bd⟩ := exists_tsum_scaled_bound hclosed hb_nn
  let C : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 1) * (‖b n‖ + 1)
  have hC_pos : ∀ n : ℕ, 0 < C n := fun n ↦ by positivity
  have hRb_le_v : ∀ n : ℕ, S.resolvent hb lam hlam (b n) ≤ C n • S.resolvent hb lam hlam v :=
    fun n ↦ by
      have h1 := hmono_R (hv_bd n)
      rw [ContinuousLinearMap.map_smul] at h1
      have h2 := smul_le_smul_of_nonneg_left h1 (hC_pos n).le
      rwa [smul_smul, show C n * ((2 : ℝ) ^ (n + 1) * (‖b n‖ + 1))⁻¹ = 1 by
        dsimp [C]; field_simp, one_smul] at h2
  have hyn_orbit : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s ≤ 1 →
      -((s * Real.exp lam * C n) • S.resolvent hb lam hlam v) ≤
          S.realOperator s (yn n : X) - (yn n : X) ∧
        S.realOperator s (yn n : X) - (yn n : X) ≤
          (s * Real.exp lam * C n) • S.resolvent hb lam hlam v := fun n {s} hs hs1 ↦ by
    have hftc : S.realOperator s (yn n : X) - (yn n : X) =
        ∫ u in (0 : ℝ)..s, S.realOperator u (Ayn n : X) := by
      rw [realOperator_eq_add_integral_map_generator S (yn n) hs]
      dsimp only [Ayn]
      abel
    rw [hftc]
    let g : ℝ → X := fun _ ↦ Real.exp lam • S.resolvent hb lam hlam (b n)
    have hf_int : IntervalIntegrable (fun u : ℝ ↦ S.realOperator u (Ayn n : X)) volume 0 s :=
      (S.continuous_realOperator_apply _).intervalIntegrable 0 s
    have hg_int : IntervalIntegrable g volume 0 s := continuous_const.intervalIntegrable 0 s
    have hRb_nn : 0 ≤ S.resolvent hb lam hlam (b n) :=
      resolvent_nonneg_of_pos hclosed S hpos hb lam hlam (hb_nn n)
    have hbd_on : ∀ u ∈ Set.Icc 0 s, -g u ≤ S.realOperator u (Ayn n : X) ∧
        S.realOperator u (Ayn n : X) ≤ g u := fun u ⟨hu0, hus⟩ ↦ by
      have hexp : Real.exp (lam * u) ≤ Real.exp lam :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hsm : Real.exp (lam * u) • S.resolvent hb lam hlam (b n) ≤ g u :=
        sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hexp) hRb_nn)
      exact ⟨(neg_le_neg hsm).trans (hb_bd n u hu0).1, (hb_bd n u hu0).2.trans hsm⟩
    obtain ⟨hlo, hhi⟩ := intervalIntegral.integral_symm_bounds_closedCone hclosed hs hf_int hg_int
      hbd_on
    have hg_val : ∫ u in (0 : ℝ)..s, g u = (s * Real.exp lam) • S.resolvent hb lam hlam (b n) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_smul]
    rw [hg_val] at hlo hhi
    have hRv : (s * Real.exp lam) • S.resolvent hb lam hlam (b n) ≤
        (s * Real.exp lam * C n) • S.resolvent hb lam hlam v := by
      simpa only [mul_assoc, mul_smul] using
        smul_le_smul_of_nonneg_left (hRb_le_v n) (mul_nonneg hs (Real.exp_pos lam).le)
    exact ⟨(neg_le_neg hRv).trans hlo, hhi.trans hRv⟩
  let Ru : S.domain := ⟨S.resolvent hb lam hlam u, S.resolvent_mem_domain hb lam hlam u⟩
  obtain ⟨zu, hzu⟩ := exists_domain_abs_le_exp_smul hclosed hgen S hpos hb hlam Ru
  let Rv : S.domain := ⟨S.resolvent hb lam hlam v, S.resolvent_mem_domain hb lam hlam v⟩
  let q : S.domain := Real.exp lam • zu + Rv + Ru
  have hRu_nn : 0 ≤ (Ru : X) := resolvent_nonneg_of_pos hclosed S hpos hb lam hlam hu0
  have hRv_nn : 0 ≤ (Rv : X) := resolvent_nonneg_of_pos hclosed S hpos hb lam hlam hv0
  have hzu_nn : 0 ≤ (zu : X) := by
    have hz0 := hzu 0 le_rfl
    rw [mul_zero, Real.exp_zero, one_smul, S.realOperator_zero_apply] at hz0
    have h2 : 0 ≤ (2 : ℝ) • (zu : X) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      exact (neg_add_cancel (zu : X)).symm.trans_le (add_le_add (hz0.1.trans hz0.2) le_rfl)
    simpa [smul_smul] using smul_le_smul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  let hStep : ℕ → ℝ := fun k ↦
    min 1 (((k + 1 : ℕ) : ℝ)⁻¹ / (Real.exp lam * C k))
  have hhStep_pos : ∀ k : ℕ, 0 < hStep k := fun k ↦ by
    dsimp only [hStep]
    exact lt_min zero_lt_one (div_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))
      (mul_pos (Real.exp_pos lam) (hC_pos k)))
  obtain ⟨hSeq, hhSeq_anti, hhSeq_pos, hhSeq_le⟩ := exists_antitone_pos_le hStep hhStep_pos
  refine ⟨q, fun k ↦ OrderDual.toDual ⟨hSeq k, hhSeq_pos k⟩,
    fun _ _ hmn ↦ hhSeq_anti hmn, fun k h hh ↦ ?_⟩
  let s : ℝ := (OrderDual.ofDual h).1
  have hs_pos : 0 < s := (OrderDual.ofDual h).2
  have hs_le : s ≤ hStep k := (show s ≤ hSeq k from hh).trans (hhSeq_le k)
  have hs_le1 : s ≤ 1 := hs_le.trans (min_le_left _ _)
  have hsC_le : s * Real.exp lam * C k ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have hdiv : s ≤ ((k + 1 : ℕ) : ℝ)⁻¹ / (Real.exp lam * C k) := hs_le.trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (mul_pos (Real.exp_pos lam) (hC_pos k))).mp hdiv
    simpa only [mul_assoc] using hmul
  let ε : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hε0 : 0 ≤ ε := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h1_lo : -(ε • (Ru : X)) ≤ (yn k : X) - (y : X) := (hyn_bd k).1
  have h1_hi : (yn k : X) - (y : X) ≤ ε • (Ru : X) := (hyn_bd k).2
  have hmono_S : Monotone (S.realOperator s) := fun a₁ a₂ ha ↦
    sub_nonneg.mp
      (by rw [← ContinuousLinearMap.map_sub]; exact hpos s hs_pos.le _ (sub_nonneg.mpr ha))
  have h2_raw := And.intro (hmono_S h1_lo) (hmono_S h1_hi)
  rw [ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul] at h2_raw
  rw [ContinuousLinearMap.map_sub] at h2_raw
  have hSRu_le : S.realOperator s (Ru : X) ≤ Real.exp lam • (zu : X) := by
    have hzu_s := (hzu s hs_pos.le).2
    have hexp : Real.exp (lam * s) ≤ Real.exp lam := Real.exp_le_exp.mpr (by nlinarith)
    exact hzu_s.trans
      (sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hexp) hzu_nn))
  have hS_diff_lo : -(ε • (Real.exp lam • (zu : X))) ≤
      S.realOperator s (y : X) - S.realOperator s (yn k : X) := by
    rw [← neg_sub (S.realOperator s (yn k : X)) (S.realOperator s (y : X))]
    have hsc := smul_le_smul_of_nonneg_left hSRu_le hε0
    exact (neg_le_neg hsc).trans (neg_le_neg h2_raw.2)
  have hS_diff_hi : S.realOperator s (y : X) - S.realOperator s (yn k : X) ≤
      ε • (Real.exp lam • (zu : X)) := by
    rw [← neg_sub (S.realOperator s (yn k : X)) (S.realOperator s (y : X))]
    have hsc := smul_le_smul_of_nonneg_left hSRu_le hε0
    exact (neg_le.mp h2_raw.1).trans hsc
  obtain ⟨h3_raw_lo, h3_raw_hi⟩ := hyn_orbit k hs_pos.le hs_le1
  have hRv_sc : (s * Real.exp lam * C k) • (Rv : X) ≤ ε • (Rv : X) :=
    sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hsC_le) hRv_nn)
  have h3_lo : -(ε • (Rv : X)) ≤ S.realOperator s (yn k : X) - (yn k : X) :=
    (neg_le_neg hRv_sc).trans h3_raw_lo
  have h3_hi : S.realOperator s (yn k : X) - (yn k : X) ≤ ε • (Rv : X) :=
    h3_raw_hi.trans hRv_sc
  have hEq : S.realOperator s (y : X) - (y : X) =
      (S.realOperator s (y : X) - S.realOperator s (yn k : X)) +
        (S.realOperator s (yn k : X) - (yn k : X)) + ((yn k : X) - (y : X)) := by
    abel
  change -(ε • (q : X)) ≤ S.realOperator s (y : X) - (y : X) ∧
    S.realOperator s (y : X) - (y : X) ≤ ε • (q : X)
  have hq_coe : (q : X) = Real.exp lam • (zu : X) + (Rv : X) + (Ru : X) := rfl
  rw [hEq, hq_coe, smul_add, smul_add, neg_add, neg_add]
  exact ⟨add_le_add (add_le_add hS_diff_lo h3_lo) h1_lo,
    add_le_add (add_le_add hS_diff_hi h3_hi) h1_hi⟩

end Lemma43

end Papers.arxiv_2412_21074
