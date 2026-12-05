module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski, "A
   Unified Stability Theory for Classical and Monotone Markov Chains", arXiv:2410.00472,
   https://arxiv.org/abs/2410.00472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Topology.Order.Nachbin
public import Papers.arxiv_2410_00472.Defs
public import Papers.arxiv_2410_00472.MonotoneTestFunctions

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Polish Borel Counterexample to Unguarded Continuous-Monotone Separation

This module constructs a nonempty partially ordered Polish Borel space `RemarkSpace` (`ℕ → ℝ` with
product topology and Borel σ-algebra) whose closed partial order (`OrderClosedTopology`) admits
distinct Borel probability measures `Measure.dirac ⟨pSeq⟩ ≠ Measure.dirac ⟨qSeq⟩` agreeing on all
continuous monotone functions `RemarkSpace → ℝ` while disagreeing on `Set.Ici ⟨pSeq⟩`. Thus
`[Order.IsNormallyOrderedSpace S]` in `eq_of_forall_continuous_isMonoUnitBounded_integral_eq`
(`MonotoneTestFunctions.lean`) is sharp.

## Main declarations

* `Papers.arxiv_2410_00472.RemarkSpace`, `Papers.arxiv_2410_00472.RemarkSpace.homeomorph`,
  `Papers.arxiv_2410_00472.RemarkSpace.measurableEquiv`,
  `Papers.arxiv_2410_00472.RemarkSpace.le_iff`
* `Papers.arxiv_2410_00472.qSeq`, `Papers.arxiv_2410_00472.pSeq`,
  `Papers.arxiv_2410_00472.aSeq`, `Papers.arxiv_2410_00472.rSeq`,
  `Papers.arxiv_2410_00472.uSeq`, `Papers.arxiv_2410_00472.vSeq`
* `Papers.arxiv_2410_00472.continuous_monotone_eq_at_points`,
  `Papers.arxiv_2410_00472.not_isNormallyOrderedSpace_remarkSpace`
* `Papers.arxiv_2410_00472.dirac_pSeq_qSeq_counterexample`,
  `Papers.arxiv_2410_00472.exists_ne_probMeasure_integral_eq_forall_continuous_monotone`,
  `Papers.arxiv_2410_00472.exists_polish_orderClosed_counterexample_remark_3_1`

## Source correspondence

* `tov4.tex` (`arXiv:2410.00472`), Section 3.1 (`\label{s:otg}`,
  lines 467–476) and Remark 3.1 (`\label{r:sfe}`, lines 509–516).

## Formalization Notes

In `arXiv:2410.00472`, Remark 3.1 (`\label{r:sfe}`, `tov4.tex` lines 509–516) parenthetically
asserts that on any partially ordered Polish space `S`, `μ(h) = ν(h)` for all continuous `h ∈ ibS`
is equivalent to `μ(C) = ν(C)` for all `C ∈ i𝒞` and implies `μ = ν`. Under the standing assumptions
on `(S, ≼)` alone, this continuous clause requires `[Order.IsNormallyOrderedSpace S]` (Kamae,
Krengel, and O'Brien 1977, Proposition 4), as proved here under standard Lean axioms; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00472

open Filter MeasureTheory ProbabilityTheory Set Topology

/-! ### Polish Borel Carrier `RemarkSpace` -/

/-- Partially ordered Polish Borel space wrapping `ℕ → ℝ` whose closed partial order refutes the
unguarded continuous-monotone measure-separation clause in Remark 3.1. -/
@[ext]
structure RemarkSpace where
  /-- Underlying real sequence in `ℕ → ℝ`. -/
  val : ℕ → ℝ

/-- Canonical equivalence `RemarkSpace ≃ (ℕ → ℝ)`. -/
def RemarkSpace.equiv : RemarkSpace ≃ (ℕ → ℝ) where
  toFun := RemarkSpace.val
  invFun := RemarkSpace.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

@[simp] theorem RemarkSpace.equiv_apply (x : RemarkSpace) : RemarkSpace.equiv x = x.val := by rfl
@[simp] theorem RemarkSpace.equiv_symm_apply (x : ℕ → ℝ) : RemarkSpace.equiv.symm x = ⟨x⟩ := by rfl

instance : Nonempty RemarkSpace := ⟨⟨0⟩⟩
instance : Nontrivial RemarkSpace := RemarkSpace.equiv.symm.injective.nontrivial

/-- Product topology on `RemarkSpace` induced from `ℕ → ℝ`. -/
instance : TopologicalSpace RemarkSpace := TopologicalSpace.induced RemarkSpace.val inferInstance

/-- Canonical homeomorphism `RemarkSpace ≃ₜ (ℕ → ℝ)`. -/
def RemarkSpace.homeomorph : RemarkSpace ≃ₜ (ℕ → ℝ) where
  toEquiv := RemarkSpace.equiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp] theorem RemarkSpace.coe_homeomorph :
    (RemarkSpace.homeomorph : RemarkSpace → (ℕ → ℝ)) = RemarkSpace.val := by rfl
@[simp] theorem RemarkSpace.coe_homeomorph_symm :
    (RemarkSpace.homeomorph.symm : (ℕ → ℝ) → RemarkSpace) = RemarkSpace.mk := by rfl

instance : T2Space RemarkSpace := RemarkSpace.homeomorph.symm.t2Space
instance : PolishSpace RemarkSpace := RemarkSpace.homeomorph.isClosedEmbedding.polishSpace

/-- Borel measurable structure on `RemarkSpace` induced from `ℕ → ℝ`. -/
instance : MeasurableSpace RemarkSpace := MeasurableSpace.comap RemarkSpace.val inferInstance

/-- Canonical measurable equivalence `RemarkSpace ≃ᵐ (ℕ → ℝ)`. -/
def RemarkSpace.measurableEquiv : RemarkSpace ≃ᵐ (ℕ → ℝ) where
  toEquiv := RemarkSpace.equiv
  measurable_toFun := fun s hs ↦ ⟨s, hs, rfl⟩
  measurable_invFun := fun _ ⟨_, ht, hst⟩ ↦ hst ▸ ht

@[simp] theorem RemarkSpace.coe_measurableEquiv :
    (RemarkSpace.measurableEquiv : RemarkSpace → (ℕ → ℝ)) = RemarkSpace.val := by rfl
@[simp] theorem RemarkSpace.coe_measurableEquiv_symm :
    (RemarkSpace.measurableEquiv.symm : (ℕ → ℝ) → RemarkSpace) = RemarkSpace.mk := by rfl

instance : BorelSpace RemarkSpace where
  measurable_eq := by
    change MeasurableSpace.comap RemarkSpace.val inferInstance = borel RemarkSpace
    rw [BorelSpace.measurable_eq (α := ℕ → ℝ), ← borel_comap]

/-! ### Defining Sequences and Partial Order on `RemarkSpace` -/

/-- Base zero sequence `q = (0, 0, 0, …)` in `ℕ → ℝ`. -/
def qSeq : ℕ → ℝ := 0
theorem qSeq_def : qSeq = 0 := by rfl
@[simp, grind =] theorem qSeq_apply (j : ℕ) : qSeq j = 0 := by rfl

/-- Target sequence `p = (2, 0, 0, …)` in `ℕ → ℝ`. -/
def pSeq : ℕ → ℝ := fun j ↦ if j = 0 then 2 else 0
theorem pSeq_def : pSeq = fun j ↦ if j = 0 then 2 else 0 := by rfl
@[simp, grind =] theorem pSeq_apply (j : ℕ) : pSeq j = if j = 0 then 2 else 0 := by rfl

/-- Approximating sequence `a_m = (2 - 1 / (m + 1), 0, 0, …)` converging to `pSeq`. -/
def aSeq (m : ℕ) : ℕ → ℝ := fun j ↦ if j = 0 then 2 - 1 / ((m : ℝ) + 1) else 0
theorem aSeq_def (m : ℕ) : aSeq m = fun j ↦ if j = 0 then 2 - 1 / ((m : ℝ) + 1) else 0 := by rfl
@[simp, grind =] theorem aSeq_apply (m j : ℕ) :
    aSeq m j = if j = 0 then 2 - 1 / ((m : ℝ) + 1) else 0 := by rfl

/-- Intermediate target sequence `r_m = (3, m, 0, 0, …)` in `ℕ → ℝ`. -/
def rSeq (m : ℕ) : ℕ → ℝ := fun j ↦ if j = 0 then 3 else if j = 1 then (m : ℝ) else 0
theorem rSeq_def (m : ℕ) :
    rSeq m = fun j ↦ if j = 0 then 3 else if j = 1 then (m : ℝ) else 0 := by rfl
@[simp, grind =] theorem rSeq_apply (m j : ℕ) :
    rSeq m j = if j = 0 then 3 else if j = 1 then (m : ℝ) else 0 := by rfl

/-- Upper approximating sequence `u_{m, k} = (3 + 1 / (k + 1), m, 0, 0, …)` converging to `rSeq m`
as `k → ∞`. -/
def uSeq (m k : ℕ) : ℕ → ℝ :=
  fun j ↦ if j = 0 then 3 + 1 / ((k : ℝ) + 1) else if j = 1 then (m : ℝ) else 0
theorem uSeq_def (m k : ℕ) :
    uSeq m k = fun j ↦ if j = 0 then 3 + 1 / ((k : ℝ) + 1) else if j = 1 then (m : ℝ) else 0 := by
  rfl
@[simp, grind =] theorem uSeq_apply (m k j : ℕ) :
    uSeq m k j =
      if j = 0 then 3 + 1 / ((k : ℝ) + 1) else if j = 1 then (m : ℝ) else 0 := by rfl

/-- Escape sequence `v_{m, k}` equal to `k + 1` in coordinate `m + 2` and `0` elsewhere, converging
pointwise to `qSeq` along every diagonal `k = K m` as `m → ∞`. -/
def vSeq (m k : ℕ) : ℕ → ℝ := fun j ↦ if j = m + 2 then (k : ℝ) + 1 else 0
theorem vSeq_def (m k : ℕ) : vSeq m k = fun j ↦ if j = m + 2 then (k : ℝ) + 1 else 0 := by rfl
@[simp, grind =] theorem vSeq_apply (m k j : ℕ) :
    vSeq m k j = if j = m + 2 then (k : ℝ) + 1 else 0 := by rfl

private def strictRel (x y : ℕ → ℝ) : Prop :=
  (x = qSeq ∧ y = pSeq) ∨
    (∃ m : ℕ, x = aSeq m ∧ y = rSeq m) ∨
    (∃ m k : ℕ, x = uSeq m k ∧ y = vSeq m k)

private lemma aSeq_zero_bounds (m : ℕ) : 1 ≤ aSeq m 0 ∧ aSeq m 0 < 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
  simp only [aSeq_apply, ↓reduceIte]
  exact ⟨by linarith, by linarith⟩

private lemma uSeq_zero_gt_three (m k : ℕ) : 3 < uSeq m k 0 := by
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  simp only [uSeq_apply, ↓reduceIte]; linarith

private lemma strictRel_no_chain {x y z : ℕ → ℝ} (h₁ : strictRel x y) (h₂ : strictRel y z) :
    False := by
  rcases h₁ with ⟨_, rfl⟩ | ⟨m₁, _, rfl⟩ | ⟨m₁, k₁, _, rfl⟩
  · rcases h₂ with ⟨hq, _⟩ | ⟨m₂, ha, _⟩ | ⟨m₂, k₂, hu, _⟩
    · have h0 := congr_fun hq 0; simp at h0
    · have h0 := congr_fun ha 0; simp only [pSeq_apply, ↓reduceIte] at h0
      linarith [(aSeq_zero_bounds m₂).2]
    · have h0 := congr_fun hu 0; simp only [pSeq_apply, ↓reduceIte] at h0
      linarith [uSeq_zero_gt_three m₂ k₂]
  · rcases h₂ with ⟨hq, _⟩ | ⟨m₂, ha, _⟩ | ⟨m₂, k₂, hu, _⟩
    · have h0 := congr_fun hq 0; simp at h0
    · have h0 := congr_fun ha 0; simp only [rSeq_apply, ↓reduceIte] at h0
      linarith [(aSeq_zero_bounds m₂).2]
    · have h0 := congr_fun hu 0; simp only [rSeq_apply, ↓reduceIte] at h0
      linarith [uSeq_zero_gt_three m₂ k₂]
  · have hne0 : (0 : ℕ) ≠ m₁ + 2 := by omega
    rcases h₂ with ⟨hq, _⟩ | ⟨m₂, ha, _⟩ | ⟨m₂, k₂, hu, _⟩
    · have hm := congr_fun hq (m₁ + 2); simp at hm; linarith [Nat.cast_nonneg (α := ℝ) k₁]
    · have h0 := congr_fun ha 0; simp only [vSeq_apply, hne0, ↓reduceIte] at h0
      linarith [(aSeq_zero_bounds m₂).1]
    · have h0 := congr_fun hu 0; simp only [vSeq_apply, hne0, ↓reduceIte] at h0
      linarith [uSeq_zero_gt_three m₂ k₂]

/-- Closed partial order on `RemarkSpace` generated by `(qSeq, pSeq)`, `(aSeq m, rSeq m)`, and
`(uSeq m k, vSeq m k)`. -/
instance : PartialOrder RemarkSpace where
  le x y :=
    x = y ∨
      (x.val = qSeq ∧ y.val = pSeq) ∨
      (∃ m : ℕ, x.val = aSeq m ∧ y.val = rSeq m) ∨
      (∃ m k : ℕ, x.val = uSeq m k ∧ y.val = vSeq m k)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | h₁; · exact hyz
    rcases hyz with rfl | h₂; · exact Or.inr h₁
    exact (strictRel_no_chain h₁ h₂).elim
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | h₁; · rfl
    rcases hyx with rfl | h₂; · rfl
    exact (strictRel_no_chain h₁ h₂).elim

@[simp, grind =]
theorem RemarkSpace.le_iff {x y : RemarkSpace} :
    x ≤ y ↔
      x = y ∨
        (x.val = qSeq ∧ y.val = pSeq) ∨
        (∃ m : ℕ, x.val = aSeq m ∧ y.val = rSeq m) ∨
        (∃ m k : ℕ, x.val = uSeq m k ∧ y.val = vSeq m k) := by
  rfl

/-! ### Closedness of the Order Graph (`OrderClosedTopology RemarkSpace`) -/

private lemma eventually_const_of_tendsto_natCast {ns : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun i ↦ (ns i : ℝ)) atTop (𝓝 c)) :
    ∃ N : ℕ, ∀ i ≥ N, ns i = ns N := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (h.eventually (Metric.ball_mem_nhds c (ε := 1 / 2) (by norm_num)))
  refine ⟨N, fun i hi ↦ ?_⟩
  have hi_dist : |(ns i : ℝ) - c| < 1 / 2 := by simpa [Real.dist_eq] using hN i hi
  have hN_dist : |(ns N : ℝ) - c| < 1 / 2 := by simpa [Real.dist_eq] using hN N le_rfl
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (ns i : ℝ) + 1 ≤ (ns N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [abs_lt.1 hi_dist, abs_lt.1 hN_dist]
  · have hstep : (ns N : ℝ) + 1 ≤ (ns i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [abs_lt.1 hi_dist, abs_lt.1 hN_dist]

private lemma isClosed_range_aSeq_rSeq :
    IsClosed (Set.range fun m : ℕ ↦ (aSeq m, rSeq m)) := by
  refine IsSeqClosed.isClosed fun seq pt hmem hlim ↦ ?_
  choose ms hms using hmem
  have hcoord1 : Tendsto (fun i ↦ (ms i : ℝ)) atTop (𝓝 (pt.2 1)) :=
    ((((continuous_apply 1).comp continuous_snd).tendsto pt).comp hlim).congr fun i ↦ by
      simp [← hms i]
  obtain ⟨N, hN⟩ := eventually_const_of_tendsto_natCast hcoord1
  have heq : seq =ᶠ[atTop] fun _ ↦ (aSeq (ms N), rSeq (ms N)) :=
    eventually_atTop.2 ⟨N, fun i hi ↦ by rw [← hms i, hN i hi]⟩
  exact ⟨ms N, (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)).symm⟩

private lemma isClosed_range_uSeq_vSeq :
    IsClosed (Set.range fun p : ℕ × ℕ ↦ (uSeq p.1 p.2, vSeq p.1 p.2)) := by
  refine IsSeqClosed.isClosed fun seq pt hmem hlim ↦ ?_
  choose ps hps using hmem
  have hcoord_m : Tendsto (fun i ↦ ((ps i).1 : ℝ)) atTop (𝓝 (pt.1 1)) :=
    ((((continuous_apply 1).comp continuous_fst).tendsto pt).comp hlim).congr fun i ↦ by
      simp [← hps i]
  obtain ⟨N₁, hN₁⟩ := eventually_const_of_tendsto_natCast hcoord_m
  set m₀ : ℕ := (ps N₁).1
  have hcoord_k : Tendsto (fun i ↦ ((ps i).2 : ℝ)) atTop (𝓝 (pt.2 (m₀ + 2) - 1)) := by
    have hsub :=
      ((((continuous_apply (m₀ + 2)).comp continuous_snd).tendsto pt).comp hlim).sub_const (1 : ℝ)
    refine hsub.congr' (eventually_atTop.2 ⟨N₁, fun i hi ↦ ?_⟩)
    simp [Function.comp_def, ← hps i, hN₁ i hi]
  obtain ⟨N₂, hN₂⟩ := eventually_const_of_tendsto_natCast hcoord_k
  let N : ℕ := max N₁ N₂
  have heq : seq =ᶠ[atTop] fun _ ↦ (uSeq (ps N).1 (ps N).2, vSeq (ps N).1 (ps N).2) :=
    eventually_atTop.2 ⟨N, fun i hi ↦ by
      have hp : ps i = ps N := Prod.ext
        ((hN₁ i ((le_max_left _ _).trans hi)).trans (hN₁ N (le_max_left _ _)).symm)
        ((hN₂ i ((le_max_right _ _).trans hi)).trans (hN₂ N (le_max_right _ _)).symm)
      simpa only [hp] using (hps i).symm⟩
  exact ⟨ps N, (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)).symm⟩

instance : OrderClosedTopology RemarkSpace where
  isClosed_le' := by
    let e : RemarkSpace × RemarkSpace → (ℕ → ℝ) × (ℕ → ℝ) := fun p ↦ (p.1.val, p.2.val)
    have he_cont : Continuous e :=
      (RemarkSpace.homeomorph.continuous.comp continuous_fst).prodMk
        (RemarkSpace.homeomorph.continuous.comp continuous_snd)
    let G : Set ((ℕ → ℝ) × (ℕ → ℝ)) :=
      (Set.diagonal (ℕ → ℝ) ∪ {(qSeq, pSeq)}) ∪
        (Set.range (fun m : ℕ ↦ (aSeq m, rSeq m)) ∪
          Set.range (fun p : ℕ × ℕ ↦ (uSeq p.1 p.2, vSeq p.1 p.2)))
    have hG_closed : IsClosed G :=
      (isClosed_diagonal.union isClosed_singleton).union
        (isClosed_range_aSeq_rSeq.union isClosed_range_uSeq_vSeq)
    have hpre : {p : RemarkSpace × RemarkSpace | p.1 ≤ p.2} = e ⁻¹' G := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, RemarkSpace.le_iff, RemarkSpace.ext_iff, Set.mem_preimage, G, e,
        Set.mem_union, Set.mem_diagonal_iff, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_range,
        Prod.exists]
      grind
    exact hpre ▸ hG_closed.preimage he_cont

/-! ### Convergence Properties and Collapse of Continuous Monotone Functions -/

private lemma tendsto_aSeq : Tendsto aSeq atTop (𝓝 pSeq) := by
  refine tendsto_pi_nhds.2 fun j ↦ ?_
  by_cases hj : j = 0
  · subst hj
    simpa only [aSeq_apply, pSeq_apply, ↓reduceIte, sub_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · simp only [aSeq_apply, pSeq_apply, hj, ↓reduceIte]; exact tendsto_const_nhds

private lemma tendsto_uSeq (m : ℕ) : Tendsto (uSeq m) atTop (𝓝 (rSeq m)) := by
  refine tendsto_pi_nhds.2 fun j ↦ ?_
  by_cases hj : j = 0
  · subst hj
    simpa only [uSeq_apply, rSeq_apply, ↓reduceIte, add_zero] using
      (tendsto_const_nhds (x := (3 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · simp only [uSeq_apply, rSeq_apply, hj, ↓reduceIte]; exact tendsto_const_nhds

private lemma tendsto_vSeq_diag (K : ℕ → ℕ) :
    Tendsto (fun m ↦ vSeq m (K m)) atTop (𝓝 qSeq) := by
  refine tendsto_pi_nhds.2 fun j ↦ ?_
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨j + 1, fun m hm ↦ ?_⟩)
  have hne : j ≠ m + 2 := by omega
  simp [vSeq_apply, qSeq_apply, hne]

/-- Every continuous monotone function `h : RemarkSpace → ℝ` takes the same value at `⟨pSeq⟩` and
`⟨qSeq⟩`, despite `⟨qSeq⟩ < ⟨pSeq⟩`. -/
theorem continuous_monotone_eq_at_points {h : RemarkSpace → ℝ}
    (hcont : Continuous h) (hmono : Monotone h) :
    h ⟨pSeq⟩ = h ⟨qSeq⟩ := by
  have hqp : (⟨qSeq⟩ : RemarkSpace) ≤ ⟨pSeq⟩ := RemarkSpace.le_iff.2 (.inr (.inl ⟨rfl, rfl⟩))
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hmono hqp)
  have hex : ∀ m : ℕ, ∃ k : ℕ, h ⟨rSeq m⟩ - ε ≤ h ⟨uSeq m k⟩ := fun m ↦ by
    have hhu : Tendsto (fun k ↦ h ⟨uSeq m k⟩) atTop (𝓝 (h ⟨rSeq m⟩)) :=
      (hcont.tendsto ⟨rSeq m⟩).comp
        ((RemarkSpace.homeomorph.symm.continuous.tendsto (rSeq m)).comp (tendsto_uSeq m))
    obtain ⟨k, hk⟩ := (hhu.eventually (Ioi_mem_nhds (a := h ⟨rSeq m⟩ - ε) (by linarith))).exists
    exact ⟨k, le_of_lt hk⟩
  choose K hK using hex
  have hstep : ∀ m : ℕ, h ⟨aSeq m⟩ ≤ h ⟨vSeq m (K m)⟩ + ε := fun m ↦ by
    have har : (⟨aSeq m⟩ : RemarkSpace) ≤ ⟨rSeq m⟩ :=
      RemarkSpace.le_iff.2 (.inr (.inr (.inl ⟨m, rfl, rfl⟩)))
    have huv : (⟨uSeq m (K m)⟩ : RemarkSpace) ≤ ⟨vSeq m (K m)⟩ :=
      RemarkSpace.le_iff.2 (.inr (.inr (.inr ⟨m, K m, rfl, rfl⟩)))
    linarith [hmono har, hK m, hmono huv]
  have ha : Tendsto (fun m ↦ h ⟨aSeq m⟩) atTop (𝓝 (h ⟨pSeq⟩)) :=
    (hcont.tendsto ⟨pSeq⟩).comp
      ((RemarkSpace.homeomorph.symm.continuous.tendsto pSeq).comp tendsto_aSeq)
  have hv : Tendsto (fun m ↦ h ⟨vSeq m (K m)⟩ + ε) atTop (𝓝 (h ⟨qSeq⟩ + ε)) :=
    ((hcont.tendsto ⟨qSeq⟩).comp
      ((RemarkSpace.homeomorph.symm.continuous.tendsto qSeq).comp
        (tendsto_vSeq_diag K))).add_const ε
  exact le_of_tendsto_of_tendsto' ha hv hstep

/-! ### Counterexample to Unguarded Remark 3.1 and Failure of Ordered Normality -/

/-- The points `⟨pSeq⟩` and `⟨qSeq⟩` in `RemarkSpace` are distinct, with `⟨qSeq⟩ ≤ ⟨pSeq⟩` and
`¬ ⟨pSeq⟩ ≤ ⟨qSeq⟩`. -/
theorem mk_pSeq_ne_and_not_le_mk_qSeq :
    (⟨pSeq⟩ : RemarkSpace) ≠ ⟨qSeq⟩ ∧
      (⟨qSeq⟩ : RemarkSpace) ≤ ⟨pSeq⟩ ∧
      ¬ (⟨pSeq⟩ : RemarkSpace) ≤ ⟨qSeq⟩ := by
  have hne : (⟨pSeq⟩ : RemarkSpace) ≠ ⟨qSeq⟩ := fun h ↦ by
    have h0 := congr_fun (RemarkSpace.ext_iff.1 h) 0; simp at h0
  have hqp : (⟨qSeq⟩ : RemarkSpace) ≤ ⟨pSeq⟩ := RemarkSpace.le_iff.2 (.inr (.inl ⟨rfl, rfl⟩))
  exact ⟨hne, hqp, fun hpq ↦ hne (le_antisymm hpq hqp)⟩

/-- Explicit Dirac-measure counterexample on `RemarkSpace`: `δ_{⟨pSeq⟩}` and `δ_{⟨qSeq⟩}` are
distinct Borel probability measures separated by the closed upper set `Set.Ici ⟨pSeq⟩`, yet assign
identical integrals to every continuous monotone function `RemarkSpace → ℝ`. -/
theorem dirac_pSeq_qSeq_counterexample :
    let μ : Measure RemarkSpace := Measure.dirac ⟨pSeq⟩
    let ν : Measure RemarkSpace := Measure.dirac ⟨qSeq⟩
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      (∀ h : RemarkSpace → ℝ, Continuous h → Monotone h → ∫ x, h x ∂μ = ∫ x, h x ∂ν) ∧
      (∀ h : RemarkSpace → ℝ, Continuous h → IsMonoUnitBounded h →
        ∫ x, h x ∂μ = ∫ x, h x ∂ν) ∧
      IsClosed (Set.Ici (⟨pSeq⟩ : RemarkSpace)) ∧
      IsUpperSet (Set.Ici (⟨pSeq⟩ : RemarkSpace)) ∧
      μ.real (Set.Ici ⟨pSeq⟩) = 1 ∧
      ν.real (Set.Ici ⟨pSeq⟩) = 0 := by
  obtain ⟨_, _, hnot_pq⟩ := mk_pSeq_ne_and_not_le_mk_qSeq
  have hμC : (Measure.dirac (⟨pSeq⟩ : RemarkSpace)).real (Set.Ici ⟨pSeq⟩) = 1 := by
    rw [measureReal_def, Measure.dirac_apply' _ isClosed_Ici.measurableSet]; simp
  have hνC : (Measure.dirac (⟨qSeq⟩ : RemarkSpace)).real (Set.Ici ⟨pSeq⟩) = 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ isClosed_Ici.measurableSet]
    simp [Set.mem_Ici, hnot_pq]
  have hne_meas : (Measure.dirac (⟨pSeq⟩ : RemarkSpace)) ≠ Measure.dirac ⟨qSeq⟩ := fun heq ↦ by
    have h := congr_arg (fun ρ : Measure RemarkSpace ↦ ρ.real (Set.Ici ⟨pSeq⟩)) heq
    linarith
  refine ⟨inferInstance, inferInstance, hne_meas, ?_, ?_, isClosed_Ici, IsUpperSet.Ici _,
    hμC, hνC⟩
  · intro h hcont hmono
    rw [integral_dirac, integral_dirac]
    exact continuous_monotone_eq_at_points hcont hmono
  · intro h hcont hh
    rw [integral_dirac, integral_dirac]
    exact continuous_monotone_eq_at_points hcont (isMonoUnitBounded_iff.1 hh).1

/-- On the partially ordered Polish Borel space `RemarkSpace`, there exist two distinct Borel
probability measures that agree on all continuous monotone functions `h : RemarkSpace → ℝ` (and all
continuous `h ∈ iH`), while disagreeing on a closed upper set. -/
theorem exists_ne_probMeasure_integral_eq_forall_continuous_monotone :
    ∃ μ ν : Measure RemarkSpace,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      (∀ h : RemarkSpace → ℝ, Continuous h → Monotone h → ∫ x, h x ∂μ = ∫ x, h x ∂ν) ∧
      (∀ h : RemarkSpace → ℝ, Continuous h → IsMonoUnitBounded h →
        ∫ x, h x ∂μ = ∫ x, h x ∂ν) ∧
      (∃ C : Set RemarkSpace, IsClosed C ∧ IsUpperSet C ∧ μ.real C ≠ ν.real C) := by
  obtain ⟨hμ, hν, hne, hint_mono, hint_iH, hC_cl, hC_up, hμC, hνC⟩ := dirac_pSeq_qSeq_counterexample
  exact ⟨Measure.dirac ⟨pSeq⟩, Measure.dirac ⟨qSeq⟩, hμ, hν, hne, hint_mono, hint_iH,
    Set.Ici ⟨pSeq⟩, hC_cl, hC_up, by linarith⟩

/-- `RemarkSpace` is not normally ordered in the sense of Nachbin, demonstrating that
`[Order.IsNormallyOrderedSpace S]` cannot be omitted from
`eq_of_forall_continuous_isMonoUnitBounded_integral_eq`. -/
theorem not_isNormallyOrderedSpace_remarkSpace : ¬ Order.IsNormallyOrderedSpace RemarkSpace := by
  intro hnorm
  obtain ⟨μ, ν, hμ, hν, hne, -, hint_iH, -⟩ :=
    exists_ne_probMeasure_integral_eq_forall_continuous_monotone
  exact hne (@eq_of_forall_continuous_isMonoUnitBounded_integral_eq RemarkSpace _ _ _ _ _ _
    hnorm μ ν hμ hν hint_iH)

/-- Existential Polish Borel counterexample refuting the unguarded continuous-monotone measure
separation clause in Remark 3.1: there exists a nonempty Polish Borel space `S`
with a closed partial order and distinct Borel probability measures `μ ≠ ν` agreeing on all
continuous monotone functions `S → ℝ` while disagreeing on a closed upper set. -/
theorem exists_polish_orderClosed_counterexample_remark_3_1 :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : PolishSpace S)
      (_ : MeasurableSpace S) (_ : BorelSpace S)
      (_ : PartialOrder S) (_ : OrderClosedTopology S)
      (_ : Nonempty S) (μ ν : Measure S),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      (∀ h : S → ℝ, Continuous h → Monotone h → ∫ x, h x ∂μ = ∫ x, h x ∂ν) ∧
      (∀ h : S → ℝ, Continuous h → IsMonoUnitBounded h → ∫ x, h x ∂μ = ∫ x, h x ∂ν) ∧
      (∃ C : Set S, IsClosed C ∧ IsUpperSet C ∧ μ.real C ≠ ν.real C) := by
  obtain ⟨μ, ν, hμ, hν, hne, hint_mono, hint_iH, hC⟩ :=
    exists_ne_probMeasure_integral_eq_forall_continuous_monotone
  exact ⟨RemarkSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, μ, ν, hμ, hν, hne, hint_mono, hint_iH, hC⟩

end Papers.arxiv_2410_00472
