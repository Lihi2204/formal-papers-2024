module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2410_22908.FederatedEnv

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pre-Sampled Product Tape Probability Space for Fed-UCBVI

This module constructs the canonical finite product probability space `FedTape S A H M T`
for the mixture-transition generative model (Eq. (14) of `arXiv:2410.22908`), together with:

* `bernoulliPMF`: non-deprecated Bernoulli `PMF Bool` with parameter `p ∈ [0, 1]`.
* `piPMF`: finite product `PMF` over arbitrary finite index sets, with coordinate-law and
  `iIndepFun` theorems (`piPMF_map_eval`, `piPMF_iIndepFun_comp`).
* `condExp_comap_eq_of_fiber_sum`: fiber-sum characterization of conditional expectation
  with respect to discrete observation σ-algebras `MeasurableSpace.comap g ⊤`.
* `piPMF_fiber_sum_of_fresh` and `tapePMF_fiber_sum_mixDraw`: fresh-cell factorization
  lemmas establishing that reading previously unread mixture cells yields the exact
  one-step conditional kernel `E.agentKernel i h s a`.
* `FedTape`, `tapePMF`, `tapeMeasure`: the concrete pre-sampled tape space for `Fed-UCBVI`.
-/

public section

namespace Papers.arxiv_2410_22908

universe u v

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### Bernoulli PMF -/

/-- Bernoulli `PMF Bool` assigning mass `p` to `true` and `1 - p` to `false`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    convert hasSum_fintype (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
      using 1
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩

theorem bernoulliPMF_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernoulliPMF p hp0 hp1 b).toReal = if b then p else 1 - p := by
  cases b
  · change (ENNReal.ofReal (1 - p)).toReal = 1 - p
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)
  · change (ENNReal.ofReal p).toReal = p
    exact ENNReal.toReal_ofReal hp0

/-! ### Finite Product PMF and Independence -/

section FiniteProductPMF

/-- Finite product `PMF` on the dependent function space `∀ k : ι, α k`. -/
noncomputable def piPMF {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ k, Finite (α k)]
    (q : ∀ k, PMF (α k)) : PMF (∀ k, α k) :=
  ⟨fun ω ↦ ∏ k : ι, q k (ω k), by
    classical
    let _ : ∀ k, Fintype (α k) := fun k ↦ Fintype.ofFinite (α k)
    convert hasSum_fintype (fun ω : ∀ k, α k ↦ ∏ k : ι, q k (ω k)) using 1
    symm
    calc
      ∑ ω : ∀ k, α k, ∏ k : ι, q k (ω k)
          = ∏ k : ι, ∑ x : α k, q k x := (Fintype.prod_sum (fun k x ↦ q k x)).symm
      _ = ∏ _k : ι, (1 : ℝ≥0∞) := Finset.prod_congr rfl fun k _ ↦ by
            have h1 := (q k).tsum_coe; rwa [tsum_fintype] at h1
      _ = 1 := Finset.prod_const_one⟩

theorem piPMF_apply {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ k, Finite (α k)]
    (q : ∀ k, PMF (α k)) (ω : ∀ k, α k) :
    piPMF q ω = ∏ k : ι, q k (ω k) := by rfl

theorem piPMF_toReal {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ k, Finite (α k)]
    (q : ∀ k, PMF (α k)) (ω : ∀ k, α k) :
    (piPMF q ω).toReal = ∏ k : ι, (q k (ω k)).toReal := by
  rw [piPMF_apply, ENNReal.toReal_prod]

/-- Marginal sum over a cylinder event on a finite product `PMF`. -/
theorem piPMF_sum_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] (q : ∀ k, PMF (α k)) (P : ∀ k, α k → Prop)
    [∀ k, DecidablePred (P k)] :
    ∑ ω : ∀ k, α k, (if ∀ k, P k (ω k) then piPMF q ω else 0) =
      ∏ k : ι, ∑ x : α k, if P k x then q k x else 0 := by
  classical
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : ∀ k, P k (ω k)
  · simp [h, piPMF_apply]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨k₀, hk₀⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp only [hk₀, ↓reduceIte])

/-- Marginal probability of a single coordinate function under `piPMF`. -/
theorem piPMF_toMeasure_preimage_eval {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ k, Fintype (α k)] {γ : Type*} (q : ∀ k, PMF (α k)) (k₀ : ι)
    (f : α k₀ → γ) (B : Set γ) :
    let _ : MeasurableSpace (∀ k, α k) := ⊤
    (piPMF q).toMeasure ((fun ω ↦ f (ω k₀)) ⁻¹' B) =
      ∑ x : α k₀, B.indicator (fun _ ↦ q k₀ x) (f x) := by
  classical
  intro _
  rw [PMF.toMeasure_apply_fintype]
  let P : ∀ k : ι, α k → Prop := fun k x ↦ if h : k = k₀ then f (h ▸ x) ∈ B else True
  have h1 : ∑ ω : ∀ k, α k, ((fun ω ↦ f (ω k₀)) ⁻¹' B).indicator (piPMF q) ω =
      ∑ ω : ∀ k, α k, if ∀ k, P k (ω k) then piPMF q ω else 0 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hB : f (ω k₀) ∈ B
    · have hall : ∀ k, P k (ω k) := fun k ↦ by
        dsimp [P]; split_ifs with hk
        subst hk; exact hB
      have hmem : ω ∈ (fun ω ↦ f (ω k₀)) ⁻¹' B := hB
      simp [Set.indicator_of_mem hmem, hall]
    · have hnot : ¬ ∀ k, P k (ω k) := fun hall ↦ by
        have := hall k₀; simp [P, hB] at this
      have hmem : ω ∉ (fun ω ↦ f (ω k₀)) ⁻¹' B := hB
      simp [Set.indicator_of_notMem hmem, hnot]
  rw [h1, piPMF_sum_cylinder q P, Finset.prod_eq_single k₀]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : f x ∈ B <;> simp [P, hx]
  · intro k _ hne
    simp only [P, hne, ↓reduceDIte, ↓reduceIte]
    have h1 := (q k).tsum_coe; rwa [tsum_fintype] at h1
  · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Pushforward law of a single coordinate transformation under `piPMF`. -/
theorem piPMF_map_eval {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ k, Finite (α k)]
    {γ : Type*} [MeasurableSpace γ] (q : ∀ k, PMF (α k)) (k₀ : ι) (f : α k₀ → γ) :
    let _ : MeasurableSpace (∀ k, α k) := ⊤
    (piPMF q).toMeasure.map (fun ω ↦ f (ω k₀)) = ((q k₀).map f).toMeasure := by
  classical
  intro _
  let _ : ∀ k, Fintype (α k) := fun k ↦ Fintype.ofFinite (α k)
  let _ : MeasurableSpace (α k₀) := ⊤
  ext B hB
  rw [Measure.map_apply measurable_from_top hB, piPMF_toMeasure_preimage_eval]
  have hmap := PMF.toMeasure_map (p := q k₀) (f := f) measurable_from_top
  rw [← hmap, Measure.map_apply measurable_from_top hB, PMF.toMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : f x ∈ B <;> simp [hx]

/-- Distinct coordinates of `piPMF` (after arbitrary coordinatewise maps) are mutually
independent under `(piPMF q).toMeasure` with the discrete σ-algebra `⊤`. -/
theorem piPMF_iIndepFun_comp {ι κ : Type*} [Fintype ι] {α : ι → Type*} [∀ k, Finite (α k)]
    {γ : κ → Type*} [∀ j, MeasurableSpace (γ j)] (q : ∀ k, PMF (α k)) (e : κ ↪ ι)
    (f : ∀ j, α (e j) → γ j) :
    let _ : MeasurableSpace (∀ k, α k) := ⊤
    iIndepFun (fun j ω ↦ f j (ω (e j))) (piPMF q).toMeasure := by
  classical
  intro _
  let _ : ∀ k, Fintype (α k) := fun k ↦ Fintype.ofFinite (α k)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let μ := (piPMF q).toMeasure
  let P : ∀ k : ι, α k → Prop := fun k x ↦ ∀ j ∈ S, ∀ h : e j = k, f j (h ▸ x) ∈ sets j
  have hlhs : μ (⋂ j ∈ S, (fun ω ↦ f j (ω (e j))) ⁻¹' sets j) =
      ∏ k : ι, ∑ x : α k, if P k x then q k x else 0 := by
    rw [PMF.toMeasure_apply_fintype]
    have hrew : ∑ ω : ∀ k, α k,
        (⋂ j ∈ S, (fun ω ↦ f j (ω (e j))) ⁻¹' sets j).indicator (piPMF q) ω =
        ∑ ω : ∀ k, α k, if ∀ k, P k (ω k) then piPMF q ω else 0 := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hmem : ω ∈ ⋂ j ∈ S, (fun ω ↦ f j (ω (e j))) ⁻¹' sets j
      · have hall : ∀ k, P k (ω k) := fun k j hj hk ↦ by
          subst hk; simpa using Set.mem_iInter₂.mp hmem j hj
        simp [Set.indicator_of_mem hmem, hall]
      · have hnot : ¬ ∀ k, P k (ω k) := fun hall ↦
          hmem (Set.mem_iInter₂.mpr fun j hj ↦ hall (e j) j hj rfl)
        simp [Set.indicator_of_notMem hmem, hnot]
    rw [hrew, piPMF_sum_cylinder q P]
  rw [hlhs]
  have hprod_split :
      ∏ k : ι, (∑ x : α k, if P k x then q k x else 0) =
      ∏ k ∈ S.image e, ∑ x : α k, if P k x then q k x else 0 := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hall : ∀ x : α k, P k x := fun _ j hj heq ↦
      absurd (Finset.mem_image.mpr ⟨j, hj, heq⟩) hk
    simp only [hall, ↓reduceIte]
    have h1 := (q k).tsum_coe; rwa [tsum_fintype] at h1
  rw [hprod_split, Finset.prod_image (fun a _ b _ h ↦ e.injective h)]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [piPMF_toMeasure_preimage_eval]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hfx : f j x ∈ sets j
  · have hp : P (e j) x := fun j' _ heq ↦ by
      have hjj : j' = j := e.injective heq; subst hjj; exact hfx
    simp only [Set.indicator_of_mem hfx, hp, ↓reduceIte]
  · have hnp : ¬ P (e j) x := fun hall ↦ hfx (hall j hj rfl)
    simp only [Set.indicator_of_notMem hfx, hnp, ↓reduceIte]

/-- Fresh-cell factorization of a fiber sum on a finite product `PMF`:
if the fiber predicate `g ω = b` does not depend on coordinates in `U` and `f ω` on that fiber
depends only on coordinates in `U`, then the weighted sum of `f` over the fiber factors as
`(fiber probability) * (expectation of ψ over U)`. -/
theorem piPMF_fiber_sum_of_fresh {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {α : ι → Type*} [∀ k, Fintype (α k)]
    (q : ∀ k, PMF (α k)) (g : (∀ k, α k) → β) (b : β) (U : Finset ι)
    (f : (∀ k, α k) → ℝ) (ψ : (∀ u : U, α u) → ℝ)
    (hg_indep : ∀ ω ω', (∀ k ∉ U, ω k = ω' k) → (g ω = b ↔ g ω' = b))
    (hf_eq : ∀ ω, g ω = b → f ω = ψ (fun u ↦ ω u)) :
    ∑ ω : ∀ k, α k, (if g ω = b then (piPMF q ω).toReal * f ω else 0) =
      (∑ ω : ∀ k, α k, if g ω = b then (piPMF q ω).toReal else 0) *
        ∑ v : (∀ u : U, α u), (∏ u : U, (q u (v u)).toReal) * ψ v := by
  classical
  let e : (∀ k, α k) ≃ (∀ u : {k // k ∉ U}, α u) × (∀ u : U, α u) :=
    { toFun := fun ω ↦ (fun u ↦ ω u, fun u ↦ ω u)
      invFun := fun p k ↦ if hk : k ∈ U then p.2 ⟨k, hk⟩ else p.1 ⟨k, hk⟩
      left_inv := fun ω ↦ by funext k; by_cases hk : k ∈ U <;> simp [hk]
      right_inv := fun p ↦ by ext k <;> simp [k.2] }
  have hp_split : ∀ p : (∀ u : {k // k ∉ U}, α u) × (∀ u : U, α u),
      (piPMF q (e.symm p)).toReal =
        (∏ u : {k // k ∉ U}, (q u (p.1 u)).toReal) * (∏ u : U, (q u (p.2 u)).toReal) := by
    intro p
    rw [piPMF_toReal,
      ← Fintype.prod_subtype_mul_prod_subtype (fun k ↦ k ∈ U) (fun k ↦ (q k (e.symm p k)).toReal),
      mul_comm]
    congr 1
    · refine Fintype.prod_congr _ _ fun u ↦ ?_; simp [e, u.2]
    · have hsub : (Subtype.fintype fun k ↦ k ∈ U) = Finset.Subtype.fintype U :=
        Subsingleton.elim _ _
      rw [hsub]
      refine Fintype.prod_congr _ _ fun u ↦ ?_; simp [e, u.2]
  have hsum_v_one : ∑ v : (∀ u : U, α u), (∏ u : U, (q u (v u)).toReal) = 1 := by
    rw [← Fintype.prod_sum (fun (u : U) (x : α u) ↦ (q u x).toReal)]
    exact Finset.prod_eq_one fun u _ ↦ pmf_sum_toReal_eq_one (q u)
  let v₀ : ∀ u : U, α u := fun u ↦ (q u).support_nonempty.some
  have hg_outer : ∀ (w : ∀ u : {k // k ∉ U}, α u) (v : ∀ u : U, α u),
      g (e.symm (w, v)) = b ↔ g (e.symm (w, v₀)) = b := fun w v ↦
    hg_indep _ _ fun k hk ↦ by simp [e, hk]
  have h1 : ∑ ω : ∀ k, α k, (if g ω = b then (piPMF q ω).toReal * f ω else 0) =
      (∑ w : ∀ u : {k // k ∉ U}, α u,
        if g (e.symm (w, v₀)) = b then ∏ u : {k // k ∉ U}, (q u (w u)).toReal else 0) *
      (∑ v : ∀ u : U, α u, (∏ u : U, (q u (v u)).toReal) * ψ v) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : g (e.symm (w, v₀)) = b
    · simp only [hw, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hwv : g (e.symm (w, v)) = b := (hg_outer w v).mpr hw
      simp only [hwv, ↓reduceIte, hp_split (w, v), hf_eq _ hwv]
      have hv_eq : (fun u : U ↦ e.symm (w, v) u) = v := by funext u; simp [e, u.2]
      rw [hv_eq]; ring
    · simp only [hw, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hnwv : g (e.symm (w, v)) ≠ b := fun h ↦ hw ((hg_outer w v).mp h)
      simp only [hnwv, ↓reduceIte]
  have h2 : ∑ ω : ∀ k, α k, (if g ω = b then (piPMF q ω).toReal else 0) =
      ∑ w : ∀ u : {k // k ∉ U}, α u,
        if g (e.symm (w, v₀)) = b then ∏ u : {k // k ∉ U}, (q u (w u)).toReal else 0 := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : g (e.symm (w, v₀)) = b
    · simp only [hw, ↓reduceIte]
      calc
        ∑ v : ∀ u : U, α u,
            (if g (e.symm (w, v)) = b then (piPMF q (e.symm (w, v))).toReal else 0)
            = ∑ v : ∀ u : U, α u,
                (∏ u : {k // k ∉ U}, (q u (w u)).toReal) * (∏ u : U, (q u (v u)).toReal) :=
          Finset.sum_congr rfl fun v _ ↦ by
            simp only [(hg_outer w v).mpr hw, ↓reduceIte, hp_split]
        _ = (∏ u : {k // k ∉ U}, (q u (w u)).toReal) *
              ∑ v : ∀ u : U, α u, (∏ u : U, (q u (v u)).toReal) := (Finset.mul_sum _ _ _).symm
        _ = ∏ u : {k // k ∉ U}, (q u (w u)).toReal := by rw [hsum_v_one, mul_one]
    · simp only [hw, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hnwv : g (e.symm (w, v)) ≠ b := fun h ↦ hw ((hg_outer w v).mp h)
      simp only [hnwv, ↓reduceIte]
  rw [h1, h2]

end FiniteProductPMF

/-! ### Discrete Conditional Expectation on Finite Spaces -/

section DiscreteCondExp

/-- If `g₁` factors through `g₂`, then `comap g₁ ⊤ ≤ comap g₂ ⊤`. -/
theorem comap_top_le_of_comp {Ω β₁ β₂ : Type*} {g₁ : Ω → β₁} {g₂ : Ω → β₂}
    (proj : β₂ → β₁) (h : ∀ ω, g₁ ω = proj (g₂ ω)) :
    MeasurableSpace.comap g₁ ⊤ ≤ MeasurableSpace.comap g₂ ⊤ := by
  rintro s ⟨B, _, rfl⟩
  refine ⟨proj ⁻¹' B, trivial, ?_⟩
  ext ω; simp [h ω]

/-- Any function of `g` is strongly measurable with respect to `MeasurableSpace.comap g ⊤`. -/
theorem stronglyMeasurable_comap_top {Ω β : Type*} (g : Ω → β) (h : β → ℝ) :
    StronglyMeasurable[MeasurableSpace.comap g ⊤] (fun ω ↦ h (g ω)) := by
  let _ : MeasurableSpace β := ⊤
  have hg : Measurable[MeasurableSpace.comap g ⊤] g :=
    fun s _ ↦ ⟨s, trivial, rfl⟩
  exact (measurable_from_top.comp hg).stronglyMeasurable

/-- On a finite discrete probability space `(Ω, ⊤, p.toMeasure)`, a function `h ∘ g` is the
conditional expectation `μ[f | comap g ⊤]` whenever the weighted fiber sums match for every `b`. -/
theorem condExp_comap_eq_of_fiber_sum {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    (p : PMF Ω) (g : Ω → β) (f : Ω → ℝ) (h : β → ℝ)
    (hfiber : ∀ b : β,
      ∑ ω : Ω, (if g ω = b then (p ω).toReal * f ω else 0) =
        (∑ ω : Ω, if g ω = b then (p ω).toReal else 0) * h b) :
    let _ : MeasurableSpace Ω := ⊤
    p.toMeasure[f | MeasurableSpace.comap g ⊤] =ᵐ[p.toMeasure] fun ω ↦ h (g ω) := by
  classical
  intro _
  let μ := p.toMeasure
  have hm : MeasurableSpace.comap g ⊤ ≤ (⊤ : MeasurableSpace Ω) := le_top
  have hfin : ∀ φ : Ω → ℝ, Integrable φ μ := fun φ ↦ by
    let ω₀ : Ω := p.support_nonempty.some
    refine Integrable.of_bound measurable_from_top.aestronglyMeasurable
      (Finset.univ.sup' ⟨ω₀, Finset.mem_univ _⟩ (fun ω ↦ ‖φ ω‖))
      (Filter.Eventually.of_forall fun ω ↦
        Finset.le_sup' (fun ω ↦ ‖φ ω‖) (Finset.mem_univ ω))
  have hsetInt : ∀ (φ : Ω → ℝ) (s : Set Ω),
      ∫ ω in s, φ ω ∂μ = ∑ ω : Ω, if ω ∈ s then (p ω).toReal * φ ω else 0 := by
    intro φ s
    rw [← integral_indicator (show MeasurableSet s from trivial), integral_fintype (hfin _)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hmeas_sing : (μ {ω}).toReal = (p ω).toReal := by
      rw [PMF.toMeasure_apply_singleton _ ω trivial]
    rw [Measure.real, hmeas_sing, smul_eq_mul]
    by_cases hω : ω ∈ s <;> simp [hω]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hfin f)
    (fun s _ _ ↦ (hfin _).integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_comap_top g h).aestronglyMeasurable
  rcases hs with ⟨B, _, rfl⟩
  rw [hsetInt _ (g ⁻¹' B), hsetInt _ (g ⁻¹' B)]
  have hpart : ∀ φ : Ω → ℝ,
      ∑ ω : Ω, (if ω ∈ g ⁻¹' B then (p ω).toReal * φ ω else 0) =
      ∑ b ∈ Finset.univ.image g,
        if b ∈ B then ∑ ω : Ω, (if g ω = b then (p ω).toReal * φ ω else 0) else 0 := by
    intro φ
    calc
      ∑ ω : Ω, (if ω ∈ g ⁻¹' B then (p ω).toReal * φ ω else 0)
          = ∑ ω : Ω, ∑ b ∈ Finset.univ.image g,
              if b ∈ B then (if g ω = b then (p ω).toReal * φ ω else 0) else 0 := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [Finset.sum_eq_single (g ω)]
        · by_cases hB : g ω ∈ B <;> simp [hB]
        · intro b _ hne; by_cases hB : b ∈ B <;> simp [hB, Ne.symm hne]
        · intro hmem
          exact absurd (Finset.mem_image_of_mem g (Finset.mem_univ ω)) hmem
      _ = ∑ b ∈ Finset.univ.image g, ∑ ω : Ω,
            if b ∈ B then (if g ω = b then (p ω).toReal * φ ω else 0) else 0 :=
        Finset.sum_comm
      _ = ∑ b ∈ Finset.univ.image g,
            if b ∈ B then ∑ ω : Ω, (if g ω = b then (p ω).toReal * φ ω else 0) else 0 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hB : b ∈ B <;> simp [hB]
  rw [hpart (fun ω ↦ h (g ω)), hpart f]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hB : b ∈ B
  · simp only [hB, ↓reduceIte, hfiber b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hg : g ω = b <;> simp [hg]
  · simp only [hB, ↓reduceIte]

end DiscreteCondExp

/-! ### Concrete Pre-Sampled Tape Space `FedTape` -/

/-- Index set of all pre-sampled random draws in `Fed-UCBVI`:
* `common h s a j`: `j`-th common-kernel transition sample from `P_h^c(· | s, a)`.
* `coin h s a j`: `j`-th mixture-selector Bernoulli draw `ξ ∼ Bern(ε_p)` at `(h, s, a)`.
* `indiv i h s a k`: `k`-th individual-kernel transition sample from `P_h^{ind, i}(· | s, a)`. -/
inductive TapeIdx (S A : Type*) (H M T : ℕ) where
  | common (h : Fin H) (s : S) (a : A) (j : Fin (M * T))
  | coin (h : Fin H) (s : S) (a : A) (j : Fin (M * T))
  | indiv (i : Fin M) (h : Fin H) (s : S) (a : A) (k : Fin T)
  deriving DecidableEq

/-- Value type stored at each tape cell `idx : TapeIdx S A H M T` (universe-polymorphic in `S`). -/
@[expose] def TapeVal (S : Type u) {A : Type*} {H M T : ℕ} : TapeIdx S A H M T → Type u
  | .common _ _ _ _ => S
  | .coin _ _ _ _ => ULift.{u} Bool
  | .indiv _ _ _ _ _ => S

instance instFintypeTapeVal {S : Type u} {A : Type*} [Fintype S] {H M T : ℕ} :
    ∀ idx : TapeIdx S A H M T, Fintype (TapeVal S idx)
  | .common _ _ _ _ => inferInstanceAs (Fintype S)
  | .coin _ _ _ _ => inferInstanceAs (Fintype (ULift.{u} Bool))
  | .indiv _ _ _ _ _ => inferInstanceAs (Fintype S)

instance instDecidableEqTapeVal {S : Type u} {A : Type*} [DecidableEq S] {H M T : ℕ} :
    ∀ idx : TapeIdx S A H M T, DecidableEq (TapeVal S idx)
  | .common _ _ _ _ => inferInstanceAs (DecidableEq S)
  | .coin _ _ _ _ => inferInstanceAs (DecidableEq (ULift.{u} Bool))
  | .indiv _ _ _ _ _ => inferInstanceAs (DecidableEq S)

/-- Explicit equivalence exhibiting finiteness of `TapeIdx S A H M T`. -/
def tapeIdxEquiv (S A : Type*) (H M T : ℕ) :
    TapeIdx S A H M T ≃
      (Fin H × S × A × Fin (M * T)) ⊕
        ((Fin H × S × A × Fin (M * T)) ⊕ (Fin M × Fin H × S × A × Fin T)) where
  toFun
    | .common h s a j => Sum.inl (h, s, a, j)
    | .coin h s a j => Sum.inr (Sum.inl (h, s, a, j))
    | .indiv i h s a k => Sum.inr (Sum.inr (i, h, s, a, k))
  invFun
    | Sum.inl (h, s, a, j) => .common h s a j
    | Sum.inr (Sum.inl (h, s, a, j)) => .coin h s a j
    | Sum.inr (Sum.inr (i, h, s, a, k)) => .indiv i h s a k
  left_inv
    | .common _ _ _ _ => rfl
    | .coin _ _ _ _ => rfl
    | .indiv _ _ _ _ _ => rfl
  right_inv
    | Sum.inl (_, _, _, _) => rfl
    | Sum.inr (Sum.inl (_, _, _, _)) => rfl
    | Sum.inr (Sum.inr (_, _, _, _, _)) => rfl

instance instFintypeTapeIdx {S A : Type*} [Fintype S] [Fintype A] {H M T : ℕ} :
    Fintype (TapeIdx S A H M T) :=
  Fintype.ofEquiv _ (tapeIdxEquiv S A H M T).symm

/-- Pre-sampled random tape for running `Fed-UCBVI` over `T` episodes with `M` agents. -/
@[ext]
structure FedTape (S : Type u) (A : Type v) (H M T : ℕ) where
  /-- Lookup value at each tape cell. -/
  val : ∀ idx : TapeIdx S A H M T, TapeVal S idx

instance instFintypeFedTape {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {H M T : ℕ} : Fintype (FedTape S A H M T) :=
  Fintype.ofEquiv (∀ idx : TapeIdx S A H M T, TapeVal S idx)
    ⟨FedTape.mk, FedTape.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instDecidableEqFedTape {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] {H M T : ℕ} : DecidableEq (FedTape S A H M T) :=
  fun ω₁ ω₂ ↦ decidable_of_iff (ω₁.val = ω₂.val) ⟨FedTape.ext, congrArg FedTape.val⟩

instance instMeasurableSpaceFedTape {S A : Type*} {H M T : ℕ} :
    MeasurableSpace (FedTape S A H M T) := ⊤

instance instMeasurableSingletonClassFedTape {S A : Type*} {H M T : ℕ} :
    MeasurableSingletonClass (FedTape S A H M T) := ⟨fun _ ↦ trivial⟩

namespace FedTape

variable {S A : Type*} {H M T : ℕ}

/-- `j`-th pre-sampled common-kernel transition at `(h, s, a)`. -/
@[expose] def commonNext (ω : FedTape S A H M T) (h : Fin H) (s : S) (a : A)
    (j : Fin (M * T)) : S :=
  ω.val (.common h s a j)

/-- Evaluation of `commonNext` on a tape constructed via `FedTape.mk`. -/
@[simp]
theorem commonNext_mk (f : ∀ idx : TapeIdx S A H M T, TapeVal S idx)
    (h : Fin H) (s : S) (a : A) (j : Fin (M * T)) :
    (FedTape.mk f).commonNext h s a j = f (.common h s a j) := rfl

/-- `j`-th pre-sampled mixture-selector Bernoulli coin at `(h, s, a)`. -/
@[expose] def mixCoin (ω : FedTape S A H M T) (h : Fin H) (s : S) (a : A)
    (j : Fin (M * T)) : Bool :=
  (ω.val (.coin h s a j)).down

/-- `k`-th pre-sampled individual-kernel transition for agent `i` at `(h, s, a)`. -/
@[expose] def indivNext (ω : FedTape S A H M T) (i : Fin M) (h : Fin H) (s : S) (a : A)
    (k : Fin T) : S :=
  ω.val (.indiv i h s a k)

end FedTape

section TapeDistribution

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] {H M T : ℕ}

/-- Coordinate distribution at each cell of `FedTape`. -/
noncomputable def tapeCoordPMF (E : FederatedMDP S A H M) (T : ℕ) :
    ∀ idx : TapeIdx S A H M T, PMF (TapeVal S idx)
  | .common h s a _ => E.commonKernel h s a
  | .coin _ _ _ _ =>
      (bernoulliPMF E.epsP E.epsP_nonneg (le_of_lt E.epsP_lt_one)).map ULift.up
  | .indiv i h s a _ => E.indivKernel i h s a

/-- Joint product `PMF` over `FedTape S A H M T`. -/
noncomputable def tapePMF (E : FederatedMDP S A H M) (T : ℕ) : PMF (FedTape S A H M T) :=
  (piPMF (tapeCoordPMF E T)).map FedTape.mk

/-- Joint probability measure over `FedTape S A H M T`. -/
noncomputable def tapeMeasure (E : FederatedMDP S A H M) (T : ℕ) :
    Measure (FedTape S A H M T) :=
  (tapePMF E T).toMeasure

theorem tapeMeasure_eq_toMeasure (E : FederatedMDP S A H M) (T : ℕ) :
    tapeMeasure E T = (tapePMF E T).toMeasure := by rfl

instance instIsProbabilityMeasureTapeMeasure (E : FederatedMDP S A H M) (T : ℕ) :
    IsProbabilityMeasure (tapeMeasure E T) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem tapePMF_apply (E : FederatedMDP S A H M) (T : ℕ) (ω : FedTape S A H M T) :
    tapePMF E T ω = piPMF (tapeCoordPMF E T) ω.val := by
  dsimp [tapePMF]
  rw [PMF.map_apply, tsum_eq_single ω.val]
  · simp
  · intro v hv
    have hne : ω ≠ FedTape.mk v := fun h ↦ hv (congrArg FedTape.val h).symm
    simp [hne]

theorem tapeMeasure_eq_map (E : FederatedMDP S A H M) (T : ℕ) :
    let _ : MeasurableSpace (∀ idx : TapeIdx S A H M T, TapeVal S idx) := ⊤
    tapeMeasure E T = (piPMF (tapeCoordPMF E T)).toMeasure.map FedTape.mk := by
  intro _
  exact (PMF.toMeasure_map (p := piPMF (tapeCoordPMF E T)) (f := FedTape.mk)
    measurable_from_top).symm

/-- For fixed `(h, s, a)` and any observable `f : S → γ`, the pre-sampled common transitions
`j ↦ f (ω.commonNext h s a j)` are i.i.d. with law `(E.commonKernel h s a).map f`. -/
theorem commonNext_iIndepFun (E : FederatedMDP S A H M) (T : ℕ) {γ : Type*} [MeasurableSpace γ]
    (h : Fin H) (s : S) (a : A) (f : S → γ) :
    iIndepFun (fun (j : Fin (M * T)) (ω : FedTape S A H M T) ↦ f (ω.commonNext h s a j))
      (tapeMeasure E T) ∧
    ∀ j : Fin (M * T),
      (tapeMeasure E T).map (fun ω ↦ f (ω.commonNext h s a j)) =
        ((E.commonKernel h s a).map f).toMeasure := by
  let _ : MeasurableSpace (∀ idx : TapeIdx S A H M T, TapeVal S idx) := ⊤
  let e : Fin (M * T) ↪ TapeIdx S A H M T :=
    ⟨fun j ↦ .common h s a j, fun _ _ hEq ↦ by cases hEq; rfl⟩
  have hind := piPMF_iIndepFun_comp (tapeCoordPMF E T) e (fun _ ↦ f)
  have hlaw : ∀ j : Fin (M * T),
      (piPMF (tapeCoordPMF E T)).toMeasure.map (fun v ↦ f (v (e j))) =
        ((E.commonKernel h s a).map f).toMeasure :=
    fun j ↦ piPMF_map_eval (tapeCoordPMF E T) (e j) f
  rw [tapeMeasure_eq_map]
  constructor
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
    intro K sets hsets
    rw [Measure.map_apply measurable_from_top
      (show MeasurableSet (⋂ j ∈ K,
        (fun ω : FedTape S A H M T ↦ f (ω.commonNext h s a j)) ⁻¹' sets j) from trivial)]
    have hpre : FedTape.mk ⁻¹' (⋂ j ∈ K, (fun ω : FedTape S A H M T ↦ f (ω.commonNext h s a j)) ⁻¹'
        sets j) = ⋂ j ∈ K, (fun v ↦ f (v (e j))) ⁻¹' sets j := by
      ext v; simp only [Set.mem_preimage, Set.mem_iInter]; rfl
    rw [hpre, hind K hsets]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Measure.map_apply measurable_from_top
      (show MeasurableSet ((fun ω : FedTape S A H M T ↦ f (ω.commonNext h s a j)) ⁻¹' sets j)
        from trivial)]; rfl
  · intro j
    rw [Measure.map_map measurable_from_top measurable_from_top]
    exact hlaw j

/-- For fixed `(h, s, a)`, the pre-sampled mixture coins `j ↦ if ω.mixCoin h s a j then 1 else 0`
are i.i.d. `Bern(E.epsP)` random variables under `tapeMeasure`. -/
theorem mixCoin_iIndepFun (E : FederatedMDP S A H M) (T : ℕ) (h : Fin H) (s : S) (a : A) :
    iIndepFun (fun (j : Fin (M * T)) (ω : FedTape S A H M T) ↦
        if ω.mixCoin h s a j then (1 : ℝ) else 0) (tapeMeasure E T) ∧
    ∀ j : Fin (M * T),
      (tapeMeasure E T).map (fun ω ↦ if ω.mixCoin h s a j then (1 : ℝ) else 0) =
        ((bernoulliPMF E.epsP E.epsP_nonneg (le_of_lt E.epsP_lt_one)).map
            (fun b : Bool ↦ if b then (1 : ℝ) else 0)).toMeasure := by
  let _ : MeasurableSpace (∀ idx : TapeIdx S A H M T, TapeVal S idx) := ⊤
  let e : Fin (M * T) ↪ TapeIdx S A H M T :=
    ⟨fun j ↦ .coin h s a j, fun _ _ hEq ↦ by cases hEq; rfl⟩
  let φ : ULift.{u} Bool → ℝ := fun b ↦ if b.down then 1 else 0
  have hind := piPMF_iIndepFun_comp (tapeCoordPMF E T) e (fun _ ↦ φ)
  have hlaw : ∀ j : Fin (M * T),
      (piPMF (tapeCoordPMF E T)).toMeasure.map (fun v ↦ φ (v (e j))) =
        ((bernoulliPMF E.epsP E.epsP_nonneg (le_of_lt E.epsP_lt_one)).map
          (fun b : Bool ↦ if b then (1 : ℝ) else 0)).toMeasure := by
    intro j
    rw [piPMF_map_eval (tapeCoordPMF E T) (e j) φ]
    congr 1
    exact PMF.map_comp ULift.up (bernoulliPMF E.epsP E.epsP_nonneg (le_of_lt E.epsP_lt_one)) φ
  rw [tapeMeasure_eq_map]
  constructor
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
    intro K sets hsets
    rw [Measure.map_apply measurable_from_top
      (show MeasurableSet (⋂ j ∈ K, (fun ω : FedTape S A H M T ↦
        if ω.mixCoin h s a j then (1 : ℝ) else 0) ⁻¹' sets j) from trivial)]
    have hpre : FedTape.mk ⁻¹' (⋂ j ∈ K, (fun ω : FedTape S A H M T ↦
          if ω.mixCoin h s a j then (1 : ℝ) else 0) ⁻¹' sets j) =
        ⋂ j ∈ K, (fun v ↦ φ (v (e j))) ⁻¹' sets j := by
      ext v; simp only [Set.mem_preimage, Set.mem_iInter]; rfl
    rw [hpre, hind K hsets]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Measure.map_apply measurable_from_top
      (show MeasurableSet ((fun ω : FedTape S A H M T ↦
        if ω.mixCoin h s a j then (1 : ℝ) else 0) ⁻¹' sets j) from trivial)]; rfl
  · intro j
    rw [Measure.map_map measurable_from_top measurable_from_top]
    exact hlaw j

/-- Exact one-step mixture-draw fiber expectation: if the history fiber `{g ω = b}` does not depend
on the three fresh cells `(.coin h s a j, .common h s a j, .indiv i h s a k)`, then integrating
`φ (if ω.mixCoin h s a j then ω.indivNext i h s a k else ω.commonNext h s a j)` over that fiber
equals `(fiber probability) * pmfExpect (E.agentKernel i h s a) φ`. -/
theorem tapePMF_fiber_sum_mixDraw {β : Type*} [DecidableEq β] [DecidableEq S] [DecidableEq A]
    (E : FederatedMDP S A H M) (T : ℕ) (g : FedTape S A H M T → β) (b : β)
    (i : Fin M) (h : Fin H) (s : S) (a : A) (j : Fin (M * T)) (k : Fin T)
    (φ : S → ℝ)
    (hg_indep : ∀ ω ω' : FedTape S A H M T,
      (∀ idx, idx ≠ .coin h s a j → idx ≠ .common h s a j → idx ≠ .indiv i h s a k →
        ω.val idx = ω'.val idx) → (g ω = b ↔ g ω' = b)) :
    ∑ ω : FedTape S A H M T,
        (if g ω = b then
          (tapePMF E T ω).toReal *
            φ (if ω.mixCoin h s a j then ω.indivNext i h s a k else ω.commonNext h s a j)
        else 0) =
      (∑ ω : FedTape S A H M T, if g ω = b then (tapePMF E T ω).toReal else 0) *
        pmfExpect (E.agentKernel i h s a) φ := by
  classical
  let U : Finset (TapeIdx S A H M T) :=
    {.coin h s a j, .common h s a j, .indiv i h s a k}
  have h12 : (TapeIdx.coin h s a j : TapeIdx S A H M T) ≠ .common h s a j := by simp
  have h13 : (TapeIdx.coin h s a j : TapeIdx S A H M T) ≠ .indiv i h s a k := by simp
  have h23 : (TapeIdx.common h s a j : TapeIdx S A H M T) ≠ .indiv i h s a k := by simp
  have hm1 : (TapeIdx.coin h s a j : TapeIdx S A H M T) ∈ U := by simp [U]
  have hm2 : (TapeIdx.common h s a j : TapeIdx S A H M T) ∈ U := by simp [U]
  have hm3 : (TapeIdx.indiv i h s a k : TapeIdx S A H M T) ∈ U := by simp [U]
  let g' : (∀ idx, TapeVal S idx) → β := fun v ↦ g ⟨v⟩
  let f' : (∀ idx, TapeVal S idx) → ℝ := fun v ↦
    φ (if (v (.coin h s a j)).down then v (.indiv i h s a k) else v (.common h s a j))
  let ψ : (∀ u : U, TapeVal S u.1) → ℝ := fun v ↦
    φ (if (v ⟨.coin h s a j, hm1⟩).down then v ⟨.indiv i h s a k, hm3⟩
      else v ⟨.common h s a j, hm2⟩)
  let hequiv : (FedTape S A H M T) ≃ (∀ idx, TapeVal S idx) :=
    ⟨FedTape.val, FedTape.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsumL : ∑ ω : FedTape S A H M T,
      (if g ω = b then (tapePMF E T ω).toReal *
        φ (if ω.mixCoin h s a j then ω.indivNext i h s a k else ω.commonNext h s a j) else 0) =
      ∑ v : ∀ idx, TapeVal S idx,
        if g' v = b then (piPMF (tapeCoordPMF E T) v).toReal * f' v else 0 := by
    rw [← hequiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [hequiv, tapePMF_apply, g', f', FedTape.mixCoin, FedTape.commonNext, FedTape.indivNext]
    rfl
  have hsumR : ∑ ω : FedTape S A H M T, (if g ω = b then (tapePMF E T ω).toReal else 0) =
      ∑ v : ∀ idx, TapeVal S idx, if g' v = b then (piPMF (tapeCoordPMF E T) v).toReal else 0 := by
    rw [← hequiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [hequiv, tapePMF_apply, g']
  rw [hsumL, hsumR]
  rw [piPMF_fiber_sum_of_fresh (tapeCoordPMF E T) g' b U f' ψ
    (fun v v' hv ↦ hg_indep ⟨v⟩ ⟨v'⟩ fun idx h1 h2 h3 ↦ hv idx (by simp [U, h1, h2, h3]))
    (fun _ _ ↦ rfl)]
  congr 1
  let e3 : (∀ u : U, TapeVal S u.1) ≃ Bool × S × S :=
    { toFun := fun v ↦
        ((v ⟨.coin h s a j, hm1⟩).down, v ⟨.common h s a j, hm2⟩, v ⟨.indiv i h s a k, hm3⟩)
      invFun := fun t u ↦
        if h1 : u.1 = .coin h s a j then h1 ▸ ULift.up t.1
        else if h2 : u.1 = .common h s a j then h2 ▸ t.2.1
        else
          have h3 : u.1 = .indiv i h s a k := by
            have := u.2; simp only [U, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h' | h' | h'
            · exact absurd h' h1
            · exact absurd h' h2
            · exact h'
          h3 ▸ t.2.2
      left_inv := fun v ↦ by
        funext ⟨idx, hidx⟩
        have hu := hidx
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · simp; rfl
        · simp [h12.symm]
        · simp [h13.symm, h23.symm]
      right_inv := fun ⟨b₀, s₁, s₂⟩ ↦ by
        ext <;> simp [h12.symm, h13.symm, h23.symm] }
  rw [← e3.symm.sum_comp]
  have hprod3 : ∀ t : Bool × S × S,
      (∏ u : U, (tapeCoordPMF E T u.1 (e3.symm t u)).toReal) =
        (if t.1 then E.epsP else 1 - E.epsP) *
          (E.commonKernel h s a t.2.1).toReal * (E.indivKernel i h s a t.2.2).toReal := by
    intro ⟨b₀, s₁, s₂⟩
    have huniv : (Finset.univ : Finset U) =
        {⟨.coin h s a j, hm1⟩, ⟨.common h s a j, hm2⟩, ⟨.indiv i h s a k, hm3⟩} := by
      ext ⟨idx, hidx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      simpa [U] using hidx
    rw [huniv, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
      Finset.prod_singleton]
    have h1 :
        (tapeCoordPMF E T (.coin h s a j) (e3.symm (b₀, s₁, s₂) ⟨.coin h s a j, hm1⟩)).toReal =
          if b₀ then E.epsP else 1 - E.epsP := by
      have hev : e3.symm (b₀, s₁, s₂) ⟨.coin h s a j, hm1⟩ = ULift.up b₀ := by simp [e3]; rfl
      rw [hev]
      change ((PMF.map ULift.up (bernoulliPMF E.epsP E.epsP_nonneg
        (le_of_lt E.epsP_lt_one))) (ULift.up b₀)).toReal = _
      rw [PMF.map_apply, tsum_eq_single b₀]
      · simp [bernoulliPMF_toReal]
      · intro b' hb'; simp [hb'.symm]
    have h2 : (tapeCoordPMF E T (.common h s a j)
        (e3.symm (b₀, s₁, s₂) ⟨.common h s a j, hm2⟩)).toReal =
        (E.commonKernel h s a s₁).toReal := by
      have hev : e3.symm (b₀, s₁, s₂) ⟨.common h s a j, hm2⟩ = s₁ := by simp [e3, h12.symm]; rfl
      rw [hev]; rfl
    have h3 : (tapeCoordPMF E T (.indiv i h s a k)
        (e3.symm (b₀, s₁, s₂) ⟨.indiv i h s a k, hm3⟩)).toReal =
        (E.indivKernel i h s a s₂).toReal := by
      have hev : e3.symm (b₀, s₁, s₂) ⟨.indiv i h s a k, hm3⟩ = s₂ := by
        simp [e3, h13.symm, h23.symm]; rfl
      rw [hev]; rfl
    rw [h1, h2, h3, mul_assoc]
  have hψ3 : ∀ t : Bool × S × S, ψ (e3.symm t) = φ (if t.1 then t.2.2 else t.2.1) := by
    intro ⟨b₀, s₁, s₂⟩
    simp [ψ, e3, h12.symm, h13.symm, h23.symm]
  simp_rw [hprod3, hψ3, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hT : ∑ s₁ : S, ∑ s₂ : S,
      E.epsP * (E.commonKernel h s a s₁).toReal * (E.indivKernel i h s a s₂).toReal * φ s₂ =
      E.epsP * pmfExpect (E.indivKernel i h s a) φ := by
    have hrew : ∀ s₁ s₂,
        E.epsP * (E.commonKernel h s a s₁).toReal * (E.indivKernel i h s a s₂).toReal * φ s₂ =
          E.epsP * (E.commonKernel h s a s₁).toReal * ((E.indivKernel i h s a s₂).toReal * φ s₂) :=
      fun _ _ ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      pmf_sum_toReal_eq_one, mul_one]; rfl
  have hF : ∑ s₁ : S, ∑ s₂ : S,
      (1 - E.epsP) * (E.commonKernel h s a s₁).toReal * (E.indivKernel i h s a s₂).toReal * φ s₁ =
      (1 - E.epsP) * pmfExpect (E.commonKernel h s a) φ := by
    have hrew : ∀ s₁ s₂,
        (1 - E.epsP) * (E.commonKernel h s a s₁).toReal * (E.indivKernel i h s a s₂).toReal * φ s₁ =
          ((1 - E.epsP) * (E.commonKernel h s a s₁).toReal * φ s₁) *
            (E.indivKernel i h s a s₂).toReal := fun _ _ ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum, pmf_sum_toReal_eq_one, mul_one, mul_assoc, ← Finset.mul_sum]
    rfl
  rw [hT, hF]
  simp only [pmfExpect_eq_sum, E.agentKernel_toReal, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

end TapeDistribution

end Papers.arxiv_2410_22908
