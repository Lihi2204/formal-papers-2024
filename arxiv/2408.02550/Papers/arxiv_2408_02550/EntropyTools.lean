module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.Defs

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Tools: Uniformity, Base-2 CMI Calculus, and the Double Markov Property

Foundational base-2 Shannon entropy, conditional entropy, conditional mutual information, uniform
support characterization, implicit support-cardinality bounds, and the Csiszár–Körner double Markov
property used throughout the conditional independence implication reduction in Michał Makowski's
*On the Complexity of the Conditional Independence Implication Problem With Bounded Cardinalities*
(`arXiv:2408.02550v1`).

## Main declarations

- **Uniform distributions & support cardinality**: `IsUniformOnSupport`, `isUniformOnSupport_def`,
  `isUniformOnSupport_iff_const_on_support`, `isUniformOnSupport_const_value`,
  `isUniformOnSupport_comp_equiv`, `supportCardRV`, `supportCardRV_def`, `supportCardRV_pos`,
  `supportCardRV_comp_equiv`.
- **Base-2 CMI & conditional entropy**: `condMutualInfoBits_nonneg`, `condMutualInfoBits_comm`,
  `condMutualInfoBits_eq_zero_iff`, `mutualInfoBits_eq_zero_iff`, `condEntropyBits_nonneg`,
  `condEntropyBits_eq_condMutualInfoBits_self`, `condEntropyBits_eq_zero_iff`,
  `condEntropyBits_eq_zero_iff_exists_fun`, `supportCardRV_le_of_condEntropyBits_eq_zero`,
  `condEntropyBits_comp_self`, `condEntropyBits_prod_left`, `condMutualInfoBits_chain_rule`,
  `condMutualInfoBits_mono_right`, `condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left`,
  `condMutualInfoBits_congr_func_left`, `condMutualInfoBits_congr_func_cond`.
- **Uniform entropy & Bernoulli bounds**: `entropyBits_uniform_iff`, `entropyBits_eq_zero_iff`,
  `entropyBits_eq_one_of_uniform_two`, `entropyBits_le_logb_card`.
- **Double Markov property**: `double_markov_property`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.1 (`Preliminaries`): uniform
  distributions on finite support, algebraic characterization of $I(X; Y \mid Z) = 0$, functional
  dependence $H(X \mid Y) = 0 \iff I(X; X \mid Y) = 0$, implicit cardinality bound
  $\mathrm{card}(X) \le \mathrm{card}(Y)$, chain rules, and monotonicity.
- `ci-conexptime.tex`, Section 6: the
  double Markov property (Csiszár–Körner Exercise 16.25).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Section 1: Uniformity on Support and Support Cardinality -/

/-- A finite discrete random variable `X : Ω → α` under `p : PMF Ω` is uniformly distributed on
its support if there exists a constant `c : ℝ≥0∞` such that `(p.map X) x = c` whenever
`(p.map X) x ≠ 0`. -/
def IsUniformOnSupport {Ω α : Type*} (p : PMF Ω) (X : Ω → α) : Prop :=
  ∃ c : ℝ≥0∞, ∀ x : α, p.map X x ≠ 0 → p.map X x = c

/-- Definitional unfolding of `IsUniformOnSupport`. -/
lemma isUniformOnSupport_def {Ω α : Type*} (p : PMF Ω) (X : Ω → α) :
    IsUniformOnSupport p X =
      ∃ c : ℝ≥0∞, ∀ x : α, p.map X x ≠ 0 → p.map X x = c := by
  unfold IsUniformOnSupport; rfl

/-- `IsUniformOnSupport p X` holds iff `p.map X` takes a constant value on `(p.map X).support`. -/
lemma isUniformOnSupport_iff_const_on_support {Ω α : Type*} (p : PMF Ω) (X : Ω → α) :
    IsUniformOnSupport p X ↔ ∃ c : ℝ≥0∞, ∀ x ∈ (p.map X).support, p.map X x = c := by
  unfold IsUniformOnSupport
  simp only [PMF.mem_support_iff]

/-- Support cardinality $|\mathrm{supp}(X_\# p)|$ of a finite discrete random variable
`X : Ω → α` under `p : PMF Ω`. -/
@[expose] noncomputable def supportCardRV {Ω α : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → α) : ℕ :=
  @Finset.card α (@Finset.image Ω α (Classical.decEq α) X
    (@Finset.filter Ω (fun ω ↦ p ω ≠ 0) (fun ω ↦ Classical.propDecidable (p ω ≠ 0))
      Finset.univ))

/-- Definitional unfolding of `supportCardRV`. -/
lemma supportCardRV_def {Ω α : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → α) :
    supportCardRV p X =
      @Finset.card α (@Finset.image Ω α (Classical.decEq α) X
        (@Finset.filter Ω (fun ω ↦ p ω ≠ 0) (fun ω ↦ Classical.propDecidable (p ω ≠ 0))
          Finset.univ)) :=
  rfl

private noncomputable def supportFinsetPMF {α : Type*} [Fintype α] (r : PMF α) : Finset α :=
  @Finset.filter α (fun x ↦ r x ≠ 0) (fun x ↦ Classical.propDecidable (r x ≠ 0)) Finset.univ

private lemma mem_supportFinsetPMF_iff {α : Type*} [Fintype α] (r : PMF α) (x : α) :
    x ∈ supportFinsetPMF r ↔ r x ≠ 0 := by
  simp [supportFinsetPMF]

private lemma supportFinsetPMF_map_eq_image {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    supportFinsetPMF (p.map X) =
      @Finset.image Ω α (Classical.decEq α) X
        (@Finset.filter Ω (fun ω ↦ p ω ≠ 0) (fun ω ↦ Classical.propDecidable (p ω ≠ 0))
          Finset.univ) := by
  ext x
  rw [mem_supportFinsetPMF_iff, ← (p.map X).mem_support_iff x, PMF.mem_support_map_iff,
    @Finset.mem_image Ω α (Classical.decEq α)]
  simp [PMF.mem_support_iff]

private lemma supportCardRV_eq_card_supportFinsetPMF {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    supportCardRV p X = (supportFinsetPMF (p.map X)).card := by
  unfold supportCardRV
  rw [supportFinsetPMF_map_eq_image]

/-- The support cardinality of any discrete random variable under a `PMF` is strictly positive. -/
theorem supportCardRV_pos {Ω α : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → α) :
    0 < supportCardRV p X := by
  unfold supportCardRV
  obtain ⟨ω, hω⟩ := p.support_nonempty
  refine Finset.card_pos.2 ⟨X ω, (@Finset.mem_image Ω α (Classical.decEq α) _ _ _).2 ?_⟩
  exact ⟨ω, (@Finset.mem_filter Ω (fun ω ↦ p ω ≠ 0)
    (fun ω ↦ Classical.propDecidable (p ω ≠ 0)) Finset.univ ω).2
      ⟨Finset.mem_univ ω, (p.mem_support_iff ω).1 hω⟩, rfl⟩

/-- Post-composing with an equivalence `e : α ≃ β` preserves `supportCardRV`. -/
@[simp] theorem supportCardRV_comp_equiv {Ω α β : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → α) (e : α ≃ β) :
    supportCardRV p (e ∘ X) = supportCardRV p X := by
  classical
  unfold supportCardRV
  rw [← Finset.image_image]
  exact Finset.card_image_of_injective _ e.injective

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (r : PMF α) :
    ∑ y : α, (r y).toReal = 1 := by
  have h1 : (∑ y : α, r y) = 1 := by
    have htsum : (∑' y : α, r y) = 1 := r.tsum_coe
    rwa [tsum_eq_sum fun y hy ↦ absurd (Finset.mem_univ y) hy] at htsum
  rw [← ENNReal.toReal_sum fun y _ ↦ r.apply_ne_top y, h1, ENNReal.toReal_one]

/-- Under `IsUniformOnSupport p X`, every outcome `x` with positive probability has real mass
`1 / supportCardRV p X`. -/
theorem isUniformOnSupport_const_value {Ω α : Type*} [Fintype Ω]
    {p : PMF Ω} {X : Ω → α} (hunif : IsUniformOnSupport p X) {x : α}
    (hx : p.map X x ≠ 0) :
    (p.map X x).toReal = 1 / (supportCardRV p X : ℝ) := by
  obtain ⟨c, hc⟩ := hunif
  have hxc : p.map X x = c := hc x hx
  let suppΩ := @Finset.filter Ω (fun ω ↦ p ω ≠ 0)
    (fun ω ↦ Classical.propDecidable (p ω ≠ 0)) Finset.univ
  let S : Finset α := @Finset.image Ω α (Classical.decEq α) X suppΩ
  have hScard : S.card = supportCardRV p X := rfl
  have hmemS : ∀ y : α, y ∈ S ↔ p.map X y ≠ 0 := fun y ↦ by
    rw [← (p.map X).mem_support_iff y, PMF.mem_support_map_iff,
      @Finset.mem_image Ω α (Classical.decEq α)]
    simp [suppΩ, PMF.mem_support_iff]
  have hsum : ∑ y ∈ S, (p.map X y).toReal = 1 := by
    let _ : DecidableEq α := Classical.decEq α
    have hp : ∑ ω : Ω, (p ω).toReal = 1 := pmf_sum_toReal_eq_one p
    have hpsupp : ∑ ω ∈ suppΩ, (p ω).toReal = 1 := by
      rw [← hp]
      refine Finset.sum_subset (Finset.subset_univ suppΩ) fun ω _ hω ↦ ?_
      have h0 : p ω = 0 := by
        by_contra hne
        exact hω ((@Finset.mem_filter Ω (fun ω ↦ p ω ≠ 0)
          (fun ω ↦ Classical.propDecidable (p ω ≠ 0)) Finset.univ ω).2
            ⟨Finset.mem_univ ω, hne⟩)
      simp [h0]
    rw [← hpsupp, ← Finset.sum_fiberwise_of_maps_to (g := X) (t := S)
      (fun ω hω ↦ Finset.mem_image_of_mem X hω)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [PMF.map_apply, tsum_eq_sum fun ω hω ↦ absurd (Finset.mem_univ ω) hω,
      ENNReal.toReal_sum
        (fun ω _ ↦ by split_ifs; { exact p.apply_ne_top _; }; { exact ENNReal.zero_ne_top; }),
      Finset.sum_filter]
    symm
    have hcongr : (∑ ω : Ω, if X ω = y then (p ω).toReal else 0) =
        ∑ ω : Ω, (if y = X ω then p ω else 0).toReal :=
      Finset.sum_congr rfl fun ω _ ↦ by by_cases hxy : y = X ω <;> simp [hxy, eq_comm]
    rw [← hcongr]
    refine Finset.sum_subset (f := fun ω : Ω ↦ if X ω = y then (p ω).toReal else 0)
      (Finset.subset_univ suppΩ) fun ω _ hω ↦ ?_
    have h0 : p ω = 0 := by
      by_contra hne
      exact hω ((@Finset.mem_filter Ω (fun ω ↦ p ω ≠ 0)
        (fun ω ↦ Classical.propDecidable (p ω ≠ 0)) Finset.univ ω).2
          ⟨Finset.mem_univ ω, hne⟩)
    split_ifs <;> simp [h0]
  have hsumc : ∑ y ∈ S, (p.map X y).toReal = (S.card : ℝ) * c.toReal := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun y hyS ↦ ?_
    rw [hc y ((hmemS y).1 hyS)]
  have hpos : (0 : ℝ) < (supportCardRV p X : ℝ) := Nat.cast_pos.2 (supportCardRV_pos p X)
  rw [hScard] at hsumc
  rw [hxc]
  field_simp at hsumc ⊢
  linarith

private lemma pmf_map_equiv_apply {α β : Type*} (q : PMF α) (e : α ≃ β) (y : β) :
    q.map e y = q (e.symm y) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp
  · intro x hx
    have : y ≠ e x := fun h ↦ hx (e.symm_apply_eq.2 h).symm
    simp [this]

/-- Uniformity on support is preserved under post-composition with an equivalence `e : α ≃ β`. -/
theorem isUniformOnSupport_comp_equiv {Ω α β : Type*}
    {p : PMF Ω} {X : Ω → α} (e : α ≃ β) :
    IsUniformOnSupport p (e ∘ X) ↔ IsUniformOnSupport p X := by
  have hmap : ∀ y : β, p.map (e ∘ X) y = p.map X (e.symm y) := fun y ↦ by
    rw [← PMF.map_comp, pmf_map_equiv_apply]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x hx ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun y hy ↦ ?_⟩⟩
  · have hy : p.map (e ∘ X) (e x) ≠ 0 := by simpa [hmap] using hx
    simpa [hmap] using hc (e x) hy
  · rw [hmap] at hy ⊢
    exact hc (e.symm y) hy

/-! ### Section 2: Base-2 Conditional Mutual Information and Conditional Entropy -/

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma pmf_map_apply_fintype {Ω α : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → α) (a : α) :
    p.map f a = ∑ ω : Ω, @ite _ (a = f ω) (Classical.propDecidable _) (p ω) 0 := by
  rw [PMF.map_apply]
  exact tsum_eq_sum fun ω hω ↦ absurd (Finset.mem_univ ω) hω

@[instance_reducible] private def discMS (α : Type*) : MeasurableSpace α := ⊤

private lemma discMSC (α : Type*) : @MeasurableSingletonClass α (discMS α) :=
  @MeasurableSingletonClass.mk α (discMS α) fun _ ↦ trivial

private lemma discMeas {Ω α : Type*} (f : Ω → α) :
    @Measurable Ω α (discMS Ω) (discMS α) f :=
  fun _ _ ↦ trivial

private noncomputable def rvEntropyNat {Ω α : Type*} [Fintype α] (p : PMF Ω) (X : Ω → α) : ℝ :=
  let _ := discMS Ω
  let _ := discMS α
  shannonEntropyRVReal X p.toMeasure

private noncomputable def rvCondEntropyNat {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  let _ := discMS Ω
  let _ := discMS α
  let _ := discMS β
  have _ := discMSC α
  have _ := discMSC β
  condEntropyRVReal X Y p.toMeasure

private noncomputable def rvCondMutualInfoNat {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  let _ := discMS Ω
  let _ := discMS α
  let _ := discMS β
  let _ := discMS γ
  have _ := discMSC α
  have _ := discMSC β
  have _ := discMSC γ
  condMutualInfoRVReal X Y Z p.toMeasure

private lemma entropyBits_eq_rvEntropyNat_div {Ω α : Type*} [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    entropyBits p X = rvEntropyNat p X / Real.log 2 := by
  let _ := discMS Ω
  let _ := discMS α
  have _ := discMSC α
  unfold rvEntropyNat
  rw [entropyBits_def, shannonEntropyRVReal_def, PMF.toMeasure_map X p (discMeas X),
    shannonEntropyReal_toMeasure]

private lemma condEntropyBits_eq_rvCondEntropyNat_div {Ω α β : Type*} [Fintype α]
    [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyBits p X Y = rvCondEntropyNat p X Y / Real.log 2 := by
  let _ := discMS Ω
  let _ := discMS α
  let _ := discMS β
  have _ := discMSC α
  have _ := discMSC β
  have hprod : entropyBits p (fun ω ↦ (X ω, Y ω)) =
      shannonEntropyRVReal (fun ω ↦ (X ω, Y ω)) p.toMeasure / Real.log 2 := by
    rw [entropyBits_def, shannonEntropyRVReal_def,
      PMF.toMeasure_map (fun ω ↦ (X ω, Y ω)) p (fun _ _ ↦ trivial), shannonEntropyReal_toMeasure]
  rw [condEntropyBits_def, hprod, entropyBits_eq_rvEntropyNat_div p Y]
  unfold rvCondEntropyNat rvEntropyNat
  dsimp only
  rw [shannonEntropyRVReal_prod_eq_right (discMeas X).aemeasurable (discMeas Y).aemeasurable]
  ring

private lemma condMutualInfoBits_eq_rvCondMutualInfoNat_div {Ω α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoBits p X Y Z = rvCondMutualInfoNat p X Y Z / Real.log 2 := by
  let _ := discMS Ω
  let _ := discMS α
  let _ := discMS β
  let _ := discMS γ
  have _ := discMSC α
  have _ := discMSC β
  have _ := discMSC γ
  have hpair : condEntropyBits p (fun ω ↦ (X ω, Y ω)) Z =
      condEntropyRVReal (fun ω ↦ (X ω, Y ω)) Z p.toMeasure / Real.log 2 := by
    have h1 : entropyBits p (fun ω ↦ ((X ω, Y ω), Z ω)) =
        shannonEntropyRVReal (fun ω ↦ ((X ω, Y ω), Z ω)) p.toMeasure / Real.log 2 := by
      rw [entropyBits_def, shannonEntropyRVReal_def,
        PMF.toMeasure_map (fun ω ↦ ((X ω, Y ω), Z ω)) p (fun _ _ ↦ trivial),
        shannonEntropyReal_toMeasure]
    rw [condEntropyBits_def, h1, entropyBits_eq_rvEntropyNat_div p Z]
    unfold rvEntropyNat
    dsimp only
    rw [shannonEntropyRVReal_prod_eq_right
      ((discMeas X).aemeasurable.prodMk (discMeas Y).aemeasurable) (discMeas Z).aemeasurable]
    ring
  rw [condMutualInfoBits_def, condEntropyBits_eq_rvCondEntropyNat_div p X Z,
    condEntropyBits_eq_rvCondEntropyNat_div p Y Z, hpair]
  unfold rvCondMutualInfoNat rvCondEntropyNat
  dsimp only
  rw [condMutualInfoRVReal_def]
  ring

private lemma rvCondMutualInfoNat_nonneg {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ rvCondMutualInfoNat p X Y Z := by
  let _ := discMS Ω; let _ := discMS α; let _ := discMS β; let _ := discMS γ
  have _ := discMSC α; have _ := discMSC β; have _ := discMSC γ
  exact condMutualInfoRVReal_nonneg (discMeas X).aemeasurable
    (discMeas Y).aemeasurable (discMeas Z).aemeasurable

private lemma rvCondMutualInfoNat_comm {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    rvCondMutualInfoNat p X Y Z = rvCondMutualInfoNat p Y X Z := by
  let _ := discMS Ω; let _ := discMS α; let _ := discMS β; let _ := discMS γ
  have _ := discMSC α; have _ := discMSC β; have _ := discMSC γ
  exact condMutualInfoRVReal_comm (discMeas X).aemeasurable
    (discMeas Y).aemeasurable (discMeas Z).aemeasurable

private lemma rvCondMutualInfoNat_eq_zero_iff {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    rvCondMutualInfoNat p X Y Z = 0 ↔ ∀ (x : α) (y : β) (z : γ),
      (@PMF.toMeasure Ω (discMS Ω) p).real (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) *
        (@PMF.toMeasure Ω (discMS Ω) p).real (Z ⁻¹' {z}) =
      (@PMF.toMeasure Ω (discMS Ω) p).real (X ⁻¹' {x} ∩ Z ⁻¹' {z}) *
        (@PMF.toMeasure Ω (discMS Ω) p).real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := by
  let _ := discMS Ω; let _ := discMS α; let _ := discMS β; let _ := discMS γ
  have _ := discMSC α; have _ := discMSC β; have _ := discMSC γ
  exact condMutualInfoRVReal_eq_zero_iff (discMeas X).aemeasurable
    (discMeas Y).aemeasurable (discMeas Z).aemeasurable

/-- Conditional mutual information $I(X; Y \mid Z)$ in bits is nonnegative. -/
theorem condMutualInfoBits_nonneg {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ condMutualInfoBits p X Y Z := by
  rw [condMutualInfoBits_eq_rvCondMutualInfoNat_div]
  exact div_nonneg (rvCondMutualInfoNat_nonneg p X Y Z) log_two_pos.le

/-- Conditional mutual information $I(X; Y \mid Z)$ is symmetric in `X` and `Y`. -/
theorem condMutualInfoBits_comm {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoBits p X Y Z = condMutualInfoBits p Y X Z := by
  rw [condMutualInfoBits_eq_rvCondMutualInfoNat_div, condMutualInfoBits_eq_rvCondMutualInfoNat_div,
    rvCondMutualInfoNat_comm]

private lemma pmf_toMeasure_real_preimage_eq {Ω α : Type*} (p : PMF Ω) (f : Ω → α) (a : α) :
    (@PMF.toMeasure Ω (discMS Ω) p).real (f ⁻¹' {a}) = ((p.map f) a).toReal := by
  let _ := discMS Ω
  let _ := discMS α
  have _ := discMSC α
  rw [Measure.real, ← Measure.map_apply (discMeas f) (measurableSet_singleton a),
    PMF.toMeasure_map f p (discMeas f),
    (p.map f).toMeasure_apply_singleton a (measurableSet_singleton a)]

/-- Conditional mutual information $I(X; Y \mid Z) = 0$ holds iff for all `(x, y, z)`,
$\mathbf{P}(X=x, Y=y, Z=z)\mathbf{P}(Z=z) = \mathbf{P}(X=x, Z=z)\mathbf{P}(Y=y, Z=z)$. -/
theorem condMutualInfoBits_eq_zero_iff {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoBits p X Y Z = 0 ↔ ∀ (x : α) (y : β) (z : γ),
      (p.map fun ω ↦ (X ω, Y ω, Z ω)) (x, y, z) * (p.map Z) z =
        (p.map fun ω ↦ (X ω, Z ω)) (x, z) * (p.map fun ω ↦ (Y ω, Z ω)) (y, z) := by
  rw [condMutualInfoBits_eq_rvCondMutualInfoNat_div, div_eq_zero_iff,
    or_iff_left log_two_pos.ne', rvCondMutualInfoNat_eq_zero_iff]
  refine forall₃_congr fun x y z ↦ ?_
  have h1 : (X ⁻¹' {x} ∩ (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) =
      (fun ω ↦ (X ω, Y ω, Z ω)) ⁻¹' {(x, y, z)} := by
    ext ω; simp
  have h2 : (X ⁻¹' {x} ∩ Z ⁻¹' {z}) = (fun ω ↦ (X ω, Z ω)) ⁻¹' {(x, z)} := by
    ext ω; simp
  have h3 : (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) = (fun ω ↦ (Y ω, Z ω)) ⁻¹' {(y, z)} := by
    ext ω; simp
  rw [h1, h2, h3, pmf_toMeasure_real_preimage_eq, pmf_toMeasure_real_preimage_eq,
    pmf_toMeasure_real_preimage_eq, pmf_toMeasure_real_preimage_eq,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ((p.map _).apply_ne_top _) ((p.map Z).apply_ne_top _))
    (ENNReal.mul_ne_top ((p.map _).apply_ne_top _) ((p.map _).apply_ne_top _))

/-- Mutual information $I(X; Y) = 0$ holds iff `X` and `Y` are independent:
$\mathbf{P}(X=x, Y=y) = \mathbf{P}(X=x)\mathbf{P}(Y=y)$ for all `x, y`. -/
theorem mutualInfoBits_eq_zero_iff {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfoBits p X Y = 0 ↔ ∀ (x : α) (y : β),
      (p.map fun ω ↦ (X ω, Y ω)) (x, y) = (p.map X) x * (p.map Y) y := by
  rw [mutualInfoBits_def, condMutualInfoBits_eq_zero_iff]
  have hunit : (p.map fun _ : Ω ↦ ()) () = 1 := by
    rw [PMF.map_const, PMF.pure_apply, ite_eq_left rfl]
  have hxyz : ∀ (x : α) (y : β),
      (p.map fun ω ↦ (X ω, Y ω, ())) (x, y, ()) = (p.map fun ω ↦ (X ω, Y ω)) (x, y) :=
    fun x y ↦ by
      rw [show (fun ω ↦ (X ω, Y ω, ())) = (fun z : α × β ↦ (z.1, z.2, ())) ∘
          fun ω ↦ (X ω, Y ω) from rfl, ← PMF.map_comp, PMF.map_apply, tsum_eq_single (x, y)]
      · simp
      · rintro ⟨x', y'⟩ hne
        have : (x, y, ()) ≠ (x', y', ()) := fun h ↦ hne (by
          simp only [Prod.mk.injEq, and_true] at h
          exact Prod.ext h.1.symm h.2.symm)
        simp [this]
  have hxz : ∀ x : α, (p.map fun ω ↦ (X ω, ())) (x, ()) = (p.map X) x := fun x ↦ by
    rw [show (fun ω ↦ (X ω, ())) = (fun a : α ↦ (a, ())) ∘ X from rfl,
      ← PMF.map_comp, PMF.map_apply, tsum_eq_single x]
    · simp
    · intro x' hx'
      have : (x, ()) ≠ (x', ()) := fun h ↦ hx' (by
        simp only [Prod.mk.injEq, and_true] at h
        exact h.symm)
      simp [this]
  have hyz : ∀ y : β, (p.map fun ω ↦ (Y ω, ())) (y, ()) = (p.map Y) y := fun y ↦ by
    rw [show (fun ω ↦ (Y ω, ())) = (fun b : β ↦ (b, ())) ∘ Y from rfl,
      ← PMF.map_comp, PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'
      have : (y, ()) ≠ (y', ()) := fun h ↦ hy' (by
        simp only [Prod.mk.injEq, and_true] at h
        exact h.symm)
      simp [this]
  refine ⟨fun h x y ↦ ?_, fun h x y () ↦ ?_⟩
  · have h0 := h x y ()
    rwa [hxyz, hunit, mul_one, hxz, hyz] at h0
  · rw [hxyz, hunit, mul_one, hxz, hyz]
    exact h x y

private lemma rvCondEntropyNat_nonneg {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ rvCondEntropyNat p X Y := by
  let _ := discMS Ω; let _ := discMS α; let _ := discMS β
  have _ := discMSC α; have _ := discMSC β
  exact condEntropyRVReal_nonneg X Y _

private lemma rvCondEntropyNat_eq_zero_iff {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    rvCondEntropyNat p X Y = 0 ↔
      ∀ y : β, p.map Y y ≠ 0 → ∃ x : α, p.map (fun ω ↦ (X ω, Y ω)) (x, y) = p.map Y y := by
  let _ := discMS Ω; let _ := discMS α; let _ := discMS β
  have _ := discMSC α; have _ := discMSC β
  rw [rvCondEntropyNat, condEntropyRVReal_eq_zero_iff (discMeas X).aemeasurable
    (discMeas Y).aemeasurable]
  simp only [PMF.toMeasure_map Y p (discMeas Y),
    PMF.toMeasure_map (fun ω ↦ (X ω, Y ω)) p (fun _ _ ↦ trivial),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Conditional entropy $H(X \mid Y)$ in bits is nonnegative. -/
theorem condEntropyBits_nonneg {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ condEntropyBits p X Y := by
  rw [condEntropyBits_eq_rvCondEntropyNat_div]
  exact div_nonneg (rvCondEntropyNat_nonneg p X Y) log_two_pos.le

private lemma entropyBits_comp_injective {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    entropyBits p (f ∘ X) = entropyBits p X := by
  rw [entropyBits_def, entropyBits_def, ← PMF.map_comp,
    pmfShannonEntropyReal_map_of_injective _ hf]

private lemma entropyBits_comp_equiv {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (e : α ≃ β) :
    entropyBits p (e ∘ X) = entropyBits p X :=
  entropyBits_comp_injective p X e.injective

/-- Conditional entropy $H(X \mid Y)$ equals the self-conditional mutual information
$I(X; X \mid Y)$. -/
theorem condEntropyBits_eq_condMutualInfoBits_self {Ω α β : Type*} [Fintype α]
    [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyBits p X Y = condMutualInfoBits p X X Y := by
  have hdiag : entropyBits p (fun ω ↦ ((X ω, X ω), Y ω)) =
      entropyBits p (fun ω ↦ (X ω, Y ω)) := by
    have hinj : Function.Injective (fun z : α × β ↦ ((z.1, z.1), z.2)) := fun a b h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 h.2
    exact entropyBits_comp_injective p (fun ω ↦ (X ω, Y ω)) hinj
  rw [condMutualInfoBits_def, condEntropyBits_def p (fun ω ↦ (X ω, X ω)) Y, hdiag,
    ← condEntropyBits_def]
  ring

private lemma pmf_map_snd_sum {Ω α β : Type*} [Fintype α]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (y : β) :
    ∑ x : α, p.map (fun ω ↦ (X ω, Y ω)) (x, y) = p.map Y y := by
  classical
  have hcomp : p.map Y = (p.map fun ω ↦ (X ω, Y ω)).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_eq_sum (s := Finset.univ.image fun x : α ↦ (x, y))]
  · rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  · rintro ⟨x, y'⟩ hz
    have hy : y ≠ y' := fun h ↦ hz (Finset.mem_image.2 ⟨x, Finset.mem_univ x, Prod.ext rfl h⟩)
    simp [hy]

/-- Conditional entropy $H(X \mid Y) = 0$ holds iff for every `y` in the support of `Y`, there is a
unique `x` with $\mathbf{P}(X=x, Y=y) \ne 0$. -/
theorem condEntropyBits_eq_zero_iff {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyBits p X Y = 0 ↔
      ∀ y : β, p.map Y y ≠ 0 → ∃! x : α, p.map (fun ω ↦ (X ω, Y ω)) (x, y) ≠ 0 := by
  classical
  rw [condEntropyBits_eq_rvCondEntropyNat_div, div_eq_zero_iff,
    or_iff_left log_two_pos.ne', rvCondEntropyNat_eq_zero_iff]
  refine forall₂_congr fun y hy ↦ ⟨fun ⟨x₀, hx₀⟩ ↦ ⟨x₀, by dsimp only; rw [hx₀]; exact hy,
    fun x' hx' ↦ ?_⟩, fun ⟨x₀, _, huniq⟩ ↦ ⟨x₀, ?_⟩⟩
  · by_contra hne
    have hle : p.map (fun ω ↦ (X ω, Y ω)) (x₀, y) + p.map (fun ω ↦ (X ω, Y ω)) (x', y) ≤
        ∑ x : α, p.map (fun ω ↦ (X ω, Y ω)) (x, y) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
      exact add_le_add_right
        (Finset.single_le_sum (f := fun x : α ↦ p.map (fun ω ↦ (X ω, Y ω)) (x, y))
          (fun _ _ ↦ zero_le) (Finset.mem_erase.2 ⟨hne, Finset.mem_univ x'⟩)) _
    rw [pmf_map_snd_sum, hx₀] at hle
    have hreal : (p.map Y y).toReal + (p.map (fun ω ↦ (X ω, Y ω)) (x', y)).toReal ≤
        (p.map Y y).toReal := by
      rw [← ENNReal.toReal_add ((p.map Y).apply_ne_top y) ((p.map _).apply_ne_top _)]
      exact ENNReal.toReal_mono ((p.map Y).apply_ne_top y) hle
    have hzero_real : (p.map (fun ω ↦ (X ω, Y ω)) (x', y)).toReal = 0 :=
      le_antisymm (by linarith) ENNReal.toReal_nonneg
    have hpos := ENNReal.toReal_pos hx' ((p.map _).apply_ne_top _)
    linarith
  · rw [← pmf_map_snd_sum p X Y y, Finset.sum_eq_single x₀]
    · intro x' _ hne
      by_contra hx'
      exact hne (huniq x' hx')
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Conditional entropy $H(X \mid Y) = 0$ holds iff `X` is a deterministic function of `Y` on
`p.support`: there exists `g : β → α` such that `X ω = g (Y ω)` for all `ω ∈ p.support`. -/
theorem condEntropyBits_eq_zero_iff_exists_fun {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyBits p X Y = 0 ↔ ∃ g : β → α, ∀ ω ∈ p.support, X ω = g (Y ω) := by
  classical
  rw [condEntropyBits_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ y hy ↦ ?_⟩
  · obtain ⟨ω₀, _⟩ := p.support_nonempty
    let g : β → α := fun y ↦
      if hy : p.map Y y ≠ 0 then Classical.choose (h y hy) else X ω₀
    refine ⟨g, fun ω hω ↦ ?_⟩
    have hy : p.map Y (Y ω) ≠ 0 :=
      ((p.map Y).mem_support_iff (Y ω)).1 ((PMF.mem_support_map_iff Y p (Y ω)).2 ⟨ω, hω, rfl⟩)
    have hxy : p.map (fun ω' ↦ (X ω', Y ω')) (X ω, Y ω) ≠ 0 :=
      ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω, hω, rfl⟩)
    have huniq := (Classical.choose_spec (h (Y ω) hy)).2
    have hgy : g (Y ω) = Classical.choose (h (Y ω) hy) := by
      dsimp [g]
      rw [dite_eq_left hy]
    rw [hgy]
    exact huniq (X ω) hxy
  · obtain ⟨ω₀, hω₀, hy₀⟩ := (PMF.mem_support_map_iff Y p y).1 (((p.map Y).mem_support_iff y).2 hy)
    refine ⟨g y, ?_, fun x hx ↦ ?_⟩
    · dsimp only
      have hpair : (g y, y) = (X ω₀, Y ω₀) := Prod.ext (hy₀ ▸ (hg ω₀ hω₀).symm) hy₀.symm
      rw [hpair]
      exact ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω₀, hω₀, rfl⟩)
    · obtain ⟨ω, hω, hωxy⟩ :=
        (PMF.mem_support_map_iff (fun ω' ↦ (X ω', Y ω')) p (x, y)).1
          (((p.map _).mem_support_iff _).2 hx)
      have hxω : X ω = x := (Prod.mk.inj hωxy).1
      have hyω : Y ω = y := (Prod.mk.inj hωxy).2
      rw [← hxω, hg ω hω, hyω]

/-- Functional dependence $H(X \mid Y) = 0$ implies the implicit support-cardinality bound
$\mathrm{card}(X) \le \mathrm{card}(Y)$. -/
theorem supportCardRV_le_of_condEntropyBits_eq_zero {Ω α β : Type*} [Fintype Ω] [Fintype α]
    [Fintype β] {p : PMF Ω} {X : Ω → α} {Y : Ω → β} (h : condEntropyBits p X Y = 0) :
    supportCardRV p X ≤ supportCardRV p Y := by
  obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X Y).1 h
  rw [supportCardRV_eq_card_supportFinsetPMF, supportCardRV_eq_card_supportFinsetPMF]
  have hsub : supportFinsetPMF (p.map X) ⊆
      @Finset.image β α (Classical.decEq α) g (supportFinsetPMF (p.map Y)) := by
    intro x hx
    rw [mem_supportFinsetPMF_iff, ← (p.map X).mem_support_iff x, PMF.mem_support_map_iff] at hx
    obtain ⟨ω, hω, rfl⟩ := hx
    rw [@Finset.mem_image β α (Classical.decEq α)]
    refine ⟨Y ω, ?_, (hg ω hω).symm⟩
    rw [mem_supportFinsetPMF_iff, ← (p.map Y).mem_support_iff (Y ω), PMF.mem_support_map_iff]
    exact ⟨ω, hω, rfl⟩
  exact (Finset.card_le_card hsub).trans
    (@Finset.card_image_le β α (supportFinsetPMF (p.map Y)) g (Classical.decEq α))

/-- Any deterministic function `g ∘ Y` of `Y` has zero conditional entropy given `Y`. -/
@[simp] theorem condEntropyBits_comp_self {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (g : β → α) (Y : Ω → β) :
    condEntropyBits p (g ∘ Y) Y = 0 :=
  (condEntropyBits_eq_zero_iff_exists_fun p (g ∘ Y) Y).2 ⟨g, fun _ _ ↦ rfl⟩

/-- Chain rule for conditional entropy: $H(X, Y \mid Z) = H(X \mid Z) + H(Y \mid X, Z)$. -/
theorem condEntropyBits_prod_left {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropyBits p (fun ω ↦ (X ω, Y ω)) Z =
      condEntropyBits p X Z + condEntropyBits p Y (fun ω ↦ (X ω, Z ω)) := by
  let e : (α × β) × γ ≃ β × (α × γ) :=
    { toFun := fun z ↦ (z.1.2, (z.1.1, z.2))
      invFun := fun z ↦ ((z.2.1, z.1), z.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hassoc : entropyBits p (fun ω ↦ ((X ω, Y ω), Z ω)) =
      entropyBits p (fun ω ↦ (Y ω, (X ω, Z ω))) :=
    (entropyBits_comp_equiv p (fun ω ↦ ((X ω, Y ω), Z ω)) e).symm
  rw [condEntropyBits_def, condEntropyBits_def, condEntropyBits_def, hassoc]
  ring

private lemma condEntropyBits_prod_swap_left {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropyBits p (fun ω ↦ (X ω, Y ω)) Z =
      condEntropyBits p (fun ω ↦ (Y ω, X ω)) Z := by
  have heq : entropyBits p (fun ω ↦ ((X ω, Y ω), Z ω)) =
      entropyBits p (fun ω ↦ ((Y ω, X ω), Z ω)) :=
    (entropyBits_comp_equiv p (fun ω ↦ ((X ω, Y ω), Z ω))
      ((Equiv.prodComm α β).prodCongr (Equiv.refl γ))).symm
  rw [condEntropyBits_def, condEntropyBits_def, heq]

private lemma condEntropyBits_prod_swap_right {Ω α β γ δ : Type*} [Fintype α]
    [Fintype β] [Fintype γ] [Fintype δ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ)
    (Z : Ω → δ) :
    condEntropyBits p X (fun ω ↦ (Y ω, (W ω, Z ω))) =
      condEntropyBits p X (fun ω ↦ (W ω, (Y ω, Z ω))) := by
  let e : β × (γ × δ) ≃ γ × (β × δ) :=
    { toFun := fun z ↦ (z.2.1, (z.1, z.2.2))
      invFun := fun z ↦ (z.2.1, (z.1, z.2.2))
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have h1 : entropyBits p (fun ω ↦ (X ω, (Y ω, (W ω, Z ω)))) =
      entropyBits p (fun ω ↦ (X ω, (W ω, (Y ω, Z ω)))) :=
    (entropyBits_comp_equiv p (fun ω ↦ (X ω, (Y ω, (W ω, Z ω))))
      ((Equiv.refl α).prodCongr e)).symm
  have h2 : entropyBits p (fun ω ↦ (Y ω, (W ω, Z ω))) =
      entropyBits p (fun ω ↦ (W ω, (Y ω, Z ω))) :=
    (entropyBits_comp_equiv p (fun ω ↦ (Y ω, (W ω, Z ω))) e).symm
  rw [condEntropyBits_def, condEntropyBits_def, h1, h2]

/-- Chain rule for conditional mutual information:
$I(X, Y; W \mid Z) = I(Y; W \mid Z) + I(X; W \mid Y, Z)$. -/
theorem condMutualInfoBits_chain_rule {Ω α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) (Z : Ω → δ) :
    condMutualInfoBits p (fun ω ↦ (X ω, Y ω)) W Z =
      condMutualInfoBits p Y W Z + condMutualInfoBits p X W (fun ω ↦ (Y ω, Z ω)) := by
  have hyw : condEntropyBits p Y (fun ω ↦ (W ω, Z ω)) =
      condEntropyBits p Y Z + condEntropyBits p W (fun ω ↦ (Y ω, Z ω)) -
        condEntropyBits p W Z := by
    have h1 := condEntropyBits_prod_left p Y W Z
    have h2 := (condEntropyBits_prod_swap_left p Y W Z).trans (condEntropyBits_prod_left p W Y Z)
    linarith
  rw [condMutualInfoBits_def, condMutualInfoBits_def, condMutualInfoBits_def,
    condEntropyBits_prod_swap_left p X Y Z,
    condEntropyBits_prod_left p Y X Z,
    condEntropyBits_prod_swap_left p (fun ω ↦ (X ω, Y ω)) W Z,
    condEntropyBits_prod_left p W (fun ω ↦ (X ω, Y ω)) Z,
    condEntropyBits_prod_swap_left p X Y (fun ω ↦ (W ω, Z ω)),
    condEntropyBits_prod_left p Y X (fun ω ↦ (W ω, Z ω)),
    condEntropyBits_prod_swap_right p X Y W Z,
    condEntropyBits_prod_left p Y W Z,
    condEntropyBits_prod_swap_left p X W (fun ω ↦ (Y ω, Z ω)),
    condEntropyBits_prod_left p W X (fun ω ↦ (Y ω, Z ω)),
    hyw]
  ring

/-- Monotonicity of conditional mutual information in the second argument:
$I(X; Y \mid Z) \le I(X; Y, W \mid Z)$. -/
theorem condMutualInfoBits_mono_right {Ω α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) (Z : Ω → δ) :
    condMutualInfoBits p X Y Z ≤ condMutualInfoBits p X (fun ω ↦ (Y ω, W ω)) Z := by
  rw [condMutualInfoBits_comm p X (fun ω ↦ (Y ω, W ω)) Z,
    condMutualInfoBits_comm p X Y Z]
  have hswap : condMutualInfoBits p (fun ω ↦ (Y ω, W ω)) X Z =
      condMutualInfoBits p (fun ω ↦ (W ω, Y ω)) X Z := by
    rw [condMutualInfoBits_def, condMutualInfoBits_def,
      condEntropyBits_prod_swap_left p Y W Z,
      condEntropyBits_prod_swap_left p (fun ω ↦ (Y ω, W ω)) X Z,
      condEntropyBits_prod_left p X (fun ω ↦ (Y ω, W ω)) Z,
      condEntropyBits_prod_swap_left p (fun ω ↦ (W ω, Y ω)) X Z,
      condEntropyBits_prod_left p X (fun ω ↦ (W ω, Y ω)) Z,
      condEntropyBits_prod_swap_left p Y W (fun ω ↦ (X ω, Z ω))]
  rw [hswap, condMutualInfoBits_chain_rule]
  linarith [condMutualInfoBits_nonneg p W X (fun ω ↦ (Y ω, Z ω))]

/-- If $H(X \mid Z) = 0$, then $I(X; Y \mid Z) = 0$ for every random variable `Y`. -/
theorem condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left {Ω α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] {p : PMF Ω} {X : Ω → α} {Z : Ω → γ}
    (h : condEntropyBits p X Z = 0) (Y : Ω → β) :
    condMutualInfoBits p X Y Z = 0 := by
  have h1 : condMutualInfoBits p X Y Z =
      condEntropyBits p X Z - condEntropyBits p X (fun ω ↦ (Y ω, Z ω)) := by
    rw [condMutualInfoBits_def, condEntropyBits_prod_swap_left p X Y Z,
      condEntropyBits_prod_left p Y X Z]
    ring
  linarith [condMutualInfoBits_nonneg p X Y Z, condEntropyBits_nonneg p X (fun ω ↦ (Y ω, Z ω))]

private lemma condEntropyBits_eq_zero_pair_right {Ω α β γ : Type*} [Fintype α]
    [Fintype β] [Fintype γ] {p : PMF Ω} {X' : Ω → α} {X : Ω → β}
    (h : condEntropyBits p X' X = 0) (W : Ω → γ) :
    condEntropyBits p X' (fun ω ↦ (X ω, W ω)) = 0 := by
  have hmi : condMutualInfoBits p X' W X =
      condEntropyBits p X' X - condEntropyBits p X' (fun ω ↦ (W ω, X ω)) := by
    rw [condMutualInfoBits_def, condEntropyBits_prod_swap_left p X' W X,
      condEntropyBits_prod_left p W X' X]
    ring
  have hswap : condEntropyBits p X' (fun ω ↦ (X ω, W ω)) =
      condEntropyBits p X' (fun ω ↦ (W ω, X ω)) := by
    let e := Equiv.prodComm β γ
    have hcomp1 : (⇑((Equiv.refl α).prodCongr e) ∘ fun ω ↦ (X' ω, (X ω, W ω))) =
        fun ω ↦ (X' ω, (W ω, X ω)) := funext fun _ ↦ rfl
    have hcomp2 : (⇑e ∘ fun ω ↦ (X ω, W ω)) = fun ω ↦ (W ω, X ω) := funext fun _ ↦ rfl
    have he1 := (entropyBits_comp_equiv p (fun ω ↦ (X' ω, (X ω, W ω)))
      ((Equiv.refl α).prodCongr e)).symm
    have he2 := (entropyBits_comp_equiv p (fun ω ↦ (X ω, W ω)) e).symm
    rw [hcomp1] at he1
    rw [hcomp2] at he2
    rw [condEntropyBits_def, condEntropyBits_def, he1, he2]
  linarith [condMutualInfoBits_nonneg p X' W X, condEntropyBits_nonneg p X' (fun ω ↦ (W ω, X ω))]

private lemma entropyBits_prod_congr_func {Ω α α' δ : Type*} [Fintype α]
    [Fintype α'] [Fintype δ] {p : PMF Ω} {X : Ω → α} {X' : Ω → α'}
    (h1 : condEntropyBits p X' X = 0) (h2 : condEntropyBits p X X' = 0) (W : Ω → δ) :
    entropyBits p (fun ω ↦ (X' ω, W ω)) = entropyBits p (fun ω ↦ (X ω, W ω)) := by
  have he1 : entropyBits p (fun ω ↦ (X' ω, (X ω, W ω))) =
      entropyBits p (fun ω ↦ (X ω, W ω)) := by
    have hz := condEntropyBits_eq_zero_pair_right h1 W
    rw [condEntropyBits_def] at hz
    linarith
  have he2 : entropyBits p (fun ω ↦ (X ω, (X' ω, W ω))) =
      entropyBits p (fun ω ↦ (X' ω, W ω)) := by
    have hz := condEntropyBits_eq_zero_pair_right h2 W
    rw [condEntropyBits_def] at hz
    linarith
  let e : α' × (α × δ) ≃ α × (α' × δ) :=
    { toFun := fun z ↦ (z.2.1, (z.1, z.2.2))
      invFun := fun z ↦ (z.2.1, (z.1, z.2.2))
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hswap : entropyBits p (fun ω ↦ (X' ω, (X ω, W ω))) =
      entropyBits p (fun ω ↦ (X ω, (X' ω, W ω))) :=
    (entropyBits_comp_equiv p (fun ω ↦ (X' ω, (X ω, W ω))) e).symm
  linarith

/-- Functionally equivalent variables (`H(X' | X) = 0` and `H(X | X') = 0`) are interchangeable in
the first argument of conditional mutual information. -/
theorem condMutualInfoBits_congr_func_left {Ω α α' β γ : Type*} [Fintype α]
    [Fintype α'] [Fintype β] [Fintype γ] {p : PMF Ω} {X : Ω → α} {X' : Ω → α'}
    (h1 : condEntropyBits p X' X = 0) (h2 : condEntropyBits p X X' = 0)
    (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoBits p X' Y Z = condMutualInfoBits p X Y Z := by
  have hz : condEntropyBits p X' Z = condEntropyBits p X Z := by
    rw [condEntropyBits_def, condEntropyBits_def, entropyBits_prod_congr_func h1 h2 Z]
  have hyz : condEntropyBits p (fun ω ↦ (X' ω, Y ω)) Z =
      condEntropyBits p (fun ω ↦ (X ω, Y ω)) Z := by
    let e1 : (α' × β) × γ ≃ α' × (β × γ) := Equiv.prodAssoc α' β γ
    let e2 : (α × β) × γ ≃ α × (β × γ) := Equiv.prodAssoc α β γ
    have hp1 : entropyBits p (fun ω ↦ ((X' ω, Y ω), Z ω)) =
        entropyBits p (fun ω ↦ (X' ω, (Y ω, Z ω))) :=
      (entropyBits_comp_equiv p (fun ω ↦ ((X' ω, Y ω), Z ω)) e1).symm
    have hp2 : entropyBits p (fun ω ↦ ((X ω, Y ω), Z ω)) =
        entropyBits p (fun ω ↦ (X ω, (Y ω, Z ω))) :=
      (entropyBits_comp_equiv p (fun ω ↦ ((X ω, Y ω), Z ω)) e2).symm
    rw [condEntropyBits_def, condEntropyBits_def, hp1, hp2,
      entropyBits_prod_congr_func h1 h2 (fun ω ↦ (Y ω, Z ω))]
  rw [condMutualInfoBits_def, condMutualInfoBits_def, hz, hyz]

/-- Functionally equivalent variables (`H(X' | X) = 0` and `H(X | X') = 0`) are interchangeable in
the conditioning argument of conditional mutual information. -/
theorem condMutualInfoBits_congr_func_cond {Ω α β γ γ' : Type*} [Fintype α]
    [Fintype β] [Fintype γ] [Fintype γ'] {p : PMF Ω} {X : Ω → γ} {X' : Ω → γ'}
    (h1 : condEntropyBits p X' X = 0) (h2 : condEntropyBits p X X' = 0)
    (U : Ω → α) (V : Ω → β) :
    condMutualInfoBits p U V X' = condMutualInfoBits p U V X := by
  have hbase : entropyBits p X' = entropyBits p X := by
    have h0 := entropyBits_prod_congr_func h1 h2 (fun _ : Ω ↦ ())
    let e1 : γ' × Unit ≃ γ' := Equiv.prodPUnit γ'
    let e2 : γ × Unit ≃ γ := Equiv.prodPUnit γ
    have hc1 : (⇑e1 ∘ fun ω ↦ (X' ω, ())) = X' := rfl
    have hc2 : (⇑e2 ∘ fun ω ↦ (X ω, ())) = X := rfl
    have he1 := (entropyBits_comp_equiv p (fun ω ↦ (X' ω, ())) e1).symm
    have he2 := (entropyBits_comp_equiv p (fun ω ↦ (X ω, ())) e2).symm
    rw [hc1] at he1
    rw [hc2] at he2
    rw [he1, he2] at h0
    exact h0
  have hcondU : condEntropyBits p U X' = condEntropyBits p U X := by
    have hw1 : entropyBits p (fun ω ↦ (U ω, X' ω)) = entropyBits p (fun ω ↦ (X' ω, U ω)) :=
      (entropyBits_comp_equiv p (fun ω ↦ (U ω, X' ω)) (Equiv.prodComm α γ')).symm
    have hw2 : entropyBits p (fun ω ↦ (U ω, X ω)) = entropyBits p (fun ω ↦ (X ω, U ω)) :=
      (entropyBits_comp_equiv p (fun ω ↦ (U ω, X ω)) (Equiv.prodComm α γ)).symm
    rw [condEntropyBits_def, condEntropyBits_def, hw1, hw2,
      entropyBits_prod_congr_func h1 h2 U, hbase]
  have hcondV : condEntropyBits p V X' = condEntropyBits p V X := by
    have hw1 : entropyBits p (fun ω ↦ (V ω, X' ω)) = entropyBits p (fun ω ↦ (X' ω, V ω)) :=
      (entropyBits_comp_equiv p (fun ω ↦ (V ω, X' ω)) (Equiv.prodComm β γ')).symm
    have hw2 : entropyBits p (fun ω ↦ (V ω, X ω)) = entropyBits p (fun ω ↦ (X ω, V ω)) :=
      (entropyBits_comp_equiv p (fun ω ↦ (V ω, X ω)) (Equiv.prodComm β γ)).symm
    rw [condEntropyBits_def, condEntropyBits_def, hw1, hw2,
      entropyBits_prod_congr_func h1 h2 V, hbase]
  have hcondUV : condEntropyBits p (fun ω ↦ (U ω, V ω)) X' =
      condEntropyBits p (fun ω ↦ (U ω, V ω)) X := by
    have hw1 : entropyBits p (fun ω ↦ ((U ω, V ω), X' ω)) =
        entropyBits p (fun ω ↦ (X' ω, (U ω, V ω))) :=
      (entropyBits_comp_equiv p (fun ω ↦ ((U ω, V ω), X' ω)) (Equiv.prodComm (α × β) γ')).symm
    have hw2 : entropyBits p (fun ω ↦ ((U ω, V ω), X ω)) =
        entropyBits p (fun ω ↦ (X ω, (U ω, V ω))) :=
      (entropyBits_comp_equiv p (fun ω ↦ ((U ω, V ω), X ω)) (Equiv.prodComm (α × β) γ)).symm
    rw [condEntropyBits_def, condEntropyBits_def, hw1, hw2,
      entropyBits_prod_congr_func h1 h2 (fun ω ↦ (U ω, V ω)), hbase]
  rw [condMutualInfoBits_def, condMutualInfoBits_def, hcondU, hcondV, hcondUV]

/-! ### Section 3: Uniform Entropy Characterization and Bernoulli 1-Bit Lemma -/

private noncomputable def restrictSupportPMF {α : Type*} [Fintype α] (r : PMF α) :
    PMF (supportFinsetPMF r) :=
  PMF.ofFintype (fun z ↦ r z.1) (by
    rw [← r.tsum_coe, tsum_fintype, Finset.sum_coe_sort]
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
      by_contra fun hne ↦ hx ((mem_supportFinsetPMF_iff r x).2 hne))

private lemma pmfShannonEntropyReal_restrictSupportPMF {α : Type*} [Fintype α] (r : PMF α) :
    pmfShannonEntropyReal (restrictSupportPMF r) = pmfShannonEntropyReal r := by
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
  have hcoe : (∑ z : supportFinsetPMF r, Real.negMulLog (restrictSupportPMF r z).toReal) =
      ∑ x ∈ supportFinsetPMF r, Real.negMulLog (r x).toReal :=
    Finset.sum_coe_sort _ fun x ↦ Real.negMulLog (r x).toReal
  rw [hcoe]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  have hx0 : r x = 0 := by
    by_contra hne
    exact hx ((mem_supportFinsetPMF_iff r x).2 hne)
  simp [hx0]

/-- Base-2 Shannon entropy is always bounded above by $\log_2 \mathrm{card}(X)$. -/
theorem entropyBits_le_logb_card {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    entropyBits p X ≤ Real.logb 2 (supportCardRV p X) := by
  let q := restrictSupportPMF (p.map X)
  have hcard : Fintype.card (supportFinsetPMF (p.map X)) = supportCardRV p X := by
    rw [Fintype.card_coe]
    exact (supportCardRV_eq_card_supportFinsetPMF p X).symm
  rw [entropyBits_def, ← pmfShannonEntropyReal_restrictSupportPMF (p.map X), Real.logb]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  calc pmfShannonEntropyReal q
      ≤ Real.log (Fintype.card (supportFinsetPMF (p.map X))) := pmfShannonEntropyReal_le_log_card q
    _ = Real.log (supportCardRV p X) := by rw [hcard]

/-- A discrete random variable `X` is uniformly distributed on its support iff
$H(X) = \log_2 \mathrm{card}(X)$. -/
theorem entropyBits_uniform_iff {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    IsUniformOnSupport p X ↔ entropyBits p X = Real.logb 2 (supportCardRV p X) := by
  let S := supportFinsetPMF (p.map X)
  let q := restrictSupportPMF (p.map X)
  have hcard : Fintype.card S = supportCardRV p X := by
    rw [Fintype.card_coe]
    exact (supportCardRV_eq_card_supportFinsetPMF p X).symm
  have hne : Nonempty S := by
    rw [← Fintype.card_pos_iff, hcard]
    exact supportCardRV_pos p X
  rw [entropyBits_def, ← pmfShannonEntropyReal_restrictSupportPMF (p.map X), Real.logb,
    div_eq_div_iff log_two_pos.ne' log_two_pos.ne', mul_left_inj' log_two_pos.ne',
    ← hcard, pmfShannonEntropyReal_eq_log_card_iff q]
  refine ⟨fun hunif ↦ PMF.ext fun z ↦ ?_, fun hq ↦ ?_⟩
  · have hz : p.map X z.1 ≠ 0 := (mem_supportFinsetPMF_iff (p.map X) z.1).1 z.2
    have hval := isUniformOnSupport_const_value hunif hz
    rw [PMF.uniformFintype_apply, hcard]
    refine (ENNReal.toReal_eq_toReal_iff' ((p.map X).apply_ne_top z.1)
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (supportCardRV_pos p X).ne'))).1 ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div]
    exact hval
  · refine ⟨(Fintype.card S : ℝ≥0∞)⁻¹, fun x hx ↦ ?_⟩
    have hxS : x ∈ S := (mem_supportFinsetPMF_iff (p.map X) x).2 hx
    have hqx := congrArg (fun r : PMF S ↦ r ⟨x, hxS⟩) hq
    change p.map X x = (Fintype.card S : ℝ≥0∞)⁻¹ at hqx
    exact hqx

/-- Base-2 Shannon entropy vanishes iff the support of `X` has size `1`. -/
theorem entropyBits_eq_zero_iff {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    entropyBits p X = 0 ↔ supportCardRV p X = 1 := by
  let S := supportFinsetPMF (p.map X)
  let q := restrictSupportPMF (p.map X)
  have hcard : Fintype.card S = supportCardRV p X := by
    rw [Fintype.card_coe]
    exact (supportCardRV_eq_card_supportFinsetPMF p X).symm
  rw [entropyBits_def, ← pmfShannonEntropyReal_restrictSupportPMF (p.map X), div_eq_zero_iff,
    or_iff_left log_two_pos.ne', pmfShannonEntropyReal_eq_zero_iff q, ← hcard]
  refine ⟨fun ⟨z₀, hz₀⟩ ↦ ?_, fun hc1 ↦ ?_⟩
  · have hsub : Subsingleton S := ⟨fun z₁ z₂ ↦ by
      have hz₁ : q z₁ ≠ 0 := (mem_supportFinsetPMF_iff (p.map X) z₁.1).1 z₁.2
      have hz₂ : q z₂ ≠ 0 := (mem_supportFinsetPMF_iff (p.map X) z₂.1).1 z₂.2
      rw [hz₀, PMF.pure_apply] at hz₁ hz₂
      have e1 : z₁ = z₀ := by by_contra h; exact hz₁ (ite_eq_right h)
      have e2 : z₂ = z₀ := by by_contra h; exact hz₂ (ite_eq_right h)
      exact e1.trans e2.symm⟩
    have hle : Fintype.card S ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 hsub
    have hpos : 0 < Fintype.card S := by rw [hcard]; exact supportCardRV_pos p X
    omega
  · obtain ⟨z₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card S)
    have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    refine ⟨z₀, PMF.ext fun z ↦ ?_⟩
    rw [Subsingleton.elim z z₀, PMF.pure_apply, ite_eq_left rfl]
    have hsum : ∑ x : S, q x = 1 := by
      have htsum : (∑' x : S, q x) = 1 := q.tsum_coe
      rwa [tsum_eq_sum fun x hx ↦ absurd (Finset.mem_univ x) hx] at htsum
    rw [Finset.sum_eq_single z₀ (fun x _ hx ↦ absurd (hsub.elim x z₀) hx)
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)] at hsum
    exact hsum

/-- A random variable uniformly distributed on a support of size `2` has entropy `1` bit. -/
theorem entropyBits_eq_one_of_uniform_two {Ω α : Type*} [Fintype Ω] [Fintype α]
    {p : PMF Ω} {X : Ω → α} (hunif : IsUniformOnSupport p X) (hcard : supportCardRV p X = 2) :
    entropyBits p X = 1 := by
  rw [(entropyBits_uniform_iff p X).1 hunif, hcard, Nat.cast_ofNat, Real.logb,
    div_self log_two_pos.ne']

/-! ### Section 4: The Double Markov Property (Csiszár–Körner Exercise 16.25) -/

section DoubleMarkov

private def SameZStep {Ω β γ : Type*}
    (p : PMF Ω) (Y : Ω → β) (Z : Ω → γ) (y₁ y₂ : β) : Prop :=
  ∃ z : γ, p.map (fun ω ↦ (Y ω, Z ω)) (y₁, z) ≠ 0 ∧ p.map (fun ω ↦ (Y ω, Z ω)) (y₂, z) ≠ 0

private lemma sameZStep_symm {Ω β γ : Type*}
    {p : PMF Ω} {Y : Ω → β} {Z : Ω → γ} {y₁ y₂ : β}
    (h : SameZStep p Y Z y₁ y₂) : SameZStep p Y Z y₂ y₁ :=
  let ⟨z, h1, h2⟩ := h; ⟨z, h2, h1⟩

private def SameComponentY {Ω β γ : Type*}
    (p : PMF Ω) (Y : Ω → β) (Z : Ω → γ) : β → β → Prop :=
  Relation.ReflTransGen (SameZStep p Y Z)

private lemma sameComponentY_symm {Ω β γ : Type*}
    {p : PMF Ω} {Y : Ω → β} {Z : Ω → γ} {y₁ y₂ : β}
    (h : SameComponentY p Y Z y₁ y₂) : SameComponentY p Y Z y₂ y₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    exact (Relation.ReflTransGen.single (sameZStep_symm hstep)).trans ih

private noncomputable def compIndexY {Ω β γ : Type*} [Fintype β]
    (p : PMF Ω) (Y : Ω → β) (Z : Ω → γ) (y : β) : Fin (Fintype.card β) := by
  classical
  let S : Finset β := Finset.univ.filter fun y' ↦ SameComponentY p Y Z y' y
  have hne : S.Nonempty :=
    ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, Relation.ReflTransGen.refl⟩⟩
  exact (S.image (Fintype.equivFin β)).min' (hne.image _)

private lemma compIndexY_eq_iff {Ω β γ : Type*} [Fintype β]
    (p : PMF Ω) (Y : Ω → β) (Z : Ω → γ) (y₁ y₂ : β) :
    compIndexY p Y Z y₁ = compIndexY p Y Z y₂ ↔ SameComponentY p Y Z y₁ y₂ := by
  classical
  refine ⟨fun heq ↦ ?_, fun hrel ↦ ?_⟩
  · let S₁ := Finset.univ.filter fun y' ↦ SameComponentY p Y Z y' y₁
    let S₂ := Finset.univ.filter fun y' ↦ SameComponentY p Y Z y' y₂
    have hmem₁ : compIndexY p Y Z y₁ ∈ S₁.image (Fintype.equivFin β) := Finset.min'_mem _ _
    have hmem₂ : compIndexY p Y Z y₂ ∈ S₂.image (Fintype.equivFin β) := Finset.min'_mem _ _
    rw [← heq] at hmem₂
    obtain ⟨w₁, hw₁, hv₁⟩ := Finset.mem_image.1 hmem₁
    obtain ⟨w₂, hw₂, hv₂⟩ := Finset.mem_image.1 hmem₂
    have hw : w₁ = w₂ := (Fintype.equivFin β).injective (hv₁.trans hv₂.symm)
    subst hw
    exact (sameComponentY_symm (Finset.mem_filter.1 hw₁).2).trans (Finset.mem_filter.1 hw₂).2
  · have hs : (Finset.univ.filter fun y' ↦ SameComponentY p Y Z y' y₁) =
        (Finset.univ.filter fun y' ↦ SameComponentY p Y Z y' y₂) := by
      ext y'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.trans hrel, fun h ↦ h.trans (sameComponentY_symm hrel)⟩
    unfold compIndexY
    simp only [hs]

private noncomputable def compIndexZ {Ω β γ : Type*} [Fintype β]
    (p : PMF Ω) (Y : Ω → β) (Z : Ω → γ) (z : γ) : Fin (Fintype.card β) := by
  classical
  exact if hz : ∃ y : β, p.map (fun ω ↦ (Y ω, Z ω)) (y, z) ≠ 0 then
    compIndexY p Y Z (Classical.choose hz)
  else compIndexY p Y Z (Y p.support_nonempty.some)

private lemma compIndexY_eq_compIndexZ {Ω β γ : Type*} [Fintype β]
    (p : PMF Ω) (Y : Ω → β) (Z : Ω → γ) {y : β} {z : γ}
    (hyz : p.map (fun ω ↦ (Y ω, Z ω)) (y, z) ≠ 0) :
    compIndexY p Y Z y = compIndexZ p Y Z z := by
  classical
  have hex : ∃ y' : β, p.map (fun ω ↦ (Y ω, Z ω)) (y', z) ≠ 0 := ⟨y, hyz⟩
  have hdef : compIndexZ p Y Z z = compIndexY p Y Z (Classical.choose hex) := by
    dsimp [compIndexZ]
    rw [dite_eq_left hex]
  rw [hdef, compIndexY_eq_iff]
  exact Relation.ReflTransGen.single ⟨z, hyz, Classical.choose_spec hex⟩

private lemma pmf_map_triple_marginals {Ω α β γ : Type*} [Fintype α]
    (p : PMF Ω) (U : Ω → α) (Y : Ω → β) (Z : Ω → γ) (y : β) (z : γ) :
    (∑ u : α, p.map (fun ω ↦ (U ω, Y ω, Z ω)) (u, y, z)) =
      p.map (fun ω ↦ (Y ω, Z ω)) (y, z) := by
  classical
  have hcomp : p.map (fun ω ↦ (Y ω, Z ω)) =
      (p.map fun ω ↦ (U ω, Y ω, Z ω)).map (fun t : α × β × γ ↦ (t.2.1, t.2.2)) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_eq_sum (s := Finset.univ.image fun u : α ↦ (u, y, z))]
  · rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ (Prod.mk.inj h).1)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  · rintro ⟨u, y', z'⟩ hz
    have hyz : (y, z) ≠ (y', z') := fun h ↦ hz (Finset.mem_image.2
      ⟨u, Finset.mem_univ u, Prod.ext rfl (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)⟩)
    simp [hyz]

private lemma pmf_map_snd_of_pair_ne_zero {Ω α β : Type*}
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) {x : α} {y : β}
    (hxy : p.map (fun ω ↦ (X ω, Y ω)) (x, y) ≠ 0) :
    p.map Y y ≠ 0 := by
  obtain ⟨ω, hω, hpair⟩ :=
    (PMF.mem_support_map_iff (fun ω' ↦ (X ω', Y ω')) p (x, y)).1
      (((p.map _).mem_support_iff _).2 hxy)
  exact ((p.map Y).mem_support_iff y).1
    ((PMF.mem_support_map_iff Y p y).2 ⟨ω, hω, (Prod.mk.inj hpair).2⟩)

private lemma cond_u_ratio_eq_of_same_z {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] {p : PMF Ω} {U : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h1 : condMutualInfoBits p U Y Z = 0) (u : α) {y₁ y₂ : β} {z : γ}
    (hyz₁ : p.map (fun ω ↦ (Y ω, Z ω)) (y₁, z) ≠ 0) :
    ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₁, z)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z)).toReal =
      ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₂, z)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z)).toReal := by
  have hcmi := (condMutualInfoBits_eq_zero_iff p U Y Z).1 h1
  have eq1 := congrArg ENNReal.toReal (hcmi u y₁ z)
  have eq2 := congrArg ENNReal.toReal (hcmi u y₂ z)
  simp only [ENNReal.toReal_mul] at eq1 eq2
  have hz : p.map Z z ≠ 0 := pmf_map_snd_of_pair_ne_zero p Y Z hyz₁
  have hz_pos : 0 < ((p.map Z) z).toReal := ENNReal.toReal_pos hz ((p.map Z).apply_ne_top z)
  have hmul : (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₁, z)).toReal *
      ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z)).toReal) * ((p.map Z) z).toReal =
      (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₂, z)).toReal *
      ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z)).toReal) * ((p.map Z) z).toReal := by
    calc (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₁, z)).toReal *
          ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z)).toReal) * ((p.map Z) z).toReal
        = (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₁, z)).toReal * ((p.map Z) z).toReal) *
          ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z)).toReal := by ring
      _ = (((p.map fun ω ↦ (U ω, Z ω)) (u, z)).toReal *
          ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z)).toReal) *
          ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z)).toReal := by rw [eq1]
      _ = (((p.map fun ω ↦ (U ω, Z ω)) (u, z)).toReal *
          ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z)).toReal) *
          ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z)).toReal := by ring
      _ = (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₂, z)).toReal * ((p.map Z) z).toReal) *
          ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z)).toReal := by rw [← eq2]
      _ = (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₂, z)).toReal *
          ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z)).toReal) * ((p.map Z) z).toReal := by ring
  exact mul_right_cancel₀ hz_pos.ne' hmul

private lemma pmf_triple_swap23 {Ω α β γ : Type*}
    (p : PMF Ω) (U : Ω → α) (Y : Ω → β) (Z : Ω → γ) (u : α) (y : β) (z : γ) :
    (p.map fun ω ↦ (U ω, Z ω, Y ω)) (u, z, y) =
      (p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y, z) := by
  let e : (α × β × γ) ≃ (α × γ × β) :=
    { toFun := fun t ↦ (t.1, t.2.2, t.2.1)
      invFun := fun t ↦ (t.1, t.2.2, t.2.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have h : (p.map fun ω ↦ (U ω, Z ω, Y ω)) (u, z, y) =
      ((p.map fun ω ↦ (U ω, Y ω, Z ω)).map e) (u, z, y) := by
    rw [PMF.map_comp]; rfl
  rw [h, pmf_map_equiv_apply]
  rfl

private lemma pmf_pair_swap {Ω β γ : Type*}
    (p : PMF Ω) (Y : Ω → β) (Z : Ω → γ) (y : β) (z : γ) :
    (p.map fun ω ↦ (Z ω, Y ω)) (z, y) = (p.map fun ω ↦ (Y ω, Z ω)) (y, z) := by
  have h : (p.map fun ω ↦ (Z ω, Y ω)) (z, y) =
      ((p.map fun ω ↦ (Y ω, Z ω)).map (Equiv.prodComm β γ)) (z, y) := by
    rw [PMF.map_comp]; rfl
  rw [h, pmf_map_equiv_apply]
  rfl

private lemma cond_u_ratio_eq_of_same_y {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] {p : PMF Ω} {U : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h2 : condMutualInfoBits p U Z Y = 0) (u : α) {y : β} {z₁ z₂ : γ}
    (hyz₁ : p.map (fun ω ↦ (Y ω, Z ω)) (y, z₁) ≠ 0) :
    ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y, z₁)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y, z₂)).toReal =
      ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y, z₂)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y, z₁)).toReal := by
  have h := cond_u_ratio_eq_of_same_z h2 u (y₂ := z₂) (by rwa [pmf_pair_swap])
  rw [pmf_triple_swap23 p U Y Z u y z₁, pmf_triple_swap23 p U Y Z u y z₂,
    pmf_pair_swap p Y Z y z₂, pmf_pair_swap p Y Z y z₁] at h
  exact h

private lemma cond_u_ratio_trans {Ω α β γ : Type*}
    {p : PMF Ω} {U : Ω → α} {Y : Ω → β} {Z : Ω → γ} {u : α}
    {y₁ y₂ y₃ : β} {z₁ z₂ z₃ : γ}
    (hyz₂ : p.map (fun ω ↦ (Y ω, Z ω)) (y₂, z₂) ≠ 0)
    (h12 : ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₁, z₁)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z₂)).toReal =
      ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₂, z₂)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z₁)).toReal)
    (h23 : ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₂, z₂)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₃, z₃)).toReal =
      ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₃, z₃)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z₂)).toReal) :
    ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₁, z₁)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₃, z₃)).toReal =
      ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₃, z₃)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z₁)).toReal := by
  have hpos : 0 < ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z₂)).toReal :=
    ENNReal.toReal_pos hyz₂ ((p.map _).apply_ne_top _)
  refine mul_right_cancel₀ hpos.ne' ?_
  calc (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₁, z₁)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₃, z₃)).toReal) *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z₂)).toReal
      = (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₁, z₁)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z₂)).toReal) *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₃, z₃)).toReal := by ring
    _ = (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₂, z₂)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z₁)).toReal) *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₃, z₃)).toReal := by rw [h12]
    _ = (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₂, z₂)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₃, z₃)).toReal) *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z₁)).toReal := by ring
    _ = (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₃, z₃)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z₂)).toReal) *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z₁)).toReal := by rw [h23]
    _ = (((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₃, z₃)).toReal *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z₁)).toReal) *
        ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z₂)).toReal := by ring

private lemma cond_u_ratio_eq_of_sameComponentY {Ω α β γ : Type*} [Fintype α]
    [Fintype β] [Fintype γ] {p : PMF Ω} {U : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (h1 : condMutualInfoBits p U Y Z = 0) (h2 : condMutualInfoBits p U Z Y = 0) (u : α)
    {y₁ y₂ : β} (hrel : SameComponentY p Y Z y₁ y₂) :
    ∀ {z₁ z₂ : γ},
      p.map (fun ω ↦ (Y ω, Z ω)) (y₁, z₁) ≠ 0 →
      p.map (fun ω ↦ (Y ω, Z ω)) (y₂, z₂) ≠ 0 →
      ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₁, z₁)).toReal *
          ((p.map fun ω ↦ (Y ω, Z ω)) (y₂, z₂)).toReal =
        ((p.map fun ω ↦ (U ω, Y ω, Z ω)) (u, y₂, z₂)).toReal *
          ((p.map fun ω ↦ (Y ω, Z ω)) (y₁, z₁)).toReal := by
  induction hrel with
  | refl =>
    intro z₁ _ h1' _
    exact cond_u_ratio_eq_of_same_y h2 u h1'
  | @tail b c _ hstep ih =>
    intro z₁ z₂ h1' _
    obtain ⟨z₀, hbz₀, hcz₀⟩ := hstep
    have h1b := ih h1' hbz₀
    have hbc := cond_u_ratio_eq_of_same_z h1 u (y₂ := c) hbz₀
    have hc2 := cond_u_ratio_eq_of_same_y h2 u (z₂ := z₂) hcz₀
    exact cond_u_ratio_trans hbz₀ h1b (cond_u_ratio_trans hcz₀ hbc hc2)

end DoubleMarkov

/-- **Double Markov Property** (Csiszár–Körner, *Information Theory*, Exercise 16.25):
if $I(U; Y \mid Z) = 0$ and $I(U; Z \mid Y) = 0$ for finite discrete random variables $U, Y, Z$,
then there exists a discrete random variable $V : \Omega \to \mathrm{Fin}\,|\beta|$ such that
$H(V \mid Y) = 0$, $H(V \mid Z) = 0$, $I(Y, Z; U \mid V) = 0$, and
$\mathrm{card}(V) \le \min(\mathrm{card}(Y), \mathrm{card}(Z))$. -/
theorem double_markov_property {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF Ω) (U : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (h1 : condMutualInfoBits p U Y Z = 0) (h2 : condMutualInfoBits p U Z Y = 0) :
    ∃ (V : Ω → Fin (Fintype.card β)),
      condEntropyBits p V Y = 0 ∧
      condEntropyBits p V Z = 0 ∧
      condMutualInfoBits p (fun ω ↦ (Y ω, Z ω)) U V = 0 ∧
      supportCardRV p V ≤ min (supportCardRV p Y) (supportCardRV p Z) := by
  classical
  let V : Ω → Fin (Fintype.card β) := fun ω ↦ compIndexY p Y Z (Y ω)
  have hVY : condEntropyBits p V Y = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p V Y).2 ⟨compIndexY p Y Z, fun _ _ ↦ rfl⟩
  have hVZ : condEntropyBits p V Z = 0 := by
    refine (condEntropyBits_eq_zero_iff_exists_fun p V Z).2 ⟨compIndexZ p Y Z, fun ω hω ↦ ?_⟩
    have hyz : p.map (fun ω' ↦ (Y ω', Z ω')) (Y ω, Z ω) ≠ 0 :=
      ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω, hω, rfl⟩)
    exact compIndexY_eq_compIndexZ p Y Z hyz
  have hcard : supportCardRV p V ≤ min (supportCardRV p Y) (supportCardRV p Z) :=
    le_min (supportCardRV_le_of_condEntropyBits_eq_zero hVY)
      (supportCardRV_le_of_condEntropyBits_eq_zero hVZ)
  refine ⟨V, hVY, hVZ, ?_, hcard⟩
  rw [condMutualInfoBits_eq_zero_iff]
  rintro ⟨y, z⟩ u v
  have hpair_v : ∀ (y' : β) (z' : γ) (v' : Fin (Fintype.card β)),
      (p.map fun ω ↦ ((Y ω, Z ω), V ω)) ((y', z'), v') =
        if compIndexY p Y Z y' = v' then p.map (fun ω ↦ (Y ω, Z ω)) (y', z') else 0 := by
    intro y' z' v'
    simp only [pmf_map_apply_fintype]
    by_cases hcomp : compIndexY p Y Z y' = v'
    · rw [ite_eq_left hcomp]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hyz : (y', z') = (Y ω, Z ω)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyz
        have heq : ((Y ω, Z ω), v') = ((Y ω, Z ω), V ω) := Prod.ext rfl hcomp.symm
        rw [ite_eq_left hyz, ite_eq_left heq]
      · have hne : ((y', z'), v') ≠ ((Y ω, Z ω), V ω) := fun h ↦ hyz (Prod.mk.inj h).1
        rw [ite_eq_right hyz, ite_eq_right hne]
    · rw [ite_eq_right hcomp]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      have hne : ((y', z'), v') ≠ ((Y ω, Z ω), V ω) := by
        intro h
        obtain ⟨hyz, hv⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyz
        exact hcomp hv.symm
      exact ite_eq_right hne
  have htriple_v : ∀ (y' : β) (z' : γ) (u' : α) (v' : Fin (Fintype.card β)),
      (p.map fun ω ↦ ((Y ω, Z ω), U ω, V ω)) ((y', z'), u', v') =
        if compIndexY p Y Z y' = v' then
          p.map (fun ω ↦ (U ω, Y ω, Z ω)) (u', y', z')
        else 0 := by
    intro y' z' u' v'
    simp only [pmf_map_apply_fintype]
    by_cases hcomp : compIndexY p Y Z y' = v'
    · rw [ite_eq_left hcomp]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases huyz : (u', y', z') = (U ω, Y ω, Z ω)
      · have hu : u' = U ω := (Prod.mk.inj huyz).1
        have hy : y' = Y ω := (Prod.mk.inj (Prod.mk.inj huyz).2).1
        have hz : z' = Z ω := (Prod.mk.inj (Prod.mk.inj huyz).2).2
        subst hu hy hz
        have heq : ((Y ω, Z ω), U ω, v') = ((Y ω, Z ω), U ω, V ω) :=
          Prod.ext rfl (Prod.ext rfl hcomp.symm)
        rw [ite_eq_left huyz, ite_eq_left heq]
      · have hne : ((y', z'), u', v') ≠ ((Y ω, Z ω), U ω, V ω) := by
          intro h
          obtain ⟨hyz, huv⟩ := Prod.mk.inj h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyz
          obtain ⟨rfl, _⟩ := Prod.mk.inj huv
          exact huyz rfl
        rw [ite_eq_right huyz, ite_eq_right hne]
    · rw [ite_eq_right hcomp]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      have hne : ((y', z'), u', v') ≠ ((Y ω, Z ω), U ω, V ω) := by
        intro h
        obtain ⟨hyz, huv⟩ := Prod.mk.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyz
        exact hcomp (Prod.mk.inj huv).2.symm
      exact ite_eq_right hne
  have hite : ∀ (P : Prop) [Decidable P] (f : Ω → ℝ≥0∞),
      (if P then ∑ ω : Ω, f ω else 0) = ∑ ω : Ω, if P then f ω else 0 := fun P _ f ↦ by
    split_ifs <;> simp
  have hv_sum : (∑ y' : β, ∑ z' : γ,
      if compIndexY p Y Z y' = v then p.map (fun ω ↦ (Y ω, Z ω)) (y', z') else 0) =
      p.map V v := by
    simp only [pmf_map_apply_fintype, hite]
    conv_lhs => arg 2; ext y'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hv : v = V ω
    · rw [ite_eq_left hv, Finset.sum_eq_single (Y ω)]
      · rw [Finset.sum_eq_single (Z ω)]
        · rw [ite_eq_left hv.symm, ite_eq_left rfl]
        · intro z' _ hz'
          split_ifs with hc hyz
          · exact absurd (Prod.mk.inj hyz).2 hz'
          · rfl
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun z' _ ↦ ?_
        split_ifs with hc hyz
        · exact absurd (Prod.mk.inj hyz).1 hy'
        · rfl
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hv]
      refine Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun z' _ ↦ ?_
      split_ifs with hc hyz
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hyz
        exact absurd hc.symm hv
      · rfl
      · rfl
  have huv_sum : (∑ y' : β, ∑ z' : γ,
      if compIndexY p Y Z y' = v then
        p.map (fun ω ↦ (U ω, Y ω, Z ω)) (u, y', z')
      else 0) = p.map (fun ω ↦ (U ω, V ω)) (u, v) := by
    simp only [pmf_map_apply_fintype, hite]
    conv_lhs => arg 2; ext y'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases huv : (u, v) = (U ω, V ω)
    · obtain ⟨hu, hv⟩ := Prod.mk.inj huv
      rw [ite_eq_left huv, Finset.sum_eq_single (Y ω)]
      · rw [Finset.sum_eq_single (Z ω)]
        · have heq : (u, Y ω, Z ω) = (U ω, Y ω, Z ω) := Prod.ext hu rfl
          rw [ite_eq_left hv.symm, ite_eq_left heq]
        · intro z' _ hz'
          split_ifs with hc huyz
          · exact absurd (Prod.mk.inj (Prod.mk.inj huyz).2).2 hz'
          · rfl
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro y' _ hy'
        refine Finset.sum_eq_zero fun z' _ ↦ ?_
        split_ifs with hc huyz
        · exact absurd (Prod.mk.inj (Prod.mk.inj huyz).2).1 hy'
        · rfl
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right huv]
      refine Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun z' _ ↦ ?_
      split_ifs with hc huyz
      · have hu : u = U ω := (Prod.mk.inj huyz).1
        have hy : y' = Y ω := (Prod.mk.inj (Prod.mk.inj huyz).2).1
        subst hu hy
        have heq : (U ω, v) = (U ω, V ω) := Prod.ext rfl hc.symm
        exact absurd heq huv
      · rfl
      · rfl
  have huyz_zero_of_hyz : ∀ {y' : β} {z' : γ},
      p.map (fun ω ↦ (Y ω, Z ω)) (y', z') = 0 →
      p.map (fun ω ↦ (U ω, Y ω, Z ω)) (u, y', z') = 0 := by
    intro y' z' hyz0
    have hle : p.map (fun ω ↦ (U ω, Y ω, Z ω)) (u, y', z') ≤
        ∑ u' : α, p.map (fun ω ↦ (U ω, Y ω, Z ω)) (u', y', z') :=
      Finset.single_le_sum (f := fun u' : α ↦ p.map (fun ω ↦ (U ω, Y ω, Z ω)) (u', y', z'))
        (fun _ _ ↦ zero_le) (Finset.mem_univ u)
    rw [pmf_map_triple_marginals, hyz0] at hle
    exact le_antisymm hle zero_le
  by_cases hcomp : compIndexY p Y Z y = v
  · by_cases hyz : p.map (fun ω ↦ (Y ω, Z ω)) (y, z) = 0
    · rw [htriple_v, hpair_v, ite_eq_left hcomp, ite_eq_left hcomp,
        huyz_zero_of_hyz hyz, hyz, zero_mul, zero_mul]
    · rw [htriple_v, hpair_v, ite_eq_left hcomp, ite_eq_left hcomp]
      refine (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top ((p.map _).apply_ne_top _) ((p.map V).apply_ne_top _))
        (ENNReal.mul_ne_top ((p.map _).apply_ne_top _) ((p.map _).apply_ne_top _))).1 ?_
      have hfin1 : ∀ (y' : β) (z' : γ),
          (if compIndexY p Y Z y' = v then
            p.map (fun ω ↦ (Y ω, Z ω)) (y', z') else 0) ≠ ⊤ := fun y' z' ↦ by
        split_ifs
        · exact (p.map _).apply_ne_top _
        · exact ENNReal.zero_ne_top
      have hfin2 : ∀ (y' : β) (z' : γ),
          (if compIndexY p Y Z y' = v then
            p.map (fun ω ↦ (U ω, Y ω, Z ω)) (u, y', z') else 0) ≠ ⊤ := fun y' z' ↦ by
        split_ifs
        · exact (p.map _).apply_ne_top _
        · exact ENNReal.zero_ne_top
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← hv_sum, ← huv_sum,
        ENNReal.toReal_sum (fun y' _ ↦ ENNReal.sum_ne_top.2 fun z' _ ↦ hfin1 y' z'),
        ENNReal.toReal_sum (fun y' _ ↦ ENNReal.sum_ne_top.2 fun z' _ ↦ hfin2 y' z'),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [ENNReal.toReal_sum (fun z' _ ↦ hfin1 y' z'),
        ENNReal.toReal_sum (fun z' _ ↦ hfin2 y' z'),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ ↦ ?_
      by_cases hc' : compIndexY p Y Z y' = v
      · rw [ite_eq_left hc', ite_eq_left hc']
        by_cases hyz' : p.map (fun ω ↦ (Y ω, Z ω)) (y', z') = 0
        · simp [hyz', huyz_zero_of_hyz hyz']
        · have hrel : SameComponentY p Y Z y' y :=
            (compIndexY_eq_iff p Y Z y' y).1 (hc'.trans hcomp.symm)
          have hrat := cond_u_ratio_eq_of_sameComponentY h1 h2 u hrel hyz' hyz
          linarith
      · rw [ite_eq_right hc', ite_eq_right hc', ENNReal.toReal_zero, mul_zero, mul_zero]
  · rw [htriple_v, hpair_v, ite_eq_right hcomp, ite_eq_right hcomp, zero_mul, zero_mul]

end Papers.arxiv_2408_02550
