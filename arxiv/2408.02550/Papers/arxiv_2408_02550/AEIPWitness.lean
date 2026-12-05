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

public import Papers.arxiv_2408_02550.PredicatesBasic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# AEIP Witness Constructions and Measure-Preserving Pullbacks

Product-space probability mass functions (`prodPMF`), measure-preserving pullback invariance for
conditional independence, support cardinalities, uniformity, and basic AEIP predicates, together
with constructive witness lifts for `predUnif` and `predUnifEq`.

## Main declarations

- **Product PMFs & measure-preserving pullbacks**: `prodPMF`, `prodPMF_def`, `prodPMF_apply`,
  `prodPMF_map_fst`, `prodPMF_map_snd`, `uniformFintype_pi_map_eval`,
  `mutualInfoBits_prodPMF_fst_snd`, `supportCardRV_comp_map`, `isUniformOnSupport_comp_map`,
  `condEntropyBits_comp_map_eq_zero`, `condMutualInfoBits_comp_map_eq_zero`,
  `mutualInfoBits_comp_map_eq_zero`, `predTriple_comp_map`, `predUnif_comp_map`,
  `predUnifEq_comp_map`, `predProd_comp_map`, `predPow_comp_map`, `predGesqrt_comp_map`,
  `predLe_comp_map`, `predUnifK_comp_map`, `predUnifLeK_comp_map`, `predCycs_comp_map`.
- **Uniform-to-`Fin` isomorphism & basic lifts**: `exists_uniform_fin_equiv`, `predUnif_lift`,
  `predUnifEq_lift`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.1 (`Preliminaries`) and
  Section 5: measure-preserving pullback invariance and witness
  constructions for $\mathrm{Unif}$ and $\mathrm{Unif}_=$.

## Formalization Notes

None (in `Section 5`, line 1203 writes $V = U_1 + U_2 \bmod l$ in the constructive proof for
$\mathrm{Gesqrt}$, which we construct modulo $k = \mathrm{card}(Y)$).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Section 1: Product PMFs and Measure-Preserving Pullbacks -/

section ProductPullback

/-- Independent product of two discrete probability mass functions `p : PMF Ω` and `q : PMF α`. -/
noncomputable def prodPMF {Ω α : Type*} (p : PMF Ω) (q : PMF α) : PMF (Ω × α) :=
  p.bind fun ω ↦ q.map fun a ↦ (ω, a)

/-- Definitional unfolding of `prodPMF`. -/
lemma prodPMF_def {Ω α : Type*} (p : PMF Ω) (q : PMF α) :
    prodPMF p q = p.bind fun ω ↦ q.map fun a ↦ (ω, a) := by
  unfold prodPMF; rfl

/-- Pointwise evaluation of `prodPMF p q`. -/
@[simp] theorem prodPMF_apply {Ω α : Type*} (p : PMF Ω) (q : PMF α) (z : Ω × α) :
    prodPMF p q z = p z.1 * q z.2 := by
  rw [prodPMF_def, PMF.bind_apply, tsum_eq_single z.1]
  · rw [PMF.map_apply, tsum_eq_single z.2]
    · simp
    · intro a ha
      have hne : z ≠ (z.1, a) := fun h ↦ ha (congrArg Prod.snd h).symm
      simp [hne]
  · intro ω hω
    have h0 : q.map (fun a ↦ (ω, a)) z = 0 := by
      rw [PMF.map_apply]
      have hne : ∀ a : α, z ≠ (ω, a) := fun a h ↦ hω (congrArg Prod.fst h).symm
      simp [hne]
    simp [h0]

/-- Left marginal of `prodPMF p q` is `p`. -/
@[simp] theorem prodPMF_map_fst {Ω α : Type*} (p : PMF Ω) (q : PMF α) :
    (prodPMF p q).map Prod.fst = p := by
  rw [prodPMF_def, PMF.map_bind]
  have hf : (fun ω : Ω ↦ (q.map fun a : α ↦ (ω, a)).map Prod.fst) = PMF.pure := by
    ext ω
    rw [PMF.map_comp]
    change (q.map (Function.const α ω)) _ = _
    rw [PMF.map_const]
  rw [hf, PMF.bind_pure]

/-- Right marginal of `prodPMF p q` is `q`. -/
@[simp] theorem prodPMF_map_snd {Ω α : Type*} (p : PMF Ω) (q : PMF α) :
    (prodPMF p q).map Prod.snd = q := by
  rw [prodPMF_def, PMF.map_bind]
  have hs : (fun ω : Ω ↦ (q.map fun a : α ↦ (ω, a)).map Prod.snd) = fun _ ↦ q := by
    ext ω
    rw [PMF.map_comp, show Prod.snd ∘ (fun a : α ↦ (ω, a)) = id from rfl, PMF.map_id]
  rw [hs, PMF.bind_const]

/-- Evaluating a `Pi`-type uniform distribution at one coordinate yields a uniform marginal. -/
theorem uniformFintype_pi_map_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] (i₀ : ι) :
    (PMF.uniformFintype (∀ i, α i)).map (fun f ↦ f i₀) = PMF.uniformFintype (α i₀) := by
  classical
  have hcpos : ∀ i, 0 < Fintype.card (α i) := fun i ↦ Fintype.card_pos
  have htot_pos : 0 < Fintype.card (∀ i, α i) := Fintype.card_pos
  have hfib : ∀ a : α i₀,
      (Finset.univ.filter fun f : ∀ i, α i ↦ f i₀ = a).card * Fintype.card (α i₀) =
        Fintype.card (∀ i, α i) := by
    intro a
    let e := Equiv.piSplitAt i₀ α
    have hcard : Fintype.card (∀ i, α i) =
        Fintype.card (α i₀) * Fintype.card (∀ j : {j // j ≠ i₀}, α j.1) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    let S := Finset.univ.filter fun f : ∀ i, α i ↦ f i₀ = a
    have hS : S.card = Fintype.card (∀ j : {j // j ≠ i₀}, α j.1) := by
      refine Finset.card_bij (fun f _ j ↦ f j.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun f₁ hf₁ f₂ hf₂ heq ↦ funext fun i ↦ ?_) (fun g _ ↦ ?_)
      · by_cases hi : i = i₀
        · subst hi
          exact (Finset.mem_filter.1 hf₁).2.trans (Finset.mem_filter.1 hf₂).2.symm
        · exact congrFun heq ⟨i, hi⟩
      · refine ⟨fun i ↦ if hi : i = i₀ then hi ▸ a else g ⟨i, hi⟩, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩
        · ext ⟨j, hj⟩; simp [hj]
    rw [hS, hcard, mul_comm]
  ext a
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  have hsum : (∑ f : ∀ i, α i, if a = f i₀ then PMF.uniformFintype (∀ i, α i) f else 0) =
      ((Finset.univ.filter fun f : ∀ i, α i ↦ f i₀ = a).card : ℝ≥0∞) *
        (Fintype.card (∀ i, α i) : ℝ≥0∞)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext f; simp [eq_comm]) fun f _ ↦ ?_
    rw [PMF.uniformFintype_apply]
  rw [hsum]
  have h1 : (Fintype.card (α i₀) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (hcpos i₀).ne'
  have h2 : (Fintype.card (α i₀) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h3 : (Fintype.card (∀ i, α i) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 htot_pos.ne'
  have h4 : (Fintype.card (∀ i, α i) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul : ((Finset.univ.filter fun f : ∀ i, α i ↦ f i₀ = a).card : ℝ≥0∞) *
      (Fintype.card (α i₀) : ℝ≥0∞) = (Fintype.card (∀ i, α i) : ℝ≥0∞) := by
    exact_mod_cast hfib a
  calc ((Finset.univ.filter fun f : ∀ i, α i ↦ f i₀ = a).card : ℝ≥0∞) *
        (Fintype.card (∀ i, α i) : ℝ≥0∞)⁻¹
      = (((Finset.univ.filter fun f : ∀ i, α i ↦ f i₀ = a).card : ℝ≥0∞) *
          ((Fintype.card (α i₀) : ℝ≥0∞)⁻¹ * (Fintype.card (α i₀) : ℝ≥0∞))) *
          (Fintype.card (∀ i, α i) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_mul_cancel h1 h2, mul_one]
    _ = (Fintype.card (α i₀) : ℝ≥0∞)⁻¹ *
          ((((Finset.univ.filter fun f : ∀ i, α i ↦ f i₀ = a).card : ℝ≥0∞) *
            (Fintype.card (α i₀) : ℝ≥0∞)) * (Fintype.card (∀ i, α i) : ℝ≥0∞)⁻¹) := by ring
    _ = (Fintype.card (α i₀) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (∀ i, α i) : ℝ≥0∞) * (Fintype.card (∀ i, α i) : ℝ≥0∞)⁻¹) := by rw [hmul]
    _ = (Fintype.card (α i₀) : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv_cancel h3 h4, mul_one]

/-- Under `prodPMF p q`, any function of `Prod.fst` and any function of `Prod.snd` are mutually
independent. -/
theorem mutualInfoBits_prodPMF_fst_snd {Ω α γ δ : Type*} [Finite Ω] [Finite α]
    [Fintype γ] [Fintype δ] (p : PMF Ω) (q : PMF α) (X : Ω → γ) (Y : α → δ) :
    mutualInfoBits (prodPMF p q) (fun z ↦ X z.1) (fun z ↦ Y z.2) = 0 := by
  classical
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite α
  rw [mutualInfoBits_eq_zero_iff]
  intro c d
  have hf : (prodPMF p q).map (fun z ↦ X z.1) c = p.map X c := by
    rw [show (fun z : Ω × α ↦ X z.1) = X ∘ Prod.fst from rfl, ← PMF.map_comp, prodPMF_map_fst]
  have hs : (prodPMF p q).map (fun z ↦ Y z.2) d = q.map Y d := by
    rw [show (fun z : Ω × α ↦ Y z.2) = Y ∘ Prod.snd from rfl, ← PMF.map_comp, prodPMF_map_snd]
  rw [hf, hs, PMF.map_apply, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
    tsum_fintype, Fintype.sum_prod_type]
  simp only [prodPMF_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hc : c = X ω <;> by_cases hd : d = Y a <;> simp [hc, hd]

/-- Support cardinality is invariant under post-composition by an injective function. -/
theorem supportCardRV_comp_inj_map {Ω α β : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → α)
    {f : α → β} (hf : Function.Injective f) : supportCardRV p (f ∘ X) = supportCardRV p X := by
  classical
  rw [supportCardRV_def, supportCardRV_def]
  convert Finset.card_image_of_injective _ hf using 2
  rw [← Finset.image_image]

theorem supportCardRV_comp_map {Ω Ω' α : Type*} [Fintype Ω] [Fintype Ω']
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p) (X : Ω → α) :
    supportCardRV p' (X ∘ π) = supportCardRV p X := by
  classical
  rw [supportCardRV_def, supportCardRV_def]
  refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h) (fun x hx ↦ ?_)
  · rw [@Finset.mem_image _ α (Classical.decEq α)] at hx ⊢
    obtain ⟨ω', hω', rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω'
    have hmem : π ω' ∈ p.support := by
      rw [← hπ, PMF.mem_support_map_iff]
      exact ⟨ω', (p'.mem_support_iff ω').2 hω', rfl⟩
    refine ⟨π ω', ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (p.mem_support_iff (π ω')).1 hmem
  · rw [@Finset.mem_image _ α (Classical.decEq α)] at hx
    obtain ⟨ω, hω, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hmem : ω ∈ (p'.map π).support := by rw [hπ]; exact (p.mem_support_iff ω).2 hω
    obtain ⟨ω', hω', hω'eq⟩ := (PMF.mem_support_map_iff π p' ω).1 hmem
    refine ⟨X (π ω'), ?_, by rw [hω'eq]⟩
    rw [@Finset.mem_image _ α (Classical.decEq α)]
    refine ⟨ω', ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (p'.mem_support_iff ω').1 hω'

theorem isUniformOnSupport_comp_map {Ω Ω' α : Type*} {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω}
    (hπ : p'.map π = p) (X : Ω → α) :
    IsUniformOnSupport p' (X ∘ π) ↔ IsUniformOnSupport p X := by
  rw [isUniformOnSupport_def, isUniformOnSupport_def]
  have hm : p'.map (X ∘ π) = p.map X := by rw [← PMF.map_comp, hπ]
  simp only [hm]

theorem condEntropyBits_comp_map_eq_zero {Ω Ω' α β : Type*} [Fintype α]
    [Fintype β] {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (X : Ω → α) (Y : Ω → β) :
    condEntropyBits p' (X ∘ π) (Y ∘ π) = 0 ↔ condEntropyBits p X Y = 0 := by
  have hm : p'.map (fun ω' ↦ ((X ∘ π) ω', (Y ∘ π) ω')) = p.map (fun ω ↦ (X ω, Y ω)) := by
    rw [show (fun ω' ↦ ((X ∘ π) ω', (Y ∘ π) ω')) = (fun ω ↦ (X ω, Y ω)) ∘ π from rfl,
      ← PMF.map_comp, hπ]
  have hmY : p'.map (Y ∘ π) = p.map Y := by rw [← PMF.map_comp, hπ]
  rw [condEntropyBits_eq_zero_iff, condEntropyBits_eq_zero_iff, hm, hmY]

theorem condMutualInfoBits_comp_map_eq_zero {Ω Ω' α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω}
    (hπ : p'.map π = p) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoBits p' (X ∘ π) (Y ∘ π) (Z ∘ π) = 0 ↔ condMutualInfoBits p X Y Z = 0 := by
  have h1 : p'.map (fun ω' ↦ ((X ∘ π) ω', (Y ∘ π) ω', (Z ∘ π) ω')) =
      p.map (fun ω ↦ (X ω, Y ω, Z ω)) := by
    rw [show (fun ω' ↦ ((X ∘ π) ω', (Y ∘ π) ω', (Z ∘ π) ω')) =
      (fun ω ↦ (X ω, Y ω, Z ω)) ∘ π from rfl, ← PMF.map_comp, hπ]
  have h2 : p'.map (fun ω' ↦ ((X ∘ π) ω', (Z ∘ π) ω')) = p.map (fun ω ↦ (X ω, Z ω)) := by
    rw [show (fun ω' ↦ ((X ∘ π) ω', (Z ∘ π) ω')) =
      (fun ω ↦ (X ω, Z ω)) ∘ π from rfl, ← PMF.map_comp, hπ]
  have h3 : p'.map (fun ω' ↦ ((Y ∘ π) ω', (Z ∘ π) ω')) = p.map (fun ω ↦ (Y ω, Z ω)) := by
    rw [show (fun ω' ↦ ((Y ∘ π) ω', (Z ∘ π) ω')) =
      (fun ω ↦ (Y ω, Z ω)) ∘ π from rfl, ← PMF.map_comp, hπ]
  have h4 : p'.map (Z ∘ π) = p.map Z := by rw [← PMF.map_comp, hπ]
  rw [condMutualInfoBits_eq_zero_iff, condMutualInfoBits_eq_zero_iff, h1, h2, h3, h4]

theorem mutualInfoBits_comp_map_eq_zero {Ω Ω' α β : Type*}
    [Fintype α] [Fintype β] {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (X : Ω → α) (Y : Ω → β) :
    mutualInfoBits p' (X ∘ π) (Y ∘ π) = 0 ↔ mutualInfoBits p X Y = 0 := by
  rw [mutualInfoBits_def, mutualInfoBits_def]
  exact condMutualInfoBits_comp_map_eq_zero hπ X Y (fun _ ↦ ())

/-- Left post-composition by an injection preserves zero conditional entropy. -/
theorem condEntropyBits_comp_inj_left {Ω α α' β : Type*} [Fintype α]
    [Fintype α'] [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    {f : α → α'} (hf : Function.Injective f) :
    condEntropyBits p (f ∘ X) Y = 0 ↔ condEntropyBits p X Y = 0 := by
  classical
  rw [condEntropyBits_eq_zero_iff_exists_fun, condEntropyBits_eq_zero_iff_exists_fun]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨f ∘ g, fun ω hω ↦ congrArg f (hg ω hω)⟩⟩
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  refine ⟨fun b ↦ if h : ∃ a, f a = g b then Classical.choose h else X ω₀, fun ω hω ↦ ?_⟩
  have hex : ∃ a, f a = g (Y ω) := ⟨X ω, hg ω hω⟩
  dsimp only
  rw [dite_eq_left hex]
  exact hf ((hg ω hω).trans (Classical.choose_spec hex).symm)

/-- Right post-composition by an injection preserves zero conditional entropy. -/
theorem condEntropyBits_comp_inj_right {Ω α β β' : Type*} [Fintype α]
    [Fintype β] [Fintype β'] (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    {g : β → β'} (hg : Function.Injective g) :
    condEntropyBits p X (g ∘ Y) = 0 ↔ condEntropyBits p X Y = 0 := by
  classical
  rw [condEntropyBits_eq_zero_iff_exists_fun, condEntropyBits_eq_zero_iff_exists_fun]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨h ∘ g, hh⟩, fun ⟨h, hh⟩ ↦ ?_⟩
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  refine ⟨fun b' ↦ if hb : ∃ b, g b = b' then h (Classical.choose hb) else X ω₀, fun ω hω ↦ ?_⟩
  have hex : ∃ b, g b = g (Y ω) := ⟨Y ω, rfl⟩
  dsimp only [Function.comp_apply]
  rw [dite_eq_left hex, hg (Classical.choose_spec hex)]
  exact hh ω hω

/-- Left post-composition by an injection preserves zero conditional mutual information. -/
theorem condMutualInfoBits_comp_inj_left {Ω α α' β γ : Type*} [Fintype α]
    [Fintype α'] [Fintype β] [Fintype γ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    {f : α → α'} (hf : Function.Injective f) :
    condMutualInfoBits p (f ∘ X) Y Z = 0 ↔ condMutualInfoBits p X Y Z = 0 := by
  have h1 : condEntropyBits p (f ∘ X) X = 0 := condEntropyBits_comp_self p f X
  have h2 : condEntropyBits p X (f ∘ X) = 0 :=
    (condEntropyBits_comp_inj_right p X X hf).2 (condEntropyBits_comp_self p id X)
  rw [condMutualInfoBits_congr_func_left h1 h2 Y Z]

/-- Right post-composition by an injection preserves zero conditional mutual information. -/
theorem condMutualInfoBits_comp_inj_right {Ω α β β' γ : Type*} [Fintype α]
    [Fintype β] [Fintype β'] [Fintype γ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    {g : β → β'} (hg : Function.Injective g) :
    condMutualInfoBits p X (g ∘ Y) Z = 0 ↔ condMutualInfoBits p X Y Z = 0 := by
  rw [condMutualInfoBits_comm p X (g ∘ Y) Z, condMutualInfoBits_comm p X Y Z]
  exact condMutualInfoBits_comp_inj_left p Y X Z hg

/-- Conditioning post-composition by an injection preserves zero conditional mutual info. -/
theorem condMutualInfoBits_comp_inj_cond {Ω α β γ γ' : Type*} [Fintype α]
    [Fintype β] [Fintype γ] [Fintype γ'] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    {h : γ → γ'} (hh : Function.Injective h) :
    condMutualInfoBits p X Y (h ∘ Z) = 0 ↔ condMutualInfoBits p X Y Z = 0 := by
  have h1 : condEntropyBits p (h ∘ Z) Z = 0 := condEntropyBits_comp_self p h Z
  have h2 : condEntropyBits p Z (h ∘ Z) = 0 :=
    (condEntropyBits_comp_inj_right p Z Z hh).2 (condEntropyBits_comp_self p id Z)
  rw [condMutualInfoBits_congr_func_cond h1 h2 X Y]

/-- Pullback of `predTriple` along a measure-preserving map `π`. -/
theorem predTriple_comp_map {Ω Ω' α₁ α₂ α₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω}
    (hπ : p'.map π = p) {Y₁ : Ω → α₁} {Y₂ : Ω → α₂} {Y₃ : Ω → α₃}
    (ht : predTriple p Y₁ Y₂ Y₃) : predTriple p' (Y₁ ∘ π) (Y₂ ∘ π) (Y₃ ∘ π) := by
  rw [predTriple_def] at ht ⊢
  rcases ht with ⟨h1, h2, h3, hi12, hi13, hi23⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (condEntropyBits_comp_map_eq_zero hπ Y₁ (fun ω ↦ (Y₂ ω, Y₃ ω))).2 h1
  · exact (condEntropyBits_comp_map_eq_zero hπ Y₂ (fun ω ↦ (Y₁ ω, Y₃ ω))).2 h2
  · exact (condEntropyBits_comp_map_eq_zero hπ Y₃ (fun ω ↦ (Y₁ ω, Y₂ ω))).2 h3
  · exact (mutualInfoBits_comp_map_eq_zero hπ Y₁ Y₂).2 hi12
  · exact (mutualInfoBits_comp_map_eq_zero hπ Y₁ Y₃).2 hi13
  · exact (mutualInfoBits_comp_map_eq_zero hπ Y₂ Y₃).2 hi23

/-- Post-composition by injective maps preserves `predTriple`. -/
theorem predTriple_comp_inj {Ω α₁ α₂ α₃ β₁ β₂ β₃ : Type*} [Fintype α₁]
    [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃] {p : PMF Ω}
    {Y₁ : Ω → α₁} {Y₂ : Ω → α₂} {Y₃ : Ω → α₃} (ht : predTriple p Y₁ Y₂ Y₃)
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {f₃ : α₃ → β₃}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (hf₃ : Function.Injective f₃) :
    predTriple p (f₁ ∘ Y₁) (f₂ ∘ Y₂) (f₃ ∘ Y₃) := by
  rw [predTriple_def] at ht ⊢
  rcases ht with ⟨h1, h2, h3, hi12, hi13, hi23⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (condEntropyBits_comp_inj_left p Y₁ _ hf₁).2 <|
      (condEntropyBits_comp_inj_right p Y₁ (fun ω ↦ (Y₂ ω, Y₃ ω)) (hf₂.prodMap hf₃)).2 h1
  · exact (condEntropyBits_comp_inj_left p Y₂ _ hf₂).2 <|
      (condEntropyBits_comp_inj_right p Y₂ (fun ω ↦ (Y₁ ω, Y₃ ω)) (hf₁.prodMap hf₃)).2 h2
  · exact (condEntropyBits_comp_inj_left p Y₃ _ hf₃).2 <|
      (condEntropyBits_comp_inj_right p Y₃ (fun ω ↦ (Y₁ ω, Y₂ ω)) (hf₁.prodMap hf₂)).2 h3
  · rw [mutualInfoBits_def] at hi12 ⊢
    exact (condMutualInfoBits_comp_inj_left p Y₁ _ _ hf₁).2 <|
      (condMutualInfoBits_comp_inj_right p Y₁ Y₂ _ hf₂).2 hi12
  · rw [mutualInfoBits_def] at hi13 ⊢
    exact (condMutualInfoBits_comp_inj_left p Y₁ _ _ hf₁).2 <|
      (condMutualInfoBits_comp_inj_right p Y₁ Y₃ _ hf₃).2 hi13
  · rw [mutualInfoBits_def] at hi23 ⊢
    exact (condMutualInfoBits_comp_inj_left p Y₂ _ _ hf₂).2 <|
      (condMutualInfoBits_comp_inj_right p Y₂ Y₃ _ hf₃).2 hi23

/-- Post-composition by an injective map preserves `predUnif`. -/
theorem predUnif_comp_inj {Ω α α' : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    {p : PMF Ω} {X : Ω → α} (h : predUnif p X) {f : α → α'} (hf : Function.Injective f) :
    predUnif p (f ∘ X) := by
  rw [predUnif_def] at h ⊢
  rcases h with ⟨U₁, U₂, hc1, hc2, ht⟩
  refine ⟨U₁, U₂, ?_, ?_, predTriple_comp_inj ht hf Function.injective_id Function.injective_id⟩
  · simpa [supportCardRV_comp_inj_map p X hf] using hc1
  · simpa [supportCardRV_comp_inj_map p X hf] using hc2

/-- Post-composition by injective maps preserves `predUnifEq`. -/
theorem predUnifEq_comp_inj {Ω α α' β β' : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] {p : PMF Ω} {Y : Ω → α} {Z : Ω → β} (h : predUnifEq p Y Z)
    {f : α → α'} {g : β → β'} (hf : Function.Injective f) (hg : Function.Injective g) :
    predUnifEq p (f ∘ Y) (g ∘ Z) := by
  rw [predUnifEq_def] at h ⊢
  rcases h with ⟨U₁, U₂, U₃, hc1, hc2, hc3, htY, htZ⟩
  refine ⟨U₁, U₂, U₃, ?_, ?_, ?_,
    predTriple_comp_inj htY hf Function.injective_id Function.injective_id,
    predTriple_comp_inj htZ hg Function.injective_id Function.injective_id⟩
  · simpa [supportCardRV_comp_inj_map p Y hf] using hc1
  · simpa [supportCardRV_comp_inj_map p Y hf] using hc2
  · simpa [supportCardRV_comp_inj_map p Y hf] using hc3

/-- Post-composition by injective maps preserves `predProd`. -/
theorem predProd_comp_inj {Ω : Type*} [Fintype Ω] {l : ℕ}
    {α α' : Fin l → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (α' i)]
    {β β' : Type*} [Fintype β] [Fintype β'] {p : PMF Ω}
    {Y : ∀ i : Fin l, Ω → α i} {G : Ω → β} (h : predProd p Y G)
    {f : ∀ i : Fin l, α i → α' i} {g : β → β'}
    (hf : ∀ i, Function.Injective (f i)) (hg : Function.Injective g) :
    predProd p (fun i ↦ f i ∘ Y i) (g ∘ G) := by
  rw [predProd_def] at h ⊢
  rcases h with ⟨Z, U, hcZ, hcU, hGU, hUZ, hZU, hYZ⟩
  refine ⟨Z, U, fun i ↦ ?_, ?_, predUnifEq_comp_inj hGU hg Function.injective_id,
    hUZ, hZU, fun i ↦ ⟨predUnifEq_comp_inj (hYZ i).1 (hf i) Function.injective_id, (hYZ i).2⟩⟩
  · simpa [supportCardRV_comp_inj_map p (Y i) (hf i)] using hcZ i
  · have hprod : (∏ i : Fin l, supportCardRV p (f i ∘ Y i)) =
        ∏ i : Fin l, supportCardRV p (Y i) :=
      Finset.prod_congr rfl fun i _ ↦ supportCardRV_comp_inj_map p (Y i) (hf i)
    rwa [hprod]

/-- Post-composition by injective maps preserves `predPow`. -/
theorem predPow_comp_inj {Ω α α' β β' : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] {l : ℕ} {p : PMF Ω} {Y : Ω → α} {G : Ω → β}
    (h : predPow l p Y G) {f : α → α'} {g : β → β'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    predPow l p (f ∘ Y) (g ∘ G) := by
  rw [predPow_def] at h ⊢
  exact predProd_comp_inj h (fun _ ↦ hf) hg

/-- Post-composition by injective maps preserves `predGesqrt`. -/
theorem predGesqrt_comp_inj {Ω α α' β β' : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] {p : PMF Ω} {Y : Ω → α} {G : Ω → β} (h : predGesqrt p Y G)
    {f : α → α'} {g : β → β'} (hf : Function.Injective f) (hg : Function.Injective g) :
    predGesqrt p (f ∘ Y) (g ∘ G) := by
  rw [predGesqrt_def] at h ⊢
  rcases h with ⟨W, U, V, Z, hW, hU, hV, hZ, hYZ, hWu, hWZ, hGU, hUZW, hZWU, hZV, hUZV⟩
  refine ⟨W, U, V, Z, ?_, ?_, ?_, ?_, predUnifEq_comp_inj hYZ hf Function.injective_id,
    hWu, hWZ, predUnifEq_comp_inj hGU hg Function.injective_id, hUZW, hZWU, hZV, hUZV⟩
  · simpa [supportCardRV_comp_inj_map p G hg] using hW
  · simpa [supportCardRV_comp_inj_map p G hg] using hU
  · simpa [supportCardRV_comp_inj_map p Y hf] using hV
  · simpa [supportCardRV_comp_inj_map p Y hf] using hZ

/-- Post-composition by injective maps preserves `predLe`. -/
theorem predLe_comp_inj {Ω α α' β β' : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] {p : PMF Ω} {Y : Ω → α} {Z : Ω → β} (h : predLe p Y Z)
    {f : α → α'} {g : β → β'} (hf : Function.Injective f) (hg : Function.Injective g) :
    predLe p (f ∘ Y) (g ∘ Z) := by
  rw [predLe_def] at h ⊢
  rcases h with ⟨U, hcU, hprod, hge⟩
  refine ⟨U, ?_, ?_, predGesqrt_comp_inj hge hg Function.injective_id⟩
  · simpa [supportCardRV_comp_inj_map p Y hf, supportCardRV_comp_inj_map p Z hg] using hcU
  · have hsumInj : ∀ i : Fin 2, Function.Injective
        (fun x : α ⊕ β ↦ match x with | Sum.inl a => Sum.inl (f a) | Sum.inr b => Sum.inr (g b)) :=
      fun _ x₁ x₂ hx ↦ by cases x₁ <;> cases x₂ <;> simp_all [hf.eq_iff, hg.eq_iff]
    have hp := predProd_comp_inj hprod hsumInj Function.injective_id
    have heq : (fun i : Fin 2 ↦ (fun x ↦ match x with
          | Sum.inl a => Sum.inl (f a)
          | Sum.inr b => Sum.inr (g b)) ∘
          if i.1 = 0 then Sum.inl ∘ Y else Sum.inr ∘ Z) =
        fun i : Fin 2 ↦ if i.1 = 0 then Sum.inl ∘ (f ∘ Y) else Sum.inr ∘ (g ∘ Z) := by
      ext i ω
      fin_cases i <;> rfl
    rwa [heq] at hp

/-- Pullback of `predUnif` along a measure-preserving map `π`. -/
theorem predUnif_comp_map {Ω Ω' α : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α]
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {X : Ω → α} (h : predUnif p X) :
    predUnif p' (X ∘ π) := by
  rw [predUnif_def] at h ⊢
  rcases h with ⟨U₁, U₂, hc1, hc2, ht⟩
  let e : Fin (Fintype.card Ω) → Fin (Fintype.card Ω') := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  refine ⟨e ∘ U₁ ∘ π, e ∘ U₂ ∘ π, ?_, ?_,
    predTriple_comp_inj (predTriple_comp_map hπ ht) Function.injective_id he he⟩
  · simpa [supportCardRV_comp_inj_map p' (U₁ ∘ π) he, supportCardRV_comp_map hπ] using hc1
  · simpa [supportCardRV_comp_inj_map p' (U₂ ∘ π) he, supportCardRV_comp_map hπ] using hc2

/-- Pullback of `predUnifEq` along a measure-preserving map `π`. -/
theorem predUnifEq_comp_map {Ω Ω' α β : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype β]
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {Y : Ω → α} {Z : Ω → β}
    (h : predUnifEq p Y Z) : predUnifEq p' (Y ∘ π) (Z ∘ π) := by
  rw [predUnifEq_def] at h ⊢
  rcases h with ⟨U₁, U₂, U₃, hc1, hc2, hc3, htY, htZ⟩
  let e : Fin (Fintype.card Ω) → Fin (Fintype.card Ω') := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  refine ⟨e ∘ U₁ ∘ π, e ∘ U₂ ∘ π, e ∘ U₃ ∘ π, ?_, ?_, ?_,
    predTriple_comp_inj (predTriple_comp_map hπ htY) Function.injective_id he he,
    predTriple_comp_inj (predTriple_comp_map hπ htZ) Function.injective_id he he⟩
  · simpa [supportCardRV_comp_inj_map p' (U₁ ∘ π) he, supportCardRV_comp_map hπ] using hc1
  · simpa [supportCardRV_comp_inj_map p' (U₂ ∘ π) he, supportCardRV_comp_map hπ] using hc2
  · simpa [supportCardRV_comp_inj_map p' (U₃ ∘ π) he, supportCardRV_comp_map hπ] using hc3

/-- Pullback of `predProd` along a measure-preserving map `π`. -/
theorem predProd_comp_map {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] {l : ℕ}
    {α : Fin l → Type*} [∀ i, Fintype (α i)] {β : Type*} [Fintype β]
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {Y : ∀ i : Fin l, Ω → α i} {G : Ω → β}
    (h : predProd p Y G) : predProd p' (fun i ↦ Y i ∘ π) (G ∘ π) := by
  rw [predProd_def] at h ⊢
  rcases h with ⟨Z, U, hcZ, hcU, hGU, hUZ, hZU, hYZ⟩
  let e : Fin (Fintype.card Ω) → Fin (Fintype.card Ω') := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  have hpiZ : Function.Injective (fun (f : Fin l → Fin (Fintype.card Ω)) (i : Fin l) ↦ e (f i)) :=
    fun f₁ f₂ hf ↦ funext fun i ↦ he (congrFun hf i)
  refine ⟨fun i ↦ e ∘ Z i ∘ π, e ∘ U ∘ π, fun i ↦ ?_, ?_,
    predUnifEq_comp_inj (predUnifEq_comp_map hπ hle hGU) Function.injective_id he, ?_, ?_,
    fun i ↦ ⟨predUnifEq_comp_inj (predUnifEq_comp_map hπ hle (hYZ i).1) Function.injective_id he,
      ?_⟩⟩
  · simpa [supportCardRV_comp_inj_map p' (Z i ∘ π) he, supportCardRV_comp_map hπ] using hcZ i
  · simpa [supportCardRV_comp_inj_map p' (U ∘ π) he, supportCardRV_comp_map hπ] using hcU
  · exact (condEntropyBits_comp_inj_left p' (U ∘ π) _ he).2 <|
      (condEntropyBits_comp_inj_right p' (U ∘ π) (fun ω' i ↦ Z i (π ω')) hpiZ).2 <|
      (condEntropyBits_comp_map_eq_zero hπ U (fun ω i ↦ Z i ω)).2 hUZ
  · exact (condEntropyBits_comp_inj_left p' (fun ω' i ↦ Z i (π ω')) _ hpiZ).2 <|
      (condEntropyBits_comp_inj_right p' (fun ω' i ↦ Z i (π ω')) (U ∘ π) he).2 <|
      (condEntropyBits_comp_map_eq_zero hπ (fun ω i ↦ Z i ω) U).2 hZU
  · have hpiZi : Function.Injective
        (fun (f : Fin i.1 → Fin (Fintype.card Ω)) (j : Fin i.1) ↦ e (f j)) :=
      fun f₁ f₂ hf ↦ funext fun j ↦ he (congrFun hf j)
    rw [mutualInfoBits_def]
    refine (condMutualInfoBits_comp_inj_left p' (Z i ∘ π) _ _ he).2 ?_
    refine (condMutualInfoBits_comp_inj_right p' (Z i ∘ π)
      (fun ω' (j : Fin i.1) ↦ Z ⟨j.1, by omega⟩ (π ω')) _ hpiZi).2 ?_
    rw [← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ (Z i)
      (fun ω (j : Fin i.1) ↦ Z ⟨j.1, by omega⟩ ω)).2 (hYZ i).2

/-- Pullback of `predPow` along a measure-preserving map `π`. -/
theorem predPow_comp_map {Ω Ω' α β : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype β]
    {l : ℕ} {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {Y : Ω → α} {G : Ω → β}
    (h : predPow l p Y G) : predPow l p' (Y ∘ π) (G ∘ π) := by
  rw [predPow_def] at h ⊢
  exact predProd_comp_map hπ hle h

/-- Pullback of `predGesqrt` along a measure-preserving map `π`. -/
theorem predGesqrt_comp_map {Ω Ω' α β : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype β]
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {Y : Ω → α} {G : Ω → β}
    (h : predGesqrt p Y G) : predGesqrt p' (Y ∘ π) (G ∘ π) := by
  rw [predGesqrt_def] at h ⊢
  rcases h with ⟨W, U, V, Z, hW, hU, hV, hZ, hYZ, hWu, hWZ, hGU, hUZW, hZWU, hZV, hUZV⟩
  let e : Fin (Fintype.card Ω) → Fin (Fintype.card Ω') := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  have he2 : Function.Injective (Prod.map e e) := he.prodMap he
  refine ⟨e ∘ W ∘ π, e ∘ U ∘ π, e ∘ V ∘ π, e ∘ Z ∘ π, ?_, ?_, ?_, ?_,
    predUnifEq_comp_inj (predUnifEq_comp_map hπ hle hYZ) Function.injective_id he,
    predUnif_comp_inj (predUnif_comp_map hπ hle hWu) he, ?_,
    predUnifEq_comp_inj (predUnifEq_comp_map hπ hle hGU) Function.injective_id he,
    ?_, ?_, predUnifEq_comp_inj (predUnifEq_comp_map hπ hle hZV) he he, ?_⟩
  · simpa [supportCardRV_comp_inj_map p' (W ∘ π) he, supportCardRV_comp_map hπ] using hW
  · simpa [supportCardRV_comp_inj_map p' (U ∘ π) he, supportCardRV_comp_map hπ] using hU
  · simpa [supportCardRV_comp_inj_map p' (V ∘ π) he, supportCardRV_comp_map hπ] using hV
  · simpa [supportCardRV_comp_inj_map p' (Z ∘ π) he, supportCardRV_comp_map hπ] using hZ
  · rw [mutualInfoBits_def]
    refine (condMutualInfoBits_comp_inj_left p' (W ∘ π) _ _ he).2 ?_
    refine (condMutualInfoBits_comp_inj_right p' (W ∘ π) (Z ∘ π) _ he).2 ?_
    rw [← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ W Z).2 hWZ
  · exact (condEntropyBits_comp_inj_left p' (U ∘ π) _ he).2 <|
      (condEntropyBits_comp_inj_right p' (U ∘ π) (fun ω' ↦ (Z (π ω'), W (π ω'))) he2).2 <|
      (condEntropyBits_comp_map_eq_zero hπ U (fun ω ↦ (Z ω, W ω))).2 hUZW
  · exact (condEntropyBits_comp_inj_left p' (fun ω' ↦ (Z (π ω'), W (π ω'))) _ he2).2 <|
      (condEntropyBits_comp_inj_right p' (fun ω' ↦ (Z (π ω'), W (π ω'))) (U ∘ π) he).2 <|
      (condEntropyBits_comp_map_eq_zero hπ (fun ω ↦ (Z ω, W ω)) U).2 hZWU
  · exact (condEntropyBits_comp_inj_left p' (U ∘ π) _ he).2 <|
      (condEntropyBits_comp_inj_right p' (U ∘ π) (fun ω' ↦ (Z (π ω'), V (π ω'))) he2).2 <|
      (condEntropyBits_comp_map_eq_zero hπ U (fun ω ↦ (Z ω, V ω))).2 hUZV

/-- Pullback of `predLe` along a measure-preserving map `π`. -/
theorem predLe_comp_map {Ω Ω' α β : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype β]
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {Y : Ω → α} {Z : Ω → β}
    (h : predLe p Y Z) : predLe p' (Y ∘ π) (Z ∘ π) := by
  rw [predLe_def] at h ⊢
  rcases h with ⟨U, hcU, hprod, hge⟩
  let e : Fin (Fintype.card Ω) → Fin (Fintype.card Ω') := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  refine ⟨e ∘ U ∘ π, ?_, ?_,
    predGesqrt_comp_inj (predGesqrt_comp_map hπ hle hge) Function.injective_id he⟩
  · simpa [supportCardRV_comp_inj_map p' (U ∘ π) he, supportCardRV_comp_map hπ] using hcU
  · have hp' := predProd_comp_inj (predProd_comp_map hπ hle hprod)
      (fun _ ↦ Function.injective_id) he
    have hfun : (fun i : Fin 2 ↦ id ∘ (if i.1 = 0 then Sum.inl ∘ Y else Sum.inr ∘ Z) ∘ π) =
        fun i : Fin 2 ↦ if i.1 = 0 then Sum.inl ∘ (Y ∘ π) else Sum.inr ∘ (Z ∘ π) := by
      ext i ω'; fin_cases i <;> rfl
    rwa [hfun] at hp'

/-- Pullback of `predUnifK` along a measure-preserving map `π`. -/
theorem predUnifK_comp_map {Ω Ω' α β : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype β]
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {B : Ω → β} {k : ℕ}
    {rk : UnifRatParams k} {rk1 : UnifRatParams (k + 1)} {Y : Ω → α}
    (h : predUnifK p B k rk rk1 Y) : predUnifK p' (B ∘ π) k rk rk1 (Y ∘ π) := by
  rw [predUnifK_def] at h ⊢
  rcases h with ⟨U, V₁, V₂, W₁, W₂, hU, hV1, hV2, hW1, hW2, hUB, hY, hPV1, hPW1, hle1,
    hPV2, hPW2, hle2⟩
  let e : Fin (Fintype.card Ω) → Fin (Fintype.card Ω') := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  refine ⟨e ∘ U ∘ π, e ∘ V₁ ∘ π, e ∘ V₂ ∘ π, e ∘ W₁ ∘ π, e ∘ W₂ ∘ π,
    ?_, ?_, ?_, ?_, ?_,
    predUnifEq_comp_inj (predUnifEq_comp_map hπ hle hUB) he Function.injective_id,
    predUnif_comp_map hπ hle hY,
    predPow_comp_inj (predPow_comp_map hπ hle hPV1) he he,
    predPow_comp_inj (predPow_comp_map hπ hle hPW1) Function.injective_id he,
    predLe_comp_inj (predLe_comp_map hπ hle hle1) he he,
    predPow_comp_inj (predPow_comp_map hπ hle hPV2) he he,
    predPow_comp_inj (predPow_comp_map hπ hle hPW2) Function.injective_id he,
    predLe_comp_inj (predLe_comp_map hπ hle hle2) he he⟩
  · simpa [supportCardRV_comp_inj_map p' (U ∘ π) he, supportCardRV_comp_map hπ] using hU
  · simpa [supportCardRV_comp_inj_map p' (V₁ ∘ π) he, supportCardRV_comp_map hπ] using hV1
  · simpa [supportCardRV_comp_inj_map p' (V₂ ∘ π) he, supportCardRV_comp_map hπ] using hV2
  · simpa [supportCardRV_comp_inj_map p' (W₁ ∘ π) he, supportCardRV_comp_map hπ] using hW1
  · simpa [supportCardRV_comp_inj_map p' (W₂ ∘ π) he, supportCardRV_comp_map hπ] using hW2

/-- Pullback of `predUnifLeK` along a measure-preserving map `π`. -/
theorem predUnifLeK_comp_map {Ω Ω' α β : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype β]
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {B : Ω → β} {k : ℕ}
    {rk1 : UnifRatParams (k + 1)} {Y : Ω → α}
    (h : predUnifLeK p B k rk1 Y) : predUnifLeK p' (B ∘ π) k rk1 (Y ∘ π) := by
  rw [predUnifLeK_def] at h ⊢
  rcases h with ⟨U, V₂, W₂, hU, hV2, hW2, hUB, hY, hPV2, hPW2, hle2⟩
  let e : Fin (Fintype.card Ω) → Fin (Fintype.card Ω') := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  refine ⟨e ∘ U ∘ π, e ∘ V₂ ∘ π, e ∘ W₂ ∘ π, ?_, ?_, ?_,
    predUnifEq_comp_inj (predUnifEq_comp_map hπ hle hUB) he Function.injective_id,
    predUnif_comp_map hπ hle hY,
    predPow_comp_inj (predPow_comp_map hπ hle hPV2) he he,
    predPow_comp_inj (predPow_comp_map hπ hle hPW2) Function.injective_id he,
    predLe_comp_inj (predLe_comp_map hπ hle hle2) he he⟩
  · simpa [supportCardRV_comp_inj_map p' (U ∘ π) he, supportCardRV_comp_map hπ] using hU
  · simpa [supportCardRV_comp_inj_map p' (V₂ ∘ π) he, supportCardRV_comp_map hπ] using hV2
  · simpa [supportCardRV_comp_inj_map p' (W₂ ∘ π) he, supportCardRV_comp_map hπ] using hW2

/-- Pullback of `predCycs` along a measure-preserving map `π`. -/
theorem predCycs_comp_map {Ω Ω' α₁ α₂ β : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α₁]
    [Fintype α₂] [Fintype β] {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω') {B : Ω → β} {X₁ : Ω → α₁} {X₂ : Ω → α₂}
    (h : predCycs p B X₁ X₂) : predCycs p' (B ∘ π) (X₁ ∘ π) (X₂ ∘ π) := by
  rw [predCycs_def] at h ⊢
  rcases h with ⟨U, hU, hX1, hX2, hUk, hi1, hi2, h12U, h21U, hU12⟩
  let e : Fin (Fintype.card Ω) → Fin (Fintype.card Ω') := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  refine ⟨e ∘ U ∘ π, ?_, predUnif_comp_map hπ hle hX1, predUnif_comp_map hπ hle hX2, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [supportCardRV_comp_inj_map p' (U ∘ π) he, supportCardRV_comp_map hπ] using hU
  · have hU' := predUnifK_comp_map hπ hle hUk
    rw [predUnifK_def] at hU' ⊢
    rcases hU' with ⟨U', V₁, V₂, W₁, W₂, cU, cV1, cV2, cW1, cW2, hUB, hUu, h1, h2, h3, h4, h5, h6⟩
    refine ⟨U', V₁, V₂, W₁, W₂, cU, cV1, cV2,
      (by simpa [supportCardRV_comp_inj_map p' (U ∘ π) he] using cW1),
      (by simpa [supportCardRV_comp_inj_map p' (U ∘ π) he] using cW2), hUB,
      predUnif_comp_inj hUu he, h1, predPow_comp_inj h2 he Function.injective_id, h3, h4,
      predPow_comp_inj h5 he Function.injective_id, h6⟩
  · rw [mutualInfoBits_def] at hi1 ⊢
    exact (condMutualInfoBits_comp_inj_right p' (X₁ ∘ π) (U ∘ π) _ he).2 <|
      (condMutualInfoBits_comp_map_eq_zero hπ X₁ U (fun _ ↦ ())).2 hi1
  · rw [mutualInfoBits_def] at hi2 ⊢
    exact (condMutualInfoBits_comp_inj_right p' (X₂ ∘ π) (U ∘ π) _ he).2 <|
      (condMutualInfoBits_comp_map_eq_zero hπ X₂ U (fun _ ↦ ())).2 hi2
  · exact (condEntropyBits_comp_inj_right p' (X₁ ∘ π) (fun ω' ↦ (X₂ (π ω'), U (π ω')))
      (Function.injective_id.prodMap he)).2 <|
      (condEntropyBits_comp_map_eq_zero hπ X₁ (fun ω ↦ (X₂ ω, U ω))).2 h12U
  · exact (condEntropyBits_comp_inj_right p' (X₂ ∘ π) (fun ω' ↦ (X₁ (π ω'), U (π ω')))
      (Function.injective_id.prodMap he)).2 <|
      (condEntropyBits_comp_map_eq_zero hπ X₂ (fun ω ↦ (X₁ ω, U ω))).2 h21U
  · exact (condEntropyBits_comp_inj_left p' (U ∘ π) _ he).2 <|
      (condEntropyBits_comp_map_eq_zero hπ U (fun ω ↦ (X₁ ω, X₂ ω))).2 hU12

end ProductPullback

/-! ### Section 2: Uniform-to-`Fin` Isomorphism and Basic Witness Lifts -/

section BasicLifts

/-- Pushing `PMF.uniformFintype α` forward along an equivalence yields `PMF.uniformFintype β`. -/
theorem uniformFintype_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro a _ ha
    have hne : b ≠ e a := fun h ↦ ha (e.symm_apply_eq.2 h).symm
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Product of two `PMF.uniformFintype` distributions equals `PMF.uniformFintype (α × β)`. -/
theorem prodPMF_uniformFintype {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] :
    prodPMF (PMF.uniformFintype α) (PMF.uniformFintype β) = PMF.uniformFintype (α × β) := by
  ext z
  rw [prodPMF_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by left; simp)
      (by left; simp)]

/-- Mapping the two coordinates of `prodPMF p₁ p₂` separately commutes with `prodPMF`. -/
theorem prodPMF_map_prod {Ω₁ Ω₂ α β : Type*} (p₁ : PMF Ω₁) (p₂ : PMF Ω₂)
    (f : Ω₁ → α) (g : Ω₂ → β) :
    (prodPMF p₁ p₂).map (fun z ↦ (f z.1, g z.2)) = prodPMF (p₁.map f) (p₂.map g) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.map_apply, prodPMF_apply]
  have h1 : prodPMF p₁ p₂ = p₁.bind fun ω₁ ↦ p₂.map fun ω₂ ↦ (ω₁, ω₂) := prodPMF_def p₁ p₂
  rw [← PMF.map_apply (fun z ↦ (f z.1, g z.2)) (prodPMF p₁ p₂) (a, b)]
  rw [h1, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, PMF.bind_apply]
  have hf : ∀ ω₁, (p₂.map fun ω₂ ↦ (f ω₁, g ω₂)) (a, b) =
      (if a = f ω₁ then p₂.map g b else 0) := fun ω₁ ↦ by
    rw [PMF.map_apply]
    by_cases ha : a = f ω₁
    · rw [ite_eq_left ha, PMF.map_apply]
      refine tsum_congr fun ω₂ ↦ ?_
      by_cases hb : b = g ω₂
      · have hpair : (a, b) = (f ω₁, g ω₂) := Prod.ext ha hb
        rw [ite_eq_left hpair, ite_eq_left hb]
      · have hpair : (a, b) ≠ (f ω₁, g ω₂) := fun h ↦ hb (congrArg Prod.snd h)
        rw [ite_eq_right hpair, ite_eq_right hb]
    · rw [ite_eq_right ha]
      have hne : ∀ ω₂, (a, b) ≠ (f ω₁, g ω₂) := fun ω₂ h ↦ ha (congrArg Prod.fst h)
      simp [hne]
  simp_rw [hf]
  rw [PMF.map_apply f p₁ a, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω₁ ↦ ?_
  by_cases ha : a = f ω₁
  · rw [ite_eq_left ha, ite_eq_left ha]
  · rw [ite_eq_right ha, ite_eq_right ha, mul_zero, zero_mul]

/-- A pair `(X, Y)` whose joint law is `PMF.uniformFintype (α × β)` has zero mutual info. -/
theorem mutualInfoBits_uniform_prod_equiv {Ω α β : Type*} [Fintype α]
    [Nonempty α] [Fintype β] [Nonempty β] {p : PMF Ω} {X : Ω → α} {Y : Ω → β}
    (h : p.map (fun ω ↦ (X ω, Y ω)) = PMF.uniformFintype (α × β)) :
    mutualInfoBits p X Y = 0 := by
  rw [mutualInfoBits_eq_zero_iff, h]
  intro a b
  have hX : p.map X = PMF.uniformFintype α := by
    have : p.map X = (p.map fun ω ↦ (X ω, Y ω)).map Prod.fst := by rw [PMF.map_comp]; rfl
    rw [this, h, ← prodPMF_uniformFintype (α := α) (β := β), prodPMF_map_fst]
  have hY : p.map Y = PMF.uniformFintype β := by
    have : p.map Y = (p.map fun ω ↦ (X ω, Y ω)).map Prod.snd := by rw [PMF.map_comp]; rfl
    rw [this, h, ← prodPMF_uniformFintype (α := α) (β := β), prodPMF_map_snd]
  rw [hX, hY, PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by left; simp) (by left; simp)]

/-- Canonical bijection between the support of a uniform discrete variable and `Fin k`. -/
theorem exists_uniform_fin_equiv {Ω α : Type*} [Fintype Ω] {p : PMF Ω} {X : Ω → α}
    (hX : IsUniformOnSupport p X) :
    let k := supportCardRV p X
    ∃ (φ : α → Fin k) (ψ : Fin k → α),
      (∀ ω ∈ p.support, ψ (φ (X ω)) = X ω) ∧
      (∀ j : Fin k, p.map (φ ∘ X) j = (k : ℝ≥0∞)⁻¹) := by
  classical
  let k := supportCardRV p X
  have hk : 0 < k := supportCardRV_pos p X
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk
  let S := @Finset.image Ω α (Classical.decEq α) X
    (@Finset.filter Ω (fun ω ↦ p ω ≠ 0) (fun ω ↦ Classical.propDecidable _) Finset.univ)
  have hSc : S.card = k := rfl
  let eS : S ≃ Fin k := S.equivFin.trans (Fin.castOrderIso hSc).toEquiv
  let φ : α → Fin k := fun a ↦ if ha : a ∈ S then eS ⟨a, ha⟩ else ⟨0, hk⟩
  let ψ : Fin k → α := fun j ↦ (eS.symm j).1
  refine ⟨φ, ψ, fun ω hω ↦ ?_, fun j ↦ ?_⟩
  · have hmem : X ω ∈ S := by
      rw [@Finset.mem_image _ α (Classical.decEq α)]
      refine ⟨ω, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (p.mem_support_iff ω).1 hω
    dsimp only [φ, ψ]
    rw [dite_eq_left hmem, eS.symm_apply_apply]
  · have hψmem : ψ j ∈ S := (eS.symm j).2
    have hψnz : p.map X (ψ j) ≠ 0 := by
      rw [@Finset.mem_image _ α (Classical.decEq α)] at hψmem
      obtain ⟨ω, hω, hωx⟩ := hψmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hsupp : ω ∈ p.support := (p.mem_support_iff ω).2 hω
      rw [← hωx, ← (p.map X).mem_support_iff, PMF.mem_support_map_iff]
      exact ⟨ω, hsupp, rfl⟩
    have hvalR := isUniformOnSupport_const_value hX hψnz
    have hvalE : p.map X (ψ j) = (k : ℝ≥0∞)⁻¹ := by
      refine (ENNReal.toReal_eq_toReal_iff' ((p.map X).apply_ne_top _)
        (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hk.ne'))).1 ?_
      rw [hvalR, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    rw [← hvalE, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : p ω = 0
    · simp [hω]
    · have hmem : X ω ∈ S := by
        rw [@Finset.mem_image _ α (Classical.decEq α)]
        refine ⟨ω, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hω
      have heq_iff : j = (φ ∘ X) ω ↔ ψ j = X ω := by
        dsimp only [Function.comp_apply, φ, ψ]
        rw [dite_eq_left hmem]
        constructor
        · intro hj; rw [hj, eS.symm_apply_apply]
        · intro hx; exact (eS.apply_symm_apply j).symm.trans (congrArg eS (Subtype.ext hx))
      by_cases hj : j = (φ ∘ X) ω
      · have hx := heq_iff.1 hj
        rw [ite_eq_left hj, ite_eq_left hx]
      · have hx : ψ j ≠ X ω := fun h ↦ hj (heq_iff.2 h)
        rw [ite_eq_right hj, ite_eq_right hx]

/-- Replacing the first coordinate of `predTriple` by an equivalent variable preserves it. -/
theorem predTriple_of_func_equiv {Ω α α' α₂ α₃ : Type*} [Fintype α] [Fintype α']
    [Fintype α₂] [Fintype α₃] {p : PMF Ω} {X : Ω → α} {X' : Ω → α'}
    {U₁ : Ω → α₂} {U₂ : Ω → α₃}
    (h1 : condEntropyBits p X' X = 0) (h2 : condEntropyBits p X X' = 0)
    (ht : predTriple p X' U₁ U₂) : predTriple p X U₁ U₂ := by
  rw [predTriple_def] at ht ⊢
  rcases ht with ⟨a1, a2, a3, b12, b13, b23⟩
  obtain ⟨φ, hφ⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X' X).1 h1
  obtain ⟨ψ, hψ⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X X').1 h2
  obtain ⟨g1, hg1⟩ := (condEntropyBits_eq_zero_iff_exists_fun p X' (fun ω ↦ (U₁ ω, U₂ ω))).1 a1
  obtain ⟨g2, hg2⟩ := (condEntropyBits_eq_zero_iff_exists_fun p U₁ (fun ω ↦ (X' ω, U₂ ω))).1 a2
  obtain ⟨g3, hg3⟩ := (condEntropyBits_eq_zero_iff_exists_fun p U₂ (fun ω ↦ (X' ω, U₁ ω))).1 a3
  refine ⟨(condEntropyBits_eq_zero_iff_exists_fun p X _).2
      ⟨fun z ↦ ψ (g1 z), fun ω hω ↦ by rw [hψ ω hω, hg1 ω hω]⟩,
    (condEntropyBits_eq_zero_iff_exists_fun p U₁ _).2
      ⟨fun (x, u) ↦ g2 (φ x, u), fun ω hω ↦ by rw [hg2 ω hω, hφ ω hω]⟩,
    (condEntropyBits_eq_zero_iff_exists_fun p U₂ _).2
      ⟨fun (x, u) ↦ g3 (φ x, u), fun ω hω ↦ by rw [hg3 ω hω, hφ ω hω]⟩,
    ?_, ?_, b23⟩
  · rw [mutualInfoBits_def, condMutualInfoBits_congr_func_left h2 h1, ← mutualInfoBits_def]
    exact b12
  · rw [mutualInfoBits_def, condMutualInfoBits_congr_func_left h2 h1, ← mutualInfoBits_def]
    exact b13

private lemma predTriple_fin_add {Ω : Type*} {p : PMF Ω} {k : ℕ} [NeZero k]
    {Y Z : Ω → Fin k}
    (hYZ : p.map (fun ω ↦ (Y ω, Z ω)) = PMF.uniformFintype (Fin k × Fin k)) :
    predTriple p Y Z (fun ω ↦ Y ω + Z ω) := by
  let S : Ω → Fin k := fun ω ↦ Y ω + Z ω
  have h1 : condEntropyBits p Y (fun ω ↦ (Z ω, S ω)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p Y _).2
      ⟨fun (z, s) ↦ s - z, fun ω _ ↦ by dsimp [S]; exact (add_sub_cancel_right _ _).symm⟩
  have h2 : condEntropyBits p Z (fun ω ↦ (Y ω, S ω)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p Z _).2
      ⟨fun (y, s) ↦ s - y, fun ω _ ↦ by dsimp [S]; exact (add_sub_cancel_left _ _).symm⟩
  have h3 : condEntropyBits p S (fun ω ↦ (Y ω, Z ω)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p S _).2
      ⟨fun (y, z) ↦ y + z, fun _ _ ↦ rfl⟩
  let eYS : (Fin k × Fin k) ≃ (Fin k × Fin k) :=
    { toFun := fun (y, z) ↦ (y, y + z)
      invFun := fun (y, s) ↦ (y, s - y)
      left_inv := fun (y, z) ↦ Prod.ext rfl (add_sub_cancel_left y z)
      right_inv := fun (y, s) ↦ Prod.ext rfl (add_sub_cancel y s) }
  let eZS : (Fin k × Fin k) ≃ (Fin k × Fin k) :=
    { toFun := fun (y, z) ↦ (z, y + z)
      invFun := fun (z, s) ↦ (s - z, z)
      left_inv := fun (y, z) ↦ Prod.ext (add_sub_cancel_right y z) rfl
      right_inv := fun (z, s) ↦ Prod.ext rfl (sub_add_cancel s z) }
  have hi12 : mutualInfoBits p Y Z = 0 := mutualInfoBits_uniform_prod_equiv hYZ
  have hi13 : mutualInfoBits p Y S = 0 := by
    refine mutualInfoBits_uniform_prod_equiv ?_
    rw [show (fun ω ↦ (Y ω, S ω)) = eYS ∘ (fun ω ↦ (Y ω, Z ω)) from rfl,
      ← PMF.map_comp, hYZ, uniformFintype_map_equiv]
  have hi23 : mutualInfoBits p Z S = 0 := by
    refine mutualInfoBits_uniform_prod_equiv ?_
    rw [show (fun ω ↦ (Z ω, S ω)) = eZS ∘ (fun ω ↦ (Y ω, Z ω)) from rfl,
      ← PMF.map_comp, hYZ, uniformFintype_map_equiv]
  rw [predTriple_def]
  exact ⟨h1, h2, h3, hi12, hi13, hi23⟩

/-- `k ≤ card (Ω × Fin k)` when `Ω` supports a `PMF`. -/
theorem card_prod_fin_ge {Ω : Type*} [Fintype Ω] (p : PMF Ω) (k : ℕ) :
    k ≤ Fintype.card (Ω × Fin k) := by
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  have hω : 0 < Fintype.card Ω := Fintype.card_pos_iff.2 ⟨ω₀⟩
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.le_mul_of_pos_left k hω

/-- Witness lift for `predUnif`: any uniform variable on `(Ω, p)` satisfies `predUnif` on
`Ω × Fin k`. -/
theorem predUnif_lift {Ω α : Type*} [Fintype Ω] [Fintype α] {p : PMF Ω} {X : Ω → α}
    (hX : IsUniformOnSupport p X) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predUnif (prodPMF p (PMF.uniformFintype Aux)) (X ∘ Prod.fst) := by
  obtain ⟨φ, ψ, hψ, hφm⟩ := exists_uniform_fin_equiv hX
  let k := supportCardRV p X
  have hk : 0 < k := supportCardRV_pos p X
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk
  let _ : NeZero k := ⟨hk.ne'⟩
  let q := PMF.uniformFintype (Fin k)
  let p' := prodPMF p q
  have hle : k ≤ Fintype.card (Ω × Fin k) := card_prod_fin_ge p k
  let e : Fin k → Fin (Fintype.card (Ω × Fin k)) := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  let X' : Ω × Fin k → Fin k := fun z ↦ φ (X z.1)
  let T : Ω × Fin k → Fin k := Prod.snd
  have hpm : p.map (φ ∘ X) = q := PMF.ext fun j ↦ by
    rw [hφm j]; dsimp only [q]; rw [PMF.uniformFintype_apply, Fintype.card_fin]
  have hXT : p'.map (fun z ↦ (X' z, T z)) = PMF.uniformFintype (Fin k × Fin k) := by
    change (prodPMF p q).map (fun z ↦ ((φ ∘ X) z.1, id z.2)) = _
    rw [prodPMF_map_prod, hpm, PMF.map_id, prodPMF_uniformFintype]
  have ht0 := predTriple_fin_add hXT
  have h1 : condEntropyBits p' X' (X ∘ Prod.fst) = 0 := condEntropyBits_comp_self p' φ _
  have h2 : condEntropyBits p' (X ∘ Prod.fst) X' = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p' _ _).2 ⟨ψ, fun z hz ↦ by
      have hz1 : z.1 ∈ p.support := by
        rw [← prodPMF_map_fst p q, PMF.mem_support_map_iff]; exact ⟨z, hz, rfl⟩
      exact (hψ z.1 hz1).symm⟩
  have ht1 := predTriple_of_func_equiv h1 h2 ht0
  have ht2 := predTriple_comp_inj ht1 Function.injective_id he he
  have hcardX : supportCardRV p' (X ∘ Prod.fst) = k :=
    supportCardRV_comp_map (prodPMF_map_fst p q) X
  refine ⟨Fin k, inferInstance, inferInstance, ?_⟩
  rw [predUnif_def]
  refine ⟨e ∘ T, e ∘ (fun z ↦ X' z + T z), ?_, ?_, ht2⟩
  · rw [supportCardRV_comp_inj_map p' T he, hcardX]
    exact (Finset.card_le_univ _).trans (by simp [k])
  · rw [supportCardRV_comp_inj_map p' _ he, hcardX]
    exact (Finset.card_le_univ _).trans (by simp [k])

/-- Witness lift for `predUnifEq`: any two uniform variables of equal support cardinality satisfy
`predUnifEq` on `Ω × Fin k`. -/
theorem predUnifEq_lift {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] {p : PMF Ω}
    {Y : Ω → α} {Z : Ω → β} (hY : IsUniformOnSupport p Y) (hZ : IsUniformOnSupport p Z)
    (heq : supportCardRV p Y = supportCardRV p Z) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predUnifEq (prodPMF p (PMF.uniformFintype Aux)) (Y ∘ Prod.fst) (Z ∘ Prod.fst) := by
  obtain ⟨φY, ψY, hψY, hφYm⟩ := exists_uniform_fin_equiv hY
  obtain ⟨φZ, ψZ, hψZ, hφZm⟩ := exists_uniform_fin_equiv hZ
  let k := supportCardRV p Y
  have hk : 0 < k := supportCardRV_pos p Y
  let _ : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk
  let _ : NeZero k := ⟨hk.ne'⟩
  let q := PMF.uniformFintype (Fin k)
  let p' := prodPMF p q
  have hle : k ≤ Fintype.card (Ω × Fin k) := card_prod_fin_ge p k
  let e : Fin k → Fin (Fintype.card (Ω × Fin k)) := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  let Y' : Ω × Fin k → Fin k := fun z ↦ φY (Y z.1)
  let φZ' : Ω → Fin k := fun ω ↦ Fin.cast heq.symm (φZ (Z ω))
  let Z' : Ω × Fin k → Fin k := fun z ↦ φZ' z.1
  let T : Ω × Fin k → Fin k := Prod.snd
  have hpY : p.map (φY ∘ Y) = q := PMF.ext fun j ↦ by
    rw [hφYm j]; dsimp only [q]; rw [PMF.uniformFintype_apply, Fintype.card_fin]
  have hpZ : p.map φZ' = q := PMF.ext fun j ↦ by
    let eC : Fin (supportCardRV p Z) ≃ Fin k := (Fin.castOrderIso heq.symm).toEquiv
    have h1 : φZ' = eC ∘ (φZ ∘ Z) := rfl
    rw [h1, ← PMF.map_comp, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (eC.symm j)]
    · rw [ite_eq_left (eC.apply_symm_apply j).symm, hφZm]
      dsimp only [q]; rw [PMF.uniformFintype_apply, Fintype.card_fin]; simp [k, heq]
    · intro a _ ha
      have hne : j ≠ eC a := fun h ↦ ha (eC.symm_apply_eq.2 h).symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hYT : p'.map (fun z ↦ (Y' z, T z)) = PMF.uniformFintype (Fin k × Fin k) := by
    change (prodPMF p q).map (fun z ↦ ((φY ∘ Y) z.1, id z.2)) = _
    rw [prodPMF_map_prod, hpY, PMF.map_id, prodPMF_uniformFintype]
  have hZT : p'.map (fun z ↦ (Z' z, T z)) = PMF.uniformFintype (Fin k × Fin k) := by
    change (prodPMF p q).map (fun z ↦ (φZ' z.1, id z.2)) = _
    rw [prodPMF_map_prod, hpZ, PMF.map_id, prodPMF_uniformFintype]
  have htY0 := predTriple_fin_add hYT
  have htZ0 := predTriple_fin_add hZT
  have hy1 : condEntropyBits p' Y' (Y ∘ Prod.fst) = 0 := condEntropyBits_comp_self p' φY _
  have hy2 : condEntropyBits p' (Y ∘ Prod.fst) Y' = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p' _ _).2 ⟨ψY, fun z hz ↦ by
      have hz1 : z.1 ∈ p.support := by
        rw [← prodPMF_map_fst p q, PMF.mem_support_map_iff]; exact ⟨z, hz, rfl⟩
      exact (hψY z.1 hz1).symm⟩
  have hz1 : condEntropyBits p' Z' (Z ∘ Prod.fst) = 0 :=
    condEntropyBits_comp_self p' (Fin.cast heq.symm ∘ φZ) _
  have hz2 : condEntropyBits p' (Z ∘ Prod.fst) Z' = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p' _ _).2
      ⟨fun j ↦ ψZ (Fin.cast heq j), fun z hz ↦ by
        have hz1 : z.1 ∈ p.support := by
          rw [← prodPMF_map_fst p q, PMF.mem_support_map_iff]; exact ⟨z, hz, rfl⟩
        exact (hψZ z.1 hz1).symm⟩
  have htY := predTriple_comp_inj (predTriple_of_func_equiv hy1 hy2 htY0)
    Function.injective_id he he
  have htZ := predTriple_comp_inj (predTriple_of_func_equiv hz1 hz2 htZ0)
    Function.injective_id he he
  have hcardY : supportCardRV p' (Y ∘ Prod.fst) = k :=
    supportCardRV_comp_map (prodPMF_map_fst p q) Y
  refine ⟨Fin k, inferInstance, inferInstance, ?_⟩
  rw [predUnifEq_def]
  refine ⟨e ∘ T, e ∘ (fun z ↦ Y' z + T z), e ∘ (fun z ↦ Z' z + T z), ?_, ?_, ?_, htY, htZ⟩
  · rw [supportCardRV_comp_inj_map p' T he, hcardY]
    exact (Finset.card_le_univ _).trans (by simp [k])
  · rw [supportCardRV_comp_inj_map p' _ he, hcardY]
    exact (Finset.card_le_univ _).trans (by simp [k])
  · rw [supportCardRV_comp_inj_map p' _ he, hcardY]
    exact (Finset.card_le_univ _).trans (by simp [k])

end BasicLifts

end Papers.arxiv_2408_02550
