module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Ben Green, Freddie Manners,
   Terence Tao, "Marton's Conjecture in abelian groups with bounded torsion", arXiv:2404.02244,
   https://arxiv.org/abs/2404.02244v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Discrete Shannon Entropy, Conditional Entropy, and Mutual Information

Core information-theoretic definitions and calculus for finitely supported probability mass
functions (`PMF`) and discrete random variables on probability spaces `(Ω, P)`, bridging
arbitrary target types (such as arbitrary abelian groups without finiteness assumptions)
to `InformationTheory.shannonEntropyReal`, `InformationTheory.condEntropyRVReal`, and
`InformationTheory.condMutualInfoRVReal`.

## Main declarations
- `Papers.arxiv_2404_02244.IsFinSupp`: finite-support predicate on `PMF α`.
- `Papers.arxiv_2404_02244.entropyPMF`: Shannon entropy $\mathbf{H}[p]$ of a finitely supported
  probability mass function.
- `Papers.arxiv_2404_02244.entropyRV`, `Papers.arxiv_2404_02244.condEntropyRV`,
  `Papers.arxiv_2404_02244.mutualInfoRV`, `Papers.arxiv_2404_02244.condMutualInfoRV`:
  entropy, conditional entropy, mutual information, and conditional mutual information of discrete
  random variables.
- `Papers.arxiv_2404_02244.condMutualInfoRV_nonneg_of_isFinSupp`: submodularity of Shannon
  entropy.
- `Papers.arxiv_2404_02244.condMutualInfoRV_comp_le_of_isFinSupp`: conditional data processing
  inequality.
- `Papers.arxiv_2404_02244.condEntropyRV_eq_sum_fiber_of_isFinSupp`: fiber decomposition of
  conditional entropy.
- `Papers.arxiv_2404_02244.AreIndepRV`, `Papers.arxiv_2404_02244.AreJointlyIndepRV`,
  `Papers.arxiv_2404_02244.prodFinsetPMF`: independence and canonical product spaces.

## Source correspondence
- `main.tex` (`\label{notation-sec}`, `\eqref{chain-rule}`,
  `\eqref{chain-rule'}`, `\eqref{cond-form-mutual}`, `\eqref{nonneg-cond}`).

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_02244

section FinSupp

variable {α β : Type*}

/-- A probability mass function `p : PMF α` has finite support. -/
abbrev IsFinSupp (p : PMF α) : Prop := p.support.Finite

/-- Definitional unfolding of `IsFinSupp`. -/
lemma isFinSupp_def (p : PMF α) : IsFinSupp p ↔ p.support.Finite := Iff.rfl

/-- Every `PMF` on a `Finite` type has finite support. -/
lemma isFinSupp_of_finite [Finite α] (p : PMF α) : IsFinSupp p := Set.toFinite _

/-- A point mass `PMF.pure a` has finite support. -/
lemma isFinSupp_pure (a : α) : IsFinSupp (PMF.pure a) := by
  simp [IsFinSupp]

/-- Pushing forward a finitely supported `PMF` along any function preserves finite support. -/
lemma IsFinSupp.map {p : PMF α} (hp : IsFinSupp p) (f : α → β) : IsFinSupp (p.map f) := by
  rw [IsFinSupp, PMF.support_map]
  exact hp.image f

/-- Binding a finitely supported `PMF` against finitely supported kernels preserves finite
support. -/
lemma IsFinSupp.bind {p : PMF α} (hp : IsFinSupp p) {q : α → PMF β}
    (hq : ∀ a ∈ p.support, IsFinSupp (q a)) : IsFinSupp (p.bind q) := by
  rw [IsFinSupp, PMF.support_bind]
  exact hp.biUnion hq

/-- Product of two finitely supported `PMF`s has finite support. -/
lemma IsFinSupp.prod {p : PMF α} {q : PMF β} (hp : IsFinSupp p) (hq : IsFinSupp q) :
    IsFinSupp (p.prod q) := by
  rw [IsFinSupp, PMF.support_prod]
  exact Set.Finite.prod hp hq

/-- Conditioning a finitely supported `PMF` on an event preserves finite support. -/
lemma IsFinSupp.filter {p : PMF α} (hp : IsFinSupp p) (s : Set α)
    (h : ∃ a ∈ s, a ∈ p.support) : IsFinSupp (p.filter s h) := by
  rw [IsFinSupp, PMF.support_filter]
  exact hp.subset Set.inter_subset_right

end FinSupp

section EntropyPMF

variable {α β : Type*}

/-- Discrete Shannon entropy $\mathbf{H}[p] = \sum_{x \in \mathrm{supp}(p)} -p(x)\log p(x)$ of a
finitely supported probability mass function (totalized to `0` if support is infinite). -/
def entropyPMF (p : PMF α) : ℝ :=
  @dite ℝ (IsFinSupp p) (Classical.propDecidable _)
    (fun hp ↦ ∑ x ∈ hp.toFinset, Real.negMulLog (p x).toReal)
    (fun _ ↦ 0)

/-- Definitional unfolding of `entropyPMF`. -/
theorem entropyPMF_def (p : PMF α) :
    entropyPMF p =
      @dite ℝ (IsFinSupp p) (Classical.propDecidable _)
        (fun hp ↦ ∑ x ∈ hp.toFinset, Real.negMulLog (p x).toReal)
        (fun _ ↦ 0) :=
  rfl

/-- Definitional unfolding of `entropyPMF` when `hp : IsFinSupp p`. -/
lemma entropyPMF_eq_sum {p : PMF α} (hp : IsFinSupp p) :
    entropyPMF p = ∑ x ∈ hp.toFinset, Real.negMulLog (p x).toReal := by
  classical
  simp [entropyPMF, hp]

/-- `entropyPMF p` equals the sum over any `Finset` containing `p.support`. -/
theorem entropyPMF_eq_sum_of_subset {p : PMF α} {s : Finset α}
    (hsub : p.support ⊆ (s : Set α)) :
    entropyPMF p = ∑ x ∈ s, Real.negMulLog (p x).toReal := by
  classical
  have hp : IsFinSupp p := s.finite_toSet.subset hsub
  rw [entropyPMF_eq_sum hp]
  refine Finset.sum_subset (fun x hx ↦ hsub (hp.mem_toFinset.mp hx)) fun x _ hxs ↦ ?_
  have hx0 : p x = 0 := (p.apply_eq_zero_iff x).mpr fun hxp ↦ hxs (hp.mem_toFinset.mpr hxp)
  simp [hx0]

/-- On a `Fintype`, `entropyPMF p` agrees with `InformationTheory.pmfShannonEntropyReal p`. -/
theorem entropyPMF_eq_pmfShannonEntropyReal [Fintype α] (p : PMF α) :
    entropyPMF p = InformationTheory.pmfShannonEntropyReal p := by
  rw [entropyPMF_eq_sum_of_subset (s := Finset.univ) (by simp),
    InformationTheory.pmfShannonEntropyReal_def]

/-- Discrete Shannon entropy `entropyPMF p` is always nonnegative. -/
theorem entropyPMF_nonneg (p : PMF α) : 0 ≤ entropyPMF p := by
  classical
  by_cases hp : IsFinSupp p
  · rw [entropyPMF_eq_sum hp]
    refine Finset.sum_nonneg fun x _ ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
    exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
  · simp [entropyPMF, hp]

/-- Entropy of a point mass `PMF.pure a` vanishes. -/
@[simp] theorem entropyPMF_pure (a : α) : entropyPMF (PMF.pure a) = 0 := by
  rw [entropyPMF_eq_sum_of_subset (s := {a}) (by simp), Finset.sum_singleton]
  simp [PMF.pure_apply]

/-- Pushing forward along a map injective on `p.support` preserves `entropyPMF`. -/
theorem entropyPMF_map_of_injOn {p : PMF α} (hp : IsFinSupp p) {f : α → β}
    (hinj : Set.InjOn f p.support) : entropyPMF (p.map f) = entropyPMF p := by
  classical
  let s : Finset α := hp.toFinset
  have hs : ∀ x : α, x ∈ s ↔ x ∈ p.support := fun x ↦ hp.mem_toFinset
  have hsub : (p.map f).support ⊆ (s.image f : Set β) := by
    rw [PMF.support_map, Finset.coe_image]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, (hs x).2 hx, rfl⟩
  rw [entropyPMF_eq_sum_of_subset hsub, entropyPMF_eq_sum hp]
  rw [Finset.sum_image fun x hx y hy hxy ↦ hinj ((hs x).1 hx) ((hs y).1 hy) hxy]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hmap : (p.map f) (f x) = p x := by
    rw [PMF.map_apply, tsum_eq_single x]
    · simp
    · intro a hax
      by_cases ha : a ∈ p.support
      · have hfa : f x ≠ f a := fun h ↦ hax (hinj ((hs x).1 hx) ha h).symm
        simp [hfa]
      · simp [(p.apply_eq_zero_iff a).mpr ha]
  rw [hmap]

private noncomputable def restrictSubPMF {p : PMF α} {s : Finset α}
    (hsub : p.support ⊆ (s : Set α)) : PMF s :=
  PMF.ofFintype (fun z : s ↦ p z.1) (by
    rw [Finset.sum_coe_sort s fun x ↦ p x,
      ← tsum_eq_sum (s := s) (L := .unconditional _) (fun x hx ↦
        (p.apply_eq_zero_iff x).mpr fun hmem ↦ hx (hsub hmem)), p.tsum_coe])

private lemma entropyPMF_eq_restrictSubPMF {p : PMF α} {s : Finset α}
    (hsub : p.support ⊆ (s : Set α)) :
    entropyPMF p = InformationTheory.pmfShannonEntropyReal (restrictSubPMF hsub) := by
  rw [entropyPMF_eq_sum_of_subset hsub, InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.sum_coe_sort s fun x ↦ Real.negMulLog (p x).toReal]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp [restrictSubPMF]

/-- Pushing forward along any function cannot increase `entropyPMF`. -/
theorem entropyPMF_map_le {p : PMF α} (hp : IsFinSupp p) (f : α → β) :
    entropyPMF (p.map f) ≤ entropyPMF p := by
  classical
  let s : Finset α := hp.toFinset
  let t : Finset β := s.image f
  have hsub_s : p.support ⊆ (s : Set α) := fun x hx ↦ hp.mem_toFinset.mpr hx
  have hsub_t : (p.map f).support ⊆ (t : Set β) := by
    rw [PMF.support_map, Finset.coe_image]
    exact Set.image_mono hsub_s
  let fST : s → t := fun z ↦ ⟨f z.1, Finset.mem_image_of_mem f z.2⟩
  have hmap_eq : (restrictSubPMF hsub_s).map fST = restrictSubPMF hsub_t := by
    refine PMF.ext fun y ↦ ?_
    simp only [PMF.map_apply, restrictSubPMF, PMF.ofFintype_apply]
    have hiff : ∀ z : s, (y = fST z) ↔ (y.1 = f z.1) := fun z ↦ Subtype.ext_iff
    simp_rw [hiff]
    rw [tsum_fintype, Finset.sum_coe_sort s fun a ↦ if y.1 = f a then p a else 0,
      tsum_eq_sum (s := s) (L := .unconditional _) (fun a ha ↦ by
        have ha0 : p a = 0 := (p.apply_eq_zero_iff a).mpr fun hmem ↦ ha (hsub_s hmem)
        simp [ha0])]
  rw [entropyPMF_eq_restrictSubPMF hsub_s, entropyPMF_eq_restrictSubPMF hsub_t, ← hmap_eq]
  exact InformationTheory.pmfShannonEntropyReal_map_le _ fST

/-- Entropy of a distribution supported on a finite set `s` is at most `Real.log s.card`. -/
theorem entropyPMF_le_log_card {p : PMF α} {s : Finset α}
    (hsub : p.support ⊆ (s : Set α)) : entropyPMF p ≤ Real.log s.card := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hne : Nonempty s := ⟨⟨x₀, hsub hx₀⟩⟩
  rw [entropyPMF_eq_restrictSubPMF hsub]
  simpa [Fintype.card_coe] using
    InformationTheory.pmfShannonEntropyReal_le_log_card (restrictSubPMF hsub)

private lemma sum_toReal_eq_one_of_subset {p : PMF α} {s : Finset α}
    (hsub : p.support ⊆ (s : Set α)) :
    ∑ x ∈ s, (p x).toReal = 1 := by
  have hsum1 : ∑' x : α, (p x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun x ↦ p.apply_ne_top x, p.tsum_coe, ENNReal.toReal_one]
  rw [← hsum1, tsum_eq_sum (s := s) (L := .unconditional _) (fun x hx ↦ by
    have hx0 : p x = 0 := (p.apply_eq_zero_iff x).mpr fun hmem ↦ hx (hsub hmem)
    simp [hx0])]

/-- Entropy of a product `p.prod q` of finitely supported distributions is `H[p] + H[q]`. -/
theorem entropyPMF_prod {p : PMF α} {q : PMF β} (hp : IsFinSupp p) (hq : IsFinSupp q) :
    entropyPMF (p.prod q) = entropyPMF p + entropyPMF q := by
  classical
  have hsub_p : p.support ⊆ (hp.toFinset : Set α) := fun x hx ↦ hp.mem_toFinset.mpr hx
  have hsub_q : q.support ⊆ (hq.toFinset : Set β) := fun y hy ↦ hq.mem_toFinset.mpr hy
  have hsub : (p.prod q).support ⊆
      ((hp.toFinset ×ˢ hq.toFinset : Finset (α × β)) : Set (α × β)) := by
    rw [PMF.support_prod, Finset.coe_product]
    exact Set.prod_mono hsub_p hsub_q
  rw [entropyPMF_eq_sum_of_subset hsub, entropyPMF_eq_sum hp, entropyPMF_eq_sum hq,
    Finset.sum_product]
  have hterm : ∀ x ∈ hp.toFinset, ∀ y ∈ hq.toFinset,
      Real.negMulLog ((p.prod q) (x, y)).toReal =
        (q y).toReal * Real.negMulLog (p x).toReal +
          (p x).toReal * Real.negMulLog (q y).toReal := fun x _ y _ ↦ by
    rw [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
  have hsum_p : ∑ x ∈ hp.toFinset, (p x).toReal = 1 := sum_toReal_eq_one_of_subset hsub_p
  have hsum_q : ∑ y ∈ hq.toFinset, (q y).toReal = 1 := sum_toReal_eq_one_of_subset hsub_q
  calc ∑ x ∈ hp.toFinset, ∑ y ∈ hq.toFinset, Real.negMulLog ((p.prod q) (x, y)).toReal
      = ∑ x ∈ hp.toFinset, ∑ y ∈ hq.toFinset,
          ((q y).toReal * Real.negMulLog (p x).toReal +
            (p x).toReal * Real.negMulLog (q y).toReal) :=
        Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hterm x hx y hy
    _ = (∑ y ∈ hq.toFinset, (q y).toReal) * (∑ x ∈ hp.toFinset, Real.negMulLog (p x).toReal) +
          (∑ x ∈ hp.toFinset, (p x).toReal) * ∑ y ∈ hq.toFinset, Real.negMulLog (q y).toReal := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
    _ = (∑ x ∈ hp.toFinset, Real.negMulLog (p x).toReal) +
          ∑ y ∈ hq.toFinset, Real.negMulLog (q y).toReal := by
        rw [hsum_q, one_mul, hsum_p, one_mul]

end EntropyPMF

section RandomVariables

variable {Ω α β γ δ : Type*}

/-- Shannon entropy $\mathbf{H}[X]$ of a random variable `X : Ω → α` on `(Ω, P)`. -/
def entropyRV (P : PMF Ω) (X : Ω → α) : ℝ := entropyPMF (P.map X)

/-- Definitional unfolding of `entropyRV`. -/
theorem entropyRV_def (P : PMF Ω) (X : Ω → α) :
    entropyRV P X = entropyPMF (P.map X) :=
  rfl

/-- Conditional Shannon entropy $\mathbf{H}[X \mid Y] = \mathbf{H}[X, Y] - \mathbf{H}[Y]$. -/
def condEntropyRV (P : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  entropyRV P (fun ω ↦ (X ω, Y ω)) - entropyRV P Y

/-- Definitional unfolding of `condEntropyRV`. -/
theorem condEntropyRV_def (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyRV P X Y = entropyRV P (fun ω ↦ (X ω, Y ω)) - entropyRV P Y :=
  rfl

/-- Mutual information $\mathbf{I}[X : Y] = \mathbf{H}[X] + \mathbf{H}[Y] - \mathbf{H}[X, Y]$. -/
def mutualInfoRV (P : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  entropyRV P X + entropyRV P Y - entropyRV P (fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `mutualInfoRV`. -/
theorem mutualInfoRV_def (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfoRV P X Y = entropyRV P X + entropyRV P Y - entropyRV P (fun ω ↦ (X ω, Y ω)) :=
  rfl

/-- Conditional mutual information $\mathbf{I}[X : Y \mid Z] =
\mathbf{H}[X \mid Z] + \mathbf{H}[Y \mid Z] - \mathbf{H}[X, Y \mid Z]$. -/
def condMutualInfoRV (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  condEntropyRV P X Z + condEntropyRV P Y Z - condEntropyRV P (fun ω ↦ (X ω, Y ω)) Z

/-- Definitional unfolding of `condMutualInfoRV`. -/
theorem condMutualInfoRV_def (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoRV P X Y Z =
      condEntropyRV P X Z + condEntropyRV P Y Z - condEntropyRV P (fun ω ↦ (X ω, Y ω)) Z :=
  rfl

/-- Nonnegativity of `entropyRV`. -/
theorem entropyRV_nonneg (P : PMF Ω) (X : Ω → α) : 0 ≤ entropyRV P X :=
  entropyPMF_nonneg _

/-- Entropy of a constant random variable vanishes. -/
@[simp] theorem entropyRV_const (P : PMF Ω) (c : α) : entropyRV P (fun _ : Ω ↦ c) = 0 := by
  have hmap : P.map (fun _ : Ω ↦ c) = PMF.pure c := P.map_const c
  rw [entropyRV, hmap, entropyPMF_pure]

/-- Invariance of `entropyRV` under functions injective on `P.support.image X`. -/
theorem entropyRV_comp_of_injOn (P : PMF Ω) (hP : IsFinSupp P) {X : Ω → α} {f : α → β}
    (hinj : Set.InjOn f (X '' P.support)) : entropyRV P (f ∘ X) = entropyRV P X := by
  rw [entropyRV, ← PMF.map_comp, entropyRV]
  refine entropyPMF_map_of_injOn (hP.map X) ?_
  rwa [PMF.support_map]

/-- Data processing inequality for `entropyRV`: $\mathbf{H}[f(X)] \le \mathbf{H}[X]$. -/
theorem entropyRV_comp_le (P : PMF Ω) (hP : IsFinSupp P) (X : Ω → α) (f : α → β) :
    entropyRV P (f ∘ X) ≤ entropyRV P X := by
  rw [entropyRV, ← PMF.map_comp, entropyRV]
  exact entropyPMF_map_le (hP.map X) f

private lemma entropyRV_eq_shannonEntropyRVReal_fintype [Fintype α]
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF Ω) (X : Ω → α) (hX : Measurable X) :
    entropyRV P X = InformationTheory.shannonEntropyRVReal X P.toMeasure := by
  rw [entropyRV, entropyPMF_eq_pmfShannonEntropyReal,
    InformationTheory.shannonEntropyRVReal_def, PMF.toMeasure_map X P hX,
    InformationTheory.shannonEntropyReal_toMeasure]

private def imageFinset {P : PMF Ω} (hP : IsFinSupp P) (X : Ω → α) : Finset α :=
  @Finset.image _ _ (Classical.typeDecidableEq _) X hP.toFinset

private noncomputable def suppRestrict {P : PMF Ω} (hP : IsFinSupp P) (X : Ω → α) (ω : Ω) :
    imageFinset hP X :=
  @dite (imageFinset hP X) (ω ∈ hP.toFinset) (Classical.propDecidable _)
    (fun h ↦ ⟨X ω, (@Finset.mem_image _ _ (Classical.typeDecidableEq _) X _ _).mpr ⟨ω, h, rfl⟩⟩)
    (fun _ ↦ ⟨X P.support_nonempty.choose,
      (@Finset.mem_image _ _ (Classical.typeDecidableEq _) X _ _).mpr
        ⟨P.support_nonempty.choose,
          hP.mem_toFinset.mpr P.support_nonempty.choose_spec, rfl⟩⟩)

private lemma suppRestrict_val_of_mem_support {P : PMF Ω} (hP : IsFinSupp P) (X : Ω → α)
    {ω : Ω} (hω : ω ∈ P.support) : (suppRestrict hP X ω).1 = X ω := by
  classical
  have hmem : ω ∈ hP.toFinset := hP.mem_toFinset.mpr hω
  simp [suppRestrict, hmem]

private lemma map_suppRestrict_val {P : PMF Ω} (hP : IsFinSupp P) (X : Ω → α) :
    (P.map (suppRestrict hP X)).map Subtype.val = P.map X := by
  classical
  refine PMF.ext fun a ↦ ?_
  rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hω : ω ∈ P.support
  · simp [suppRestrict_val_of_mem_support hP X hω]
  · simp [(P.apply_eq_zero_iff ω).mpr hω]

private lemma entropyRV_suppRestrict {P : PMF Ω} (hP : IsFinSupp P) (X : Ω → α) :
    entropyRV P (suppRestrict hP X) = entropyRV P X := by
  rw [entropyRV, entropyRV, ← map_suppRestrict_val hP X]
  exact (entropyPMF_map_of_injOn (hP.map _) Subtype.val_injective.injOn).symm

private lemma entropyRV_prod_suppRestrict {P : PMF Ω} (hP : IsFinSupp P) (X : Ω → α) (Y : Ω → β) :
    entropyRV P (fun ω ↦ (suppRestrict hP X ω, suppRestrict hP Y ω)) =
      entropyRV P (fun ω ↦ (X ω, Y ω)) := by
  classical
  let f : imageFinset hP X × imageFinset hP Y → α × β :=
    Prod.map Subtype.val Subtype.val
  have hf_inj : Function.Injective f :=
    Subtype.val_injective.prodMap Subtype.val_injective
  have hmap : (P.map fun ω ↦ (suppRestrict hP X ω, suppRestrict hP Y ω)).map f =
      P.map fun ω ↦ (X ω, Y ω) := by
    refine PMF.ext fun p ↦ ?_
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : ω ∈ P.support
    · simp [f, suppRestrict_val_of_mem_support hP X hω, suppRestrict_val_of_mem_support hP Y hω]
    · simp [(P.apply_eq_zero_iff ω).mpr hω]
  rw [entropyRV, entropyRV, ← hmap]
  exact (entropyPMF_map_of_injOn (hP.map _) hf_inj.injOn).symm

/-- Nonnegativity of conditional entropy (`\eqref{chain-rule}`). -/
theorem condEntropyRV_nonneg [Finite Ω] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ condEntropyRV P X Y := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : MeasurableSpace Ω := ⊤
  let hP := isFinSupp_of_finite P
  let X' := suppRestrict hP X
  let Y' := suppRestrict hP Y
  let _ : MeasurableSpace (imageFinset hP X) := ⊤
  let _ : MeasurableSpace (imageFinset hP Y) := ⊤
  have hX' : Measurable X' := fun _ _ ↦ trivial
  have hY' : Measurable Y' := fun _ _ ↦ trivial
  rw [condEntropyRV, ← entropyRV_prod_suppRestrict hP X Y, ← entropyRV_suppRestrict hP Y,
    entropyRV_eq_shannonEntropyRVReal_fintype P (fun ω ↦ (X' ω, Y' ω)) (hX'.prodMk hY'),
    entropyRV_eq_shannonEntropyRVReal_fintype P Y' hY',
    InformationTheory.shannonEntropyRVReal_prod_eq_right hX'.aemeasurable hY'.aemeasurable,
    add_sub_cancel_left]
  exact InformationTheory.condEntropyRVReal_nonneg X' Y' P.toMeasure

/-- Chain rule `\eqref{chain-rule}`: $\mathbf{H}[X, Y] = \mathbf{H}[X \mid Y] + \mathbf{H}[Y]$. -/
theorem entropyRV_prod_eq_add_condEntropyRV (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    entropyRV P (fun ω ↦ (X ω, Y ω)) = condEntropyRV P X Y + entropyRV P Y := by
  rw [condEntropyRV]; ring

/-- Conditional chain rule `\eqref{chain-rule'}`:
$\mathbf{H}[X, Y \mid Z] = \mathbf{H}[X \mid Y, Z] + \mathbf{H}[Y \mid Z]$. -/
theorem condEntropyRV_prod_left (P : PMF Ω) (hP : IsFinSupp P) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) :
    condEntropyRV P (fun ω ↦ (X ω, Y ω)) Z =
      condEntropyRV P X (fun ω ↦ (Y ω, Z ω)) + condEntropyRV P Y Z := by
  rw [condEntropyRV, condEntropyRV, condEntropyRV]
  have hassoc : entropyRV P (fun ω ↦ ((X ω, Y ω), Z ω)) =
      entropyRV P (fun ω ↦ (X ω, (Y ω, Z ω))) := by
    have hcomp : (fun ω ↦ ((X ω, Y ω), Z ω)) =
        (Equiv.prodAssoc α β γ).symm ∘ (fun ω ↦ (X ω, (Y ω, Z ω))) := rfl
    rw [hcomp]
    exact entropyRV_comp_of_injOn P hP (Equiv.injective _).injOn
  linarith

/-- Four-entropy identity `\eqref{cond-form-mutual}` for conditional mutual information. -/
theorem condMutualInfoRV_eq_joint (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoRV P X Y Z =
      entropyRV P (fun ω ↦ (X ω, Z ω)) + entropyRV P (fun ω ↦ (Y ω, Z ω)) -
        entropyRV P (fun ω ↦ ((X ω, Y ω), Z ω)) - entropyRV P Z := by
  rw [condMutualInfoRV, condEntropyRV, condEntropyRV, condEntropyRV]; ring

/-- Submodularity of Shannon entropy (`\eqref{nonneg-cond}`): $\mathbf{I}[X : Y \mid Z] \ge 0$. -/
theorem condMutualInfoRV_nonneg [Finite Ω] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ condMutualInfoRV P X Y Z := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : MeasurableSpace Ω := ⊤
  let hP := isFinSupp_of_finite P
  let X' := suppRestrict hP X
  let Y' := suppRestrict hP Y
  let Z' := suppRestrict hP Z
  let _ : MeasurableSpace (imageFinset hP X) := ⊤
  let _ : MeasurableSpace (imageFinset hP Y) := ⊤
  let _ : MeasurableSpace (imageFinset hP Z) := ⊤
  have hX' : Measurable X' := fun _ _ ↦ trivial
  have hY' : Measurable Y' := fun _ _ ↦ trivial
  have hZ' : Measurable Z' := fun _ _ ↦ trivial
  have h1 : condEntropyRV P X Z = InformationTheory.condEntropyRVReal X' Z' P.toMeasure := by
    rw [condEntropyRV, ← entropyRV_prod_suppRestrict hP X Z, ← entropyRV_suppRestrict hP Z,
      entropyRV_eq_shannonEntropyRVReal_fintype P (fun ω ↦ (X' ω, Z' ω)) (hX'.prodMk hZ'),
      entropyRV_eq_shannonEntropyRVReal_fintype P Z' hZ',
      InformationTheory.shannonEntropyRVReal_prod_eq_right hX'.aemeasurable hZ'.aemeasurable,
      add_sub_cancel_left]
  have h2 : condEntropyRV P Y Z = InformationTheory.condEntropyRVReal Y' Z' P.toMeasure := by
    rw [condEntropyRV, ← entropyRV_prod_suppRestrict hP Y Z, ← entropyRV_suppRestrict hP Z,
      entropyRV_eq_shannonEntropyRVReal_fintype P (fun ω ↦ (Y' ω, Z' ω)) (hY'.prodMk hZ'),
      entropyRV_eq_shannonEntropyRVReal_fintype P Z' hZ',
      InformationTheory.shannonEntropyRVReal_prod_eq_right hY'.aemeasurable hZ'.aemeasurable,
      add_sub_cancel_left]
  have h3 : condEntropyRV P (fun ω ↦ (X ω, Y ω)) Z =
      InformationTheory.condEntropyRVReal (fun ω ↦ (X' ω, Y' ω)) Z' P.toMeasure := by
    let f3 : (imageFinset hP X × imageFinset hP Y) × imageFinset hP Z → (α × β) × γ :=
      Prod.map (Prod.map Subtype.val Subtype.val) Subtype.val
    have hf3_inj : Function.Injective f3 :=
      (Subtype.val_injective.prodMap Subtype.val_injective).prodMap Subtype.val_injective
    have hprod3 : entropyRV P (fun ω ↦ ((X' ω, Y' ω), Z' ω)) =
        entropyRV P (fun ω ↦ ((X ω, Y ω), Z ω)) := by
      have hmap : (P.map fun ω ↦ ((X' ω, Y' ω), Z' ω)).map f3 =
          P.map fun ω ↦ ((X ω, Y ω), Z ω) := by
        refine PMF.ext fun p ↦ ?_
        rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases hω : ω ∈ P.support
        · simp [f3, X', Y', Z', suppRestrict_val_of_mem_support hP _ hω]
        · simp [(P.apply_eq_zero_iff ω).mpr hω]
      rw [entropyRV, entropyRV, ← hmap]
      exact (entropyPMF_map_of_injOn (hP.map _) hf3_inj.injOn).symm
    rw [condEntropyRV, ← hprod3, ← entropyRV_suppRestrict hP Z,
      entropyRV_eq_shannonEntropyRVReal_fintype P (fun ω ↦ ((X' ω, Y' ω), Z' ω))
        ((hX'.prodMk hY').prodMk hZ'),
      entropyRV_eq_shannonEntropyRVReal_fintype P Z' hZ',
      InformationTheory.shannonEntropyRVReal_prod_eq_right
        (hX'.prodMk hY').aemeasurable hZ'.aemeasurable,
      add_sub_cancel_left]
  rw [condMutualInfoRV, h1, h2, h3, ← InformationTheory.condMutualInfoRVReal_def]
  exact InformationTheory.condMutualInfoRVReal_nonneg hX'.aemeasurable hY'.aemeasurable
    hZ'.aemeasurable

/-- Symmetry of conditional mutual information in its first two arguments. -/
theorem condMutualInfoRV_comm (P : PMF Ω) (hP : IsFinSupp P) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) :
    condMutualInfoRV P X Y Z = condMutualInfoRV P Y X Z := by
  have hswap : condEntropyRV P (fun ω ↦ (Y ω, X ω)) Z =
      condEntropyRV P (fun ω ↦ (X ω, Y ω)) Z := by
    rw [condEntropyRV, condEntropyRV]
    congr 1
    rw [show (fun ω ↦ ((Y ω, X ω), Z ω)) =
      (Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl γ)) ∘
        (fun ω ↦ ((X ω, Y ω), Z ω)) from rfl]
    exact entropyRV_comp_of_injOn P hP (Equiv.injective _).injOn
  rw [condMutualInfoRV, condMutualInfoRV, hswap]; ring

/-- A deterministic function of the conditioning variable has zero conditional entropy. -/
@[simp] theorem condEntropyRV_comp_self (P : PMF Ω) (hP : IsFinSupp P) (g : β → α) (Y : Ω → β) :
    condEntropyRV P (g ∘ Y) Y = 0 := by
  rw [condEntropyRV, sub_eq_zero]
  rw [show (fun ω ↦ ((g ∘ Y) ω, Y ω)) = (fun y ↦ (g y, y)) ∘ Y from rfl]
  exact entropyRV_comp_of_injOn P hP (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)

/-- Conditioning on a function of `Y` cannot decrease conditional entropy. -/
theorem condEntropyRV_le_comp_right [Finite Ω] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (h : β → γ) :
    condEntropyRV P X Y ≤ condEntropyRV P X (h ∘ Y) := by
  have hP : IsFinSupp P := isFinSupp_of_finite P
  have heq : condEntropyRV P X (fun ω ↦ (Y ω, (h ∘ Y) ω)) = condEntropyRV P X Y := by
    rw [condEntropyRV, condEntropyRV]
    have h1 : entropyRV P (fun ω ↦ (X ω, (Y ω, (h ∘ Y) ω))) =
        entropyRV P (fun ω ↦ (X ω, Y ω)) := by
      rw [show (fun ω ↦ (X ω, (Y ω, (h ∘ Y) ω))) =
        (fun p : α × β ↦ (p.1, (p.2, h p.2))) ∘ (fun ω ↦ (X ω, Y ω)) from rfl]
      exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h' ↦
        Prod.ext (Prod.mk.inj h').1 (Prod.mk.inj (Prod.mk.inj h').2).1
    have h2 : entropyRV P (fun ω ↦ (Y ω, (h ∘ Y) ω)) = entropyRV P Y := by
      rw [show (fun ω ↦ (Y ω, (h ∘ Y) ω)) = (fun y : β ↦ (y, h y)) ∘ Y from rfl]
      exact entropyRV_comp_of_injOn P hP fun _ _ _ _ h' ↦ (Prod.mk.inj h').1
    linarith
  have hsub := condMutualInfoRV_nonneg P X Y (h ∘ Y)
  rw [condMutualInfoRV, condEntropyRV_prod_left P hP] at hsub
  linarith

private lemma condMutualInfoRV_comp_right_le [Finite Ω] (P : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) {ε : Type*} (g : β → ε) :
    condMutualInfoRV P X (g ∘ Y) Z ≤ condMutualInfoRV P X Y Z := by
  have hP : IsFinSupp P := isFinSupp_of_finite P
  have h2 : condMutualInfoRV P X (g ∘ Y) Z =
      condEntropyRV P X Z - condEntropyRV P X (fun ω ↦ ((g ∘ Y) ω, Z ω)) := by
    rw [condMutualInfoRV, condEntropyRV_prod_left P hP]; ring
  have h3 : condMutualInfoRV P X Y Z =
      condEntropyRV P X Z - condEntropyRV P X (fun ω ↦ (Y ω, Z ω)) := by
    rw [condMutualInfoRV, condEntropyRV_prod_left P hP]; ring
  have h4 : condEntropyRV P X (fun ω ↦ (Y ω, Z ω)) ≤
      condEntropyRV P X (fun ω ↦ ((g ∘ Y) ω, Z ω)) := by
    rw [show (fun ω ↦ ((g ∘ Y) ω, Z ω)) =
      (Prod.map g id) ∘ (fun ω ↦ (Y ω, Z ω)) from rfl]
    exact condEntropyRV_le_comp_right P X (fun ω ↦ (Y ω, Z ω)) (Prod.map g id)
  linarith

/-- **Data processing inequality**:
$\mathbf{I}[f(X) : g(Y) \mid Z] \le \mathbf{I}[X : Y \mid Z]$. -/
theorem condMutualInfoRV_comp_le [Finite Ω] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (f : α → δ) {ε : Type*} (g : β → ε) :
    condMutualInfoRV P (f ∘ X) (g ∘ Y) Z ≤ condMutualInfoRV P X Y Z := by
  have hP : IsFinSupp P := isFinSupp_of_finite P
  calc condMutualInfoRV P (f ∘ X) (g ∘ Y) Z
      ≤ condMutualInfoRV P (f ∘ X) Y Z := condMutualInfoRV_comp_right_le P (f ∘ X) Y Z g
    _ = condMutualInfoRV P Y (f ∘ X) Z := condMutualInfoRV_comm P hP (f ∘ X) Y Z
    _ ≤ condMutualInfoRV P Y X Z := condMutualInfoRV_comp_right_le P Y X Z f
    _ = condMutualInfoRV P X Y Z := condMutualInfoRV_comm P hP Y X Z

/-- Fiber decomposition of conditional entropy (`\eqref{chain-rule}`):
$\mathbf{H}[X \mid Y] = \sum_{y \in \mathrm{supp}(p_Y)} p_Y(y) \mathbf{H}[X \mid Y = y]$. -/
theorem condEntropyRV_eq_sum_fiber [Finite Ω] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyRV P X Y =
      ∑ y ∈ ((isFinSupp_of_finite P).map Y).toFinset,
        @dite ℝ (∃ ω ∈ Y ⁻¹' {y}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hy ↦ ((P.map Y) y).toReal * entropyPMF ((P.filter (Y ⁻¹' {y}) hy).map X))
          (fun _ ↦ 0) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let hP := isFinSupp_of_finite P
  let sY := (hP.map Y).toFinset
  let sX := (hP.map X).toFinset
  have hsupp : ∀ y ∈ sY, ∃ ω ∈ Y ⁻¹' {y}, ω ∈ P.support := fun y hy ↦ by
    have hy0 : (P.map Y) y ≠ 0 :=
      ((P.map Y).mem_support_iff y).mp ((hP.map Y).mem_toFinset.mp hy)
    obtain ⟨ω, hω, hYω⟩ := (PMF.mem_support_map_iff Y P y).1
      (((P.map Y).mem_support_iff y).2 hy0)
    exact ⟨ω, hYω, hω⟩
  have hsubXY : (P.map fun ω ↦ (X ω, Y ω)).support ⊆
      ((sX ×ˢ sY : Finset (α × β)) : Set (α × β)) := by
    intro ⟨x, y⟩ hxy
    rw [PMF.mem_support_map_iff] at hxy
    obtain ⟨ω, hω, hωxy⟩ := hxy
    rw [Finset.coe_product, Set.mem_prod]
    refine ⟨(hP.map X).mem_toFinset.mpr
      ((PMF.mem_support_map_iff X P x).2 ⟨ω, hω, congrArg Prod.fst hωxy⟩),
      (hP.map Y).mem_toFinset.mpr
      ((PMF.mem_support_map_iff Y P y).2 ⟨ω, hω, congrArg Prod.snd hωxy⟩)⟩
  rw [condEntropyRV, entropyRV, entropyRV, entropyPMF_eq_sum_of_subset hsubXY,
    entropyPMF_eq_sum (hP.map Y), Finset.sum_product_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy_ne : (P.map Y) y ≠ 0 :=
    ((P.map Y).mem_support_iff y).mp ((hP.map Y).mem_toFinset.mp hy)
  have hy_pos : 0 < ((P.map Y) y).toReal :=
    ENNReal.toReal_pos hy_ne ((P.map Y).apply_ne_top y)
  have hne_y := hsupp y hy
  simp only [hne_y, ↓reduceDIte]
  have hsub_fib : ((P.filter (Y ⁻¹' {y}) hne_y).map X).support ⊆ (sX : Set α) := by
    intro x hx
    rw [PMF.support_map, PMF.support_filter] at hx
    obtain ⟨ω, ⟨_, hω⟩, rfl⟩ := hx
    exact (hP.map X).mem_toFinset.mpr
      ((PMF.mem_support_map_iff X P (X ω)).2 ⟨ω, hω, rfl⟩)
  rw [entropyPMF_eq_sum_of_subset hsub_fib, Finset.mul_sum]
  have hmarg : ((P.map Y) y).toReal =
      ∑ x ∈ sX, ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal := by
    rw [PMF.map_apply, tsum_fintype]
    have hsum_eq : (∑ ω : Ω, if y = Y ω then P ω else 0) =
        ∑ x ∈ sX, ∑ ω : Ω, if (x, y) = (X ω, Y ω) then P ω else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hYω : y = Y ω
      · by_cases hPω : P ω = 0
        · simp [hPω]
        · have hXmem : X ω ∈ sX := (hP.map X).mem_toFinset.mpr
            ((PMF.mem_support_map_iff X P (X ω)).2 ⟨ω, (P.mem_support_iff ω).2 hPω, rfl⟩)
          rw [Finset.sum_eq_single (X ω)]
          · simp [hYω]
          · intro x _ hxX; simp [hxX]
          · intro habs; exact absurd hXmem habs
      · simp [hYω]
    rw [hsum_eq,
      ENNReal.toReal_sum (s := sX) (f := fun x ↦ ∑ ω : Ω, if (x, y) = (X ω, Y ω) then P ω else 0)
        fun _ _ ↦ ENNReal.sum_ne_top.2 fun _ _ ↦ by
          split_ifs
          · exact P.apply_ne_top _
          · simp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> rfl
  have hfib_apply : ∀ x : α,
      (((P.filter (Y ⁻¹' {y}) hne_y).map X) x).toReal =
        ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal / ((P.map Y) y).toReal := fun x ↦ by
    rw [PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (s := Finset.univ)
        (f := fun ω ↦ if x = X ω then (P.filter (Y ⁻¹' {y}) hne_y) ω else 0)
        (fun _ _ ↦ by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · simp)]
    refine Eq.trans ?_ (congrArg (· / ((P.map Y) y).toReal)
      (ENNReal.toReal_sum (s := Finset.univ) fun _ _ ↦ by
        split_ifs
        · exact P.apply_ne_top _
        · simp).symm)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hXω : x = X ω <;> by_cases hYω : y = Y ω
    · subst hXω; subst hYω
      have hmemY : ω ∈ Y ⁻¹' {Y ω} := rfl
      simp only [↓reduceIte, PMF.filter_apply, Set.indicator_of_mem hmemY,
        ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
      congr 1
      refine congrArg (fun u : ℝ≥0∞ ↦ (u.toReal)⁻¹) ?_
      rw [tsum_fintype, PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun b _ ↦ by
        by_cases h : Y b = Y ω
        · simp [h]
        · simp [h, Ne.symm h]
    · have hnotMem : ω ∉ Y ⁻¹' {y} := fun hm ↦ hYω hm.symm
      simp [PMF.filter_apply, Set.indicator_of_notMem hnotMem, hYω]
    · simp [hXω]
    · simp [hXω]
  have hneg : Real.negMulLog ((P.map Y) y).toReal =
      ∑ x ∈ sX, ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal *
        (-Real.log ((P.map Y) y).toReal) := by
    rw [← Finset.sum_mul, ← hmarg, Real.negMulLog]; ring
  rw [hneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hfib_apply x]
  set pxy := ((P.map fun ω ↦ (X ω, Y ω)) (x, y)).toReal
  set py := ((P.map Y) y).toReal
  by_cases hpxy : pxy = 0
  · simp [hpxy]
  · rw [Real.negMulLog, Real.negMulLog, Real.log_div hpxy hy_pos.ne']
    have hpy_ne : py ≠ 0 := hy_pos.ne'
    field_simp; ring

end RandomVariables

section GeneralSupportAndIndep

variable {Ω α β γ δ : Type*}

/-- Equal pushforward distributions yield equal `entropyRV`. -/
lemma entropyRV_eq_of_map_eq {Ω₁ Ω₂ : Type*} {P₁ : PMF Ω₁} {P₂ : PMF Ω₂}
    {X₁ : Ω₁ → α} {X₂ : Ω₂ → α} (h : P₁.map X₁ = P₂.map X₂) :
    entropyRV P₁ X₁ = entropyRV P₂ X₂ := by
  rw [entropyRV, entropyRV, h]

/-- Equal joint pushforward distributions yield equal `condEntropyRV`. -/
lemma condEntropyRV_eq_of_map_eq {Ω₁ Ω₂ : Type*} {P₁ : PMF Ω₁} {P₂ : PMF Ω₂}
    {X₁ : Ω₁ → α} {Y₁ : Ω₁ → β} {X₂ : Ω₂ → α} {Y₂ : Ω₂ → β}
    (h : (P₁.map fun ω ↦ (X₁ ω, Y₁ ω)) = (P₂.map fun ω ↦ (X₂ ω, Y₂ ω))) :
    condEntropyRV P₁ X₁ Y₁ = condEntropyRV P₂ X₂ Y₂ := by
  have hY : P₁.map Y₁ = P₂.map Y₂ := by
    have := congrArg (PMF.map Prod.snd) h
    simpa [PMF.map_comp, Function.comp_def] using this
  rw [condEntropyRV, condEntropyRV, entropyRV_eq_of_map_eq h, entropyRV_eq_of_map_eq hY]

/-- Equal triple pushforward distributions yield equal `condMutualInfoRV`. -/
lemma condMutualInfoRV_eq_of_map_eq {Ω₁ Ω₂ : Type*} {P₁ : PMF Ω₁} {P₂ : PMF Ω₂}
    {X₁ : Ω₁ → α} {Y₁ : Ω₁ → β} {Z₁ : Ω₁ → γ}
    {X₂ : Ω₂ → α} {Y₂ : Ω₂ → β} {Z₂ : Ω₂ → γ}
    (h : (P₁.map fun ω ↦ ((X₁ ω, Y₁ ω), Z₁ ω)) =
      (P₂.map fun ω ↦ ((X₂ ω, Y₂ ω), Z₂ ω))) :
    condMutualInfoRV P₁ X₁ Y₁ Z₁ = condMutualInfoRV P₂ X₂ Y₂ Z₂ := by
  have hXZ : (P₁.map fun ω ↦ (X₁ ω, Z₁ ω)) = (P₂.map fun ω ↦ (X₂ ω, Z₂ ω)) := by
    have := congrArg (PMF.map fun p : (α × β) × γ ↦ (p.1.1, p.2)) h
    simpa [PMF.map_comp, Function.comp_def] using this
  have hYZ : (P₁.map fun ω ↦ (Y₁ ω, Z₁ ω)) = (P₂.map fun ω ↦ (Y₂ ω, Z₂ ω)) := by
    have := congrArg (PMF.map fun p : (α × β) × γ ↦ (p.1.2, p.2)) h
    simpa [PMF.map_comp, Function.comp_def] using this
  have hZ : P₁.map Z₁ = P₂.map Z₂ := by
    have := congrArg (PMF.map Prod.snd) h
    simpa [PMF.map_comp, Function.comp_def] using this
  rw [condMutualInfoRV_eq_joint, condMutualInfoRV_eq_joint,
    entropyRV_eq_of_map_eq hXZ, entropyRV_eq_of_map_eq hYZ,
    entropyRV_eq_of_map_eq h, entropyRV_eq_of_map_eq hZ]

private def suppFinset {P : PMF Ω} (hP : IsFinSupp P) : Finset Ω :=
  hP.toFinset

private lemma mem_suppFinset {P : PMF Ω} (hP : IsFinSupp P) {ω : Ω} :
    ω ∈ suppFinset hP ↔ ω ∈ P.support := by
  classical
  exact hP.mem_toFinset

private noncomputable def restrictPMF {P : PMF Ω} (hP : IsFinSupp P) : PMF (suppFinset hP) :=
  PMF.ofFintype (fun z : suppFinset hP ↦ P z.1) (by
    rw [Finset.sum_coe_sort (suppFinset hP) fun ω ↦ P ω,
      ← tsum_eq_sum (s := suppFinset hP) (L := .unconditional _) (fun ω hω ↦
        (P.apply_eq_zero_iff ω).mpr fun hmem ↦ hω ((mem_suppFinset hP).2 hmem)), P.tsum_coe])

private lemma map_restrictPMF {P : PMF Ω} (hP : IsFinSupp P) (f : Ω → α) :
    (restrictPMF hP).map (f ∘ Subtype.val) = P.map f := by
  classical
  refine PMF.ext fun a ↦ ?_
  simp only [PMF.map_apply, restrictPMF, PMF.ofFintype_apply, Function.comp_apply]
  rw [tsum_fintype,
    Finset.sum_coe_sort (suppFinset hP) fun ω ↦ if a = f ω then P ω else 0,
    ← tsum_eq_sum (s := suppFinset hP) (L := .unconditional _) (fun ω hω ↦ by
      have h0 : P ω = 0 := (P.apply_eq_zero_iff ω).mpr fun hmem ↦ hω ((mem_suppFinset hP).2 hmem)
      simp [h0])]

/-- Nonnegativity of conditional entropy for finitely supported `P`. -/
theorem condEntropyRV_nonneg_of_isFinSupp {P : PMF Ω} (hP : IsFinSupp P)
    (X : Ω → α) (Y : Ω → β) : 0 ≤ condEntropyRV P X Y := by
  have heq : condEntropyRV (restrictPMF hP) (X ∘ Subtype.val) (Y ∘ Subtype.val) =
      condEntropyRV P X Y :=
    condEntropyRV_eq_of_map_eq (map_restrictPMF hP fun ω ↦ (X ω, Y ω))
  rw [← heq]
  exact condEntropyRV_nonneg _ _ _

/-- Submodularity $\mathbf{I}[X : Y \mid Z] \ge 0$ for finitely supported `P`. -/
theorem condMutualInfoRV_nonneg_of_isFinSupp {P : PMF Ω} (hP : IsFinSupp P)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : 0 ≤ condMutualInfoRV P X Y Z := by
  have heq : condMutualInfoRV (restrictPMF hP)
      (X ∘ Subtype.val) (Y ∘ Subtype.val) (Z ∘ Subtype.val) =
      condMutualInfoRV P X Y Z :=
    condMutualInfoRV_eq_of_map_eq (map_restrictPMF hP fun ω ↦ ((X ω, Y ω), Z ω))
  rw [← heq]
  exact condMutualInfoRV_nonneg _ _ _ _

/-- Nonnegativity of mutual information $\mathbf{I}[X : Y] \ge 0$ for finitely supported `P`. -/
theorem mutualInfoRV_nonneg_of_isFinSupp {P : PMF Ω} (hP : IsFinSupp P)
    (X : Ω → α) (Y : Ω → β) : 0 ≤ mutualInfoRV P X Y := by
  have h := condMutualInfoRV_nonneg_of_isFinSupp hP X Y (fun _ : Ω ↦ ())
  rw [condMutualInfoRV_eq_joint] at h
  have h1 : entropyRV P (fun ω ↦ (X ω, ())) = entropyRV P X :=
    entropyRV_comp_of_injOn P hP fun _ _ _ _ h' ↦ (Prod.mk.inj h').1
  have h2 : entropyRV P (fun ω ↦ (Y ω, ())) = entropyRV P Y :=
    entropyRV_comp_of_injOn P hP fun _ _ _ _ h' ↦ (Prod.mk.inj h').1
  have h3 : entropyRV P (fun ω ↦ ((X ω, Y ω), ())) = entropyRV P (fun ω ↦ (X ω, Y ω)) :=
    entropyRV_comp_of_injOn P hP fun _ _ _ _ h' ↦ (Prod.mk.inj h').1
  rw [mutualInfoRV]
  simp only [entropyRV_const, sub_zero, h1, h2, h3] at h
  exact h

/-- Conditioning reduces entropy: $\mathbf{H}[X \mid Y] \le \mathbf{H}[X]$. -/
theorem condEntropyRV_le_entropyRV_of_isFinSupp {P : PMF Ω} (hP : IsFinSupp P)
    (X : Ω → α) (Y : Ω → β) : condEntropyRV P X Y ≤ entropyRV P X := by
  have h := mutualInfoRV_nonneg_of_isFinSupp hP X Y
  rw [condEntropyRV]
  rw [mutualInfoRV] at h
  linarith

/-- Extra conditioning reduces conditional entropy:
$\mathbf{H}[X \mid Y, Z] \le \mathbf{H}[X \mid Z]$. -/
theorem condEntropyRV_prod_right_le_of_isFinSupp {P : PMF Ω} (hP : IsFinSupp P)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropyRV P X (fun ω ↦ (Y ω, Z ω)) ≤ condEntropyRV P X Z := by
  have h := condMutualInfoRV_nonneg_of_isFinSupp hP X Y Z
  rw [condMutualInfoRV, condEntropyRV_prod_left P hP] at h
  linarith

/-- Conditioning on a function of `Y` cannot decrease conditional entropy (for `IsFinSupp P`). -/
theorem condEntropyRV_le_comp_right_of_isFinSupp {P : PMF Ω} (hP : IsFinSupp P)
    (X : Ω → α) (Y : Ω → β) (h : β → γ) :
    condEntropyRV P X Y ≤ condEntropyRV P X (h ∘ Y) := by
  have heq : condEntropyRV (restrictPMF hP) (X ∘ Subtype.val) (Y ∘ Subtype.val) =
      condEntropyRV P X Y :=
    condEntropyRV_eq_of_map_eq (map_restrictPMF hP fun ω ↦ (X ω, Y ω))
  have heq2 : condEntropyRV (restrictPMF hP) (X ∘ Subtype.val) ((h ∘ Y) ∘ Subtype.val) =
      condEntropyRV P X (h ∘ Y) :=
    condEntropyRV_eq_of_map_eq (map_restrictPMF hP fun ω ↦ (X ω, (h ∘ Y) ω))
  rw [← heq, ← heq2]
  exact condEntropyRV_le_comp_right _ _ _ _

/-- Data processing inequality for finitely supported `P`. -/
theorem condMutualInfoRV_comp_le_of_isFinSupp {P : PMF Ω} (hP : IsFinSupp P)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (f : α → δ) {ε : Type*} (g : β → ε) :
    condMutualInfoRV P (f ∘ X) (g ∘ Y) Z ≤ condMutualInfoRV P X Y Z := by
  have heq1 : condMutualInfoRV (restrictPMF hP)
      ((f ∘ X) ∘ Subtype.val) ((g ∘ Y) ∘ Subtype.val) (Z ∘ Subtype.val) =
      condMutualInfoRV P (f ∘ X) (g ∘ Y) Z :=
    condMutualInfoRV_eq_of_map_eq (map_restrictPMF hP fun ω ↦ (((f ∘ X) ω, (g ∘ Y) ω), Z ω))
  have heq2 : condMutualInfoRV (restrictPMF hP)
      (X ∘ Subtype.val) (Y ∘ Subtype.val) (Z ∘ Subtype.val) =
      condMutualInfoRV P X Y Z :=
    condMutualInfoRV_eq_of_map_eq (map_restrictPMF hP fun ω ↦ ((X ω, Y ω), Z ω))
  rw [← heq1, ← heq2]
  exact condMutualInfoRV_comp_le _ _ _ _ f g

/-- Fiber decomposition of conditional entropy for finitely supported `P`. -/
theorem condEntropyRV_eq_sum_fiber_of_isFinSupp {P : PMF Ω} (hP : IsFinSupp P)
    (X : Ω → α) (Y : Ω → β) :
    condEntropyRV P X Y =
      ∑ y ∈ (hP.map Y).toFinset,
        @dite ℝ (∃ ω ∈ Y ⁻¹' {y}, ω ∈ P.support) (Classical.propDecidable _)
          (fun hy ↦ ((P.map Y) y).toReal * entropyPMF ((P.filter (Y ⁻¹' {y}) hy).map X))
          (fun _ ↦ 0) := by
  classical
  have hmapY : (restrictPMF hP).map (Y ∘ Subtype.val) = P.map Y := map_restrictPMF hP Y
  have heq : condEntropyRV (restrictPMF hP) (X ∘ Subtype.val) (Y ∘ Subtype.val) =
      condEntropyRV P X Y :=
    condEntropyRV_eq_of_map_eq (map_restrictPMF hP fun ω ↦ (X ω, Y ω))
  rw [← heq, condEntropyRV_eq_sum_fiber]
  have hfin : ((isFinSupp_of_finite (restrictPMF hP)).map (Y ∘ Subtype.val)).toFinset =
      (hP.map Y).toFinset := by
    ext y; simp [hmapY]
  rw [hfin]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy0 : (P.map Y) y ≠ 0 :=
    ((P.map Y).mem_support_iff y).mp ((hP.map Y).mem_toFinset.mp hy)
  obtain ⟨ω₀, hω₀, hYω₀⟩ := (PMF.mem_support_map_iff Y P y).1 (((P.map Y).mem_support_iff y).2 hy0)
  have hne1 : ∃ z ∈ (Y ∘ Subtype.val) ⁻¹' {y}, z ∈ (restrictPMF hP).support := by
    refine ⟨⟨ω₀, (mem_suppFinset hP).2 hω₀⟩, hYω₀, ?_⟩
    rw [PMF.mem_support_iff]
    simpa [restrictPMF] using (P.mem_support_iff ω₀).1 hω₀
  have hne2 : ∃ ω ∈ Y ⁻¹' {y}, ω ∈ P.support := ⟨ω₀, hYω₀, hω₀⟩
  simp only [hne1, hne2, ↓reduceDIte, hmapY]
  congr 2
  have hfilt_map :
      ((restrictPMF hP).filter ((Y ∘ Subtype.val) ⁻¹' {y}) hne1).map Subtype.val =
        P.filter (Y ⁻¹' {y}) hne2 := by
    refine PMF.ext fun ω ↦ ?_
    rw [PMF.map_apply, tsum_fintype]
    by_cases hmem : ω ∈ P.support
    · let z₀ : suppFinset hP := ⟨ω, (mem_suppFinset hP).2 hmem⟩
      rw [Finset.sum_eq_single z₀]
      · simp only [z₀, ↓reduceIte, PMF.filter_apply]
        by_cases hYω : ω ∈ Y ⁻¹' {y}
        · have hYz : z₀ ∈ (Y ∘ Subtype.val) ⁻¹' {y} := hYω
          rw [Set.indicator_of_mem hYz, Set.indicator_of_mem hYω,
            show (restrictPMF hP) z₀ = P ω from rfl]
          congr 2
          have hcoe : (∑ a : suppFinset hP,
              (Y ∘ Subtype.val ⁻¹' {y}).indicator (⇑(restrictPMF hP)) a) =
              ∑ ω' ∈ suppFinset hP, (Y ⁻¹' {y}).indicator (⇑P) ω' := by
            rw [← Finset.sum_coe_sort (suppFinset hP) fun ω' ↦
              (Y ⁻¹' {y}).indicator (⇑P) ω']
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            by_cases hz : z.1 ∈ Y ⁻¹' {y}
            · have hz' : z ∈ (Y ∘ Subtype.val) ⁻¹' {y} := hz
              rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
              rfl
            · have hz' : z ∉ (Y ∘ Subtype.val) ⁻¹' {y} := hz
              rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
          have hsum : (∑ a : suppFinset hP,
              (Y ∘ Subtype.val ⁻¹' {y}).indicator (⇑(restrictPMF hP)) a) =
              ∑' ω' : Ω, (Y ⁻¹' {y}).indicator (⇑P) ω' := by
            rw [hcoe, ← tsum_eq_sum (s := suppFinset hP) (L := .unconditional _) (fun ω' hω' ↦ by
              have h0 : P ω' = 0 :=
                (P.apply_eq_zero_iff ω').mpr fun hm ↦ hω' ((mem_suppFinset hP).2 hm)
              simp [Set.indicator, h0])]
          rw [tsum_fintype]
          exact hsum
        · have hYz : z₀ ∉ (Y ∘ Subtype.val) ⁻¹' {y} := hYω
          rw [Set.indicator_of_notMem hYz, Set.indicator_of_notMem hYω]
          simp
      · intro z _ hzne
        have hne_val : ω ≠ z.1 := fun hval ↦ hzne (Subtype.ext hval.symm)
        simp [hne_val]
      · intro habs; exact absurd (Finset.mem_univ z₀) habs
    · have h0 : (P.filter (Y ⁻¹' {y}) hne2) ω = 0 :=
        ((P.filter (Y ⁻¹' {y}) hne2).apply_eq_zero_iff ω).mpr (by
          rw [PMF.support_filter]; exact fun h ↦ hmem h.2)
      rw [h0]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hne_val : ω ≠ z.1 := fun hval ↦ hmem ((mem_suppFinset hP).1 (hval ▸ z.2))
      simp [hne_val]
  rw [← hfilt_map, PMF.map_comp]

/-- Two random variables on `(Ω, P)` are independent if their joint law is the product law. -/
def AreIndepRV (P : PMF Ω) (X : Ω → α) (Y : Ω → β) : Prop :=
  (P.map fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y)

/-- Definitional unfolding of `AreIndepRV`. -/
theorem areIndepRV_def (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    AreIndepRV P X Y ↔ (P.map fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
  Iff.rfl

/-- Symmetry of `AreIndepRV`. -/
lemma AreIndepRV.symm {P : PMF Ω} {X : Ω → α} {Y : Ω → β} (h : AreIndepRV P X Y) :
    AreIndepRV P Y X := by
  classical
  rw [AreIndepRV]
  have h1 := congrArg (PMF.map Prod.swap) h
  refine PMF.ext fun ⟨y, x⟩ ↦ ?_
  have h2 := DFunLike.congr_fun h1 (y, x)
  rw [show (fun ω ↦ (Y ω, X ω)) = Prod.swap ∘ (fun ω ↦ (X ω, Y ω)) from rfl, ← PMF.map_comp]
  simp only [PMF.map_apply, PMF.prod_apply] at h2 ⊢
  rw [mul_comm, h2, tsum_eq_single (x, y)]
  · simp
  · intro p hp
    have hne : (y, x) ≠ p.swap := fun heq ↦ hp (Prod.ext (congrArg Prod.snd heq).symm
      (congrArg Prod.fst heq).symm)
    simp [hne]

/-- Applying deterministic maps preserves `AreIndepRV`. -/
lemma AreIndepRV.comp {P : PMF Ω} {X : Ω → α} {Y : Ω → β} (h : AreIndepRV P X Y)
    (f : α → γ) (g : β → δ) : AreIndepRV P (f ∘ X) (g ∘ Y) := by
  classical
  rw [AreIndepRV]
  have h1 := congrArg (PMF.map (Prod.map f g)) h
  refine PMF.ext fun ⟨c, d⟩ ↦ ?_
  have h2 := DFunLike.congr_fun h1 (c, d)
  rw [show (fun ω ↦ ((f ∘ X) ω, (g ∘ Y) ω)) =
    (Prod.map f g) ∘ (fun ω ↦ (X ω, Y ω)) from rfl, ← PMF.map_comp]
  simp only [PMF.map_apply, PMF.prod_apply, Function.comp_apply] at h2 ⊢
  rw [h2]
  have hrhs1 : (∑' ω : Ω, if c = f (X ω) then P ω else 0) =
      ∑' a : α, if c = f a then (P.map X) a else 0 := by
    have := DFunLike.congr_fun (PMF.map_comp (p := P) (f := X) (g := f)) c
    simpa [PMF.map_apply, Function.comp_apply] using this.symm
  have hrhs2 : (∑' ω : Ω, if d = g (Y ω) then P ω else 0) =
      ∑' b : β, if d = g b then (P.map Y) b else 0 := by
    have := DFunLike.congr_fun (PMF.map_comp (p := P) (f := Y) (g := g)) d
    simpa [PMF.map_apply, Function.comp_apply] using this.symm
  rw [hrhs1, hrhs2, ← ENNReal.tsum_mul_left]
  have hrhs3 : (∑' b : β, (∑' a : α, if c = f a then (P.map X) a else 0) *
      if d = g b then (P.map Y) b else 0) =
      ∑' b : β, ∑' a : α, (if c = f a then (P.map X) a else 0) *
        if d = g b then (P.map Y) b else 0 :=
    tsum_congr fun _ ↦ (ENNReal.tsum_mul_right).symm
  rw [hrhs3]
  have hlhs : (∑' p : α × β,
      if (c, d) = Prod.map f g p then
        (∑' i : Ω, if p.1 = X i then P i else 0) * ∑' i : Ω, if p.2 = Y i then P i else 0
      else 0) =
      ∑' a : α, ∑' b : β,
        if (c, d) = Prod.map f g (a, b) then
          (∑' i : Ω, if a = X i then P i else 0) * ∑' i : Ω, if b = Y i then P i else 0
        else 0 :=
    tsum_prod (f := fun (a : α) (b : β) ↦
      if (c, d) = Prod.map f g (a, b) then
        (∑' i : Ω, if a = X i then P i else 0) * ∑' i : Ω, if b = Y i then P i else 0
      else 0)
  have hdec_lhs : (∑' a : α × β,
      @ite ℝ≥0∞ ((c, d) = Prod.map f g a) (Classical.propDecidable _)
        ((∑' a_1 : Ω, if a.1 = X a_1 then P a_1 else 0) *
          ∑' a_1 : Ω, if a.2 = Y a_1 then P a_1 else 0) 0) =
      ∑' p : α × β,
        @ite ℝ≥0∞ ((c, d) = Prod.map f g p) (instDecidableEqProd _ _)
          ((∑' i : Ω, if p.1 = X i then P i else 0) *
            ∑' i : Ω, if p.2 = Y i then P i else 0) 0 :=
    tsum_congr fun p ↦ by split_ifs <;> rfl
  refine hdec_lhs.trans (hlhs.trans (tsum_comm.trans (tsum_congr fun b ↦ tsum_congr fun a ↦ ?_)))
  simp only [PMF.map_apply]
  by_cases ha : c = f a <;> by_cases hb : d = g b <;> simp [Prod.map, ha, hb]

/-- Entropy of a pair of independent finitely supported random variables is additive. -/
theorem AreIndepRV.entropyRV_prod {P : PMF Ω} (hP : IsFinSupp P) {X : Ω → α} {Y : Ω → β}
    (h : AreIndepRV P X Y) :
    entropyRV P (fun ω ↦ (X ω, Y ω)) = entropyRV P X + entropyRV P Y := by
  rw [entropyRV, h, entropyPMF_prod (hP.map X) (hP.map Y), entropyRV, entropyRV]

/-- Mutual information of independent finitely supported random variables vanishes. -/
theorem AreIndepRV.mutualInfoRV_eq_zero {P : PMF Ω} (hP : IsFinSupp P) {X : Ω → α} {Y : Ω → β}
    (h : AreIndepRV P X Y) : mutualInfoRV P X Y = 0 := by
  rw [mutualInfoRV, h.entropyRV_prod hP]; ring

/-- Conditional entropy of independent finitely supported random variables equals marginal
entropy. -/
theorem AreIndepRV.condEntropyRV_eq {P : PMF Ω} (hP : IsFinSupp P) {X : Ω → α} {Y : Ω → β}
    (h : AreIndepRV P X Y) : condEntropyRV P X Y = entropyRV P X := by
  rw [condEntropyRV, h.entropyRV_prod hP]; ring

/-- A finite tuple of random variables `(X i)_{i ∈ ι}` on `(Ω, P)` is jointly independent if its
joint pushforward weights factor as the product of marginal weights. -/
def AreJointlyIndepRV {ι : Type*} [Fintype ι] (P : PMF Ω) (X : ι → Ω → β) : Prop :=
  ∀ f : ι → β, (P.map fun ω i ↦ X i ω) f = ∏ i, (P.map (X i)) (f i)

/-- Definitional unfolding of `AreJointlyIndepRV`. -/
theorem areJointlyIndepRV_def {ι : Type*} [Fintype ι] (P : PMF Ω) (X : ι → Ω → β) :
    AreJointlyIndepRV P X ↔
      ∀ f : ι → β, (P.map fun ω i ↦ X i ω) f = ∏ i, (P.map (X i)) (f i) :=
  Iff.rfl

/-- Reindexing a jointly independent tuple along an equivalence preserves joint independence. -/
lemma AreJointlyIndepRV.reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] {P : PMF Ω}
    {X : ι → Ω → β} (h : AreJointlyIndepRV P X) (e : ι' ≃ ι) :
    AreJointlyIndepRV P (fun j ω ↦ X (e j) ω) := by
  intro g
  let f : ι → β := fun i ↦ g (e.symm i)
  have hf : ∀ j : ι', f (e j) = g j := fun j ↦ by simp [f]
  have hmap : (P.map fun ω j ↦ X (e j) ω) g = (P.map fun ω i ↦ X i ω) f := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    have hiff : g = (fun j ↦ X (e j) ω) ↔ f = (fun i ↦ X i ω) := by
      refine ⟨fun h' ↦ funext fun i ↦ ?_, fun h' ↦ funext fun j ↦ ?_⟩
      · simp [f, congrFun h' (e.symm i)]
      · rw [← hf j]; exact congrFun h' (e j)
    by_cases h1 : g = (fun j ↦ X (e j) ω)
    · simp [h1, hiff.mp h1]
    · have h2 : f ≠ (fun i ↦ X i ω) := fun hf' ↦ h1 (hiff.mpr hf')
      simp [h1, h2]
  rw [hmap, h f, ← e.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hf j]

/-- Support finset for `prodFinsetPMF`. -/
def prodFinsetSupp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) : Finset (ι → β) :=
  Fintype.piFinset fun i ↦ (hp i).toFinset

/-- Definitional unfolding of `prodFinsetSupp`. -/
theorem prodFinsetSupp_def {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) :
    prodFinsetSupp hp = Fintype.piFinset fun i ↦ (hp i).toFinset :=
  rfl

lemma prodFinsetPMF_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) :
    ∑ f ∈ prodFinsetSupp hp, ∏ i : ι, p i (f i) = 1 := by
  classical
  let e : (∀ i : ι, (hp i).toFinset) ≃ prodFinsetSupp hp :=
    { toFun := fun g ↦ ⟨fun i ↦ (g i).1, by
        simp only [prodFinsetSupp, Fintype.mem_piFinset]
        exact fun i ↦ (g i).2⟩
      invFun := fun f i ↦ ⟨f.1 i, by
        have hf := f.2
        simp only [prodFinsetSupp, Fintype.mem_piFinset] at hf
        exact hf i⟩
      left_inv := fun g ↦ funext fun i ↦ Subtype.ext rfl
      right_inv := fun f ↦ Subtype.ext rfl }
  have hsum_equiv := Equiv.sum_comp e (fun f : prodFinsetSupp hp ↦ ∏ i : ι, p i (f.1 i))
  rw [← Finset.sum_coe_sort (prodFinsetSupp hp), ← hsum_equiv]
  simp only [e, Equiv.coe_fn_mk]
  have hprod : (∑ g : ∀ i : ι, (hp i).toFinset, ∏ i : ι, p i (g i).1) =
      ∏ i : ι, ∑ a : (hp i).toFinset, p i a.1 :=
    (Fintype.prod_sum (fun (i : ι) (a : (hp i).toFinset) ↦ p i a.1)).symm
  rw [hprod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Finset.sum_coe_sort (hp i).toFinset fun a ↦ p i a,
    ← tsum_eq_sum (s := (hp i).toFinset) (L := .unconditional _) (fun a ha ↦
      (p i).apply_eq_zero_iff a |>.mpr fun hmem ↦ ha ((hp i).mem_toFinset.mpr hmem)),
    (p i).tsum_coe]

lemma prodFinsetPMF_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) (f : ι → β) (hf : f ∉ prodFinsetSupp hp) :
    ∏ i : ι, p i (f i) = 0 := by
  classical
  simp only [prodFinsetSupp, Fintype.mem_piFinset, not_forall] at hf
  obtain ⟨i, hi⟩ := hf
  have hi0 : p i (f i) = 0 :=
    ((p i).apply_eq_zero_iff (f i)).mpr fun hmem ↦ hi ((hp i).mem_toFinset.mpr hmem)
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi0

/-- Canonical product probability mass function on `ι → β` of a finite family of finitely
supported `PMF`s. -/
noncomputable def prodFinsetPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) : PMF (ι → β) :=
  PMF.ofFinset (fun f ↦ ∏ i : ι, p i (f i))
    (prodFinsetSupp hp)
    (prodFinsetPMF_sum hp)
    (prodFinsetPMF_zero hp)

/-- Definitional unfolding of `prodFinsetPMF`. -/
theorem prodFinsetPMF_def {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) :
    prodFinsetPMF hp =
      PMF.ofFinset (fun f ↦ ∏ i : ι, p i (f i))
        (prodFinsetSupp hp)
        (prodFinsetPMF_sum hp)
        (prodFinsetPMF_zero hp) :=
  rfl

/-- `prodFinsetPMF` has finite support. -/
lemma isFinSupp_prodFinsetPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) : IsFinSupp (prodFinsetPMF hp) := by
  classical
  refine (prodFinsetSupp hp).finite_toSet.subset fun f hf ↦ ?_
  rw [PMF.mem_support_iff, prodFinsetPMF, PMF.ofFinset_apply] at hf
  simp only [Finset.mem_coe, prodFinsetSupp, Fintype.mem_piFinset]
  intro i
  have hi0 : p i (f i) ≠ 0 := fun h0 ↦ hf (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  exact (hp i).mem_toFinset.mpr (((p i).mem_support_iff (f i)).2 hi0)

/-- The `i`-th coordinate marginal of `prodFinsetPMF hp` is `p i`. -/
lemma prodFinsetPMF_map_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) (i : ι) :
    (prodFinsetPMF hp).map (fun f : ι → β ↦ f i) = p i := by
  classical
  refine PMF.ext fun a ↦ ?_
  let S : Finset (ι → β) := (prodFinsetSupp hp).filter (fun f ↦ f i = a)
  rw [PMF.map_apply, tsum_eq_sum (s := S) (L := .unconditional _) (by
    intro f hf
    by_cases hfi : a = f i
    · simp only [hfi, ↓reduceIte, prodFinsetPMF, PMF.ofFinset_apply]
      rw [Finset.mem_filter] at hf
      exact prodFinsetPMF_zero hp f fun hmem ↦ hf ⟨hmem, hfi.symm⟩
    · simp [hfi])]
  have hterm : ∀ f ∈ S,
      (if a = f i then (prodFinsetPMF hp) f else 0) =
        p i a * ∏ j ∈ Finset.univ.erase i, p j (f j) := fun f hf ↦ by
    have hfi : f i = a := (Finset.mem_filter.mp hf).2
    simp only [hfi, ↓reduceIte, prodFinsetPMF, PMF.ofFinset_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hfi]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  by_cases ha : a ∈ (p i).support
  · have ha_fin : a ∈ (hp i).toFinset := (hp i).mem_toFinset.mpr ha
    let S' : Finset (ι → β) := S
    let e : (∀ j : {j : ι // j ≠ i}, (hp j.1).toFinset) ≃ S' :=
      { toFun := fun g ↦ ⟨fun j ↦ if hj : j = i then a else (g ⟨j, hj⟩).1, by
          simp only [S', S, Finset.mem_filter, prodFinsetSupp, Fintype.mem_piFinset]
          refine ⟨fun j ↦ ?_, by simp⟩
          split_ifs with hj
          · exact hj ▸ ha_fin
          · exact (g ⟨j, hj⟩).2⟩
        invFun := fun f j ↦ ⟨f.1 j.1, by
          have hf1 := (Finset.mem_filter.mp f.2).1
          simp only [prodFinsetSupp, Fintype.mem_piFinset] at hf1
          exact hf1 j.1⟩
        left_inv := fun g ↦ funext fun j ↦ Subtype.ext (by simp [j.2])
        right_inv := fun f ↦ Subtype.ext (funext fun j ↦ by
          by_cases hj : j = i
          · subst hj
            simp [(Finset.mem_filter.mp f.2).2]
          · simp [hj]) }
    have hsum_equiv := Equiv.sum_comp e (fun f : S' ↦
      ∏ j ∈ Finset.univ.erase i, p j (f.1 j))
    rw [← Finset.sum_coe_sort S]
    have hfin_eq : (∑ f : S, ∏ j ∈ Finset.univ.erase i, p j (f.1 j)) =
        ∑ f : S', ∏ j ∈ Finset.univ.erase i, p j (f.1 j) := rfl
    rw [hfin_eq, ← hsum_equiv]
    let eErase : {j : ι // j ≠ i} ≃ Finset.univ.erase i :=
      { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        invFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hprod_eq : ∀ g : ∀ j : {j : ι // j ≠ i}, (hp j.1).toFinset,
        (∏ j ∈ Finset.univ.erase i, p j ((e g).1 j)) =
          ∏ j : {j : ι // j ≠ i}, p j.1 (g j).1 := fun g ↦ by
      have hcoe_prod : (∏ j ∈ Finset.univ.erase i, p j ((e g).1 j)) =
          ∏ j : Finset.univ.erase i, p j.1 ((e g).1 j.1) :=
        (Finset.prod_coe_sort (M := ℝ≥0∞) (Finset.univ.erase i)
          (fun j : ι ↦ p j ((e g).1 j))).symm
      rw [hcoe_prod, ← eErase.prod_comp (fun j : Finset.univ.erase i ↦ p j.1 ((e g).1 j.1))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [e, eErase, j.2]
    simp_rw [hprod_eq]
    have hsum_one : ∑ g : ∀ j : {j : ι // j ≠ i}, (hp j.1).toFinset,
        ∏ j : {j : ι // j ≠ i}, p j.1 (g j).1 = 1 := by
      have hprod2 : (∑ g : ∀ j : {j : ι // j ≠ i}, (hp j.1).toFinset,
          ∏ j : {j : ι // j ≠ i}, p j.1 (g j).1) =
          ∏ j : {j : ι // j ≠ i}, ∑ b : (hp j.1).toFinset, p j.1 b.1 :=
        (Fintype.prod_sum (fun (j : {j : ι // j ≠ i}) (b : (hp j.1).toFinset) ↦ p j.1 b.1)).symm
      rw [hprod2]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [Finset.sum_coe_sort (hp j.1).toFinset fun b ↦ p j.1 b,
        ← tsum_eq_sum (s := (hp j.1).toFinset) (L := .unconditional _) (fun b hb ↦
          (p j.1).apply_eq_zero_iff b |>.mpr fun hmem ↦ hb ((hp j.1).mem_toFinset.mpr hmem)),
        (p j.1).tsum_coe]
    rw [hsum_one, mul_one]
  · have ha0 : p i a = 0 := ((p i).apply_eq_zero_iff a).mpr ha
    simp [ha0]

/-- The coordinate projections on `prodFinsetPMF hp` are jointly independent. -/
lemma areJointlyIndepRV_prodFinsetPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → PMF β}
    (hp : ∀ i, IsFinSupp (p i)) :
    AreJointlyIndepRV (prodFinsetPMF hp) (fun i (f : ι → β) ↦ f i) := by
  intro f
  have hid : (fun (g : ι → β) (i : ι) ↦ g i) = id := rfl
  rw [hid, PMF.map_id (prodFinsetPMF hp)]
  have h1 : (prodFinsetPMF hp) f = ∏ i : ι, p i (f i) := by
    rw [prodFinsetPMF, PMF.ofFinset_apply]
  rw [h1]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [prodFinsetPMF_map_eval hp i]

end GeneralSupportAndIndep

end Papers.arxiv_2404_02244

end
