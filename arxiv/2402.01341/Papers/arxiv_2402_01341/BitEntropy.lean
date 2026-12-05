module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco N. F. Q. Simoes, Mehdi Dastani,
   Thijs van Ommen, "Fundamental Properties of Causal Entropy and Information Gain",
   arXiv:2402.01341 (v1), https://arxiv.org/abs/2402.01341. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SourceCoding

/-!
# Base-2 Discrete Information Measures

Base-2 Shannon entropy, conditional entropy, mutual information, and conditional mutual
information (`bitPMFEntropy`, `bitRVEntropy`, `pmfCond`, `bitCondEntropy`, `bitMutualInfo`,
`bitCondMutualInfo`) for finite discrete random variables, backed directly by `InformationTheory`
(`pmfEntropyBase 2`, `shannonEntropyRVReal`, `condEntropyRVReal`, `condMutualInfoRVReal`).

## Main declarations
- `Papers.arxiv_2402_01341.bitPMFEntropy`, `Papers.arxiv_2402_01341.bitRVEntropy`,
  `Papers.arxiv_2402_01341.pmfCond`, `Papers.arxiv_2402_01341.bitCondEntropy`,
  `Papers.arxiv_2402_01341.bitMutualInfo`, `Papers.arxiv_2402_01341.bitCondMutualInfo`
- `Papers.arxiv_2402_01341.bitCondEntropy_eq_sum`,
  `Papers.arxiv_2402_01341.bitRVEntropy_prod_eq_right`,
  `Papers.arxiv_2402_01341.bitRVEntropy_prod_eq_left`,
  `Papers.arxiv_2402_01341.bitCondEntropy_prod_left`,
  `Papers.arxiv_2402_01341.bitCondEntropy_le_bitRVEntropy`,
  `Papers.arxiv_2402_01341.bitCondEntropy_prod_right_le`,
  `Papers.arxiv_2402_01341.bitRVEntropy_pi_fin`,
  `Papers.arxiv_2402_01341.bitMutualInfo_comm`,
  `Papers.arxiv_2402_01341.bitMutualInfo_eq_sum`,
  `Papers.arxiv_2402_01341.bitCondMutualInfo_eq_sub`,
  `Papers.arxiv_2402_01341.bitCondMutualInfo_comm`,
  `Papers.arxiv_2402_01341.bitCondMutualInfo_nonneg`

## Source correspondence
`clear24_article.tex` (`arXiv:2402.01341v1`):
- `def:entr` (L172): `bitPMFEntropy`, `bitRVEntropy`, `bitCondEntropy`, `bitCondEntropy_eq_sum`.
- `def:mutual-information` (L208): `bitMutualInfo`, `bitMutualInfo_eq_sum`,
  `bitMutualInfo_comm`, `bitCondMutualInfo`, `bitCondMutualInfo_eq_sub`, `bitCondMutualInfo_comm`.
-/

namespace Papers.arxiv_2402_01341

open Function MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

section BitInformationMeasures

variable {X Y Z Ω : Type*}

private lemma top_prod_eq_top {α β : Type*} [Finite α] [Finite β] :
    (@Prod.instMeasurableSpace α β ⊤ ⊤) = (⊤ : MeasurableSpace (α × β)) := by
  classical
  refine le_antisymm le_top fun s _ ↦ ?_
  have hs : s = ⋃ p ∈ s, ({p} : Set (α × β)) := by ext p; simp
  rw [hs]
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  refine MeasurableSet.biUnion s.toFinite.countable fun p _ ↦ ?_
  rw [show ({p} : Set (α × β)) = ({p.1} : Set α) ×ˢ ({p.2} : Set β) by ext q; simp [Prod.ext_iff]]
  exact @MeasurableSet.prod α β ⊤ ⊤ ({p.1}) ({p.2}) trivial trivial

private lemma pi_top_eq_top {n : ℕ} {α : Fin n → Type*} [∀ k, Finite (α k)] :
    (@MeasurableSpace.pi (Fin n) α (fun _ ↦ ⊤)) = (⊤ : MeasurableSpace (∀ k, α k)) := by
  classical
  refine le_antisymm le_top fun s _ ↦ ?_
  have hs : s = ⋃ f ∈ s, ({f} : Set (∀ k, α k)) := by ext f; simp
  rw [hs]
  let _ : ∀ k : Fin n, MeasurableSpace (α k) := fun _ ↦ ⊤
  refine MeasurableSet.biUnion s.toFinite.countable fun f _ ↦ ?_
  rw [show ({f} : Set (∀ k, α k)) = Set.pi Set.univ (fun k ↦ ({f k} : Set (α k))) by
    ext g; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun _ ↦ trivial

private lemma discrete_prod_eq_top_if {α β : Type*} [Finite α] [Finite β] :
    (@Prod.instMeasurableSpace α β ⊤ ⊤) = ⊤ :=
  top_prod_eq_top

@[expose] public section

/-- Canonical base-2 discrete Shannon entropy `H(X)` of a PMF `p` on finite `X` (in bits),
defined via `InformationTheory.pmfEntropyBase 2 p`. -/
noncomputable def bitPMFEntropy [Fintype X] (p : PMF X) : ℝ :=
  pmfEntropyBase 2 p

lemma bitPMFEntropy_def [Fintype X] (p : PMF X) :
    bitPMFEntropy p = pmfEntropyBase 2 p :=
  rfl

/-- Sum formula `bitPMFEntropy p = (∑ x, -(p x) log (p x)) / log 2`. -/
theorem bitPMFEntropy_eq_sum [Fintype X] (p : PMF X) :
    bitPMFEntropy p = (∑ x : X, Real.negMulLog (p x).toReal) / Real.log 2 :=
  pmfEntropyBase_def 2 p

/-- Nonnegativity of `bitPMFEntropy`. -/
theorem bitPMFEntropy_nonneg [Fintype X] (p : PMF X) : 0 ≤ bitPMFEntropy p :=
  pmfEntropyBase_nonneg 2 p

/-- Base-2 Shannon entropy of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem bitPMFEntropy_pure [Fintype X] (a : X) : bitPMFEntropy (PMF.pure a) = 0 :=
  pmfEntropyBase_pure 2 a

/-- Equivalence between `bitPMFEntropy p` and `pmfShannonEntropyReal p / Real.log 2`. -/
theorem bitPMFEntropy_eq_div_log_two [Fintype X] (p : PMF X) :
    bitPMFEntropy p = pmfShannonEntropyReal p / Real.log 2 :=
  pmfEntropyBase_def 2 p

/-- `bitPMFEntropy p = 0` iff `p` is a Dirac point mass. -/
theorem bitPMFEntropy_eq_zero_iff [Fintype X] (p : PMF X) :
    bitPMFEntropy p = 0 ↔ ∃ a : X, p = PMF.pure a := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [bitPMFEntropy_eq_div_log_two, div_eq_zero_iff, or_iff_left hlog,
    pmfShannonEntropyReal_eq_zero_iff]

/-- Base-2 Shannon entropy `H(U)` of a random variable `U : Ω → X` under a discrete PMF `p`
on `Ω` (equipped with the discrete measurable space `⊤`). -/
noncomputable def bitRVEntropy [Fintype X] (p : PMF Ω) (U : Ω → X) : ℝ :=
  @shannonEntropyRVReal X Ω ⊤ inferInstance ⊤ U (@PMF.toMeasure Ω ⊤ p) / Real.log 2

lemma bitRVEntropy_def [Fintype X] (p : PMF Ω) (U : Ω → X) :
    bitRVEntropy p U =
      @shannonEntropyRVReal X Ω ⊤ inferInstance ⊤ U (@PMF.toMeasure Ω ⊤ p) / Real.log 2 :=
  rfl

/-- `bitRVEntropy p U` coincides with `bitPMFEntropy (p.map U)`. -/
@[simp]
theorem bitRVEntropy_eq_bitPMFEntropy [Fintype X] (p : PMF Ω) (U : Ω → X) :
    bitRVEntropy p U = bitPMFEntropy (p.map U) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hmap : (@PMF.toMeasure Ω ⊤ p).map U = @PMF.toMeasure X ⊤ (p.map U) :=
    PMF.toMeasure_map U p Measurable.of_discrete
  rw [bitRVEntropy_def, shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
    bitPMFEntropy_eq_div_log_two]

/-- Base-2 Shannon entropy under `PMF.map` along an equivalence is invariant. -/
theorem bitPMFEntropy_map_equiv {X' : Type*} [Fintype X] [Fintype X']
    (p : PMF X) (e : X ≃ X') :
    bitPMFEntropy (p.map e) = bitPMFEntropy p := by
  simp_rw [bitPMFEntropy_eq_sum]
  congr 1
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [PMF.map_apply, tsum_eq_single (e.symm x')]
  · simp
  · intro x hx
    rw [ite_eq_right]
    intro h
    exact hx (e.eq_symm_apply.mpr h.symm)

/-- Base-2 Shannon entropy under `PMF.map` equals `bitRVEntropy` of the composed observable. -/
theorem bitRVEntropy_map {Γ : Type*} [Fintype X]
    (p : PMF Ω) (g : Ω → Γ) (U : Γ → X) :
    bitRVEntropy (p.map g) U = bitRVEntropy p (U ∘ g) := by
  rw [bitRVEntropy_eq_bitPMFEntropy, bitRVEntropy_eq_bitPMFEntropy, PMF.map_comp]

/-- Conditional distribution PMF `(p.map U).fiberCond` along `(U, V)` when `(p.map V) y ≠ 0`:
explicitly computes the probability of `U ω = x` conditioned on `V ω = y`. -/
noncomputable def pmfCond (p : PMF Ω) (U : Ω → X) (V : Ω → Y)
    (y : Y) (hy : p.map V y ≠ 0) : PMF X :=
  (p.fiberCond V y hy).map U

lemma pmfCond_def (p : PMF Ω) (U : Ω → X) (V : Ω → Y)
    (y : Y) (hy : p.map V y ≠ 0) :
    pmfCond p U V y hy = (p.fiberCond V y hy).map U :=
  rfl

/-- Pointwise evaluation of `pmfCond p U V y hy x`: ratio `P(U = x, V = y) / P(V = y)`. -/
theorem pmfCond_apply [Finite Ω] (p : PMF Ω) (U : Ω → X) (V : Ω → Y)
    (y : Y) (hy : p.map V y ≠ 0) (x : X) :
    pmfCond p U V y hy x = (p.map (fun ω ↦ (U ω, V ω)) (x, y)) * (p.map V y)⁻¹ := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [pmfCond_def, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [PMF.fiberCond_apply]
  by_cases hx : x = U ω <;> by_cases hy' : y = V ω
  · simp [hx, hy']
  · simp [hx, hy', Ne.symm hy', Prod.ext_iff]
  · simp [hx, hy', Prod.ext_iff]
  · simp [hx, hy', Prod.ext_iff]

/-- Base-2 conditional Shannon entropy `H(U | V)` of `U : Ω → X` given `V : Ω → Y` under `p`. -/
noncomputable def bitCondEntropy [Fintype X] [Fintype Y] (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    ℝ :=
  @condEntropyRVReal Ω X Y ⊤ inferInstance inferInstance ⊤ ⊤ U V (@PMF.toMeasure Ω ⊤ p) /
    Real.log 2

lemma bitCondEntropy_def [Fintype X] [Fintype Y] (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    bitCondEntropy p U V =
      @condEntropyRVReal Ω X Y ⊤ inferInstance inferInstance ⊤ ⊤ U V (@PMF.toMeasure Ω ⊤ p) /
        Real.log 2 :=
  rfl

/-- Expectation formula matching Definition 1:
`H(U | V) = ∑ y : Y, P(V = y) * H(U | V = y)` (zero on `P(V = y) = 0`). -/
theorem bitCondEntropy_eq_sum [Finite Ω] [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    bitCondEntropy p U V =
      ∑ y : Y, if hy : p.map V y ≠ 0 then
        (p.map V y).toReal * bitPMFEntropy (pmfCond p U V y hy)
      else 0 := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let ρ : Measure (X × Y) := (@PMF.toMeasure Ω ⊤ p).map fun ω ↦ (U ω, V ω)
  have hUV_map : ρ = @PMF.toMeasure (X × Y) Prod.instMeasurableSpace
      (p.map fun ω ↦ (U ω, V ω)) :=
    PMF.toMeasure_map (fun ω ↦ (U ω, V ω)) p Measurable.of_discrete
  have hsnd : ρ.snd = @PMF.toMeasure Y ⊤ (p.map V) := by
    rw [← PMF.toMeasure_map V p Measurable.of_discrete]
    exact Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  rw [bitCondEntropy_def, condEntropyRVReal_def]
  change condEntropyReal ρ / Real.log 2 = _
  rw [condEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsnd_y : ρ.snd.real {y} = (p.map V y).toReal := by
    rw [Measure.real, hsnd, @PMF.toMeasure_apply_singleton Y ⊤ _ _ trivial]
  by_cases hy : p.map V y = 0
  · rw [dite_eq_right (not_not.2 hy)]
    have hsnd0 : ρ.snd.real {y} = 0 := by simp [hsnd_y, hy]
    have hxy0 : ∀ x : X, ρ.real {(x, y)} = 0 := fun x ↦ by
      have hle : ρ.real {(x, y)} ≤ ρ.snd.real {y} := by
        rw [Measure.real, Measure.real]
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        rw [Measure.snd_apply (measurableSet_singleton y)]
        exact measure_mono (fun z hz ↦ by simp only [Set.mem_singleton_iff] at hz; simp [hz])
      exact le_antisymm (hle.trans_eq hsnd0) measureReal_nonneg
    simp [hxy0]
  · rw [dite_eq_left hy, bitPMFEntropy_eq_sum]
    have hy_pos : 0 < (p.map V y).toReal := ENNReal.toReal_pos hy ((p.map V).apply_ne_top y)
    have hsum_x : (∑ x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) =
        (p.map V y).toReal * ∑ x : X, Real.negMulLog (pmfCond p U V y hy x).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hρ_xy : ρ.real {(x, y)} =
          ((p.map fun ω ↦ (U ω, V ω)) (x, y)).toReal := by
        rw [Measure.real, hUV_map, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      rw [hsnd_y, hρ_xy, pmfCond_apply]
      have hprod : ((p.map fun ω ↦ (U ω, V ω)) (x, y) * (p.map V y)⁻¹).toReal =
          ((p.map fun ω ↦ (U ω, V ω)) (x, y)).toReal / (p.map V y).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
      rw [hprod]
      by_cases hx0 : ((p.map fun ω ↦ (U ω, V ω)) (x, y)).toReal = 0
      · rw [hx0]; simp
      · have hx_pos : 0 < ((p.map fun ω ↦ (U ω, V ω)) (x, y)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx0)
        rw [Real.negMulLog, Real.log_div hy_pos.ne' hx_pos.ne',
          Real.log_div hx_pos.ne' hy_pos.ne']
        field_simp [hy_pos.ne']
        ring
    rw [hsum_x, mul_div_assoc]

/-- Nonnegativity of base-2 conditional entropy. -/
theorem bitCondEntropy_nonneg [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    0 ≤ bitCondEntropy p U V := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : IsProbabilityMeasure (@PMF.toMeasure Ω ⊤ p) := PMF.toMeasure.isProbabilityMeasure p
  exact div_nonneg (condEntropyRVReal_nonneg U V (@PMF.toMeasure Ω ⊤ p))
    (Real.log_pos (by norm_num)).le

/-- `bitCondEntropy` under `PMF.map` shifts the observables by composition. -/
theorem bitCondEntropy_map {Γ : Type*} [Fintype X] [Fintype Y]
    (p : PMF Ω) (g : Ω → Γ) (U : Γ → X) (V : Γ → Y) :
    bitCondEntropy (p.map g) U V = bitCondEntropy p (U ∘ g) (V ∘ g) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace Γ := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have hg : Measurable g := Measurable.of_discrete
  have hUV : Measurable (fun γ ↦ (U γ, V γ)) := Measurable.of_discrete
  rw [bitCondEntropy_def, bitCondEntropy_def, condEntropyRVReal_def, condEntropyRVReal_def,
    ← PMF.toMeasure_map g p hg, Measure.map_map hUV hg]
  rfl

private lemma shannonEntropyRVReal_top_prod_eq_right [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    @shannonEntropyRVReal (X × Y) Ω ⊤ inferInstance ⊤
        (fun ω ↦ (U ω, V ω)) (@PMF.toMeasure Ω ⊤ p) =
      @shannonEntropyRVReal Y Ω ⊤ inferInstance ⊤ V (@PMF.toMeasure Ω ⊤ p) +
        @condEntropyRVReal Ω X Y ⊤ inferInstance inferInstance ⊤ ⊤ U V (@PMF.toMeasure Ω ⊤ p) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (@PMF.toMeasure Ω ⊤ p) := PMF.toMeasure.isProbabilityMeasure p
  rw [show (@shannonEntropyRVReal (X × Y) Ω ⊤ inferInstance ⊤ (fun ω ↦ (U ω, V ω))
        (@PMF.toMeasure Ω ⊤ p)) =
      @shannonEntropyRVReal (X × Y) Ω ⊤ inferInstance Prod.instMeasurableSpace
        (fun ω ↦ (U ω, V ω)) (@PMF.toMeasure Ω ⊤ p) by
    rw [top_prod_eq_top]]
  exact shannonEntropyRVReal_prod_eq_right (P := @PMF.toMeasure Ω ⊤ p)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

/-- Two-variable chain rule `H(U, V) = H(V) + H(U | V)` in bits. -/
theorem bitRVEntropy_prod_eq_right [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    bitRVEntropy p (fun ω ↦ (U ω, V ω)) = bitRVEntropy p V + bitCondEntropy p U V := by
  rw [bitRVEntropy_def, bitRVEntropy_def, bitCondEntropy_def, ← add_div,
    shannonEntropyRVReal_top_prod_eq_right]

/-- Two-variable chain rule conditioning on the first variable `H(U, V) = H(U) + H(V | U)`. -/
theorem bitRVEntropy_prod_eq_left [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    bitRVEntropy p (fun ω ↦ (U ω, V ω)) = bitRVEntropy p U + bitCondEntropy p V U := by
  rw [bitRVEntropy_def, bitRVEntropy_def, bitCondEntropy_def, ← add_div,
    ← shannonEntropyRVReal_top_prod_eq_right]
  congr 1
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (X × Y) := ⊤
  let _ : MeasurableSpace (Y × X) := ⊤
  have _ : MeasurableSingletonClass (Y × X) := ⟨fun _ ↦ trivial⟩
  let em : (X × Y) ≃ᵐ (Y × X) :=
    ⟨Equiv.prodComm X Y, Measurable.of_discrete, Measurable.of_discrete⟩
  exact (shannonEntropyRVReal_comp_equiv em (P := @PMF.toMeasure Ω ⊤ p)
    Measurable.of_discrete.aemeasurable).symm

private lemma condEntropyRVReal_top_prod_left [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    @condEntropyRVReal Ω (X × Y) Z ⊤ inferInstance inferInstance ⊤ ⊤
        (fun ω ↦ (U ω, V ω)) W (@PMF.toMeasure Ω ⊤ p) =
      @condEntropyRVReal Ω Y Z ⊤ inferInstance inferInstance ⊤ ⊤ V W (@PMF.toMeasure Ω ⊤ p) +
        @condEntropyRVReal Ω X (Y × Z) ⊤ inferInstance inferInstance ⊤ ⊤
          U (fun ω ↦ (V ω, W ω)) (@PMF.toMeasure Ω ⊤ p) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (@PMF.toMeasure Ω ⊤ p) := PMF.toMeasure.isProbabilityMeasure p
  rw [show (@condEntropyRVReal Ω (X × Y) Z ⊤ inferInstance inferInstance ⊤ ⊤
        (fun ω ↦ (U ω, V ω)) W (@PMF.toMeasure Ω ⊤ p)) =
      @condEntropyRVReal Ω (X × Y) Z ⊤ inferInstance inferInstance Prod.instMeasurableSpace ⊤
        (fun ω ↦ (U ω, V ω)) W (@PMF.toMeasure Ω ⊤ p) by
    rw [top_prod_eq_top]]
  rw [show (@condEntropyRVReal Ω X (Y × Z) ⊤ inferInstance inferInstance ⊤ ⊤
        U (fun ω ↦ (V ω, W ω)) (@PMF.toMeasure Ω ⊤ p)) =
      @condEntropyRVReal Ω X (Y × Z) ⊤ inferInstance inferInstance ⊤ Prod.instMeasurableSpace
        U (fun ω ↦ (V ω, W ω)) (@PMF.toMeasure Ω ⊤ p) by
    rw [top_prod_eq_top]]
  exact condEntropyRVReal_prod_left (P := @PMF.toMeasure Ω ⊤ p)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable

/-- Conditional chain rule `H(U, V | W) = H(V | W) + H(U | V, W)` in bits. -/
theorem bitCondEntropy_prod_left [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    bitCondEntropy p (fun ω ↦ (U ω, V ω)) W =
      bitCondEntropy p V W + bitCondEntropy p U (fun ω ↦ (V ω, W ω)) := by
  rw [bitCondEntropy_def, bitCondEntropy_def, bitCondEntropy_def, ← add_div,
    condEntropyRVReal_top_prod_left]

private lemma toReal_mutualInfoRV_top_eq_sub [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    (@mutualInfoRV X Y Ω ⊤ ⊤ ⊤ U V (@PMF.toMeasure Ω ⊤ p)).toReal =
      @shannonEntropyRVReal X Ω ⊤ inferInstance ⊤ U (@PMF.toMeasure Ω ⊤ p) -
        @condEntropyRVReal Ω X Y ⊤ inferInstance inferInstance ⊤ ⊤ U V (@PMF.toMeasure Ω ⊤ p) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (@PMF.toMeasure Ω ⊤ p) := PMF.toMeasure.isProbabilityMeasure p
  exact toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

/-- Conditioning reduces base-2 entropy: `H(U | V) ≤ H(U)`. -/
theorem bitCondEntropy_le_bitRVEntropy [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    bitCondEntropy p U V ≤ bitRVEntropy p U := by
  have hmi : 0 ≤ (@mutualInfoRV X Y Ω ⊤ ⊤ ⊤ U V (@PMF.toMeasure Ω ⊤ p)).toReal :=
    ENNReal.toReal_nonneg
  rw [toReal_mutualInfoRV_top_eq_sub] at hmi
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le

/-- Adding a conditioning variable never increases base-2 conditional entropy:
`H(U | (V, W)) ≤ H(U | W)`. -/
theorem bitCondEntropy_prod_right_le [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    bitCondEntropy p U (fun ω ↦ (V ω, W ω)) ≤ bitCondEntropy p U W := by
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  refine div_le_div_of_nonneg_right ?_ hlog
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (@PMF.toMeasure Ω ⊤ p) := PMF.toMeasure.isProbabilityMeasure p
  rw [show (@condEntropyRVReal Ω X (Y × Z) ⊤ inferInstance inferInstance ⊤ ⊤
        U (fun ω ↦ (V ω, W ω)) (@PMF.toMeasure Ω ⊤ p)) =
      @condEntropyRVReal Ω X (Y × Z) ⊤ inferInstance inferInstance ⊤ Prod.instMeasurableSpace
        U (fun ω ↦ (V ω, W ω)) (@PMF.toMeasure Ω ⊤ p) by
    rw [top_prod_eq_top]]
  exact condEntropyRVReal_prod_right_le (P := @PMF.toMeasure Ω ⊤ p)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable

/-- Invariance of `bitCondEntropy` under equivalences on the first random variable. -/
theorem bitCondEntropy_comp_equiv_left [Fintype X] {X' : Type*} [Fintype X']
    [Fintype Y] (p : PMF Ω) (e : X ≃ X') (U : Ω → X) (V : Ω → Y) :
    bitCondEntropy p (e ∘ U) V = bitCondEntropy p U V := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace X' := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X' := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let em : X ≃ᵐ X' := ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩
  rw [bitCondEntropy_def, bitCondEntropy_def]
  congr 1
  exact condEntropyRVReal_comp_equiv_left (P := @PMF.toMeasure Ω ⊤ p) em
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

/-- Invariance of `bitCondEntropy` under equivalences on the conditioning random variable. -/
theorem bitCondEntropy_comp_equiv_right [Fintype X] [Fintype Y] {Y' : Type*}
    [Fintype Y'] (p : PMF Ω) (e : Y ≃ Y') (U : Ω → X) (V : Ω → Y) :
    bitCondEntropy p U (e ∘ V) = bitCondEntropy p U V := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace Y' := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y' := ⟨fun _ ↦ trivial⟩
  let em : Y ≃ᵐ Y' := ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩
  rw [bitCondEntropy_def, bitCondEntropy_def]
  congr 1
  exact condEntropyRVReal_comp_equiv_right (P := @PMF.toMeasure Ω ⊤ p) em
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

/-- `$n$-variable` chain rule for base-2 Shannon entropy:
`H(U_0, ..., U_{n-1}) = ∑ k, H(U_k | U_0, ..., U_{k-1})`. -/
theorem bitRVEntropy_pi_fin {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    (p : PMF Ω) (U : ∀ k : Fin n, Ω → α k) :
    bitRVEntropy p (fun ω (k : Fin n) ↦ U k ω) = ∑ k : Fin n,
      bitCondEntropy p (U k) (fun ω (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : ∀ k : Fin n, MeasurableSpace (α k) := fun _ ↦ ⊤
  have _ : ∀ k : Fin n, MeasurableSingletonClass (α k) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (@PMF.toMeasure Ω ⊤ p) := PMF.toMeasure.isProbabilityMeasure p
  rw [bitRVEntropy_def]
  have hpi := shannonEntropyRVReal_pi_fin (P := @PMF.toMeasure Ω ⊤ p) (U := U)
    (fun k ↦ Measurable.of_discrete.aemeasurable)
  rw [show (@shannonEntropyRVReal (∀ k : Fin n, α k) Ω ⊤ inferInstance ⊤
        (fun ω k ↦ U k ω) (@PMF.toMeasure Ω ⊤ p)) =
      @shannonEntropyRVReal (∀ k : Fin n, α k) Ω ⊤ inferInstance
        (@MeasurableSpace.pi (Fin n) α fun _ ↦ ⊤)
        (fun ω k ↦ U k ω) (@PMF.toMeasure Ω ⊤ p) by
    rw [pi_top_eq_top]]
  rw [hpi, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bitCondEntropy_def]
  congr 1
  rw [pi_top_eq_top]

/-- Base-2 mutual information `I(U; V) = H(V) - H(V | U) = H(U) - H(U | V)` (Definition 2). -/
noncomputable def bitMutualInfo [Fintype X] [Fintype Y] (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    ℝ :=
  bitRVEntropy p U - bitCondEntropy p U V

lemma bitMutualInfo_def [Fintype X] [Fintype Y] (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    bitMutualInfo p U V = bitRVEntropy p U - bitCondEntropy p U V :=
  rfl

/-- Nonnegativity of `bitMutualInfo`. -/
theorem bitMutualInfo_nonneg [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    0 ≤ bitMutualInfo p U V :=
  sub_nonneg.mpr (bitCondEntropy_le_bitRVEntropy p U V)

/-- Vanishing of `bitMutualInfo p U V` iff the joint law of `(U, V)` factors as the product of
marginals `p.map U` and `p.map V`. -/
theorem bitMutualInfo_eq_zero_iff [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    bitMutualInfo p U V = 0 ↔
      ∀ x y, p.map (fun ω ↦ (U ω, V ω)) (x, y) = p.map U x * p.map V y := by
  let _ : MeasurableSpace Ω := ⊤; let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (@PMF.toMeasure Ω ⊤ p) := PMF.toMeasure.isProbabilityMeasure p
  have hmi_eq : bitMutualInfo p U V =
      (@mutualInfoRV X Y Ω ⊤ ⊤ ⊤ U V (@PMF.toMeasure Ω ⊤ p)).toReal / Real.log 2 := by
    rw [bitMutualInfo_def, bitRVEntropy_def, bitCondEntropy_def, ← sub_div,
      toReal_mutualInfoRV_top_eq_sub]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hmi_eq, div_eq_zero_iff, or_iff_left hlog, ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfoRV_ne_top_of_fintype U V (@PMF.toMeasure Ω ⊤ p)),
    mutualInfoRV_def, mutualInfo_eq_zero_iff]
  have hmap_pair : (@PMF.toMeasure Ω ⊤ p).map (fun ω ↦ (U ω, V ω)) =
      @PMF.toMeasure (X × Y) Prod.instMeasurableSpace (p.map (fun ω ↦ (U ω, V ω))) :=
    PMF.toMeasure_map (fun ω ↦ (U ω, V ω)) p Measurable.of_discrete
  have hfst : ((@PMF.toMeasure (X × Y) Prod.instMeasurableSpace (p.map (fun ω ↦ (U ω, V ω)))).fst) =
      @PMF.toMeasure X ⊤ (p.map U) := by
    rw [← hmap_pair, ← PMF.toMeasure_map U p Measurable.of_discrete]
    exact Measure.fst_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  have hsnd : ((@PMF.toMeasure (X × Y) Prod.instMeasurableSpace (p.map (fun ω ↦ (U ω, V ω)))).snd) =
      @PMF.toMeasure Y ⊤ (p.map V) := by
    rw [← hmap_pair, ← PMF.toMeasure_map V p Measurable.of_discrete]
    exact Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
  rw [hmap_pair, hfst, hsnd]
  constructor
  · intro h x y
    have hsing := congrArg (fun μ : Measure (X × Y) ↦ μ {(x, y)}) h
    rw [@PMF.toMeasure_apply_singleton (X × Y) Prod.instMeasurableSpace _ (x, y)
      (measurableSet_singleton _)] at hsing
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      @PMF.toMeasure_apply_singleton X ⊤ _ x trivial,
      @PMF.toMeasure_apply_singleton Y ⊤ _ y trivial] at hsing
    exact hsing
  · intro h
    refine (Measure.prod_eq fun a b _ _ ↦ ?_).symm
    rw [@PMF.toMeasure_apply (X × Y) Prod.instMeasurableSpace _ (a ×ˢ b)
        (MeasurableSet.prod ‹_› ‹_›),
      @PMF.toMeasure_apply X ⊤ _ a ‹_›, @PMF.toMeasure_apply Y ⊤ _ b ‹_›,
      tsum_fintype, tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ a
    · simp only [Set.indicator_of_mem hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ b
      · simp [Set.indicator_of_mem, hx, hy, h x y]
      · simp [Set.indicator_of_notMem, hx, hy]
    · simp only [Set.indicator_of_notMem hx, zero_mul]
      exact Finset.sum_eq_zero fun y _ ↦ by
        simp [Set.indicator_of_notMem, hx]

/-- Symmetry of base-2 mutual information `I(U; V) = I(V; U)`. -/
theorem bitMutualInfo_comm [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    bitMutualInfo p U V = bitMutualInfo p V U := by
  rw [bitMutualInfo_def, bitMutualInfo_def]
  linarith [bitRVEntropy_prod_eq_left p U V, bitRVEntropy_prod_eq_right p U V]

/-- KL-divergence formula for `bitMutualInfo` matching Eq. (3) of Definition 2:
`I(U; V) = ∑ x y, P(U = x, V = y) * log_2 (P(U = x, V = y) / (P(U = x) P(V = y)))`. -/
theorem bitMutualInfo_eq_sum [Finite Ω] [Fintype X] [Fintype Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) :
    bitMutualInfo p U V =
      (∑ x : X, ∑ y : Y,
        ((p.map (fun ω ↦ (U ω, V ω)) (x, y)).toReal *
          Real.log ((p.map (fun ω ↦ (U ω, V ω)) (x, y)).toReal /
            ((p.map U x).toReal * (p.map V y).toReal)))) / Real.log 2 := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hrow : ∀ x, (p.map U x).toReal = ∑ y : Y, (p.map (fun ω ↦ (U ω, V ω)) (x, y)).toReal := by
    intro x
    rw [← ENNReal.toReal_sum (fun y _ ↦ (p.map _).apply_ne_top _)]
    congr 1
    rw [PMF.map_apply, tsum_fintype]
    simp_rw [PMF.map_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hx : x = U ω
    · rw [← hx, Finset.sum_eq_single (V ω)]
      · simp
      · intro y _ hy; simp [Prod.ext_iff, hy]
      · simp
    · simp only [hx, ↓reduceIte]
      exact (Finset.sum_eq_zero fun y _ ↦ by simp [Prod.ext_iff, hx]).symm
  have hcol : ∀ y, (p.map V y).toReal = ∑ x : X, (p.map (fun ω ↦ (U ω, V ω)) (x, y)).toReal := by
    intro y
    rw [← ENNReal.toReal_sum (fun x _ ↦ (p.map _).apply_ne_top _)]
    congr 1
    rw [PMF.map_apply, tsum_fintype]
    simp_rw [PMF.map_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hy : y = V ω
    · rw [← hy, Finset.sum_eq_single (U ω)]
      · simp
      · intro x _ hx; simp [Prod.ext_iff, hx]
      · simp
    · simp only [hy, ↓reduceIte]
      exact (Finset.sum_eq_zero fun x _ ↦ by simp [Prod.ext_iff, hy]).symm
  have hcond_sum : bitCondEntropy p U V =
      (∑ x : X, ∑ y : Y,
        ((p.map (fun ω ↦ (U ω, V ω)) (x, y)).toReal *
          Real.log ((p.map V y).toReal / (p.map (fun ω ↦ (U ω, V ω)) (x, y)).toReal))) /
        Real.log 2 := by
    rw [bitCondEntropy_eq_sum]
    have hpull : (∑ y : Y, if hy : p.map V y ≠ 0 then
          (p.map V y).toReal * bitPMFEntropy (pmfCond p U V y hy) else 0) =
        (∑ y : Y, if hy : p.map V y ≠ 0 then
          (p.map V y).toReal * ∑ x : X, Real.negMulLog (pmfCond p U V y hy x).toReal
        else 0) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : p.map V y = 0
      · simp [hy]
      · rw [dite_eq_left hy, dite_eq_left hy, bitPMFEntropy_eq_sum, mul_div_assoc']
    rw [hpull]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : p.map V y = 0
    · rw [dite_eq_right (not_not.2 hy)]
      have hy0 : (p.map V y).toReal = 0 := by simp [hy]
      refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
      have hxy0 : (p.map (fun ω ↦ (U ω, V ω)) (x, y)).toReal = 0 := by
        have hle : (p.map (fun ω ↦ (U ω, V ω)) (x, y)).toReal ≤ (p.map V y).toReal := by
          rw [hcol y]
          exact Finset.single_le_sum
            (f := fun x' ↦ (p.map (fun ω ↦ (U ω, V ω)) (x', y)).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
        exact le_antisymm (hle.trans_eq hy0) ENNReal.toReal_nonneg
      rw [hxy0, zero_mul]
    · rw [dite_eq_left hy, Finset.mul_sum]
      have hy_pos : 0 < (p.map V y).toReal := ENNReal.toReal_pos hy ((p.map V).apply_ne_top y)
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pmfCond_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv]
      by_cases hxy : ((p.map fun ω ↦ (U ω, V ω)) (x, y)).toReal = 0
      · rw [hxy]; simp
      · have hxy_pos : 0 < ((p.map fun ω ↦ (U ω, V ω)) (x, y)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hxy)
        rw [Real.negMulLog, Real.log_div hxy hy_pos.ne', Real.log_div hy_pos.ne' hxy]
        field_simp [hy_pos.ne']
        ring
  rw [bitMutualInfo_def, bitRVEntropy_eq_bitPMFEntropy, bitPMFEntropy_eq_sum, hcond_sum, ← sub_div]
  congr 1
  have hU_sum : (∑ x : X, Real.negMulLog (p.map U x).toReal) =
      ∑ x : X, ∑ y : Y,
        (p.map (fun ω ↦ (U ω, V ω)) (x, y)).toReal * (-Real.log (p.map U x).toReal) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, ← hrow x, Real.negMulLog]; ring
  rw [hU_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : ((p.map fun ω ↦ (U ω, V ω)) (x, y)).toReal = 0
  · rw [hxy]; simp
  · have hxy_pos : 0 < ((p.map fun ω ↦ (U ω, V ω)) (x, y)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hxy)
    have hx_pos : 0 < (p.map U x).toReal := by
      rw [hrow x]
      exact lt_of_lt_of_le hxy_pos <| Finset.single_le_sum
        (f := fun y' ↦ (p.map (fun ω ↦ (U ω, V ω)) (x, y')).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)
    have hy_pos : 0 < (p.map V y).toReal := by
      rw [hcol y]
      exact lt_of_lt_of_le hxy_pos <| Finset.single_le_sum
        (f := fun x' ↦ (p.map (fun ω ↦ (U ω, V ω)) (x', y)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
    rw [Real.log_div hy_pos.ne' hxy, Real.log_div hxy (mul_ne_zero hx_pos.ne' hy_pos.ne'),
      Real.log_mul hx_pos.ne' hy_pos.ne']
    ring

/-- Base-2 conditional mutual information `I(U; V | W) = H(U | W) - H(U | V, W)` (Definition 2).
-/
noncomputable def bitCondMutualInfo [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) : ℝ :=
  @condMutualInfoRVReal Ω X Y Z ⊤ inferInstance inferInstance inferInstance ⊤ ⊤ ⊤
    U V W (@PMF.toMeasure Ω ⊤ p) / Real.log 2

lemma bitCondMutualInfo_def [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    bitCondMutualInfo p U V W =
      @condMutualInfoRVReal Ω X Y Z ⊤ inferInstance inferInstance inferInstance ⊤ ⊤ ⊤
        U V W (@PMF.toMeasure Ω ⊤ p) / Real.log 2 :=
  rfl

/-- Entropy-reduction identity `I(U; V | W) = H(U | W) - H(U | V, W)` matching Eq. (6). -/
theorem bitCondMutualInfo_eq_sub [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    bitCondMutualInfo p U V W =
      bitCondEntropy p U W - bitCondEntropy p U (fun ω ↦ (V ω, W ω)) := by
  have hprod : @condEntropyRVReal Ω (X × Y) Z ⊤ inferInstance inferInstance
      (@Prod.instMeasurableSpace X Y ⊤ ⊤) ⊤ (fun ω ↦ (U ω, V ω)) W (@PMF.toMeasure Ω ⊤ p) =
      @condEntropyRVReal Ω (X × Y) Z ⊤ inferInstance inferInstance ⊤ ⊤
        (fun ω ↦ (U ω, V ω)) W (@PMF.toMeasure Ω ⊤ p) := by
    rw [top_prod_eq_top]
  rw [bitCondMutualInfo_def, bitCondEntropy_def, bitCondEntropy_def, ← sub_div,
    @condMutualInfoRVReal_def Ω X Y Z ⊤ _ _ _ ⊤ ⊤ ⊤ U V W (@PMF.toMeasure Ω ⊤ p),
    hprod, condEntropyRVReal_top_prod_left]
  ring

/-- Symmetry `I(U; V | W) = I(V; U | W)` in bits. -/
theorem bitCondMutualInfo_comm [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    bitCondMutualInfo p U V W = bitCondMutualInfo p V U W := by
  rw [bitCondMutualInfo_eq_sub, bitCondMutualInfo_eq_sub]
  have hswap : bitCondEntropy p U (fun ω ↦ (V ω, W ω)) =
      bitCondEntropy p U W + bitCondEntropy p V (fun ω ↦ (U ω, W ω)) -
        bitCondEntropy p V W := by
    have h1 := bitCondEntropy_prod_left p U V W
    have h2 := bitCondEntropy_prod_left p V U W
    have h3 : bitCondEntropy p (fun ω ↦ (U ω, V ω)) W =
        bitCondEntropy p (fun ω ↦ (V ω, U ω)) W :=
      (bitCondEntropy_comp_equiv_left p (Equiv.prodComm X Y) (fun ω ↦ (U ω, V ω)) W).symm
    linarith
  linarith

/-- Nonnegativity of `bitCondMutualInfo`. -/
theorem bitCondMutualInfo_nonneg [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) :
    0 ≤ bitCondMutualInfo p U V W := by
  rw [bitCondMutualInfo_eq_sub, sub_nonneg]
  exact bitCondEntropy_prod_right_le p U V W

end

end BitInformationMeasures

end Papers.arxiv_2402_01341
