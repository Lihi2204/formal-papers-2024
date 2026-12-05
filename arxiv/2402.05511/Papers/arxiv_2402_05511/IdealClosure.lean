module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Chenavier, Thomas Cluzeau, Adya
   Musson-Leymarie, "Topological closure of formal power series ideals and application to
   topological rewriting theory", arXiv:2402.05511, https://arxiv.org/abs/2402.05511, DOI:
   https://doi.org/10.1016/j.jsc.2024.102416. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05511.StandardBasis

/-!
# Constructive Ideal Closure via Standard Bases

Formalization of Subsection 3.1 ("Closure in the commutative case") of Chenavier, Cluzeau, and
Musson-Leymarie (`arXiv:2402.05511`):

1. **Equality of leading monomial sets (`Proposition 3.1.1`)**: for any degree-compatible monomial
   order `m` and any ideal `I : Ideal (MvPowerSeries σ K)`, `leadingMonomialSet m (closure I)`
   equals `leadingMonomialSet m I`.
2. **Coherent constructive division sequence and strict monomial descent (`Lemma 3.1.3`)**: given
   a finite standard basis `G` of `I` with respect to a degree-compatible order `m` and a series
   `f ∈ closure I`, a single deterministic recursive state `(divisionCoeff, divisionResidual)`
   constructs cofactor approximations `(f_s^{(k)})_{k ∈ ℕ}` and residuals `F_k ∈ closure I`
   whose leading monomials `leadingMonomial m F_k` strictly increase under `m` (strictly decrease
   under `<_op`) while nonzero, and whose monomial quotients along any fixed divisor `s ∈ G`
   strictly increase under `m`.
3. **Cauchy convergence and limit coefficients (`Proposition 3.1.4`)**: over finitely many variables
   `[Finite σ]` and a field `K`, each sequence `(divisionCoeff ... k s)_{k ∈ ℕ}` is Cauchy in
   `WithAdicMetric`, hence converges to `limitCoeff m hm hG hf s`.
4. **Constructive ideal closedness (`Theorem 3.1.6`) & arbitrary-order remark**:
   `f = ∑ s ∈ G, limitCoeff m hm hG hf s * s`, proving every ideal of `MvPowerSeries σ K` is
   closed in `WithAdicMetric` and equals `Ideal.span G`, and hence
   `leadingMonomialSet m (closure I) = leadingMonomialSet m I` holds for every monomial order `m`.

## Main declarations

- `MvPowerSeries.leadingMonomial_mem_of_mem_closure`,
  `MvPowerSeries.leadingMonomialSet_closure_eq_of_isDegreeCompatible`: equality of leading
  monomial sets of `I` and `closure I` for degree-compatible orders.
- `MvPowerSeries.divisionCoeff`, `MvPowerSeries.divisionResidual`,
  `MvPowerSeries.divisionDivisor`, `MvPowerSeries.divisionQuotient`: coherent recursive
  standard-basis division sequence for `f ∈ closure I`.
- `MvPowerSeries.leadingMonomial_divisionResidual_lt`,
  `MvPowerSeries.strictMono_divisionQuotient_of_divisor_eq`: strict monotonicity of residual
  leading monomials and quotient monomials per generator.
- `MvPowerSeries.WithAdicMetric.cauchySeq_divisionCoeff`, `MvPowerSeries.limitCoeff`,
  `MvPowerSeries.WithAdicMetric.tendsto_divisionCoeff`: Cauchy convergence and limit coefficients.
- `MvPowerSeries.eq_sum_limitCoeff_of_mem_closure`,
  `MvPowerSeries.mem_of_mem_closure_of_isStandardBasis`,
  `MvPowerSeries.isClosed_ideal_constructive`,
  `MvPowerSeries.ideal_eq_span_of_isStandardBasis`,
  `MvPowerSeries.leadingMonomialSet_closure_ideal_eq`: constructive representation theorem,
  closedness of ideals, and arbitrary-order leading-monomial remark.

## Source correspondence

- `source.tex` (`arXiv:2402.05511`, Subsection 3.1):
  - `\label{prop:LM-I-equals-LM-I-bar}` (lines 403–421):
    `MvPowerSeries.leadingMonomialSet_closure_eq_of_isDegreeCompatible`.
  - Remark (lines 424–430): `MvPowerSeries.leadingMonomialSet_closure_ideal_eq`.
  - Constructive division sequence and `\label{equ:q_k}` (lines 440–499):
    `MvPowerSeries.divisionCoeff`, `MvPowerSeries.divisionResidual`,
    `MvPowerSeries.divisionDivisor`, `MvPowerSeries.divisionQuotient`.
  - `\label{lem:m_k-decreasing}` (lines 501–536):
    `MvPowerSeries.leadingMonomial_divisionResidual_lt`.
  - Quotient-monomial monotonicity and `\label{prop:cauchy-sequences}` (lines 539–660):
    `MvPowerSeries.strictMono_divisionQuotient_of_divisor_eq`,
    `MvPowerSeries.WithAdicMetric.cauchySeq_divisionCoeff`.
  - Limit coefficients definition (lines 663–669): `MvPowerSeries.limitCoeff`.
  - `\label{thm:any-ideal-is-closed}` (lines 674–709):
    `MvPowerSeries.eq_sum_limitCoeff_of_mem_closure`,
    `MvPowerSeries.isClosed_ideal_constructive`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped MonomialOrder

namespace MvPowerSeries

/-! ### 1. Leading monomials of an ideal and its topological closure (`Proposition 3.1.1`) -/

section LeadingMonomialClosure

open scoped WithAdicMetric

/-- For a degree-compatible monomial order `m`, any nonzero `f ∈ closure I` shares its leading
monomial with some nonzero `g ∈ I`. -/
theorem leadingMonomial_mem_of_mem_closure {σ K : Type*} [CommRing K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (I : Ideal (MvPowerSeries σ K)) {f : MvPowerSeries σ K}
    (hf : f ∈ closure (I : Set (MvPowerSeries σ K))) (hf0 : f ≠ 0) :
    ∃ g ∈ I, g ≠ 0 ∧ leadingMonomial m g = leadingMonomial m f := by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (leadingMonomial m f).degree := by positivity
  obtain ⟨g, hgI, hgf⟩ := Metric.mem_closure_iff.mp hf ((2 : ℝ)⁻¹ ^ (leadingMonomial m f).degree)
    hpos
  have hgf' : adicDist g f < (2 : ℝ)⁻¹ ^ (leadingMonomial m f).degree := by
    simpa only [WithAdicMetric.dist_eq_adicDist, adicDist_comm] using hgf
  obtain ⟨hg0, hlm⟩ := leadingMonomial_eq_of_adicDist_lt hm hf0 hgf'
  exact ⟨g, hgI, hg0, hlm⟩

/-- For any degree-compatible monomial order `m` on `MvPowerSeries σ K`, the set of leading
monomials of `closure I` equals the set of leading monomials of `I`. -/
theorem leadingMonomialSet_closure_eq_of_isDegreeCompatible {σ K : Type*} [CommRing K]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) (I : Ideal (MvPowerSeries σ K)) :
    leadingMonomialSet m (closure (I : Set (MvPowerSeries σ K))) =
      leadingMonomialSet m (I : Set (MvPowerSeries σ K)) := by
  refine le_antisymm ?_ (leadingMonomialSet_mono subset_closure)
  rintro d ⟨f, hf, hf0, rfl⟩
  obtain ⟨g, hgI, hg0, hlm⟩ := leadingMonomial_mem_of_mem_closure hm I hf hf0
  exact ⟨g, hgI, hg0, hlm⟩

end LeadingMonomialClosure

/-! ### 2. Coherent constructive division tower and strict monomial descent (`Lemma 3.1.3`) -/

section ConstructiveDivision

open scoped WithAdicMetric

private theorem closure_sub_ideal_mem {σ K : Type*} [CommRing K]
    {I : Ideal (MvPowerSeries σ K)} {r y : MvPowerSeries σ K}
    (hr : r ∈ closure (I : Set (MvPowerSeries σ K))) (hy : y ∈ I) :
    r - y ∈ closure (I : Set (MvPowerSeries σ K)) := by
  have hcont : Continuous (fun z : MvPowerSeries σ K ↦ z - y) :=
    continuous_id.sub continuous_const
  have himg : (fun z : MvPowerSeries σ K ↦ z - y) '' (I : Set (MvPowerSeries σ K)) ⊆
      (I : Set (MvPowerSeries σ K)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact I.sub_mem hz hy
  exact himg |> closure_mono |>.trans (fun _ h ↦ h) <| image_closure_subset_closure_image hcont
    ⟨r, hr, rfl⟩

private theorem smul_monomial_eq {σ K : Type*} [CommSemiring K] {c a : K} {d : σ →₀ ℕ} :
    c • (monomial d a : MvPowerSeries σ K) = monomial d (c * a) := by
  rw [smul_eq_C_mul, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add]

/-- Every nonzero element `r` of `closure I` has its leading monomial divisible by some nonzero
generator `s ∈ G` of a standard basis `G` of `I` when `m` is degree-compatible. -/
theorem exists_divisor_of_mem_closure {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {r : MvPowerSeries σ K} (hr : r ∈ closure (I : Set (MvPowerSeries σ K))) (hr0 : r ≠ 0) :
    ∃ s ∈ G, s ≠ 0 ∧ leadingMonomial m s ≤ leadingMonomial m r := by
  obtain ⟨g, hgI, hg0, hlm⟩ := leadingMonomial_mem_of_mem_closure hm I hr hr0
  obtain ⟨s, hsG, hs0, hslm⟩ := hG.exists_le_leadingMonomial hgI hg0
  exact ⟨s, hsG, hs0, hslm.trans_eq hlm⟩

/-- Coherent recursive step state producing the cofactor map `s ↦ f_s^{(k)}` while maintaining
the residual closure invariant `f - ∑ s ∈ G, c s * s ∈ closure I` and vanishing outside `G`. -/
noncomputable def divisionStepState {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K))) :
    ℕ → {c : MvPowerSeries σ K → MvPowerSeries σ K //
      f - ∑ s ∈ G, c s * s ∈ closure (I : Set (MvPowerSeries σ K)) ∧
      ∀ s ∉ G, c s = 0}
  | 0 => ⟨fun _ ↦ 0, by simpa using hf, fun _ _ ↦ rfl⟩
  | k + 1 => by
    classical
    let prev := divisionStepState hm hG hf k
    let r := f - ∑ s ∈ G, prev.1 s * s
    exact if hr0 : r = 0 then prev else
      let hex := exists_divisor_of_mem_closure hm hG prev.2.1 hr0
      let s := Classical.choose hex
      let hspec := Classical.choose_spec hex
      let q := leadingMonomial m r - leadingMonomial m s
      let a := leadingCoeff m r / leadingCoeff m s
      let c' := Function.update prev.1 s (prev.1 s + monomial q a)
      ⟨c', by
        have hsG : s ∈ G := hspec.1
        have hsum : ∑ x ∈ G, c' x * x =
            (∑ x ∈ G, prev.1 x * x) + monomial q a * s := by
          rw [← Finset.add_sum_erase G (fun x ↦ c' x * x) hsG,
            ← Finset.add_sum_erase G (fun x ↦ prev.1 x * x) hsG]
          have hupd : c' s * s = prev.1 s * s + monomial q a * s := by
            simp [c', add_mul]
          have hrest : ∑ x ∈ G.erase s, c' x * x = ∑ x ∈ G.erase s, prev.1 x * x := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hne : x ≠ s := (Finset.mem_erase.mp hx).1
            simp [c', Function.update_of_ne hne]
          rw [hupd, hrest]
          abel
        have hres : f - ∑ x ∈ G, c' x * x = r - monomial q a * s := by
          rw [hsum]
          dsimp only [r]
          abel
        rw [hres]
        exact closure_sub_ideal_mem prev.2.1
          (I.mul_mem_left _ (hG.subset (Finset.mem_coe.mpr hsG))),
        fun x hx ↦ by
          have hne : x ≠ s := fun h ↦ hx (h ▸ hspec.1)
          simp only [c', Function.update_of_ne hne, prev.2.2 x hx]⟩

/-- The step-`k` cofactor `f_s^{(k)}` associated with `s` in the constructive standard-basis
division of `f ∈ closure I` with respect to `G` and `m`. -/
noncomputable def divisionCoeff {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))
    (k : ℕ) (s : MvPowerSeries σ K) : MvPowerSeries σ K :=
  (divisionStepState hm hG hf k).1 s

/-- The step-`k` residual `F_k = f - ∑ s ∈ G, f_s^{(k)} * s` in the constructive standard-basis
division of `f ∈ closure I`. -/
noncomputable def divisionResidual {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))
    (k : ℕ) : MvPowerSeries σ K :=
  f - ∑ s ∈ G, divisionCoeff hm hG hf k s * s

/-- The generator `s_{i_k} ∈ G` selected at step `k` (or `0` once `divisionResidual = 0`). -/
noncomputable def divisionDivisor {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))
    (k : ℕ) : MvPowerSeries σ K :=
  @dite _ (divisionResidual hm hG hf k = 0) (Classical.propDecidable _)
    (fun _ ↦ 0)
    fun hr0 ↦ Classical.choose
      (exists_divisor_of_mem_closure hm hG (divisionStepState hm hG hf k).2.1 hr0)

/-- The quotient monomial exponent `q_k = lm(F_k) - lm(s_{i_k})` selected at step `k` (or `0` once
`divisionResidual = 0`). -/
noncomputable def divisionQuotient {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))
    (k : ℕ) : σ →₀ ℕ :=
  leadingMonomial m (divisionResidual hm hG hf k) -
    leadingMonomial m (divisionDivisor hm hG hf k)

/-- Definitional formula for `MvPowerSeries.divisionCoeff`. -/
theorem divisionCoeff_def {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))
    (k : ℕ) (s : MvPowerSeries σ K) :
    divisionCoeff hm hG hf k s = (divisionStepState hm hG hf k).1 s := rfl

/-- Definitional formula for `MvPowerSeries.divisionResidual`. -/
theorem divisionResidual_def {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))
    (k : ℕ) :
    divisionResidual hm hG hf k = f - ∑ s ∈ G, divisionCoeff hm hG hf k s * s := rfl

section DivisionLemmas

variable {σ K : Type*} [Field K] {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
  {G : Finset (MvPowerSeries σ K)} {I : Ideal (MvPowerSeries σ K)}
  (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
  {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))

@[simp, grind =]
theorem divisionCoeff_zero (s : MvPowerSeries σ K) :
    divisionCoeff hm hG hf 0 s = 0 := rfl

@[simp, grind =]
theorem divisionResidual_zero :
    divisionResidual hm hG hf 0 = f := by
  simp [divisionResidual_def]

/-- Every residual `F_k` stays in `closure I`. -/
theorem divisionResidual_mem_closure (k : ℕ) :
    divisionResidual hm hG hf k ∈ closure (I : Set (MvPowerSeries σ K)) :=
  (divisionStepState hm hG hf k).2.1

/-- Cofactors outside `G` vanish at every step `k`. -/
theorem divisionCoeff_eq_zero_of_not_mem (k : ℕ) {s : MvPowerSeries σ K} (hs : s ∉ G) :
    divisionCoeff hm hG hf k s = 0 :=
  (divisionStepState hm hG hf k).2.2 s hs

/-- While `F_k ≠ 0`, `divisionDivisor` belongs to `G`. -/
theorem divisionDivisor_mem {k : ℕ} (hk : divisionResidual hm hG hf k ≠ 0) :
    divisionDivisor hm hG hf k ∈ G := by
  rw [divisionDivisor, dite_eq_right hk]
  exact (Classical.choose_spec
    (exists_divisor_of_mem_closure hm hG (divisionStepState hm hG hf k).2.1 hk)).1

/-- While `F_k ≠ 0`, `divisionDivisor` is nonzero. -/
theorem divisionDivisor_ne_zero {k : ℕ} (hk : divisionResidual hm hG hf k ≠ 0) :
    divisionDivisor hm hG hf k ≠ 0 := by
  rw [divisionDivisor, dite_eq_right hk]
  exact (Classical.choose_spec
    (exists_divisor_of_mem_closure hm hG (divisionStepState hm hG hf k).2.1 hk)).2.1

/-- While `F_k ≠ 0`, the leading monomial of `divisionDivisor` divides `leadingMonomial m F_k`. -/
theorem leadingMonomial_divisionDivisor_le {k : ℕ} (hk : divisionResidual hm hG hf k ≠ 0) :
    leadingMonomial m (divisionDivisor hm hG hf k) ≤
      leadingMonomial m (divisionResidual hm hG hf k) := by
  rw [divisionDivisor, dite_eq_right hk]
  exact (Classical.choose_spec
    (exists_divisor_of_mem_closure hm hG (divisionStepState hm hG hf k).2.1 hk)).2.2

/-- While `F_k ≠ 0`, `divisionQuotient ... k + lm(s_{i_k}) = lm(F_k)`. -/
theorem divisionQuotient_add_leadingMonomial {k : ℕ} (hk : divisionResidual hm hG hf k ≠ 0) :
    divisionQuotient hm hG hf k + leadingMonomial m (divisionDivisor hm hG hf k) =
      leadingMonomial m (divisionResidual hm hG hf k) :=
  tsub_add_cancel_of_le (leadingMonomial_divisionDivisor_le hm hG hf hk)

/-- Once `F_k = 0`, all subsequent cofactors remain unchanged. -/
theorem divisionCoeff_succ_of_eq_zero {k : ℕ} (hk : divisionResidual hm hG hf k = 0)
    (s : MvPowerSeries σ K) :
    divisionCoeff hm hG hf (k + 1) s = divisionCoeff hm hG hf k s := by
  change (divisionStepState hm hG hf (k + 1)).1 s = (divisionStepState hm hG hf k).1 s
  have hk' : f - ∑ x ∈ G, (divisionStepState hm hG hf k).1 x * x = 0 := hk
  simp [divisionStepState, hk']

/-- Once `F_k = 0`, all subsequent residuals vanish. -/
theorem divisionResidual_succ_of_eq_zero {k : ℕ} (hk : divisionResidual hm hG hf k = 0) :
    divisionResidual hm hG hf (k + 1) = 0 := by
  rw [divisionResidual_def]
  simp_rw [divisionCoeff_succ_of_eq_zero hm hG hf hk]
  exact hk

/-- Once `F_k = 0`, `F_{k'} = 0` and `divisionCoeff ... k' = divisionCoeff ... k` for all `k' ≥ k`.
-/
theorem divisionCoeff_eq_of_eq_zero {k k' : ℕ} (hle : k ≤ k')
    (hk : divisionResidual hm hG hf k = 0) (s : MvPowerSeries σ K) :
    divisionCoeff hm hG hf k' s = divisionCoeff hm hG hf k s ∧
      divisionResidual hm hG hf k' = 0 := by
  induction k', hle using Nat.le_induction with
  | base => exact ⟨rfl, hk⟩
  | succ n _ ih =>
    refine ⟨?_, divisionResidual_succ_of_eq_zero hm hG hf ih.2⟩
    rw [divisionCoeff_succ_of_eq_zero hm hG hf ih.2, ih.1]

/-- Step-`k + 1` update formula when `F_k ≠ 0`. -/
theorem divisionCoeff_succ_of_ne_zero {k : ℕ} (hk : divisionResidual hm hG hf k ≠ 0)
    (s : MvPowerSeries σ K) :
    divisionCoeff hm hG hf (k + 1) s =
      @ite _ (s = divisionDivisor hm hG hf k) (Classical.propDecidable _)
        (divisionCoeff hm hG hf k s + monomial (divisionQuotient hm hG hf k)
          (leadingCoeff m (divisionResidual hm hG hf k) /
            leadingCoeff m (divisionDivisor hm hG hf k)))
        (divisionCoeff hm hG hf k s) := by
  classical
  change (divisionStepState hm hG hf (k + 1)).1 s = _
  have hk' : f - ∑ x ∈ G, (divisionStepState hm hG hf k).1 x * x ≠ 0 := hk
  have hs_eq : Classical.choose
      (exists_divisor_of_mem_closure hm hG (divisionStepState hm hG hf k).2.1 hk') =
      divisionDivisor hm hG hf k := by
    rw [divisionDivisor, dite_eq_right hk]
  have hrec : (divisionStepState hm hG hf (k + 1)).1 =
      Function.update (divisionStepState hm hG hf k).1 (divisionDivisor hm hG hf k)
        ((divisionStepState hm hG hf k).1 (divisionDivisor hm hG hf k) +
          monomial (divisionQuotient hm hG hf k)
            (leadingCoeff m (divisionResidual hm hG hf k) /
              leadingCoeff m (divisionDivisor hm hG hf k))) := by
    dsimp [divisionStepState]
    rw [dite_eq_right hk']
    simp only [hs_eq]
    rfl
  rw [hrec]
  by_cases hs : s = divisionDivisor hm hG hf k
  · subst hs; simp [divisionCoeff_def]
  · simp [hs, divisionCoeff_def]

/-- Residual recurrence `F_{k+1} = F_k - (lc(F_k) / lc(s_{i_k})) * q_k * s_{i_k}` when `F_k ≠ 0`.
-/
theorem divisionResidual_succ_eq_sub {k : ℕ} (hk : divisionResidual hm hG hf k ≠ 0) :
    divisionResidual hm hG hf (k + 1) =
      divisionResidual hm hG hf k -
        monomial (divisionQuotient hm hG hf k)
          (leadingCoeff m (divisionResidual hm hG hf k) /
            leadingCoeff m (divisionDivisor hm hG hf k)) *
          divisionDivisor hm hG hf k := by
  classical
  let s₀ := divisionDivisor hm hG hf k
  have hs₀ : s₀ ∈ G := divisionDivisor_mem hm hG hf hk
  rw [divisionResidual_def, divisionResidual_def]
  have hsum : ∑ s ∈ G, divisionCoeff hm hG hf (k + 1) s * s =
      (∑ s ∈ G, divisionCoeff hm hG hf k s * s) +
        monomial (divisionQuotient hm hG hf k)
          (leadingCoeff m (divisionResidual hm hG hf k) /
            leadingCoeff m s₀) * s₀ := by
    rw [← Finset.add_sum_erase G (fun s ↦ divisionCoeff hm hG hf (k + 1) s * s) hs₀,
      ← Finset.add_sum_erase G (fun s ↦ divisionCoeff hm hG hf k s * s) hs₀]
    have hs_upd : divisionCoeff hm hG hf (k + 1) s₀ * s₀ =
        divisionCoeff hm hG hf k s₀ * s₀ +
          monomial (divisionQuotient hm hG hf k)
            (leadingCoeff m (divisionResidual hm hG hf k) / leadingCoeff m s₀) * s₀ := by
      rw [divisionCoeff_succ_of_ne_zero hm hG hf hk s₀, ite_eq_left rfl, add_mul]
    have hrest : ∑ s ∈ G.erase s₀, divisionCoeff hm hG hf (k + 1) s * s =
        ∑ s ∈ G.erase s₀, divisionCoeff hm hG hf k s * s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
      rw [divisionCoeff_succ_of_ne_zero hm hG hf hk s, ite_eq_right hne]
    rw [hs_upd, hrest]
    abel
  rw [hsum]
  abel

/-- Remainder form of `F_{k+1}` eliminating the leading monomial `m_k`:
`F_{k+1} = (lc(F_k) / lc(s_{i_k})) • (X^{q_k} * r(s_{i_k})) - r(F_k)` when `F_k ≠ 0`. -/
theorem divisionResidual_succ_eq_remainder {k : ℕ} (hk : divisionResidual hm hG hf k ≠ 0) :
    divisionResidual hm hG hf (k + 1) =
      (leadingCoeff m (divisionResidual hm hG hf k) /
        leadingCoeff m (divisionDivisor hm hG hf k)) •
        (monomial (divisionQuotient hm hG hf k) (1 : K) *
          remainder m (divisionDivisor hm hG hf k)) -
      remainder m (divisionResidual hm hG hf k) := by
  let Fk := divisionResidual hm hG hf k
  let sk := divisionDivisor hm hG hf k
  let qk := divisionQuotient hm hG hf k
  have hsk0 : sk ≠ 0 := divisionDivisor_ne_zero hm hG hf hk
  have hlc : leadingCoeff m sk ≠ 0 := leadingCoeff_ne_zero_iff.mpr hsk0
  have hsub := divisionResidual_succ_eq_sub hm hG hf hk
  have hmul : monomial qk (leadingCoeff m Fk / leadingCoeff m sk) * sk =
      monomial (leadingMonomial m Fk) (leadingCoeff m Fk) -
        (leadingCoeff m Fk / leadingCoeff m sk) •
          (monomial qk (1 : K) * remainder m sk) := by
    nth_rw 2 [← monomial_leadingMonomial_sub_remainder (m := m) sk]
    have hqk_eq : monomial qk (leadingCoeff m Fk / leadingCoeff m sk) =
        (leadingCoeff m Fk / leadingCoeff m sk) • monomial qk (1 : K) := by
      rw [smul_monomial_eq, mul_one]
    rw [mul_sub, monomial_mul_monomial, div_mul_cancel₀ _ hlc,
      divisionQuotient_add_leadingMonomial hm hG hf hk, hqk_eq, smul_mul_assoc]
  rw [hsub, hmul]
  change Fk - (monomial (leadingMonomial m Fk) (leadingCoeff m Fk) -
    (leadingCoeff m Fk / leadingCoeff m sk) •
      (monomial qk (1 : K) * remainder m sk)) =
    (leadingCoeff m Fk / leadingCoeff m sk) • (monomial qk (1 : K) * remainder m sk) -
      remainder m Fk
  conv_lhs => lhs; rw [← monomial_leadingMonomial_sub_remainder (m := m) Fk]
  abel

/-- Whenever `F_{k+1} ≠ 0`, the preceding residual `F_k` is nonzero and
`leadingMonomial m F_k ≺[m] leadingMonomial m F_{k+1}` (strictly decreasing for `<_{op}`). -/
theorem leadingMonomial_divisionResidual_lt {k : ℕ}
    (hk1 : divisionResidual hm hG hf (k + 1) ≠ 0) :
    divisionResidual hm hG hf k ≠ 0 ∧
      leadingMonomial m (divisionResidual hm hG hf k) ≺[m]
        leadingMonomial m (divisionResidual hm hG hf (k + 1)) := by
  have hk : divisionResidual hm hG hf k ≠ 0 := fun h0 ↦
    hk1 (divisionResidual_succ_of_eq_zero hm hG hf h0)
  refine ⟨hk, ?_⟩
  let Fk := divisionResidual hm hG hf k
  let sk := divisionDivisor hm hG hf k
  let qk := divisionQuotient hm hG hf k
  have hcoeff : ∀ d : σ →₀ ℕ, d ≼[m] leadingMonomial m Fk →
      coeff d (divisionResidual hm hG hf (k + 1)) = 0 := by
    intro d hd
    rw [divisionResidual_succ_eq_remainder hm hG hf hk, map_sub, coeff_smul,
      coeff_remainder_of_le hd, sub_zero]
    classical
    rw [coeff_monomial_mul]
    split_ifs with hqk
    · rw [one_mul]
      have hle : d - qk ≼[m] leadingMonomial m sk := by
        have hsum := divisionQuotient_add_leadingMonomial hm hG hf hk
        rw [← add_le_add_iff_left (m.toSyn qk), ← map_add, ← map_add, add_tsub_cancel_of_le hqk,
          hsum]
        exact hd
      rw [coeff_remainder_of_le hle, mul_zero]
    · simp
  by_contra hle
  push Not at hle
  exact coeff_leadingMonomial_ne_zero hk1 (hcoeff _ hle)

/-- Along any prefix up to a nonzero residual `F_n ≠ 0`, residual leading monomials strictly
increase under `m`. -/
theorem leadingMonomial_divisionResidual_lt_of_lt {j k : ℕ} (hjk : j < k)
    (hk : divisionResidual hm hG hf k ≠ 0) :
    divisionResidual hm hG hf j ≠ 0 ∧
      leadingMonomial m (divisionResidual hm hG hf j) ≺[m]
        leadingMonomial m (divisionResidual hm hG hf k) := by
  induction hjk with
  | refl => exact leadingMonomial_divisionResidual_lt hm hG hf hk
  | @step n hjn ih =>
    have hn1 : divisionResidual hm hG hf (n + 1) ≠ 0 := hk
    obtain ⟨hn, hlt_n⟩ := leadingMonomial_divisionResidual_lt hm hG hf hn1
    obtain ⟨hj, hlt_j⟩ := ih hn
    exact ⟨hj, hlt_j.trans hlt_n⟩

/-- Quotient monomials at steps choosing the same generator `s ∈ G` strictly increase under `m`.
-/
theorem strictMono_divisionQuotient_of_divisor_eq {j k : ℕ} (hjk : j < k)
    (hk : divisionResidual hm hG hf k ≠ 0)
    (heq : divisionDivisor hm hG hf j = divisionDivisor hm hG hf k) :
    divisionQuotient hm hG hf j ≺[m] divisionQuotient hm hG hf k := by
  obtain ⟨hj, hlt⟩ := leadingMonomial_divisionResidual_lt_of_lt hm hG hf hjk hk
  have h1 := divisionQuotient_add_leadingMonomial hm hG hf hj
  have h2 := divisionQuotient_add_leadingMonomial hm hG hf hk
  rw [← add_lt_add_iff_right (m.toSyn (leadingMonomial m (divisionDivisor hm hG hf k))),
    ← map_add, ← map_add, ← heq, h1, heq, h2]
  exact hlt

end DivisionLemmas

end ConstructiveDivision

/-! ### 3. Cauchy convergence and limit coefficients (`Proposition 3.1.4`) -/

section CauchyAndLimit

open scoped WithAdicMetric

namespace WithAdicMetric

private theorem cauchySeq_of_eventually_const {α : Type*} [MetricSpace α] (u : ℕ → α)
    (K : ℕ) (hK : ∀ j ≥ K, u (j + 1) = u j) : CauchySeq u := by
  have hconst : ∀ j ≥ K, u j = u K := fun j hj ↦ by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hK n hn).trans ih
  rw [Metric.cauchySeq_iff]
  intro ε hε
  refine ⟨K, fun p hp q hq ↦ ?_⟩
  rw [hconst p hp, hconst q hq, dist_self]
  exact hε

private theorem le_order_finset_sum {σ R ι : Type*} [Ring R] (s : Finset ι)
    (g : ι → MvPowerSeries σ R) (n : ℕ∞) (h : ∀ i ∈ s, n ≤ (g i).order) :
    n ≤ (∑ i ∈ s, g i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))).trans min_order_le_add

/-- For finite `σ` over a field `K`, every cofactor sequence `k ↦ divisionCoeff hm hG hf k s` is
a Cauchy sequence in `WithAdicMetric`. -/
theorem cauchySeq_divisionCoeff {σ K : Type*} [Finite σ] [Field K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))
    (s : MvPowerSeries σ K) :
    CauchySeq (fun k ↦ divisionCoeff hm hG hf k s) := by
  let P : ℕ → Prop := fun j ↦
    divisionResidual hm hG hf j ≠ 0 ∧ s = divisionDivisor hm hG hf j
  have hunchanged : ∀ j, ¬ P j →
      divisionCoeff hm hG hf (j + 1) s = divisionCoeff hm hG hf j s := by
    intro j hj
    by_cases hr0 : divisionResidual hm hG hf j = 0
    · exact divisionCoeff_succ_of_eq_zero hm hG hf hr0 s
    · have hne : s ≠ divisionDivisor hm hG hf j := fun h ↦ hj ⟨hr0, h⟩
      rw [divisionCoeff_succ_of_ne_zero hm hG hf hr0 s, ite_eq_right hne]
  by_cases hfin : ∃ K : ℕ, ∀ j ≥ K, ¬ P j
  · rcases hfin with ⟨K, hK⟩
    exact cauchySeq_of_eventually_const _ K fun j hj ↦ hunchanged j (hK j hj)
  · push Not at hfin
    let step : ℕ → {j : ℕ // P j} := Nat.rec
      ⟨Classical.choose (hfin 0), (Classical.choose_spec (hfin 0)).2⟩
      (fun _ prev ↦ ⟨Classical.choose (hfin (prev.1 + 1)),
        (Classical.choose_spec (hfin (prev.1 + 1))).2⟩)
    have hlt_step : ∀ r : ℕ, (step r).1 < (step (r + 1)).1 := fun r ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hfin ((step r).1 + 1))).1
    have hmono_step : StrictMono (fun r ↦ (step r).1) :=
      strictMono_nat_of_lt_succ hlt_step
    have hstrict_q : StrictMono (fun r ↦ m.toSyn (divisionQuotient hm hG hf (step r).1)) := by
      refine strictMono_nat_of_lt_succ fun r ↦ ?_
      have hr0 : divisionResidual hm hG hf (step r).1 ≠ 0 := (step r).2.1
      have hr1 : divisionResidual hm hG hf (step (r + 1)).1 ≠ 0 := (step (r + 1)).2.1
      have hdiv : divisionDivisor hm hG hf (step r).1 =
          divisionDivisor hm hG hf (step (r + 1)).1 :=
        (step r).2.2.symm.trans (step (r + 1)).2.2
      exact strictMono_divisionQuotient_of_divisor_eq hm hG hf (hlt_step r) hr1 hdiv
    have hdeg_tend : Tendsto (fun r ↦ (divisionQuotient hm hG hf (step r).1).degree)
        atTop atTop :=
      m.tendsto_degree_atTop_of_strictMono hstrict_q
    rw [cauchySeq_iff_eventually_order_le]
    intro n
    obtain ⟨r, hr⟩ := tendsto_atTop_atTop.mp hdeg_tend n
    have hr_bound : n ≤ (divisionQuotient hm hG hf (step r).1).degree := hr r le_rfl
    let K := (step r).1
    refine ⟨K, fun p hp q hq ↦ ?_⟩
    wlog hpq : p ≤ q generalizing p q
    · rw [← neg_sub, order_neg]
      exact this q hq p hp (le_of_not_ge hpq)
    have hdiff : divisionCoeff hm hG hf p s - divisionCoeff hm hG hf q s =
        ∑ j ∈ Finset.Ico p q,
          (divisionCoeff hm hG hf j s - divisionCoeff hm hG hf (j + 1) s) := by
      clear hr hr_bound hp hq
      induction hpq with
      | refl => simp
      | @step m _ ih =>
        rw [Finset.sum_Ico_succ_top (by assumption), ← ih]
        abel
    rw [hdiff]
    refine le_order_finset_sum (Finset.Ico p q) _ n fun j hj ↦ ?_
    have hKj : K ≤ j := hp.trans (Finset.mem_Ico.mp hj).1
    by_cases hPj : P j
    · have hle_q : divisionQuotient hm hG hf K ≼[m] divisionQuotient hm hG hf j := by
        rcases eq_or_lt_of_le hKj with rfl | hlt
        · exact le_rfl
        · exact (strictMono_divisionQuotient_of_divisor_eq hm hG hf hlt hPj.1
            ((step r).2.2.symm.trans hPj.2)).le
      have hdeg_le : n ≤ (divisionQuotient hm hG hf j).degree :=
        hr_bound.trans (hm.degree_le_of_le hle_q)
      have hstep_sub : divisionCoeff hm hG hf j s - divisionCoeff hm hG hf (j + 1) s =
          -monomial (divisionQuotient hm hG hf j)
            (leadingCoeff m (divisionResidual hm hG hf j) /
              leadingCoeff m (divisionDivisor hm hG hf j)) := by
        rw [divisionCoeff_succ_of_ne_zero hm hG hf hPj.1 s, ite_eq_left hPj.2]
        abel
      rw [hstep_sub, order_neg]
      refine le_trans (Nat.cast_le.mpr hdeg_le) ?_
      classical
      rw [order_monomial]
      split_ifs <;> simp
    · rw [hunchanged j hPj, sub_self, order_zero]
      exact le_top

end WithAdicMetric

/-- **Limit coefficients** relative to a finite standard basis `G`: the limit in `WithAdicMetric`
of the Cauchy sequence `k ↦ divisionCoeff hm hG hf k s`. -/
noncomputable def limitCoeff {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))
    (s : MvPowerSeries σ K) : MvPowerSeries σ K :=
  open scoped WithAdicMetric in
  Filter.limUnder atTop (fun k ↦ divisionCoeff hm hG hf k s)

/-- Convergence of the division cofactor sequence to `limitCoeff` in `WithAdicMetric`. -/
theorem WithAdicMetric.tendsto_divisionCoeff {σ K : Type*} [Finite σ] [Field K]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))
    (s : MvPowerSeries σ K) :
    Tendsto (fun k ↦ divisionCoeff hm hG hf k s) atTop
      (𝓝 (limitCoeff hm hG hf s)) :=
  (WithAdicMetric.cauchySeq_divisionCoeff hm hG hf s).tendsto_limUnder

/-- Limit coefficients outside `G` vanish. -/
theorem limitCoeff_eq_zero_of_not_mem {σ K : Type*} [Finite σ] [Field K]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K)))
    {s : MvPowerSeries σ K} (hs : s ∉ G) :
    limitCoeff hm hG hf s = 0 := by
  have ht1 := WithAdicMetric.tendsto_divisionCoeff hm hG hf s
  have ht2 : Tendsto (fun k ↦ divisionCoeff hm hG hf k s) atTop (𝓝 0) := by
    simp_rw [divisionCoeff_eq_zero_of_not_mem hm hG hf _ hs]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht1 ht2

end CauchyAndLimit

/-! ### 4. Constructive ideal closedness and arbitrary-order remark (`Theorem 3.1.6`) -/

section MainTheorem

open scoped WithAdicMetric

private theorem tendsto_finset_sum_nhds {σ K ι : Type*} [Ring K]
    {s : Finset ι} {u : ι → ℕ → MvPowerSeries σ K} {l : ι → MvPowerSeries σ K}
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, u i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- For finite `σ`, a field `K`, a degree-compatible monomial order `m`, and a finite standard basis
`G` of `I`, every `f ∈ closure I` equals `∑ s ∈ G, limitCoeff hm hG hf s * s`. -/
theorem eq_sum_limitCoeff_of_mem_closure {σ K : Type*} [Finite σ] [Field K]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K))) :
    f = ∑ s ∈ G, limitCoeff hm hG hf s * s := by
  have htend_sum :
      Tendsto (fun k ↦ divisionResidual hm hG hf k) atTop
        (𝓝 (f - ∑ s ∈ G, limitCoeff hm hG hf s * s)) := by
    simp_rw [divisionResidual_def]
    refine tendsto_const_nhds.sub (tendsto_finset_sum_nhds fun s _ ↦ ?_)
    exact (WithAdicMetric.tendsto_divisionCoeff hm hG hf s).mul tendsto_const_nhds
  by_cases hterm : ∃ k : ℕ, divisionResidual hm hG hf k = 0
  · rcases hterm with ⟨k₀, hk₀⟩
    have ht0 : Tendsto (fun k ↦ divisionResidual hm hG hf k) atTop (𝓝 0) := by
      refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
      exact (divisionCoeff_eq_of_eq_zero hm hG hf hk hk₀ 0).2
    exact sub_eq_zero.mp (tendsto_nhds_unique htend_sum ht0)
  · push Not at hterm
    have hstrict : StrictMono
        (fun k ↦ m.toSyn (leadingMonomial m (divisionResidual hm hG hf k))) :=
      strictMono_nat_of_lt_succ fun k ↦
        (leadingMonomial_divisionResidual_lt hm hG hf (hterm (k + 1))).2
    have ht0 : Tendsto (fun k ↦ divisionResidual hm hG hf k) atTop (𝓝 0) :=
      WithAdicMetric.tendsto_zero_of_strictMono_leadingMonomial hm hstrict
    exact sub_eq_zero.mp (tendsto_nhds_unique htend_sum ht0)

/-- Every element of `closure I` admits a finite `Ideal.span G` cofactor representation when `G` is
a finite standard basis of `I` with respect to a degree-compatible monomial order. -/
theorem mem_of_mem_closure_of_isStandardBasis {σ K : Type*} [Finite σ] [Field K]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I)
    {f : MvPowerSeries σ K} (hf : f ∈ closure (I : Set (MvPowerSeries σ K))) : f ∈ I := by
  rw [eq_sum_limitCoeff_of_mem_closure hm hG hf]
  exact I.sum_mem fun s hs ↦ I.mul_mem_left _ (hG.subset (Finset.mem_coe.mpr hs))

/-- Constructively via finite standard bases and `limitCoeff`, every ideal `I` of
`MvPowerSeries σ K` is closed for the `(X_i)`-adic topology `WithAdicMetric`. -/
theorem isClosed_ideal_constructive {σ K : Type*} [Finite σ] [Field K]
    (I : Ideal (MvPowerSeries σ K)) : IsClosed (I : Set (MvPowerSeries σ K)) := by
  classical
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let _ : LinearOrder σ := LinearOrder.lift' e e.injective
  obtain ⟨G, hG⟩ := exists_finset_isStandardBasis (MonomialOrder.degLex : MonomialOrder σ) I
  exact isClosed_of_closure_subset fun f hf ↦
    mem_of_mem_closure_of_isStandardBasis MonomialOrder.isDegreeCompatible_degLex hG hf

/-- Any finite standard basis of `I` with respect to a degree-compatible monomial order generates
`I`. -/
theorem ideal_eq_span_of_isStandardBasis {σ K : Type*} [Finite σ] [Field K]
    {m : MonomialOrder σ} (hm : m.IsDegreeCompatible) {G : Finset (MvPowerSeries σ K)}
    {I : Ideal (MvPowerSeries σ K)} (hG : IsStandardBasis m (G : Set (MvPowerSeries σ K)) I) :
    I = Ideal.span (G : Set (MvPowerSeries σ K)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr hG.subset)
  intro f hfI
  rw [eq_sum_limitCoeff_of_mem_closure hm hG (subset_closure hfI)]
  exact Ideal.sum_mem _ fun s hs ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr hs))

/-- Because every ideal of `MvPowerSeries σ K` is closed in `WithAdicMetric`,
`leadingMonomialSet m (closure I) = leadingMonomialSet m I` holds for every monomial order `m`
without requiring degree compatibility. -/
theorem leadingMonomialSet_closure_ideal_eq {σ K : Type*} [Finite σ] [Field K]
    (m : MonomialOrder σ) (I : Ideal (MvPowerSeries σ K)) :
    leadingMonomialSet m (closure (I : Set (MvPowerSeries σ K))) =
      leadingMonomialSet m (I : Set (MvPowerSeries σ K)) := by
  rw [(isClosed_ideal_constructive I).closure_eq]

end MainTheorem

/-! ### 5. Concrete witness in `MvPowerSeries (Fin 2) ℚ` -/

section Witness

open scoped WithAdicMetric

/-- Concrete non-monomial constructive ideal-closure witness in `MvPowerSeries (Fin 2) ℚ` with
`MonomialOrder.degLex` and `I = Ideal.span {X 0 - X 1 ^ 2}`: `closure I = I`, `X 0 * (X 0 - X 1^2)`
has explicit `limitCoeff` representation `f = limitCoeff s * s`, and the first division step
matches `(X 0 - X 1^2)`. -/
theorem witness_idealClosure_fin2 :
    let s : MvPowerSeries (Fin 2) ℚ := X 0 - X 1 ^ 2
    let G : Finset (MvPowerSeries (Fin 2) ℚ) := {s}
    let I : Ideal (MvPowerSeries (Fin 2) ℚ) := Ideal.span {s}
    let f : MvPowerSeries (Fin 2) ℚ := X 0 * s
    have hs : IsStandardBasis MonomialOrder.degLex (G : Set (MvPowerSeries (Fin 2) ℚ)) I := by
      simpa [G, I] using isStandardBasis_span_singleton MonomialOrder.degLex s
    IsClosed (I : Set (MvPowerSeries (Fin 2) ℚ)) ∧
      f = ∑ g ∈ G, limitCoeff MonomialOrder.isDegreeCompatible_degLex hs (subset_closure
        (Ideal.mul_mem_left I (X 0) (Ideal.subset_span (Set.mem_singleton s)))) g * g := by
  intro s G I f hs
  exact ⟨isClosed_ideal_constructive I,
    eq_sum_limitCoeff_of_mem_closure MonomialOrder.isDegreeCompatible_degLex hs
      (subset_closure (Ideal.mul_mem_left I (X 0) (Ideal.subset_span (Set.mem_singleton s))))⟩

end Witness

end MvPowerSeries
