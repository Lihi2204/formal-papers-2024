module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2412_08354.Defs
public import Papers.arxiv_2412_08354.NewtonPolyhedron

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2412_08354.StationaryPhase
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Explicit 5-adic Counterexample to Printed Corollary `main-cor` in `arXiv:2412.08354`

Explicit `ℚ_[5]` helpers and counterexample refuting the literal printed sign in Corollary
`main-cor` (`1 - q^{-c_{a_i,b_j}(s)}` instead of `1 - q^{c_{a_i,b_j}(s)}`) of Quy Thuong Lê and
Hoang Long Nguyen, *The Igusa local zeta function of certain Thom-Sebastiani type functions*
(`arXiv:2412.08354`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_08354.cor_main_witness_hypotheses`
* `Papers.arxiv_2412_08354.cor_main_printed_false`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`): L862--868 (`main-cor`).
-/

public section

open Filter MeasureTheory Measure Set ValuativeRel
open scoped ENNReal NNReal Polynomial Pointwise Topology

namespace Papers.arxiv_2412_08354

section PadicCounterexampleHelpers

/-- Ultrametric negation invariance for `TauCeti.normalizedAbsoluteValue`. -/
theorem abs_neg_eq {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (y : K) :
    TauCeti.normalizedAbsoluteValue K (-y) = TauCeti.normalizedAbsoluteValue K y := by
  have hsq : (TauCeti.normalizedAbsoluteValue K (-1) : ℚ) *
      TauCeti.normalizedAbsoluteValue K (-1) = 1 := by
    exact_mod_cast (map_mul (TauCeti.normalizedAbsoluteValue K) (-1) (-1)).symm.trans (by simp)
  have h1 : TauCeti.normalizedAbsoluteValue K (-1) = 1 := NNRat.coe_inj.mp <| sub_eq_zero.mp
    ((mul_eq_zero.mp (by linarith : ((TauCeti.normalizedAbsoluteValue K (-1) : ℚ) - 1) *
      ((TauCeti.normalizedAbsoluteValue K (-1) : ℚ) + 1) = 0)).resolve_right
      (by linarith [(TauCeti.normalizedAbsoluteValue K (-1)).coe_nonneg]))
  rw [← neg_one_mul y, map_mul, h1, one_mul]

/-- Strict ultrametric triangle equality when `|y| < |x|`. -/
theorem abs_add_eq_left_of_lt {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x y : K}
    (h : TauCeti.normalizedAbsoluteValue K y < TauCeti.normalizedAbsoluteValue K x) :
    TauCeti.normalizedAbsoluteValue K (x + y) = TauCeti.normalizedAbsoluteValue K x := by
  refine le_antisymm
    ((TauCeti.isNonarchimedean_normalizedAbsoluteValue x y).trans (max_le le_rfl h.le)) ?_
  have htri := TauCeti.isNonarchimedean_normalizedAbsoluteValue (x + y) (-y)
  rw [add_neg_cancel_right, abs_neg_eq] at htri
  exact (le_max_iff.mp htri).elim id fun hle ↦ absurd (lt_of_le_of_lt hle h) (lt_irrefl _)

/-- Strict ultrametric triangle equality when `|x| < |y|`. -/
theorem abs_add_eq_right_of_lt {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x y : K}
    (h : TauCeti.normalizedAbsoluteValue K x < TauCeti.normalizedAbsoluteValue K y) :
    TauCeti.normalizedAbsoluteValue K (x + y) = TauCeti.normalizedAbsoluteValue K y := by
  rw [add_comm]; exact abs_add_eq_left_of_lt h

private lemma abs_add_le_of_le {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x y : K} {r : ℝ}
    (hx : (TauCeti.normalizedAbsoluteValue K x : ℝ) ≤ r)
    (hy : (TauCeti.normalizedAbsoluteValue K y : ℝ) ≤ r) :
    (TauCeti.normalizedAbsoluteValue K (x + y) : ℝ) ≤ r :=
  (NNRat.cast_le.mpr (TauCeti.isNonarchimedean_normalizedAbsoluteValue x y)).trans
    (by rw [NNRat.cast_max]; exact max_le hx hy)

/-- Every nonzero element of `𝒪[K]` lies in `TauCeti.valuationSphere K (k : ℤ)` for some
`k : ℕ`. -/
theorem exists_valuationSphere_nat {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x : K}
    (hx : x ∈ (𝒪[K] : Set K)) (hx0 : x ≠ 0) :
    ∃ k : ℕ, x ∈ TauCeti.valuationSphere K (k : ℤ) := by
  let u := Units.mk0 x hx0
  have hnn : 0 ≤ (TauCeti.normalizedValuation K u).toAdd :=
    (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mp (by simpa [u] using hx)
  refine ⟨(TauCeti.normalizedValuation K u).toAdd.toNat, ?_⟩
  rw [TauCeti.mem_valuationSphere_iff, show TauCeti.normalizedValuationWithZero K x =
      ((TauCeti.normalizedValuation K u : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
    from by simpa [u] using TauCeti.normalizedValuationWithZero_coe u,
    WithZero.exp_eq_coe_ofAdd, Int.toNat_of_nonneg hnn, ofAdd_toAdd]

/-- Value of `TauCeti.normalizedAbsoluteValue ℚ_[p]` on the valuation sphere of level `k`. -/
theorem abs_on_sphere_padic (p : ℕ) [Fact p.Prime] {k : ℕ} {x : ℚ_[p]}
    (hx : x ∈ TauCeti.valuationSphere ℚ_[p] (k : ℤ)) :
    TauCeti.normalizedAbsoluteValue ℚ_[p] x = (p : ℚ≥0)⁻¹ ^ k := by
  have h := TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hx
  rw [Padic.natCard_residueField p, zpow_neg, zpow_natCast, ← inv_pow] at h; exact_mod_cast h

/-- Power identity `(5 : ℂ) ^ (-(n : ℂ) * s) = ((5 : ℂ) ^ (-s)) ^ n`. -/
theorem cpow_neg_nat_mul_five (n : ℕ) (s : ℂ) :
    (5 : ℂ) ^ (-(n : ℂ) * s) = ((5 : ℂ) ^ (-s)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show -((n : ℂ) + 1) * s = -(n : ℂ) * s + (-s) by ring,
      Complex.cpow_add _ _ (by norm_num), ih, pow_succ]

/-- Real-to-complex power conversion `((5⁻¹ ^ n : ℝ) : ℂ) ^ s = ((5 : ℂ) ^ (-s)) ^ n`. -/
theorem cpow_inv_five_pow (n : ℕ) (s : ℂ) :
    (((5 : ℝ)⁻¹ ^ n : ℝ) : ℂ) ^ s = ((5 : ℂ) ^ (-s)) ^ n := by
  have hpos : (0 : ℝ) < (5 : ℝ)⁻¹ ^ n := by positivity
  have h5 : ((5 : ℝ)⁻¹ ^ n : ℝ) = (5 : ℝ) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, h5, Real.log_rpow (by norm_num), Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_log (by norm_num),
    show ((5 : ℝ) : ℂ) = 5 by norm_num, ← cpow_neg_nat_mul_five,
    Complex.cpow_def_of_ne_zero (by norm_num : (5 : ℂ) ≠ 0)]
  congr 1; ring

/-- Power identity `(5 : ℂ) ^ (-1 - s) = (1 / 5) * (5 : ℂ) ^ (-s)`. -/
theorem cpow_neg_one_sub_five (s : ℂ) :
    (5 : ℂ) ^ (-1 - s) = (1 / 5 : ℂ) * (5 : ℂ) ^ (-s) := by
  rw [show (-1 - s : ℂ) = (-1 : ℂ) + (-s) by ring, Complex.cpow_add _ _ (by norm_num),
    Complex.cpow_neg_one, one_div]

/-- Removing `{0}` does not change the normalized additive Haar measure on `K`. -/
theorem localAddHaar_sdiff_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (S : Set K) : TauCeti.localAddHaar K (S \ {0}) = TauCeti.localAddHaar K S :=
  measure_congr (MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun _ h ↦ h.2 h.1.1) measure_empty,
     measure_mono_null (fun _ hx ↦ by_contra fun hne ↦ hx.2 ⟨hx.1, hne⟩)
       (TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField _ 0)⟩)

/-- Singleton valuation region on `Fin 1`. -/
theorem valuationRegion_fin1_singleton {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (k : ℕ) :
    valuationRegion K {fun _ : Fin 1 ↦ (k : ℝ)} =
      Set.univ.pi fun _ : Fin 1 ↦ TauCeti.valuationSphere K (k : ℤ) := by
  ext x; simp only [mem_valuationRegion_iff, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  exact ⟨fun ⟨k', hk', hx⟩ i ↦ by
      rw [Fin.eq_zero i, ← Nat.cast_injective (congr_fun hk' 0)]; exact hx 0,
    fun hx ↦ ⟨fun _ ↦ k, rfl, hx⟩⟩

private lemma valuationRegion_fin1_pos {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    valuationRegion K {b : Fin 1 → ℝ | 0 < b 0} =
      Set.univ.pi fun _ : Fin 1 ↦ TauCeti.valuationBall K 1 \ {0} := by
  ext x; simp only [mem_valuationRegion_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk, hx⟩ i ↦ ?_, fun hx ↦ ?_⟩
  · rw [Fin.eq_zero i]
    exact ⟨TauCeti.mem_valuationBall_iff.mpr (Or.inr (by
      rw [TauCeti.mem_valuationSphere_iff.mp (hx 0), WithZero.exp_le_exp]
      have : 0 < k 0 := Nat.cast_pos.mp hk; omega)),
      fun h0 ↦ TauCeti.zero_notMem_valuationSphere (k 0 : ℤ) (h0 ▸ hx 0)⟩
  · have hmem : (x 0) ∈ (𝒪[K] : Set K) := by
      rw [← TauCeti.valuationBall_zero (K := K),
        TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le]
      have hq : 1 ≤ (Nat.card 𝓀[K] : ℚ≥0) := by exact_mod_cast Nat.card_pos
      simpa using (TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp (hx 0).1).trans
        (by rw [zpow_neg_one]; exact inv_le_one_of_one_le₀ hq)
    obtain ⟨k, hk⟩ := exists_valuationSphere_nat hmem (hx 0).2
    have hk0 : 0 < k := by
      by_contra h; obtain rfl : k = 0 := by omega
      rcases TauCeti.mem_valuationBall_iff.mp (hx 0).1 with h0 | hle
      · exact (hx 0).2 h0
      · rw [TauCeti.mem_valuationSphere_iff.mp hk, WithZero.exp_le_exp] at hle; omega
    exact ⟨fun _ ↦ k, by exact_mod_cast hk0, fun i ↦ by rw [Fin.eq_zero i]; exact hk⟩

/-- Characterization of `valuationRegion K (nonnegOrthant ι)` as nonzero integer tuples. -/
theorem valuationRegion_nonnegOrthant_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (ι : Type*) :
    valuationRegion K (nonnegOrthant ι) = Set.univ.pi fun _ : ι ↦ (𝒪[K] : Set K) \ {0} := by
  ext x; simp only [mem_valuationRegion_iff, mem_nonnegOrthant_iff, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk, hx⟩ i ↦ ⟨TauCeti.mem_integerBox.mp (valuationRegion_subset_integerBox
      (K := K) (nonnegOrthant ι) ((mem_valuationRegion_iff K).mpr ⟨k,
        (mem_nonnegOrthant_iff).mpr hk, hx⟩)) i,
      fun h0 ↦ TauCeti.zero_notMem_valuationSphere (k i : ℤ) (h0 ▸ hx i)⟩, fun hx ↦ ?_⟩
  choose k hk using fun i ↦ exists_valuationSphere_nat (hx i).1 (hx i).2
  exact ⟨k, fun _ ↦ Nat.cast_nonneg _, hk⟩

/-- Haar measure of a single valuation sphere of level `k` in `ℚ_[5]`. -/
theorem measure_sphere_five_toReal (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (hp : p = 5) (k : ℕ) : (localSpaceHaar ℚ_[p] (Fin 1)
      (valuationRegion ℚ_[p] {fun _ : Fin 1 ↦ (k : ℝ)})).toReal = (4 / 5 : ℝ) * 5⁻¹ ^ k := by
  subst hp; rw [valuationRegion_fin1_singleton, localSpaceHaar_def, Measure.pi_pi,
    Fintype.prod_unique, TauCeti.localAddHaar_valuationSphere, Padic.natCard_residueField 5,
    ENNReal.zpow_neg, zpow_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (by norm_num) (by norm_num), ENNReal.toReal_one]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, inv_pow]; norm_num

/-- Haar measure of `{x ∈ 𝒪[ℚ_[5]] \ {0} | 0 < v(x)}`. -/
theorem measure_pos_five_toReal (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] (hp : p = 5) : (localSpaceHaar ℚ_[p] (Fin 1)
      (valuationRegion ℚ_[p] {b : Fin 1 → ℝ | 0 < b 0})).toReal = (1 / 5 : ℝ) := by
  subst hp; rw [valuationRegion_fin1_pos, localSpaceHaar_def, Measure.pi_pi, Fintype.prod_unique,
    localAddHaar_sdiff_zero, TauCeti.localAddHaar_valuationBall, Padic.natCard_residueField 5,
    zpow_neg_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]; norm_num

/-- Product Haar measure of `valuationRegion K (prodRegion A B)`. -/
theorem measure_prodRegion {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A : Set (ι → ℝ)) (B : Set (κ → ℝ)) :
    localSpaceHaar K (ι ⊕ κ) (valuationRegion K (prodRegion A B)) =
      localSpaceHaar K ι (valuationRegion K A) * localSpaceHaar K κ (valuationRegion K B) := by
  have _ : SigmaFinite (localSpaceHaar K κ) := sigmaFinite_localSpaceHaar κ
  rw [valuationRegion_prodRegion]
  change localSpaceHaar K (ι ⊕ κ) (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ K) ⁻¹' _) = _
  rw [(measurePreserving_sumPiEquivProdPi_localSpaceHaar (K := K) ι κ).measure_preimage
    (MeasurableSet.prod (measurableSet_valuationRegion A)
      (measurableSet_valuationRegion B)).nullMeasurableSet, Measure.prod_prod]

/-- Evaluation of `igusaZetaRegion` on a product region where `|F|` is constant. -/
theorem igusaZetaRegion_const_on_prodRegion {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Set (ι → ℝ)) (B : Set (κ → ℝ))
    (F : MvPolynomial (ι ⊕ κ) 𝒪[K]) (r : ℝ)
    (hr : ∀ z ∈ valuationRegion K (prodRegion A B),
      (TauCeti.normalizedAbsoluteValue K (evalInt F z) : ℝ) = r) (s : ℂ) :
    igusaZetaRegion K (prodRegion A B) F s =
      ((localSpaceHaar K ι (valuationRegion K A)).toReal *
        (localSpaceHaar K κ (valuationRegion K B)).toReal : ℂ) * (r : ℂ) ^ s := by
  rw [igusaZetaRegion_def, igusaZetaSet_def,
    setIntegral_congr_fun (measurableSet_valuationRegion (prodRegion A B))
      fun z hz ↦ by rw [igusaIntegrand_def, hr z hz],
    setIntegral_const, Measure.real, measure_prodRegion, ENNReal.toReal_mul, ← Complex.coe_smul]
  push_cast; simp [smul_eq_mul]

/-- Left distributivity of `prodRegion` over union. -/
theorem prodRegion_union_left {ι κ : Type*} (A₁ A₂ : Set (ι → ℝ)) (B : Set (κ → ℝ)) :
    prodRegion (A₁ ∪ A₂) B = prodRegion A₁ B ∪ prodRegion A₂ B := by
  ext z; simp only [mem_prodRegion_iff, Set.mem_union]; tauto

/-- Right distributivity of `prodRegion` over union. -/
theorem prodRegion_union_right {ι κ : Type*} (A : Set (ι → ℝ)) (B₁ B₂ : Set (κ → ℝ)) :
    prodRegion A (B₁ ∪ B₂) = prodRegion A B₁ ∪ prodRegion A B₂ := by
  ext z; simp only [mem_prodRegion_iff, Set.mem_union]; tauto

/-- Left disjointness preservation for `prodRegion`. -/
theorem prodRegion_disjoint_left {ι κ : Type*} {A₁ A₂ : Set (ι → ℝ)}
    (h : Disjoint A₁ A₂) (B : Set (κ → ℝ)) : Disjoint (prodRegion A₁ B) (prodRegion A₂ B) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    Set.disjoint_left.mp h (mem_prodRegion_iff.mp h₁).1 (mem_prodRegion_iff.mp h₂).1

/-- Right disjointness preservation for `prodRegion`. -/
theorem prodRegion_disjoint_right {ι κ : Type*} (A : Set (ι → ℝ)) {B₁ B₂ : Set (κ → ℝ)}
    (h : Disjoint B₁ B₂) : Disjoint (prodRegion A B₁) (prodRegion A B₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    Set.disjoint_left.mp h (mem_prodRegion_iff.mp h₁).2 (mem_prodRegion_iff.mp h₂).2

/-- Support of the monomial `X 0 ^ d`. -/
theorem support_X0_pow {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    {d : ℕ} : (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) R).support =
      {Finsupp.single (0 : Fin n) d} := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial]; simp

/-- Newton polyhedron of `X 0 ^ d`. -/
theorem newtonPolyhedron_X0_pow {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    {d : ℕ} : newtonPolyhedron (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) R) =
      {x : Fin n → ℝ | (d : ℝ) ≤ x 0 ∧ ∀ i, 0 ≤ x i} := by
  classical
  have hconv : Convex ℝ {x : Fin n → ℝ | (d : ℝ) ≤ x 0 ∧ ∀ i, 0 ≤ x i} := fun x hx y hy a b ha hb
      hab ↦ ⟨by change (d : ℝ) ≤ a * x 0 + b * y 0
                have hd : (d : ℝ) = a * d + b * d := by rw [← add_mul, hab, one_mul]
                linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb],
      fun i ↦ add_nonneg (mul_nonneg ha (hx.2 i)) (mul_nonneg hb (hy.2 i))⟩
  have himg : (⋃ ω ∈ (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) R).support,
        (fun y ↦ MvPolynomial.exponentCast ω + y) '' nonnegOrthant (Fin n)) =
      {x : Fin n → ℝ | (d : ℝ) ≤ x 0 ∧ ∀ i, 0 ≤ x i} := by
    rw [support_X0_pow]; ext x; simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop,
      exists_eq_left, Set.mem_image, mem_nonnegOrthant_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hx0, hxn⟩ ↦ ⟨fun i ↦ if i = 0 then x 0 - d else x i,
      fun i ↦ by dsimp only; split_ifs <;> [linarith; exact hxn i], funext fun i ↦ ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨by simpa [MvPolynomial.exponentCast_apply] using hy 0, fun i ↦ add_nonneg ?_ (hy i)⟩
      by_cases hi : 0 = i <;> simp [MvPolynomial.exponentCast_apply, hi]
    · by_cases hi : i = 0
      · subst hi; simp
      · simp [Pi.add_apply, MvPolynomial.exponentCast_apply, hi]
  rw [newtonPolyhedron_def, himg, hconv.convexHull_eq]

/-- Support minimum `supportMin` for `X 0 ^ d`. -/
theorem supportMin_X0_pow {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    {d : ℕ} {a : Fin n → ℝ} (ha : a ∈ nonnegOrthant (Fin n)) :
    supportMin (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) R) a = (d : ℝ) * a 0 := by
  have hne : (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) R).support.Nonempty := by
    rw [support_X0_pow]; exact ⟨_, Finset.mem_singleton_self _⟩
  rw [supportMin_eq_inf' hne ha]
  simp [support_X0_pow, dotProduct, MvPolynomial.exponentCast_apply, Finsupp.single_apply,
    mul_comm]

/-- Integer support minimum `supportMinNat` for `X 0 ^ d`. -/
theorem supportMinNat_X0_pow {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    {d : ℕ} (a : Fin n → ℕ) :
    supportMinNat (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) R) a = d * a 0 := by
  have hne : (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) R).support.Nonempty := by
    rw [support_X0_pow]; exact ⟨_, Finset.mem_singleton_self _⟩
  rw [supportMinNat_def, dite_eq_left hne]; simp [support_X0_pow, Finsupp.single_apply, mul_comm]

/-- Face polynomial of `X 0 ^ d` along any face equals `X 0 ^ d`. -/
theorem facePoly_X0_pow_of_isFace {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    [NeZero n] {d : ℕ} {τ : Set (Fin n → ℝ)}
    (hτ : IsFace (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) R) τ) :
    facePoly (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) R) τ =
      MvPolynomial.X 0 ^ d := by
  classical
  let ω₀ : Fin n →₀ ℕ := Finsupp.single 0 d
  have hf0 : (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) R) ≠ 0 := fun h0 ↦
    Finset.singleton_ne_empty ω₀ (by rw [← support_X0_pow (R := R), h0, MvPolynomial.support_zero])
  have hω₀ : MvPolynomial.exponentCast ω₀ ∈ τ := by
    rcases (isFace_def _ τ).mp hτ with hprop | rfl
    · obtain ⟨a, ha_nn, _, rfl⟩ := (isProperFace_iff_exists_firstMeetLocus hf0).mp hprop
      refine mem_firstMeetLocus_iff.mpr
        ⟨exponentCast_mem_newtonPolyhedron (by rw [support_X0_pow]; simp [ω₀]), ?_⟩
      rw [supportMin_X0_pow ha_nn]
      simp [dotProduct, ω₀, MvPolynomial.exponentCast_apply, Finsupp.single_apply, mul_comm]
    · exact exponentCast_mem_newtonPolyhedron (by rw [support_X0_pow]; simp [ω₀])
  rw [facePoly_def, support_X0_pow, Finset.filter_true_of_mem fun ω h ↦ by
    rwa [Finset.mem_singleton.mp h], Finset.sum_singleton, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial]; simp

/-- Over `ℚ_[p]`, `X 0 ^ d` is Newton non-critical whenever `0 < d`. -/
theorem isNewtonNonCritical_X0_pow (p n : ℕ) [Fact p.Prime] [NeZero n] {d : ℕ}
    (hd : 0 < d) : IsNewtonNonCritical ℚ_[p]
      (MvPolynomial.X (0 : Fin n) ^ d : MvPolynomial (Fin n) 𝒪[ℚ_[p]]) := by
  rw [isNewtonNonCritical_def]; intro τ hτ x hcrit
  have hi0 := (isCriticalPoint_def _ _).mp hcrit 0
  rw [facePoly_X0_pow_of_isFace hτ, map_pow, MvPolynomial.map_X, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, mul_one, map_mul, map_natCast, map_pow, MvPolynomial.aeval_X] at hi0
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ (Units.ne_zero _)) hi0

private lemma firstMeetLocus_fin1_X0_pow (p : ℕ) [Fact p.Prime] (d : ℕ) {a : Fin 1 → ℝ}
    (ha0 : 0 < a 0) : firstMeetLocus (MvPolynomial.X 0 ^ d : MvPolynomial (Fin 1) 𝒪[ℚ_[p]]) a =
      {fun _ : Fin 1 ↦ (d : ℝ)} := by
  have ha : a ∈ nonnegOrthant (Fin 1) :=
    mem_nonnegOrthant_iff.mpr fun i ↦ by rw [Fin.eq_zero i]; exact ha0.le
  ext x; simp only [mem_firstMeetLocus_iff, newtonPolyhedron_X0_pow, supportMin_X0_pow ha,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hdot⟩ ↦ funext fun i ↦ ?_, by rintro rfl; exact ⟨⟨le_rfl, fun _ ↦
    Nat.cast_nonneg d⟩, by simp [dotProduct, mul_comm]⟩⟩
  rw [dotProduct, Fin.sum_univ_one] at hdot; rw [Fin.eq_zero i]
  exact mul_left_cancel₀ ha0.ne' (hdot.trans (mul_comm _ _))

/-- The singleton `{fun _ ↦ d}` is a proper face of `Γ_{X 0 ^ d}` in one variable. -/
theorem isProperFace_fin1_X0_pow (p : ℕ) [Fact p.Prime] (d : ℕ) :
    IsProperFace (MvPolynomial.X 0 ^ d : MvPolynomial (Fin 1) 𝒪[ℚ_[p]])
      {fun _ : Fin 1 ↦ (d : ℝ)} := by
  have hf0 : (MvPolynomial.X 0 ^ d : MvPolynomial (Fin 1) 𝒪[ℚ_[p]]) ≠ 0 := fun h0 ↦
    Finset.singleton_ne_empty _
      (by rw [← support_X0_pow (R := 𝒪[ℚ_[p]]) (n := 1), h0, MvPolynomial.support_zero])
  exact (isProperFace_iff_exists_firstMeetLocus hf0).mpr ⟨fun _ ↦ 1,
    mem_nonnegOrthant_iff.mpr fun _ ↦ zero_le_one, fun h ↦ one_ne_zero (congr_fun h 0),
    (firstMeetLocus_fin1_X0_pow p d zero_lt_one).symm⟩

private lemma facetNormals_fin1_X0_pow (p : ℕ) [Fact p.Prime] (d : ℕ) :
    let _ := Classical.propDecidable
    (facetNormalSet_finite (MvPolynomial.X 0 ^ d : MvPolynomial (Fin 1) 𝒪[ℚ_[p]])).toFinset.filter
        (fun a ↦ ({fun _ : Fin 1 ↦ (d : ℝ)} : Set (Fin 1 → ℝ)) ⊆
          firstMeetLocus (MvPolynomial.X 0 ^ d : MvPolynomial (Fin 1) 𝒪[ℚ_[p]])
            (fun i ↦ (a i : ℝ))) = {fun _ ↦ 1} := by
  classical
  let f : MvPolynomial (Fin 1) 𝒪[ℚ_[p]] := MvPolynomial.X 0 ^ d
  have hprim : ∀ a : Fin 1 → ℕ, IsPrimitiveNatVec a ↔ a = fun _ ↦ 1 := fun a ↦ by
    rw [isPrimitiveNatVec_def, show (Finset.univ : Finset (Fin 1)) = {0} by decide,
      Finset.gcd_singleton]
    exact ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; simpa using h, fun h ↦ by subst h; simp⟩
  have hτ_eq : firstMeetLocus f (fun i ↦ ((fun _ : Fin 1 ↦ (1 : ℕ)) i : ℝ)) =
      {fun _ : Fin 1 ↦ (d : ℝ)} := by
    simpa using firstMeetLocus_fin1_X0_pow p d (a := fun _ ↦ 1) zero_lt_one
  have h1_mem : (fun _ : Fin 1 ↦ (1 : ℕ)) ∈ facetNormalSet f := mem_facetNormalSet_iff.mpr
    ⟨(hprim _).mpr rfl, by
      rw [hτ_eq, isFacet_def]
      exact ⟨isProperFace_fin1_X0_pow p d, by simp [vectorSpan_singleton]⟩⟩
  ext a; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_facetNormalSet_iff,
    Finset.mem_singleton]
  exact ⟨fun ⟨⟨ha, _⟩, _⟩ ↦ (hprim a).mp ha,
    fun h ↦ h ▸ ⟨mem_facetNormalSet_iff.mp h1_mem, hτ_eq.symm.subset⟩⟩

end PadicCounterexampleHelpers

/-! ### Counterexample 1: Printed Corollary `main-cor` -/

section CorMainCounterexample

/-- Joint verification of all hypotheses of Corollary `main-cor` on the `ℚ_[5]` witness
`f(x) = x`, `g(y) = y^2`, `τ = {1}`, `γ = {2}`. -/
theorem cor_main_witness_hypotheses :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let f : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0
    let g : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
    let τ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (1 : ℝ)}
    let γ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (2 : ℝ)}
    IsNewtonNonCritical ℚ_[5] f ∧ IsNewtonNonCritical ℚ_[5] g ∧
      IsProperFace f τ ∧ IsProperFace g γ := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨by simpa using isNewtonNonCritical_X0_pow 5 1 (d := 1) zero_lt_one,
    isNewtonNonCritical_X0_pow 5 1 (by norm_num),
    by simpa using isProperFace_fin1_X0_pow 5 1, isProperFace_fin1_X0_pow 5 2⟩

private lemma cor_main_faceCone_eq (p : ℕ) [Fact p.Prime] (d : ℕ) :
    faceCone (MvPolynomial.X 0 ^ d : MvPolynomial (Fin 1) 𝒪[ℚ_[p]])
        {fun _ : Fin 1 ↦ (d : ℝ)} = {a : Fin 1 → ℝ | 0 < a 0} := by
  ext a; simp only [mem_faceCone_iff, mem_nonnegOrthant_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨ha, hfml⟩ ↦ by_contra fun hnot ↦ ?_, fun ha0 ↦ ⟨fun i ↦ by
      rw [Fin.eq_zero i]; exact ha0.le, firstMeetLocus_fin1_X0_pow p d ha0⟩⟩
  have ha0 : a = fun _ ↦ 0 := funext fun i ↦ by
    rw [Fin.eq_zero i]; exact le_antisymm (not_lt.mp hnot) (ha 0)
  have h2 : (fun _ : Fin 1 ↦ (d : ℝ) + 1) ∈
      firstMeetLocus (MvPolynomial.X 0 ^ d : MvPolynomial (Fin 1) 𝒪[ℚ_[p]]) a := by
    rw [ha0, mem_firstMeetLocus_iff, newtonPolyhedron_X0_pow,
      supportMin_X0_pow (mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl)]
    exact ⟨⟨by linarith, fun _ ↦ by positivity⟩, by simp [dotProduct]⟩
  rw [hfml] at h2; linarith [congr_fun (Set.mem_singleton_iff.mp h2) 0]

private lemma cor_main_lhs_split (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (hp : p = 5) (s : ℝ) (hs : 0 < s) :
    let f : MvPolynomial (Fin 1) 𝒪[ℚ_[p]] := MvPolynomial.X 0
    let g : MvPolynomial (Fin 1) 𝒪[ℚ_[p]] := MvPolynomial.X 0 ^ 2
    let τ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (1 : ℝ)}
    let γ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (2 : ℝ)}
    ‖(5 : ℂ) ^ (s : ℂ) * igusaZetaRegion ℚ_[p] (prodRegion (faceCone f τ) (faceCone g γ))
        (thomSebastiani f g) (s : ℂ) - (4 / 125 : ℂ)‖ ≤ (5 : ℝ) ^ (-s) := by
  subst hp; dsimp only
  let f : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0
  let g : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
  let A₁ : Set (Fin 1 → ℝ) := {a : Fin 1 → ℝ | 0 < a 0 ∧ a 0 < 2}
  let A₂ : Set (Fin 1 → ℝ) := {a : Fin 1 → ℝ | 2 ≤ a 0}
  let B : Set (Fin 1 → ℝ) := {b : Fin 1 → ℝ | 0 < b 0}
  have hfc_f : faceCone f {fun _ : Fin 1 ↦ (1 : ℝ)} = A₁ ∪ A₂ := by
    rw [show faceCone f {fun _ : Fin 1 ↦ (1 : ℝ)} = B by simpa [f] using cor_main_faceCone_eq 5 1]
    ext a; exact ⟨fun ha ↦ (lt_or_ge (a 0) 2).imp (fun h ↦ ⟨ha, h⟩) id,
      fun h ↦ h.elim And.left fun hge ↦ lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hge⟩
  have hfc_g : faceCone g {fun _ : Fin 1 ↦ (2 : ℝ)} = B := by
    simpa [g, B] using cor_main_faceCone_eq 5 2
  have hdisj : Disjoint (prodRegion A₁ B) (prodRegion A₂ B) :=
    prodRegion_disjoint_left (Set.disjoint_left.mpr fun _ (h₁ : _ ∈ A₁) (h₂ : _ ∈ A₂) ↦
      not_le_of_gt h₁.2 h₂) B
  have hA₁_reg : valuationRegion ℚ_[5] A₁ = valuationRegion ℚ_[5] {fun _ : Fin 1 ↦ (1 : ℝ)} := by
    ext x; simp only [mem_valuationRegion_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, A₁]
    refine ⟨fun ⟨k, ⟨hk0, hk2⟩, hx⟩ ↦ ⟨fun _ ↦ 1, funext fun _ ↦ Nat.cast_one, ?_⟩,
      fun ⟨k, hk, hx⟩ ↦ ⟨k, ?_, hx⟩⟩
    · have hk0' : 0 < k 0 := by exact_mod_cast hk0
      have hk2' : k 0 < 2 := by exact_mod_cast hk2
      exact (funext fun i ↦ by rw [Fin.eq_zero i]; omega : k = fun _ ↦ 1) ▸ hx
    · have hk1 : k 0 = 1 := by exact_mod_cast congr_fun hk 0
      rw [hk1]; norm_num
  have heval : ∀ z : Fin 1 ⊕ Fin 1 → ℚ_[5],
      evalInt (thomSebastiani f g) z = z (Sum.inl 0) + z (Sum.inr 0) ^ 2 := fun z ↦ by
    rw [show z = Sum.elim (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) from
      funext fun u ↦ by cases u <;> rfl, evalInt_thomSebastiani]; simp [f, g, evalInt_def]
  have hI₁ : igusaZetaRegion ℚ_[5] (prodRegion A₁ B) (thomSebastiani f g) (s : ℂ) =
      (4 / 125 : ℂ) * (5 : ℂ) ^ (-(s : ℂ)) := by
    have hconst : ∀ z ∈ valuationRegion ℚ_[5] (prodRegion {fun _ : Fin 1 ↦ (1 : ℝ)} B),
        (TauCeti.normalizedAbsoluteValue ℚ_[5] (evalInt (thomSebastiani f g) z) : ℝ) = 5⁻¹ := by
      intro z hz
      rcases (mem_valuationRegion_iff ℚ_[5]).mp hz with ⟨m, hm, hzm⟩
      obtain ⟨hk, hl⟩ := mem_prodRegion_iff.mp hm
      have hk1 : m (Sum.inl 0) = 1 := by simpa using congr_fun hk 0
      have hl1 : 1 ≤ m (Sum.inr 0) := Nat.succ_le_of_lt (by simpa [B] using hl)
      have hx_abs : TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inl 0)) = (5 : ℚ≥0)⁻¹ ^ 1 :=
        abs_on_sphere_padic 5 (by have h := hzm (Sum.inl 0); rwa [hk1] at h)
      have hy_abs : TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inr 0)) =
          (5 : ℚ≥0)⁻¹ ^ m (Sum.inr 0) :=
        abs_on_sphere_padic 5 (hzm (Sum.inr 0))
      have hy2_abs : TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inr 0) ^ 2) <
          TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inl 0)) := by
        rw [map_pow, hx_abs, hy_abs, ← pow_mul]
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      rw [heval, abs_add_eq_left_of_lt hy2_abs, hx_abs]; norm_num
    have hreg : valuationRegion ℚ_[5] (prodRegion A₁ B) =
        valuationRegion ℚ_[5] (prodRegion {fun _ : Fin 1 ↦ (1 : ℝ)} B) := by
      ext z; simp only [valuationRegion_prodRegion, Set.mem_preimage, Set.mem_prod, hA₁_reg]
    rw [igusaZetaRegion_def, igusaZetaSet_def, hreg, ← igusaZetaSet_def, ← igusaZetaRegion_def,
      igusaZetaRegion_const_on_prodRegion _ B (thomSebastiani f g) 5⁻¹ hconst (s : ℂ),
      show ({fun _ : Fin 1 ↦ (1 : ℝ)} : Set (Fin 1 → ℝ)) =
        {fun _ : Fin 1 ↦ ((1 : ℕ) : ℝ)} by simp, measure_sphere_five_toReal 5 rfl 1,
      measure_pos_five_toReal 5 rfl, show ((5⁻¹ : ℝ) : ℂ) ^ (s : ℂ) = (5 : ℂ) ^ (-(s : ℂ)) by
        simpa using cpow_inv_five_pow 1 (s : ℂ)]; norm_num
  have hI₂ : ‖igusaZetaRegion ℚ_[5] (prodRegion A₂ B) (thomSebastiani f g) (s : ℂ)‖ ≤
      (5 : ℝ) ^ (-2 * s) := by
    have hbound : ∀ z ∈ valuationRegion ℚ_[5] (prodRegion A₂ B),
        ‖igusaIntegrand ℚ_[5] (thomSebastiani f g) (s : ℂ) z‖ ≤ (5 : ℝ) ^ (-2 * s) := by
      intro z hz
      rcases (mem_valuationRegion_iff ℚ_[5]).mp hz with ⟨m, hm, hzm⟩
      obtain ⟨hk, hl⟩ := mem_prodRegion_iff.mp hm
      have hk2 : 2 ≤ m (Sum.inl 0) :=
        by exact_mod_cast (by simpa [A₂] using hk : (2 : ℝ) ≤ m (Sum.inl 0))
      have hl1 : 1 ≤ m (Sum.inr 0) := Nat.succ_le_of_lt (by simpa [B] using hl)
      have hx_abs : (TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inl 0)) : ℝ) ≤
          (5 : ℝ) ^ (-(2 : ℤ)) := by
        have h : TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inl 0)) =
            (5 : ℚ≥0)⁻¹ ^ m (Sum.inl 0) :=
          abs_on_sphere_padic 5 (hzm (Sum.inl 0))
        rw [h]; push_cast; rw [zpow_neg, zpow_ofNat, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hk2)
      have hy_abs : (TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inr 0) ^ 2) : ℝ) ≤
          (5 : ℝ) ^ (-(2 : ℤ)) := by
        have h : TauCeti.normalizedAbsoluteValue ℚ_[5] (z (Sum.inr 0)) =
            (5 : ℚ≥0)⁻¹ ^ m (Sum.inr 0) :=
          abs_on_sphere_padic 5 (hzm (Sum.inr 0))
        rw [map_pow, h]; push_cast; rw [zpow_neg, zpow_ofNat, ← pow_mul, inv_pow]
        exact inv_anti₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega : 2 ≤ m (Sum.inr 0) * 2))
      have htot : (TauCeti.normalizedAbsoluteValue ℚ_[5] (evalInt (thomSebastiani f g) z) : ℝ) ≤
          (5 : ℝ) ^ (-(2 : ℤ)) := by rw [heval]; exact abs_add_le_of_le hx_abs hy_abs
      rw [igusaIntegrand_def]
      rcases eq_or_lt_of_le (NNRat.cast_nonneg (α := ℝ)
          (TauCeti.normalizedAbsoluteValue ℚ_[5] (evalInt (thomSebastiani f g) z))) with h0 | hpos
      · rw [← h0, Complex.ofReal_zero, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hs.ne'),
          norm_zero]; positivity
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re]
        exact (Real.rpow_le_rpow hpos.le htot hs.le).trans_eq (by
          rw [← Real.rpow_intCast (5 : ℝ) (-2), ← Real.rpow_mul (by norm_num)]; norm_num)
    have hbox : localSpaceHaar ℚ_[5] (Fin 1 ⊕ Fin 1)
        (valuationRegion ℚ_[5] (prodRegion A₂ B)) ≤ 1 := by
      simpa [localSpaceHaar_integerBox] using
        (measure_mono (μ := localSpaceHaar ℚ_[5] (Fin 1 ⊕ Fin 1))
          (valuationRegion_subset_integerBox (K := ℚ_[5]) (prodRegion A₂ B)))
    rw [igusaZetaRegion_def, igusaZetaSet_def]
    exact (MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt hbox ENNReal.one_lt_top) hbound).trans (mul_le_of_le_one_right
        (by positivity) (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa [Measure.real] using hbox)))
  rw [show prodRegion (faceCone f {fun _ ↦ 1}) (faceCone g {fun _ ↦ 2}) =
      prodRegion A₁ B ∪ prodRegion A₂ B by rw [hfc_f, hfc_g, prodRegion_union_left],
    igusaZetaRegion_union_disjoint hdisj _ (by simpa using hs), mul_add, hI₁,
    show (5 : ℂ) ^ (s : ℂ) * ((4 / 125 : ℂ) * (5 : ℂ) ^ (-(s : ℂ))) = (4 / 125 : ℂ) by
      rw [mul_left_comm, ← Complex.cpow_add _ _ (by norm_num), add_neg_cancel, Complex.cpow_zero,
        mul_one], add_sub_cancel_left, norm_mul, show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 5), Complex.ofReal_re]
  calc (5 : ℝ) ^ s * ‖igusaZetaRegion ℚ_[5] (prodRegion A₂ B) (thomSebastiani f g) (s : ℂ)‖
      ≤ (5 : ℝ) ^ s * (5 : ℝ) ^ (-2 * s) := mul_le_mul_of_nonneg_left hI₂ (by positivity)
    _ = (5 : ℝ) ^ (-s) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- **Counterexample 1 (`cor_main_printed_false`)**: the literal printed formula of Corollary
`main-cor` (with `1 - q^{-c_{a_i,b_j}(s)}`) is false over `K = ℚ_[5]` for `f(x) = x`,
`g(y) = y^2`, `τ = {1}`, `γ = {2}`. -/
theorem cor_main_printed_false :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
    have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
    let _ := Classical.propDecidable
    ¬ ∃ Q : ℚ[X], ∀ s : ℂ, 0 < s.re →
      let f : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0
      let g : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
      let τ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (1 : ℝ)}
      let γ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (2 : ℝ)}
      igusaZetaRegion ℚ_[5] (prodRegion (faceCone f τ) (faceCone g γ))
          (thomSebastiani f g) s =
        Polynomial.aeval ((Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-s)) Q /
          ((1 - (Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-1 - s)) *
            ∏ a ∈ (facetNormalSet_finite f).toFinset.filter
              (fun a ↦ τ ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ))),
            ∏ b ∈ (facetNormalSet_finite g).toFinset.filter
              (fun b ↦ γ ⊆ firstMeetLocus g (fun j ↦ (b j : ℝ))),
            (1 - match poleExponent f g a b s with
              | ⊥ => (0 : ℂ) | (z : ℂ) => (Nat.card 𝓀[ℚ_[5]] : ℂ) ^ (-z))) := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let _ : MeasurableSpace ℚ_[5] := borel ℚ_[5]
  have _ : BorelSpace ℚ_[5] := ⟨rfl⟩
  let _ := Classical.propDecidable
  refine fun ⟨Q, hQ⟩ ↦ ?_
  let f : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0
  let g : MvPolynomial (Fin 1) 𝒪[ℚ_[5]] := MvPolynomial.X 0 ^ 2
  let τ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (1 : ℝ)}
  let γ : Set (Fin 1 → ℝ) := {fun _ : Fin 1 ↦ (2 : ℝ)}
  have hf_norm : (facetNormalSet_finite f).toFinset.filter
      (fun a ↦ τ ⊆ firstMeetLocus f (fun i ↦ (a i : ℝ))) = {fun _ ↦ 1} := by
    simpa [f, τ] using facetNormals_fin1_X0_pow 5 1
  have hg_norm : (facetNormalSet_finite g).toFinset.filter
      (fun b ↦ γ ⊆ firstMeetLocus g (fun j ↦ (b j : ℝ))) = {fun _ ↦ 1} := by
    simpa [g, γ] using facetNormals_fin1_X0_pow 5 2
  have hpe : ∀ s : ℂ, poleExponent f g (fun _ ↦ 1) (fun _ ↦ 1) s = ↑(-2 * s - 3) := fun s ↦ by
    rw [poleExponent_def, show supportMinNat f (fun _ ↦ 1) = 1 by
        simpa [f] using supportMinNat_X0_pow (R := 𝒪[ℚ_[5]]) (n := 1) (d := 1) (fun _ ↦ 1),
      show supportMinNat g (fun _ ↦ 1) = 2 by
        simpa [g] using supportMinNat_X0_pow (R := 𝒪[ℚ_[5]]) (n := 1) (d := 2) (fun _ ↦ 1)]
    simp [vecWeight_def]; ring
  have h5_lim : ∀ a b : ℝ, a < 0 →
      Tendsto (fun s : ℝ ↦ (5 : ℂ) ^ (a * (s : ℂ) + (b : ℂ))) atTop (𝓝 0) := fun a b ha ↦
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_rpow_atBot_of_base_gt_one 5 (by norm_num)).comp
        (tendsto_atBot_add_const_right _ b (tendsto_id.const_mul_atTop_of_neg ha)))).congr
      fun s ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 5)]; push_cast; rfl
  have hLHS : Tendsto (fun s : ℝ ↦ (5 : ℂ) ^ (s : ℂ) * igusaZetaRegion ℚ_[5]
      (prodRegion (faceCone f τ) (faceCone g γ)) (thomSebastiani f g) (s : ℂ))
      atTop (𝓝 (4 / 125 : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_rpow_atBot_of_base_gt_one 5 (by norm_num)).comp tendsto_neg_atTop_atBot)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; exact cor_main_lhs_split 5 rfl s hs
  have hRHS : Tendsto (fun s : ℝ ↦ (5 : ℂ) ^ (s : ℂ) * igusaZetaRegion ℚ_[5]
      (prodRegion (faceCone f τ) (faceCone g γ)) (thomSebastiani f g) (s : ℂ)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun s : ℝ ↦
        -((5 : ℂ) ^ (-(s : ℂ) - 3)) * Polynomial.aeval ((5 : ℂ) ^ (-(s : ℂ))) Q) atTop (𝓝 0) := by
      simpa using (((h5_lim (-1) (-3) (by norm_num)).congr fun s ↦ by
        congr 1; push_cast; ring).neg).mul (Q.continuousAt_aeval.tendsto.comp
          ((h5_lim (-1) 0 (by norm_num)).congr fun s ↦ by congr 1; simp))
    have hden1 : Tendsto (fun s : ℝ ↦ 1 - (5 : ℂ) ^ (-1 - (s : ℂ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((h5_lim (-1) (-1) (by norm_num)).congr fun s ↦ by congr 1; push_cast; ring)
    have hden2 : Tendsto (fun s : ℝ ↦ 1 - (5 : ℂ) ^ (-2 * (s : ℂ) - 3)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((h5_lim (-2) (-3) (by norm_num)).congr fun s ↦ by congr 1; push_cast; ring)
    have hdiv := hnum.div (hden1.mul hden2) (by norm_num); rw [zero_div] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hQs := hQ (s : ℂ) (by simpa using hs); dsimp only [Pi.div_apply] at hQs ⊢
    rw [hQs, hf_norm, hg_norm, Finset.prod_singleton, Finset.prod_singleton, hpe,
      Padic.natCard_residueField 5]; simp only [Nat.cast_ofNat]
    have h5 : (5 : ℂ) ≠ 0 := by norm_num
    have hne : -(5 : ℂ) ^ (2 * (s : ℂ) + 3) ≠ 0 :=
      neg_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl h5))
    have hfac : 1 - (5 : ℂ) ^ (-(-2 * (s : ℂ) - 3)) =
        -(5 : ℂ) ^ (2 * (s : ℂ) + 3) * (1 - (5 : ℂ) ^ (-2 * (s : ℂ) - 3)) := by
      rw [show -(-2 * (s : ℂ) - 3) = 2 * (s : ℂ) + 3 by ring, mul_sub, mul_one, neg_mul,
        ← Complex.cpow_add _ _ h5, show (2 * (s : ℂ) + 3) + (-2 * (s : ℂ) - 3) = 0 by ring,
        Complex.cpow_zero]; ring
    have hpow_eq : -(5 : ℂ) ^ (-(s : ℂ) - 3) * -(5 : ℂ) ^ (2 * (s : ℂ) + 3) =
        (5 : ℂ) ^ (s : ℂ) := by rw [neg_mul_neg, ← Complex.cpow_add _ _ h5]; congr 1; ring
    rw [hfac, show (5 : ℂ) ^ (s : ℂ) * (Polynomial.aeval ((5 : ℂ) ^ (-(s : ℂ))) Q /
          ((1 - (5 : ℂ) ^ (-1 - (s : ℂ))) *
            (-(5 : ℂ) ^ (2 * (s : ℂ) + 3) * (1 - (5 : ℂ) ^ (-2 * (s : ℂ) - 3))))) =
        ((-(5 : ℂ) ^ (2 * (s : ℂ) + 3)) * (-((5 : ℂ) ^ (-(s : ℂ) - 3)) *
            Polynomial.aeval ((5 : ℂ) ^ (-(s : ℂ))) Q)) /
          ((-(5 : ℂ) ^ (2 * (s : ℂ) + 3)) *
            ((1 - (5 : ℂ) ^ (-1 - (s : ℂ))) * (1 - (5 : ℂ) ^ (-2 * (s : ℂ) - 3)))) by
      rw [neg_mul, ← mul_assoc, mul_comm (-(5 : ℂ) ^ (2 * (s : ℂ) + 3)), hpow_eq]; ring,
      mul_div_mul_left _ _ hne]
  have hzero : (4 / 125 : ℂ) = 0 := tendsto_nhds_unique hLHS hRHS; norm_num at hzero

end CorMainCounterexample

end Papers.arxiv_2412_08354
