module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18955.EuclidRecursion
public import TauCeti.RingTheory.PowerSeries.Exp

/-!
# Dispelling Slack Variables via Exponential Substitution and Todd Evaluation

This module formalizes Section 3.5 of *A Fast Algorithm for Denumerants with Three Variables*
(`arXiv:2406.18955v1`) by Feihu Liu and Guoce Xin.

## Main declarations

- `Papers.arxiv_2406_18955.dotWith`: inner product `(v : Fin 3 → ℚ) ↦ ∑ i, (v i : K) * μ i`.
- `Papers.arxiv_2406_18955.expChar`: exponential substitution character
  `z^m ↦ exp(⟨m, μ⟩ s)` in `(K⸨X⸩)ˣ`.
- `Papers.arxiv_2406_18955.evalExpSeriesHom`: evaluation ring homomorphism `SymAlg →+* K⸨X⸩`
  realizing `z_i ↦ exp(μ_i s)`.
- `Papers.arxiv_2406_18955.evalSimpleTodd`, `Papers.arxiv_2406_18955.constTerm_exp_todd`:
  closed-form Todd evaluation `\label{CT5times}` for each exponential constant term in
  `\label{AZ3}`.
- `Papers.arxiv_2406_18955.evalSimpleTerm_symAlg_bridge`,
  `Papers.arxiv_2406_18955.constTerm_evalExp_eq_sum_todd`: transferring a rational identity in
  `SymField` to `K⸨X⸩` whenever `μ` avoids zero denominators on `neededVecs ts`.
- `Papers.arxiv_2406_18955.cauchyBound`, `Papers.arxiv_2406_18955.goodExpVec`,
  `Papers.arxiv_2406_18955.dotWith_goodExpVec_ne_zero`: deterministic linear-time Cauchy-bound
  vector `μ = ![1, q, q * q]` avoiding all denominator hyperplanes.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 3.5: `expChar`, `evalExpSeriesHom`, `evalSimpleTerm_symAlg_bridge`,
    `constTerm_evalExp_eq_sum_todd`, `goodExpVec`, `dotWith_goodExpVec_ne_zero`.
  - Section 3.5: `evalSimpleTodd`, `constTerm_exp_todd`.

## Formalization Notes

None.
-/

public section

open scoped LaurentSeries PowerSeries

namespace Papers.arxiv_2406_18955

section ExponentialEvaluation

/-- Additive homomorphism `(Fin 3 → ℚ) →+ K` sending `v` to `∑ i, (v i : K) * μ i`. -/
def dotWith (K : Type*) [Field K] [CharZero K] (μ : Fin 3 → K) : (Fin 3 → ℚ) →+ K where
  toFun v := ∑ i : Fin 3, Rat.castHom K (v i) * μ i
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem dotWith_apply (K : Type*) [Field K] [CharZero K] (μ : Fin 3 → K) (v : Fin 3 → ℚ) :
    dotWith K μ v = ∑ i : Fin 3, (v i : K) * μ i := by
  dsimp only [dotWith]
  rfl

@[simp]
theorem dotWith_basisVec (K : Type*) [Field K] [CharZero K] (μ : Fin 3 → K) (i : Fin 3) :
    dotWith K μ (basisVec i) = μ i := by
  rw [dotWith_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [basisVec_apply]

/-- Exponential substitution character `Multiplicative (Fin 3 → ℚ) →* (K⸨X⸩)ˣ` sending
`m ↦ exp(⟨m, μ⟩ s)`. -/
noncomputable def expChar (K : Type*) [Field K] [CharZero K] (μ : Fin 3 → K) :
    Multiplicative (Fin 3 → ℚ) →* (K⸨X⸩)ˣ where
  toFun x :=
    { val := ((PowerSeries.expMonoidHom K
        (Multiplicative.ofAdd (dotWith K μ x.toAdd)) : K⟦X⟧) : K⸨X⸩)
      inv := ((PowerSeries.expMonoidHom K
        (Multiplicative.ofAdd (-dotWith K μ x.toAdd)) : K⟦X⟧) : K⸨X⸩)
      val_inv := by
        rw [PowerSeries.expMonoidHom_ofAdd, PowerSeries.expMonoidHom_ofAdd,
          ← PowerSeries.coe_mul, PowerSeries.rescale_exp_mul_rescale_neg_exp,
          PowerSeries.coe_one]
      inv_val := by
        rw [PowerSeries.expMonoidHom_ofAdd, PowerSeries.expMonoidHom_ofAdd,
          ← PowerSeries.coe_mul, mul_comm, PowerSeries.rescale_exp_mul_rescale_neg_exp,
          PowerSeries.coe_one] }
  map_one' := by
    ext1
    simp only [toAdd_one, map_zero, ofAdd_zero, map_one, Units.val_one]
  map_mul' x y := by
    ext1
    simp only [toAdd_mul, map_add, ofAdd_add, map_mul, Units.val_mul]

@[simp]
theorem zPow_expChar (K : Type*) [Field K] [CharZero K] (μ : Fin 3 → K) (m : Fin 3 → ℚ) :
    zPow (expChar K μ) m =
      ((PowerSeries.rescale (dotWith K μ m) (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩) := by
  rw [zPow_apply]
  dsimp only [expChar, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [PowerSeries.expMonoidHom_ofAdd]
  rfl

theorem one_sub_zPow_expChar_ne_zero {K : Type*} [Field K] [CharZero K] {μ : Fin 3 → K}
    {m : Fin 3 → ℚ} (hm : dotWith K μ m ≠ 0) :
    1 - zPow (expChar K μ) m ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff (1 : ℤ)) h0
  rw [zPow_expChar] at hc
  have h1 : ((1 : K⸨X⸩) -
      ((PowerSeries.rescale (dotWith K μ m) (PowerSeries.exp K) : K⟦X⟧) : K⸨X⸩)).coeff 1 =
      -dotWith K μ m := by
    rw [← PowerSeries.coe_one, ← PowerSeries.coe_sub,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
      map_sub, PowerSeries.coeff_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Nat.factorial_one, Nat.cast_one,
      div_one, map_one, pow_one, mul_one, zero_sub]
  rw [h1] at hc
  exact hm (neg_eq_zero.mp hc)

/-- Ring homomorphism `SymAlg →+* K⸨X⸩` substituting `z^m ↦ exp(⟨m, μ⟩ s)`. -/
noncomputable def evalExpSeriesHom (K : Type*) [Field K] [CharZero K] (μ : Fin 3 → K) :
    SymAlg →+* K⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ K).comp (AddMonoidAlgebra.expAlgHom (dotWith K μ)).toRingHom

@[simp]
theorem evalExpSeriesHom_single_one (K : Type*) [Field K] [CharZero K] (μ : Fin 3 → K)
    (m : Fin 3 → ℚ) :
    evalExpSeriesHom K μ (AddMonoidAlgebra.single m 1) = zPow (expChar K μ) m := by
  dsimp only [evalExpSeriesHom]
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, AddMonoidAlgebra.expAlgHom_single, map_one, one_mul]
  rw [zPow_expChar]

theorem constTerm_evalExpSeriesHom_weighted (K : Type*) [Field K] [CharZero K]
    (μ : Fin 3 → K) (S : Finset (Fin 3 → ℕ)) :
    LaurentSeries.constTerm (evalExpSeriesHom K μ
        (∑ x ∈ S, ∏ i : Fin 3, (AddMonoidAlgebra.single (basisVec i) 1 : SymAlg) ^ x i)) =
      (S.card : K) := by
  dsimp only [evalExpSeriesHom]
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [LaurentSeries.constTerm_ofPowerSeries, map_sum, map_sum]
  have hterm : ∀ x ∈ S,
      PowerSeries.constantCoeff (AddMonoidAlgebra.expAlgHom (k := ℚ) (dotWith K μ)
        (∏ i : Fin 3, (AddMonoidAlgebra.single (basisVec i) 1 : SymAlg) ^ x i)) = 1 := by
    intro x _
    have hprod : AddMonoidAlgebra.expAlgHom (k := ℚ) (dotWith K μ)
          (∏ i : Fin 3, (AddMonoidAlgebra.single (basisVec i) 1 : SymAlg) ^ x i) =
        ∏ i : Fin 3, AddMonoidAlgebra.expAlgHom (k := ℚ) (dotWith K μ)
          ((AddMonoidAlgebra.single (basisVec i) 1 : SymAlg) ^ x i) :=
      map_prod _ _ _
    rw [hprod, map_prod (PowerSeries.constantCoeff (R := K))]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [map_pow, AddMonoidAlgebra.expAlgHom_single, map_one, one_mul, map_pow,
      PowerSeries.constantCoeff_rescale, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_exp, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Closed-form Todd constant-term value of a `SimpleRatTerm` under the
exponential substitution `z^m ↦ exp(⟨m, μ⟩ s)`. -/
def evalSimpleTodd (K : Type*) [Field K] [CharZero K] (μ : Fin 3 → K)
    (t : SimpleRatTerm) : K :=
  let h₁ := dotWith K μ t.ω
  let h₂ := dotWith K μ t.θ
  let h₃ := dotWith K μ t.m₁
  let h₄ := dotWith K μ t.m₂
  (h₄ - h₃) * (h₁ + h₂ - h₃ - h₄) / (2 * h₁ * h₂)

theorem evalSimpleTodd_def (K : Type*) [Field K] [CharZero K] (μ : Fin 3 → K)
    (t : SimpleRatTerm) :
    evalSimpleTodd K μ t =
      (dotWith K μ t.m₂ - dotWith K μ t.m₁) *
          (dotWith K μ t.ω + dotWith K μ t.θ - dotWith K μ t.m₁ - dotWith K μ t.m₂) /
        (2 * dotWith K μ t.ω * dotWith K μ t.θ) := by
  dsimp only [evalSimpleTodd]

/-- Equation `\label{CT5times}`: the Laurent-series constant term of
`evalSimpleTerm (expChar K μ) t` equals `evalSimpleTodd K μ t` when `⟨t.ω, μ⟩ ≠ 0`, `⟨t.θ, μ⟩ ≠ 0`.
-/
theorem constTerm_exp_todd {K : Type*} [Field K] [CharZero K] (μ : Fin 3 → K)
    (t : SimpleRatTerm) (hω : dotWith K μ t.ω ≠ 0) (hθ : dotWith K μ t.θ ≠ 0) :
    LaurentSeries.constTerm (evalSimpleTerm (expChar K μ) t) = evalSimpleTodd K μ t := by
  rw [evalSimpleTerm_def, zPow_expChar, zPow_expChar, zPow_expChar, zPow_expChar,
    evalSimpleTodd_def]
  exact LaurentSeries.constTerm_exp_diff_div_one_sub hω hθ _ _

private noncomputable def algNum (t : SimpleRatTerm) : SymAlg :=
  AddMonoidAlgebra.single t.m₁ 1 - AddMonoidAlgebra.single t.m₂ 1

private noncomputable def algDen (t : SimpleRatTerm) : SymAlg :=
  (1 - AddMonoidAlgebra.single t.ω 1) * (1 - AddMonoidAlgebra.single t.θ 1)

private noncomputable def sumRatNum : List SimpleRatTerm → SymAlg
  | [] => 0
  | t :: ts => algNum t * (ts.map algDen).prod + algDen t * sumRatNum ts

private lemma eval_list_sum_rat {F : Type*} [Field F] (f : SymAlg →+* F)
    (ts : List SimpleRatTerm) (hden : ∀ t ∈ ts, f (algDen t) ≠ 0) :
    f (ts.map algDen).prod ≠ 0 ∧
      (ts.map fun t ↦ f (algNum t) / f (algDen t)).sum =
        f (sumRatNum ts) / f (ts.map algDen).prod := by
  induction ts with
  | nil =>
    simp [sumRatNum]
  | cons t ts ih =>
    have ht : f (algDen t) ≠ 0 := hden t (List.mem_cons_self)
    have hts : ∀ t' ∈ ts, f (algDen t') ≠ 0 :=
      fun t' ht' ↦ hden t' (List.mem_cons_of_mem t ht')
    obtain ⟨hprod_ne, hsum_eq⟩ := ih hts
    rw [List.map_cons, List.prod_cons, map_mul]
    refine ⟨mul_ne_zero ht hprod_ne, ?_⟩
    rw [List.map_cons, List.sum_cons, hsum_eq]
    dsimp [sumRatNum]
    simp only [map_add, map_mul]
    field_simp [ht, hprod_ne]

private lemma constTerm_list_sum {K : Type*} [Field K] (ls : List K⸨X⸩) :
    LaurentSeries.constTerm ls.sum = (ls.map LaurentSeries.constTerm).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, LaurentSeries.constTerm_add, ih]

/-- Rational-function bridge: if an element `P : SymAlg` equals a sum of simple
rational terms in `SymField` with nonzero denominator vectors `neededVecs ts`, then its
exponential substitution `evalExpSeriesHom K μ P` equals the corresponding sum in `K⸨X⸩` for any
`μ` avoiding zero denominators on `neededVecs ts`. -/
theorem evalSimpleTerm_symAlg_bridge {K : Type*} [Field K] [CharZero K]
    (μ : Fin 3 → K) (P : SymAlg) (ts : List SimpleRatTerm)
    (hne_vec : ∀ v ∈ neededVecs ts, v ≠ 0)
    (hμ : ∀ v ∈ neededVecs ts, dotWith K μ v ≠ 0)
    (hSym : algebraMap SymAlg SymField P = (ts.map (evalSimpleTerm symMonHom)).sum) :
    evalExpSeriesHom K μ P = (ts.map (evalSimpleTerm (expChar K μ))).sum := by
  have hmem_ω : ∀ t ∈ ts, t.ω ∈ neededVecs ts := fun t ht ↦
    (mem_neededVecs_iff ts t.ω).mpr ⟨t, ht, Or.inl rfl⟩
  have hmem_θ : ∀ t ∈ ts, t.θ ∈ neededVecs ts := fun t ht ↦
    (mem_neededVecs_iff ts t.θ).mpr ⟨t, ht, Or.inr rfl⟩
  have hsym_den : ∀ t ∈ ts, algebraMap SymAlg SymField (algDen t) ≠ 0 := by
    intro t ht
    dsimp [algDen]
    simp only [map_mul, map_sub, map_one, ← symMon_def]
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
    · rw [ne_comm, ← symMon_zero, ne_eq, symMon_eq_iff]
      exact hne_vec t.ω (hmem_ω t ht)
    · rw [ne_comm, ← symMon_zero, ne_eq, symMon_eq_iff]
      exact hne_vec t.θ (hmem_θ t ht)
  obtain ⟨hD_sym_ne, hsum_sym⟩ := eval_list_sum_rat (algebraMap SymAlg SymField) ts hsym_den
  have hSym_rats : (ts.map (evalSimpleTerm symMonHom)).sum =
      (ts.map fun t ↦ algebraMap SymAlg SymField (algNum t) /
        algebraMap SymAlg SymField (algDen t)).sum := by
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    rw [evalSimpleTerm_def, zPow_symMonHom, zPow_symMonHom, zPow_symMonHom, zPow_symMonHom]
    dsimp [algNum, algDen]
    simp only [map_sub, map_mul, map_one, ← symMon_def]
  rw [hSym_rats, hsum_sym] at hSym
  have hAlg_mul : algebraMap SymAlg SymField (P * (ts.map algDen).prod) =
      algebraMap SymAlg SymField (sumRatNum ts) := by
    rw [map_mul, hSym, div_mul_cancel₀ _ hD_sym_ne]
  have hAlg_eq : P * (ts.map algDen).prod = sumRatNum ts :=
    IsFractionRing.injective SymAlg SymField hAlg_mul
  have hexp_den : ∀ t ∈ ts, evalExpSeriesHom K μ (algDen t) ≠ 0 := by
    intro t ht
    dsimp [algDen]
    simp only [map_mul, map_sub, map_one, evalExpSeriesHom_single_one]
    exact mul_ne_zero (one_sub_zPow_expChar_ne_zero (hμ t.ω (hmem_ω t ht)))
      (one_sub_zPow_expChar_ne_zero (hμ t.θ (hmem_θ t ht)))
  obtain ⟨hD_exp_ne, hsum_exp⟩ := eval_list_sum_rat (evalExpSeriesHom K μ) ts hexp_den
  have hExp_mul := congrArg (evalExpSeriesHom K μ) hAlg_eq
  rw [map_mul] at hExp_mul
  have hExp_rats : evalExpSeriesHom K μ P =
      (ts.map fun t ↦ evalExpSeriesHom K μ (algNum t) / evalExpSeriesHom K μ (algDen t)).sum := by
    rw [hsum_exp, eq_div_iff hD_exp_ne]
    exact hExp_mul
  rw [hExp_rats]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  rw [evalSimpleTerm_def]
  dsimp [algNum, algDen]
  simp only [map_sub, map_mul, map_one, evalExpSeriesHom_single_one]

/-- Combined Section 3.5 formula (`\label{AZ3}` + `\label{CT5times}`): taking the constant term in
`s` evaluates `evalExpSeriesHom K μ P` as the sum of `evalSimpleTodd K μ t`. -/
theorem constTerm_evalExp_eq_sum_todd {K : Type*} [Field K] [CharZero K]
    (μ : Fin 3 → K) (P : SymAlg) (ts : List SimpleRatTerm)
    (hne_vec : ∀ v ∈ neededVecs ts, v ≠ 0)
    (hμ : ∀ v ∈ neededVecs ts, dotWith K μ v ≠ 0)
    (hSym : algebraMap SymAlg SymField P = (ts.map (evalSimpleTerm symMonHom)).sum) :
    LaurentSeries.constTerm (evalExpSeriesHom K μ P) = (ts.map (evalSimpleTodd K μ)).sum := by
  rw [evalSimpleTerm_symAlg_bridge μ P ts hne_vec hμ hSym, constTerm_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  have hω : dotWith K μ t.ω ≠ 0 :=
    hμ t.ω ((mem_neededVecs_iff ts t.ω).mpr ⟨t, ht, Or.inl rfl⟩)
  have hθ : dotWith K μ t.θ ≠ 0 :=
    hμ t.θ ((mem_neededVecs_iff ts t.θ).mpr ⟨t, ht, Or.inr rfl⟩)
  exact constTerm_exp_todd μ t hω hθ

end ExponentialEvaluation

section DeterministicCauchyBound

/-- One update step of the deterministic Cauchy root bound for quadratic polynomials
`v 0 + v 1 * q + v 2 * q^2`. -/
def cauchyStep (M : ℚ) (v : Fin 3 → ℚ) : ℚ :=
  if v 2 ≠ 0 then max M (2 + |v 0 / v 2| + |v 1 / v 2|)
  else if v 1 ≠ 0 then max M (1 + |v 0 / v 1|)
  else M

/-- Definitional expansion of `cauchyStep`. -/
theorem cauchyStep_def (M : ℚ) (v : Fin 3 → ℚ) :
    cauchyStep M v =
      if v 2 ≠ 0 then max M (2 + |v 0 / v 2| + |v 1 / v 2|)
      else if v 1 ≠ 0 then max M (1 + |v 0 / v 1|)
      else M := by
  dsimp only [cauchyStep]

/-- Deterministic Cauchy bound for a list of nonzero vectors `vs : List (Fin 3 → ℚ)`. -/
def cauchyBound (vs : List (Fin 3 → ℚ)) : ℚ :=
  vs.foldl cauchyStep 1

/-- Definitional expansion of `cauchyBound`. -/
theorem cauchyBound_def (vs : List (Fin 3 → ℚ)) :
    cauchyBound vs = vs.foldl cauchyStep 1 := by
  dsimp only [cauchyBound]

/-- Deterministic choice `μ = ![1, q, q * q]` avoiding zero denominators on all nonzero vectors
in `vs`. -/
def goodExpVec (vs : List (Fin 3 → ℚ)) : Fin 3 → ℚ :=
  let q := cauchyBound vs
  ![1, q, q * q]

/-- Definitional expansion of `goodExpVec`. -/
theorem goodExpVec_def (vs : List (Fin 3 → ℚ)) :
    goodExpVec vs =
      let q := cauchyBound vs
      ![1, q, q * q] := by
  dsimp only [goodExpVec]

private lemma le_cauchyStep (M : ℚ) (v : Fin 3 → ℚ) : M ≤ cauchyStep M v := by
  dsimp [cauchyStep]
  split_ifs <;> simp

private lemma le_foldl_cauchyStep (vs : List (Fin 3 → ℚ)) :
    ∀ M : ℚ, M ≤ vs.foldl cauchyStep M := by
  induction vs with
  | nil => intro M; exact le_rfl
  | cons w ws ih =>
    intro M
    exact (le_cauchyStep M w).trans (ih (cauchyStep M w))

private lemma cauchyStep_bounds_of_mem (vs : List (Fin 3 → ℚ)) {v : Fin 3 → ℚ} (hv : v ∈ vs) :
    ∀ M : ℚ,
      (v 2 ≠ 0 → 2 + |v 0 / v 2| + |v 1 / v 2| ≤ vs.foldl cauchyStep M) ∧
      (v 2 = 0 → v 1 ≠ 0 → 1 + |v 0 / v 1| ≤ vs.foldl cauchyStep M) := by
  induction vs with
  | nil => cases hv
  | cons w ws ih =>
    intro M
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hv with rfl | hws
    · refine ⟨fun hv2 ↦ ?_, fun hv2 hv1 ↦ ?_⟩
      · have h1 : 2 + |v 0 / v 2| + |v 1 / v 2| ≤ cauchyStep M v := by
          dsimp [cauchyStep]; rw [ite_eq_left hv2]; exact le_max_right _ _
        exact h1.trans (le_foldl_cauchyStep ws (cauchyStep M v))
      · have h1 : 1 + |v 0 / v 1| ≤ cauchyStep M v := by
          dsimp [cauchyStep]; rw [ite_eq_right (not_not.mpr hv2), ite_eq_left hv1]
          exact le_max_right _ _
        exact h1.trans (le_foldl_cauchyStep ws (cauchyStep M v))
    · exact ih hws (cauchyStep M w)

theorem one_le_cauchyBound (vs : List (Fin 3 → ℚ)) : 1 ≤ cauchyBound vs :=
  le_foldl_cauchyStep vs 1

/-- Every nonzero vector `v ∈ vs` has nonzero pairing `dotWith ℚ (goodExpVec vs) v ≠ 0`. -/
theorem dotWith_goodExpVec_ne_zero (vs : List (Fin 3 → ℚ)) (hne : ∀ v ∈ vs, v ≠ 0) :
    ∀ v ∈ vs, dotWith ℚ (goodExpVec vs) v ≠ 0 := by
  intro v hv
  let q : ℚ := cauchyBound vs
  have hq1 : 1 ≤ q := one_le_cauchyBound vs
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hdot : dotWith ℚ (goodExpVec vs) v = v 0 + v 1 * q + v 2 * (q * q) := by
    rw [dotWith_apply, Fin.sum_univ_three]
    dsimp [goodExpVec, q]
    change v 0 * 1 + v 1 * cauchyBound vs + v 2 * (cauchyBound vs * cauchyBound vs) = _
    ring
  rw [hdot]
  obtain ⟨hb2, hb1⟩ := cauchyStep_bounds_of_mem vs hv 1
  by_cases hv2 : v 2 ≠ 0
  · have hbd : 2 + |v 0 / v 2| + |v 1 / v 2| ≤ q := hb2 hv2
    have hv2_abs : 0 < |v 2| := abs_pos.mpr hv2
    have hmul := mul_le_mul_of_nonneg_left hbd (mul_pos hv2_abs hq0).le
    have hdiv0 : |v 2| * |v 0 / v 2| = |v 0| := by
      rw [← abs_mul, mul_div_cancel₀ _ hv2]
    have hdiv1 : |v 2| * |v 1 / v 2| = |v 1| := by
      rw [← abs_mul, mul_div_cancel₀ _ hv2]
    have hrhs : |v 2| * q * (2 + |v 0 / v 2| + |v 1 / v 2|) =
        2 * |v 2| * q + |v 0| * q + |v 1| * q := by
      calc
        |v 2| * q * (2 + |v 0 / v 2| + |v 1 / v 2|)
            = 2 * |v 2| * q + (|v 2| * |v 0 / v 2|) * q + (|v 2| * |v 1 / v 2|) * q := by ring
        _ = 2 * |v 2| * q + |v 0| * q + |v 1| * q := by rw [hdiv0, hdiv1]
    have hq_abs0 : |v 0| ≤ |v 0| * q := le_mul_of_one_le_right (abs_nonneg _) hq1
    have h2pos : 0 < 2 * |v 2| * q := by positivity
    have hlt_main : |v 0| + |v 1| * q < |v 2| * (q * q) := by
      have h1 : |v 0| + |v 1| * q < 2 * |v 2| * q + |v 0| * q + |v 1| * q := by linarith
      have h2 : 2 * |v 2| * q + |v 0| * q + |v 1| * q ≤ |v 2| * q * q := by
        linarith [hrhs, hmul]
      linarith
    intro heq
    have hneg : -(v 2 * (q * q)) = v 0 + v 1 * q := by linarith
    have habs_eq : |v 2 * (q * q)| = |v 0 + v 1 * q| := by
      rw [← abs_neg (v 2 * (q * q)), hneg]
    have habs_l : |v 2 * (q * q)| = |v 2| * (q * q) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hq0.le hq0.le)]
    have habs_r : |v 0 + v 1 * q| ≤ |v 0| + |v 1| * q := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_nonneg hq0.le]
    linarith
  · push Not at hv2
    by_cases hv1 : v 1 ≠ 0
    · have hbd : 1 + |v 0 / v 1| ≤ q := hb1 hv2 hv1
      have hv1_abs : 0 < |v 1| := abs_pos.mpr hv1
      have hmul := mul_le_mul_of_nonneg_left hbd hv1_abs.le
      have hdiv0 : |v 1| * |v 0 / v 1| = |v 0| := by
        rw [← abs_mul, mul_div_cancel₀ _ hv1]
      have hlt_main : |v 0| < |v 1| * q := by
        have : |v 1| * (1 + |v 0 / v 1|) = |v 1| + |v 0| := by rw [mul_add, mul_one, hdiv0]
        linarith
      intro heq
      have hneg : -(v 1 * q) = v 0 := by rw [hv2, zero_mul, add_zero] at heq; linarith
      have habs_eq : |v 1 * q| = |v 0| := by rw [← abs_neg (v 1 * q), hneg]
      rw [abs_mul, abs_of_nonneg hq0.le] at habs_eq
      linarith
    · push Not at hv1
      have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hne v hv
        ext i; fin_cases i <;> assumption
      simpa [hv2, hv1] using hv0

end DeterministicCauchyBound

end Papers.arxiv_2406_18955
