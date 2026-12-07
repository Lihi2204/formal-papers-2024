module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Cox, "Notes on Three Formulas of
   Abel", arXiv:2410.03745, https://arxiv.org/abs/2410.03745. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03745.LogarithmicPuiseux
public import Papers.arxiv_2410_03745.Residues

/-! # Abel's Integral Formula for Rational Differentials and Partial Fraction Antiderivatives

Puiseux embeddings of `RatFunc` at finite points `x = β` and at `x = ∞`, Abel's integral formula
for rational differentials (Theorem A.4, Equation (A.7)), an unconditional
instantiation over `logExtField (RatFunc K) (Option K)`, and explicit partial-fraction
antiderivative evaluations for David A. Cox, *Notes on Three Formulas of Abel*
(`arXiv:2410.03745v1`), Appendix A. Proved under standard Lean axioms. Source discrepancies:
None. -/

public section
noncomputable section

namespace Papers.arxiv_2410_03745
open Polynomial
open scoped LaurentSeries nonZeroDivisors

/-! ### Section 1: Puiseux Embeddings of `RatFunc` at `x = β` and `x = ∞` -/

section RatFuncPuiseuxEmbeddings
private theorem algebraMap_puiseux_eq_single {L : Type*} [Field L] (c : L) :
    algebraMap L (TauCeti.puiseuxField L) c = TauCeti.puiseuxField.single L 0 c := by
  have h1 : TauCeti.puiseuxField.single L 0 1 = 1 := Subtype.ext (by simp)
  rw [← mul_one (algebraMap _ _ c), ← h1, TauCeti.puiseuxField.algebraMap_mul_single, mul_one]
private theorem orderTop_eq_coe_order {L : Type*} [Field L] {x : HahnSeries ℚ L} (hx : x ≠ 0) :
    x.orderTop = (x.order : WithTop ℚ) := by simp [HahnSeries.orderTop, HahnSeries.order, hx]
/-- Uniqueness of `(c, e, W)` in `z = c * t^e * (1 + W)` whenever `c ≠ 0` and `0 < W.orderTop`. -/
theorem eq_puiseuxLeadCoeff_and_order_and_tail {F : Type*} [Field F]
    {z W : TauCeti.puiseuxField F} {c : F} {e : ℚ} (hc : c ≠ 0)
    (hW : 0 < (W : HahnSeries ℚ F).orderTop)
    (hz : z = algebraMap F (TauCeti.puiseuxField F) c *
      TauCeti.puiseuxField.single F e 1 * (1 + W)) :
    z ≠ 0 ∧ puiseuxLeadCoeff z = c ∧ puiseuxOrder z = e ∧ puiseuxTail z = W := by
  have hm_eq : algebraMap F (TauCeti.puiseuxField F) c * TauCeti.puiseuxField.single F e 1 =
      TauCeti.puiseuxField.single F e c := by
    rw [TauCeti.puiseuxField.algebraMap_mul_single, mul_one]
  have hm_ne := TauCeti.puiseuxField.single_eq_zero_iff (K := F) (q := e) |>.not.mpr hc
  have hz_ne : z ≠ 0 := by
    rw [hz, hm_eq]; exact mul_ne_zero hm_ne (one_add_ne_zero_of_orderTop_pos hW)
  have hze : (z : HahnSeries ℚ F).coeff e = c := by
    rw [hz, hm_eq, IntermediateField.coe_mul, TauCeti.puiseuxField.coe_single, mul_comm,
      HahnSeries.coeff_mul_single, sub_self, IntermediateField.coe_add, IntermediateField.coe_one,
      HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_orderTop hW]; simp [HahnSeries.coeff_one]
  have hz_lt : ∀ q : ℚ, q < e → (z : HahnSeries ℚ F).coeff q = 0 := fun q hq ↦ by
    have hr : q - e < 0 := sub_lt_zero.mpr hq
    rw [hz, hm_eq, IntermediateField.coe_mul, TauCeti.puiseuxField.coe_single, mul_comm,
      HahnSeries.coeff_mul_single, IntermediateField.coe_add, IntermediateField.coe_one,
      HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_trans (WithTop.coe_lt_coe.mpr hr) hW)]
    simp [HahnSeries.coeff_one, ne_of_lt hr]
  have htop := orderTop_eq_coe_order (Subtype.coe_ne_coe.mpr hz_ne)
  have hord : puiseuxOrder z = e := by
    rw [puiseuxOrder_def]; exact le_antisymm
      (WithTop.coe_le_coe.mp (htop ▸ HahnSeries.orderTop_le_of_coeff_ne_zero (hze ▸ hc)))
      (by by_contra! hlt; exact HahnSeries.coeff_orderTop_ne htop (hz_lt _ hlt))
  have hlead : puiseuxLeadCoeff z = c := by
    rw [puiseuxLeadCoeff_def, ← puiseuxOrder_def, hord, hze]
  refine ⟨hz_ne, hlead, hord, ?_⟩
  rw [puiseuxTail_of_ne_zero hz_ne, hlead, hord, hz, hm_eq, mul_comm _ (1 + W),
    mul_inv_cancel_right₀ hm_ne, add_sub_cancel_left]

/-- Level-one Puiseux expansion `RatFunc L →ₐ[L] TauCeti.puiseuxField L` at `x = β` in `x - β`. -/
def ratFuncToPuiseuxAt {L : Type*} [Field L] (β : L) : RatFunc L →ₐ[L] TauCeti.puiseuxField L :=
  (TauCeti.puiseuxField.levelEmbedding L 1).comp ((ratFuncPlaceAt β).laurentSeriesExpansion
    (TauCeti.Place.degree_adicOfIrreducible_X_sub_C β)
    (TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self β))
/-- Explicit composition unfolding of `ratFuncToPuiseuxAt`. -/
theorem ratFuncToPuiseuxAt_def {L : Type*} [Field L] (β : L) (g : RatFunc L) :
    ratFuncToPuiseuxAt β g = TauCeti.puiseuxField.levelEmbedding L 1
      ((ratFuncPlaceAt β).laurentSeriesExpansion
        (TauCeti.Place.degree_adicOfIrreducible_X_sub_C β)
        (TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self β) g) := (rfl)
@[simp] theorem ratFuncToPuiseuxAt_C {L : Type*} [Field L] (β c : L) :
    ratFuncToPuiseuxAt β (RatFunc.C c) = algebraMap L (TauCeti.puiseuxField L) c := by
  rw [← RatFunc.algebraMap_eq_C]; exact (ratFuncToPuiseuxAt β).commutes c
@[simp] theorem ratFuncToPuiseuxAt_X_sub_C {L : Type*} [Field L] (β : L) :
    ratFuncToPuiseuxAt β (RatFunc.X - RatFunc.C β) = TauCeti.puiseuxField.single L 1 1 := by
  rw [ratFuncToPuiseuxAt_def, TauCeti.Place.laurentSeriesExpansion_uniformizer]
  simpa using TauCeti.puiseuxField.levelEmbedding_single_self (K := L) 1
@[simp] theorem ratFuncToPuiseuxAt_X {L : Type*} [Field L] (β : L) :
    ratFuncToPuiseuxAt β RatFunc.X =
      algebraMap L (TauCeti.puiseuxField L) β + TauCeti.puiseuxField.single L 1 1 := by
  conv_lhs => rw [show (RatFunc.X : RatFunc L) = RatFunc.C β + (RatFunc.X - RatFunc.C β) by ring]
  rw [map_add, ratFuncToPuiseuxAt_C, ratFuncToPuiseuxAt_X_sub_C]
/-- Puiseux residue of `ratFuncToPuiseuxAt β g` agrees with `ratFuncResAt β g`. -/
@[simp] theorem residue_ratFuncToPuiseuxAt {L : Type*} [Field L] (β : L) (g : RatFunc L) :
    TauCeti.puiseuxField.residue L (ratFuncToPuiseuxAt β g) = ratFuncResAt β g := by
  rw [ratFuncToPuiseuxAt_def, TauCeti.puiseuxField.residue_levelEmbedding, PNat.one_coe,
    Nat.cast_one, ratFuncResAt_def, TauCeti.Place.laurentCoeff_apply]
/-- A rational function regular at `β` expands with non-negative `orderTop` in `x - β`. -/
theorem orderTop_ratFuncToPuiseuxAt_nonneg_of_mem_integers {L : Type*} [Field L] {β : L}
    {g : RatFunc L} (hg : g ∈ (ratFuncPlaceAt β).integers) :
    0 ≤ ((ratFuncToPuiseuxAt β g : TauCeti.puiseuxField L) : HahnSeries ℚ L).orderTop := by
  have hneg : ∀ q : ℚ, q < 0 →
      ((ratFuncToPuiseuxAt β g : TauCeti.puiseuxField L) : HahnSeries ℚ L).coeff q = 0 :=
    fun q hq ↦ by
      rw [ratFuncToPuiseuxAt_def, TauCeti.puiseuxField.coe_levelEmbedding]
      by_cases hden : q.den ∣ (1 : ℕ+)
      · have hden1 : q.den = 1 := Nat.dvd_one.mp hden
        have hq_int : q = (q.num : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den q, hden1, Nat.cast_one, div_one]
        have hq_eq : q = (q.num : ℚ) / ((1 : ℕ+) : ℚ) := by
          rw [PNat.one_coe, Nat.cast_one, div_one]; exact hq_int
        have hnum_neg : q.num < 0 := by exact_mod_cast (hq_int ▸ hq : (q.num : ℚ) < 0)
        rw [hq_eq, LaurentSeries.coeff_ramifiedEmbedding_intCast_div,
          (ratFuncPlaceAt β).laurentSeriesExpansion_coe _ _ ⟨g, hg⟩,
          HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
        rintro ⟨m, _, hm⟩; change (m : ℤ) = q.num at hm; omega
      · exact LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd 1 _ hden
  by_cases hz : ((ratFuncToPuiseuxAt β g : TauCeti.puiseuxField L) : HahnSeries ℚ L) = 0
  · rw [hz]; simp
  · obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hz)
    rw [← hq, WithTop.coe_nonneg]; by_contra! hlt
    exact HahnSeries.coeff_orderTop_ne hq.symm (hneg q hlt)

/-- Level-one Puiseux expansion `RatFunc L →ₐ[L] TauCeti.puiseuxField L` at `x = ∞` in `t = 1/x`. -/
def ratFuncToPuiseuxInfty (L : Type*) [Field L] : RatFunc L →ₐ[L] TauCeti.puiseuxField L :=
  (TauCeti.puiseuxField.levelEmbedding L 1).comp ((TauCeti.Place.infty L).laurentSeriesExpansion
    (TauCeti.Place.degree_infty L) TauCeti.Place.ord_infty_inv_X)
/-- Explicit composition unfolding of `ratFuncToPuiseuxInfty`. -/
theorem ratFuncToPuiseuxInfty_def (L : Type*) [Field L] (g : RatFunc L) :
    ratFuncToPuiseuxInfty L g = TauCeti.puiseuxField.levelEmbedding L 1
      ((TauCeti.Place.infty L).laurentSeriesExpansion (TauCeti.Place.degree_infty L)
        TauCeti.Place.ord_infty_inv_X g) := (rfl)
@[simp] theorem ratFuncToPuiseuxInfty_C {L : Type*} [Field L] (c : L) :
    ratFuncToPuiseuxInfty L (RatFunc.C c) = algebraMap L (TauCeti.puiseuxField L) c := by
  rw [← RatFunc.algebraMap_eq_C]; exact (ratFuncToPuiseuxInfty L).commutes c
theorem ratFuncToPuiseuxInfty_inv_X (L : Type*) [Field L] :
    ratFuncToPuiseuxInfty L RatFunc.X⁻¹ = TauCeti.puiseuxField.single L 1 1 := by
  rw [ratFuncToPuiseuxInfty_def, TauCeti.Place.laurentSeriesExpansion_uniformizer]
  simpa using TauCeti.puiseuxField.levelEmbedding_single_self (K := L) 1
@[simp] theorem ratFuncToPuiseuxInfty_X (L : Type*) [Field L] :
    ratFuncToPuiseuxInfty L RatFunc.X = TauCeti.puiseuxField.single L (-1) 1 := by
  conv_lhs => rw [show (RatFunc.X : RatFunc L) = (RatFunc.X⁻¹)⁻¹ from (inv_inv _).symm]
  rw [map_inv₀, ratFuncToPuiseuxInfty_inv_X, TauCeti.puiseuxField.inv_single, inv_one]
/-- `puiseuxPiInfty` of `ratFuncToPuiseuxInfty L g` agrees with `ratFuncPi g`. -/
@[simp] theorem puiseuxPiInfty_ratFuncToPuiseuxInfty {L : Type*} [Field L] (g : RatFunc L) :
    puiseuxPiInfty (ratFuncToPuiseuxInfty L g) = ratFuncPi g := by
  rw [puiseuxPiInfty_def, ratFuncToPuiseuxInfty_def, TauCeti.puiseuxField.coe_levelEmbedding,
    show (1 : ℚ) = ((1 : ℤ) : ℚ) / (1 : ℕ+) by simp,
    LaurentSeries.coeff_ramifiedEmbedding_intCast_div, ratFuncPi_def]

section BaseChange
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
omit [Algebra K F] in
private theorem eq_on_ratFunc_of_X_and_C (Φ₁ Φ₂ : RatFunc K →+* TauCeti.puiseuxField F)
    (hC : ∀ c : K, Φ₁ (RatFunc.C c) = Φ₂ (RatFunc.C c)) (hX : Φ₁ RatFunc.X = Φ₂ RatFunc.X)
    (g : RatFunc K) : Φ₁ g = Φ₂ g := by
  have hpoly : ∀ P : K[X], Φ₁ (algebraMap K[X] (RatFunc K) P) =
      Φ₂ (algebraMap K[X] (RatFunc K) P) := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      simp only [map_mul, map_pow, hC c, hX]
  conv_lhs => rw [← RatFunc.num_div_denom g]
  conv_rhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, map_div₀, hpoly g.num, hpoly g.denom]
/-- Base-change compatibility of `ratFuncToPuiseuxAt` along `K → F`. -/
theorem ratFuncToPuiseuxAt_ratFuncBaseChange (β : K) (g : RatFunc K) :
    ratFuncToPuiseuxAt (algebraMap K F β) (ratFuncBaseChange F g) =
      puiseuxBaseChange F (ratFuncToPuiseuxAt β g) :=
  eq_on_ratFunc_of_X_and_C
    ((ratFuncToPuiseuxAt (algebraMap K F β)).toRingHom.comp (ratFuncBaseChange F).toRingHom)
    ((puiseuxBaseChange F).toRingHom.comp (ratFuncToPuiseuxAt β).toRingHom)
    (fun c ↦ by simp [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K F])
    (by simp [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K F]) g
/-- Base-change compatibility of `ratFuncToPuiseuxInfty` along `K → F`. -/
theorem ratFuncToPuiseuxInfty_ratFuncBaseChange (g : RatFunc K) :
    ratFuncToPuiseuxInfty F (ratFuncBaseChange F g) =
      puiseuxBaseChange F (ratFuncToPuiseuxInfty K g) :=
  eq_on_ratFunc_of_X_and_C
    ((ratFuncToPuiseuxInfty F).toRingHom.comp (ratFuncBaseChange F).toRingHom)
    ((puiseuxBaseChange F).toRingHom.comp (ratFuncToPuiseuxInfty K).toRingHom)
    (fun c ↦ by simp [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K F])
    (by simp [RingHom.comp_apply]) g
@[simp] theorem puiseuxMapCoeffs_ratFuncToPuiseuxAt_ratFuncBaseChange (D : Derivation K F F)
    (β : K) (g : RatFunc K) :
    puiseuxMapCoeffs D (ratFuncToPuiseuxAt (algebraMap K F β) (ratFuncBaseChange F g)) = 0 := by
  rw [ratFuncToPuiseuxAt_ratFuncBaseChange, puiseuxMapCoeffs_puiseuxBaseChange]
@[simp] theorem puiseuxMapCoeffs_ratFuncToPuiseuxInfty_ratFuncBaseChange (D : Derivation K F F)
    (g : RatFunc K) :
    puiseuxMapCoeffs D (ratFuncToPuiseuxInfty F (ratFuncBaseChange F g)) = 0 := by
  rw [ratFuncToPuiseuxInfty_ratFuncBaseChange, puiseuxMapCoeffs_puiseuxBaseChange]
end BaseChange
end RatFuncPuiseuxEmbeddings

/-! ### Section 2: Abel's Integral Formula for Rational Differentials -/

section AbelRationalIntegral
/-- Extension-field version of Abel's rational-function formula over any field extension `F / K`
for `φ : RatFunc K` and `a : F` avoiding the poles of `φ`. -/
theorem abel_rational_formula_baseChange {K F : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    [Field F] [Algebra K F] (φ : RatFunc K) {a : F}
    (ha : ∀ β ∈ φ.denom.roots.toFinset, a ≠ algebraMap K F β) :
    ratFuncEvalAt a (ratFuncBaseChange F φ) =
      (∑ β ∈ φ.denom.roots.toFinset, ratFuncResAt (algebraMap K F β)
        (ratFuncBaseChange F φ / (RatFunc.C a - RatFunc.X))) -
      ratFuncPi (ratFuncBaseChange F φ / (RatFunc.C a - RatFunc.X)) := by
  classical
  let φ_F := ratFuncBaseChange F φ
  let N' := φ.num.map (algebraMap K F); let D' := φ.denom.map (algebraMap K F)
  have hD'0 : D' ≠ 0 := Polynomial.map_ne_zero φ.denom_ne_zero
  have hφ_F : φ_F = algebraMap F[X] (RatFunc F) N' / algebraMap F[X] (RatFunc F) D' := by
    dsimp only [φ_F, N', D']; conv_lhs => rw [← RatFunc.num_div_denom φ]
    rw [map_div₀, ratFuncBaseChange_algebraMap_polynomial, ratFuncBaseChange_algebraMap_polynomial]
  have hD'split : D'.Splits := (IsAlgClosed.splits φ.denom).map (algebraMap K F)
  have hD'roots : ∀ y, D'.IsRoot y → y ∈ φ.denom.roots.toFinset.image (algebraMap K F) :=
    fun y hy ↦ by
      have hy0 : (φ.denom.map (algebraMap K F)).eval y = 0 := hy
      rw [(IsAlgClosed.splits φ.denom).eq_prod_roots_of_monic φ.monic_denom,
        Polynomial.map_multiset_prod, eval_multiset_prod] at hy0
      obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hy0)
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hq
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
        sub_eq_zero] at hp0
      exact hp0 ▸ Finset.mem_image_of_mem (algebraMap K F) (Multiset.mem_toFinset.mpr hβ)
  obtain ⟨r, hr⟩ := RatFunc.denom_div_dvd N' D'; rw [← hφ_F] at hr
  have hd_s : φ_F.denom.Splits :=
    ((splits_mul φ_F.denom_ne_zero (right_ne_zero_of_mul (hr ▸ hD'0))).mp (hr ▸ hD'split)).1
  have hd_r : ∀ y, φ_F.denom.IsRoot y → y ∈ φ.denom.roots.toFinset.image (algebraMap K F) :=
    fun y hy ↦ hD'roots y (eval_eq_zero_of_dvd_of_eval_eq_zero (hr ▸ dvd_mul_right _ _) hy)
  have ha_notMem : a ∉ φ.denom.roots.toFinset.image (algebraMap K F) := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun β hβ h ↦ ha β hβ h.symm
  have hmain := ratFuncEvalAt_eq_sum_res_sub_pi_of_splits φ_F hd_s hd_r ha_notMem
  rwa [Finset.sum_image fun _ _ _ _ h ↦ (algebraMap K F).injective h] at hmain

private theorem orderTop_single_one_pos {F : Type*} [Field F] (u : F) :
    0 < ((TauCeti.puiseuxField.single F 1 u : TauCeti.puiseuxField F) : HahnSeries ℚ F).orderTop :=
  by rw [TauCeti.puiseuxField.coe_single]; by_cases hu : u = 0
     · simp [hu]
     · rw [HahnSeries.orderTop_single hu]; exact WithTop.coe_pos.mpr zero_lt_one
/-- Puiseux factorization data for `a - x` at `x = β_F`: leading coefficient `a - β_F`, order `0`,
and positive-order tail `-(x - β_F) / (a - β_F)`. -/
theorem puiseux_factorization_sub_at {F : Type*} [Field F] {a β_F : F} (ha : a ≠ β_F) :
    let z := ratFuncToPuiseuxAt β_F (RatFunc.C a - RatFunc.X)
    z ≠ 0 ∧ puiseuxLeadCoeff z = a - β_F ∧ puiseuxOrder z = 0 ∧
      puiseuxTail z = TauCeti.puiseuxField.single F 1 (-(a - β_F)⁻¹) := by
  intro z; have hc : a - β_F ≠ 0 := sub_ne_zero.mpr ha
  refine eq_puiseuxLeadCoeff_and_order_and_tail hc (orderTop_single_one_pos _) ?_
  have h1 : TauCeti.puiseuxField.single F 0 (1 : F) = 1 := Subtype.ext (by simp)
  dsimp only [z]; rw [map_sub, ratFuncToPuiseuxAt_C, ratFuncToPuiseuxAt_X, h1, mul_one, mul_add,
    mul_one, TauCeti.puiseuxField.algebraMap_mul_single, mul_neg, mul_inv_cancel₀ hc, map_sub,
    algebraMap_puiseux_eq_single (a : F), algebraMap_puiseux_eq_single β_F,
    show TauCeti.puiseuxField.single F 1 (-1 : F) = -TauCeti.puiseuxField.single F 1 1 from
      Subtype.ext (by simp)]; ring
/-- Puiseux factorization data for `a - x` at `x = ∞` (`t = 1 / x`): leading coefficient `-1`,
order `-1` (corresponding to `x^1`), and positive-order tail `-a / x`. -/
theorem puiseux_factorization_sub_infty {F : Type*} [Field F] (a : F) :
    let z := ratFuncToPuiseuxInfty F (RatFunc.C a - RatFunc.X)
    z ≠ 0 ∧ puiseuxLeadCoeff z = -1 ∧ puiseuxOrder z = -1 ∧
      puiseuxTail z = TauCeti.puiseuxField.single F 1 (-a) := by
  intro z; have hc : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine eq_puiseuxLeadCoeff_and_order_and_tail hc (orderTop_single_one_pos (-a)) ?_
  have hprod : TauCeti.puiseuxField.single F (-1) (-1 : F) *
      TauCeti.puiseuxField.single F 1 (-a) = TauCeti.puiseuxField.single F 0 a := Subtype.ext <| by
    rw [IntermediateField.coe_mul, TauCeti.puiseuxField.coe_single, TauCeti.puiseuxField.coe_single,
      TauCeti.puiseuxField.coe_single, HahnSeries.single_mul_single]; norm_num
  have hneg1 : TauCeti.puiseuxField.single F (-1) (-1 : F) =
      -TauCeti.puiseuxField.single F (-1) 1 := Subtype.ext (by simp)
  dsimp only [z]; rw [map_sub, ratFuncToPuiseuxInfty_C, ratFuncToPuiseuxInfty_X,
    TauCeti.puiseuxField.algebraMap_mul_single, mul_one, mul_add, mul_one, hprod, hneg1,
    algebraMap_puiseux_eq_single a]; abel
/-- Abel's integral formula for a rational differential `φ(a) da`: in any differential field
extension `F / K` with `D_a a = 1`, logarithmic primitives `L_fin β` for `a - β` at the poles of
`φ`, a `D_a`-constant `L_inf` for `log(-1)`, and integration constant `C`, `D_a` applied to
`∑_β res_β (φ(x) log_β(a - x)) - Π(φ(x) log_∞(a - x)) + C` recovers `φ(a)`. -/
theorem abel_rational_integral_formula {K F : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    [Field F] [CharZero F] [Algebra K F] (D_a : Derivation K F F) {a : F} (hDa : D_a a = 1)
    (φ : RatFunc K) (ha : ∀ β ∈ φ.denom.roots.toFinset, a ≠ algebraMap K F β) (L_fin : K → F)
    (hL_fin : ∀ β ∈ φ.denom.roots.toFinset, D_a (L_fin β) = 1 / (a - algebraMap K F β))
    {L_inf C : F} (hL_inf : D_a L_inf = 0) (hC : D_a C = 0) :
    D_a ((∑ β ∈ φ.denom.roots.toFinset, TauCeti.puiseuxField.residue F
          (ratFuncToPuiseuxAt (algebraMap K F β) (ratFuncBaseChange F φ) *
            puiseuxFormalLog (L_fin β)
              (ratFuncToPuiseuxAt (algebraMap K F β) (RatFunc.C a - RatFunc.X)))) -
        puiseuxPiInfty (ratFuncToPuiseuxInfty F (ratFuncBaseChange F φ) *
          puiseuxFormalLog L_inf (ratFuncToPuiseuxInfty F (RatFunc.C a - RatFunc.X))) + C) =
      ratFuncEvalAt a (ratFuncBaseChange F φ) := by
  have hfin : ∀ β ∈ φ.denom.roots.toFinset, D_a (TauCeti.puiseuxField.residue F
      (ratFuncToPuiseuxAt (algebraMap K F β) (ratFuncBaseChange F φ) * puiseuxFormalLog (L_fin β)
        (ratFuncToPuiseuxAt (algebraMap K F β) (RatFunc.C a - RatFunc.X)))) =
      ratFuncResAt (algebraMap K F β) (ratFuncBaseChange F φ / (RatFunc.C a - RatFunc.X)) :=
    fun β hβ ↦ by
      set β_F := algebraMap K F β; set θ_β := ratFuncToPuiseuxAt β_F (RatFunc.C a - RatFunc.X)
      obtain ⟨hθ0, hlead, -, -⟩ := puiseux_factorization_sub_at (ha β hβ)
      have hdθ : puiseuxMapCoeffs D_a θ_β = 1 := by
        dsimp only [θ_β]; rw [map_sub, ratFuncToPuiseuxAt_C, ratFuncToPuiseuxAt_X, map_sub,
          map_add, puiseuxMapCoeffs_algebraMap, puiseuxMapCoeffs_algebraMap,
          puiseuxMapCoeffs_single_one, hDa, D_a.map_algebraMap, add_zero, map_zero, sub_zero,
          map_one]
      have hLβ : D_a (L_fin β) = D_a (puiseuxLeadCoeff θ_β) / puiseuxLeadCoeff θ_β := by
        rw [hlead, map_sub, hDa, D_a.map_algebraMap, sub_zero, hL_fin β hβ]
      rw [← residue_puiseuxMapCoeffs, ratFuncToPuiseuxAt_ratFuncBaseChange,
        puiseuxMapCoeffs_puiseuxBaseChange_mul, puiseuxMapCoeffs_puiseuxFormalLog D_a hθ0 hLβ,
        hdθ, ← ratFuncToPuiseuxAt_ratFuncBaseChange, ← mul_div_assoc, mul_one, ← map_div₀,
        residue_ratFuncToPuiseuxAt]
  have hinf : D_a (puiseuxPiInfty (ratFuncToPuiseuxInfty F (ratFuncBaseChange F φ) *
      puiseuxFormalLog L_inf (ratFuncToPuiseuxInfty F (RatFunc.C a - RatFunc.X)))) =
      ratFuncPi (ratFuncBaseChange F φ / (RatFunc.C a - RatFunc.X)) := by
    set θ_inf := ratFuncToPuiseuxInfty F (RatFunc.C a - RatFunc.X)
    obtain ⟨hθ0, hlead, -, -⟩ := puiseux_factorization_sub_infty a
    have hdθ : puiseuxMapCoeffs D_a θ_inf = 1 := by
      dsimp only [θ_inf]; rw [map_sub, ratFuncToPuiseuxInfty_C, ratFuncToPuiseuxInfty_X, map_sub,
        puiseuxMapCoeffs_algebraMap, puiseuxMapCoeffs_single_one, hDa, sub_zero, map_one]
    have hLi : D_a L_inf = D_a (puiseuxLeadCoeff θ_inf) / puiseuxLeadCoeff θ_inf := by
      rw [hlead, map_neg, D_a.map_one_eq_zero, neg_zero, zero_div, hL_inf]
    rw [← puiseuxPiInfty_puiseuxMapCoeffs, ratFuncToPuiseuxInfty_ratFuncBaseChange,
      puiseuxMapCoeffs_puiseuxBaseChange_mul, puiseuxMapCoeffs_puiseuxFormalLog D_a hθ0 hLi,
      hdθ, ← ratFuncToPuiseuxInfty_ratFuncBaseChange, ← mul_div_assoc, mul_one, ← map_div₀,
      puiseuxPiInfty_ratFuncToPuiseuxInfty]
  rw [map_add, map_sub, map_sum, Finset.sum_congr rfl hfin, hinf, hC, add_zero,
    ← abel_rational_formula_baseChange φ ha]
/-- Canonical unit family in `(RatFunc K)ˣ` indexing `-1` at `none` and `X - C β` at `some β`. -/
def ratFuncLogUnits (K : Type*) [Field K] : Option K → (RatFunc K)ˣ
  | none => Units.mk0 (-1) (neg_ne_zero.mpr one_ne_zero)
  | some β => Units.mk0 (RatFunc.X - RatFunc.C β) (TauCeti.RatFunc.X_sub_C_ne_zero β)
@[simp] theorem coe_ratFuncLogUnits_none (K : Type*) [Field K] :
    ((ratFuncLogUnits K none : (RatFunc K)ˣ) : RatFunc K) = -1 := (rfl)
@[simp] theorem coe_ratFuncLogUnits_some (K : Type*) [Field K] (β : K) :
    ((ratFuncLogUnits K (some β) : (RatFunc K)ˣ) : RatFunc K) = RatFunc.X - RatFunc.C β := (rfl)

/-- Unconditional instantiation of Abel's rational integral formula in the concrete logarithmic
extension `logExtField (RatFunc K) (Option K)` over any algebraically closed characteristic-zero
field `K`, producing an explicit antiderivative of `φ` with zero external callback hypotheses. -/
theorem abel_rational_integral_formula_logExtField {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [DecidableEq K] (φ : RatFunc K) :
    let F := logExtField (RatFunc K) (Option K)
    let D_a : Derivation K F F := logExtDeriv ratFuncDeriv (ratFuncLogUnits K)
    let a : F := algebraMap (RatFunc K) F RatFunc.X
    let L_fin : K → F := fun β ↦ logGen (RatFunc K) (Option K) (some β)
    let L_inf : F := logGen (RatFunc K) (Option K) none
    D_a ((∑ β ∈ φ.denom.roots.toFinset, TauCeti.puiseuxField.residue F
          (ratFuncToPuiseuxAt (algebraMap K F β) (ratFuncBaseChange F φ) *
            puiseuxFormalLog (L_fin β)
              (ratFuncToPuiseuxAt (algebraMap K F β) (RatFunc.C a - RatFunc.X)))) -
        puiseuxPiInfty
          (ratFuncToPuiseuxInfty F (ratFuncBaseChange F φ) *
            puiseuxFormalLog L_inf (ratFuncToPuiseuxInfty F (RatFunc.C a - RatFunc.X)))) =
      algebraMap (RatFunc K) F φ := by
  intro F D_a a L_fin L_inf
  have hDa : D_a a = 1 := by
    dsimp only [D_a, a]; rw [logExtDeriv_algebraMap, ratFuncDeriv_X, map_one]
  have ha : ∀ β ∈ φ.denom.roots.toFinset, a ≠ algebraMap K F β := fun β _ h ↦ by
    have h1 : algebraMap (RatFunc K) F RatFunc.X = algebraMap (RatFunc K) F (RatFunc.C β) := by
      rwa [IsScalarTower.algebraMap_apply K (RatFunc K) F β, RatFunc.algebraMap_eq_C] at h
    have hdeg := congrArg RatFunc.intDegree ((algebraMap (RatFunc K) F).injective h1)
    simp at hdeg
  have hL_fin : ∀ β ∈ φ.denom.roots.toFinset, D_a (L_fin β) = 1 / (a - algebraMap K F β) :=
    fun β _ ↦ by
      dsimp only [D_a, L_fin, a]; rw [logExtDeriv_logGen, coe_ratFuncLogUnits_some, map_sub,
        ratFuncDeriv_X, ratFuncDeriv_C, sub_zero, map_div₀, map_one, map_sub,
        IsScalarTower.algebraMap_apply K (RatFunc K) F β, RatFunc.algebraMap_eq_C]
  have hL_inf : D_a L_inf = 0 := by
    dsimp only [D_a, L_inf]; rw [logExtDeriv_logGen, coe_ratFuncLogUnits_none, map_neg,
      ratFuncDeriv.map_one_eq_zero, neg_zero, zero_div, map_zero]
  have hmain := abel_rational_integral_formula D_a hDa φ ha L_fin hL_fin hL_inf D_a.map_zero
  rw [add_zero] at hmain; rw [hmain]
  have heval_poly : ∀ P : K[X], (P.map (algebraMap K F)).eval a =
      algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) P) := fun P ↦ by
    rw [show algebraMap K F = (algebraMap (RatFunc K) F).comp RatFunc.C by
      ext c; rw [RingHom.comp_apply, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply K (RatFunc K) F],
      ← Polynomial.map_map, eval_map, eval₂_hom,
      show (P.map RatFunc.C).eval (RatFunc.X : RatFunc K) = algebraMap K[X] (RatFunc K) P by
        rw [eval_map, ← RatFunc.algebraMap_eq_C, ← aeval_def, RatFunc.aeval_X_left_eq_algebraMap]]
  have hφ_div : ratFuncBaseChange F φ =
      algebraMap F[X] (RatFunc F) (φ.num.map (algebraMap K F)) /
        algebraMap F[X] (RatFunc F) (φ.denom.map (algebraMap K F)) := by
    conv_lhs => rw [← RatFunc.num_div_denom φ]
    rw [map_div₀, ratFuncBaseChange_algebraMap_polynomial, ratFuncBaseChange_algebraMap_polynomial]
  have hden_ne : (φ.denom.map (algebraMap K F)).eval a ≠ 0 := by
    rw [heval_poly, ← map_zero (algebraMap (RatFunc K) F)]
    exact (algebraMap (RatFunc K) F).injective.ne (RatFunc.algebraMap_ne_zero φ.denom_ne_zero)
  rw [hφ_div, ratFuncEvalAt_div _ hden_ne, heval_poly, heval_poly, ← map_div₀,
    RatFunc.num_div_denom]
end AbelRationalIntegral

/-! ### Section 3: Explicit Logarithmic Expansions & Partial-Fraction Antiderivatives -/

section PartialFractionAntiderivatives
variable {F : Type*} [Field F] [CharZero F]
/-- Positive-integer coefficients of `log(1 - u t)`: the `k`-th coefficient (`k ≥ 1`) equals
`-(u^k / k)`. -/
theorem coeff_puiseuxLogOneAdd_single_one_neg_natCast (u : F) {k : ℕ} (hk : 1 ≤ k) :
    ((puiseuxLogOneAdd (TauCeti.puiseuxField.single F 1 (-u)) : TauCeti.puiseuxField F) :
      HahnSeries ℚ F).coeff (k : ℚ) = -(u ^ k / (k : F)) := by
  by_cases hu : u = 0
  · subst hu
    have h0 : TauCeti.puiseuxField.single F 1 (-0 : F) = 0 := Subtype.ext (by simp)
    rw [h0, puiseuxLogOneAdd_zero, ZeroMemClass.coe_zero, HahnSeries.coeff_zero,
      zero_pow (by omega), zero_div, neg_zero]
  · let W := TauCeti.puiseuxField.single F 1 (-u)
    have hW_ord : (W : HahnSeries ℚ F).orderTop = ((1 : ℚ) : WithTop ℚ) := by
      rw [TauCeti.puiseuxField.coe_single, HahnSeries.orderTop_single (neg_ne_zero.mpr hu)]
    have hW_pos : 0 < (W : HahnSeries ℚ F).orderTop := by
      rw [hW_ord]; exact WithTop.coe_pos.mpr zero_lt_one
    have hq : ((k : ℚ) : WithTop ℚ) < (k + 1) • (W : HahnSeries ℚ F).orderTop := by
      rw [hW_ord, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul, mul_one]; norm_cast; omega
    rw [coeff_puiseuxLogOneAdd_eq_sum_Icc hW_pos (k : ℚ) k hq]
    change ((TauCeti.puiseuxField F).val _).coeff (k : ℚ) = _
    rw [map_sum, HahnSeries.coeff_sum, Finset.sum_eq_single k]
    · simp only [W, Algebra.smul_def, TauCeti.puiseuxField.single_pow, mul_one,
        TauCeti.puiseuxField.algebraMap_mul_single]
      change ((TauCeti.puiseuxField.single F (k : ℚ) _ : TauCeti.puiseuxField F) :
        HahnSeries ℚ F).coeff (k : ℚ) = _
      rw [TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single_same, div_mul_eq_mul_div,
        show (-1 : F) ^ (k - 1) * (-u) ^ k = -(u ^ k) by
          rw [neg_eq_neg_one_mul u, mul_pow, ← mul_assoc, ← pow_add,
            show k - 1 + k = 2 * (k - 1) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
            pow_one, one_mul, neg_one_mul],
        neg_div]
    · intro m _ hmk; simp only [W, Algebra.smul_def, TauCeti.puiseuxField.single_pow, mul_one,
        TauCeti.puiseuxField.algebraMap_mul_single]
      change ((TauCeti.puiseuxField.single F (m : ℚ) _ : TauCeti.puiseuxField F) :
        HahnSeries ℚ F).coeff (k : ℚ) = 0
      rw [TauCeti.puiseuxField.coe_single]
      exact HahnSeries.coeff_single_of_ne (by exact_mod_cast hmk.symm)
    · exact fun hk_not ↦ absurd (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hk_not
/-- Non-positive-integer exponents of `log(1 - u t)` have coefficient `0`. -/
theorem coeff_puiseuxLogOneAdd_single_one_neg_of_ne_natCast (u : F) {q : ℚ}
    (hq : ∀ k : ℕ, 1 ≤ k → q ≠ (k : ℚ)) :
    ((puiseuxLogOneAdd (TauCeti.puiseuxField.single F 1 (-u)) : TauCeti.puiseuxField F) :
      HahnSeries ℚ F).coeff q = 0 := by
  by_cases hq0 : q ≤ 0
  · exact coeff_puiseuxLogOneAdd_eq_zero_of_nonpos _ hq0
  · by_cases hu : u = 0
    · subst hu
      have h0 : TauCeti.puiseuxField.single F 1 (-0 : F) = 0 := Subtype.ext (by simp)
      rw [h0, puiseuxLogOneAdd_zero, ZeroMemClass.coe_zero, HahnSeries.coeff_zero]
    · let W := TauCeti.puiseuxField.single F 1 (-u)
      have hW_ord : (W : HahnSeries ℚ F).orderTop = ((1 : ℚ) : WithTop ℚ) := by
        rw [TauCeti.puiseuxField.coe_single, HahnSeries.orderTop_single (neg_ne_zero.mpr hu)]
      have hW_pos : 0 < (W : HahnSeries ℚ F).orderTop := by
        rw [hW_ord]; exact WithTop.coe_pos.mpr zero_lt_one
      obtain ⟨N, hN⟩ := exists_nat_gt q
      have hlt : (q : WithTop ℚ) < (N + 1) • (W : HahnSeries ℚ F).orderTop := by
        rw [hW_ord, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul, mul_one, Nat.cast_add,
          Nat.cast_one]; linarith
      rw [coeff_puiseuxLogOneAdd_eq_sum_Icc hW_pos q N hlt]
      change ((TauCeti.puiseuxField F).val _).coeff q = 0
      rw [map_sum, HahnSeries.coeff_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [W, Algebra.smul_def, TauCeti.puiseuxField.single_pow, mul_one,
        TauCeti.puiseuxField.algebraMap_mul_single]
      change ((TauCeti.puiseuxField.single F (k : ℚ) _ : TauCeti.puiseuxField F) :
        HahnSeries ℚ F).coeff q = 0
      rw [TauCeti.puiseuxField.coe_single]
      exact HahnSeries.coeff_single_of_ne (hq k (Finset.mem_Icc.mp hk).1)

private theorem coeff_puiseuxFormalLog_of_tail {z : TauCeti.puiseuxField F} {u : F} (L_c : F)
    (htail : puiseuxTail z = TauCeti.puiseuxField.single F 1 (-u)) :
    let Z := puiseuxFormalLog L_c z
    (Z : HahnSeries ℚ F).coeff 0 = L_c ∧
      (∀ k : ℕ, 1 ≤ k → (Z : HahnSeries ℚ F).coeff (k : ℚ) = -(u ^ k / (k : F))) ∧
      (∀ q : ℚ, q ≠ 0 → (∀ k : ℕ, 1 ≤ k → q ≠ (k : ℚ)) → (Z : HahnSeries ℚ F).coeff q = 0) := by
  intro Z; refine ⟨coeff_zero_puiseuxFormalLog _ _, fun k hk ↦ ?_, fun q hq0 hq ↦ ?_⟩
  · dsimp only [Z]; rw [puiseuxFormalLog_def, htail, algebraMap_puiseux_eq_single,
      IntermediateField.coe_add, TauCeti.puiseuxField.coe_single, HahnSeries.coeff_add,
      HahnSeries.coeff_single_of_ne (by exact_mod_cast (by omega : k ≠ 0)), zero_add,
      coeff_puiseuxLogOneAdd_single_one_neg_natCast u hk]
  · dsimp only [Z]; rw [puiseuxFormalLog_def, htail, algebraMap_puiseux_eq_single,
      IntermediateField.coe_add, TauCeti.puiseuxField.coe_single, HahnSeries.coeff_add,
      HahnSeries.coeff_single_of_ne hq0, zero_add,
      coeff_puiseuxLogOneAdd_single_one_neg_of_ne_natCast u hq]
/-- Explicit coefficient expansion of `log_β(a - x) = log(a - β) - ∑_{k ≥ 1} (x - β)^k / (k(a-β)^k)`
in `TauCeti.puiseuxField F`. -/
theorem coeff_puiseuxFormalLog_sub_at {a β_F L_β : F} (ha : a ≠ β_F) :
    let Z := puiseuxFormalLog L_β (ratFuncToPuiseuxAt β_F (RatFunc.C a - RatFunc.X))
    (Z : HahnSeries ℚ F).coeff 0 = L_β ∧
      (∀ k : ℕ, 1 ≤ k → (Z : HahnSeries ℚ F).coeff (k : ℚ) = -(1 / ((k : F) * (a - β_F) ^ k))) ∧
      (∀ q : ℚ, q ≠ 0 → (∀ k : ℕ, 1 ≤ k → q ≠ (k : ℚ)) → (Z : HahnSeries ℚ F).coeff q = 0) := by
  obtain ⟨h0, hk, hq⟩ := coeff_puiseuxFormalLog_of_tail L_β (puiseux_factorization_sub_at ha).2.2.2
  refine ⟨h0, fun k hk1 ↦ (hk k hk1).trans ?_, hq⟩
  rw [inv_pow, div_eq_mul_inv, ← mul_inv, mul_comm ((a - β_F) ^ k), ← one_div]
/-- Explicit coefficient expansion of `log_∞(a - x) = log(-1) - ∑_{k ≥ 1} a^k / (k x^k)` in
`TauCeti.puiseuxField F`. -/
theorem coeff_puiseuxFormalLog_sub_infty (a L_inf : F) :
    let Z := puiseuxFormalLog L_inf (ratFuncToPuiseuxInfty F (RatFunc.C a - RatFunc.X))
    (Z : HahnSeries ℚ F).coeff 0 = L_inf ∧
      (∀ k : ℕ, 1 ≤ k → (Z : HahnSeries ℚ F).coeff (k : ℚ) = -(a ^ k / (k : F))) ∧
      (∀ q : ℚ, q ≠ 0 → (∀ k : ℕ, 1 ≤ k → q ≠ (k : ℚ)) → (Z : HahnSeries ℚ F).coeff q = 0) :=
  coeff_puiseuxFormalLog_of_tail L_inf (puiseux_factorization_sub_infty a).2.2.2
private theorem orderTop_puiseuxFormalLog_nonneg (L_c : F) (z : TauCeti.puiseuxField F) :
    0 ≤ ((puiseuxFormalLog L_c z : TauCeti.puiseuxField F) : HahnSeries ℚ F).orderTop := by
  by_cases hz : ((puiseuxFormalLog L_c z : TauCeti.puiseuxField F) : HahnSeries ℚ F) = 0
  · rw [hz]; simp
  · obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hz)
    rw [← hq, WithTop.coe_nonneg]; by_contra! hlt
    exact HahnSeries.coeff_orderTop_ne hq.symm (coeff_puiseuxFormalLog_eq_zero_of_neg L_c z hlt)
private theorem orderTop_inv_one_sub_single_one_nonneg {L : Type*} [Field L] (c : L) :
    0 ≤ (((1 - TauCeti.puiseuxField.single L 1 c)⁻¹ : TauCeti.puiseuxField L) :
      HahnSeries ℚ L).orderTop := by
  let s := TauCeti.puiseuxField.single L 1 c; let w : TauCeti.puiseuxField L := 1 - s
  have hw_eq : w = 1 + TauCeti.puiseuxField.single L 1 (-c) := by
    dsimp only [w, s]; rw [sub_eq_add_neg]; congr 1; apply Subtype.ext; simp
  have hs_pos := orderTop_single_one_pos (-c)
  have hw0 : w ≠ 0 := hw_eq ▸ one_add_ne_zero_of_orderTop_pos hs_pos
  have hw_c0 : (w : HahnSeries ℚ L).coeff 0 = 1 := by
    rw [hw_eq, IntermediateField.coe_add, IntermediateField.coe_one, HahnSeries.coeff_add,
      HahnSeries.coeff_eq_zero_of_lt_orderTop hs_pos]; simp [HahnSeries.coeff_one]
  have hw_neg : ∀ q : ℚ, q < 0 → (w : HahnSeries ℚ L).coeff q = 0 := fun q hq ↦ by
    rw [hw_eq, IntermediateField.coe_add, IntermediateField.coe_one, HahnSeries.coeff_add,
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_trans (WithTop.coe_lt_coe.mpr hq) hs_pos)]
    simp [HahnSeries.coeff_one, ne_of_lt hq]
  have hw_val0 : (w : HahnSeries ℚ L) ≠ 0 := Subtype.coe_ne_coe.mpr hw0
  have hwinv_val0 : ((w⁻¹ : TauCeti.puiseuxField L) : HahnSeries ℚ L) ≠ 0 :=
    Subtype.coe_ne_coe.mpr (inv_ne_zero hw0)
  have hw_top := orderTop_eq_coe_order hw_val0
  have hw_ord : (w : HahnSeries ℚ L).order = 0 := le_antisymm
    (WithTop.coe_le_coe.mp (hw_top ▸ HahnSeries.orderTop_le_of_coeff_ne_zero
      (hw_c0.symm ▸ one_ne_zero)))
    (by by_contra! hlt; exact HahnSeries.coeff_orderTop_ne hw_top (hw_neg _ hlt))
  have hmul : (w : HahnSeries ℚ L) * (w⁻¹ : TauCeti.puiseuxField L) = 1 := by
    rw [← IntermediateField.coe_mul, mul_inv_cancel₀ hw0, IntermediateField.coe_one]
  have hord_sum : (w : HahnSeries ℚ L).order +
      ((w⁻¹ : TauCeti.puiseuxField L) : HahnSeries ℚ L).order = 0 := by
    rw [← HahnSeries.order_mul hw_val0 hwinv_val0, hmul, HahnSeries.order_one]
  rw [orderTop_eq_coe_order hwinv_val0, WithTop.coe_nonneg]; linarith

/-- Explicit evaluation of the finite-pole Puiseux residue `res_{x = β_j}(φ(x) log_{β_j}(a - x))`
for a rational function `φ` in partial fraction form: it equals
`A_j^{(1)} log(a - β_j) - ∑_{k = 2}^{ν_j} A_j^{(k)} / ((k - 1)(a - β_j)^{k - 1})`, whose derivative
with respect to `a` is `∑_{k = 1}^{ν_j} A_j^{(k)} / (a - β_j)^k`. -/
theorem residue_puiseuxFormalLog_partial_fractions {K : Type*} [Field K] [Algebra K F]
    {ι : Type*} {B : Finset ι} {β : ι → K}
    (hβ : Set.Pairwise (B : Set ι) (fun i j ↦ β i ≠ β j)) {ν : ι → ℕ}
    (hν : ∀ i ∈ B, 1 ≤ ν i) (A : ι → ℕ → K) (G : K[X]) {φ : RatFunc K}
    (hφ : φ = (∑ i ∈ B, ∑ k ∈ Finset.Icc 1 (ν i),
      RatFunc.C (A i k) / (RatFunc.X - RatFunc.C (β i)) ^ k) + algebraMap K[X] (RatFunc K) G)
    {j : ι} (hj : j ∈ B) {a L_j : F} (ha : a ≠ algebraMap K F (β j)) :
    let β_F := algebraMap K F (β j)
    let R_j := algebraMap K F (A j 1) * L_j - ∑ k ∈ Finset.Icc 2 (ν j),
      algebraMap K F (A j k) / (((k - 1 : ℕ) : F) * (a - β_F) ^ (k - 1))
    TauCeti.puiseuxField.residue F
      (ratFuncToPuiseuxAt β_F (ratFuncBaseChange F φ) *
        puiseuxFormalLog L_j (ratFuncToPuiseuxAt β_F (RatFunc.C a - RatFunc.X))) = R_j ∧
      ∀ D_a : Derivation K F F, D_a a = 1 → D_a L_j = 1 / (a - β_F) →
        D_a R_j = ∑ k ∈ Finset.Icc 1 (ν j), algebraMap K F (A j k) / (a - β_F) ^ k := by
  classical
  intro β_F R_j
  set Z := puiseuxFormalLog L_j (ratFuncToPuiseuxAt β_F (RatFunc.C a - RatFunc.X))
  obtain ⟨hZ0, hZk, _⟩ := coeff_puiseuxFormalLog_sub_at (L_β := L_j) ha
  have hZ_nonneg : 0 ≤ (Z : HahnSeries ℚ F).orderTop := orderTop_puiseuxFormalLog_nonneg _ _
  have hhol_zero : ∀ g : RatFunc K, g ∈ (ratFuncPlaceAt (β j)).integers →
      TauCeti.puiseuxField.residue F (ratFuncToPuiseuxAt β_F (ratFuncBaseChange F g) * Z) = 0 :=
    fun g hg ↦ by
      rw [TauCeti.puiseuxField.residue_apply, ratFuncToPuiseuxAt_ratFuncBaseChange,
        IntermediateField.coe_mul]
      have hg_ord : 0 ≤ ((puiseuxBaseChange F (ratFuncToPuiseuxAt (β j) g) :
          TauCeti.puiseuxField F) : HahnSeries ℚ F).orderTop := by
        rw [orderTop_puiseuxBaseChange]
        exact orderTop_ratFuncToPuiseuxAt_nonneg_of_mem_integers hg
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le
        (show ((-1 : ℚ) : WithTop ℚ) < 0 from WithTop.coe_lt_coe.mpr (by norm_num))
        ((add_nonneg hg_ord hZ_nonneg).trans HahnSeries.orderTop_add_le_mul))
  have hG0 : TauCeti.puiseuxField.residue F
      (ratFuncToPuiseuxAt β_F (ratFuncBaseChange F (algebraMap K[X] (RatFunc K) G)) * Z) = 0 :=
    hhol_zero _ (by rw [mem_integers_adicOfIrreducible_X_sub_C_iff]; simp)
  have h_other : ∀ i ∈ B, i ≠ j → TauCeti.puiseuxField.residue F
      (ratFuncToPuiseuxAt β_F (ratFuncBaseChange F (∑ k ∈ Finset.Icc 1 (ν i),
        RatFunc.C (A i k) / (RatFunc.X - RatFunc.C (β i)) ^ k)) * Z) = 0 := fun i hi hij ↦ by
    rw [map_sum, map_sum, Finset.sum_mul, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ hhol_zero _
      (mem_integers_adicOfIrreducible_X_sub_C_iff.mpr ?_)
    rw [show RatFunc.C (A i k) / (RatFunc.X - RatFunc.C (β i)) ^ k =
      algebraMap K[X] (RatFunc K) (C (A i k)) /
        algebraMap K[X] (RatFunc K) ((X - C (β i)) ^ k) by simp]
    intro h0; exact pow_ne_zero k (sub_ne_zero.mpr (hβ hj hi hij.symm))
      (by simpa using eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd _ _) h0)
  have h_term : ∀ k : ℕ, 1 ≤ k → TauCeti.puiseuxField.residue F
      (ratFuncToPuiseuxAt β_F (ratFuncBaseChange F
        (RatFunc.C (A j k) / (RatFunc.X - RatFunc.C (β j)) ^ k)) * Z) =
      if k = 1 then algebraMap K F (A j 1) * L_j
      else -(algebraMap K F (A j k) / (((k - 1 : ℕ) : F) * (a - β_F) ^ (k - 1))) := fun k hk ↦ by
    have hmap : ratFuncToPuiseuxAt β_F (ratFuncBaseChange F
        (RatFunc.C (A j k) / (RatFunc.X - RatFunc.C (β j)) ^ k)) =
        TauCeti.puiseuxField.single F (-(k : ℚ)) (algebraMap K F (A j k)) := by
      rw [map_div₀, map_pow, map_sub, ratFuncBaseChange_C, ratFuncBaseChange_X,
        ratFuncBaseChange_C, map_div₀, map_pow, ratFuncToPuiseuxAt_C, ratFuncToPuiseuxAt_X_sub_C,
        TauCeti.puiseuxField.single_pow, mul_one, div_eq_mul_inv, TauCeti.puiseuxField.inv_single,
        one_pow, inv_one, TauCeti.puiseuxField.algebraMap_mul_single, mul_one]
    rw [hmap, TauCeti.puiseuxField.residue_apply, IntermediateField.coe_mul,
      TauCeti.puiseuxField.coe_single, mul_comm, HahnSeries.coeff_mul_single, sub_neg_eq_add,
      show (-1 : ℚ) + (k : ℚ) = ((k - 1 : ℕ) : ℚ) by push_cast [hk]; ring]
    rcases eq_or_ne k 1 with rfl | hk1
    · simp only [↓reduceIte, Nat.sub_self, Nat.cast_zero]; rw [hZ0, mul_comm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1), hZk (k - 1) (by omega)]; ring
  have hsplit : Finset.Icc 1 (ν j) = insert 1 (Finset.Icc 2 (ν j)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hν j hj; omega
  have h1_notMem : (1 : ℕ) ∉ Finset.Icc 2 (ν j) := by simp
  have hres_eq : TauCeti.puiseuxField.residue F
      (ratFuncToPuiseuxAt β_F (ratFuncBaseChange F φ) * Z) = R_j := by
    have htail_sum : ∑ k ∈ Finset.Icc 2 (ν j), TauCeti.puiseuxField.residue F
        (ratFuncToPuiseuxAt β_F (ratFuncBaseChange F
          (RatFunc.C (A j k) / (RatFunc.X - RatFunc.C (β j)) ^ k)) * Z) =
        -∑ k ∈ Finset.Icc 2 (ν j),
          algebraMap K F (A j k) / (((k - 1 : ℕ) : F) * (a - β_F) ^ (k - 1)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [h_term k (by omega), ite_eq_right_iff.mpr (by omega)]
    have hhead := h_term 1 le_rfl; simp only [↓reduceIte] at hhead
    rw [hφ, map_add, map_add, add_mul, map_add, hG0, add_zero, map_sum, map_sum, Finset.sum_mul,
      map_sum, Finset.sum_eq_single j (fun i hi hij ↦ h_other i hi hij) (fun h ↦ absurd hj h),
      map_sum, map_sum, Finset.sum_mul, map_sum, hsplit, Finset.sum_insert h1_notMem, hhead,
      htail_sum, ← sub_eq_add_neg]
  refine ⟨hres_eq, fun D_a hDa hLj ↦ ?_⟩
  have hc0 : a - β_F ≠ 0 := sub_ne_zero.mpr ha
  have hd_pow : ∀ m : ℕ, 1 ≤ m → D_a ((a - β_F) ^ m) = (m : F) * (a - β_F) ^ (m - 1) :=
    fun m _ ↦ by
      rw [D_a.leibniz_pow, map_sub, hDa, D_a.map_algebraMap, sub_zero, smul_eq_mul, mul_one,
        ← Nat.cast_smul_eq_nsmul F, smul_eq_mul]
  dsimp only [R_j]; rw [map_sub, D_a.leibniz, smul_eq_mul, smul_eq_mul, D_a.map_algebraMap,
    mul_zero, add_zero, hLj, mul_one_div, map_sum D_a, hsplit, Finset.sum_insert h1_notMem, pow_one,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  set m := k - 1
  have hm_ne : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ne : (a - β_F) ^ m ≠ 0 := pow_ne_zero m hc0
  have hd_den : D_a ((m : F) * (a - β_F) ^ m) = (m : F) * ((m : F) * (a - β_F) ^ (m - 1)) := by
    rw [D_a.leibniz, smul_eq_mul, smul_eq_mul, hd_pow m (by omega),
      show D_a (m : F) = 0 by rw [← nsmul_one m, map_nsmul, D_a.map_one_eq_zero, nsmul_zero],
      mul_zero, add_zero]
  rw [D_a.leibniz_div, D_a.map_algebraMap, hd_den]; simp only [smul_eq_mul]
  have hkm : (a - β_F) ^ k = (a - β_F) ^ m * (a - β_F) := by
    rw [← pow_succ, show m + 1 = k by omega]
  have hmp : (a - β_F) ^ m = (a - β_F) ^ (m - 1) * (a - β_F) := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  rw [hkm]; field_simp [hm_ne, hc0, hpow_ne]; rw [hmp]; ring

/-- Explicit evaluation of `Π(φ(x) log_∞(a - x))` for a rational function `φ` in partial fraction
form: it equals `-∑_{m = 0}^{\deg G} G_m a^{m + 1} / (m + 1) + (∑_{i ∈ B} A_i^{(1)}) log(-1)`,
whose derivative with respect to `a` is `-G(a)`. -/
theorem puiseuxPiInfty_puiseuxFormalLog_partial_fractions {K : Type*} [Field K] [Algebra K F]
    {ι : Type*} {B : Finset ι} (β : ι → K) {ν : ι → ℕ} (hν : ∀ i ∈ B, 1 ≤ ν i)
    (A : ι → ℕ → K) (G : K[X]) {φ : RatFunc K}
    (hφ : φ = (∑ i ∈ B, ∑ k ∈ Finset.Icc 1 (ν i),
      RatFunc.C (A i k) / (RatFunc.X - RatFunc.C (β i)) ^ k) + algebraMap K[X] (RatFunc K) G)
    (a L_inf : F) :
    let P_inf := -(∑ m ∈ Finset.range (G.natDegree + 1),
        algebraMap K F (G.coeff m) * a ^ (m + 1) / ((m + 1 : ℕ) : F)) +
      (∑ i ∈ B, algebraMap K F (A i 1)) * L_inf
    puiseuxPiInfty (ratFuncToPuiseuxInfty F (ratFuncBaseChange F φ) *
      puiseuxFormalLog L_inf (ratFuncToPuiseuxInfty F (RatFunc.C a - RatFunc.X))) = P_inf ∧
      ∀ D_a : Derivation K F F, D_a a = 1 → D_a L_inf = 0 →
        D_a P_inf = -(G.map (algebraMap K F)).eval a := by
  classical
  intro P_inf
  set Z := puiseuxFormalLog L_inf (ratFuncToPuiseuxInfty F (RatFunc.C a - RatFunc.X))
  obtain ⟨hZ0, hZk, _⟩ := coeff_puiseuxFormalLog_sub_infty a L_inf
  have hZ_nonneg : 0 ≤ (Z : HahnSeries ℚ F).orderTop := orderTop_puiseuxFormalLog_nonneg _ _
  have hord_ge_two_zero : ∀ u : TauCeti.puiseuxField F,
      (2 : WithTop ℚ) ≤ (u : HahnSeries ℚ F).orderTop → puiseuxPiInfty (u * Z) = 0 :=
    fun u hu ↦ by
      rw [puiseuxPiInfty_def, IntermediateField.coe_mul]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop
        (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num : (1 : ℚ) < 2))
          ((le_add_of_le_of_nonneg hu hZ_nonneg).trans HahnSeries.orderTop_add_le_mul))
  have hinv_X_sub_C : ∀ b : K, ∃ rem : TauCeti.puiseuxField K,
      ratFuncToPuiseuxInfty K ((RatFunc.X - RatFunc.C b)⁻¹) =
        TauCeti.puiseuxField.single K 1 1 + rem ∧
        (2 : WithTop ℚ) ≤ (rem : HahnSeries ℚ K).orderTop ∧
        (1 : WithTop ℚ) ≤ ((ratFuncToPuiseuxInfty K ((RatFunc.X - RatFunc.C b)⁻¹) :
          TauCeti.puiseuxField K) : HahnSeries ℚ K).orderTop := fun b ↦ by
    let s := TauCeti.puiseuxField.single K 1 b; let w := 1 - s
    have hw_ord := orderTop_inv_one_sub_single_one_nonneg b
    have hw0 : w ≠ 0 := (show w = 1 + TauCeti.puiseuxField.single K 1 (-b) by
      dsimp only [w, s]; rw [sub_eq_add_neg]; congr 1; apply Subtype.ext; simp) ▸
      one_add_ne_zero_of_orderTop_pos (orderTop_single_one_pos (-b))
    have hts : TauCeti.puiseuxField.single K (-1) 1 * s = TauCeti.puiseuxField.single K 0 b :=
      Subtype.ext <| by rw [IntermediateField.coe_mul, TauCeti.puiseuxField.coe_single,
        TauCeti.puiseuxField.coe_single, HahnSeries.single_mul_single]; norm_num
    have hfac : ratFuncToPuiseuxInfty K (RatFunc.X - RatFunc.C b) =
        TauCeti.puiseuxField.single K (-1) 1 * w := by
      rw [map_sub, ratFuncToPuiseuxInfty_X, ratFuncToPuiseuxInfty_C, algebraMap_puiseux_eq_single]
      dsimp only [w]; rw [mul_sub, mul_one, hts]
    have hinv_eq : ratFuncToPuiseuxInfty K ((RatFunc.X - RatFunc.C b)⁻¹) =
        TauCeti.puiseuxField.single K 1 1 * w⁻¹ := by
      rw [map_inv₀, hfac, mul_inv_rev, TauCeti.puiseuxField.inv_single, neg_neg, inv_one, mul_comm]
    have hwinv_split : w⁻¹ = 1 + s * w⁻¹ := by
      calc w⁻¹ = w⁻¹ - (w * w⁻¹ - 1) := by rw [mul_inv_cancel₀ hw0, sub_self, sub_zero]
        _ = 1 + s * w⁻¹ := by dsimp only [w]; ring
    let rem : TauCeti.puiseuxField K := TauCeti.puiseuxField.single K 2 b * w⁻¹
    have hrem_eq : TauCeti.puiseuxField.single K 1 1 * (s * w⁻¹) = rem := by
      dsimp only [rem, s]; rw [← mul_assoc]; congr 1; apply Subtype.ext
      rw [IntermediateField.coe_mul, TauCeti.puiseuxField.coe_single,
        TauCeti.puiseuxField.coe_single, TauCeti.puiseuxField.coe_single,
        HahnSeries.single_mul_single]; norm_num
    have hs2_ord : (2 : WithTop ℚ) ≤ ((TauCeti.puiseuxField.single K 2 b :
        TauCeti.puiseuxField K) : HahnSeries ℚ K).orderTop := by
      rw [TauCeti.puiseuxField.coe_single]; by_cases hb : b = 0
      · simp [hb]
      · rw [HahnSeries.orderTop_single hb]; exact le_rfl
    have hrem_ord : (2 : WithTop ℚ) ≤ (rem : HahnSeries ℚ K).orderTop := by
      dsimp only [rem]; rw [IntermediateField.coe_mul]
      exact (le_add_of_le_of_nonneg hs2_ord hw_ord).trans HahnSeries.orderTop_add_le_mul
    have ht1_ord : (1 : WithTop ℚ) ≤ ((TauCeti.puiseuxField.single K 1 1 :
        TauCeti.puiseuxField K) : HahnSeries ℚ K).orderTop := by
      rw [TauCeti.puiseuxField.coe_single, HahnSeries.orderTop_single one_ne_zero]; exact le_rfl
    have htot_ord : (1 : WithTop ℚ) ≤ ((TauCeti.puiseuxField.single K 1 1 * w⁻¹ :
        TauCeti.puiseuxField K) : HahnSeries ℚ K).orderTop := by
      rw [IntermediateField.coe_mul]; exact (le_add_of_le_of_nonneg ht1_ord hw_ord).trans
        HahnSeries.orderTop_add_le_mul
    refine ⟨rem, ?_, hrem_ord, hinv_eq ▸ htot_ord⟩
    rw [hinv_eq]; conv_lhs => rw [hwinv_split]
    rw [mul_add, mul_one, hrem_eq]
  have h_pole_term : ∀ (i : ι) (k : ℕ), 1 ≤ k → puiseuxPiInfty (ratFuncToPuiseuxInfty F
      (ratFuncBaseChange F (RatFunc.C (A i k) / (RatFunc.X - RatFunc.C (β i)) ^ k)) * Z) =
      if k = 1 then algebraMap K F (A i 1) * L_inf else 0 := fun i k hk ↦ by
    obtain ⟨rem, h1_eq, hrem_ord, htot_ord⟩ := hinv_X_sub_C (β i)
    rw [ratFuncToPuiseuxInfty_ratFuncBaseChange, div_eq_mul_inv, ← inv_pow, map_mul,
      ratFuncToPuiseuxInfty_C, map_pow, map_mul, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K F (TauCeti.puiseuxField F), mul_assoc,
      puiseuxPiInfty_algebraMap_mul]
    rcases eq_or_ne k 1 with rfl | hk1
    · simp only [↓reduceIte, pow_one]; rw [h1_eq, map_add, puiseuxBaseChange_single, map_one,
        add_mul, puiseuxPiInfty_add, hord_ge_two_zero (puiseuxBaseChange F rem)
          (by rwa [orderTop_puiseuxBaseChange]), add_zero, puiseuxPiInfty_def,
        IntermediateField.coe_mul, TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single_mul,
        sub_self, one_mul, hZ0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]; convert mul_zero (algebraMap K F (A i k))
      refine hord_ge_two_zero _ ?_; rw [orderTop_puiseuxBaseChange, IntermediateField.coe_pow]
      have hk2 : (2 : WithTop ℚ) ≤ k • (1 : WithTop ℚ) := by
        rw [show (1 : WithTop ℚ) = ((1 : ℚ) : WithTop ℚ) from rfl,
          show (2 : WithTop ℚ) = ((2 : ℚ) : WithTop ℚ) from rfl, ← WithTop.coe_nsmul,
          WithTop.coe_le_coe, nsmul_eq_mul, mul_one]; exact_mod_cast (by omega : 2 ≤ k)
      exact (hk2.trans (nsmul_le_nsmul_right htot_ord k)).trans
        HahnSeries.orderTop_nsmul_le_orderTop_pow
  have h_poles : puiseuxPiInfty (ratFuncToPuiseuxInfty F (ratFuncBaseChange F (∑ i ∈ B,
      ∑ k ∈ Finset.Icc 1 (ν i), RatFunc.C (A i k) / (RatFunc.X - RatFunc.C (β i)) ^ k)) * Z) =
      (∑ i ∈ B, algebraMap K F (A i 1)) * L_inf := by
    rw [map_sum, map_sum, Finset.sum_mul, puiseuxPiInfty_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsplit : Finset.Icc 1 (ν i) = insert 1 (Finset.Icc 2 (ν i)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hν i hi; omega
    have hhead := h_pole_term i 1 le_rfl; simp only [↓reduceIte] at hhead
    rw [map_sum, map_sum, Finset.sum_mul, puiseuxPiInfty_sum, hsplit,
      Finset.sum_insert (by simp), hhead]
    suffices h0 : ∑ k ∈ Finset.Icc 2 (ν i), puiseuxPiInfty (ratFuncToPuiseuxInfty F
        (ratFuncBaseChange F (RatFunc.C (A i k) / (RatFunc.X - RatFunc.C (β i)) ^ k)) * Z) = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_; have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [h_pole_term i k (by omega), ite_eq_right_iff.mpr (by omega)]
  have h_poly : puiseuxPiInfty (ratFuncToPuiseuxInfty F
      (ratFuncBaseChange F (algebraMap K[X] (RatFunc K) G)) * Z) = -(∑ m ∈ Finset.range
        (G.natDegree + 1), algebraMap K F (G.coeff m) * a ^ (m + 1) / ((m + 1 : ℕ) : F)) := by
    conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
    rw [map_sum, map_sum, map_sum, Finset.sum_mul, puiseuxPiInfty_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
      ratFuncBaseChange_C, ratFuncBaseChange_X, map_mul, map_pow, ratFuncToPuiseuxInfty_C,
      ratFuncToPuiseuxInfty_X, TauCeti.puiseuxField.single_pow, one_pow,
      TauCeti.puiseuxField.algebraMap_mul_single, mul_one, puiseuxPiInfty_def,
      IntermediateField.coe_mul, TauCeti.puiseuxField.coe_single, mul_comm,
      HahnSeries.coeff_mul_single,
      show (1 : ℚ) - (m : ℚ) * (-1) = ((m + 1 : ℕ) : ℚ) by push_cast; ring,
      hZk (m + 1) (by omega)]; ring
  refine ⟨by rw [hφ, map_add, map_add, add_mul, puiseuxPiInfty_add, h_poles, h_poly]; ring,
    fun D_a hDa hLi ↦ ?_⟩
  dsimp only [P_inf]; rw [map_add, map_neg, map_sum D_a, D_a.leibniz, smul_eq_mul, smul_eq_mul,
    hLi, mul_zero, zero_add, map_sum D_a,
    Finset.sum_eq_zero (fun i _ ↦ D_a.map_algebraMap (A i 1)), mul_zero, add_zero]; congr 1
  conv_rhs => rw [G.as_sum_range_C_mul_X_pow]
  rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.coe_evalRingHom]
  have hm_ne : ((m + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hd_num : D_a (algebraMap K F (G.coeff m) * a ^ (m + 1)) =
      algebraMap K F (G.coeff m) * (((m + 1 : ℕ) : F) * a ^ m) := by
    rw [D_a.leibniz, smul_eq_mul, smul_eq_mul, D_a.map_algebraMap, mul_zero, add_zero,
      D_a.leibniz_pow, Nat.add_sub_cancel, hDa, smul_eq_mul, mul_one, ← Nat.cast_smul_eq_nsmul F,
      smul_eq_mul]
  have hd_nat : D_a ((m + 1 : ℕ) : F) = 0 := by
    rw [← nsmul_one (m + 1), map_nsmul, D_a.map_one_eq_zero, nsmul_zero]
  rw [D_a.leibniz_div, hd_num, hd_nat]; simp only [smul_eq_mul, mul_zero, sub_zero,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_C,
    eval_pow, eval_X]; field_simp [hm_ne]
end PartialFractionAntiderivatives
end Papers.arxiv_2410_03745
