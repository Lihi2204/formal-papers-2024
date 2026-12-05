module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakanishi,
"Addendum to 'Structure of seeds in generalized cluster algebras'",
arXiv:2406.07582 (v1), https://arxiv.org/abs/2406.07582v1.
Original paper copyright (c) 2024 Tomoki Nakanishi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2406_07582.GyodaMarkovApplication

/-!
# Chekhov--Shapiro Correspondence and Obstructions When $z_{i, s} \notin \mathbb{P}$

Formalizes lines 84–86 of Tomoki Nakanishi, *Addendum to "Structure of seeds in generalized
cluster algebras"* (`arXiv:2406.07582v1`):

> *"If there is some $z_{i,s}\notin \mathbb{P}$, it is no longer a generalized cluster algebra in
> the sense of `[Chekhov11]`; accordingly, the correspondence given in Section 2A after
> Proposition 2.5 does not hold."*

1. **Chekhov--Shapiro semifield-normalized exchange polynomials**:
   Defines the nonempty semifield sum `chekhovShapiroAuxSum` ($\bigoplus_{s=0}^r p_s$),
   normalized semifield coefficients `chekhovShapiroNormCoeff` ($p_s / \bigoplus_{t=0}^r p_t \in
   \mathbb{P}$), group-ring images `chekhovShapiroGroupRingCoeff`, and exchange polynomials
   `chekhovShapiroExchangePoly`.
2. **Positive Section 2A correspondence when $z_{k, s} \in \mathbb{P}$**:
   Proves `groupRingCoeff_eq_chekhovShapiroGroupRingCoeff` and
   `evalConeHom_exchangePoly_eq_chekhovShapiroExchangePoly`, recovering the `[Nak15]` Section 2A
   correspondence and $y_k \mapsto y_k^{-1}$ reversal invariance when every $z_{k, s} =
   \mathrm{single}\ q_s\ 1$ lies in the image of $\mathbb{P}$.
3. **Obstruction theorems when $z_{k, s} \notin \mathbb{P}$**:
   Proves `mem_image_semifield_groupRing_mul_single_iff` and
   `not_exists_chekhovShapiro_groupRing_match` (no Chekhov--Shapiro tuple $p : \mathrm{Fin}(r + 1)
   \to \mathbb{P}$ can match normalized coefficients in $\mathbb{Z}\mathbb{P}$ whenever some
   $z_{k, s} \notin \mathbb{P}$), together with explicit field-level (`ℚ` / `PUnit`,
   `exists_chekhovShapiro_punit_eq_mutate_gyodaSeed_iff`) and tropical (`TropicalInt`,
   `not_exists_chekhovShapiro_tropicalWitnessCoeffs`) obstructions.

## Main declarations

- `Papers.arxiv_2406_07582.chekhovShapiroAuxSum`,
  `Papers.arxiv_2406_07582.chekhovShapiroNormCoeff`,
  `Papers.arxiv_2406_07582.chekhovShapiroGroupRingCoeff`,
  `Papers.arxiv_2406_07582.chekhovShapiroExchangePoly`,
  `Papers.arxiv_2406_07582.evalConeHom`
- `Papers.arxiv_2406_07582.groupRingCoeff_eq_chekhovShapiroGroupRingCoeff`,
  `Papers.arxiv_2406_07582.evalConeHom_exchangePoly_eq_chekhovShapiroExchangePoly`,
  `Papers.arxiv_2406_07582.chekhovShapiroExchangePoly_inv_generalizedMatrixMutation`
- `Papers.arxiv_2406_07582.mem_image_semifield_groupRing_mul_single_iff`,
  `Papers.arxiv_2406_07582.not_exists_chekhovShapiro_groupRing_match`,
  `Papers.arxiv_2406_07582.exists_chekhovShapiro_punit_eq_mutate_gyodaSeed_iff`,
  `Papers.arxiv_2406_07582.tropicalWitnessCoeffs`,
  `Papers.arxiv_2406_07582.not_exists_chekhovShapiro_tropicalWitnessCoeffs`

## Source correspondence

- `24n2.tex`, lines 84–86 (Section 2A correspondence after `[Nak15, Prop. 2.5]` and `[CS14]`):
  `chekhovShapiroExchangePoly`, `evalConeHom_exchangePoly_eq_chekhovShapiroExchangePoly`,
  `chekhovShapiroExchangePoly_inv_generalizedMatrixMutation`,
  `mem_image_semifield_groupRing_mul_single_iff`, `not_exists_chekhovShapiro_groupRing_match`,
  `exists_chekhovShapiro_punit_eq_mutate_gyodaSeed_iff`,
  `not_exists_chekhovShapiro_tropicalWitnessCoeffs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07582

open TauCeti

/-! ### 1. Chekhov--Shapiro Semifield-Normalized Exchange Polynomials -/

section ChekhovShapiroAuxSum
variable {ℙ : Type*} [AddCommSemigroup ℙ]

/-- Nonempty finite auxiliary sum $\bigoplus_{s=0}^r p_s$ in an additive commutative semigroup. -/
def chekhovShapiroAuxSum : {r : ℕ} → (Fin (r + 1) → ℙ) → ℙ
  | 0, p => p 0
  | _ + 1, p => chekhovShapiroAuxSum (Fin.init p) + p (Fin.last _)
/-- Base case `chekhovShapiroAuxSum p = p 0` on `Fin 1`. -/
@[simp, grind =] theorem chekhovShapiroAuxSum_zero (p : Fin 1 → ℙ) :
    chekhovShapiroAuxSum p = p 0 := rfl
/-- Recursive step for `chekhovShapiroAuxSum` on `Fin (r + 2)`. -/
theorem chekhovShapiroAuxSum_succ {r : ℕ} (p : Fin (r + 2) → ℙ) :
    chekhovShapiroAuxSum p = chekhovShapiroAuxSum (Fin.init p) + p (Fin.last (r + 1)) := rfl
/-- Explicit two-term auxiliary sum `p 0 + p 1` on `Fin 2`. -/
theorem chekhovShapiroAuxSum_fin_two (p : Fin 2 → ℙ) : chekhovShapiroAuxSum p = p 0 + p 1 := rfl
/-- Explicit three-term auxiliary sum `p 0 + p 1 + p 2` on `Fin 3`. -/
theorem chekhovShapiroAuxSum_fin_three (p : Fin 3 → ℙ) :
    chekhovShapiroAuxSum p = p 0 + p 1 + p 2 := rfl

private lemma coe_chekhovShapiroAuxSum {r : ℕ} (p : Fin (r + 1) → ℙ) :
    WithZero.coe (chekhovShapiroAuxSum p) = ∑ s : Fin (r + 1), WithZero.coe (p s) := by
  induction r with
  | zero => simp
  | succ r ih =>
    symm; rw [Fin.sum_univ_castSucc, chekhovShapiroAuxSum_succ, WithZero.coe_add, ← ih]; rfl
/-- Permutation invariance of `chekhovShapiroAuxSum` under any bijection on `Fin (r + 1)`. -/
theorem chekhovShapiroAuxSum_comp_equiv {r : ℕ} (σ : Fin (r + 1) ≃ Fin (r + 1))
    (p : Fin (r + 1) → ℙ) : chekhovShapiroAuxSum (p ∘ σ) = chekhovShapiroAuxSum p :=
  WithZero.coe_injective <| by
    rw [coe_chekhovShapiroAuxSum, coe_chekhovShapiroAuxSum]
    exact Equiv.sum_comp σ fun s ↦ WithZero.coe (p s)
/-- Reversing indices via `Fin.rev` leaves `chekhovShapiroAuxSum` unchanged. -/
theorem chekhovShapiroAuxSum_rev {r : ℕ} (p : Fin (r + 1) → ℙ) :
    chekhovShapiroAuxSum (fun s ↦ p s.rev) = chekhovShapiroAuxSum p :=
  chekhovShapiroAuxSum_comp_equiv Fin.revPerm p
end ChekhovShapiroAuxSum

section ChekhovShapiroCorrespondence
variable {ℙ : Type*} [CoefficientSemifield ℙ]

/-- Right distributivity of semifield multiplication over `chekhovShapiroAuxSum`. -/
theorem chekhovShapiroAuxSum_mul {r : ℕ} (p : Fin (r + 1) → ℙ) (c : ℙ) :
    chekhovShapiroAuxSum (fun s ↦ p s * c) = chekhovShapiroAuxSum p * c := by
  induction r with
  | zero => rfl
  | succ r ih => rw [chekhovShapiroAuxSum_succ, chekhovShapiroAuxSum_succ, add_mul, ← ih]; rfl
/-- Right distributivity of semifield division over `chekhovShapiroAuxSum`. -/
theorem chekhovShapiroAuxSum_div {r : ℕ} (p : Fin (r + 1) → ℙ) (c : ℙ) :
    chekhovShapiroAuxSum (fun s ↦ p s / c) = chekhovShapiroAuxSum p / c := by
  simp only [div_eq_mul_inv, chekhovShapiroAuxSum_mul]
/-- Normalized Chekhov--Shapiro semifield ratio $p_s / (\bigoplus_{t=0}^r p_t) \in \mathbb{P}$. -/
def chekhovShapiroNormCoeff {r : ℕ} (p : Fin (r + 1) → ℙ) (s : Fin (r + 1)) : ℙ :=
  p s / chekhovShapiroAuxSum p
/-- Definitional unfolding of `chekhovShapiroNormCoeff`. -/
theorem chekhovShapiroNormCoeff_def {r : ℕ} (p : Fin (r + 1) → ℙ) (s : Fin (r + 1)) :
    chekhovShapiroNormCoeff p s = p s / chekhovShapiroAuxSum p := rfl
/-- The normalized Chekhov--Shapiro coefficients sum to `1` in `ℙ`. -/
@[simp, grind =] theorem chekhovShapiroAuxSum_normCoeff {r : ℕ} (p : Fin (r + 1) → ℙ) :
    chekhovShapiroAuxSum (chekhovShapiroNormCoeff p) = 1 := by
  change chekhovShapiroAuxSum (fun s ↦ p s / chekhovShapiroAuxSum p) = 1
  rw [chekhovShapiroAuxSum_div, div_self']

/-- Scaling all entries of `p` by `c : ℙ` preserves `chekhovShapiroNormCoeff`. -/
theorem chekhovShapiroNormCoeff_mul_const {r : ℕ} (p : Fin (r + 1) → ℙ) (c : ℙ) (s : Fin (r + 1)) :
    chekhovShapiroNormCoeff (fun t ↦ p t * c) s = chekhovShapiroNormCoeff p s := by
  rw [chekhovShapiroNormCoeff_def, chekhovShapiroNormCoeff_def, chekhovShapiroAuxSum_mul]
  refine div_eq_of_eq_mul' ?_
  calc p s * c = p s / chekhovShapiroAuxSum p * chekhovShapiroAuxSum p * c := by rw [div_mul_cancel]
    _ = chekhovShapiroAuxSum p * c * (p s / chekhovShapiroAuxSum p) := by rw [mul_assoc, mul_comm]

/-- At `r = 1` with `p = ![1, y]`, `chekhovShapiroNormCoeff` recovers `negNormRatio` and
`posNormRatio`. -/
theorem chekhovShapiroNormCoeff_pair_eq_normRatio (y : ℙ) :
    chekhovShapiroNormCoeff ![1, y] 0 = CoefficientSemifield.negNormRatio y ∧
    chekhovShapiroNormCoeff ![1, y] 1 = CoefficientSemifield.posNormRatio y := by
  rw [CoefficientSemifield.negNormRatio_def, CoefficientSemifield.posNormRatio_def]
  simp [chekhovShapiroNormCoeff_def, chekhovShapiroAuxSum_fin_two, div_eq_mul_inv]

/-- The $s$-th normalized Chekhov--Shapiro coefficient in `MonoidAlgebra ℤ ℙ`. -/
noncomputable def chekhovShapiroGroupRingCoeff {r : ℕ} (p : Fin (r + 1) → ℙ)
    (s : Fin (r + 1)) : MonoidAlgebra ℤ ℙ := MonoidAlgebra.single (chekhovShapiroNormCoeff p s) 1
/-- Definitional unfolding of `chekhovShapiroGroupRingCoeff`. -/
theorem chekhovShapiroGroupRingCoeff_def {r : ℕ} (p : Fin (r + 1) → ℙ) (s : Fin (r + 1)) :
    chekhovShapiroGroupRingCoeff p s = MonoidAlgebra.single (chekhovShapiroNormCoeff p s) 1 := rfl

/-- Chekhov--Shapiro normalized semifield-coefficient exchange polynomial in direction `k`. -/
def chekhovShapiroExchangePoly {K F : Type*} [Fintype K] [CommSemiring F] (ιP : ℙ →* Fˣ) {r : ℕ}
    (p : Fin (r + 1) → ℙ) (x : K → F) (B : Matrix K K ℤ) (k : K) : F :=
  ∑ s : Fin (r + 1), ((ιP (chekhovShapiroNormCoeff p s) : Fˣ) : F) *
    clusterNegMonomial x B k ^ (r - s.1) * clusterPosMonomial x B k ^ s.1
/-- Definitional unfolding of `chekhovShapiroExchangePoly`. -/
theorem chekhovShapiroExchangePoly_def {K F : Type*} [Fintype K] [CommSemiring F] (ιP : ℙ →* Fˣ)
    {r : ℕ} (p : Fin (r + 1) → ℙ) (x : K → F) (B : Matrix K K ℤ) (k : K) :
    chekhovShapiroExchangePoly ιP p x B k = ∑ s : Fin (r + 1),
      ((ιP (chekhovShapiroNormCoeff p s) : Fˣ) : F) *
        clusterNegMonomial x B k ^ (r - s.1) * clusterPosMonomial x B k ^ s.1 := rfl
end ChekhovShapiroCorrespondence

/-! ### 2. Positive `[Nak15]` Section 2A Correspondence When $z_{k, s} \in \mathbb{P}$ -/

section EvalConeAndSection2A
/-- Canonical semiring homomorphism `MonoidAlgebra ℕ ℙ →+* F` induced by `ιP : ℙ →* Fˣ`. -/
noncomputable def evalConeHom {ℙ F : Type*} [Monoid ℙ] [CommSemiring F] (ιP : ℙ →* Fˣ) :
    MonoidAlgebra ℕ ℙ →+* F :=
  MonoidAlgebra.liftNCRingHom (Nat.castRingHom F) ((Units.coeHom F).comp ιP)
    fun n _ ↦ Commute.all (n : F) _
/-- Definitional unfolding of `evalConeHom`. -/
theorem evalConeHom_def {ℙ F : Type*} [Monoid ℙ] [CommSemiring F] (ιP : ℙ →* Fˣ) :
    evalConeHom ιP = MonoidAlgebra.liftNCRingHom (Nat.castRingHom F) ((Units.coeHom F).comp ιP)
      fun n _ ↦ Commute.all (n : F) _ := rfl
/-- Evaluation of `evalConeHom ιP` on `MonoidAlgebra.single p n`. -/
@[simp, grind =] theorem evalConeHom_single {ℙ F : Type*} [Monoid ℙ] [CommSemiring F]
    (ιP : ℙ →* Fˣ) (p : ℙ) (n : ℕ) :
    evalConeHom ιP (MonoidAlgebra.single p n) = (n : F) * ((ιP p : Fˣ) : F) := by
  simp [evalConeHom_def]

variable {ℙ : Type*} [CoefficientSemifield ℙ]

/-- Positive Section 2A correspondence in `MonoidAlgebra ℤ ℙ` when `z s = single (q s) 1`. -/
theorem groupRingCoeff_eq_chekhovShapiroGroupRingCoeff {r : ℕ} (q : Fin (r + 1) → ℙ) (yk : ℙ)
    (s : Fin (r + 1)) :
    let p : Fin (r + 1) → ℙ := fun t ↦ q t * yk ^ t.1
    MonoidAlgebra.mapRingHom ℙ (Nat.castRingHom ℤ) (MonoidAlgebra.single (q s) 1) *
        MonoidAlgebra.single (yk ^ s.1 / chekhovShapiroAuxSum p) 1 =
      chekhovShapiroGroupRingCoeff p s := by
  dsimp only; rw [MonoidAlgebra.mapRingHom_single, Nat.coe_castRingHom, Nat.cast_one,
    MonoidAlgebra.single_mul_single, one_mul, mul_div_assoc', chekhovShapiroGroupRingCoeff_def,
    chekhovShapiroNormCoeff_def]

/-- Positive Section 2A correspondence in `F`: when `z s = single (q s) 1`, the normalized
`24n2.tex` exchange polynomial with $p_s = q_s y_k^s$ equals `chekhovShapiroExchangePoly`. -/
theorem evalConeHom_exchangePoly_eq_chekhovShapiroExchangePoly {K F : Type*} [Fintype K]
    [CommSemiring F] (ιP : ℙ →* Fˣ) {r : ℕ} (q : Fin (r + 1) → ℙ) (yk : ℙ)
    (x : K → F) (B : Matrix K K ℤ) (k : K) :
    let p : Fin (r + 1) → ℙ := fun t ↦ q t * yk ^ t.1
    (∑ s : Fin (r + 1), evalConeHom ιP (MonoidAlgebra.single (q s) 1) *
      ((ιP (yk ^ s.1 / chekhovShapiroAuxSum p) : Fˣ) : F) *
      clusterNegMonomial x B k ^ (r - s.1) * clusterPosMonomial x B k ^ s.1) =
      chekhovShapiroExchangePoly ιP p x B k := by
  dsimp only; rw [chekhovShapiroExchangePoly_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [evalConeHom_single, Nat.cast_one, one_mul, ← Units.val_mul, ← map_mul, mul_div_assoc',
    chekhovShapiroNormCoeff_def]

/-- Under reciprocity `∀ s, q s.rev = q s`, mutating $y_k \mapsto y_k^{-1}$ sends $p_s = q_s y_k^s$
to $p'_s = p_{s.\mathrm{rev}} y_k^{-r}$ and reverses `chekhovShapiroNormCoeff`. -/
theorem chekhovShapiro_inv_reversal_of_reciprocal {r : ℕ} {q : Fin (r + 1) → ℙ}
    (hq : ∀ s : Fin (r + 1), q s.rev = q s) (yk : ℙ) (s : Fin (r + 1)) :
    let p : Fin (r + 1) → ℙ := fun t ↦ q t * yk ^ t.1
    let p' : Fin (r + 1) → ℙ := fun t ↦ q t * yk⁻¹ ^ t.1
    p' s = p s.rev * yk ^ (-(r : ℤ)) ∧
      chekhovShapiroNormCoeff p' s = chekhovShapiroNormCoeff p s.rev := by
  have hrel : ∀ t : Fin (r + 1),
      q t * yk⁻¹ ^ t.1 = q t.rev * yk ^ t.rev.1 * yk ^ (-(r : ℤ)) := fun t ↦ by
    have ht : t.1 ≤ r := Nat.le_of_lt_succ t.2
    have hrev : t.rev.1 = r - t.1 := by simp only [Fin.val_rev]; omega
    calc q t * yk⁻¹ ^ t.1 = q t * yk ^ (-(t.1 : ℤ)) := by
          rw [inv_pow, ← zpow_natCast, _root_.zpow_neg]
      _ = q t.rev * (yk ^ ((r - t.1 : ℕ) : ℤ) * yk ^ (-(r : ℤ))) := by
          rw [hq t, (by omega : -(t.1 : ℤ) = ((r - t.1 : ℕ) : ℤ) + -(r : ℤ)), _root_.zpow_add]
      _ = q t.rev * yk ^ t.rev.1 * yk ^ (-(r : ℤ)) := by rw [zpow_natCast, ← hrev, mul_assoc]
  refine ⟨hrel s, ?_⟩; set p : Fin (r + 1) → ℙ := fun t ↦ q t * yk ^ t.1
  rw [show (fun t : Fin (r + 1) ↦ q t * yk⁻¹ ^ t.1) = fun t ↦ p t.rev * yk ^ (-(r : ℤ)) from
    funext hrel, chekhovShapiroNormCoeff_mul_const, chekhovShapiroNormCoeff_def,
    chekhovShapiroAuxSum_rev p, chekhovShapiroNormCoeff_def]

/-- Under reciprocity `∀ s, q s.rev = q s`, simultaneous $y_k \mapsto y_k^{-1}$ inversion and
`generalizedMatrixMutation` preserve `chekhovShapiroExchangePoly`. -/
theorem chekhovShapiroExchangePoly_inv_generalizedMatrixMutation {K F : Type*} [Fintype K]
    [DecidableEq K] [CommSemiring F] (ιP : ℙ →* Fˣ) (rFam : K → ℕ) (k : K)
    {q : Fin (rFam k + 1) → ℙ} (hq : ∀ s, q s.rev = q s) (yk : ℙ) (x : K → F) (B : Matrix K K ℤ) :
    chekhovShapiroExchangePoly ιP (fun s ↦ q s * yk⁻¹ ^ s.1) x
        (generalizedMatrixMutation rFam B k) k =
      chekhovShapiroExchangePoly ιP (fun s ↦ q s * yk ^ s.1) x B k := by
  rw [chekhovShapiroExchangePoly_def, chekhovShapiroExchangePoly_def, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : s.1 ≤ rFam k := Nat.le_of_lt_succ s.2
  have hrev1 : rFam k - s.rev.1 = s.1 := by simp only [Fin.val_rev]; omega
  have hrev2 : s.rev.1 = rFam k - s.1 := by simp only [Fin.val_rev]; omega
  have hnorm := (chekhovShapiro_inv_reversal_of_reciprocal hq yk s.rev).2; rw [Fin.rev_rev] at hnorm
  rw [Fin.revPerm_apply, hnorm, clusterNegMonomial_generalizedMatrixMutation_same,
    clusterPosMonomial_generalizedMatrixMutation_same, hrev1, hrev2, mul_right_comm]
end EvalConeAndSection2A

/-! ### 3. Group-Ring and Field-Level Obstructions When $z_{i, s} \notin \mathbb{P}$ -/

section ChekhovShapiroObstructions
private lemma mapRingHom_natCast_int_injective {ℙ : Type*} [Monoid ℙ] :
    Function.Injective (MonoidAlgebra.mapRingHom ℙ (Nat.castRingHom ℤ)) := fun _ _ h ↦ by
  ext p; exact Nat.cast_injective (by
    simpa only [MonoidAlgebra.coeff_mapRingHom, Nat.coe_castRingHom] using
      congrArg (fun w : MonoidAlgebra ℤ ℙ ↦ w.coeff p) h)

/-- Exact group-ring characterization (lines 84–86 of `24n2.tex`): in `MonoidAlgebra ℤ ℙ`, the
normalized coefficient `mapRingHom ℙ (Nat.castRingHom ℤ) z * single (yk ^ s / denom) 1` belongs to
the image of `ℙ` if and only if `∃ q : ℙ, z = MonoidAlgebra.single q 1`. -/
theorem mem_image_semifield_groupRing_mul_single_iff {ℙ : Type*} [CoefficientSemifield ℙ]
    (z : MonoidAlgebra ℕ ℙ) (yk denom : ℙ) (s : ℕ) :
    (∃ π : ℙ, MonoidAlgebra.mapRingHom ℙ (Nat.castRingHom ℤ) z *
      MonoidAlgebra.single (yk ^ s / denom) 1 = MonoidAlgebra.single π 1) ↔
      ∃ q : ℙ, z = MonoidAlgebra.single q 1 := by
  set g : ℙ := yk ^ s / denom
  refine ⟨?_, fun ⟨q, hq⟩ ↦ ⟨q * g, by subst hq; simp [MonoidAlgebra.single_mul_single]⟩⟩
  rintro ⟨π, hπ⟩; have hmul := congrArg (fun w ↦ w * MonoidAlgebra.single g⁻¹ 1) hπ
  simp only [mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul] at hmul
  rw [← MonoidAlgebra.one_def, mul_one] at hmul
  exact ⟨π * g⁻¹, mapRingHom_natCast_int_injective (by simpa using hmul)⟩

/-- Group-ring obstruction theorem (lines 84–86 of `24n2.tex`): whenever some `z s` lies outside
`ℙ`, no Chekhov--Shapiro tuple `p : Fin (r + 1) → ℙ` can match all normalized exchange polynomial
coefficients in `MonoidAlgebra ℤ ℙ`. -/
theorem not_exists_chekhovShapiro_groupRing_match {ℙ : Type*} [CoefficientSemifield ℙ] {r : ℕ}
    {z : Fin (r + 1) → MonoidAlgebra ℕ ℙ}
    (hz : ∃ s : Fin (r + 1), ¬ ∃ q : ℙ, z s = MonoidAlgebra.single q 1) (yk denom : ℙ) :
    ¬ ∃ p : Fin (r + 1) → ℙ, ∀ s : Fin (r + 1),
      MonoidAlgebra.mapRingHom ℙ (Nat.castRingHom ℤ) (z s) *
        MonoidAlgebra.single (yk ^ s.1 / denom) 1 = chekhovShapiroGroupRingCoeff p s := by
  rcases hz with ⟨s, hs⟩; rintro ⟨p, hp⟩
  exact hs ((mem_image_semifield_groupRing_mul_single_iff (z s) yk denom s.1).mp
    ⟨chekhovShapiroNormCoeff p s, hp s⟩)

/-- Over `ℙ = PUnit`, every degree-`2` Chekhov--Shapiro exchange polynomial over `ℚ` evaluates to
`3` at `(1, 1, 1)`. -/
theorem chekhovShapiroExchangePoly_punit_ones_eq_three {K : Type*} [Fintype K]
    (ιP : PUnit →* ℚˣ) (p : Fin 3 → PUnit) (B : Matrix K K ℤ) (k : K) :
    chekhovShapiroExchangePoly ιP p (fun _ ↦ (1 : ℚ)) B k = 3 := by
  have h1 : ∀ u : PUnit, ((ιP u : ℚˣ) : ℚ) = 1 := fun u ↦ by
    rw [Subsingleton.elim u 1, map_one, Units.val_one]
  rw [chekhovShapiroExchangePoly_def, Fin.sum_univ_three]
  simp only [h1, clusterPosMonomial_def, clusterNegMonomial_def, one_pow, Finset.prod_const_one,
    mul_one]; norm_num

/-- Mutating `gyodaSeed a (fun _ ↦ (1 : ℚ))` in direction `0` gives `2 + (a 0 : ℚ)`. -/
theorem mutate_gyodaSeed_ones_zero_eq (a : Fin 3 → ℕ) :
    ((gyodaSeed a (fun _ ↦ (1 : ℚ))).mutate 0).x 0 = 2 + (a 0 : ℚ) := by
  rw [GeneralizedClusterSeed.mutate_x_same]
  simp only [gyodaSeed_x, gyodaSeed_B, gyodaSeed_r, gyodaSeed_z,
    generalizedExchangePoly_gyoda_zero]; ring

/-- Sharp field-level evaluation criterion over `ℚ` with `ℙ = PUnit`: a degree-`2`
Chekhov--Shapiro seed over `PUnit` reproduces `((gyodaSeed a (fun _ ↦ 1)).mutate 0).x 0` at
`(1, 1, 1)` iff `a 0 = 1`. -/
theorem exists_chekhovShapiro_punit_eq_mutate_gyodaSeed_iff (a : Fin 3 → ℕ) :
    (∃ (ιP : PUnit →* ℚˣ) (p : Fin 3 → PUnit) (B : Matrix (Fin 3) (Fin 3) ℤ),
      ((1 : ℚ))⁻¹ * chekhovShapiroExchangePoly ιP p (fun _ ↦ (1 : ℚ)) B 0 =
        ((gyodaSeed a (fun _ ↦ (1 : ℚ))).mutate 0).x 0) ↔ a 0 = 1 := by
  simp only [chekhovShapiroExchangePoly_punit_ones_eq_three, mutate_gyodaSeed_ones_zero_eq,
    inv_one, one_mul]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ by exact_mod_cast (by linarith : (a 0 : ℚ) = 1),
    fun ha ↦ ⟨1, fun _ ↦ 1, gyodaBaseMatrix, by rw [ha]; norm_num⟩⟩

/-- Non-trivial cone element `single (ofAdd 0) 1 + single (ofAdd 1) 1` outside `TropicalInt`. -/
noncomputable def tropicalDoubleConeWitness : MonoidAlgebra ℕ TropicalInt :=
  MonoidAlgebra.single (TropicalInt.ofAdd 0) 1 + MonoidAlgebra.single (TropicalInt.ofAdd 1) 1
/-- Definitional unfolding of `tropicalDoubleConeWitness`. -/
theorem tropicalDoubleConeWitness_def : tropicalDoubleConeWitness =
    MonoidAlgebra.single (TropicalInt.ofAdd 0) 1 + MonoidAlgebra.single (TropicalInt.ofAdd 1) 1 :=
  rfl
/-- `coneAugmentation` of `tropicalDoubleConeWitness` equals `2`. -/
@[simp, grind =] theorem coneAugmentation_tropicalDoubleConeWitness :
    coneAugmentation tropicalDoubleConeWitness = 2 := by
  rw [tropicalDoubleConeWitness_def, map_add, coneAugmentation_single, coneAugmentation_single]
/-- `tropicalDoubleConeWitness` does not belong to the image of `TropicalInt`. -/
theorem not_mem_image_tropicalDoubleConeWitness :
    ¬ ∃ q : TropicalInt, tropicalDoubleConeWitness = MonoidAlgebra.single q 1 := by
  rw [mem_image_semifield_iff_coneAugmentation_eq_one, coneAugmentation_tropicalDoubleConeWitness]
  decide

/-- Reciprocal degree-`2` tuple `![1, tropicalDoubleConeWitness, 1]` over `TropicalInt`. -/
noncomputable def tropicalWitnessCoeffs : Fin 3 → MonoidAlgebra ℕ TropicalInt :=
  ![1, tropicalDoubleConeWitness, 1]
/-- Definitional unfolding of `tropicalWitnessCoeffs`. -/
theorem tropicalWitnessCoeffs_def :
    tropicalWitnessCoeffs = ![1, tropicalDoubleConeWitness, 1] := rfl
/-- `tropicalWitnessCoeffs` is reciprocal yet admits no Chekhov--Shapiro realization over
`TropicalInt`. -/
theorem not_exists_chekhovShapiro_tropicalWitnessCoeffs (yk denom : TropicalInt) :
    IsReciprocalCoeffs tropicalWitnessCoeffs ∧ ¬ ∃ p : Fin 3 → TropicalInt, ∀ s : Fin 3,
      MonoidAlgebra.mapRingHom TropicalInt (Nat.castRingHom ℤ) (tropicalWitnessCoeffs s) *
        MonoidAlgebra.single (yk ^ s.1 / denom) 1 = chekhovShapiroGroupRingCoeff p s :=
  ⟨by rw [isReciprocalCoeffs_iff, tropicalWitnessCoeffs_def]; refine ⟨rfl, rfl, fun s ↦ ?_⟩
      fin_cases s <;> rfl,
    not_exists_chekhovShapiro_groupRing_match ⟨1, not_mem_image_tropicalDoubleConeWitness⟩ yk denom⟩
end ChekhovShapiroObstructions

end Papers.arxiv_2406_07582
