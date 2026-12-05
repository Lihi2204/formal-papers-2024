module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "Toda field theories and
   Calogero models associated to infinite Weyl groups", arXiv:2409.19161 (v1),
   https://arxiv.org/abs/2409.19161, DOI: https://doi.org/10.1088/1742-6596/2912/1/012021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19161.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extended Fundamental Weights, Weyl Vectors, and Freudenthal--de Vries Formula

Formalization of the `n`-extended fundamental weights, inverse-Cartan expansion, Weyl vector,
Freudenthal--de Vries strange formula, Weyl-reflection non-commutativity, and the weight-formula
erratum in Section 2 of Andreas Fring (2024), *Toda field theories and Calogero models
associated to infinite Weyl groups* (`arXiv:2409.19161v1`), entirely under standard Lean axioms.

## Main declarations

* `paperNaiveExtWeight`, `paperNaiveExtWeightNegOne`, `erratum_eq162_at_one_fails`: literal
  weight formula for negative indices and counterexample at `j = 1`.
* `extWeight`, `lorentzDot_extWeight_extRoot`, `extWeight_mem_span_extRoot`,
  `extWeight_eq_sum_extRoot`, `extWeight_gram_mul_cartan`: repaired fundamental weights, duality,
  span membership, and inverse-Cartan identities.
* `extWeylVec`, `extWeylVec_eq`, `freudenthalDeVriesExpr`, `extWeylVec_dot_self`,
  `freudenthalDeVries_neg_one_spec`: extended Weyl vector and Freudenthal--de Vries formula.
* `extWeylRefl_extWeight`, `extWeylRefl_noncomm`, `a2RootDatum_strange_two`,
  `e8RootDatum_strange_one`, `e8RootDatum_strange_two`: reflection identities and evaluations.

## Source correspondence

* `extWeight`, `paperNaiveExtWeight`: `\label{l1}`, and unlabelled `λ_{-j}`.
* `extWeylVec`, `extWeylVec_dot_self`, `freudenthalDeVries_neg_one_spec`: `\label{rn}`, and the
  finite `n = -1` specialization immediately following.

## Formalization Notes

The paper's closed-form formula for `λ_{-j}^{(n)}` (`j = 1, …, n`) evaluates literally to `0` at
`j = 1`, violating `λ_{-1}^{(n)} · α_{-1}^{(n)} = 1` (`erratum_eq162_at_one_fails`); `extWeight`
repairs this via `λ_{-1}^{(n)} = -k_1`.
-/

public section

namespace Papers.arxiv_2409_19161

/-! ### 1. Null-Basis Helper Arithmetic (File-Internal) -/

private def nullComb (ℓ m : ℕ) (a b : Fin m → ℝ) : Fin (ℓ + 2 * m) → ℝ :=
  ∑ i : Fin m, (a i • nullK ℓ m i + b i • nullKBar ℓ m i)

@[simp] private lemma nullComb_euc (ℓ m : ℕ) (a b : Fin m → ℝ) (k : Fin ℓ) :
    nullComb ℓ m a b ⟨k.1, by omega⟩ = 0 := by rw [nullComb, Finset.sum_apply]; simp
@[simp] private lemma nullComb_even (ℓ m : ℕ) (a b : Fin m → ℝ) (p : Fin m) :
    nullComb ℓ m a b ⟨ℓ + 2 * p.1, by omega⟩ = a p := by
  rw [nullComb, Finset.sum_apply]; simp [mul_ite]
@[simp] private lemma nullComb_odd (ℓ m : ℕ) (a b : Fin m → ℝ) (p : Fin m) :
    nullComb ℓ m a b ⟨ℓ + 2 * p.1 + 1, by omega⟩ = -b p := by
  rw [nullComb, Finset.sum_apply]; simp [mul_ite]
private lemma nullComb_eq_of {ℓ m : ℕ} (a b c d : Fin m → ℝ) (h1 : a = c) (h2 : b = d) :
    nullComb ℓ m a b = nullComb ℓ m c d := by subst h1 h2; rfl
private lemma nullComb_zero (ℓ m : ℕ) : nullComb ℓ m 0 0 = 0 := by simp [nullComb]
private lemma nullComb_add (ℓ m : ℕ) (a₁ b₁ a₂ b₂ : Fin m → ℝ) :
    nullComb ℓ m a₁ b₁ + nullComb ℓ m a₂ b₂ = nullComb ℓ m (a₁ + a₂) (b₁ + b₂) := by
  refine lorentzVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp; ring)
private lemma nullComb_sub (ℓ m : ℕ) (a₁ b₁ a₂ b₂ : Fin m → ℝ) :
    nullComb ℓ m a₁ b₁ - nullComb ℓ m a₂ b₂ = nullComb ℓ m (a₁ - a₂) (b₁ - b₂) := by
  refine lorentzVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp; ring)
private lemma nullComb_neg (ℓ m : ℕ) (a b : Fin m → ℝ) :
    -nullComb ℓ m a b = nullComb ℓ m (-a) (-b) := by refine lorentzVec_ext ?_ ?_ ?_ <;> simp
private lemma nullComb_smul (ℓ m : ℕ) (c : ℝ) (a b : Fin m → ℝ) :
    c • nullComb ℓ m a b = nullComb ℓ m (c • a) (c • b) := by
  refine lorentzVec_ext ?_ ?_ ?_ <;> simp
private lemma nullK_eq_nullComb (ℓ m : ℕ) (j : Fin m) :
    nullK ℓ m j = nullComb ℓ m (fun i ↦ if i = j then 1 else 0) 0 := by
  refine lorentzVec_ext ?_ ?_ ?_ <;> simp [eq_comm]
private lemma nullKBar_eq_nullComb (ℓ m : ℕ) (j : Fin m) :
    nullKBar ℓ m j = nullComb ℓ m 0 (fun i ↦ if i = j then 1 else 0) := by
  refine lorentzVec_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun p ↦ ?_)
  simp [eq_comm]; split_ifs <;> simp

private lemma sum_nullComb {ℓ m : ℕ} {ι : Type*} (s : Finset ι) (a b : ι → Fin m → ℝ) :
    (∑ j ∈ s, nullComb ℓ m (a j) (b j)) =
      nullComb ℓ m (fun p ↦ ∑ j ∈ s, a j p) (fun p ↦ ∑ j ∈ s, b j p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (nullComb_zero ℓ m).symm
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ih, nullComb_add]
    refine nullComb_eq_of _ _ _ _ ?_ ?_
    · ext p; exact (Finset.sum_insert (f := fun x ↦ a x p) hj).symm
    · ext p; exact (Finset.sum_insert (f := fun x ↦ b x p) hj).symm

@[simp] private lemma lorentzDot_nullComb_embedEuc (ℓ m : ℕ) (a b : Fin m → ℝ) (v : Fin ℓ → ℝ) :
    lorentzDot ℓ m (nullComb ℓ m a b) (embedEuc ℓ m v) = 0 := by
  rw [nullComb, lorentzDot_sum_left]; simp
@[simp] private lemma lorentzDot_embedEuc_nullComb (ℓ m : ℕ) (v : Fin ℓ → ℝ) (a b : Fin m → ℝ) :
    lorentzDot ℓ m (embedEuc ℓ m v) (nullComb ℓ m a b) = 0 := by
  rw [lorentzDot_comm, lorentzDot_nullComb_embedEuc]
@[simp] private lemma lorentzDot_nullComb_nullK (ℓ m : ℕ) (a b : Fin m → ℝ) (k : Fin m) :
    lorentzDot ℓ m (nullComb ℓ m a b) (nullK ℓ m k) = b k := by
  rw [nullComb, lorentzDot_sum_left]; simp [mul_ite]
@[simp] private lemma lorentzDot_nullComb_nullKBar (ℓ m : ℕ) (a b : Fin m → ℝ) (k : Fin m) :
    lorentzDot ℓ m (nullComb ℓ m a b) (nullKBar ℓ m k) = a k := by
  rw [nullComb, lorentzDot_sum_left]; simp [mul_ite]
@[simp] private lemma lorentzDot_nullComb_nullComb (ℓ m : ℕ) (a b c d : Fin m → ℝ) :
    lorentzDot ℓ m (nullComb ℓ m a b) (nullComb ℓ m c d) =
      ∑ i : Fin m, (a i * d i + b i * c i) := by
  nth_rw 1 [nullComb]; rw [lorentzDot_sum_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lorentzDot_add_left, lorentzDot_smul_left, lorentzDot_smul_left,
    lorentzDot_comm ℓ m (nullK ℓ m i), lorentzDot_comm ℓ m (nullKBar ℓ m i),
    lorentzDot_nullComb_nullK, lorentzDot_nullComb_nullKBar]

/-! ### 2. Fundamental Weights and the First Weight-Formula Erratum -/

/-- Literal closed-form formula for the negative Lorentzian weights `λ_{-(j+1)}^{(n)}`. -/
noncomputable def paperNaiveExtWeight {r ℓ : ℕ} (_D : ExtendedRootDatum r ℓ) (n : ℕ)
    (j : Fin n) : Fin (ℓ + 2 * n) → ℝ :=
  (-(j.1 : ℝ) / (n : ℝ)) •
      (∑ i : Fin n, if 1 ≤ i.1 then nullK ℓ n i - (i.1 : ℝ) • nullKBar ℓ n i else 0) +
    (∑ i : Fin n,
      if 1 ≤ i.1 ∧ i.1 < j.1 then nullK ℓ n i - (i.1 : ℝ) • nullKBar ℓ n i else 0) -
    (j.1 : ℝ) • (∑ i : Fin n, if j.1 ≤ i.1 then nullKBar ℓ n i else 0)

theorem paperNaiveExtWeight_apply {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) (j : Fin n) :
    paperNaiveExtWeight D n j =
      (-(j.1 : ℝ) / (n : ℝ)) •
          (∑ i : Fin n, if 1 ≤ i.1 then nullK ℓ n i - (i.1 : ℝ) • nullKBar ℓ n i else 0) +
        (∑ i : Fin n,
          if 1 ≤ i.1 ∧ i.1 < j.1 then nullK ℓ n i - (i.1 : ℝ) • nullKBar ℓ n i else 0) -
        (j.1 : ℝ) • (∑ i : Fin n, if j.1 ≤ i.1 then nullKBar ℓ n i else 0) := by
  rw [paperNaiveExtWeight]

/-- Literal evaluation of `paperNaiveExtWeight` at the `-1` node (`j = 0`). -/
noncomputable def paperNaiveExtWeightNegOne {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] : Fin (ℓ + 2 * n) → ℝ := paperNaiveExtWeight D n 0
@[simp] theorem paperNaiveExtWeightNegOne_eq_zero {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ)
    (n : ℕ) [NeZero n] : paperNaiveExtWeightNegOne D n = 0 := by
  rw [paperNaiveExtWeightNegOne, paperNaiveExtWeight_apply]; simp
/-- Counterexample showing that evaluating the paper's `λ_{-j}^{(n)}` formula literally at `j = 1`
yields `0` and fails duality with `α_{-1}^{(n)}`. -/
theorem erratum_eq162_at_one_fails {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    paperNaiveExtWeightNegOne D n = 0 ∧
      lorentzDot ℓ n (paperNaiveExtWeightNegOne D n) (extRoot D n (.lorentz 0)) = 0 ∧
      lorentzDot ℓ n (paperNaiveExtWeightNegOne D n) (extRoot D n (.lorentz 0)) ≠ 1 := by simp

/-- Repaired `n`-extended fundamental weights `λ_i^{(n)}` with `λ_{-1}^{(n)} = -k_1`. -/
noncomputable def extWeight {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    ExtRootIdx r n → Fin (ℓ + 2 * n) → ℝ :=
  let w0 : Fin (ℓ + 2 * n) → ℝ := nullKBar ℓ n 0 - nullK ℓ n 0 +
    (1 / (n : ℝ)) • ∑ i : Fin n,
      if 1 ≤ i.1 then nullK ℓ n i + ((n : ℝ) - (i.1 : ℝ)) • nullKBar ℓ n i else 0
  fun | .affine => w0
      | .finite i => embedEuc ℓ n (D.lambdaFin i) + (D.kacLabel i : ℝ) • w0
      | .lorentz j => if j.1 = 0 then -nullK ℓ n 0 else paperNaiveExtWeight D n j

@[simp] theorem extWeight_affine {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    extWeight D n .affine = nullKBar ℓ n 0 - nullK ℓ n 0 + (1 / (n : ℝ)) • ∑ i : Fin n,
      if 1 ≤ i.1 then nullK ℓ n i + ((n : ℝ) - (i.1 : ℝ)) • nullKBar ℓ n i else 0 := by
  rw [extWeight]
@[simp] theorem extWeight_finite {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i : Fin r) : extWeight D n (.finite i) =
      embedEuc ℓ n (D.lambdaFin i) + (D.kacLabel i : ℝ) • extWeight D n .affine := by
  rw [extWeight_affine]; nth_rw 1 [extWeight]
@[simp] theorem extWeight_lorentz_zero {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    extWeight D n (.lorentz 0) = -nullK ℓ n 0 := by rw [extWeight]; simp
@[simp] theorem extWeight_lorentz_of_pos {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] {j : Fin n} (hj : 1 ≤ j.1) :
    extWeight D n (.lorentz j) = paperNaiveExtWeight D n j := by
  rw [extWeight]; simp [show j.1 ≠ 0 by omega]

private lemma sum_ite_nullComb (ℓ m : ℕ) (P : Fin m → Prop) [DecidablePred P] (a b : Fin m → ℝ) :
    (∑ i : Fin m, if P i then a i • nullK ℓ m i + b i • nullKBar ℓ m i else 0) =
      nullComb ℓ m (fun i ↦ if P i then a i else 0) (fun i ↦ if P i then b i else 0) := by
  rw [nullComb]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

private lemma extWeight_affine_eq_nullComb {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] : extWeight D n .affine = nullComb ℓ n
      (fun i ↦ if i.1 = 0 then -1 else 1 / (n : ℝ))
      (fun i ↦ if i.1 = 0 then 1 else ((n : ℝ) - (i.1 : ℝ)) / (n : ℝ)) := by
  have hs : (∑ i : Fin n, if 1 ≤ i.1 then nullK ℓ n i + ((n : ℝ) - (i.1 : ℝ)) • nullKBar ℓ n i
      else 0) = nullComb ℓ n (fun i ↦ if 1 ≤ i.1 then 1 else 0)
        (fun i ↦ if 1 ≤ i.1 then (n : ℝ) - (i.1 : ℝ) else 0) := by
    rw [← sum_ite_nullComb]; simp
  rw [extWeight_affine, hs, nullKBar_eq_nullComb, nullK_eq_nullComb, nullComb_sub, nullComb_smul,
    nullComb_add]
  refine nullComb_eq_of _ _ _ _ ?_ ?_ <;>
    (ext i; by_cases hi : i.1 = 0
     · have hiz : i = 0 := Fin.ext hi; subst hiz; simp
     · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi
       have hne : i ≠ 0 := fun h ↦ hi (by rw [h]; rfl)
       simp [hi, hi1, hne, div_eq_inv_mul])

private lemma paperNaiveExtWeight_eq_nullComb {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    (j : Fin n) : paperNaiveExtWeight D n j = nullComb ℓ n
      (fun i ↦ if 1 ≤ i.1 then -(j.1 : ℝ) / (n : ℝ) + (if i < j then 1 else 0) else 0)
      (fun i ↦ if 1 ≤ i.1 then
        (j.1 : ℝ) * (i.1 : ℝ) / (n : ℝ) - (if i < j then (i.1 : ℝ) else (j.1 : ℝ)) else 0) := by
  have hsub : ∀ P : Fin n → Prop, [DecidablePred P] →
      (∑ i : Fin n, if P i then nullK ℓ n i - (i.1 : ℝ) • nullKBar ℓ n i else 0) =
        nullComb ℓ n (fun i ↦ if P i then 1 else 0) (fun i ↦ if P i then -(i.1 : ℝ) else 0) := by
    intro P _; rw [← sum_ite_nullComb]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [sub_eq_add_neg]
  have hkbar : (∑ i : Fin n, if j.1 ≤ i.1 then nullKBar ℓ n i else 0) =
      nullComb ℓ n 0 (fun i ↦ if j.1 ≤ i.1 then 1 else 0) := by
    rw [nullComb]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp
  rw [paperNaiveExtWeight_apply, hsub, hsub, hkbar, nullComb_smul, nullComb_smul,
    nullComb_add, nullComb_sub]
  refine nullComb_eq_of _ _ _ _ ?_ ?_
  · ext i; by_cases hi : 1 ≤ i.1 <;> by_cases hij : i < j <;> simp [hi, hij]
  · ext i; by_cases hi : 1 ≤ i.1
    · by_cases hij : i < j
      · have hle : ¬ j ≤ i := not_le_of_gt hij
        simp [hi, hij, hle]; ring
      · have hle : j ≤ i := Fin.not_lt.mp hij
        simp [hi, hij, hle]; ring
    · have hi0 : i.1 = 0 := by omega
      by_cases hj0 : j.1 = 0
      · simp [hi0, hj0]
      · have hij' : i < j := Fin.lt_def.mpr (by omega)
        have hji : ¬ j ≤ i := not_le_of_gt hij'
        simp [hi0, hij', hji]

private lemma lorentzDot_nullComb_extRoot_lorentz {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] (a b : Fin n → ℝ) (k : Fin n) :
    lorentzDot ℓ n (nullComb ℓ n a b) (extRoot D n (.lorentz k)) =
      if k.1 = 0 then -(b 0 + a 0) else b ⟨k.1 - 1, by omega⟩ - b k - a k := by
  by_cases hk : k.1 = 0
  · have hkz : k = 0 := Fin.ext hk; subst hkz; simp
  · rw [extRoot_lorentz_of_pos D n (Nat.pos_of_ne_zero hk)]; simp [hk]; ring

/-- Defining duality `λ_i^{(n)} · α_k^{(n)} = δ_{i,k}` for all `i, k : ExtRootIdx r n`. -/
theorem lorentzDot_extWeight_extRoot {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i k : ExtRootIdx r n) :
    lorentzDot ℓ n (extWeight D n i) (extRoot D n k) = if i = k then 1 else 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have haff_euc : ∀ v : Fin ℓ → ℝ,
      lorentzDot ℓ n (extWeight D n .affine) (embedEuc ℓ n v) = 0 := by
    intro v; rw [extWeight_affine_eq_nullComb, lorentzDot_nullComb_embedEuc]
  cases k with
  | finite b =>
    cases i with
    | finite a =>
      rw [extWeight_finite, lorentzDot_add_left, lorentzDot_smul_left, extRoot_finite, haff_euc]
      simp [D.lambdaFin_dot_alpha a b]
    | affine => rw [extRoot_finite, haff_euc]; simp
    | lorentz j =>
      by_cases hj : j.1 = 0
      · have hj0 : j = 0 := Fin.ext hj; subst hj0; simp
      · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
        rw [extWeight_lorentz_of_pos D n hj1, paperNaiveExtWeight_eq_nullComb]; simp
  | affine =>
    cases i with
    | finite a =>
      rw [extWeight_finite, lorentzDot_add_left, lorentzDot_smul_left, extRoot_affine,
        lorentzDot_sub_right, lorentzDot_sub_right, haff_euc, sub_zero,
        extWeight_affine_eq_nullComb, lorentzDot_nullComb_nullK]
      simp [D.eucDot_lambdaFin_theta]
    | affine =>
      rw [extRoot_affine, lorentzDot_sub_right, haff_euc, sub_zero,
        extWeight_affine_eq_nullComb, lorentzDot_nullComb_nullK]
      simp
    | lorentz j =>
      by_cases hj : j.1 = 0
      · have hj0 : j = 0 := Fin.ext hj; subst hj0; simp
      · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
        rw [extWeight_lorentz_of_pos D n hj1, paperNaiveExtWeight_eq_nullComb]; simp
  | lorentz k =>
    have hk_aff : lorentzDot ℓ n (extWeight D n .affine) (extRoot D n (.lorentz k)) = 0 := by
      rw [extWeight_affine_eq_nullComb, lorentzDot_nullComb_extRoot_lorentz]
      by_cases hk0 : k.1 = 0
      · simp [hk0]
      · have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero hk0
        by_cases hkm : k.1 - 1 = 0
        · simp [hk0, hkm, show (k.1 : ℝ) = 1 by exact_mod_cast show k.1 = 1 by omega]
          field_simp; ring
        · simp [hk0, hkm, Nat.cast_sub hk1]; field_simp; ring
    have hk_euc : ∀ v : Fin ℓ → ℝ,
        lorentzDot ℓ n (embedEuc ℓ n v) (extRoot D n (.lorentz k)) = 0 := by
      intro v; by_cases hk0 : k.1 = 0
      · have hkz : k = 0 := Fin.ext hk0; subst hkz; simp
      · rw [extRoot_lorentz_of_pos D n (Nat.pos_of_ne_zero hk0)]; simp
    cases i with
    | finite a =>
      rw [extWeight_finite, lorentzDot_add_left, lorentzDot_smul_left, hk_aff, hk_euc]; simp
    | affine => rw [hk_aff]; simp
    | lorentz j =>
      by_cases hj0 : j.1 = 0
      · have hjz : j = 0 := Fin.ext hj0; subst hjz
        rw [extWeight_lorentz_zero, nullK_eq_nullComb, nullComb_neg,
          lorentzDot_nullComb_extRoot_lorentz]
        by_cases hk0 : k.1 = 0
        · have hkz : k = 0 := Fin.ext hk0; subst hkz; simp
        · have hne : k ≠ 0 := fun h ↦ hk0 (by rw [h]; rfl)
          simp [hk0, hne, Ne.symm hne]
      · have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
        rw [extWeight_lorentz_of_pos D n hjpos, paperNaiveExtWeight_eq_nullComb,
          lorentzDot_nullComb_extRoot_lorentz]
        by_cases hk0 : k.1 = 0
        · have hkz : k = 0 := Fin.ext hk0; subst hkz
          have hne : j ≠ 0 := fun h ↦ hj0 (by rw [h]; rfl)
          simp [hne]
        · have hkpos : 1 ≤ k.1 := Nat.pos_of_ne_zero hk0
          simp only [hk0, ↓reduceIte, hkpos, ExtRootIdx.lorentz.injEq]
          by_cases hkm : k.1 - 1 = 0
          · have hk1 : k.1 = 1 := by omega
            simp only [hkm, Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, zero_sub]
            by_cases hjk : j = k
            · subst hjk; simp [hk1]; ring
            · have hklt : k < j := by
                change k.1 < j.1; have := Fin.ext_iff.not.mp (Ne.symm hjk); omega
              simp [hjk, hklt, hk1]; field_simp; ring
          · have hkm1 : 1 ≤ k.1 - 1 := Nat.pos_of_ne_zero hkm
            simp only [hkm1, ↓reduceIte, Nat.cast_sub hkpos, Nat.cast_one]
            by_cases hjk : j = k
            · subst hjk
              have h1 : (⟨j.1 - 1, by omega⟩ : Fin n) < j := by change j.1 - 1 < j.1; omega
              simp [h1]; ring
            · by_cases hlt : k < j
              · have hklt : k.1 < j.1 := hlt
                have h1 : (⟨k.1 - 1, by omega⟩ : Fin n) < j := by change k.1 - 1 < j.1; omega
                simp [hjk, hlt, h1]; ring
              · have hkge : j.1 ≤ k.1 := Fin.not_lt.mp hlt
                have hne' : j.1 ≠ k.1 := Fin.ext_iff.not.mp hjk
                have h1 : ¬ (⟨k.1 - 1, by omega⟩ : Fin n) < j := by
                  change ¬ k.1 - 1 < j.1; omega
                simp [hjk, hlt, h1]; ring

private lemma sum_extRoot_lorentz_eq_nullComb {r ℓ n : ℕ} (D : ExtendedRootDatum r ℓ) [NeZero n]
    (c : Fin n → ℝ) :
    (∑ i : Fin n, if 1 ≤ i.1 then c i • extRoot D n (.lorentz i) else 0) =
      nullComb ℓ n
        (fun p ↦ (if h : p.1 + 1 < n then c ⟨p.1 + 1, h⟩ else 0) - (if 1 ≤ p.1 then c p else 0))
        (fun p ↦ -(if 1 ≤ p.1 then c p else 0)) := by
  have hpt : ∀ i : Fin n, (if 1 ≤ i.1 then c i • extRoot D n (.lorentz i) else 0) =
      nullComb ℓ n
        (fun p ↦ if 1 ≤ i.1 then
          (if i.1 = p.1 + 1 then c i else 0) - (if i = p then c i else 0) else 0)
        (fun p ↦ if 1 ≤ i.1 then (if i = p then -c i else 0) else 0) := by
    intro i; by_cases hi : 1 ≤ i.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi)), extRoot_lorentz_of_pos D n hi,
        nullK_eq_nullComb, nullK_eq_nullComb, nullKBar_eq_nullComb, nullComb_add, nullComb_sub,
        nullComb_smul]
      refine nullComb_eq_of _ _ _ _ ?_ ?_ <;> ext p
      · have h1 : (p = ⟨i.1 - 1, by omega⟩) ↔ i.1 = p.1 + 1 := by
          rw [Fin.ext_iff]; dsimp; omega
        simp [hi, h1, eq_comm]; split_ifs <;> ring
      · simp [hi, eq_comm]; split_ifs <;> ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h)), ← nullComb_zero ℓ n]
      refine nullComb_eq_of _ _ _ _ ?_ ?_ <;> ext p <;>
        exact (ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h))).symm
  simp_rw [hpt, sum_nullComb]
  refine nullComb_eq_of _ _ _ _ ?_ ?_ <;> ext p
  · have hsub : (∑ x : Fin n, if 1 ≤ x.1 then
        (if x.1 = p.1 + 1 then c x else 0) - (if x = p then c x else 0) else 0) =
        (∑ x : Fin n, if x.1 = p.1 + 1 then c x else 0) -
          ∑ x : Fin n, if x = p then (if 1 ≤ x.1 then c x else 0) else 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : 1 ≤ x.1
      · simp [hx]
      · simp [hx, show x.1 ≠ p.1 + 1 by omega]
    rw [hsub]; congr 1
    · by_cases hp : p.1 + 1 < n
      · have hs : (∑ x : Fin n, if x.1 = p.1 + 1 then c x else 0) =
            ∑ x : Fin n, if x = (⟨p.1 + 1, hp⟩ : Fin n) then c x else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by simp only [Fin.ext_iff]
        rw [hs, Finset.sum_ite_eq' Finset.univ (⟨p.1 + 1, hp⟩ : Fin n)]; simp [hp]
      · simp only [hp, ↓reduceDIte]
        exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hx ↦
          False.elim (by have := x.isLt; omega)
    · rw [Finset.sum_ite_eq' Finset.univ p]; simp
  · have hs : (∑ x : Fin n, if 1 ≤ x.1 then (if x = p then -c x else 0) else 0) =
        ∑ x : Fin n, if x = p then (if 1 ≤ x.1 then -c x else 0) else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by by_cases hx : 1 ≤ x.1 <;> simp [hx]
    rw [hs, Finset.sum_ite_eq' Finset.univ p]; simp; split_ifs <;> simp

private lemma extWeight_affine_as_roots {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] : extWeight D n .affine = -extRoot D n (.lorentz 0) -
      (((n : ℝ) + 1) / (n : ℝ)) • (extRoot D n .affine + embedEuc ℓ n D.theta) -
      (1 / (n : ℝ)) • ∑ i : Fin n,
        if 1 ≤ i.1 then ((n : ℝ) - (i.1 : ℝ)) • extRoot D n (.lorentz i) else 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [extWeight_affine_eq_nullComb, extRoot_lorentz_zero, neg_neg, extRoot_affine, sub_add_cancel,
    sum_extRoot_lorentz_eq_nullComb, nullK_eq_nullComb, nullKBar_eq_nullComb, nullComb_add,
    nullComb_smul, nullComb_smul, nullComb_sub, nullComb_sub]
  refine nullComb_eq_of _ _ _ _ ?_ ?_ <;> ext p
  · by_cases hp0 : p.1 = 0
    · have hpz : p = 0 := Fin.ext hp0; subst hpz
      by_cases h1n : 1 < n
      · simp [h1n]; field_simp; ring
      · have hn1 : n = 1 := by have := NeZero.pos n; omega
        subst hn1; simp
    · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp0
      have hne : p ≠ 0 := fun h ↦ hp0 (by rw [h]; rfl)
      by_cases hpn : p.1 + 1 < n
      · simp [hp0, hpn, hp1, hne]
      · have hpn_eq : (p.1 : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast show p.1 + 1 = n by have := p.isLt; omega
        have hp_eq : (p.1 : ℝ) = (n : ℝ) - 1 := by linarith
        simp [hp0, hpn, hp1, hne, hp_eq]
  · by_cases hp0 : p.1 = 0
    · have hpz : p = 0 := Fin.ext hp0; subst hpz; simp
    · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp0
      have hne : p ≠ 0 := fun h ↦ hp0 (by rw [h]; rfl)
      simp [hp0, hp1, hne]; field_simp; ring

private lemma paperNaiveExtWeight_as_roots {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] {j : Fin n} (hj : 1 ≤ j.1) : paperNaiveExtWeight D n j =
      (-((n : ℝ) - (j.1 : ℝ)) / (n : ℝ)) • (extRoot D n .affine + embedEuc ℓ n D.theta) +
        ∑ i : Fin n, if 1 ≤ i.1 then
          (if i < j then ((n : ℝ) - (j.1 : ℝ)) * (i.1 : ℝ) / (n : ℝ)
           else (j.1 : ℝ) * ((n : ℝ) - (i.1 : ℝ)) / (n : ℝ)) • extRoot D n (.lorentz i)
        else 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let c : Fin n → ℝ := fun i ↦ if i < j then ((n : ℝ) - (j.1 : ℝ)) * (i.1 : ℝ) / (n : ℝ)
    else (j.1 : ℝ) * ((n : ℝ) - (i.1 : ℝ)) / (n : ℝ)
  change _ = _ + ∑ i : Fin n, if 1 ≤ i.1 then c i • extRoot D n (.lorentz i) else 0
  rw [paperNaiveExtWeight_eq_nullComb, extRoot_affine, sub_add_cancel,
    sum_extRoot_lorentz_eq_nullComb, nullK_eq_nullComb, nullComb_smul, nullComb_add]
  refine nullComb_eq_of _ _ _ _ ?_ ?_ <;> ext p
  · by_cases hp0 : p.1 = 0
    · have hpz : p = 0 := Fin.ext hp0; subst hpz
      have h1lt : 1 < n := by have := j.isLt; omega
      by_cases hj1 : (⟨1, h1lt⟩ : Fin n) < j
      · simp [c, h1lt, hj1]; field_simp; ring
      · have hj' : j.1 = 1 := by have : ¬ 1 < j.1 := hj1; omega
        simp [c, h1lt, hj1, hj']; field_simp; ring
    · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp0
      have hne0 : p ≠ 0 := fun h ↦ hp0 (by rw [h]; rfl)
      by_cases hpn : p.1 + 1 < n
      · by_cases hp1j : (⟨p.1 + 1, hpn⟩ : Fin n) < j
        · have hpj : p < j := by change p.1 < j.1; have : p.1 + 1 < j.1 := hp1j; omega
          simp [c, hp1, hne0, hpn, hp1j, hpj]; field_simp; ring
        · by_cases hpj : p < j
          · have hc : (p.1 : ℝ) = (j.1 : ℝ) - 1 := by
              have : p.1 < j.1 := hpj
              have : ¬ p.1 + 1 < j.1 := hp1j
              have hnat : p.1 + 1 = j.1 := by omega
              have hreal : (p.1 : ℝ) + 1 = (j.1 : ℝ) := by exact_mod_cast hnat
              linarith
            simp [c, hp1, hne0, hpn, hp1j, hpj, hc]; field_simp; ring
          · simp [c, hp1, hne0, hpn, hp1j, hpj]; field_simp; ring
      · have hpn_eq : (p.1 : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast show p.1 + 1 = n by have := p.isLt; omega
        have hp_eq : (p.1 : ℝ) = (n : ℝ) - 1 := by linarith
        have hpj : ¬ p < j := by change ¬ p.1 < j.1; have := j.isLt; omega
        simp [c, hp1, hne0, hpn, hpj, hp_eq]; field_simp
  · by_cases hp0 : p.1 = 0
    · simp [hp0]
    · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp0
      by_cases hpj : p < j <;> simp [c, hp1, hpj] <;> field_simp <;> ring

/-- Every extended fundamental weight lies in the `ℝ`-span of the extended simple roots
whenever `λ_i^f ∈ span(α_1, …, α_r)`. -/
theorem extWeight_mem_span_extRoot {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (hspan : ∀ i : Fin r, D.lambdaFin i ∈ Submodule.span ℝ (Set.range D.alpha))
    (i : ExtRootIdx r n) : extWeight D n i ∈ Submodule.span ℝ (Set.range (extRoot D n)) := by
  let S := Submodule.span ℝ (Set.range (extRoot D n))
  have hroot : ∀ k : ExtRootIdx r n, extRoot D n k ∈ S := fun k ↦ Submodule.subset_span ⟨k, rfl⟩
  have heuc : ∀ {v : Fin ℓ → ℝ},
      v ∈ Submodule.span ℝ (Set.range D.alpha) → embedEuc ℓ n v ∈ S := by
    intro v hv; have hmap := Submodule.mem_map_of_mem (f := embedEuc ℓ n) hv
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    refine Submodule.span_le.mpr ?_ hmap; rintro _ ⟨a, rfl⟩
    change embedEuc ℓ n (D.alpha a) ∈ S; rw [← extRoot_finite]; exact hroot (.finite a)
  have htheta : embedEuc ℓ n D.theta ∈ S := by
    rw [ExtendedRootDatum.theta_def, map_sum]; refine S.sum_mem fun a _ ↦ ?_
    rw [map_smul]; exact S.smul_mem _ (by simpa using hroot (.finite a))
  have haff : extWeight D n .affine ∈ S := by
    rw [extWeight_affine_as_roots]
    refine S.sub_mem (S.sub_mem (S.neg_mem (hroot (.lorentz 0)))
      (S.smul_mem _ (S.add_mem (hroot .affine) htheta))) (S.smul_mem _ (S.sum_mem fun k _ ↦ ?_))
    split_ifs <;> [exact S.smul_mem _ (hroot (.lorentz k)); exact S.zero_mem]
  cases i with
  | affine => exact haff
  | finite a => rw [extWeight_finite]; exact S.add_mem (heuc (hspan a)) (S.smul_mem _ haff)
  | lorentz j =>
    by_cases hj : j.1 = 0
    · have hj0 : j = 0 := Fin.ext hj; subst hj0; rw [extWeight_lorentz_zero]
      rw [show nullK ℓ n 0 = extRoot D n .affine + embedEuc ℓ n D.theta by simp]
      exact S.neg_mem (S.add_mem (hroot .affine) htheta)
    · have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
      rw [extWeight_lorentz_of_pos D n hjpos, paperNaiveExtWeight_as_roots D n hjpos]
      refine S.add_mem (S.smul_mem _ (S.add_mem (hroot .affine) htheta))
        (S.sum_mem fun k _ ↦ ?_)
      by_cases hk : 1 ≤ k.1 <;> simp only [hk, ↓reduceIte]
      · exact S.smul_mem _ (hroot (.lorentz k))
      · exact S.zero_mem

/-- Inverse-Cartan-matrix expansion `λ_i^{(n)} = ∑_k (λ_i^{(n)} · λ_k^{(n)}) α_k^{(n)}`. -/
theorem extWeight_eq_sum_extRoot {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (hspan : ∀ i : Fin r, D.lambdaFin i ∈ Submodule.span ℝ (Set.range D.alpha))
    (i : ExtRootIdx r n) : extWeight D n i = ∑ k : ExtRootIdx r n,
      lorentzDot ℓ n (extWeight D n i) (extWeight D n k) • extRoot D n k := by
  have hm := extWeight_mem_span_extRoot D n hspan i
  rw [Submodule.mem_span_range_iff_exists_fun] at hm; rcases hm with ⟨c, hc⟩; rw [← hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; rw [lorentzDot_sum_left]
  have hs : (∑ m : ExtRootIdx r n, lorentzDot ℓ n (c m • extRoot D n m) (extWeight D n k)) =
      ∑ m : ExtRootIdx r n, if m = k then c m else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [lorentzDot_smul_left, lorentzDot_comm, lorentzDot_extWeight_extRoot]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  rw [hs, Finset.sum_ite_eq' Finset.univ k]; simp

/-- Matrix inverse identity `(λ_i · λ_k) (α_k · α_m) = δ_{im}`. -/
theorem extWeight_gram_mul_cartan {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (hspan : ∀ i : Fin r, D.lambdaFin i ∈ Submodule.span ℝ (Set.range D.alpha))
    (i m : ExtRootIdx r n) : ∑ k : ExtRootIdx r n,
      lorentzDot ℓ n (extWeight D n i) (extWeight D n k) * extCartanMatrix D n k m =
        if i = m then 1 else 0 := by
  have h := congrArg (fun v ↦ lorentzDot ℓ n v (extRoot D n m))
    (extWeight_eq_sum_extRoot D n hspan i)
  rw [lorentzDot_extWeight_extRoot, lorentzDot_sum_left] at h; rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [lorentzDot_smul_left, extCartanMatrix_apply]

/-- Action of `σ_i` on fundamental weight `λ_j^{(n)}`. -/
theorem extWeylRefl_extWeight {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (i j : ExtRootIdx r n) : extWeylRefl D n i (extWeight D n j) =
      extWeight D n j - (if j = i then (1 : ℝ) else 0) • extRoot D n i := by
  rw [extWeylRefl_apply, lorentzDot_comm, lorentzDot_extWeight_extRoot]

/-- Non-commutativity of adjacent extended simple reflections (`σ_0` and `σ_{-1}`). -/
theorem extWeylRefl_noncomm {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    extWeylRefl D n .affine (extWeylRefl D n (.lorentz 0) (extRoot D n .affine)) ≠
      extWeylRefl D n (.lorentz 0) (extWeylRefl D n .affine (extRoot D n .affine)) := by
  have h1 : extWeylRefl D n .affine (extWeylRefl D n (.lorentz 0) (extRoot D n .affine)) =
      extRoot D n (.lorentz 0) := by
    rw [extWeylRefl_apply_extRoot, extCartanMatrix_comm, extCartanMatrix_affine_lorentz_zero,
      neg_one_smul, sub_neg_eq_add, map_add, extWeylRefl_apply_extRoot,
      extWeylRefl_apply_extRoot, extCartanMatrix_diag, extCartanMatrix_affine_lorentz_zero]
    module
  have h2 : extWeylRefl D n (.lorentz 0) (extWeylRefl D n .affine (extRoot D n .affine)) =
      -extRoot D n .affine - extRoot D n (.lorentz 0) := by
    rw [extWeylRefl_apply_extRoot, extCartanMatrix_diag, map_sub, map_smul,
      extWeylRefl_apply_extRoot, extCartanMatrix_comm, extCartanMatrix_affine_lorentz_zero]
    module
  rw [h1, h2]; intro heq
  have hdot := congrArg (fun v ↦ lorentzDot ℓ n v (extRoot D n (.lorentz 0))) heq
  have h20 : lorentzDot ℓ n (extRoot D n (.lorentz 0)) (extRoot D n (.lorentz 0)) = 2 := by
    rw [← extCartanMatrix_apply]; exact extCartanMatrix_diag D n (.lorentz 0)
  have haff0 : lorentzDot ℓ n (extRoot D n .affine) (extRoot D n (.lorentz 0)) = -1 := by
    rw [← extCartanMatrix_apply]; exact extCartanMatrix_affine_lorentz_zero D n
  simp only [lorentzDot_sub_left, lorentzDot_neg_left, h20, haff0] at hdot; norm_num at hdot

/-! ### 3. Extended Weyl Vector and Freudenthal--de Vries Strange Formula -/

/-- The `n`-extended Weyl vector `ρ^{(n)} = ∑_j λ_j^{(n)}`. -/
noncomputable def extWeylVec {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    Fin (ℓ + 2 * n) → ℝ := ∑ j : ExtRootIdx r n, extWeight D n j
theorem extWeylVec_def {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    extWeylVec D n = ∑ j : ExtRootIdx r n, extWeight D n j := by rw [extWeylVec]

private lemma sum_range_id_real (n : ℕ) :
    ∑ m ∈ Finset.range n, (m : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
private lemma sum_range_sq_real (n : ℕ) :
    ∑ m ∈ Finset.range n, (m : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
private lemma sum_range_cube_real (n : ℕ) :
    ∑ m ∈ Finset.range n, (m : ℝ) ^ 3 = ((n : ℝ) * ((n : ℝ) - 1) / 2) ^ 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
private lemma sum_fin_id_real (n : ℕ) :
    ∑ j : Fin n, (j.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ (m : ℝ))]; exact sum_range_id_real n
private lemma sum_fin_gt_count (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, (if i.1 < j.1 then (1 : ℝ) else 0) = (n : ℝ) - 1 - (i.1 : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if i.1 < m then (1 : ℝ) else 0)]
  have hsub : ∀ k : ℕ, i.1 < k →
      (∑ m ∈ Finset.range k, if i.1 < m then (1 : ℝ) else 0) = (k : ℝ) - 1 - (i.1 : ℝ) := by
    intro k hk; induction k with
    | zero => omega
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases hm : i.1 < m
      · rw [ih hm, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm))]; push_cast; ring
      · have heq : m = i.1 := by omega
        have hz : (∑ x ∈ Finset.range m, if i.1 < x then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            rw [Finset.mem_range] at hx; simp [show ¬ i.1 < x by omega]
        rw [hz, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h)), heq]; push_cast; ring
  exact hsub n i.isLt
private lemma sum_fin_le_id (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, (if j.1 ≤ i.1 then (j.1 : ℝ) else 0) = (i.1 : ℝ) * ((i.1 : ℝ) + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m ≤ i.1 then (m : ℝ) else 0)]
  have h1 : (∑ m ∈ Finset.range n, if m ≤ i.1 then (m : ℝ) else 0) =
      ∑ m ∈ (Finset.range n).filter (· ≤ i.1), (m : ℝ) := (Finset.sum_filter _ _).symm
  have heq : (Finset.range n).filter (· ≤ i.1) = Finset.range (i.1 + 1) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; have := i.isLt; omega
  rw [h1, heq, sum_range_id_real, Nat.cast_add, Nat.cast_one]; ring

private lemma weylRHS_eq_nullComb {ℓ n : ℕ} [NeZero n] (c₀ d₀ : ℝ) (a b : Fin n → ℝ) :
    d₀ • nullKBar ℓ n 0 - c₀ • nullK ℓ n 0 +
      (∑ i : Fin n, if 1 ≤ i.1 then a i • nullK ℓ n i + b i • nullKBar ℓ n i else 0) =
      nullComb ℓ n (fun i ↦ if i.1 = 0 then -c₀ else a i)
        (fun i ↦ if i.1 = 0 then d₀ else b i) := by
  rw [sum_ite_nullComb, nullKBar_eq_nullComb, nullK_eq_nullComb, nullComb_smul, nullComb_smul,
    nullComb_sub, nullComb_add]
  refine nullComb_eq_of _ _ _ _ ?_ ?_ <;>
    (ext i; by_cases hi : i.1 = 0
     · have hiz : i = 0 := Fin.ext hi; subst hiz; simp
     · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi
       have hne : i ≠ 0 := fun h ↦ hi (by rw [h]; rfl)
       simp [hi, hi1, hne])

/-- Explicit null-basis expansion of the `n`-extended Weyl vector `ρ^{(n)}`. -/
theorem extWeylVec_eq {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    extWeylVec D n = embedEuc ℓ n D.rhoFin + (D.h : ℝ) • nullKBar ℓ n 0 -
      (1 + (D.h : ℝ)) • nullK ℓ n 0 + ∑ i : Fin n, if 1 ≤ i.1 then
        ((D.h : ℝ) / (n : ℝ) + ((n : ℝ) - 1 - 2 * (i.1 : ℝ)) / 2) • nullK ℓ n i +
          (((n : ℝ) - (i.1 : ℝ)) * (2 * (D.h : ℝ) - (n : ℝ) * (i.1 : ℝ)) /
            (2 * (n : ℝ))) • nullKBar ℓ n i else 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum_kac : (∑ i : Fin r, (D.kacLabel i : ℝ)) + 1 = (D.h : ℝ) := by
    exact_mod_cast D.kacLabel_sum
  have hlor : (∑ j : Fin n, extWeight D n (.lorentz j)) = nullComb ℓ n
      (fun p ↦ if p.1 = 0 then -1 else ((n : ℝ) - 1 - 2 * (p.1 : ℝ)) / 2)
      (fun p ↦ if p.1 = 0 then 0 else -((p.1 : ℝ) * ((n : ℝ) - (p.1 : ℝ)) / 2)) := by
    have hpt : ∀ j : Fin n, extWeight D n (.lorentz j) = nullComb ℓ n
        (fun p ↦ (if j.1 = 0 ∧ p.1 = 0 then -1 else 0) +
          (if 1 ≤ p.1 then -(j.1 : ℝ) / (n : ℝ) + (if p < j then 1 else 0) else 0))
        (fun p ↦ if 1 ≤ p.1 then
          (j.1 : ℝ) * (p.1 : ℝ) / (n : ℝ) - (if p < j then (p.1 : ℝ) else (j.1 : ℝ)) else 0) := by
      intro j; by_cases hj : j.1 = 0
      · have hj0 : j = 0 := Fin.ext hj; subst hj0
        rw [extWeight_lorentz_zero, nullK_eq_nullComb, nullComb_neg]
        refine nullComb_eq_of _ _ _ _ ?_ ?_ <;>
          (ext p; by_cases hp : p.1 = 0
           · have hpz : p = 0 := Fin.ext hp; subst hpz; simp
           · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp
             have hne : p ≠ 0 := fun h ↦ hp (by rw [h]; rfl)
             simp [hp, hp1, hne])
      · rw [extWeight_lorentz_of_pos D n (Nat.pos_of_ne_zero hj), paperNaiveExtWeight_eq_nullComb]
        refine nullComb_eq_of _ _ _ _ ?_ rfl; ext p; simp [hj]
    simp_rw [hpt, sum_nullComb]
    refine nullComb_eq_of _ _ _ _ ?_ ?_ <;> ext p
    · by_cases hp : p.1 = 0
      · have hpz : p = 0 := Fin.ext hp; subst hpz
        simp [Finset.sum_ite_eq']
      · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp
        simp only [hp, hp1, and_false, ↓reduceIte, zero_add, Finset.sum_add_distrib,
          ← Finset.sum_div, Finset.sum_neg_distrib, sum_fin_id_real, Fin.lt_def, sum_fin_gt_count]
        field_simp; ring
    · by_cases hp : p.1 = 0
      · simp [hp]
      · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp
        simp only [hp, hp1, ↓reduceIte, Finset.sum_sub_distrib, ← Finset.sum_div,
          ← Finset.sum_mul, sum_fin_id_real, Fin.lt_def]
        have s2 : (∑ j : Fin n, if p.1 < j.1 then (p.1 : ℝ) else (j.1 : ℝ)) =
            (p.1 : ℝ) * ((n : ℝ) - 1 - (p.1 : ℝ)) + (p.1 : ℝ) * ((p.1 : ℝ) + 1) / 2 := by
          have hs : (∑ j : Fin n, if p.1 < j.1 then (p.1 : ℝ) else (j.1 : ℝ)) =
              (p.1 : ℝ) * (∑ j : Fin n, if p.1 < j.1 then (1 : ℝ) else 0) +
                ∑ j : Fin n, if j.1 ≤ p.1 then (j.1 : ℝ) else 0 := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases h : p.1 < j.1
            · simp [h, show ¬ j.1 ≤ p.1 by omega]
            · simp [h, show j.1 ≤ p.1 by omega]
          rw [hs, sum_fin_gt_count, sum_fin_le_id]
        rw [s2]; field_simp; ring
  rw [extWeylVec_def, sum_extRootIdx]
  simp only [extWeight_finite, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [← map_sum, ← ExtendedRootDatum.rhoFin_def, add_assoc (embedEuc ℓ n D.rhoFin),
    show (∑ x : Fin r, (D.kacLabel x : ℝ)) • extWeight D n .affine + extWeight D n .affine =
      (D.h : ℝ) • extWeight D n .affine by
      nth_rw 2 [← one_smul ℝ (extWeight D n .affine)]
      rw [← add_smul, hsum_kac],
    add_assoc (embedEuc ℓ n D.rhoFin), hlor,
    extWeight_affine_eq_nullComb, nullComb_smul, nullComb_add, add_sub_assoc,
    add_assoc (embedEuc ℓ n D.rhoFin), weylRHS_eq_nullComb]
  congr 1; refine nullComb_eq_of _ _ _ _ ?_ ?_
  · ext i; by_cases hi : i.1 = 0
    · have hiz : i = 0 := Fin.ext hi; subst hiz; simp
    · have hne : i ≠ 0 := fun h ↦ hi (by rw [h]; rfl)
      simp [hi, hne, div_eq_mul_inv]
  · ext i; by_cases hi : i.1 = 0
    · have hiz : i = 0 := Fin.ext hi; subst hiz; simp
    · simp only [hi, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp; ring

/-- Rational expression in `n` appearing in the extended Freudenthal--de Vries formula. -/
noncomputable def freudenthalDeVriesExpr (h r : ℕ) (n : ℝ) : ℝ :=
  ((h : ℝ) * ((h : ℝ) + 1) * (r : ℝ) + n * (n ^ 2 - 1)) / 12 -
    (h : ℝ) * ((h : ℝ) + n) * (1 + n) / n
@[simp] theorem freudenthalDeVriesExpr_apply (h r : ℕ) (n : ℝ) :
    freudenthalDeVriesExpr h r n = ((h : ℝ) * ((h : ℝ) + 1) * (r : ℝ) + n * (n ^ 2 - 1)) / 12 -
      (h : ℝ) * ((h : ℝ) + n) * (1 + n) / n := by rw [freudenthalDeVriesExpr]

private lemma sum_fin_ge_one_eq_range_sub (n : ℕ) [NeZero n] (f : ℕ → ℝ) :
    (∑ i : Fin n, if 1 ≤ i.1 then f i.1 else 0) = (∑ m ∈ Finset.range n, f m) - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if 1 ≤ m then f m else 0)]
  have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos n)).symm
  nth_rw 1 [hn]; nth_rw 2 [hn]; rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hc : (∑ k ∈ Finset.range (n - 1), if 1 ≤ k + 1 then f (k + 1) else 0) =
      ∑ k ∈ Finset.range (n - 1), f (k + 1) := Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hc]; simp

/-- The `n`-extended Freudenthal--de Vries strange formula `ρ^{(n)} · ρ^{(n)}`. -/
theorem extWeylVec_dot_self {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    lorentzDot ℓ n (extWeylVec D n) (extWeylVec D n) = freudenthalDeVriesExpr D.h r n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let a : ℝ → ℝ := fun x ↦ (D.h : ℝ) / (n : ℝ) + ((n : ℝ) - 1 - 2 * x) / 2
  let b : ℝ → ℝ := fun x ↦ ((n : ℝ) - x) * (2 * (D.h : ℝ) - (n : ℝ) * x) / (2 * (n : ℝ))
  let A : Fin n → ℝ := fun i ↦ if i.1 = 0 then -(1 + (D.h : ℝ)) else a (i.1 : ℝ)
  let B : Fin n → ℝ := fun i ↦ if i.1 = 0 then (D.h : ℝ) else b (i.1 : ℝ)
  have hweyl : extWeylVec D n = embedEuc ℓ n D.rhoFin + nullComb ℓ n A B := by
    rw [extWeylVec_eq, add_sub_assoc, add_assoc (embedEuc ℓ n D.rhoFin),
      weylRHS_eq_nullComb (1 + (D.h : ℝ)) (D.h : ℝ)]
  rw [hweyl, lorentzDot_add_left, lorentzDot_add_right, lorentzDot_add_right,
    lorentzDot_eq_euclidean, ExtendedRootDatum.eucDot_rhoFin_rhoFin,
    lorentzDot_embedEuc_nullComb, lorentzDot_nullComb_embedEuc, lorentzDot_nullComb_nullComb]
  have hsum : (∑ i : Fin n, (A i * B i + B i * A i)) =
      ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) / 12 -
        (D.h : ℝ) * ((D.h : ℝ) + (n : ℝ)) * (1 + (n : ℝ)) / (n : ℝ) := by
    have hcongr : (∑ i : Fin n, (A i * B i + B i * A i)) =
        (∑ i : Fin n, if i.1 = 0 then -2 * (1 + (D.h : ℝ)) * (D.h : ℝ) else 0) +
          ∑ i : Fin n, if 1 ≤ i.1 then 2 * a (i.1 : ℝ) * b (i.1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 = 0
      · have hiz : i = 0 := Fin.ext hi; subst hiz
        simp [A, B]; ring
      · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi
        simp only [A, B, hi, hi1, ↓reduceIte]; ring
    have hzero : (∑ i : Fin n, if i.1 = 0 then -2 * (1 + (D.h : ℝ)) * (D.h : ℝ) else 0) =
        -2 * (1 + (D.h : ℝ)) * (D.h : ℝ) := by
      have : (∑ i : Fin n, if i.1 = 0 then -2 * (1 + (D.h : ℝ)) * (D.h : ℝ) else 0) =
          ∑ i : Fin n, if i = 0 then -2 * (1 + (D.h : ℝ)) * (D.h : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.val_eq_zero_iff]
      rw [this, Finset.sum_ite_eq' Finset.univ 0]; simp
    have hpos : (∑ i : Fin n, if 1 ≤ i.1 then 2 * a (i.1 : ℝ) * b (i.1 : ℝ) else 0) =
        ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) / 12 -
          (D.h : ℝ) * ((D.h : ℝ) + (n : ℝ)) * (1 + (n : ℝ)) / (n : ℝ) +
          2 * (D.h : ℝ) * (1 + (D.h : ℝ)) := by
      rw [sum_fin_ge_one_eq_range_sub n (fun m ↦ 2 * a (m : ℝ) * b (m : ℝ))]
      let A₀ : ℝ := 2 * (D.h : ℝ) + (n : ℝ) ^ 2 - (n : ℝ)
      let A₁ : ℝ := -2 * (n : ℝ)
      let B₀ : ℝ := 2 * (D.h : ℝ) * (n : ℝ)
      let B₁ : ℝ := -((n : ℝ) ^ 2 + 2 * (D.h : ℝ))
      let B₂ : ℝ := (n : ℝ)
      have hpoly : ∀ m : ℕ, 2 * a (m : ℝ) * b (m : ℝ) =
          A₀ * B₀ / (2 * (n : ℝ) ^ 2) * 1 + (A₀ * B₁ + A₁ * B₀) / (2 * (n : ℝ) ^ 2) * (m : ℝ) +
            (A₀ * B₂ + A₁ * B₁) / (2 * (n : ℝ) ^ 2) * (m : ℝ) ^ 2 +
            (A₁ * B₂) / (2 * (n : ℝ) ^ 2) * (m : ℝ) ^ 3 := by
        intro m; dsimp [a, b, A₀, A₁, B₀, B₁, B₂]; field_simp; ring
      simp_rw [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, sum_range_id_real, sum_range_sq_real,
        sum_range_cube_real]
      dsimp [a, b, A₀, A₁, B₀, B₁, B₂]; field_simp; ring
    rw [hcongr, hzero, hpos]; ring
  rw [hsum, freudenthalDeVriesExpr_apply]; ring

/-- Specialization of the rational strange formula expression at `n = -1`. -/
theorem freudenthalDeVries_neg_one_spec (h r : ℕ) :
    freudenthalDeVriesExpr h r (-1) = ((h : ℝ) * ((h : ℝ) + 1) * (r : ℝ)) / 12 := by
  simp [freudenthalDeVriesExpr]

/-! ### 4. Concrete Strange-Formula Evaluations (`A₂^{(2)}`, `E₁₀ = E₈^{(1)}`, `E₁₁ = E₈^{(2)}`) -/

/-- Doubly extended `A₂` strange formula evaluation: `ρ^{(2)} · ρ^{(2)} = -20`. -/
theorem a2RootDatum_strange_two :
    lorentzDot 3 2 (extWeylVec a2RootDatum 2) (extWeylVec a2RootDatum 2) = -20 := by
  rw [extWeylVec_dot_self]; simp [freudenthalDeVriesExpr]; norm_num

/-- Strange formula for `E₁₀ = E₈^{(1)}`: `ρ^{(1)} · ρ^{(1)} = -1240`. -/
theorem e8RootDatum_strange_one :
    lorentzDot 8 1 (extWeylVec e8RootDatum 1) (extWeylVec e8RootDatum 1) = -1240 := by
  rw [extWeylVec_dot_self]; simp [freudenthalDeVriesExpr]; norm_num

/-- Strange formula for `E₁₁ = E₈^{(2)}`: `ρ^{(2)} · ρ^{(2)} = -1639 / 2`. -/
theorem e8RootDatum_strange_two :
    lorentzDot 8 2 (extWeylVec e8RootDatum 2) (extWeylVec e8RootDatum 2) = -1639 / 2 := by
  rw [extWeylVec_dot_self]; simp [freudenthalDeVriesExpr]; norm_num

end Papers.arxiv_2409_19161
