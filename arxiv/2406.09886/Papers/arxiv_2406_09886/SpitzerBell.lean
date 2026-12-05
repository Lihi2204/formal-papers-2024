module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bell Polynomial Identities and Spitzer's Fluctuation Identities

Formalization of the Bell polynomial identities and Spitzer's random-walk fluctuation identities
from Section 2.2.1 (lines 673–731) of Aurzada–Döring–Pitters (`arXiv:2406.09886`), under standard
Lean axioms:

- `goodPermCountNonneg`, `goodPermCountPos`, `goodPermCountNonneg_eq_sum_finpartition`,
  `goodPermCountPos_eq_sum_finpartition`: deterministic Bohnenblust–Spitzer permutation-partition
  identities (weak `≥ 0` and strict `> 0`) via Wiener–Hopf formal power series factorization.
- `spitzer_survival_partition_nonneg`, `spitzer_survival_partition_pos`: Corollary 3
  (`cor:survival_probabilities` / `eq:survival_probability`) for i.i.d. real-valued random walks.
- `partialBellPoly`, `completeBellPoly`, `partialBellPoly_eq_ordBellPoly`, `bell_powerSeries_eq`,
  `summable_completeBellPoly_div_factorial`, `bell_generating_function`: partial and complete
  exponential Bell polynomials, bridge to `ordBellPoly`, and `eq:bell_generating_function`.
- `spitzer_generating_function_nonneg`, `spitzer_generating_function_pos`: Corollary 2, Spitzer's
  generating function identity (`eq:Spitzer`), for `|t| < 1`.
- `exists_goodPermCount_witness`, `exists_iid_rademacher_spitzer_witness`,
  `exists_bell_generating_function_witness`: concrete non-vacuity witnesses.

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal PowerSeries

namespace Papers.arxiv_2406_09886

/-! ### Finite-partition block-extraction identity -/

private lemma parts_restrict_sdiff {α : Type*} [DecidableEq α] {s B : Finset α}
    (ρ : Finpartition s) (hB : B ∈ ρ.parts) :
    (ρ.restrict (sdiff_subset (s := s) (t := B))).parts = ρ.parts.erase B := by
  ext C; simp only [Finpartition.parts_restrict, mem_erase, mem_image, bot_eq_empty]
  have hsub : ∀ {D}, D ∈ ρ.parts → D ≠ B → D ∩ (s \ B) = D := fun hD hDB ↦ inter_eq_left.mpr
    fun x hx ↦ mem_sdiff.mpr ⟨ρ.le hD hx, disjoint_left.mp (ρ.disjoint hD hB hDB) hx⟩
  refine ⟨?_, fun ⟨hCB, hC⟩ ↦ ⟨ρ.ne_empty hC, C, hC, hsub hC hCB⟩⟩
  rintro ⟨hCne, D, hD, rfl⟩; rcases eq_or_ne D B with rfl | hDB
  · exact absurd (by ext x; simp : D ∩ (s \ D) = ∅) hCne
  · simpa [hsub hD hDB] using And.intro hDB hD

private lemma sum_finpartition_parts_eq {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (F : Finset α → Finset (Finset α) → M) :
    (∑ ρ : Finpartition s, ∑ B ∈ ρ.parts, F B (ρ.parts.erase B)) =
      ∑ B ∈ s.powerset.filter Finset.Nonempty, ∑ ρ' : Finpartition (s \ B), F B ρ'.parts := by
  let extP : ∀ (B : {B ∈ s.powerset | B.Nonempty}), Finpartition (s \ B.1) → Finpartition s :=
    fun ⟨_, hB⟩ ρ' ↦ ρ'.extend (mem_filter.mp hB).2.ne_empty disjoint_sdiff_self_left
      (sdiff_union_of_subset (mem_powerset.mp (mem_filter.mp hB).1))
  let e : (Σ ρ : Finpartition s, {B : Finset α // B ∈ ρ.parts}) ≃
      (Σ B : {B ∈ s.powerset | B.Nonempty}, Finpartition (s \ B.1)) :=
    ⟨fun ⟨ρ, ⟨B, hB⟩⟩ ↦ ⟨⟨B, mem_filter.mpr ⟨mem_powerset.mpr (ρ.le hB),
        ρ.nonempty_of_mem_parts hB⟩⟩, ρ.restrict sdiff_subset⟩,
      fun ⟨B, ρ'⟩ ↦ ⟨extP B ρ', ⟨B.1, mem_insert_self _ _⟩⟩,
      fun ⟨ρ, ⟨B, hB⟩⟩ ↦ by
        have hρ : extP ⟨B, mem_filter.mpr ⟨mem_powerset.mpr (ρ.le hB),
            ρ.nonempty_of_mem_parts hB⟩⟩ (ρ.restrict sdiff_subset) = ρ := by
          ext C; change C ∈ insert B (ρ.restrict sdiff_subset).parts ↔ C ∈ ρ.parts
          rw [parts_restrict_sdiff ρ hB, insert_erase hB]
        exact Sigma.ext hρ ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hρ])).mpr rfl),
      fun ⟨⟨B, hB⟩, ρ'⟩ ↦ Sigma.ext rfl (heq_of_eq <| by
        have hnot : B ∉ ρ'.parts := fun h ↦
          let ⟨x, hx⟩ := (mem_filter.mp hB).2; (mem_sdiff.mp (ρ'.le h hx)).2 hx
        ext C; simpa [extP, Finpartition.extend_parts, erase_insert hnot] using
          congrArg (C ∈ ·) (parts_restrict_sdiff (extP ⟨B, hB⟩ ρ') (mem_insert_self _ _)))⟩
  rw [show (∑ ρ : Finpartition s, ∑ B ∈ ρ.parts, F B (ρ.parts.erase B)) =
      ∑ q : (Σ ρ : Finpartition s, {B : Finset α // B ∈ ρ.parts}),
        F q.2.1 (q.1.parts.erase q.2.1) by
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun ρ _ ↦ (sum_coe_sort ρ.parts fun B ↦ F B (ρ.parts.erase B)).symm,
    Fintype.sum_equiv e _ (fun p ↦ F p.1.1 p.2.parts) fun ⟨ρ, ⟨B, hB⟩⟩ ↦ by
      dsimp only [e, Equiv.coe_fn_mk]; rw [parts_restrict_sdiff ρ hB], Fintype.sum_sigma]
  exact sum_coe_sort _ (fun B ↦ ∑ ρ' : Finpartition (s \ B), F B ρ'.parts)

/-! ### Deterministic Bohnenblust–Spitzer permutation-partition identity -/

section WienerHopfAlgebra
open PowerSeries

variable {R : Type*} [CommRing R]

private noncomputable def halfProj (P : ℝ → Prop) [DecidablePred P] :
    AddMonoidAlgebra R ℝ →ₗ[R] AddMonoidAlgebra R ℝ where
  toFun f := AddMonoidAlgebra.ofCoeff (f.coeff.filter P)
  map_add' f g := by ext a; simp [Finsupp.filter_apply]
  map_smul' r f := by ext a; simp [Finsupp.filter_apply]

private lemma halfProj_apply (P : ℝ → Prop) [DecidablePred P] (f : AddMonoidAlgebra R ℝ)
    (a : ℝ) : (halfProj P f).coeff a = if P a then f.coeff a else 0 := by
  simp [halfProj, Finsupp.filter_apply]

private lemma halfProj_single (P : ℝ → Prop) [DecidablePred P] (a : ℝ) (c : R) :
    halfProj P (AddMonoidAlgebra.single a c) = if P a then AddMonoidAlgebra.single a c else 0 := by
  ext b; rw [halfProj_apply]; by_cases hba : b = a <;> [subst hba; skip] <;> split_ifs <;> simp_all

private lemma halfProj_mul_of_mem {P : ℝ → Prop} [DecidablePred P]
    (hP : ∀ a b, P a → P b → P (a + b)) {f g : AddMonoidAlgebra R ℝ}
    (hf : halfProj P f = f) (hg : halfProj P g = g) : halfProj P (f * g) = f * g := by
  ext c; rw [halfProj_apply]; split_ifs with hc; · rfl
  symm; rw [AddMonoidAlgebra.coeff_mul]
  refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_; dsimp only; split_ifs with hab
  · by_cases ha : P a
    · have hb : ¬ P b := fun hb ↦ hc (hab ▸ hP a b ha hb)
      simp [show g.coeff b = 0 by simpa [halfProj_apply, hb] using congrArg (·.coeff b) hg.symm]
    · simp [show f.coeff a = 0 by simpa [halfProj_apply, ha] using congrArg (·.coeff a) hf.symm]
  · rfl

private noncomputable def augAlg : AddMonoidAlgebra R ℝ →ₐ[R] R :=
  AddMonoidAlgebra.lift R R ℝ (1 : Multiplicative ℝ →* R)

private noncomputable def survDistP (P : ℝ → Prop) [DecidablePred P]
    (w : AddMonoidAlgebra R ℝ) : ℕ → AddMonoidAlgebra R ℝ
  | 0 => 1
  | n + 1 => halfProj P (w * survDistP P w n)

private lemma coeff_deriv_mul_invOfUnit_proj (π : AddMonoidAlgebra R ℝ →ₗ[R] AddMonoidAlgebra R ℝ)
    (hπ : ∀ f g, π f = f → π g = g → π (f * g) = f * g) {A : PowerSeries (AddMonoidAlgebra R ℝ)}
    (hA : ∀ n : ℕ, 1 ≤ n → π (coeff n A) = coeff n A) (n : ℕ) :
    π (coeff n (derivative A * invOfUnit A 1)) = coeff n (derivative A * invOfUnit A 1) := by
  have hderiv : ∀ m, π (coeff m (derivative A)) = coeff m (derivative A) := fun m ↦ by
    rw [coeff_derivative, show coeff (m + 1) A * ((m : AddMonoidAlgebra R ℝ) + 1) =
        ((m + 1 : ℕ) : R) • coeff (m + 1) A by
        rw [Algebra.smul_def, map_natCast, mul_comm]; norm_cast,
      map_smul, hA (m + 1) (Nat.succ_pos m)]
  have hinv : ∀ m, 1 ≤ m → π (coeff m (invOfUnit A 1)) = coeff m (invOfUnit A 1) := fun m hm ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
      rw [coeff_invOfUnit, ite_eq_right (by omega : m ≠ 0)]
      simp only [Units.val_one, inv_one, neg_mul, one_mul, map_neg]; congr 1; rw [map_sum]
      refine sum_congr rfl fun p hp ↦ ?_; rw [mem_antidiagonal] at hp; split_ifs with hlt
      · rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
        · simp [hp2, coeff_zero_eq_constantCoeff_apply, hA p.1 (by omega)]
        · exact hπ _ _ (hA p.1 (by omega)) (ih p.2 hlt hp2)
      · exact map_zero π
  rw [coeff_mul, map_sum]; refine sum_congr rfl fun p _ ↦ ?_
  rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
  · simp [hp2, coeff_zero_eq_constantCoeff_apply, hderiv p.1]
  · exact hπ _ _ (hderiv p.1) (hinv p.2 hp2)

private lemma mul_augAlg_survDistP_eq_sum {P : ℝ → Prop} [DecidablePred P]
    (hP : ∀ a b, P a → P b → P (a + b)) (hNP : ∀ a b, ¬ P a → ¬ P b → ¬ P (a + b))
    (w : AddMonoidAlgebra R ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (m : R) * augAlg (survDistP P w m) = ∑ p ∈ antidiagonal (m - 1),
      augAlg (halfProj P (w ^ (p.1 + 1))) * augAlg (survDistP P w p.2) := by
  let F : PowerSeries (AddMonoidAlgebra R ℝ) := mk (survDistP P w)
  let H : PowerSeries (AddMonoidAlgebra R ℝ) :=
    1 - X * mk (fun j ↦ halfProj (fun a ↦ ¬ P a) (w * survDistP P w j))
  let Q : PowerSeries (AddMonoidAlgebra R ℝ) := mk (fun j ↦ w ^ j)
  have hPF : (1 - C w * X) * F = H := by
    ext1 j; cases j with
    | zero => simp [F, H, survDistP, coeff_zero_eq_constantCoeff_apply]
    | succ j =>
      have hsum : halfProj P (w * survDistP P w j) +
          halfProj (fun a ↦ ¬ P a) (w * survDistP P w j) = w * survDistP P w j := by
        ext a; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, halfProj_apply]
        split_ifs <;> simp_all
      dsimp only [H]; rw [sub_mul, one_mul, map_sub, coeff_mk, mul_assoc, coeff_C_mul, X_mul,
        coeff_succ_mul_X, coeff_mk, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero j),
        zero_sub, X_mul, coeff_succ_mul_X, coeff_mk, survDistP, eq_neg_iff_add_eq_zero]
      linear_combination hsum
  have hQ_inv : (1 - C w * X) * Q = 1 := by
    ext1 j; cases j with | zero => simp [Q, coeff_zero_eq_constantCoeff_apply] | succ j =>
      rw [sub_mul, one_mul, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero j), coeff_mk,
        mul_assoc, coeff_C_mul, X_mul, coeff_succ_mul_X, coeff_mk, ← pow_succ', sub_self]
  let Finv := invOfUnit F 1; let Hinv := invOfUnit H 1
  have hmul_Finv : Finv * F = 1 :=
    invOfUnit_mul F 1 (by rw [← coeff_zero_eq_constantCoeff_apply]; simp [F, survDistP])
  have hkey : derivative F * Finv - derivative H * Hinv = mk (fun j ↦ w ^ (j + 1)) := by
    have hd := congrArg derivative hPF
    rw [Derivation.leibniz, map_sub, derivative_one, zero_sub, Derivation.leibniz, derivative_C,
      derivative_X] at hd; simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hd
    have hHinv : Q * Finv = Hinv := by
      have h1 : Q * Finv * H = 1 := by rw [← hPF]; linear_combination Finv * F * hQ_inv + hmul_Finv
      rw [← mul_one (Q * Finv), ← mul_invOfUnit H 1 (by simp [H]), ← mul_assoc, h1, one_mul]
    have hQw : Q * C w = mk (fun j ↦ w ^ (j + 1)) := by
      ext1 j; rw [mul_comm, coeff_C_mul, coeff_mk, coeff_mk, ← pow_succ']
    linear_combination (Q * Finv) * hd - (derivative F * Finv) * hQ_inv +
      (C w * Q) * hmul_Finv + derivative H * hHinv + hQw
  have hidem : ∀ (Q' : ℝ → Prop) [DecidablePred Q'] (f : AddMonoidAlgebra R ℝ),
      halfProj Q' (halfProj Q' f) = halfProj Q' f := fun _ _ _ ↦ by
    ext a; simp only [halfProj_apply]; split_ifs <;> rfl
  have hFF := coeff_deriv_mul_invOfUnit_proj (halfProj P) (fun _ _ ↦ halfProj_mul_of_mem hP)
    (A := F) fun j hj ↦ by obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
                           simp [F, survDistP, hidem]
  have hHH := coeff_deriv_mul_invOfUnit_proj (halfProj (fun a ↦ ¬ P a))
    (fun _ _ ↦ halfProj_mul_of_mem hNP) (A := H) fun j hj ↦ by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0); dsimp only [H]
      rw [map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_sub, X_mul, coeff_succ_mul_X,
        coeff_mk, map_neg, hidem]
  have hFderiv_eq : derivative F = mk (fun j ↦ halfProj P (w ^ (j + 1))) * F := by
    rw [← mul_one (derivative F), ← hmul_Finv, ← mul_assoc]; congr 1
    ext1 j; have hj := congrArg (fun s ↦ halfProj P (coeff j s)) hkey
    have hkill : halfProj P (coeff j (derivative H * Hinv)) = 0 := by
      rw [← hHH j]; ext a; simp only [halfProj_apply]; split_ifs <;> simp_all
    rw [map_sub, map_sub, hFF j, hkill, sub_zero, coeff_mk] at hj; rwa [coeff_mk]
  have hcoeff := congrArg (fun s ↦ augAlg (coeff (m - 1) s)) hFderiv_eq
  rw [coeff_derivative, Nat.sub_add_cancel hm, ← Nat.cast_add_one, Nat.sub_add_cancel hm,
    show coeff m F * (m : AddMonoidAlgebra R ℝ) = (m : R) • survDistP P w m by
      rw [coeff_mk, Algebra.smul_def, map_natCast, mul_comm],
    map_smul, smul_eq_mul, coeff_mul, map_sum] at hcoeff
  simpa [F] using hcoeff

end WienerHopfAlgebra

private noncomputable def stepWeight {k : ℕ} (x : Fin k → ℝ) :
    AddMonoidAlgebra (MvPolynomial (Fin k) ℤ) ℝ :=
  ∑ i : Fin k, AddMonoidAlgebra.single (x i) (MvPolynomial.X i)

private lemma survDistP_stepWeight_eq_sum {k : ℕ} (P : ℝ → Prop) [DecidablePred P]
    (x : Fin k → ℝ) (m : ℕ) :
    survDistP P (stepWeight x) m = ∑ f : Fin m → Fin k,
      if (∀ r : Fin m, P (∑ j : Fin m with j ≤ r, x (f j)))
      then AddMonoidAlgebra.single (∑ j : Fin m, x (f j)) (∏ j : Fin m, MvPolynomial.X (f j))
      else 0 := by
  induction m with
  | zero => rw [survDistP, Fintype.sum_unique]; simp [AddMonoidAlgebra.one_def]
  | succ m ih =>
    let e : ((Fin m → Fin k) × Fin k) ≃ (Fin (m + 1) → Fin k) :=
      ⟨fun p ↦ Fin.snoc (α := fun _ ↦ Fin k) p.1 p.2, fun g ↦ (Fin.init g, g (Fin.last m)),
        fun ⟨g, i⟩ ↦ Prod.ext (by ext j; simp [Fin.init_snoc]) (by simp [Fin.snoc_last]),
        Fin.snoc_init_self⟩
    rw [survDistP, mul_comm, ih, stepWeight, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]; dsimp only [e, Equiv.coe_fn_mk]; simp_rw [sum_mul, mul_sum, map_sum]
    refine sum_congr rfl fun g _ ↦ sum_congr rfl fun i _ ↦ ?_
    let f : Fin (m + 1) → Fin k := Fin.snoc (α := fun _ ↦ Fin k) g i
    have hcast : ∀ r : Fin m, (∑ j : Fin (m + 1) with j ≤ r.castSucc, x (f j)) =
        ∑ j : Fin m with j ≤ r, x (g j) := fun r ↦ by
      simp only [sum_filter, Fin.sum_univ_castSucc, Fin.castSucc_le_castSucc_iff,
        (Fin.castSucc_lt_last r).not_ge, ↓reduceIte, add_zero, f, Fin.snoc_castSucc]
    have hsum : ∑ j : Fin (m + 1), x (f j) = (∑ j : Fin m, x (g j)) + x i := by
      rw [Fin.sum_univ_castSucc]; simp [f, Fin.snoc_castSucc, Fin.snoc_last]
    have hiff : (∀ r : Fin (m + 1), P (∑ j : Fin (m + 1) with j ≤ r, x (f j))) ↔
        (∀ r : Fin m, P (∑ j : Fin m with j ≤ r, x (g j))) ∧ P ((∑ j : Fin m, x (g j)) + x i) :=
      ⟨fun h ↦ ⟨fun r ↦ hcast r ▸ h r.castSucc, by simpa [Fin.le_last, hsum] using h (Fin.last m)⟩,
        fun ⟨hg, hl⟩ ↦ Fin.lastCases (by simpa [Fin.le_last, hsum] using hl)
          fun r ↦ (hcast r).symm ▸ hg r⟩
    by_cases hg : ∀ r : Fin m, P (∑ j : Fin m with j ≤ r, x (g j))
    · rw [ite_eq_left hg, AddMonoidAlgebra.single_mul_single, halfProj_single]
      by_cases hl : P ((∑ j : Fin m, x (g j)) + x i) <;>
        simp [hl, hiff, hg, hsum, Fin.prod_univ_castSucc, f, Fin.snoc_castSucc, Fin.snoc_last]
    · rw [ite_eq_right hg, zero_mul, map_zero, ite_eq_right (fun h ↦ hg (hiff.mp h).1)]

private noncomputable def monExp {k : ℕ} (T : Finset (Fin k)) : Fin k →₀ ℕ :=
  ∑ i ∈ T, Finsupp.single i 1

private lemma monExp_apply {k : ℕ} (T : Finset (Fin k)) (i : Fin k) :
    monExp T i = if i ∈ T then 1 else 0 := by
  change (Finsupp.applyAddHom i) (∑ j ∈ T, Finsupp.single j 1) = _
  rw [map_sum]; simp [Finsupp.applyAddHom_apply, Finsupp.single_apply]

private lemma coeff_monExp_mul {k : ℕ} (S : Finset (Fin k)) (p q : MvPolynomial (Fin k) ℤ) :
    (p * q).coeff (monExp S) =
      ∑ B ∈ S.powerset, p.coeff (monExp B) * q.coeff (monExp (S \ B)) := by
  rw [MvPolynomial.coeff_mul]; symm
  refine sum_bij (fun B _ ↦ (monExp B, monExp (S \ B))) (fun B hB ↦ by
      rw [mem_antidiagonal]; ext i; simp only [Finsupp.add_apply, monExp_apply, mem_sdiff]
      by_cases hiB : i ∈ B; · simp [hiB, mem_powerset.mp hB hiB]
      by_cases hiS : i ∈ S <;> simp [hiB, hiS])
    (fun A _ B _ h ↦ by
      ext i; have := congrArg (fun f : Fin k →₀ ℕ ↦ f i) (Prod.mk.inj h).1
      simp only [monExp_apply] at this; by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all)
    (fun ab hab ↦ ?_) (fun _ _ ↦ rfl)
  have hc : ∀ i : Fin k, ab.1 i + ab.2 i = if i ∈ S then 1 else 0 := fun i ↦ by
    simpa [Finsupp.add_apply, monExp_apply] using
      congrArg (fun f : Fin k →₀ ℕ ↦ f i) (mem_antidiagonal.mp hab)
  refine ⟨ab.1.support, mem_powerset.mpr fun i hi ↦ by
    have := hc i; by_contra hnot; simp only [hnot, ↓reduceIte, Nat.add_eq_zero_iff] at this
    exact Finsupp.mem_support_iff.mp hi this.1, Prod.ext ?_ ?_⟩
  all_goals
    ext i; rw [monExp_apply]; have := hc i
    by_cases hiS : i ∈ S <;> by_cases h0 : ab.1 i = 0 <;>
      simp [mem_sdiff, Finsupp.mem_support_iff, hiS, h0] at this ⊢ <;> omega

private lemma coeff_monExp_sum_single {k m : ℕ} (Q : (Fin m → Fin k) → Prop) [DecidablePred Q]
    (a : (Fin m → Fin k) → ℝ) (T : Finset (Fin k)) :
    (augAlg (∑ f : Fin m → Fin k, if Q f then AddMonoidAlgebra.single (a f)
        (∏ j : Fin m, (MvPolynomial.X (f j) : MvPolynomial (Fin k) ℤ)) else 0)).coeff (monExp T) =
      ((univ.filter fun f : Fin m → Fin k ↦
        Q f ∧ Function.Injective f ∧ univ.image f = T).card : ℤ) := by
  have hprod : ∀ f : Fin m → Fin k, (∏ j : Fin m, (MvPolynomial.X (f j) : MvPolynomial (Fin k) ℤ))
      = MvPolynomial.monomial (∑ j : Fin m, Finsupp.single (f j) 1) (1 : ℤ) := fun f ↦ by
    induction (univ : Finset (Fin m)) using cons_induction with
    | empty => simp
    | cons j s hj ih =>
      rw [prod_cons, sum_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hiff : ∀ f : Fin m → Fin k, (∑ j : Fin m, Finsupp.single (f j) 1) = monExp T ↔
      Function.Injective f ∧ univ.image f = T := fun f ↦
    ⟨fun h ↦ by
      have hcard : ∀ i : Fin k, (univ.filter fun j : Fin m ↦ f j = i).card =
          if i ∈ T then 1 else 0 := fun i ↦ by
        rw [← monExp_apply T i, ← h]; change _ = (Finsupp.applyAddHom i) _
        rw [map_sum, card_filter]
        exact sum_congr rfl fun j _ ↦ by simp [Finsupp.applyAddHom_apply, Finsupp.single_apply]
      refine ⟨fun j₁ j₂ heq ↦ (card_le_one (s := univ.filter fun j : Fin m ↦ f j = f j₁)).mp
          (by rw [hcard]; split_ifs <;> omega) j₁ (mem_filter.mpr ⟨mem_univ j₁, rfl⟩)
        j₂ (mem_filter.mpr ⟨mem_univ j₂, heq.symm⟩), ?_⟩
      ext i; simp only [mem_image, mem_univ, true_and]
      rw [show (∃ j : Fin m, f j = i) ↔ 0 < (univ.filter fun j : Fin m ↦ f j = i).card by
        rw [card_pos]; simp [Finset.Nonempty], hcard i]; split_ifs with hi <;> simp [hi],
      fun ⟨hinj, himg⟩ ↦ himg ▸
        (sum_image (f := fun i ↦ Finsupp.single i 1) fun _ _ _ _ h ↦ hinj h).symm⟩
  rw [map_sum, MvPolynomial.coeff_sum, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun f _ ↦ ?_; by_cases hq : Q f
  · rw [ite_eq_left hq, show ∀ c : MvPolynomial (Fin k) ℤ,
        augAlg (AddMonoidAlgebra.single (a f) c) = c from fun _ ↦ by simp [augAlg],
      hprod, MvPolynomial.coeff_monomial, ite_congr (propext (hiff f)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    by_cases hm : Function.Injective f ∧ univ.image f = T <;> simp [hq, hm]
  · simp [hq]

private noncomputable def ordPermCount {k : ℕ} (P : ℝ → Prop) [DecidablePred P]
    (x : Fin k → ℝ) (m : ℕ) (T : Finset (Fin k)) : ℕ :=
  (univ.filter fun f : Fin m → Fin k ↦ (∀ r : Fin m, P (∑ j : Fin m with j ≤ r, x (f j))) ∧
      Function.Injective f ∧ univ.image f = T).card

private def subsetPartCount {k : ℕ} (P : ℝ → Prop) [DecidablePred P] (x : Fin k → ℝ)
    (T : Finset (Fin k)) : ℕ :=
  ∑ ρ : Finpartition T, ∏ B ∈ ρ.parts, if P (∑ i ∈ B, x i) then (B.card - 1).factorial else 0

private lemma coeff_monExp_augAlg_halfProj_pow {k : ℕ} (P : ℝ → Prop) [DecidablePred P]
    (x : Fin k → ℝ) (r : ℕ) (B : Finset (Fin k)) :
    (augAlg (halfProj P (stepWeight x ^ r))).coeff (monExp B) =
      if B.card = r ∧ P (∑ i ∈ B, x i) then (B.card.factorial : ℤ) else 0 := by
  have htriv : ∀ n, survDistP (fun _ : ℝ ↦ True) (stepWeight x) n = stepWeight x ^ n := fun n ↦ by
    induction n with | zero => rfl | succ n ih =>
      rw [survDistP, ih, pow_succ']; ext a; simp [halfProj_apply]
  have hpow := (htriv r).symm.trans (survDistP_stepWeight_eq_sum (fun _ : ℝ ↦ True) x r)
  simp only [implies_true, ↓reduceIte] at hpow
  rw [hpow, map_sum]; simp_rw [halfProj_single]; rw [coeff_monExp_sum_single]
  by_cases hcond : B.card = r ∧ P (∑ i ∈ B, x i)
  · rcases hcond with ⟨rfl, hPB⟩; rw [ite_eq_left ⟨rfl, hPB⟩]; congr 1
    rw [show B.card.factorial = (univ : Finset (Fin B.card ≃ B)).card by
      rw [card_univ, Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) B.equivFin),
        Fintype.card_perm, Fintype.card_fin]]; symm
    refine card_bij (fun (e : Fin B.card ≃ B) _ j ↦ (e j).1) (fun e _ ↦ by
      have himg : univ.image (fun j : Fin B.card ↦ (e j).1) = B := by
        ext i; simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hi ↦ ⟨e.symm ⟨i, hi⟩, by simp⟩⟩
      have hinj : Function.Injective (fun j : Fin B.card ↦ (e j).1) :=
        Subtype.val_injective.comp e.injective
      exact mem_filter.mpr ⟨mem_univ _,
        by rwa [← himg, sum_image fun _ _ _ _ h ↦ hinj h] at hPB, hinj, himg⟩)
      (fun _ _ _ _ h ↦ Equiv.ext fun j ↦ Subtype.ext (congrFun h j)) (fun f hf ↦ by
        rcases (mem_filter.mp hf).2 with ⟨_, hinj, himg⟩
        exact ⟨Equiv.ofBijective (fun j ↦ (⟨f j, himg ▸ mem_image_of_mem f (mem_univ j)⟩ : B))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), by simp⟩), mem_univ _, rfl⟩)
  · rw [ite_eq_right hcond, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro f _ ⟨hPf, hinj, himg⟩
    exact hcond ⟨by rw [← himg, card_image_of_injective _ hinj, card_fin],
      by rwa [← himg, sum_image fun _ _ _ _ h ↦ hinj h]⟩

private lemma ordPermCount_eq_subsetPartCount {k : ℕ} {P : ℝ → Prop} [DecidablePred P]
    (hP : ∀ a b, P a → P b → P (a + b)) (hNP : ∀ a b, ¬ P a → ¬ P b → ¬ P (a + b))
    (x : Fin k → ℝ) (S : Finset (Fin k)) :
    ordPermCount P x S.card S = subsetPartCount P x S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with | ind n ih =>
    subst hn; rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [card_empty, show ordPermCount P x 0 ∅ = 1 from card_eq_one.mpr ⟨default, by
          ext f; simp [Function.Injective, Subsingleton.elim f default]⟩]
      unfold subsetPartCount; change 1 = ∑ ρ : Finpartition (⊥ : Finset (Fin k)), _
      rw [Fintype.sum_unique]; change 1 = ∏ B ∈ (Finpartition.empty _).parts, _; simp
    · have hsurv : ∀ m T, (augAlg (survDistP P (stepWeight x) m)).coeff (monExp T) =
          (ordPermCount P x m T : ℤ) := fun m T ↦ by
        rw [survDistP_stepWeight_eq_sum]; exact coeff_monExp_sum_single _ _ T
      refine Nat.eq_of_mul_eq_mul_left (card_pos.mpr hS) ?_
      calc S.card * ordPermCount P x S.card S
          = ∑ B ∈ S.powerset.filter Finset.Nonempty,
              (if P (∑ i ∈ B, x i) then B.card.factorial else 0) *
                ordPermCount P x (S \ B).card (S \ B) := by
            have hrec := congrArg (fun p : MvPolynomial (Fin k) ℤ ↦ p.coeff (monExp S))
              (mul_augAlg_survDistP_eq_sum hP hNP (stepWeight x) (card_pos.mpr hS))
            rw [← nsmul_eq_mul, MvPolynomial.coeff_smul, nsmul_eq_mul, hsurv,
              MvPolynomial.coeff_sum] at hrec
            simp_rw [coeff_monExp_mul, coeff_monExp_augAlg_halfProj_pow, hsurv] at hrec
            rw [sum_comm] at hrec; refine Nat.cast_injective (R := ℤ) ?_
            push_cast; rw [hrec, sum_filter]; refine sum_congr rfl fun B hB ↦ ?_
            have hBS := mem_powerset.mp hB; have hBle := card_le_card hBS
            by_cases hBne : B.Nonempty
            · have hBpos := card_pos.mpr hBne; have hsd := card_sdiff_of_subset hBS
              rw [ite_eq_left hBne, sum_eq_single (B.card - 1, (S \ B).card)
                (fun p hp hne ↦ by
                  rw [mem_antidiagonal] at hp
                  simp [show B.card ≠ p.1 + 1 from fun _ ↦ hne (Prod.ext (by omega) (by omega))])
                (fun hnot ↦ absurd (mem_antidiagonal.mpr (by omega)) hnot),
                Nat.sub_add_cancel hBpos]; by_cases hPB : P (∑ i ∈ B, x i) <;> simp [hPB]
            · rw [ite_eq_right hBne]
              exact sum_eq_zero fun _ _ ↦ by
                simp [card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hBne)]
        _ = ∑ B ∈ S.powerset.filter Finset.Nonempty,
              (if P (∑ i ∈ B, x i) then B.card.factorial else 0) * subsetPartCount P x (S \ B) :=
            sum_congr rfl fun B hB ↦ by
              have hBS := mem_powerset.mp (mem_filter.mp hB).1
              have := card_pos.mpr (mem_filter.mp hB).2; have := card_pos.mpr hS
              rw [ih (S \ B).card (by rw [card_sdiff_of_subset hBS]; omega) (S \ B) rfl]
        _ = S.card * subsetPartCount P x S := by
            let g : Finset (Fin k) → ℕ :=
              fun B ↦ if P (∑ i ∈ B, x i) then (B.card - 1).factorial else 0
            symm; rw [show S.card * subsetPartCount P x S = ∑ ρ : Finpartition S,
                ∑ B ∈ ρ.parts, B.card * g B * ∏ C ∈ ρ.parts.erase B, g C by
                rw [subsetPartCount, mul_sum]; refine sum_congr rfl fun ρ _ ↦ ?_
                rw [← ρ.sum_card_parts, sum_mul]
                exact sum_congr rfl fun B hB ↦ by rw [mul_assoc, mul_prod_erase ρ.parts g hB],
              sum_finpartition_parts_eq S (fun B ps ↦ B.card * g B * ∏ C ∈ ps, g C)]
            refine sum_congr rfl fun B hB ↦ ?_
            have hBpos : 1 ≤ B.card := card_pos.mpr (mem_filter.mp hB).2
            rw [← mul_sum]; congr 1; dsimp only [g]
            have hfac := Nat.mul_factorial_pred (by omega : B.card ≠ 0)
            by_cases hPB : P (∑ i ∈ B, x i) <;> simp [hPB, hfac]

private lemma card_perm_eq_subsetPartCount_univ {k : ℕ} {P : ℝ → Prop} [DecidablePred P]
    (hP : ∀ a b, P a → P b → P (a + b)) (hNP : ∀ a b, ¬ P a → ¬ P b → ¬ P (a + b))
    (x : Fin k → ℝ) :
    (univ.filter fun σ : Equiv.Perm (Fin k) ↦
      ∀ r : Fin k, P (∑ j : Fin k with j ≤ r, x (σ j))).card = subsetPartCount P x univ := by
  rw [show (univ.filter fun σ : Equiv.Perm (Fin k) ↦
      ∀ r : Fin k, P (∑ j : Fin k with j ≤ r, x (σ j))).card = ordPermCount P x k univ from
    card_bij (fun (σ : Equiv.Perm (Fin k)) _ ↦ (σ : Fin k → Fin k))
      (fun σ hσ ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2, σ.injective,
        by ext i; simp⟩)
      (fun _ _ _ _ h ↦ Equiv.ext (congrFun h)) (fun f hf ↦ by
        rcases (mem_filter.mp hf).2 with ⟨hgood, hinj, _⟩
        exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩),
          mem_filter.mpr ⟨mem_univ _, hgood⟩, rfl⟩)]
  simpa using ordPermCount_eq_subsetPartCount hP hNP x univ

/-- Number of permutations `σ : Equiv.Perm (Fin k)` whose reordered partial sums
`∑ j ≤ r, x (σ j)` are all nonnegative (`≥ 0`). -/
noncomputable def goodPermCountNonneg {k : ℕ} (x : Fin k → ℝ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
    ∀ r : Fin k, 0 ≤ ∑ j : Fin k with j ≤ r, x (σ j)).card

/-- Definitional unfolding of `goodPermCountNonneg`. -/
theorem goodPermCountNonneg_def {k : ℕ} (x : Fin k → ℝ) :
    goodPermCountNonneg x = (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
      ∀ r : Fin k, 0 ≤ ∑ j : Fin k with j ≤ r, x (σ j)).card := rfl

/-- Number of permutations `σ : Equiv.Perm (Fin k)` whose reordered partial sums
`∑ j ≤ r, x (σ j)` are all strictly positive (`> 0`). -/
noncomputable def goodPermCountPos {k : ℕ} (x : Fin k → ℝ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
    ∀ r : Fin k, 0 < ∑ j : Fin k with j ≤ r, x (σ j)).card

/-- Definitional unfolding of `goodPermCountPos`. -/
theorem goodPermCountPos_def {k : ℕ} (x : Fin k → ℝ) :
    goodPermCountPos x = (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
      ∀ r : Fin k, 0 < ∑ j : Fin k with j ≤ r, x (σ j)).card := rfl

/-- **Deterministic Bohnenblust–Spitzer permutation-partition identity (weak half-line)**:
for every `x : Fin k → ℝ`, the number of permutations of `x` with all partial sums nonnegative
equals `∑ ρ : Finpartition univ, ∏ B ∈ ρ.parts, if 0 ≤ ∑ i ∈ B, x i then (B.card - 1)! else 0`. -/
theorem goodPermCountNonneg_eq_sum_finpartition {k : ℕ} (x : Fin k → ℝ) :
    goodPermCountNonneg x =
      ∑ ρ : Finpartition (Finset.univ : Finset (Fin k)),
        ∏ B ∈ ρ.parts, if 0 ≤ ∑ i ∈ B, x i then (B.card - 1).factorial else 0 :=
  card_perm_eq_subsetPartCount_univ (fun _ _ ha hb ↦ add_nonneg ha hb)
    (fun a b ha hb ↦ by push Not at ha hb ⊢; linarith) x

/-- **Deterministic Bohnenblust–Spitzer permutation-partition identity (strict half-line)**:
for every `x : Fin k → ℝ`, the number of permutations of `x` with all partial sums strictly
positive equals
`∑ ρ : Finpartition univ, ∏ B ∈ ρ.parts, if 0 < ∑ i ∈ B, x i then (B.card - 1)! else 0`. -/
theorem goodPermCountPos_eq_sum_finpartition {k : ℕ} (x : Fin k → ℝ) :
    goodPermCountPos x =
      ∑ ρ : Finpartition (Finset.univ : Finset (Fin k)),
        ∏ B ∈ ρ.parts, if 0 < ∑ i ∈ B, x i then (B.card - 1).factorial else 0 :=
  card_perm_eq_subsetPartCount_univ (fun _ _ ha hb ↦ add_pos ha hb)
    (fun a b ha hb ↦ by push Not at ha hb ⊢; linarith) x

/-! ### Survival probability partition formula (`cor:survival_probabilities`) -/

private lemma pi_integral_prod_disjoint_blocks {k : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} (hg : Measurable g) (F : Finset (Finset (Fin k)))
    (hF : (F : Set (Finset (Fin k))).PairwiseDisjoint id) :
    ∫ x, (∏ B ∈ F, g (∑ i ∈ B, x i)) ∂(Measure.pi fun _ : Fin k ↦ ν) =
      ∏ B ∈ F, ∫ x, g (∑ i ∈ B, x i) ∂(Measure.pi fun _ : Fin k ↦ ν) := by
  let μ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ ν
  have hind := iIndepFun_pi (μ := fun _ : Fin k ↦ ν) (fun _ ↦ aemeasurable_id)
  have hmb : ∀ S : Finset (Fin k), Measurable fun x : Fin k → ℝ ↦ g (∑ i ∈ S, x i) :=
    fun S ↦ hg.comp (measurable_sum S fun i _ ↦ measurable_pi_apply i)
  induction F using Finset.induction_on with | empty => simp | insert B F hBF ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert] at hF; simp_rw [prod_insert hBF]
    have hdisj : Disjoint B (F.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]; exact fun C hC ↦ hF.2 C hC (fun h ↦ hBF (h ▸ hC))
    have h_ind : IndepFun (fun x : Fin k → ℝ ↦ g (∑ i ∈ B, x i))
        (fun x : Fin k → ℝ ↦ ∏ C ∈ F, g (∑ i ∈ C, x i)) μ := by
      rw [show (fun x : Fin k → ℝ ↦ g (∑ i ∈ B, x i)) =
            (fun y : B → ℝ ↦ g (∑ i : B, y i)) ∘ (fun x (i : B) ↦ x i.1) from
            funext fun x ↦ congrArg g (sum_coe_sort B fun i ↦ x i).symm,
        show (fun x : Fin k → ℝ ↦ ∏ C ∈ F, g (∑ i ∈ C, x i)) =
            (fun z : F.biUnion id → ℝ ↦ ∏ C ∈ F.attach, g (∑ i ∈ C.1.attach,
              z ⟨i.1, mem_biUnion.mpr ⟨C.1, C.2, i.2⟩⟩)) ∘ (fun x (i : F.biUnion id) ↦ x i.1)
          from funext fun x ↦ by
            simp only [Function.comp_apply]; rw [← prod_attach F]
            exact prod_congr rfl fun C _ ↦ congrArg g (sum_attach C.1 fun i ↦ x i).symm]
      exact (hind.indepFun_finset B (F.biUnion id) hdisj (fun i ↦ measurable_pi_apply i)).comp
        (hg.comp (measurable_sum _ fun i _ ↦ measurable_pi_apply i))
        (measurable_prod _ fun _ _ ↦ hg.comp (measurable_sum _ fun _ _ ↦ measurable_pi_apply _))
    rw [← Pi.mul_def, h_ind.integral_mul_eq_mul_integral (hmb B).aestronglyMeasurable
      (measurable_prod F fun C _ ↦ hmb C).aestronglyMeasurable, ih hF.1]

private lemma spitzer_survival_partition_of_set {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ξ P) (h_ident : ∀ j, IdentDistrib (ξ j) (ξ 0) P P)
    {A : Set ℝ} (hA_meas : MeasurableSet A)
    (hA_add : ∀ a b, a ∈ A → b ∈ A → a + b ∈ A)
    (hNotA_add : ∀ a b, a ∉ A → b ∉ A → a + b ∉ A) (k : ℕ) :
    P.real {ω | ∀ i ∈ Icc 1 k, (∑ j ∈ range i, ξ j ω) ∈ A} =
      (k.factorial : ℝ)⁻¹ * ∑ ρ : Finpartition (univ : Finset (Fin k)),
        ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) *
          P.real {ω | (∑ j ∈ range B.card, ξ j ω) ∈ A} := by
  classical
  let ν : Measure ℝ := P.map (ξ 0); let μ : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ ν
  let g : ℝ → ℝ := A.indicator fun _ ↦ 1
  have hg : Measurable g := measurable_const.indicator hA_meas
  have hmap_fin : ∀ m : ℕ, P.map (fun ω (i : Fin m) ↦ ξ i.val ω) = Measure.pi fun _ : Fin m ↦ ν :=
    fun m ↦ ((h_indep.precomp (g := Fin.val (n := m)) Fin.val_injective).map_fun_eq_pi_map
      fun (i : Fin m) ↦ (h_ident i.val).aemeasurable_fst).trans
      (congrArg Measure.pi <| funext fun (i : Fin m) ↦ (h_ident i.val).map_eq)
  have hpi_ind : ∀ {m : ℕ} (f : Fin m → Fin k), Function.Injective f →
      ∀ {S : Set (Fin m → ℝ)}, MeasurableSet S →
      ∫ x, ((fun y j ↦ y (f j)) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
        (Measure.pi fun _ : Fin m ↦ ν).real S := fun f hf S hS ↦ by
    have hm : Measurable fun (y : Fin k → ℝ) j ↦ y (f j) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (f j)
    rw [integral_indicator (hS.preimage hm), setIntegral_one_eq_measureReal, Measure.real,
      Measure.real, ← Measure.map_apply hm hS,
      ((iIndepFun_pi (fun _ : Fin k ↦ aemeasurable_id)).precomp hf).map_fun_eq_pi_map
        (fun j ↦ (measurable_pi_apply (f j)).aemeasurable)]
    congr 3; funext j; exact (measurePreserving_eval _ (f j)).map_eq
  let E : Set (Fin k → ℝ) := {x | ∀ r : Fin k, (∑ j : Fin k with j ≤ r, x j) ∈ A}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ r : Fin k, (fun x : Fin k → ℝ ↦ ∑ j with j ≤ r, x j) ⁻¹' A by ext; simp [E]]
    exact MeasurableSet.iInter fun r ↦ hA_meas.preimage (measurable_sum _ fun j _ ↦
      measurable_pi_apply j)
  have hgood_real : P.real {ω | ∀ i ∈ Icc 1 k, (∑ j ∈ range i, ξ j ω) ∈ A} = μ.real E := by
    have hsum_le : ∀ (f : ℕ → ℝ) (r : Fin k),
        (∑ j : Fin k with j ≤ r, f j.val) = ∑ j ∈ range (r.val + 1), f j := fun f r ↦
      sum_bij (fun j _ ↦ j.val) (fun _ hj ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2))
        (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, by have := mem_range.mp hj; omega⟩,
          mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_iff.mp (mem_range.mp hj)⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [show {ω | ∀ i ∈ Icc 1 k, (∑ j ∈ range i, ξ j ω) ∈ A} =
        (fun ω (i : Fin k) ↦ ξ i.val ω) ⁻¹' E by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
      exact ⟨fun h r ↦ hsum_le (fun j ↦ ξ j ω) r ▸ h (r.val + 1) (mem_Icc.mpr ⟨by omega, r.isLt⟩),
        fun h i hi ↦ by have := mem_Icc.mp hi; have hr := h ⟨i - 1, by omega⟩
                        rwa [hsum_le (fun j ↦ ξ j ω), Nat.sub_add_cancel this.1] at hr⟩,
      Measure.real, Measure.real, ← Measure.map_apply_of_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (h_ident i.val).aemeasurable_fst) hE, hmap_fin k]
  have hblock : ∀ B : Finset (Fin k),
      ∫ x, g (∑ i ∈ B, x i) ∂μ = P.real {ω | (∑ j ∈ range B.card, ξ j ω) ∈ A} := fun B ↦ by
    let e : Fin B.card ≃ B := B.equivFin.symm
    let S_set : Set (Fin B.card → ℝ) := {y | (∑ j : Fin B.card, y j) ∈ A}
    have hS : MeasurableSet S_set :=
      hA_meas.preimage (measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    rw [show (fun x : Fin k → ℝ ↦ g (∑ i ∈ B, x i)) =
          ((fun x (j : Fin B.card) ↦ x (e j).1) ⁻¹' S_set).indicator fun _ ↦ (1 : ℝ) from
        funext fun x ↦ by
          have hs : ∑ j : Fin B.card, x (e j).1 = ∑ i ∈ B, x i :=
            (Fintype.sum_equiv e _ (fun i : B ↦ x i.1) fun _ ↦ rfl).trans (sum_coe_sort B _)
          simp only [g, Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, S_set, hs],
      hpi_ind (fun j ↦ (e j).1) (Subtype.val_injective.comp e.injective) hS, ← hmap_fin B.card,
      Measure.real, Measure.real, Measure.map_apply_of_aemeasurable
        (aemeasurable_pi_iff.mpr fun j ↦ (h_ident j.val).aemeasurable_fst) hS]
    congr 2; ext ω; simp [S_set, Fin.sum_univ_eq_sum_range (fun j ↦ ξ j ω)]
  have heq : (k.factorial : ℝ) * μ.real E = ∑ ρ : Finpartition (univ : Finset (Fin k)),
      ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) *
        P.real {ω | (∑ j ∈ range B.card, ξ j ω) ∈ A} := calc
    (k.factorial : ℝ) * μ.real E
        = ∫ x, (∑ σ : Equiv.Perm (Fin k),
            ((fun y j ↦ y (σ j)) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) x) ∂μ := by
          symm; rw [integral_finsetSum]
          · rw [sum_congr rfl fun σ _ ↦ hpi_ind (fun j ↦ σ j) σ.injective hE, sum_const, card_univ,
              Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          · exact fun σ _ ↦ Integrable.of_bound (measurable_const.indicator (hE.preimage
              (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ j)))).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun _ ↦ by
                simp only [Set.indicator]; split_ifs <;> norm_num)
      _ = ∫ x, (∑ ρ : Finpartition (univ : Finset (Fin k)),
            (∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ)) * (∏ B ∈ ρ.parts, g (∑ i ∈ B, x i)))
            ∂μ := integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ by
          dsimp only; have hcast := congrArg (Nat.cast (R := ℝ))
            (card_perm_eq_subsetPartCount_univ hA_add hNotA_add x)
          rw [subsetPartCount, card_filter, Nat.cast_sum] at hcast; push_cast at hcast
          rw [sum_congr rfl fun σ _ ↦ show ((fun y j ↦ y (σ j)) ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) x
              = if ∀ r : Fin k, (∑ j : Fin k with j ≤ r, x (σ j)) ∈ A then (1 : ℝ) else 0 by
                simp only [Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq, E], hcast]
          refine sum_congr rfl fun ρ _ ↦ ?_; rw [← prod_mul_distrib]
          exact prod_congr rfl fun _ _ ↦ by simp only [g, Set.indicator]; split_ifs <;> simp
      _ = _ := by
          rw [integral_finsetSum]
          · exact sum_congr rfl fun ρ _ ↦ by
              rw [integral_const_mul, pi_integral_prod_disjoint_blocks hg ρ.parts ρ.disjoint,
                ← prod_mul_distrib]; exact prod_congr rfl fun B _ ↦ congrArg _ (hblock B)
          · exact fun ρ _ ↦ Integrable.of_bound (measurable_const.mul (measurable_prod _ fun _ _ ↦
              hg.comp (measurable_sum _ fun i _ ↦ measurable_pi_apply i))).aestronglyMeasurable
              ‖∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ)‖ (Filter.Eventually.of_forall fun x ↦ by
                rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_; rw [norm_prod]
                exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun B _ ↦ by
                  by_cases h : (∑ i ∈ B, x i) ∈ A <;> simp [g, h])
  rw [hgood_real, ← heq, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- **Corollary 3 (`cor:survival_probabilities`, weak half-line)**: for an i.i.d. real-valued
sequence `ξ : ℕ → Ω → ℝ` with partial sums `S_n = ∑_{j < n} ξ_j`,
`ℙ(S_1 ≥ 0, ..., S_k ≥ 0) = (k!)⁻¹ * ∑_{ρ ∈ P_k} ∏_{B ∈ ρ} (|B| - 1)! * ℙ(S_{|B|} ≥ 0)`. -/
theorem spitzer_survival_partition_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ξ P) (h_ident : ∀ j, IdentDistrib (ξ j) (ξ 0) P P) (k : ℕ) :
    P.real {ω | ∀ i ∈ Finset.Icc 1 k, 0 ≤ ∑ j ∈ Finset.range i, ξ j ω} =
      (k.factorial : ℝ)⁻¹ * ∑ ρ : Finpartition (Finset.univ : Finset (Fin k)),
        ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) *
          P.real {ω | 0 ≤ ∑ j ∈ Finset.range B.card, ξ j ω} :=
  spitzer_survival_partition_of_set h_indep h_ident (A := Set.Ici (0 : ℝ)) measurableSet_Ici
    (fun _ _ ha hb ↦ add_nonneg ha hb)
    (fun a b ha hb ↦ by simp only [Set.mem_Ici, not_le] at ha hb ⊢; linarith) k

/-- **Corollary 3 (`cor:survival_probabilities`, strict half-line)**: for an i.i.d. real-valued
sequence `ξ : ℕ → Ω → ℝ` with partial sums `S_n = ∑_{j < n} ξ_j`,
`ℙ(S_1 > 0, ..., S_k > 0) = (k!)⁻¹ * ∑_{ρ ∈ P_k} ∏_{B ∈ ρ} (|B| - 1)! * ℙ(S_{|B|} > 0)`. -/
theorem spitzer_survival_partition_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ξ P) (h_ident : ∀ j, IdentDistrib (ξ j) (ξ 0) P P) (k : ℕ) :
    P.real {ω | ∀ i ∈ Finset.Icc 1 k, 0 < ∑ j ∈ Finset.range i, ξ j ω} =
      (k.factorial : ℝ)⁻¹ * ∑ ρ : Finpartition (Finset.univ : Finset (Fin k)),
        ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) *
          P.real {ω | 0 < ∑ j ∈ Finset.range B.card, ξ j ω} :=
  spitzer_survival_partition_of_set h_indep h_ident (A := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (fun _ _ ha hb ↦ add_pos ha hb)
    (fun a b ha hb ↦ by simp only [Set.mem_Ioi, not_lt] at ha hb ⊢; linarith) k

/-! ### Partial and complete exponential Bell polynomials & `eq:bell_generating_function` -/

section AlgebraicBell

variable {R : Type*} [CommSemiring R]

/-- The `(k, l)`-th partial exponential Bell polynomial
`B_{k, l}(w) = ∑_{ρ ∈ P_{k, l}} ∏_{B ∈ ρ} w_{|B|}` over partitions of `Fin k` into `l` blocks. -/
def partialBellPoly (k l : ℕ) (w : ℕ → R) : R :=
  ∑ ρ : Finpartition (Finset.univ : Finset (Fin k)) with ρ.parts.card = l,
    ∏ B ∈ ρ.parts, w B.card

/-- Definitional unfolding of `partialBellPoly`. -/
theorem partialBellPoly_def (k l : ℕ) (w : ℕ → R) :
    partialBellPoly k l w = ∑ ρ : Finpartition (Finset.univ : Finset (Fin k)) with
      ρ.parts.card = l, ∏ B ∈ ρ.parts, w B.card := rfl

/-- The `k`-th complete exponential Bell polynomial `B_k(v, w) = ∑_{l=1}^k v_l B_{k, l}(w)`. -/
def completeBellPoly (k : ℕ) (v w : ℕ → R) : R :=
  ∑ l ∈ Finset.Icc 1 k, v l * partialBellPoly k l w

/-- Definitional unfolding of `completeBellPoly`. -/
theorem completeBellPoly_def (k : ℕ) (v w : ℕ → R) :
    completeBellPoly k v w = ∑ l ∈ Finset.Icc 1 k, v l * partialBellPoly k l w := rfl

/-- Base value `B_{0, 0}(w) = 1`. -/
@[simp] theorem partialBellPoly_zero_zero (w : ℕ → R) : partialBellPoly 0 0 w = 1 := by
  unfold partialBellPoly; rw [filter_true_of_mem fun ρ _ ↦ by simp]
  change ∑ ρ : Finpartition (⊥ : Finset (Fin 0)), _ = 1
  rw [Fintype.sum_unique]; change ∏ B ∈ (Finpartition.empty _).parts, _ = 1; simp

/-- Boundary vanishing `B_{k + 1, 0}(w) = 0`. -/
@[simp] theorem partialBellPoly_succ_zero (k : ℕ) (w : ℕ → R) :
    partialBellPoly (k + 1) 0 w = 0 :=
  Finset.sum_eq_zero fun ρ hρ ↦ by
    have := (Finset.mem_filter.mp hρ).2
    have := Finset.card_pos.mpr (ρ.parts_nonempty Finset.univ_nonempty.ne_empty); omega

/-- Vanishing above the diagonal: `B_{k, l}(w) = 0` whenever `k < l`. -/
theorem partialBellPoly_eq_zero_of_lt {k l : ℕ} (h : k < l) (w : ℕ → R) :
    partialBellPoly k l w = 0 :=
  Finset.sum_eq_zero fun ρ hρ ↦ by
    have : ρ.parts.card ≤ k := by simpa using ρ.card_parts_le_card
    have := (Finset.mem_filter.mp hρ).2; omega

/-- Boundary vanishing `B_{0, l + 1}(w) = 0`. -/
@[simp] theorem partialBellPoly_zero_succ (l : ℕ) (w : ℕ → R) : partialBellPoly 0 (l + 1) w = 0 :=
  partialBellPoly_eq_zero_of_lt (Nat.succ_pos l) w

/-- For `k ≥ 1` and constant sequence `v ≡ 1`, `completeBellPoly k (fun _ ↦ 1) w` sums
`∏ B ∈ ρ.parts, w B.card` over all partitions `ρ` of `Fin k`. -/
theorem completeBellPoly_one_left {k : ℕ} (hk : 1 ≤ k) (w : ℕ → R) :
    completeBellPoly k (fun _ ↦ 1) w =
      ∑ ρ : Finpartition (Finset.univ : Finset (Fin k)), ∏ B ∈ ρ.parts, w B.card := by
  unfold completeBellPoly partialBellPoly; simp_rw [one_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : Finpartition (Finset.univ : Finset (Fin k)) ↦
    ρ.parts.card) (t := Finset.Icc 1 k)]
  intro ρ _; have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (ρ.parts_nonempty Finset.univ_nonempty.ne_empty),
    by simpa using ρ.card_parts_le_card⟩

end AlgebraicBell

private lemma finset_partialBellPoly_eq_ordBellPoly {α 𝕜 : Type*} [DecidableEq α]
    [Field 𝕜] [CharZero 𝕜] (s : Finset α) (l : ℕ) (w : ℕ → 𝕜) :
    (l.factorial : 𝕜) / (s.card.factorial : 𝕜) *
        (∑ ρ : Finpartition s with ρ.parts.card = l, ∏ B ∈ ρ.parts, w B.card) =
      ordBellPoly s.card l (fun m ↦ w m / (m.factorial : 𝕜)) := by
  have hfac : ∀ n : ℕ, (n.factorial : 𝕜) ≠ 0 :=
    fun n ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let a : ℕ → 𝕜 := fun m ↦ w m / (m.factorial : 𝕜)
  let P : Finset α → ℕ → 𝕜 := fun t m ↦
    ∑ ρ : Finpartition t with ρ.parts.card = m, ∏ B ∈ ρ.parts, w B.card
  change (l.factorial : 𝕜) / (s.card.factorial : 𝕜) * P s l = ordBellPoly s.card l a
  induction l generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · change _ * (∑ ρ ∈ univ.filter fun ρ : Finpartition (⊥ : Finset α) ↦ ρ.parts.card = 0, _) = _
      rw [filter_true_of_mem fun ρ _ ↦ by simp [Subsingleton.elim ρ (Finpartition.empty _)],
        Fintype.sum_unique]; change _ * (∏ B ∈ (Finpartition.empty _).parts, _) = _; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hs).ne'
      rw [show P s 0 = 0 from sum_eq_zero fun ρ hρ ↦ by
        have := (mem_filter.mp hρ).2; have := card_pos.mpr (ρ.parts_nonempty hs.ne_empty); omega,
        mul_zero, hm, ordBellPoly_succ_zero]
  | succ l ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [show P ∅ (l + 1) = 0 from sum_eq_zero fun ρ hρ ↦ by
        have := (mem_filter.mp hρ).2; have : ρ.parts.card = 0 := (by simp); omega, mul_zero]; simp
    · have hsplit : ((l + 1 : ℕ) : 𝕜) * P s (l + 1) =
          ∑ B ∈ s.powerset.filter Finset.Nonempty, w B.card * P (s \ B) l := by
        rw [show ((l + 1 : ℕ) : 𝕜) * P s (l + 1) = ∑ ρ : Finpartition s, ∑ B ∈ ρ.parts,
            if (ρ.parts.erase B).card = l then w B.card * ∏ C ∈ ρ.parts.erase B, w C.card else 0 by
            dsimp only [P]; rw [sum_filter, mul_sum]; refine sum_congr rfl fun ρ _ ↦ ?_
            rw [sum_congr rfl fun B hB ↦ show (if (ρ.parts.erase B).card = l then
                w B.card * ∏ C ∈ ρ.parts.erase B, w C.card else 0) =
                if ρ.parts.card = l + 1 then ∏ C ∈ ρ.parts, w C.card else 0 by
              have := card_erase_of_mem hB; have := card_pos.mpr ⟨B, hB⟩
              exact ite_congr (propext (by omega)) (fun _ ↦ mul_prod_erase ρ.parts (w ·.card) hB)
                (fun _ ↦ rfl), sum_const, nsmul_eq_mul]
            by_cases hρ : ρ.parts.card = l + 1 <;> simp [hρ],
          sum_finpartition_parts_eq s (fun B ps ↦ if ps.card = l then
            w B.card * ∏ C ∈ ps, w C.card else 0)]
        exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter, ← mul_sum]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hs).ne'
      rw [show ((l + 1).factorial : 𝕜) / (s.card.factorial : 𝕜) * P s (l + 1) =
          (l.factorial : 𝕜) / (s.card.factorial : 𝕜) * (((l + 1 : ℕ) : 𝕜) * P s (l + 1)) by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring, hsplit, mul_sum,
        sum_congr rfl fun B _ ↦ show (l.factorial : 𝕜) / (s.card.factorial : 𝕜) *
            (w B.card * P (s \ B) l) = (w B.card * ((s \ B).card.factorial : 𝕜) /
              (s.card.factorial : 𝕜)) * ordBellPoly (s \ B).card l a by
          rw [← ih (s \ B)]; field_simp [hfac (s \ B).card, hfac s.card],
        ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 s.card) fun B hB ↦
          mem_Icc.mpr ⟨card_pos.mpr (mem_filter.mp hB).2,
            card_le_card (mem_powerset.mp (mem_filter.mp hB).1)⟩, hm, ordBellPoly_succ_succ]
      refine sum_congr rfl fun j hj ↦ ?_; have ⟨hj1, hjs⟩ := mem_Icc.mp hj
      rw [show (s.powerset.filter Finset.Nonempty).filter (·.card = j) = s.powersetCard j by
          ext B; simp only [mem_filter, mem_powerset, mem_powersetCard]
          exact ⟨fun ⟨⟨p, _⟩, q⟩ ↦ ⟨p, q⟩, fun ⟨p, q⟩ ↦ ⟨⟨p, card_pos.mp (by omega)⟩, q⟩⟩,
        sum_congr rfl fun B hB ↦ by
          rcases mem_powersetCard.mp hB with ⟨hBs, hBj⟩; rw [card_sdiff_of_subset hBs, hBj],
        sum_const, card_powersetCard, nsmul_eq_mul, ← mul_assoc, hm]
      have hch : (((m + 1).choose j : ℕ) : 𝕜) * (j.factorial : 𝕜) * ((m + 1 - j).factorial : 𝕜) =
          ((m + 1).factorial : 𝕜) := mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
      congr 1; dsimp only [a]; rw [mul_div_assoc', div_eq_div_iff (hfac (m + 1)) (hfac j)]
      linear_combination w j * hch

/-- Exact bridge between partial exponential Bell polynomials `partialBellPoly` and partial
ordinary Bell polynomials `ordBellPoly` over any characteristic-zero field:
`B_{k, l}(w) = (k! / l!) * ordBellPoly k l (fun m ↦ w m / m!)`. -/
theorem partialBellPoly_eq_ordBellPoly {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (k l : ℕ) (w : ℕ → 𝕜) :
    partialBellPoly k l w =
      (k.factorial : 𝕜) / (l.factorial : 𝕜) *
        ordBellPoly k l (fun m ↦ w m / (m.factorial : 𝕜)) := by
  have h := finset_partialBellPoly_eq_ordBellPoly (Finset.univ : Finset (Fin k)) l w
  rw [card_univ, Fintype.card_fin] at h; rw [← h, partialBellPoly_def]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)]

/-- Formal power series exponential composition identity for complete Bell polynomials:
`∑_{k ≥ 1} B_k(v, w) X^k / k! = (∑_{l ≥ 1} v_l Y^l / l!).subst (∑_{m ≥ 1} w_m X^m / m!)`. -/
theorem bell_powerSeries_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (v w : ℕ → 𝕜) :
    PowerSeries.mk (fun k ↦ completeBellPoly k v w / (k.factorial : 𝕜)) =
      (PowerSeries.mk fun l ↦ if l = 0 then 0 else v l / (l.factorial : 𝕜)).subst
        (PowerSeries.mk fun m ↦ if m = 0 then 0 else w m / (m.factorial : 𝕜)) := by
  let W : PowerSeries 𝕜 := PowerSeries.mk fun m ↦ if m = 0 then 0 else w m / (m.factorial : 𝕜)
  have hW0 : PowerSeries.constantCoeff W = 0 := by simp [W]
  have hWpow : ∀ k l : ℕ, PowerSeries.coeff k (W ^ l) =
      (l.factorial : 𝕜) / (k.factorial : 𝕜) * partialBellPoly k l w := fun k l ↦ by
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hW0,
      ordBellPoly_congr (y := fun m ↦ w m / (m.factorial : 𝕜))
        fun m hm1 _ ↦ by simp [W, show m ≠ 0 by omega], partialBellPoly_eq_ordBellPoly]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)]
  ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_subst' (.of_constantCoeff_zero' hW0),
    finsum_eq_sum_of_support_subset _ (s := Icc 1 k) fun l hl ↦ by
      by_contra hnot; rw [mem_coe, mem_Icc] at hnot; refine hl ?_; dsimp only
      rcases eq_or_ne l 0 with rfl | hl0; · simp
      rw [hWpow, partialBellPoly_eq_zero_of_lt (by omega), mul_zero, smul_zero],
    completeBellPoly_def, sum_div]
  refine sum_congr rfl fun l hl ↦ ?_
  simp only [PowerSeries.coeff_mk, ite_eq_right (show l ≠ 0 by have := (mem_Icc.mp hl).1; omega),
    smul_eq_mul, hWpow]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)]

private lemma summable_ordBellPoly_and_tsum {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_norm : Summable fun m : ℕ ↦ ‖a m‖) :
    ∀ l : ℕ, (Summable fun k : ℕ ↦ ‖ordBellPoly k l a‖) ∧
      (∑' k : ℕ, ordBellPoly k l a) = (∑' m : ℕ, a m) ^ l := fun l ↦ by
  induction l with
  | zero =>
    have h0 : ∀ k, ordBellPoly k 0 a = if k = 0 then (1 : ℝ) else 0 := fun k ↦ by cases k <;> simp
    exact ⟨(summable_of_ne_finset_zero (s := {0}) (f := fun k ↦ if k = 0 then (1 : ℝ) else 0)
        fun k hk ↦ by simp_all).congr fun k ↦ by rw [h0 k]; split_ifs <;> simp,
      by simp_rw [h0, pow_zero, tsum_ite_eq]⟩
  | succ l ih =>
    have hconv : ∀ k : ℕ, ordBellPoly k (l + 1) a =
        ∑ p ∈ antidiagonal k, a p.1 * ordBellPoly p.2 l a := fun k ↦ by
      cases k with | zero => simp [ha0] | succ k =>
        rw [ordBellPoly_succ_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ a i * ordBellPoly j l a), sum_range_succ', ha0, zero_mul, add_zero]
        exact sum_bij (fun j _ ↦ j - 1) (fun _ hj ↦ mem_range.mpr (by rw [mem_Icc] at hj; omega))
          (fun _ hx _ hy h ↦ by rw [mem_Icc] at hx hy; omega) (fun j hj ↦ ⟨j + 1, mem_Icc.mpr
            ⟨Nat.succ_pos j, by rw [mem_range] at hj; omega⟩, Nat.add_sub_cancel j 1⟩)
          (fun j hj ↦ by rw [mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1,
            show k + 1 - j = k + 1 - (j - 1 + 1) by omega])
    exact ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm (f := a)
        (g := fun k ↦ ordBellPoly k l a) ha_norm ih.1).congr fun k ↦ by rw [hconv k], by
      simp_rw [hconv]; rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := a)
        (g := fun k ↦ ordBellPoly k l a) ha_norm ih.1, ih.2, pow_succ']⟩

private lemma bell_double_series_summable {v w : ℕ → ℝ} {x : ℝ}
    (hw : Summable fun m : ℕ ↦ |w (m + 1)| * |x| ^ (m + 1) / ((m + 1).factorial : ℝ))
    (hv : Summable fun l : ℕ ↦ |v (l + 1)| *
      (∑' m : ℕ, |w (m + 1)| * |x| ^ (m + 1) / ((m + 1).factorial : ℝ)) ^ (l + 1) /
      ((l + 1).factorial : ℝ)) :
    let a : ℕ → ℝ := fun m ↦ if m = 0 then 0 else w m * x ^ m / (m.factorial : ℝ)
    let f : ℕ → ℕ → ℝ := fun k l ↦
      v (l + 1) / ((l + 1).factorial : ℝ) * ordBellPoly (k + 1) (l + 1) a
    Summable (Function.uncurry f) ∧
      (∀ k : ℕ, ∑' l : ℕ, f k l =
        completeBellPoly (k + 1) v w * x ^ (k + 1) / ((k + 1).factorial : ℝ)) ∧
      (∀ l : ℕ, ∑' k : ℕ, f k l =
        v (l + 1) * (∑' m : ℕ, w (m + 1) * x ^ (m + 1) / ((m + 1).factorial : ℝ)) ^ (l + 1) /
          ((l + 1).factorial : ℝ)) := by
  intro a f
  let A : ℕ → ℝ := fun m ↦ if m = 0 then 0 else |w m| * |x| ^ m / (m.factorial : ℝ)
  have htsum0 : ∀ {g : ℕ → ℝ}, g 0 = 0 → Summable g → ∑' m, g (m + 1) = ∑' m, g m :=
    fun h0 hs ↦ by rw [hs.tsum_eq_zero_add, h0, zero_add]
  have hA_nn : ∀ m, 0 ≤ A m := fun m ↦ by dsimp only [A]; split_ifs <;> positivity
  have ha_abs : ∀ m, ‖a m‖ = A m := fun m ↦ by
    dsimp only [a, A]; split_ifs; · simp
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (a := (m.factorial : ℝ)) (Nat.cast_nonneg _)]
  have hA_s : Summable A := (summable_nat_add_iff 1).mp (by simpa [A] using hw)
  have ha_n : Summable fun m : ℕ ↦ ‖a m‖ := hA_s.congr fun m ↦ (ha_abs m).symm
  have ha_b := summable_ordBellPoly_and_tsum (a := a) rfl ha_n
  have hA_b := summable_ordBellPoly_and_tsum (a := A) rfl
    (hA_s.congr fun m ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hA_nn m)])
  let G : ℕ × ℕ → ℝ := fun p ↦
    |v (p.1 + 1)| / ((p.1 + 1).factorial : ℝ) * ordBellPoly (p.2 + 1) (p.1 + 1) A
  have hG : Summable G := by
    rw [summable_prod_of_nonneg fun p ↦ mul_nonneg (by positivity)
      (ordBellPoly_nonneg fun m _ _ ↦ hA_nn m)]
    refine ⟨fun l ↦ ((summable_nat_add_iff 1).mpr (hA_b (l + 1)).1.of_norm).mul_left
      (|v (l + 1)| / ((l + 1).factorial : ℝ)), hv.congr fun l ↦ ?_⟩
    simp only [tsum_mul_left]; rw [htsum0 (ordBellPoly_zero_succ l A) (hA_b (l + 1)).1.of_norm,
      (hA_b (l + 1)).2, ← htsum0 (g := A) rfl hA_s]
    simp only [A, Nat.succ_ne_zero, ↓reduceIte]; ring
  refine ⟨Summable.of_norm_bounded (hG.comp_injective (Equiv.prodComm ℕ ℕ).injective) fun p ↦ by
      dsimp only [Function.uncurry, Function.comp_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, f, G]
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_nonneg (a := ((p.2 + 1).factorial : ℝ)) (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((abs_ordBellPoly_le (p.1 + 1) (p.2 + 1) a).trans_eq
        (ordBellPoly_congr fun m _ _ ↦ by simpa [Real.norm_eq_abs] using ha_abs m))
        (by positivity), fun k ↦ ?_, fun l ↦ ?_⟩
  · rw [tsum_eq_sum (s := range (k + 1)) fun l hl ↦ by
      rw [mem_range] at hl; dsimp only [f]; rw [ordBellPoly_eq_zero_of_lt (by omega), mul_zero],
      completeBellPoly_def, sum_mul, sum_div]
    refine sum_bij (fun l _ ↦ l + 1) (fun _ hl ↦ mem_Icc.mpr ⟨Nat.succ_pos _, mem_range.mp hl⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun l hl ↦ ⟨l - 1, mem_range.mpr
        (by rw [mem_Icc] at hl; omega), Nat.sub_add_cancel (mem_Icc.mp hl).1⟩) (fun l _ ↦ by
        dsimp only [f]; rw [ordBellPoly_congr (y := fun m ↦ x ^ m * (w m / (m.factorial : ℝ)))
            fun m hm1 _ ↦ by dsimp only [a]; rw [ite_eq_right (by omega)]; ring,
          ordBellPoly_pow_mul, partialBellPoly_eq_ordBellPoly]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1)),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + 1))])
  · dsimp only [f]; rw [tsum_mul_left, htsum0 (ordBellPoly_zero_succ l a) (ha_b (l + 1)).1.of_norm,
      (ha_b (l + 1)).2, ← htsum0 (g := a) rfl ha_n.of_norm]
    simp only [a, Nat.succ_ne_zero, ↓reduceIte]; ring

/-- Summability of the exponential generating series of `completeBellPoly` under the majorant
hypotheses of `eq:bell_generating_function`. -/
theorem summable_completeBellPoly_div_factorial {v w : ℕ → ℝ} {x : ℝ}
    (hw : Summable fun m : ℕ ↦ |w (m + 1)| * |x| ^ (m + 1) / ((m + 1).factorial : ℝ))
    (hv : Summable fun l : ℕ ↦ |v (l + 1)| *
      (∑' m : ℕ, |w (m + 1)| * |x| ^ (m + 1) / ((m + 1).factorial : ℝ)) ^ (l + 1) /
      ((l + 1).factorial : ℝ)) :
    Summable fun k : ℕ ↦ completeBellPoly (k + 1) v w * x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  obtain ⟨hf_summ, hLHS, _⟩ := bell_double_series_summable hw hv
  exact hf_summ.prod.congr hLHS

/-- **Exponential generating function of complete Bell polynomials**
(`eq:bell_generating_function`): for `v, w : ℕ → ℝ` and `x : ℝ` with convergent inner and outer
majorant series, `∑_{k ≥ 1} B_k(v, w) x^k / k! = ∑_{l ≥ 1} v_l (∑_{m ≥ 1} w_m x^m / m!)^l / l!`. -/
theorem bell_generating_function {v w : ℕ → ℝ} {x : ℝ}
    (hw : Summable fun m : ℕ ↦ |w (m + 1)| * |x| ^ (m + 1) / ((m + 1).factorial : ℝ))
    (hv : Summable fun l : ℕ ↦ |v (l + 1)| *
      (∑' m : ℕ, |w (m + 1)| * |x| ^ (m + 1) / ((m + 1).factorial : ℝ)) ^ (l + 1) /
      ((l + 1).factorial : ℝ)) :
    ∑' k : ℕ, completeBellPoly (k + 1) v w * x ^ (k + 1) / ((k + 1).factorial : ℝ) =
      ∑' l : ℕ, v (l + 1) *
        (∑' m : ℕ, w (m + 1) * x ^ (m + 1) / ((m + 1).factorial : ℝ)) ^ (l + 1) /
        ((l + 1).factorial : ℝ) := by
  obtain ⟨hf_summ, hLHS, hRHS⟩ := bell_double_series_summable hw hv
  simp_rw [← hLHS, ← hRHS]; exact hf_summ.tsum_comm.symm

/-! ### Spitzer's generating function identity (`eq:Spitzer`) -/

private lemma spitzer_generating_function_of_partition (u p : ℕ → ℝ) {t : ℝ}
    (ht : |t| < 1) (hu0 : u 0 = 1) (hp : ∀ m, 0 ≤ p m ∧ p m ≤ 1)
    (hpart : ∀ k : ℕ, u k = (k.factorial : ℝ)⁻¹ *
      ∑ ρ : Finpartition (Finset.univ : Finset (Fin k)),
        ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) * p B.card) :
    ∑' k : ℕ, t ^ k * u k =
      Real.exp (∑' k : ℕ, t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * p (k + 1)) := by
  let v : ℕ → ℝ := fun _ ↦ 1; let w : ℕ → ℝ := fun m ↦ ((m - 1).factorial : ℝ) * p m
  have hfac : ∀ (m : ℕ) (r : ℝ), w (m + 1) * r ^ (m + 1) / ((m + 1).factorial : ℝ) =
      r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * p (m + 1) := fun m r ↦ by
    dsimp only [w]; rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  have hw : Summable fun m : ℕ ↦ |w (m + 1)| * |t| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    simp_rw [fun m ↦ show |w (m + 1)| * |t| ^ (m + 1) / ((m + 1).factorial : ℝ) =
        |t| ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * p (m + 1) by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp (m + 1)).1), hfac]]
    refine Summable.of_nonneg_of_le (fun m ↦ by have := (hp (m + 1)).1; positivity) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (abs_nonneg t) ht)
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    refine (mul_le_of_le_one_right (by positivity) (hp _).2).trans
      ((div_le_self (by positivity) hm1).trans ?_)
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) ht.le
  let c : ℝ := ∑' m : ℕ, |w (m + 1)| * |t| ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hv : Summable fun l : ℕ ↦ |v (l + 1)| * c ^ (l + 1) / ((l + 1).factorial : ℝ) := by
    simpa [v] using (summable_nat_add_iff 1).mpr (NormedSpace.expSeries_div_summable (𝔸 := ℝ) _)
  have hub : ∀ k : ℕ, completeBellPoly (k + 1) v w * t ^ (k + 1) / ((k + 1).factorial : ℝ) =
      t ^ (k + 1) * u (k + 1) := fun k ↦ by
    rw [completeBellPoly_one_left (Nat.succ_pos k), hpart (k + 1)]; dsimp only [w]; ring
  have hus : Summable fun k : ℕ ↦ t ^ k * u k :=
    (summable_nat_add_iff 1).mp ((summable_completeBellPoly_div_factorial hw hv).congr hub)
  have hbell := bell_generating_function hw hv; rw [tsum_congr fun m ↦ hfac m t] at hbell
  rw [hus.tsum_eq_zero_add, pow_zero, hu0, mul_one, Real.exp_eq_exp_ℝ,
    NormedSpace.exp_eq_tsum_div]; dsimp only
  rw [(NormedSpace.expSeries_div_summable (𝔸 := ℝ) _).tsum_eq_zero_add]; simp [← hub, v, hbell]

/-- **Corollary 2 (`eq:Spitzer`, weak half-line)**: for an i.i.d. real-valued sequence
`ξ : ℕ → Ω → ℝ` with partial sums `S_n = ∑_{j < n} ξ_j` and any `|t| < 1`,
`∑_{k=0}^∞ t^k ℙ(S_1 ≥ 0, ..., S_k ≥ 0) = exp(∑_{k=1}^∞ (t^k / k) ℙ(S_k ≥ 0))`. -/
theorem spitzer_generating_function_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ξ P) (h_ident : ∀ j, IdentDistrib (ξ j) (ξ 0) P P)
    {t : ℝ} (ht : |t| < 1) :
    ∑' k : ℕ, t ^ k * P.real {ω | ∀ i ∈ Finset.Icc 1 k, 0 ≤ ∑ j ∈ Finset.range i, ξ j ω} =
      Real.exp (∑' k : ℕ, t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
        P.real {ω | 0 ≤ ∑ j ∈ Finset.range (k + 1), ξ j ω}) :=
  spitzer_generating_function_of_partition
    (fun k ↦ P.real {ω | ∀ i ∈ Finset.Icc 1 k, 0 ≤ ∑ j ∈ Finset.range i, ξ j ω})
    (fun k ↦ P.real {ω | 0 ≤ ∑ j ∈ Finset.range k, ξ j ω})
    ht (by simp [Measure.real]) (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun k ↦ spitzer_survival_partition_nonneg h_indep h_ident k)

/-- **Corollary 2 (`eq:Spitzer`, strict half-line)**: for an i.i.d. real-valued sequence
`ξ : ℕ → Ω → ℝ` with partial sums `S_n = ∑_{j < n} ξ_j` and any `|t| < 1`,
`∑_{k=0}^∞ t^k ℙ(S_1 > 0, ..., S_k > 0) = exp(∑_{k=1}^∞ (t^k / k) ℙ(S_k > 0))`. -/
theorem spitzer_generating_function_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (h_indep : iIndepFun ξ P) (h_ident : ∀ j, IdentDistrib (ξ j) (ξ 0) P P)
    {t : ℝ} (ht : |t| < 1) :
    ∑' k : ℕ, t ^ k * P.real {ω | ∀ i ∈ Finset.Icc 1 k, 0 < ∑ j ∈ Finset.range i, ξ j ω} =
      Real.exp (∑' k : ℕ, t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
        P.real {ω | 0 < ∑ j ∈ Finset.range (k + 1), ξ j ω}) :=
  spitzer_generating_function_of_partition
    (fun k ↦ P.real {ω | ∀ i ∈ Finset.Icc 1 k, 0 < ∑ j ∈ Finset.range i, ξ j ω})
    (fun k ↦ P.real {ω | 0 < ∑ j ∈ Finset.range k, ξ j ω})
    ht (by simp [Measure.real]) (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun k ↦ spitzer_survival_partition_pos h_indep h_ident k)

/-! ### Non-vacuity witnesses -/

/-- Concrete witness for the deterministic Bohnenblust–Spitzer identities on `Fin 3`:
for `x = ![2, -1, 0]`, weak and strict good-permutation counts are both nonzero and distinct
(`3` versus `2`). -/
theorem exists_goodPermCount_witness :
    ∃ x : Fin 3 → ℝ, goodPermCountNonneg x = 3 ∧ goodPermCountPos x = 2 := by
  have hcast : ∀ (σ : Equiv.Perm (Fin 3)) (r : Fin 3),
      (∑ j : Fin 3 with j ≤ r, (![2, -1, 0] : Fin 3 → ℝ) (σ j)) =
        ((∑ j : Fin 3 with j ≤ r, (![2, -1, 0] : Fin 3 → ℤ) (σ j) : ℤ) : ℝ) := fun σ r ↦ by
    rw [Int.cast_sum]; exact sum_congr rfl fun j _ ↦ by generalize σ j = i; fin_cases i <;> norm_num
  refine ⟨![2, -1, 0], ?_, ?_⟩
  · rw [goodPermCountNonneg_def, filter_congr fun σ _ ↦ forall_congr' fun r ↦ by
      rw [hcast, show ∀ n : ℤ, (0 : ℝ) ≤ (n : ℝ) ↔ (0 : ℤ) ≤ n from fun _ ↦ by norm_cast]]; decide
  · rw [goodPermCountPos_def, filter_congr fun σ _ ↦ forall_congr' fun r ↦ by
      rw [hcast, Int.cast_pos]]; decide

/-- Non-vacuity witness for `spitzer_survival_partition_nonneg`, `spitzer_survival_partition_pos`,
`spitzer_generating_function_nonneg`, and `spitzer_generating_function_pos` on an i.i.d. coordinate
sequence supported on `{-1, 0, 1}` constructed via `Measure.infinitePi`, exhibiting distinct weak
(`3/4`) and strict (`1/2`) survival probabilities. -/
theorem exists_iid_rademacher_spitzer_witness :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) P ∧
      (∀ j, IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) (fun ω : ℕ → ℝ ↦ ω 0) P P) ∧
      P.real {ω | ∀ i ∈ Finset.Icc 1 1, 0 ≤ ∑ j ∈ Finset.range i, ω j} = 3 / 4 ∧
      P.real {ω | ∀ i ∈ Finset.Icc 1 1, 0 < ∑ j ∈ Finset.range i, ω j} = 1 / 2 := by
  classical
  let μ₀ : Measure ℝ := ENNReal.ofReal (1 / 4) • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  refine (fun {Q : Prop} (f : [IsProbabilityMeasure μ₀] → Q) ↦ @f hμ₀)
    fun [IsProbabilityMeasure μ₀] ↦ ?_
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  have hmp : ∀ j, P.map (fun ω : ℕ → ℝ ↦ ω j) = μ₀ :=
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) j).map_eq
  have hone : ∀ (A : Set ℝ), MeasurableSet A →
      P.real {ω | ∀ i ∈ Icc 1 1, (∑ j ∈ range i, ω j) ∈ A} =
        (ENNReal.ofReal (1 / 4) * A.indicator 1 (-1) + ENNReal.ofReal (1 / 4) * A.indicator 1 0 +
          ENNReal.ofReal (1 / 2) * A.indicator 1 1).toReal := fun A hA ↦ by
    rw [show {ω : ℕ → ℝ | ∀ i ∈ Icc 1 1, (∑ j ∈ range i, ω j) ∈ A} =
        (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' A by ext; simp,
      Measure.real, ← Measure.map_apply (measurable_pi_apply 0) hA, hmp 0]
    simp only [μ₀, add_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  refine ⟨P, inferInstance, iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id),
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).trans (hmp 0).symm⟩, ?_, ?_⟩
  · simpa only [Set.mem_Ici] using (hone _ measurableSet_Ici).trans (by
      simp only [Set.indicator, Pi.one_apply]; norm_num [Set.mem_Ici]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  · simpa only [Set.mem_Ioi] using (hone _ measurableSet_Ioi).trans (by
      simp only [Set.indicator, Pi.one_apply]; norm_num [Set.mem_Ioi])

/-- Non-vacuity witness for `bell_generating_function`: with `v _ = 1`,
`w m = if m = 1 then 1 else 0`, and `x = 1`, both majorant hypotheses hold and both sides equal
`Real.exp 1 - 1`. -/
theorem exists_bell_generating_function_witness :
    ∃ (v w : ℕ → ℝ) (x : ℝ),
      (Summable fun m : ℕ ↦ |w (m + 1)| * |x| ^ (m + 1) / ((m + 1).factorial : ℝ)) ∧
      (Summable fun l : ℕ ↦ |v (l + 1)| *
        (∑' m : ℕ, |w (m + 1)| * |x| ^ (m + 1) / ((m + 1).factorial : ℝ)) ^ (l + 1) /
        ((l + 1).factorial : ℝ)) ∧
      ∑' k : ℕ, completeBellPoly (k + 1) v w * x ^ (k + 1) / ((k + 1).factorial : ℝ) =
        Real.exp 1 - 1 := by
  let v : ℕ → ℝ := fun _ ↦ 1; let w : ℕ → ℝ := fun m ↦ if m = 1 then 1 else 0
  let c : ℝ := ∑' m : ℕ, |w (m + 1)| * |(1 : ℝ)| ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hw : Summable fun m : ℕ ↦ |w (m + 1)| * |(1 : ℝ)| ^ (m + 1) / ((m + 1).factorial : ℝ) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp [w, show m ≠ 0 by simpa using hm]
  have h1 : c = 1 := (tsum_eq_single 0 fun m hm ↦ by simp [w, hm]).trans (by simp [w])
  have hv : Summable fun l : ℕ ↦ |v (l + 1)| * c ^ (l + 1) / ((l + 1).factorial : ℝ) := by
    rw [h1]; simpa [v] using
      (summable_nat_add_iff 1).mpr (NormedSpace.expSeries_div_summable (𝔸 := ℝ) (1 : ℝ))
  refine ⟨v, w, 1, hw, hv, ?_⟩
  rw [bell_generating_function hw hv,
    show (∑' m : ℕ, w (m + 1) * (1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) = 1 from
      (tsum_eq_single 0 fun m hm ↦ by simp [w, hm]).trans (by simp [w]),
    Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; dsimp only
  rw [(NormedSpace.expSeries_div_summable (𝔸 := ℝ) (1 : ℝ)).tsum_eq_zero_add]; simp [v]

end Papers.arxiv_2406_09886
